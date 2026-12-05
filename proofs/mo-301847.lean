import OMAStatements.S_mo_301847
import Mathlib

/-!
Disproof idea: a counterexample with a non compactly generated space whose compactly generated
refinement is discrete.

1. Let `R` be the real line (lifted to universe `u`) with the cocountable topology: the open sets
   are the empty set and the sets with countable complement. Points are closed.
2. Compact subsets of `R` are finite: an infinite set contains an injective sequence `f n`, and
   the open sets `U m = (range f)ᶜ ∪ f '' {n < m}` form an increasing open cover with no finite
   subcover.
3. Hence a continuous map `g` from a compact space to `R` has finite image, so for every set `U`
   the preimage `g ⁻¹' U` is the complement of the preimage of the finite (closed) set
   `range g \ U`, hence open. So every subset of `R` is open for the compactly generated
   topology `kR`, and every subset of `R/∼` is open in `(kR)/∼`.
4. Let `∼` identify all nonzero points, so `R/∼` has two points `[0] ≠ [1]`. In the quotient of the
   cocountable topology, `{[0]}` is not open (its preimage `{0}` is nonempty with uncountable
   complement), while `{[1]}` is open. The map `p` from the unit interval (lifted to universe `u`)
   sending `0` to `[0]` and everything else to `[1]` is continuous into `R/∼` (case analysis on an
   open `V`: if `[0] ∈ V` then also `[1] ∈ V`, otherwise `p ⁻¹' V` is empty or `{t ≠ 0}`).
5. But `p ⁻¹' {[0]} = {0}` is not open in the connected unit interval, so `{[0]}` is not open in
   `k(R/∼)`, although it is open in `(kR)/∼`. Thus the two topologies differ and the identity map
   `(kR)/∼ → k(R/∼)` is not a homeomorphism.
-/

open TopologicalSpace Set Topology

universe u

namespace I1Q

/-- The underlying set: the real line, lifted to universe `u`. -/
def R : Type u := ULift.{u} ℝ

/-- The cocountable topology on `R`. -/
instance cocount : TopologicalSpace R.{u} where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · left; simp
    rcases hV with rfl | hV
    · left; simp
    right; rw [compl_inter]; exact hU.union hV
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hU⟩ := h
      right
      rcases hS U hUS with h' | h'
      · exact absurd h' hU
      · exact h'.mono (compl_subset_compl.2 (subset_sUnion_of_mem hUS))
    · left
      push Not at h
      exact sUnion_eq_empty.2 h

lemma isOpen_cocount (U : Set R.{u}) : IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable := Iff.rfl

lemma not_countable_R : ¬ (univ : Set R.{u}).Countable := by
  intro h
  apply Cardinal.not_countable_real
  have hi : Function.Injective (fun x : ℝ => (⟨x⟩ : ULift.{u} ℝ)) :=
    fun a b hab => congrArg ULift.down hab
  have := h.preimage (f := fun x : ℝ => (⟨x⟩ : ULift.{u} ℝ)) hi
  exact this

/-- in the cocountable topology finite sets are closed -/
lemma isClosed_finite (s : Set R.{u}) (hs : s.Finite) : IsClosed s := by
  rw [← isOpen_compl_iff]; right; simpa using hs.countable

/-- in the cocountable topology compact sets are finite -/
lemma finite_of_isCompact (s : Set R.{u}) (hs : IsCompact s) : s.Finite := by
  by_contra hinf
  let e := (Set.Infinite.natEmbedding s hinf)
  let f : ℕ → R.{u} := fun n => (e n).1
  have hf : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  let U : ℕ → Set R.{u} := fun m => (range f)ᶜ ∪ f '' (Iio m)
  have hUo : ∀ m, IsOpen (U m) := by
    intro m; right
    exact ((countable_range f).mono (by
      intro x hx; simp only [U, compl_union, compl_compl, mem_inter_iff] at hx; exact hx.1))
  have hcov : s ⊆ ⋃ m, U m := by
    intro x _
    by_cases hx : x ∈ range f
    · obtain ⟨n, rfl⟩ := hx
      exact mem_iUnion.2 ⟨n + 1, Or.inr ⟨n, by simp, rfl⟩⟩
    · exact mem_iUnion.2 ⟨0, Or.inl hx⟩
  have hmono : Directed (· ⊆ ·) U := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · exact union_subset_union_right _ (image_mono (Iio_subset_Iio (le_max_left a b)))
    · exact union_subset_union_right _ (image_mono (Iio_subset_Iio (le_max_right a b)))
  obtain ⟨m, hm⟩ := hs.elim_directed_cover U hUo hcov hmono
  have hfm : f m ∈ s := (e m).2
  rcases hm hfm with h | ⟨k, hk, hkm⟩
  · exact h ⟨m, rfl⟩
  · exact (ne_of_lt (show k < m from hk)) (hf hkm)

/-- every continuous map from a compact space to the cocountable line has open preimages -/
lemma isOpen_preimage_of_continuous {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (g : K → R.{u}) (hg : Continuous g) (U : Set R.{u}) : IsOpen (g ⁻¹' U) := by
  have hfin : (range g).Finite := finite_of_isCompact _ (isCompact_range hg)
  have hcl : IsClosed (g ⁻¹' (range g \ U)) :=
    (isClosed_finite _ (hfin.subset sdiff_subset)).preimage hg
  have : g ⁻¹' U = (g ⁻¹' (range g \ U))ᶜ := by
    ext x; simp
  rw [this]; exact hcl.isOpen_compl


def zero : R.{u} := (⟨0⟩ : ULift.{u} ℝ)
def one : R.{u} := (⟨1⟩ : ULift.{u} ℝ)

lemma one_ne_zero' : one.{u} ≠ zero.{u} := by
  intro h
  have := congrArg ULift.down h
  norm_num [one, zero] at this

/-- the relation identifying all nonzero points -/
def rel : Setoid R.{u} where
  r x y := (x = zero ↔ y = zero)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev Q : Type u := Quotient rel.{u}

lemma mk_eq_one (x : R.{u}) (hx : x ≠ zero) : (Quotient.mk rel x : Q) = Quotient.mk rel one := by
  apply Quotient.sound
  show (x = zero ↔ one = zero)
  exact ⟨fun h => absurd h hx, fun h => absurd h one_ne_zero'⟩

lemma mk_zero_ne_one : (Quotient.mk rel zero : Q.{u}) ≠ Quotient.mk rel one := by
  intro h
  have : (zero.{u} = zero ↔ one.{u} = zero) := Quotient.exact h
  exact one_ne_zero' (this.1 rfl)

lemma Q_cases (q : Q.{u}) : q = Quotient.mk rel zero ∨ q = Quotient.mk rel one := by
  induction q using Quotient.inductionOn with
  | h x =>
    by_cases hx : x = zero
    · left; rw [hx]
    · right; exact mk_eq_one x hx


abbrev S : Type u := ULift.{u} unitInterval

open Classical in
noncomputable def probe (t : S.{u}) : Q.{u} :=
  if t.down = 0 then Quotient.mk rel zero else Quotient.mk rel one

lemma isClosed_zero_S : IsClosed {t : S.{u} | t.down = 0} :=
  isClosed_singleton.preimage continuous_uliftDown

lemma continuous_probe : Continuous probe.{u} := by
  rw [continuous_def]
  intro V hV
  have hV' : IsOpen (Quotient.mk rel ⁻¹' V : Set R.{u}) := hV
  by_cases h0 : Quotient.mk rel zero ∈ V
  · have h1 : Quotient.mk rel one ∈ V := by
      by_contra h1
      rcases (isOpen_cocount _).1 hV' with he | hc
      · have : zero.{u} ∈ (Quotient.mk rel ⁻¹' V : Set R.{u}) := h0
        rw [he] at this; exact this
      · apply not_countable_R.{u}
        apply (hc.union (countable_singleton zero.{u})).mono
        intro x _
        by_cases hx : x = zero
        · right; exact hx
        · left; intro hxV; apply h1; rw [← mk_eq_one x hx]; exact hxV
    have : probe ⁻¹' V = univ := by
      ext t; simp only [probe, mem_preimage, mem_univ, iff_true]
      split_ifs <;> assumption
    rw [this]; exact isOpen_univ
  · by_cases h1 : Quotient.mk rel one ∈ V
    · have : probe ⁻¹' V = {t : S.{u} | t.down = 0}ᶜ := by
        ext t; simp only [probe, mem_preimage, mem_compl_iff, mem_setOf_eq]
        split_ifs with h <;> simp_all
      rw [this]; exact isClosed_zero_S.isOpen_compl
    · have : probe ⁻¹' V = ∅ := by
        ext t; simp only [probe, mem_preimage, mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
      rw [this]; exact isOpen_empty

lemma not_isOpen_zero_S : ¬ IsOpen {t : S.{u} | t.down = 0} := by
  intro h
  have h' : IsOpen ({0} : Set unitInterval) := by
    exact h.preimage (continuous_uliftUp (X := unitInterval))
  have hc : IsClopen ({0} : Set unitInterval) := ⟨isClosed_singleton, h'⟩
  rcases isClopen_iff.1 hc with he | hu
  · exact (singleton_ne_empty _) he
  · have : (1 : unitInterval) ∈ ({0} : Set unitInterval) := by rw [hu]; trivial
    exact (one_ne_zero (congrArg Subtype.val (mem_singleton_iff.1 this)))


lemma cg_all_open (U : Set R.{u}) : IsOpen[TopologicalSpace.compactlyGenerated.{u} R.{u}] U := by
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff]
  rintro ⟨K, g⟩
  exact isOpen_preimage_of_continuous g g.continuous U

lemma lhs_open : IsOpen[TopologicalSpace.coinduced (Quotient.mk rel.{u})
    (TopologicalSpace.compactlyGenerated.{u} R.{u})] {Quotient.mk rel.{u} zero} := by
  rw [isOpen_coinduced]
  exact cg_all_open _

lemma rhs_not_open : ¬ IsOpen[@TopologicalSpace.compactlyGenerated.{u} Q.{u}
    (TopologicalSpace.coinduced (Quotient.mk rel.{u}) cocount)] {Quotient.mk rel.{u} zero} := by
  intro h
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff] at h
  have h2 := h ⟨CompHaus.of S.{u}, ⟨probe, continuous_probe⟩⟩
  apply not_isOpen_zero_S.{u}
  have : {t : S.{u} | t.down = 0} =
      (probe ⁻¹' {Quotient.mk rel.{u} zero} : Set S.{u}) := by
    ext t; simp only [probe, mem_preimage, mem_singleton_iff, mem_setOf_eq]
    split_ifs with ht
    · simp [ht]
    · simp only [ht, false_iff]; exact fun h' => mk_zero_ne_one h'.symm
  rw [this]
  exact h2

end I1Q

theorem disproof' : ¬ (∀ (X : Type u) (t : TopologicalSpace X) (r : Setoid X),
    TopologicalSpace.coinduced (Quotient.mk r) (TopologicalSpace.compactlyGenerated.{u} X) =
      @TopologicalSpace.compactlyGenerated.{u} (Quotient r)
        (TopologicalSpace.coinduced (Quotient.mk r) t)) := by
  intro h
  have e := h I1Q.R.{u} I1Q.cocount I1Q.rel
  have h1 := I1Q.lhs_open.{u}
  rw [e] at h1
  exact I1Q.rhs_not_open h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301847.main) := disproof'
