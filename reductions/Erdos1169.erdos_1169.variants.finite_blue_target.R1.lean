import FormalConjectures.ErdosProblems.«1169»

/-!
# Erdős Problem 1169, finite blue target

Build a triangle-free graph from a family of double-limit sets and a free transversal principle.
-/
-- Credit: @UCHAkerman

namespace OMA.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1

open Cardinal Ordinal Set
open scoped Cardinal

universe u

private noncomputable abbrev W := (ω_ (1 : Ordinal.{0})).ToType
private noncomputable abbrev Square := (ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)
private abbrev SquareLT := Prod.Lex (α := W) (β := W) (· < ·) (· < ·)

-- The graph coordinates are (height, column), in that order.
private abbrev V := W × W

private theorem countable_below (b : W) : (Iio b).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt b (by
    change (Cardinal.mk W).ord = typeLT W
    rw [Cardinal.mk_toType, Ordinal.card_omega, Cardinal.ord_aleph, Ordinal.type_toType])
  simpa only [Cardinal.mk_toType, Ordinal.card_omega] using h

private theorem of_graph (G : SimpleGraph V)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hlarge : ∀ f : SquareLT ↪r SquareLT, ∃ a b, G.Adj (f a).swap (f b).swap) :
    ∀ k : ℕ, 3 ≤ k → ¬ OrdinalRamsey Square.{u} Square.{u} (k : Ordinal) := by
  have htype : type SquareLT = Square.{0} := by simp [pow_two]
  have hlift : Ordinal.lift.{u} (type SquareLT) = Square.{u} := by
    rw [htype]
    simp [Square, pow_two, Ordinal.lift_mul]
  let e : ((· < ·) : (Square.{u}).ToType → (Square.{u}).ToType → Prop) ≃r SquareLT :=
    Classical.choice (Ordinal.lift_type_eq.{u, 0, 0}.mp (by
      simpa only [Ordinal.type_toType, Ordinal.lift_uzero] using hlift.symm))
  let blue := G.comap (Prod.swap ∘ e)
  have hbase : ¬ OrdinalRamsey Square.{u} Square.{u} (3 : Ordinal) := by
    intro h
    obtain ⟨s, hred, hs⟩ | ⟨s, hblue, hs⟩ := h blueᶜ blue isCompl_compl.symm
    · let g : ((· < ·) : (Square.{u}).ToType → (Square.{u}).ToType → Prop) ≃r
          ((· < ·) : s → s → Prop) :=
        Classical.choice (Ordinal.type_eq.mp ((Ordinal.type_toType _).trans hs.symm))
      let inc : ((· < ·) : s → s → Prop) ↪r
          ((· < ·) : (Square.{u}).ToType → (Square.{u}).ToType → Prop) :=
        ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
      let f := e.symm.toRelEmbedding.trans
        (g.toRelEmbedding.trans (inc.trans e.toRelEmbedding))
      obtain ⟨a, b, hab⟩ := hlarge f
      let x := g (e.symm a)
      let y := g (e.symm b)
      have hne : x.val ≠ y.val :=
        fun heq => G.ne_of_adj hab (congrArg (Prod.swap ∘ e) heq)
      exact ((SimpleGraph.compl_adj _ _ _).mp (hred x.property y.property hne)).2 hab
    · have hfin : type ((· < ·) : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop) =
          (3 : Ordinal.{u}) := by
        rw [Ordinal.type_fintype, Fintype.card_ulift, Fintype.card_fin]
        rfl
      let g : ((· < ·) : ULift.{u} (Fin 3) → ULift.{u} (Fin 3) → Prop) ≃r
          ((· < ·) : s → s → Prop) :=
        Classical.choice (Ordinal.type_eq.mp (hfin.trans hs.symm))
      have hadj {i j : ULift.{u} (Fin 3)} (hij : i ≠ j) :
          G.Adj (e (g i).val).swap (e (g j).val).swap :=
        hblue (g i).property (g j).property
          (fun heq => hij (g.injective (Subtype.ext heq)))
      exact htri _ _ _ (hadj (i := ⟨0⟩) (j := ⟨1⟩) (by decide))
        (hadj (i := ⟨1⟩) (j := ⟨2⟩) (by decide))
        (hadj (i := ⟨2⟩) (j := ⟨0⟩) (by decide))
  intro k hk h
  have hk' : (3 : Ordinal.{u}) ≤ (k : Ordinal.{u}) := by exact_mod_cast hk
  exact hbase (Erdos1169.ordinalRamsey_mono_blue h hk')

/-- An ω₁-indexed family of bounded double-limit sets detects every full lexicographic
copy. In the copy, some earlier column has points at arbitrarily large heights. -/
def H1 : Prop :=
  ∃ (s : Set W) (Y : s → Set V) (tag : s → W),
    (∀ i, ∀ p ∈ Y i, p.1 < tag i ∧ p.2 < tag i) ∧
    (∀ i, (Iio (tag i)).Nonempty ∧ ∀ b < tag i, ∃ c, b < c ∧ c < tag i ∧
      ∀ a < tag i, ∃ t, a < t ∧ t < tag i ∧ (t, c) ∈ Y i) ∧
    ∀ f : SquareLT ↪r SquareLT, ∃ (i : s) (d : W),
      Y i ⊆ range (fun p => (f p).swap) ∧
      (∀ p ∈ Y i, d < p.2) ∧
      ∀ h : W, ∃ a, (f a).1 = d ∧ h < (f a).2

/-- A bounded countable family of double-limit sets admits a transversal with at most
one point per column, free for the given directed neighborhoods. -/
def H2 : Prop :=
  ∀ (F : V → Set V), (∀ q, (F q).InjOn Prod.snd) →
    (∀ p q, p ∈ F q → p.1 < q.1 ∧ q.2 < p.2) →
    ∀ (μ : W) (ι : Type), Countable ι →
      ∀ (Y : ι → Set V) (tag : ι → W),
        (∀ i, tag i ≤ μ) →
        (∀ i, (Iio (tag i)).Nonempty ∧ ∀ b < tag i, ∃ c, b < c ∧ c < tag i ∧
          ∀ a < tag i, ∃ t, a < t ∧ t < tag i ∧ (t, c) ∈ Y i) →
        (∀ i, ∀ p ∈ Y i, p.1 < tag i ∧ p.2 < tag i) →
        ∃ X : Set V, X ⊆ ⋃ i, Y i ∧ X.InjOn Prod.snd ∧
          (∀ ⦃p q⦄, p ∈ X → q ∈ X → p ∉ F q) ∧
          ∀ i, (X ∩ Y i).Nonempty

theorem main : H1 → H2 → type_of% @Erdos1169.erdos_1169.variants.finite_blue_target := by
  classical
  intro hfamily htransversal
  obtain ⟨s, Y, tag, hbelow, hlimit, hdetect⟩ := hfamily
  -- Recursively choose each vertex's downward neighbors using the smaller heights.
  let Active (x : V) := {i : s // i.val < x.1 ∧ tag i ≤ x.1 ∧ ∀ p ∈ Y i, x.2 < p.2}
  let Local (x : V) :=
    {N : Set V // N.InjOn Prod.snd ∧ ∀ y ∈ N, y.1 < x.1 ∧ x.2 < y.2}
  let wf : WellFounded (fun a b : V => a.1 < b.1) := InvImage.wf Prod.fst wellFounded_lt
  let prior (x : V) (prev : ∀ y : V, y.1 < x.1 → Local y) (y : V) : Set V :=
    if h : y.1 < x.1 then (prev y h).val else ∅
  have hpick (x : V) (prev : ∀ y : V, y.1 < x.1 → Local y) :
      ∃ N : Local x, (∀ ⦃p q⦄, p ∈ N.val → q ∈ N.val → p ∉ prior x prev q) ∧
        ∀ i : Active x, (N.val ∩ Y i).Nonempty := by
    have hinj y : (prior x prev y).InjOn Prod.snd := by
      by_cases hy : y.1 < x.1
      · simpa only [prior, dif_pos hy] using (prev y hy).property.1
      · simp [prior, hy]
    have hdir p q (hp : p ∈ prior x prev q) : p.1 < q.1 ∧ q.2 < p.2 := by
      by_cases hq : q.1 < x.1
      · exact (prev q hq).property.2 p (by simpa only [prior, dif_pos hq] using hp)
      · simp [prior, hq] at hp
    let : Countable (Iio x.1) := (countable_below x.1).to_subtype
    let toIio (i : Active x) : Iio x.1 := ⟨i.val.val, i.property.1⟩
    have hcode : Function.Injective toIio := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun j : Iio x.1 => j.val) h))
    obtain ⟨N, hsub, hone, hfree, hhit⟩ :=
      htransversal (prior x prev) hinj hdir x.1 (Active x) hcode.countable
        (fun i => Y i) (fun i => tag i)
        (fun i => i.property.2.1) (fun i => hlimit i) (fun i => hbelow i)
    refine ⟨⟨N, hone, fun y hy => ?_⟩, hfree, hhit⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hy)
    exact ⟨(hbelow i y hi).1.trans_le i.property.2.1, i.property.2.2 y hi⟩
  let step (x : V) (prev : ∀ y : V, y.1 < x.1 → Local y) : Local x :=
    (hpick x prev).choose
  let N : ∀ x : V, Local x := wf.fix step
  have hspec (x : V) :
      (∀ ⦃p q⦄, p ∈ (N x).val → q ∈ (N x).val → p ∉ prior x (fun y _ => N y) q) ∧
      ∀ i : Active x, ((N x).val ∩ Y i).Nonempty := by
    have h : N x = step x (fun y _ => N y) := WellFounded.fix_eq wf step x
    simpa only [h] using (hpick x (fun y _ => N y)).choose_spec
  have hfree (x y z : V) (hy : y ∈ (N x).val) (hz : z ∈ (N x).val) :
      y ∉ (N z).val := by
    have hzx := ((N x).property.2 z hz).1
    simpa only [prior, dif_pos hzx] using (hspec x).1 hy hz
  let G : SimpleGraph V :=
    { Adj := fun x y => y ∈ (N x).val ∨ x ∈ (N y).val
      symm := ⟨fun _ _ => Or.symm⟩
      loopless := ⟨fun x h => lt_irrefl x.1 ((N x).property.2 x (h.elim id id)).1⟩ }
  -- At a vertex of maximal height in a triangle, both other vertices are downward
  -- neighbors. Freeness excludes the edge between them.
  have hmax (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
      (hy : y.1 ≤ x.1) (hz : z.1 ≤ x.1) : False := by
    have hy' : y ∈ (N x).val := hxy.resolve_right fun h => hy.not_gt ((N y).property.2 x h).1
    have hz' : z ∈ (N x).val := hxz.resolve_right fun h => hz.not_gt ((N z).property.2 x h).1
    exact hyz.elim (hfree x z y hz' hy') (hfree x y z hy' hz')
  apply of_graph G
  · intro x y z hxy hyz hzx
    rcases le_total y.1 x.1 with hy | hx
    · rcases le_total z.1 x.1 with hz | hxz
      · exact hmax x y z hxy hzx.symm hyz hy hz
      · exact hmax z x y hzx hyz.symm hxy hxz (hy.trans hxz)
    · rcases le_total z.1 y.1 with hz | hyz'
      · exact hmax y z x hyz hxy.symm hzx hz hx
      · exact hmax z x y hzx hyz.symm hxy (hx.trans hyz') hyz'
  · intro f
    obtain ⟨i, d, hsub, hcols, hearly⟩ := hdetect f
    obtain ⟨a, hcol, hh⟩ := hearly (max i.val (tag i))
    let x := (f a).swap
    let hi : Active x :=
      ⟨i, (le_max_left _ _).trans_lt hh, (le_max_right _ _).trans hh.le,
        fun p hp => by
          change (f a).1 < p.2
          rw [hcol]
          exact hcols p hp⟩
    obtain ⟨p, hp⟩ := (hspec x).2 hi
    have hpY : p ∈ Y i := hp.2
    obtain ⟨b, rfl⟩ := hsub hpY
    exact ⟨a, b, Or.inl hp.1⟩

end OMA.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1
