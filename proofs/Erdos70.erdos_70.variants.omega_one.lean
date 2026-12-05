import FormalConjectures.ErdosProblems.«70»

open Cardinal Ordinal Set
open scoped Cardinal

universe u

private theorem cnt {W : Type u} [LinearOrder W] [WellFoundedLT W] (g : W → ℝ) (S : Set W)
    (hg : StrictMonoOn g S) : S.Countable := by
  refine (countable_image_lt_image_Ioi_within S g).mono fun x hx => ?_
  refine ⟨hx, ?_⟩
  by_cases h : ∃ y ∈ S, x < y
  · obtain ⟨m, ⟨hm, hxm⟩, hmin⟩ := wellFounded_lt.has_min {y | y ∈ S ∧ x < y} h
    exact ⟨g m, hg hx hm hxm, fun y hy hxy => hg.monotoneOn hm hy (not_lt.1 (hmin y ⟨hy, hxy⟩))⟩
  · exact ⟨g x + 1, by linarith, fun y hy hxy => (h ⟨y, hy, hxy⟩).elim⟩

private def pk {T : Type u} [LT T] (f : T → ℝ) (x y z : T) : Prop :=
  x < y ∧ y < z ∧ f x < f y ∧ f z < f y

private def blue {T : Type u} [LT T] (f : T → ℝ) (a b c : T) : Prop :=
  pk f a b c ∨ pk f a c b ∨ pk f b a c ∨ pk f b c a ∨ pk f c a b ∨ pk f c b a

private theorem nr : ¬ Erdos70.OrdinalCardinalRamsey3 (Cardinal.continuum.{u}).ord (Cardinal.aleph.{u} 1).ord (4 : ℕ) := by
  intro h
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1
    (show lift.{0} #((Cardinal.continuum.{u}).ord.ToType) ≤ lift.{u} #ℝ by simp)
  rcases h (fun x y z => ¬ blue f x y z) (fun x y z _ _ _ => by
      simp only [blue]; constructor <;> constructor <;> intro h h' <;> apply h <;> tauto) with
    ⟨s, hs, hred⟩ | ⟨s, hs, hblue⟩
  · have hc : s.Countable := ((cnt (-f ·) {y | y ∈ s ∧ ∀ x ∈ s, x < y → f y < f x}
      fun a ha b hb hab => neg_lt_neg (hb.2 a ha.1 hab)).union
      (cnt f {y | y ∈ s ∧ ∀ z ∈ s, y < z → f y < f z}
      fun a ha b hb hab => ha.2 b hb.1 hab)).mono fun y hy => by_contra fun hc => by
        simp only [mem_union, mem_ofPred_eq, hy, true_and, not_or, not_forall, not_lt] at hc
        obtain ⟨⟨x, hx, hxy, hfx⟩, z, hz, hyz, hfz⟩ := hc
        exact hred hx hy hz hxy.ne hyz.ne (hxy.trans hyz).ne
          (Or.inl ⟨hxy, hyz, hfx.lt_of_ne (f.injective.ne hxy.ne), hfz.lt_of_ne (f.injective.ne hyz.ne')⟩)
    have := Ordinal.card_type (α := s) (· < ·)
    rw [hs, card_ord] at this
    exact not_le.2 aleph0_lt_aleph_one (this ▸ hc.le_aleph0)
  · have bs {a b c : (Cardinal.continuum.{u}).ord.ToType} (hab : a < b) (hbc : b < c)
        (hb : ¬ ¬ blue f a b c) : f a < f b ∧ f c < f b := by
      rcases not_not.1 hb with ⟨_, _, h3, h4⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact ⟨h3, h4⟩
      all_goals exfalso; order
    obtain ⟨t, rfl, ht⟩ := mk_set_eq_nat_iff_finset.1 hs
    let e := t.orderEmbOfFin ht
    have m := t.orderEmbOfFin_mem ht
    have a : e 0 < e 1 := e.strictMono (by decide)
    have b : e 1 < e 2 := e.strictMono (by decide)
    have c : e 2 < e 3 := e.strictMono (by decide)
    linarith [(bs a b (hblue (m 0) (m 1) (m 2) a.ne b.ne (a.trans b).ne)).2,
      (bs b c (hblue (m 1) (m 2) (m 3) b.ne c.ne (b.trans c).ne)).1]

theorem OMA.disproof : ¬ (type_of% @Erdos70.erdos_70.variants.omega_one) :=
  fun h => nr (h 4 (by norm_num))
