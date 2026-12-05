import OMAStatements.S_mo_244982

/-!
# Strictly valuation-raising homomorphisms of Hahn groups always extend

The answer to https://mathoverflow.net/questions/244982 is yes.

Write `ν(l)` for the position of the first non-zero entry of `l`. The hypothesis on `ζ` says
exactly that `ζ l` vanishes at every index up to and including `ν(l)`; we use it in the form
`Small`: if all entries of `z` strictly before `ω` vanish, then the entry of `ζ z` at `ω`
vanishes (`small_of_hyp`, `ll_of_small` translate back and forth).

By Zorn's lemma (`exists_total`) it is enough to add one point `x` to the domain `A` of a small
partial homomorphism `g` (`step`). The new value `y` must satisfy, for all `a ∈ A` and all
integers `k ≠ 0`, that `g a + k y` vanishes up to and including `ν(a + k x)`. Each such
condition prescribes the entries of `y` on an initial segment of `Ω`, namely those of
`-(g a) / k`. Two conditions agree where both apply: for `(a, k)` and `(b, m)` the element
`m a - k b = m (a + k x) - k (b + m x)` lies in `A`, so smallness of `g` applies to it. So the
entries can be defined consistently (`exists_value`), putting `0` where no condition applies,
and the resulting support is well-ordered because below any of its points it is contained in
the support of a single `g a`. This is the spherical completeness of the Hahn group.
-/

open Set

namespace Mo244982Proof

open OMA.S_mo_244982

variable {Ω : Type} [LinearOrder Ω]

/-- All entries of `l` strictly before `ω` vanish. -/
def V (l : HahnSeries Ω ℝ) (ω : Ω) : Prop := ∀ ω' < ω, l.coeff ω' = 0

lemma coeff_zsmul (k : ℤ) (l : HahnSeries Ω ℝ) (ω : Ω) : (k • l).coeff ω = k * l.coeff ω := by
  have := map_zsmul (HahnSeries.coeff.addMonoidHom ω : HahnSeries Ω ℝ →+ ℝ) k l
  simp

lemma V_add {l l' : HahnSeries Ω ℝ} {ω : Ω} (h : V l ω) (h' : V l' ω) : V (l + l') ω := by
  intro ω' hω'
  rw [HahnSeries.coeff_add, h ω' hω', h' ω' hω', add_zero]

lemma V_zsmul {l : HahnSeries Ω ℝ} {ω : Ω} (k : ℤ) (h : V l ω) : V (k • l) ω := by
  intro ω' hω'
  rw [coeff_zsmul, h ω' hω', mul_zero]

lemma exists_first {l : HahnSeries Ω ℝ} (hl : l ≠ 0) : ∃ ω, IsFirst l ω := by
  have hne : l.support.Nonempty := HahnSeries.support_nonempty_iff.mpr hl
  refine ⟨l.isWF_support.min hne, ?_, ?_⟩
  · exact (HahnSeries.mem_support _ _).mp (l.isWF_support.min_mem hne)
  · intro ω' hω'
    by_contra hc
    exact l.isWF_support.not_lt_min hne ((HahnSeries.mem_support _ _).mpr hc) hω'

lemma first_unique {l : HahnSeries Ω ℝ} {ω ω' : Ω} (h : IsFirst l ω) (h' : IsFirst l ω') :
    ω = ω' := by
  rcases lt_trichotomy ω ω' with hlt | heq | hgt
  · exact absurd (h'.2 ω hlt) h.1
  · exact heq
  · exact absurd (h.2 ω' hgt) h'.1

lemma le_of_V {l : HahnSeries Ω ℝ} {ω₀ ω : Ω} (h : IsFirst l ω₀) (hV : V l ω) : ω ≤ ω₀ := by
  by_contra hc
  exact h.1 (hV ω₀ (not_le.mp hc))

/-- The hypothesis of the question, in the form used in the proof. -/
lemma small_of_hyp (Λ₀ : AddSubgroup (HahnSeries Ω ℝ)) (ζ : Λ₀ →+ HahnSeries Ω ℝ)
    (hζ : ∀ l : Λ₀, Pos (l : HahnSeries Ω ℝ) → Ll (ζ l) (l : HahnSeries Ω ℝ))
    (l : Λ₀) (ω : Ω) (hV : V (l : HahnSeries Ω ℝ) ω) : (ζ l).coeff ω = 0 := by
  by_cases hl : (l : HahnSeries Ω ℝ) = 0
  · have : l = 0 := Subtype.ext hl
    rw [this, map_zero, HahnSeries.coeff_zero]
  obtain ⟨ω₀, h0⟩ := exists_first hl
  have hω : ω ≤ ω₀ := le_of_V h0 hV
  rcases lt_or_gt_of_ne h0.1 with hneg | hpos
  · have h0' : IsFirst ((-l : Λ₀) : HahnSeries Ω ℝ) ω₀ := by
      refine ⟨?_, fun ω' hω' => ?_⟩
      · rw [AddSubgroup.coe_neg, HahnSeries.coeff_neg]; exact neg_ne_zero.mpr h0.1
      · rw [AddSubgroup.coe_neg, HahnSeries.coeff_neg, h0.2 ω' hω', neg_zero]
    have hP : Pos ((-l : Λ₀) : HahnSeries Ω ℝ) :=
      ⟨ω₀, h0', by rw [AddSubgroup.coe_neg, HahnSeries.coeff_neg]; linarith⟩
    rcases hζ (-l) hP with hz | ⟨ω₁, ω₂, f1, f2, hlt⟩
    · rw [map_neg, neg_eq_zero] at hz
      rw [hz, HahnSeries.coeff_zero]
    · have e := first_unique f2 h0'
      subst e
      have := f1.2 ω (lt_of_le_of_lt hω hlt)
      rw [map_neg, HahnSeries.coeff_neg, neg_eq_zero] at this
      exact this
  · rcases hζ l ⟨ω₀, h0, hpos⟩ with hz | ⟨ω₁, ω₂, f1, f2, hlt⟩
    · rw [hz, HahnSeries.coeff_zero]
    · have e := first_unique f2 h0
      subst e
      exact f1.2 ω (lt_of_le_of_lt hω hlt)

/-- Back from the form used in the proof to the wording of the question. -/
lemma ll_of_small {l l' : HahnSeries Ω ℝ} (h : ∀ ω, V l ω → l'.coeff ω = 0) (hpos : Pos l) :
    Ll l' l := by
  obtain ⟨ω₀, h0, -⟩ := hpos
  by_cases hl' : l' = 0
  · exact Or.inl hl'
  obtain ⟨ω₁, h1⟩ := exists_first hl'
  refine Or.inr ⟨ω₁, ω₀, h1, h0, ?_⟩
  by_contra hc
  exact h1.1 (h ω₁ fun ω' hω' => h0.2 ω' (lt_of_lt_of_le hω' (not_lt.mp hc)))

/-- The property carried through the extension: `g z` vanishes at every index up to and
including the first non-zero index of `z`. -/
def Small (g : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ) : Prop :=
  ∀ z : g.domain, ∀ ω, V (z : HahnSeries Ω ℝ) ω → (g z).coeff ω = 0

/-- The value at a new point: a common point of a nested family of balls. -/
lemma exists_value (g : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ) (hg : Small g)
    (x : HahnSeries Ω ℝ) :
    ∃ y : HahnSeries Ω ℝ, ∀ (a : g.domain) (k : ℤ), k ≠ 0 → ∀ ω,
      V ((a : HahnSeries Ω ℝ) + k • x) ω → (g a + k • y).coeff ω = 0 := by
  classical
  let Q : Ω → g.domain × ℤ → Prop :=
    fun ω i => i.2 ≠ 0 ∧ V ((i.1 : HahnSeries Ω ℝ) + i.2 • x) ω
  let c : Ω → ℝ := fun ω =>
    if h : ∃ i, Q ω i then
      -(g (Classical.choose h).1).coeff ω / ((Classical.choose h).2 : ℝ) else 0
  have key : ∀ ω i, Q ω i → (g i.1).coeff ω + (i.2 : ℝ) * c ω = 0 := by
    intro ω i hi
    have h : ∃ i, Q ω i := ⟨i, hi⟩
    have hj := Classical.choose_spec h
    have hc : c ω = -(g (Classical.choose h).1).coeff ω / ((Classical.choose h).2 : ℝ) :=
      dif_pos h
    generalize Classical.choose h = j at hj hc
    have hj0 : (j.2 : ℝ) ≠ 0 := by exact_mod_cast hj.1
    have hz : V ((j.2 • i.1 - i.2 • j.1 : g.domain) : HahnSeries Ω ℝ) ω := by
      have e : ((j.2 • i.1 - i.2 • j.1 : g.domain) : HahnSeries Ω ℝ)
          = j.2 • ((i.1 : HahnSeries Ω ℝ) + i.2 • x)
            + (-i.2) • ((j.1 : HahnSeries Ω ℝ) + j.2 • x) := by
        push_cast
        module
      rw [e]
      exact V_add (V_zsmul _ hi.2) (V_zsmul _ hj.2)
    have h0 := hg _ ω hz
    rw [g.map_sub, g.map_smul, g.map_smul, HahnSeries.coeff_sub, coeff_zsmul, coeff_zsmul] at h0
    rw [hc]
    field_simp
    linarith
  have hsupp : (Function.support c).IsPWO := by
    apply Set.IsWF.isPWO
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have h0 : c (f 0) ≠ 0 := hmem 0
    have hex : ∃ i, Q (f 0) i := by
      by_contra hne
      exact h0 (dif_neg hne)
    obtain ⟨i, hi⟩ := hex
    have hi0 : (i.2 : ℝ) ≠ 0 := by exact_mod_cast hi.1
    have hall : ∀ n, f n ∈ Function.support (g i.1).coeff := by
      intro n hzero
      have hQ : Q (f n) i :=
        ⟨hi.1, fun ω' hω' => hi.2 ω' (lt_of_lt_of_le hω' (hf.antitone (Nat.zero_le n)))⟩
      have hk := key (f n) i hQ
      rw [hzero, zero_add] at hk
      exact hmem n ((mul_eq_zero.mp hk).resolve_left hi0)
    exact (Set.isWF_iff_no_descending_seq.mp (g i.1).isWF_support) f hf hall
  refine ⟨⟨c, hsupp⟩, fun a k hk ω hV => ?_⟩
  rw [HahnSeries.coeff_add, coeff_zsmul]
  exact key ω (a, k) ⟨hk, hV⟩

/-- One more point can always be added to the domain. -/
lemma step (g : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ) (hg : Small g) (x : HahnSeries Ω ℝ) :
    ∃ g' : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ, g ≤ g' ∧ Small g' ∧ x ∈ g'.domain := by
  obtain ⟨y, hy⟩ := exists_value g hg x
  have hy0 : ∀ (a : g.domain) (k : ℤ), k ≠ 0 → (a : HahnSeries Ω ℝ) + k • x = 0 →
      g a + k • y = 0 := by
    intro a k hk h
    ext ω
    rw [HahnSeries.coeff_zero]
    exact hy a k hk ω (by rw [h]; intro ω' _; exact HahnSeries.coeff_zero)
  have H : ∀ c : ℤ, c • x = 0 → c • y = 0 := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0]; exact zero_smul ℤ y
    · have := hy0 0 c hc0 (by simpa using hc)
      simpa using this
  obtain ⟨s, hs⟩ : ∃ s : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ,
      s = LinearPMap.mkSpanSingleton' x y H := ⟨_, rfl⟩
  have hsdom : ∀ b, b ∈ s.domain ↔ ∃ c : ℤ, c • x = b := by
    intro b; rw [hs]; exact Submodule.mem_span_singleton
  have hsapp : ∀ (c : ℤ) (h : c • x ∈ s.domain), s ⟨c • x, h⟩ = c • y := by
    subst hs; intro c h; exact LinearPMap.mkSpanSingleton'_apply x y H c h
  have hagree : ∀ (a : g.domain) (b : s.domain),
      (a : HahnSeries Ω ℝ) = b → g a = s b := by
    rintro a ⟨b, hb⟩ hab
    obtain ⟨c, rfl⟩ := (hsdom b).mp hb
    rw [hsapp]
    have hab' : (a : HahnSeries Ω ℝ) = c • x := hab
    by_cases hc0 : c = 0
    · subst hc0
      have ha : a = 0 := Subtype.ext (by simpa using hab')
      rw [ha, g.map_zero]; exact (zero_smul ℤ y).symm
    · have := hy0 a (-c) (neg_ne_zero.mpr hc0) (by rw [hab']; simp)
      rw [neg_smul, ← sub_eq_add_neg] at this
      exact sub_eq_zero.mp this
  refine ⟨g.sup s hagree, LinearPMap.left_le_sup _ _ _, ?_, ?_⟩
  · rintro ⟨z, hz⟩ ω hV
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := (hsdom b).mp hb
    have e := LinearPMap.sup_apply hagree ⟨a, ha⟩ ⟨c • x, hb⟩ ⟨z, hz⟩ hab
    rw [hsapp] at e
    refine (congrArg (fun t : HahnSeries Ω ℝ => t.coeff ω) e).trans ?_
    show (g ⟨a, ha⟩ + c • y).coeff ω = 0
    by_cases hc0 : c = 0
    · subst hc0
      have e1 : (0 : ℤ) • x = 0 := zero_smul ℤ x
      have e2 : (0 : ℤ) • y = 0 := zero_smul ℤ y
      rw [e1, add_zero] at hab
      rw [e2, add_zero]
      exact hg ⟨a, ha⟩ ω (by show V a ω; rw [hab]; exact hV)
    · exact hy ⟨a, ha⟩ c hc0 ω (by show V (a + c • x) ω; rw [hab]; exact hV)
  · exact Submodule.mem_sup_right ((hsdom x).mpr ⟨1, one_smul ℤ x⟩)

/-- Zorn's lemma: a small partial homomorphism extends to a small total one. -/
theorem exists_total (p : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ) (hp : Small p) :
    ∃ q, p ≤ q ∧ q.domain = ⊤ ∧ Small q := by
  have hSc : ∀ c, c ⊆ {g : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ | Small g} →
      IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ {g : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ | Small g},
        ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩ ω hV
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
    have hle : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hfc
    have e : f ⟨x, hfx⟩ = LinearPMap.sSup c hcd ⟨x, hx⟩ := hle.2 rfl
    rw [← e]
    exact hcs hfc ⟨x, hfx⟩ ω hV
  obtain ⟨q, hpq, hqs, hq⟩ := zorn_le_nonempty₀ _ hSc p hp
  refine ⟨q, hpq, ?_, hqs⟩
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ q.domain := by
    by_contra hall
    exact hne (eq_top_iff.mpr fun x _ => by
      by_contra hx
      exact hall ⟨x, hx⟩)
  obtain ⟨g', hle, hsm, hxg⟩ := step q hqs x
  exact hx ((hq hsm hle).1 hxg)

theorem final (Ω : Type) [LinearOrder Ω] (Λ₀ : AddSubgroup (HahnSeries Ω ℝ))
    (ζ : Λ₀ →+ HahnSeries Ω ℝ)
    (hζ : ∀ l : Λ₀, Pos (l : HahnSeries Ω ℝ) → Ll (ζ l) (l : HahnSeries Ω ℝ)) :
    ∃ ζ' : HahnSeries Ω ℝ →+ HahnSeries Ω ℝ,
      (∀ l : Λ₀, ζ' l = ζ l) ∧ ∀ l : HahnSeries Ω ℝ, Pos l → Ll (ζ' l) l := by
  let p : HahnSeries Ω ℝ →ₗ.[ℤ] HahnSeries Ω ℝ :=
    { domain := AddSubgroup.toIntSubmodule Λ₀
      toFun :=
        { toFun := fun z => ζ ⟨z.1, z.2⟩
          map_add' := fun a b => map_add ζ ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
          map_smul' := fun k a => map_zsmul ζ k ⟨a.1, a.2⟩ } }
  have hp : Small p := fun z ω hV => small_of_hyp Λ₀ ζ hζ ⟨z.1, z.2⟩ ω hV
  obtain ⟨q, hpq, hqtop, hqs⟩ := exists_total p hp
  have hmem : ∀ l : HahnSeries Ω ℝ, l ∈ q.domain := fun l => by rw [hqtop]; exact Submodule.mem_top
  refine ⟨AddMonoidHom.mk' (fun l => q ⟨l, hmem l⟩) (fun a b => q.map_add ⟨a, hmem a⟩ ⟨b, hmem b⟩),
    ?_, ?_⟩
  · intro l
    have : p ⟨l.1, l.2⟩ = q ⟨l.1, hmem l.1⟩ := hpq.2 rfl
    exact this.symm
  · intro l hl
    exact ll_of_small (fun ω hV => hqs ⟨l, hmem l⟩ ω hV) hl

end Mo244982Proof

theorem OMA.solution : type_of% @OMA.S_mo_244982.main := by
  intro Ω _ Λ₀ ζ hζ
  exact Mo244982Proof.final Ω Λ₀ ζ hζ
