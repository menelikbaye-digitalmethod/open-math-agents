import FormalConjectures.ErdosProblems.«949»

/-!
# Translation and reflection fibers of sum-free sets

A large set of points outside S whose two translates by +t and -t lie in S gives an
explicit witness: any sum of two of these points is a sum of two points of S.
A second witness is obtained by reflecting a large symmetric part of S through a
center in S. These arguments require no measure or category hypothesis.

For all remaining sets, if the nonzero translation fibers of S have a common
cardinality bound below the continuum away from a small exceptional set of shifts,
two translates suffice to find continuum
many points with no diagonal obstruction. The graph of remaining obstructions has
uniformly small neighborhoods, so a maximal independent set has size continuum.

The residual cases separate continuum many nonzero shifts with continuum-sized
fibers from the case where fewer shifts attain that cardinality but every smaller
bound is exceeded by continuum many shifts. The latter can occur only when the
continuum is a limit cardinal.
-/

-- Credit: @jangsa

namespace OMA.R_Erdos949_erdos_949_R2

open Cardinal
open scoped Pointwise

/-- Continuum many nonzero translations have continuum-sized fibers. -/
def H1 : Prop :=
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
    (∀ t : ℝ, #{x : ℝ | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S} < 𝔠) →
    (∀ s ∈ S, #{x : ℝ | x ∈ S ∧ 2 * s - x ∈ S} < 𝔠) →
    (#{d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠} = 𝔠) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- Fewer than continuum fibers attain the continuum, yet every smaller bound is exceeded
by continuum many nonzero translation fibers. -/
def H2 : Prop :=
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
    (∀ t : ℝ, #{x : ℝ | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S} < 𝔠) →
    (∀ s ∈ S, #{x : ℝ | x ∈ S ∧ 2 * s - x ∈ S} < 𝔠) →
    (#{d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠} < 𝔠) →
    (∀ κ < 𝔠, #{d : ℝ | d ≠ 0 ∧ κ < #{x : ℝ | x ∈ S ∧ x + d ∈ S}} = 𝔠) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

lemma continuum_upper (X : Set ℝ) : #X ≤ 𝔠 := by
  simpa only [mk_real] using mk_set_le X

lemma continuum_diff (X Y : Set ℝ) (hX : #X = 𝔠) (hY : #Y < 𝔠) :
    #(X \ Y : Set ℝ) = 𝔠 := by
  apply (continuum_upper _).eq_of_not_lt
  intro hsmall
  have hsub : X ⊆ (X \ Y) ∪ Y := by
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inr hy
    · exact Or.inl ⟨hx, hy⟩
  have hlt := (mk_le_mk_of_subset hsub).trans_lt
    ((mk_union_le (X \ Y) Y).trans_lt
      (add_lt_of_lt aleph0_le_continuum hsmall hY))
  exact (lt_irrefl 𝔠) (hX ▸ hlt)

lemma separated_midpoints (S : Set ℝ) (hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (t : ℝ) (h : #{x : ℝ | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S} = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  refine ⟨{x | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S}, fun _ hx => hx.1, h, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hs := hsf (a - t) ha.2.1 (b + t) hb.2.2
  rwa [show a - t + (b + t) = a + b by ring] at hs

lemma reflected_fiber (S : Set ℝ) (hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (s : ℝ) (hs : s ∈ S) (h : #{x : ℝ | x ∈ S ∧ 2 * s - x ∈ S} = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  let X : Set ℝ := {x | x ∈ S ∧ 2 * s - x ∈ S}
  refine ⟨(fun x : ℝ => s - x) '' X, ?_, (mk_image_eq sub_right_injective).trans h, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hxS
    apply hsf (s - x) hxS x hx.1
    rwa [show (s - x) + x = s by ring]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ hsum
    apply hsf ((s - x) + (s - y)) hsum x hx.1
    rw [show (s - x) + (s - y) + x = 2 * s - y by ring]
    exact hy.2

/-- One uniform bound suffices for the cardinal argument, even at a singular continuum. -/
lemma independent_of_bounded_rows (X : Set ℝ) (R : ℝ → ℝ → Prop) (hX : #X = 𝔠)
    (symm : ∀ {a b}, R a b → R b a) (hdiag : ∀ x ∈ X, ¬ R x x)
    (κ : Cardinal) (hκ : κ < 𝔠) (hrow : ∀ x ∈ X, #{y : ℝ | y ∈ X ∧ R x y} ≤ κ) :
    ∃ A ⊆ X, #A = 𝔠 ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ R a b := by
  let C : Set (Set ℝ) := {B | B ⊆ X ∧ ∀ a ∈ B, ∀ b ∈ B, ¬ R a b}
  have hchain : ∀ D ⊆ C, IsChain (· ⊆ ·) D →
      ∃ ub ∈ C, ∀ s ∈ D, s ⊆ ub := by
    intro D hD hc
    refine ⟨⋃₀ D, ⟨?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · rintro x ⟨B, hB, hx⟩
      exact (hD hB).1 hx
    · rintro a ⟨B, hB, ha⟩ b ⟨B', hB', hb⟩
      obtain ⟨E, hE, hBE, hB'E⟩ := hc.directedOn B hB B' hB'
      exact (hD hE).2 a (hBE ha) b (hB'E hb)
  obtain ⟨A, ⟨hAX, hA⟩, hmax⟩ := zorn_subset C hchain
  let N (a : ℝ) : Set ℝ := {y | y ∈ X ∧ R a y}
  have hcover : X ⊆ A ∪ ⋃ a ∈ A, N a := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    right
    by_contra hno
    have hN (a : ℝ) (ha : a ∈ A) : ¬ R a x := fun h =>
      hno (Set.mem_iUnion₂.mpr ⟨a, ha, hx, h⟩)
    have hadm : insert x A ∈ C := by
      refine ⟨Set.insert_subset hx hAX, ?_⟩
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hdiag _ hx
      · exact fun h => hN b hb (symm h)
      · exact hN a ha
      · exact hA a ha b hb
    exact hxA (hmax hadm (Set.subset_insert x A) (Set.mem_insert x A))
  refine ⟨A, hAX, (continuum_upper A).eq_of_not_lt ?_, hA⟩
  intro hsmall
  have hbound : #(A ∪ ⋃ a ∈ A, N a : Set ℝ) ≤ #A + #A * κ := by
    refine (mk_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (mk_biUnion_le N A).trans
      (mul_le_mul' le_rfl (ciSup_le' fun a => hrow a (hAX a.property)))
  have hlt := (mk_le_mk_of_subset hcover).trans_lt (hbound.trans_lt
    (add_lt_of_lt aleph0_le_continuum hsmall (mul_lt_of_lt aleph0_le_continuum hsmall hκ)))
  exact (lt_irrefl 𝔠) (hX ▸ hlt)

lemma bounded_translation_fibers (S : Set ℝ) (hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (κ : Cardinal) (hκ : κ < 𝔠) (E : Set ℝ) (hE : #E < 𝔠)
    (hf : ∀ d : ℝ, d ≠ 0 → d ∉ E → #{x : ℝ | x ∈ S ∧ x + d ∈ S} ≤ κ) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  let R (a b : ℝ) := a + b ∈ S
  have hsymm : ∀ {a b}, R a b → R b a := by
    intro a b h
    simpa only [R, add_comm b a] using h
  rcases (continuum_upper S).lt_or_eq with hsmall | hbig
  · let Y : Set ℝ := S ∪ (fun x : ℝ => x / 2) '' S
    have hY : #Y < 𝔠 :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hsmall
        (mk_image_le.trans_lt hsmall))
    let X : Set ℝ := Set.univ \ Y
    have hX : #X = 𝔠 := continuum_diff Set.univ Y (by simp [mk_real]) hY
    have hdiag (x : ℝ) (hx : x ∈ X) : ¬ R x x := by
      intro hr
      exact hx.2 (Or.inr ⟨x + x, hr, by ring⟩)
    have hrow (x : ℝ) : #{y : ℝ | y ∈ X ∧ R x y} ≤ #S := by
      calc
        _ = #((fun y : ℝ => x + y) '' {y : ℝ | y ∈ X ∧ R x y}) :=
          (mk_image_eq (add_right_injective x)).symm
        _ ≤ #S := mk_le_mk_of_subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
    obtain ⟨A, hAX, hA, hi⟩ := independent_of_bounded_rows X R hX hsymm hdiag
      #S hsmall (fun x _ => hrow x)
    refine ⟨A, fun x hx hxS => (hAX hx).2 (Or.inl hxS), hA, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hi a ha b hb
  · have hSinf : S.Infinite :=
      Set.infinite_coe_iff.mp (aleph0_le_mk_iff.mp (aleph0_le_continuum.trans_eq hbig.symm))
    have hE0 : #(insert 0 E : Set ℝ) < 𝔠 := by
      rw [← Set.singleton_union]
      exact (mk_union_le _ _).trans_lt
        (add_lt_of_lt aleph0_le_continuum (by simp; exact one_lt_aleph0.trans_le aleph0_le_continuum) hE)
    obtain ⟨s, hs⟩ := hSinf.nonempty
    let T : Set ℝ := {t | 2 * (t - s) ∈ insert 0 E}
    have hT : #T < 𝔠 := by
      let f (t : ℝ) := 2 * (t - s)
      have hfi : Function.Injective f := fun a b he => by dsimp [f] at he; linarith
      have hsub : f '' T ⊆ insert 0 E := by rintro _ ⟨t, ht, rfl⟩; exact ht
      have hle := mk_le_mk_of_subset hsub
      rw [mk_image_eq hfi] at hle
      exact hle.trans_lt hE0
    have hST : #(S \ T : Set ℝ) = 𝔠 := continuum_diff S T hbig hT
    have hSTinf : (S \ T).Infinite :=
      Set.infinite_coe_iff.mp (aleph0_le_mk_iff.mp (aleph0_le_continuum.trans_eq hST.symm))
    obtain ⟨t, ht, htn⟩ := hSTinf.nonempty
    let G (u : ℝ) : Set ℝ := {x | x ∈ S ∧ (x + u) + (x + u) ∉ S}
    have hgood : ∃ u ∈ S, #(G u) = 𝔠 := by
      by_contra! h
      have hslt := (continuum_upper (G s)).lt_of_ne (h s hs)
      have htlt := (continuum_upper (G t)).lt_of_ne (h t ht)
      let B : Set ℝ := S \ (G s ∪ G t)
      have hB : #B = 𝔠 := continuum_diff S (G s ∪ G t) hbig
        ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hslt htlt))
      let d : ℝ := 2 * (t - s)
      have hd0 : d ≠ 0 := fun he => htn (Or.inl he)
      have hdE : d ∉ E := fun he => htn (Or.inr he)
      let f (x : ℝ) := (x + s) + (x + s)
      have hfi : Function.Injective f := fun x y he => by dsimp [f] at he; linarith
      have hsub : f '' B ⊆ {x : ℝ | x ∈ S ∧ x + d ∈ S} := by
        rintro _ ⟨x, hx, rfl⟩
        have h1 : f x ∈ S := by
          by_contra hno
          exact hx.2 (Or.inl ⟨hx.1, hno⟩)
        have h2 : (x + t) + (x + t) ∈ S := by
          by_contra hno
          exact hx.2 (Or.inr ⟨hx.1, hno⟩)
        refine ⟨h1, ?_⟩
        convert h2 using 1
        dsimp [f, d]
        ring
      have hle := (mk_le_mk_of_subset hsub).trans (hf d hd0 hdE)
      rw [mk_image_eq hfi, hB] at hle
      exact (not_le_of_gt hκ) hle
    obtain ⟨u, hu, hGu⟩ := hgood
    let D : Set ℝ := (fun d : ℝ => d - 2 * u) '' insert 0 E
    have hD : #D < 𝔠 := mk_image_le.trans_lt hE0
    let B : Set ℝ := G u \ D
    have hB : #B = 𝔠 := continuum_diff _ _ hGu hD
    let X : Set ℝ := (fun x : ℝ => x + u) '' B
    have hX : #X = 𝔠 := (mk_image_eq (add_left_injective u)).trans hB
    have hdiag (x : ℝ) (hx : x ∈ X) : ¬ R x x := by
      obtain ⟨a, ha, rfl⟩ := hx
      exact ha.1.2
    have hrow (x : ℝ) (hx : x ∈ X) : #{y : ℝ | y ∈ X ∧ R x y} ≤ κ := by
      obtain ⟨a, ha, rfl⟩ := hx
      let d := a + 2 * u
      have hd : d ∉ insert 0 E := by
        intro he
        exact ha.2 ⟨d, he, by dsimp [d]; ring⟩
      have hd0 : d ≠ 0 := fun he => hd (Or.inl he)
      have hdE : d ∉ E := fun he => hd (Or.inr he)
      let f (y : ℝ) := y - u
      have hsub : f '' {y : ℝ | y ∈ X ∧ R (a + u) y} ⊆
          {y : ℝ | y ∈ S ∧ y + d ∈ S} := by
        rintro _ ⟨_, ⟨⟨b, hb, rfl⟩, hr⟩, rfl⟩
        have hfb : f (b + u) = b := by dsimp [f]; ring
        rw [hfb]
        refine ⟨hb.1.1, ?_⟩
        change (a + u) + (b + u) ∈ S at hr
        convert hr using 1
        dsimp [d]
        ring
      have hfi : Function.Injective f := fun x y e => by dsimp [f] at e; linarith
      rw [← mk_image_eq (s := {y : ℝ | y ∈ X ∧ R (a + u) y}) hfi]
      exact (mk_le_mk_of_subset hsub).trans (hf d hd0 hdE)
    obtain ⟨A, hAX, hA, hi⟩ := independent_of_bounded_rows X R hX hsymm hdiag κ hκ hrow
    refine ⟨A, ?_, hA, ?_⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hAX hx
      exact hsf b hb.1.1 u hu
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hi a ha b hb

theorem main : H1 → H2 → type_of% @Erdos949.erdos_949 := by
  intro h₁ h₂ S hsf
  by_cases hm : ∀ t : ℝ, #{x : ℝ | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S} < 𝔠
  · by_cases hr : ∀ s ∈ S, #{x : ℝ | x ∈ S ∧ 2 * s - x ∈ S} < 𝔠
    · let E (κ : Cardinal) : Set ℝ := {d | d ≠ 0 ∧ κ < #{x : ℝ | x ∈ S ∧ x + d ∈ S}}
      by_cases hb : ∃ κ < 𝔠, #(E κ) < 𝔠
      · obtain ⟨κ, hκ, hE⟩ := hb
        exact bounded_translation_fibers S hsf κ hκ (E κ) hE
          (fun d h0 hno => le_of_not_gt (fun hlt => hno ⟨h0, hlt⟩))
      · let L : Set ℝ := {d | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠}
        rcases (continuum_upper L).lt_or_eq with hL | hL
        · apply h₂ S hsf hm hr hL
          intro κ hκ
          exact (continuum_upper (E κ)).antisymm (le_of_not_gt (fun hl => hb ⟨κ, hκ, hl⟩))
        · exact h₁ S hsf hm hr hL
    · push Not at hr
      obtain ⟨s, hs, hlarge⟩ := hr
      exact reflected_fiber S hsf s hs ((continuum_upper _).antisymm hlarge)
  · push Not at hm
    obtain ⟨t, hlarge⟩ := hm
    exact separated_midpoints S hsf t ((continuum_upper _).antisymm hlarge)

end OMA.R_Erdos949_erdos_949_R2
