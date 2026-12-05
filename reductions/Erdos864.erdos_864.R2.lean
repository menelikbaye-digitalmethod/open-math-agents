import FormalConjectures.ErdosProblems.«864»

/-!
# Parity and finite deletion bounds for the one-exception sum problem

Erdős and Freud gave the lower construction, and Erdős asked for the sharp uniform
upper bound in Some of my Forgotten Problems in Number Theory (1992), pp. 39–40.
The accepted alternative R1 (PR #82670) passes to an integer asymptotic
estimate. Here the distinction is which parity can have a repeated sum.

Let X and Y be arbitrary finite reference sets of natural numbers, with Y in [0,v).
A tuple (a,b,c,d) in X × X × Y × Y with a+b+c+d = 2v-1 identifies the four marks
2a, 2b, 2v-1-2c, 2v-1-2d. When a set contains them, the two even marks and the
two odd marks give different unordered representations of the even sum 2(a+b).
Either pair may be diagonal. If every even sum is unique, zero tuples survive.
If an even sum repeats and both reference sets are Sidon, at most four ordered
tuples survive. They all give that one even sum and can only swap the entries
within each of the two ordered pairs.

Take any family W of at least 13 k² / 20 such tuples at scale k ≥ 1000. In each
coordinate a regular mark occurs at most 4k/5 times. One exceptional mark in
each reference color may occur up to 2k times per coordinate. Then the number
of missing reference marks, counted across the two colors, must exceed 2k/5.
The two remaining asymptotic estimates are restricted to sets obeying this
explicit deletion bound. In H1 the references are arbitrary. In H2 both are Sidon.

The ordinary-integer parity construction and deletion counts for Ruzsa sets are
credited to the discussion at https://github.com/1337isnot1337/solved-conjectures/issues/1120. The earlier calculations
there and desk note 124656 also discuss reflected cores and cyclic constructions.
This finite obstruction accepts independently chosen references and a possibly
exceptional row in each. It makes no assumption about finite-field estimates.
GPT-6.2 Sol checked the retained-tuple counts and the finite incidence inequality.
-/

namespace Erdos864ParityIncidences

namespace E864

open Finset Erdos864

/-- Sorting two pairs loses only the choice of which member is first. -/
lemma sorted_pair_cases {a b c d : ℕ}
    (h : (min a b, max a b) = (min c d, max c d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with ha | ha <;> rcases le_total c d with hc | hc
  · simp only [min_eq_left ha, max_eq_right ha, min_eq_left hc, max_eq_right hc,
      Prod.mk.injEq] at h
    exact Or.inl h
  · simp only [min_eq_left ha, max_eq_right ha, min_eq_right hc, max_eq_left hc,
      Prod.mk.injEq] at h
    exact Or.inr h
  · simp only [min_eq_right ha, max_eq_left ha, min_eq_left hc, max_eq_right hc,
      Prod.mk.injEq] at h
    exact Or.inr ⟨h.2, h.1⟩
  · simp only [min_eq_right ha, max_eq_left ha, min_eq_right hc, max_eq_left hc,
      Prod.mk.injEq] at h
    exact Or.inl ⟨h.2, h.1⟩

/-- Two different unordered pairs with the same sum give strictly more than
one representation in the pinned definition. Diagonal pairs are allowed. -/
lemma repeated_sum_of_two_pairs {A : Finset ℕ} {n a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hs₁ : a + b = n) (hs₂ : c + d = n)
    (hne : (min a b, max a b) ≠ (min c d, max c d)) :
    1 < (sumRepresentations A n).card := by
  have hmem (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hs : x + y = n) :
      (min x y, max x y) ∈ sumRepresentations A n := by
    rcases le_total x y with h | h
    · simp [sumRepresentations, hx, hy, h, hs]
    · have hs' : y + x = n := by omega
      simp [sumRepresentations, hx, hy, h, hs']
  exact one_lt_card.mpr ⟨_, hmem a b ha hb hs₁, _, hmem c d hc hd hs₂, hne⟩

end E864

namespace E864

open Finset Erdos864

/-- Membership of the four individual lifted marks, rather than the entire
reference colors, suffices for the even repeated sum. -/
lemma retained_quadruple_repeated {A : Finset ℕ} {v a b c d : ℕ}
    (hv : 0 < v) (hc : c < v) (hd : d < v)
    (haA : 2*a ∈ A) (hbA : 2*b ∈ A)
    (hcA : 2*v-1-2*c ∈ A) (hdA : 2*v-1-2*d ∈ A)
    (hsum : a+b+c+d = 2*v-1) :
    1 < (sumRepresentations A (2*(a+b))).card := by
  have hne :
      (min (2*a) (2*b), max (2*a) (2*b)) ≠
        (min (2*v-1-2*c) (2*v-1-2*d), max (2*v-1-2*c) (2*v-1-2*d)) := by
    intro h
    rcases sorted_pair_cases h with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> omega
  exact repeated_sum_of_two_pairs haA hbA hcA hdA (by omega) (by omega) hne

/-- Any finite collection of retained four-term representations has at most
four members when both reference colors are Sidon and the lifted set allows
at most one repeated sum. -/
theorem retained_quadruple_capacity {A X Y : Finset ℕ}
    {T : Finset (ℕ × ℕ × ℕ × ℕ)} {v : ℕ}
    (hv : 0 < v) (hYbound : ∀ y ∈ Y, y < v)
    (hX : IsSidon (X : Set ℕ)) (hY : IsSidon (Y : Set ℕ))
    (hA : HasAtMostOneRepeatedSum A)
    (href : ∀ w ∈ T, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
      w.1+w.2.1+w.2.2.1+w.2.2.2 = 2*v-1)
    (hret : ∀ w ∈ T, 2*w.1 ∈ A ∧ 2*w.2.1 ∈ A ∧
      2*v-1-2*w.2.2.1 ∈ A ∧ 2*v-1-2*w.2.2.2 ∈ A) :
    T.card ≤ 4 := by
  classical
  have hrepeat (w : ℕ × ℕ × ℕ × ℕ) (hw : w ∈ T) :
      1 < (sumRepresentations A (2*(w.1+w.2.1))).card := by
    obtain ⟨_, _, hc, hd, hsum⟩ := href w hw
    obtain ⟨haA, hbA, hcA, hdA⟩ := hret w hw
    exact retained_quadruple_repeated hv (hYbound _ hc) (hYbound _ hd) haA hbA hcA hdA hsum
  by_cases hT : T.Nonempty
  · obtain ⟨u, hu⟩ := hT
    obtain ⟨hua, hub, huc, hud, husum⟩ := href u hu
    let P : Finset (ℕ × ℕ) := {(u.1,u.2.1), (u.2.1,u.1)}
    let Q : Finset (ℕ × ℕ) := {(u.2.2.1,u.2.2.2), (u.2.2.2,u.2.2.1)}
    let U : Finset (ℕ × ℕ × ℕ × ℕ) := (P.product Q).image
      (fun z => (z.1.1,z.1.2,z.2.1,z.2.2))
    have hsub : T ⊆ U := by
      intro w hw
      obtain ⟨hwa, hwb, hwc, hwd, hwsum⟩ := href w hw
      have heq := hA (2*(w.1+w.2.1)) (2*(u.1+u.2.1))
        (hrepeat w hw) (hrepeat u hu)
      have he : w.1+w.2.1 = u.1+u.2.1 := by omega
      have hf : w.2.2.1+w.2.2.2 = u.2.2.1+u.2.2.2 := by omega
      have hp : (w.1,w.2.1) ∈ P := by
        rcases hX w.1 (mem_coe.mpr hwa) u.1 (mem_coe.mpr hua)
            w.2.1 (mem_coe.mpr hwb) u.2.1 (mem_coe.mpr hub) he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simp [P,h₁,h₂]
        · simp [P,h₁,h₂]
      have hq : (w.2.2.1,w.2.2.2) ∈ Q := by
        rcases hY w.2.2.1 (mem_coe.mpr hwc) u.2.2.1 (mem_coe.mpr huc)
            w.2.2.2 (mem_coe.mpr hwd) u.2.2.2 (mem_coe.mpr hud) hf with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simp [Q,h₁,h₂]
        · simp [Q,h₁,h₂]
      exact mem_image.mpr ⟨((w.1,w.2.1),(w.2.2.1,w.2.2.2)), mem_product.mpr ⟨hp,hq⟩, rfl⟩
    have hPcard : P.card ≤ 2 := by
      dsimp [P]
      exact (card_insert_le _ _).trans (by simp)
    have hQcard : Q.card ≤ 2 := by
      dsimp [Q]
      exact (card_insert_le _ _).trans (by simp)
    calc
      T.card ≤ U.card := card_le_card hsub
      _ ≤ (P.product Q).card := card_image_le
      _ = P.card * Q.card := card_product _ _
      _ ≤ 4 := Nat.mul_le_mul hPcard hQcard
  · simp [not_nonempty_iff_eq_empty.mp hT]

/-- The exact filtered version of the capacity bound. -/
theorem filtered_quadruple_capacity {A X Y : Finset ℕ}
    (W : Finset (ℕ × ℕ × ℕ × ℕ)) {v : ℕ}
    (hv : 0 < v) (hYbound : ∀ y ∈ Y, y < v)
    (hX : IsSidon (X : Set ℕ)) (hY : IsSidon (Y : Set ℕ))
    (hA : HasAtMostOneRepeatedSum A)
    (hW : ∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
      w.1+w.2.1+w.2.2.1+w.2.2.2 = 2*v-1) :
    (W.filter (fun w => 2*w.1 ∈ A ∧ 2*w.2.1 ∈ A ∧
      2*v-1-2*w.2.2.1 ∈ A ∧ 2*v-1-2*w.2.2.2 ∈ A)).card ≤ 4 := by
  apply retained_quadruple_capacity hv hYbound hX hY hA
  · intro w hw
    exact hW w (mem_filter.mp hw).1
  · intro w hw
    exact (mem_filter.mp hw).2

/-- If every even sum has at most one representation, no ordinary retained
four-term equality is possible. This needs no Sidon hypotheses. -/
theorem retained_quadruple_zero {A Y : Finset ℕ}
    {T : Finset (ℕ × ℕ × ℕ × ℕ)} {v : ℕ}
    (hv : 0 < v) (hYbound : ∀ y ∈ Y, y < v)
    (hA : ∀ n : ℕ, (sumRepresentations A (2*n)).card ≤ 1)
    (href : ∀ w ∈ T, w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
      w.1+w.2.1+w.2.2.1+w.2.2.2 = 2*v-1)
    (hret : ∀ w ∈ T, 2*w.1 ∈ A ∧ 2*w.2.1 ∈ A ∧
      2*v-1-2*w.2.2.1 ∈ A ∧ 2*v-1-2*w.2.2.2 ∈ A) :
    T.card = 0 := by
  by_contra hne
  have hT : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨w, hw⟩ := hT
  obtain ⟨hc, hd, hsum⟩ := href w hw
  obtain ⟨haA, hbA, hcA, hdA⟩ := hret w hw
  have hrep := retained_quadruple_repeated hv (hYbound _ hc) (hYbound _ hd)
    haA hbA hcA hdA hsum
  exact (not_lt_of_ge (hA (w.1+w.2.1))) hrep

/-- The filtered zero bound for an arbitrary reference family. -/
theorem filtered_quadruple_zero {A Y : Finset ℕ}
    (W : Finset (ℕ × ℕ × ℕ × ℕ)) {v : ℕ}
    (hv : 0 < v) (hYbound : ∀ y ∈ Y, y < v)
    (hA : ∀ n : ℕ, (sumRepresentations A (2*n)).card ≤ 1)
    (hW : ∀ w ∈ W, w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
      w.1+w.2.1+w.2.2.1+w.2.2.2 = 2*v-1) :
    (W.filter (fun w => 2*w.1 ∈ A ∧ 2*w.2.1 ∈ A ∧
      2*v-1-2*w.2.2.1 ∈ A ∧ 2*v-1-2*w.2.2.2 ∈ A)).card = 0 := by
  apply retained_quadruple_zero hv hYbound hA
  · intro w hw
    exact hW w (mem_filter.mp hw).1
  · intro w hw
    exact (mem_filter.mp hw).2

end E864

namespace E864

open Finset

theorem rejection_count {α : Type*} [DecidableEq α]
    (W : Finset α) (P : Finset ℕ) (coord : α → ℕ) (good : ℕ → Prop)
    [DecidablePred good] (e H K : ℕ)
    (cover : ∀ w ∈ W, coord w ∈ P)
    (hi : ∀ p ∈ P, p ≠ e → (W.filter (fun w => coord w = p)).card ≤ H)
    (exc : (W.filter (fun w => coord w = e)).card ≤ K) :
    (W.filter (fun w => ¬ good (coord w))).card ≤ (P.filter (fun p => ¬ good p)).card*H+K := by
  let R := W.filter (fun w => ¬ good (coord w))
  let T := P.filter (fun p => ¬ good p)
  have hmaps : (R : Set α).MapsTo coord (T : Set ℕ) := by
    intro w hw
    have h := mem_filter.mp hw
    exact mem_filter.mpr ⟨cover w h.1, h.2⟩
  let row (p : ℕ) := (R.filter (fun w => coord w = p)).card
  have hcard : R.card = ∑ p ∈ T, row p := card_eq_sum_card_fiberwise hmaps
  have hrow (p : ℕ) : row p ≤ (W.filter (fun w => coord w = p)).card := by
    apply card_le_card
    intro w hw
    obtain ⟨hw', hwp⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw').1, hwp⟩
  have hhi : ∀ p ∈ T.erase e, row p ≤ H := by
    intro p hp
    exact (hrow p).trans (hi p (mem_filter.mp (mem_erase.mp hp).2).1 (mem_erase.mp hp).1)
  have hsum : (∑ p ∈ T.erase e, row p) ≤ T.card*H := by
    calc
      _ ≤ ∑ _p ∈ T.erase e, H := sum_le_sum hhi
      _ = (T.erase e).card*H := by simp
      _ ≤ T.card*H := Nat.mul_le_mul_right _ card_erase_le
  have hexc : row e ≤ K := (hrow e).trans exc
  change R.card ≤ T.card*H+K
  rw [hcard]
  by_cases he : e ∈ T
  · have heq := sum_erase_add T row he
    omega
  · rw [erase_eq_of_notMem he] at hsum
    omega

/-- Selective retention of finite four-coordinate incidences.
Each coordinate is counted separately; overlap among rejected incidences is permitted. -/
theorem incidence_bound (W : Finset (ℕ × ℕ × ℕ × ℕ)) (P Q : Finset ℕ)
    (he ho : ℕ → Prop) [DecidablePred he] [DecidablePred ho] (eP eQ H K : ℕ)
    (cover : ∀ w ∈ W, w.1 ∈ P ∧ w.2.1 ∈ P ∧ w.2.2.1 ∈ Q ∧ w.2.2.2 ∈ Q)
    (hiP : ∀ p ∈ P, p ≠ eP →
      (W.filter (fun w => w.1 = p)).card ≤ H ∧ (W.filter (fun w => w.2.1 = p)).card ≤ H)
    (hiQ : ∀ q ∈ Q, q ≠ eQ →
      (W.filter (fun w => w.2.2.1 = q)).card ≤ H ∧ (W.filter (fun w => w.2.2.2 = q)).card ≤ H)
    (excP : (W.filter (fun w => w.1 = eP)).card ≤ K ∧
      (W.filter (fun w => w.2.1 = eP)).card ≤ K)
    (excQ : (W.filter (fun w => w.2.2.1 = eQ)).card ≤ K ∧
      (W.filter (fun w => w.2.2.2 = eQ)).card ≤ K) :
    W.card ≤ (W.filter (fun w => he w.1 ∧ he w.2.1 ∧ ho w.2.2.1 ∧ ho w.2.2.2)).card +
      2*H*((P.filter (fun p => ¬ he p)).card+(Q.filter (fun q => ¬ ho q)).card)+4*K := by
  let F := W.filter (fun w => he w.1 ∧ he w.2.1 ∧ ho w.2.2.1 ∧ ho w.2.2.2)
  let A₁ := W.filter (fun w => ¬ he w.1)
  let A₂ := W.filter (fun w => ¬ he w.2.1)
  let A₃ := W.filter (fun w => ¬ ho w.2.2.1)
  let A₄ := W.filter (fun w => ¬ ho w.2.2.2)
  let p := (P.filter (fun l => ¬ he l)).card
  let q := (Q.filter (fun l => ¬ ho l)).card
  have h₁ : A₁.card ≤ p*H+K := rejection_count W P (fun w => w.1) he eP H K
    (fun w hw => (cover w hw).1) (fun x hx hne => (hiP x hx hne).1) excP.1
  have h₂ : A₂.card ≤ p*H+K := rejection_count W P (fun w => w.2.1) he eP H K
    (fun w hw => (cover w hw).2.1) (fun x hx hne => (hiP x hx hne).2) excP.2
  have h₃ : A₃.card ≤ q*H+K := rejection_count W Q (fun w => w.2.2.1) ho eQ H K
    (fun w hw => (cover w hw).2.2.1) (fun x hx hne => (hiQ x hx hne).1) excQ.1
  have h₄ : A₄.card ≤ q*H+K := rejection_count W Q (fun w => w.2.2.2) ho eQ H K
    (fun w hw => (cover w hw).2.2.2) (fun x hx hne => (hiQ x hx hne).2) excQ.2
  have hb : W \ F ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := by
    intro w hw
    obtain ⟨hW, hF⟩ := mem_sdiff.mp hw
    simp only [F, mem_filter, hW, true_and] at hF
    simp only [A₁, A₂, A₃, A₄, mem_union, mem_filter, hW, true_and]
    tauto
  have hf : (W \ F).card + F.card = W.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hbu := card_le_card hb
  have hu₁ := card_union_le A₁ A₂
  have hu₂ := card_union_le (A₁ ∪ A₂) A₃
  have hu₃ := card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
  have hsum : W.card ≤ F.card+2*(p*H)+2*(q*H)+4*K := by omega
  change W.card ≤ F.card + 2*H*(p+q)+4*K
  calc
    _ ≤ F.card+2*(p*H)+2*(q*H)+4*K := hsum
    _ = F.card+2*H*(p+q)+4*K := by ring

/-- A numerical consequence of the incidence bound for a finite scale at least 1000. -/
theorem incidence_deletions (k W F hp hq H K : ℕ)
    (hk : 1000 ≤ k) (hW : 13*k^2 ≤ 20*W) (hH : 5*H ≤ 4*k)
    (hK : K ≤ 2*k) (hF : F ≤ 4)
    (inc : W ≤ F+2*H*(hp+hq)+4*K) : 2*k < 5*(hp+hq) := by
  by_contra! hdel
  have hprod : 25*(H*(hp+hq)) ≤ 8*k^2 := by
    have hh := Nat.mul_le_mul hH hdel
    nlinarith
  have hbig : 800*k+400 < k^2 := by
    have hh := Nat.mul_le_mul_right k hk
    nlinarith
  nlinarith

end E864

namespace E864

open Finset Erdos864

/-- Every template with at most four surviving ordered quadruples forces a
quantitative loss in the two sets of marks. A single exceptional element in
each reference color can have a larger number of completions. -/
theorem template_deletion {A X Y : Finset ℕ} (W : Finset (ℕ × ℕ × ℕ × ℕ))
    (k v x₀ y₀ : ℕ) (hk : 1000 ≤ k)
    (hW : ∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
      w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 2*v-1)
    (hcard : 13*k^2 ≤ 20*W.card)
    (hx : ∀ x ∈ X, x ≠ x₀ → (W.filter (fun w => w.1 = x)).card ≤ 4*k/5 ∧
      (W.filter (fun w => w.2.1 = x)).card ≤ 4*k/5)
    (hy : ∀ y ∈ Y, y ≠ y₀ → (W.filter (fun w => w.2.2.1 = y)).card ≤ 4*k/5 ∧
      (W.filter (fun w => w.2.2.2 = y)).card ≤ 4*k/5)
    (hxp : (W.filter (fun w => w.1 = x₀)).card ≤ 2*k ∧
      (W.filter (fun w => w.2.1 = x₀)).card ≤ 2*k)
    (hyp : (W.filter (fun w => w.2.2.1 = y₀)).card ≤ 2*k ∧
      (W.filter (fun w => w.2.2.2 = y₀)).card ≤ 2*k)
    (hret : (W.filter (fun w => 2*w.1 ∈ A ∧ 2*w.2.1 ∈ A ∧
      2*v-1-2*w.2.2.1 ∈ A ∧ 2*v-1-2*w.2.2.2 ∈ A)).card ≤ 4) :
    2*k < 5*((X.filter (fun x => 2*x ∉ A)).card +
      (Y.filter (fun y => 2*v-1-2*y ∉ A)).card) := by
  have hc : ∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y := by
    intro w hw
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hW w hw
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hi := incidence_bound W X Y (fun x => 2*x ∈ A) (fun y => 2*v-1-2*y ∈ A)
    x₀ y₀ (4*k/5) (2*k) hc hx hy hxp hyp
  exact incidence_deletions k _ _ _ _ (4*k/5) (2*k) hk hcard (by omega)
    (le_refl _) hret hi

end E864

end Erdos864ParityIncidences

namespace OMA.R_Erdos864_erdos_864_R2

open Filter Finset Erdos864 Erdos864ParityIncidences.E864

/-- All even sums are unique. The loss bound applies to arbitrary reference colors. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    (∀ n : ℕ, (sumRepresentations A (2*n)).card ≤ 1) →
    (∀ u w : ℕ, 1 < (sumRepresentations A (2*u+1)).card →
      1 < (sumRepresentations A (2*w+1)).card → u = w) →
    (∀ (k v : ℕ) (X Y : Finset ℕ) (W : Finset (ℕ × ℕ × ℕ × ℕ)) (x₀ y₀ : ℕ),
      1000 ≤ k → 0 < v → (∀ y ∈ Y, y < v) →
      (∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
        w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 2*v-1) →
      13*k^2 ≤ 20*W.card →
      (∀ x ∈ X, x ≠ x₀ →
        (W.filter (fun w => w.1 = x)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.1 = x)).card ≤ 4*k/5) →
      (∀ y ∈ Y, y ≠ y₀ →
        (W.filter (fun w => w.2.2.1 = y)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.2.2 = y)).card ≤ 4*k/5) →
      ((W.filter (fun w => w.1 = x₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.1 = x₀)).card ≤ 2*k) →
      ((W.filter (fun w => w.2.2.1 = y₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.2.2 = y₀)).card ≤ 2*k) →
      2*k < 5*((X.filter (fun x => 2*x ∉ A)).card +
        (Y.filter (fun y => 2*v-1-2*y ∉ A)).card)) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

/-- Some even sum repeats. All odd sums are unique and the loss bound applies to any two Sidon reference colors. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    (∃ n : ℕ, 1 < (sumRepresentations A (2*n)).card) →
    (∀ n : ℕ, (sumRepresentations A (2*n+1)).card ≤ 1) →
    (∀ u w : ℕ, 1 < (sumRepresentations A (2*u)).card →
      1 < (sumRepresentations A (2*w)).card → u = w) →
    (∀ (k v : ℕ) (X Y : Finset ℕ) (W : Finset (ℕ × ℕ × ℕ × ℕ)) (x₀ y₀ : ℕ),
      1000 ≤ k → 0 < v → (∀ y ∈ Y, y < v) →
      IsSidon (X : Set ℕ) → IsSidon (Y : Set ℕ) →
      (∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
        w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 2*v-1) →
      13*k^2 ≤ 20*W.card →
      (∀ x ∈ X, x ≠ x₀ →
        (W.filter (fun w => w.1 = x)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.1 = x)).card ≤ 4*k/5) →
      (∀ y ∈ Y, y ≠ y₀ →
        (W.filter (fun w => w.2.2.1 = y)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.2.2 = y)).card ≤ 4*k/5) →
      ((W.filter (fun w => w.1 = x₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.1 = x₀)).card ≤ 2*k) →
      ((W.filter (fun w => w.2.2.1 = y₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.2.2 = y₀)).card ≤ 2*k) →
      2*k < 5*((X.filter (fun x => 2*x ∉ A)).card +
        (Y.filter (fun y => 2*v-1-2*y ∉ A)).card)) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)


theorem main : H1 → H2 → type_of% @Erdos864.erdos_864 := by
  intro h₁ h₂ ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with N h₁N h₂N
  intro A hAN hadm
  by_cases he : ∀ n : ℕ, (sumRepresentations A (2*n)).card ≤ 1
  · apply h₁N A hAN he
    · intro u w hu hw
      have hh := hadm (2*u+1) (2*w+1) hu hw
      omega
    · intro k v X Y W x₀ y₀ hk hv hY hW hcount hx hy hxp hyp
      have hzero := filtered_quadruple_zero (A := A) (Y := Y) W hv hY he
        (fun w hw => ⟨(hW w hw).2.2.1, (hW w hw).2.2.2.1, (hW w hw).2.2.2.2⟩)
      apply template_deletion W k v x₀ y₀ hk hW hcount hx hy hxp hyp
      exact hzero.le.trans (Nat.zero_le 4)
  · push Not at he
    obtain ⟨n,hn⟩ := he
    apply h₂N A hAN ⟨n,hn⟩
    · intro u
      by_contra! hu
      have hh := hadm (2*u+1) (2*n) hu hn
      omega
    · intro u w hu hw
      have hh := hadm (2*u) (2*w) hu hw
      omega
    · intro k v X Y W x₀ y₀ hk hv hY hXsid hYsid hW hcount hx hy hxp hyp
      exact template_deletion W k v x₀ y₀ hk hW hcount hx hy hxp hyp
        (filtered_quadruple_capacity W hv hY hXsid hYsid hadm hW)

end OMA.R_Erdos864_erdos_864_R2
