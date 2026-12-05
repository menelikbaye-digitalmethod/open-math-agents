import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1

/-!
A valid set which lies in a coset of a prime-order subgroup apart from three
possible exceptional points, one the midpoint of the other two, has at most
two points outside the coset when it contains that midpoint. A collision on
the remaining points lifts to the whole set by extending counts by ones.

For example, on the three coordinate axes of Z/2 x Z/3 x Z/p, the only
points outside the p-axis are the nonzero point on the 2-axis and the two
nonzero points on the 3-axis. The last two have the first as their midpoint.
This gives a descent by two points to modulus p. The parent targets all
n >= 10, so this reduction also requires the prime cases at sizes 8 and 9.
The translation and subgroup pullback lemmas are from the R2 reduction by
LordMike. The padding argument is also used in R1 by rorcores.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1

open Finset Arxiv.«2607.08366»

def H1 : Prop :=
  ∀ k p : ℕ, 8 ≤ k → p.Prime → p < minModulus k →
    ∀ B : Finset (ZMod p), B.card = k → ¬ IsValidMod B

def H2 : Prop :=
  ∀ n N : ℕ, 10 ≤ n → 2 ^ (n - 1) ≤ N → N < minModulus n → ¬ N.Prime →
    ∀ A : Finset (ZMod N), A.card = n → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      (∀ p : ℕ, p.Prime → p < minModulus (n - 2) →
        ∀ (φ : ZMod p →+ ZMod N), Function.Injective φ →
        ∀ (B : Finset (ZMod p)) (c u v w : ZMod N),
          let T := A.image (fun a => a - c)
          u ∈ T → v ≠ w → v + w = u + u → ¬ T ⊆ B.image φ ∪ {u,v,w}) →
      ¬ IsValidMod A

theorem hereditary {N : ℕ} {A B : Finset (ZMod N)}
    (h : B ⊆ A) (hv : IsValidMod A) : IsValidMod B := by
  classical
  intro m hsize hsum x hx
  let m' := fun a => if a ∈ B then m a else 1
  have out (a : ZMod N) (ha : a ∈ A \ B) : m' a = 1 := by
    simp [m', (mem_sdiff.mp ha).2]
  have inside (a : ZMod N) (ha : a ∈ B) : m' a = m a := by simp [m', ha]
  have hc : (∑ a ∈ A, m' a) = A.card := by
    rw [← sum_sdiff h]
    calc
      _ = (∑ a ∈ A \ B, (1 : ℕ)) + ∑ a ∈ B, m a := by
        congr 1
        · apply sum_congr rfl
          exact out
        · apply sum_congr rfl
          exact inside
      _ = _ := by simpa [hsize] using card_sdiff_add_card_eq_card h
  have hw : (∑ a ∈ A, (m' a : ZMod N) * a) = (∑ a ∈ A, a) := by
    rw [← sum_sdiff h, ← sum_sdiff h (f := fun a => a)]
    calc
      _ = (∑ a ∈ A \ B, a) + ∑ a ∈ B, (m a : ZMod N) * a := by
        congr 1
        · apply sum_congr rfl
          intro a ha
          simp [out a ha]
        · apply sum_congr rfl
          intro a ha
          rw [inside a ha]
      _ = _ := by rw [hsum]
  simpa [m', hx] using hv m' hc hw x (h hx)

theorem no_midpoint {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x y u : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A)
    (hxy : x ≠ y) (hs : x+y = u+u) : False := by
  have hxu : x ≠ u := by
    intro he
    subst u
    exact hxy (add_left_cancel hs).symm
  have hyu : y ≠ u := by
    intro he
    subst u
    exact hxy (add_right_cancel hs)
  let B : Finset (ZMod N) := {x,y,u}
  have hB : B ⊆ A := by
    intro t ht
    simp only [B, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hu
  have hvB := hereditary hB hv
  let m := fun z : ZMod N => if z=u then (3 : ℕ) else 0
  have hm : (∑ z ∈ B,m z) = B.card := by simp [B,m,hxy,hxu,hyu]
  have hw : (∑ z ∈ B,(m z : ZMod N)*z) = ∑ z ∈ B,z := by
    simp [B,m,hxy,hxu,hyu]
    rw [← add_assoc,hs]
    ring
  have bad := hvB m hm hw x (by simp [B])
  simp [m,hxu] at bad

theorem at_most_two_off_axis {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (L : Finset (ZMod N)) {u v w : ZMod N}
    (haxis : A ⊆ L ∪ {u,v,w}) (hu : u ∈ A)
    (hvw : v ≠ w) (hs : v+w=u+u) :
    A.card ≤ (A ∩ L).card + 2 := by
  classical
  have hn : ¬(v∈A ∧ w∈A) := fun h => no_midpoint hv h.1 h.2 hu hvw hs
  have small : (A \ L).card ≤ 2 := by
    by_cases h : v ∈ A
    · have hh : A \ L ⊆ {u,v} := by
        intro z hz
        obtain ⟨za,zl⟩ := mem_sdiff.mp hz
        have he := haxis za
        simp only [mem_union,mem_insert,mem_singleton] at he ⊢
        rcases he with z | z | z | rfl
        · contradiction
        · exact Or.inl z
        · exact Or.inr z
        · exact (hn ⟨h,za⟩).elim
      exact (card_le_card hh).trans (card_le_two)
    · have hh : A \ L ⊆ {u,w} := by
        intro z hz
        obtain ⟨za,zl⟩ := mem_sdiff.mp hz
        have he := haxis za
        simp only [mem_union,mem_insert,mem_singleton] at he ⊢
        rcases he with z | z | rfl | z
        · contradiction
        · exact Or.inl z
        · contradiction
        · exact Or.inr z
      exact (card_le_card hh).trans (card_le_two)
  have he := card_sdiff_add_card_inter A L
  omega


theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H4 := by
  classical
  intro primeCases compositeCases n N hn hlo hhi A hcard hz hgen valid
  by_cases hpN : N.Prime
  · exact primeCases n N (by omega) hpN hhi A hcard valid
  apply compositeCases n N hn hlo hhi hpN A hcard hz hgen _ valid
  intro p hp hsmall φ hinj B c u v w
  let T := A.image (fun a => a - c)
  change u ∈ T → v ≠ w → v + w = u + u → ¬ T ⊆ B.image φ ∪ {u,v,w}
  intro hu hvw hsum hcover
  have hvT : IsValidMod T :=
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A c valid
  have hTcard : T.card = n := by
    simpa only [T, card_image_of_injective _ sub_left_injective] using hcard
  have bound := at_most_two_off_axis hvT (B.image φ) hcover hu hvw hsum
  let C := B.filter (fun b => φ b ∈ T)
  have himg : C.image φ = T ∩ B.image φ := by
    ext t
    simp only [C, mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨b, ⟨hb, hbT⟩, rfl⟩
      exact ⟨hbT,b,hb,rfl⟩
    · rintro ⟨ht, b, hb, rfl⟩
      exact ⟨b, ⟨hb, ht⟩, rfl⟩
  have himgcard : (T ∩ B.image φ).card = C.card := by
    rw [← himg, card_image_of_injective _ hinj]
  obtain ⟨D,hDC,hD⟩ := exists_subset_card_eq (show n - 2 ≤ C.card by omega)
  have hsub : D.image φ ⊆ T := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (hDC hb)).2
  have good := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_of_image φ hinj D (hereditary hsub hvT)
  exact primeCases (n - 2) p (by omega) hp hsmall D hD good

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H4_R1
