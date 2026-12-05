import OMAStatements.S_oeis_a126326
import Mathlib

/-!
# Greedy subset sums, products and powers

The first sixteen terms are verified from the original least-excluded-value
definition. A pair of new terms then updates the set of missing subset sums by
adding one permanently missing value and its reflection about the total sum.
The permanent value equals twice an earlier term, so it is already a product.
This leaves only two independent arithmetic questions about an explicit
integer recurrence: absence of subset products and absence of powers.

Source: https://oeis.org/A126326 (Colin Barker's 2019 conjecture).
-/
-- Credit: @masmt555

namespace Mex126326
open Finset

theorem append_value
    (S : Finset ℕ) (v : ℕ) (hv : v ∉ S) (z : ℕ) :
    (∃ U ⊆ insert v S, ∑ i ∈ U, i = z) ↔
      (∃ U ⊆ S, ∑ i ∈ U, i = z) ∨
      ∃ u, (∃ U ⊆ S, ∑ i ∈ U, i = u) ∧ u + v = z := by
  constructor
  · rintro ⟨U, hU, hz⟩
    by_cases h : v ∈ U
    · right
      refine ⟨_, ⟨U.erase v, ?_, rfl⟩, ?_⟩
      · intro y hy
        exact (mem_insert.mp (hU (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
      · rw [sum_erase_add _ _ h, hz]
    · left
      exact ⟨U, fun y hy => (mem_insert.mp (hU hy)).resolve_left (fun he => h (he ▸ hy)), hz⟩
  · rintro (⟨U, hU, hz⟩ | ⟨u, ⟨U,hU,hu⟩, hz⟩)
    · exact ⟨U, hU.trans (subset_insert v S), hz⟩
    · refine ⟨insert v U, insert_subset_insert _ hU, ?_⟩
      rw [sum_insert (fun hvU => hv (hU hvU)), hu]
      omega

theorem complement_value (S : Finset ℕ) (z : ℕ) (hz : z ≤ ∑ i ∈ S, i) :
    (∃ U ⊆ S, ∑ i ∈ U, i = z) ↔
      ∃ U ⊆ S, ∑ i ∈ U, i = (∑ i ∈ S, i) - z := by
  constructor <;> rintro ⟨U,hU,hzU⟩ <;> refine ⟨S \ U, sdiff_subset, ?_⟩ <;>
    have he := Finset.sum_sdiff hU (f := fun i : ℕ => i) <;> omega

/-- A reflected gap can persist in the overlap of two copies precisely when a pair
of old low gaps adds to the overlap width. -/
theorem advance (S H : Finset ℕ) (T D : ℕ)
    (_hT : ∑ i ∈ S, i = T) (hsmall : ∀ h ∈ H, 2*h < T)
    (hD : 2*D < T)
    (hno : ∀ h ∈ H, ∀ u ∈ H, h+u ≠ D) (fresh : T-D ∉ S)
    (old : ∀ z ≤ T, (¬∃ U ⊆ S, ∑ i ∈ U, i = z) ↔ z ∈ H ∨ T-z ∈ H) :
    ∀ z (_ : 2*z ≤ T+(T-D)),
      (¬∃ U ⊆ insert (T-D) S, ∑ i ∈ U, i = z) ↔
      z ∈ H ∨ (T-z ∈ H ∧ D < T-z) := by
  intro z hz
  have zT : z ≤ T := by omega
  rw [append_value _ _ fresh]
  by_cases hlt : z < T-D
  · have hn : ¬ ∃ u, (∃ U ⊆ S, ∑ i ∈ U, i = u) ∧ u+(T-D)=z := by
      rintro ⟨u,_,hu⟩; omega
    simp only [hn, or_false, old z zT]
    have : D < T-z := by omega
    simp [this]
  · have hclear : (∃ U ⊆ S, ∑ i ∈ U, i = z) ∨
          ∃ u, (∃ U ⊆ S, ∑ i ∈ U, i = u) ∧ u+(T-D)=z := by
      by_contra fail
      rw [not_or] at fail
      have h₁ := (old z zT).mp fail.1
      have hu : z-(T-D) ≤ T := by omega
      have hu' : z-(T-D)+(T-D)=z := by omega
      have hc : ¬∃ U ⊆ S, ∑ i ∈ U, i = z-(T-D) := by
        intro hw
        exact fail.2 ⟨_, hw, hu'⟩
      have h₂ := (old _ hu).mp hc
      rcases h₁ with h₁|h₁
      · have := hsmall z h₁; omega
      · rcases h₂ with h₂|h₂
        · have := hno _ h₁ _ h₂; omega
        · have := hsmall _ h₂; omega
    simp only [hclear, not_true_eq_false, false_iff, not_or, not_and]
    constructor
    · intro hh; have := hsmall _ hh; omega
    · omega

theorem reflect_half (S H : Finset ℕ) (T : ℕ)
    (hT : ∑ i ∈ S, i = T) (hsmall : ∀ h ∈ H, 2*h < T)
    (hh : ∀ z (_ : 2*z ≤ T), (¬∃ U ⊆ S, ∑ i ∈ U, i = z) ↔ z ∈ H) :
    ∀ z ≤ T, (¬∃ U ⊆ S, ∑ i ∈ U, i = z) ↔ z ∈ H ∨ T-z ∈ H := by
  intro z hz
  by_cases h : 2*z ≤ T
  · rw [hh _ h]
    have hn : T-z ∉ H := by intro k; have := hsmall _ k; omega
    simp [hn]
  · have he := complement_value S z (hT ▸ hz)
    rw [hT] at he
    rw [he, hh _ (by omega)]
    have hn : z ∉ H := by intro k; have := hsmall _ k; omega
    simp [hn]

theorem append_shift (S : Finset ℕ) (v : ℕ) (fresh : v ∉ S) (z : ℕ) :
    (∃ U ⊆ insert v S, ∑ i ∈ U, i=z) ↔
      (∃ U ⊆ S, ∑ i ∈ U, i=z) ∨ v ≤ z ∧ (∃ U ⊆ S, ∑ i ∈ U, i=z-v) := by
  rw [append_value _ _ fresh]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,hz⟩
    have : z-v = u := by omega
    exact ⟨by omega, this ▸ hu⟩
  · rintro ⟨h,hu⟩; exact ⟨_,hu, by omega⟩

end Mex126326


namespace Mex126326
open Finset

theorem lacunary_pair (S H : Finset ℕ) (e h d : ℕ)
    (he : h < e) (hd : 2*d < h) (dpos : 0 < d) (pos : ∀ a ∈ H, 0 < a)
    (heS : ∀ a ∈ S, a ≤ e) (hh : h ∈ H) (dd : d ∈ H)
    (shape : ∀ a ∈ H, a=h ∨ a=d ∨ 2*a<d)
    (total : ∑ i ∈ S, i = 2*e+h)
    (old : ∀ z ≤ 2*e+h, (¬∃ U ⊆ S, ∑ i ∈ U, i=z) ↔ z∈H ∨ 2*e+h-z∈H) :
    let x := 2*e+h-d
    let y := x+h
    let P := insert x S
    let Q := insert y P
    let J := insert (2*e) H
    (x ∉ S ∧ y ∉ P) ∧ (∑ i ∈ Q, i = 2*y+2*e) ∧
    (∀ z ≤ x, (¬∃ U ⊆ S, ∑ i ∈ U, i=z) ↔ z∈J ∨ z=x) ∧
    (∀ z ≤ y, (¬∃ U ⊆ P, ∑ i ∈ U, i=z) ↔ z∈J ∨ z=y) ∧
    (∀ z ≤ 2*y+2*e, (¬∃ U ⊆ Q, ∑ i ∈ U, i=z) ↔ z∈J ∨ 2*y+2*e-z∈J) := by
  dsimp only
  let T := 2*e+h
  let x := T-d
  let y := x+h
  let P := insert x S
  let J := insert (2*e) H
  change (x ∉ S ∧ y ∉ P) ∧ (∑ i ∈ insert y P, i = 2*y+2*e) ∧
    (∀ z ≤ x, (¬∃ U ⊆ S, ∑ i ∈ U, i=z) ↔ z∈J ∨ z=x) ∧
    (∀ z ≤ y, (¬∃ U ⊆ P, ∑ i ∈ U, i=z) ↔ z∈J ∨ z=y) ∧
    ∀ z ≤ 2*y+2*e, (¬∃ U ⊆ insert y P, ∑ i ∈ U, i=z) ↔ z∈J ∨ 2*y+2*e-z∈J
  have tx : T-d=x := rfl
  have tt : T=2*e+h := rfl
  have yy : y=x+h := rfl
  have hx : x ∉ S := by intro hk; have := heS _ hk; omega
  have hy : y ∉ P := by
    intro hk
    rcases mem_insert.mp hk with hk|hk
    · omega
    · have := heS _ hk; omega
  have ptotal : ∑ i ∈ P, i = T+x := by rw [show P=insert x S from rfl, sum_insert hx,total]; omega
  have qtotal : ∑ i ∈ insert y P, i = 2*y+2*e := by rw [sum_insert hy,ptotal]; omega
  have hb : ∀ a ∈ H, a ≤ h := by intro a hh; rcases shape _ hh with q|q|q <;> omega
  have hJ : ∀ a ∈ J, a=2*e ∨ a∈H := by intro a ha; exact mem_insert.mp ha
  have jpos : ∀ a ∈ J, 0 < a := by
    intro a ha; rcases hJ a ha with q|q
    · omega
    · exact pos _ q
  have jb : ∀ a ∈ J, a ≤ 2*e := by
    intro a ha; rcases hJ a ha with q|q
    · omega
    · have := hb _ q; omega
  have first := advance S H T d total (by intro a ha; have := hb _ ha; omega) (by omega)
    (by intro a ha b hb; have := pos a ha; have := pos b hb
        rcases shape a ha with q|q|q <;> rcases shape b hb with q'|q'|q' <;> omega) hx old
  have first' := reflect_half P J (T+x) ptotal (by intro a ha; have := jb _ ha; omega)
    (by intro z hz
        rw [first z hz, show J=insert (2*e) H from rfl, mem_insert]
        constructor
        · rintro (hz|⟨ha,hh⟩)
          · exact Or.inr hz
          · rcases shape _ ha with q|q|q <;> omega
        · rintro (q|q)
          · right; have : T-z=h := by omega
            exact ⟨this ▸ hh, by omega⟩
          · exact Or.inl q)
  have yr : T+x-2*e=y := by omega
  have second := advance P J (T+x) (2*e) ptotal (by intro a ha; have := jb _ ha; omega)
    (by omega) (by
      intro a ha b hb'
      have := jpos _ ha; have := jpos _ hb'
      rcases hJ _ ha with q|q <;> rcases hJ _ hb' with q'|q'
      · omega
      · omega
      · omega
      · have := hb _ q; have := hb _ q'; omega) (yr ▸ hy) first'
  rw [yr] at second
  refine ⟨⟨hx,hy⟩, qtotal, ?_, ?_, ?_⟩
  · intro z hzx
    rw [old z (by omega), show J=insert (2*e) H from rfl, mem_insert]
    constructor
    · rintro (q|q)
      · exact Or.inl (Or.inr q)
      · change T-z∈H at q
        rcases shape _ q with q|q|q <;> omega
    · rintro ((q|q)|q)
      · right; have hh' : 2*e+h-z=h := by omega
        rw [hh']; exact hh
      · exact Or.inl q
      · right; have q' : 2*e+h-z=d := by omega
        rw [q']; exact dd
  · intro z hz
    rw [first' z (by omega)]
    constructor
    · rintro (q|q)
      · exact Or.inl q
      · have := jb _ q; omega
    · rintro (q|q)
      · exact Or.inl q
      · right; have q' : T+x-z=2*e := by omega
        exact q' ▸ mem_insert_self _ _
  · apply reflect_half _ _ _ qtotal (by intro a ha; have := jb _ ha; omega)
    intro z hz
    rw [second z (by omega)]
    constructor
    · rintro (q|⟨q,k⟩)
      · exact q
      · have := jb _ q; omega
    · exact Or.inl

end Mex126326

namespace Mex126326
open Finset
theorem seed0 (z : ℕ) : (∃ U ⊆ (∅ : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 0 := by simp [eq_comm]
set_option maxHeartbeats 2000000 in
theorem seed1 (z : ℕ) : (∃ U ⊆ ({1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 1 := by
  change (∃ U ⊆ insert 1 (∅ : Finset ℕ), ∑ i ∈ U, i = z) ↔ _
  rw [append_shift _ _ (by decide : 1 ∉ (∅ : Finset ℕ)), seed0, seed0]
  omega
set_option maxHeartbeats 2000000 in
theorem seed2 (z : ℕ) : (∃ U ⊆ ({2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 3 := by
  rw [append_shift _ _ (by decide : 2 ∉ ({1} : Finset ℕ)), seed1, seed1]
  omega
set_option maxHeartbeats 2000000 in
theorem seed3 (z : ℕ) : (∃ U ⊆ ({5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 8 ∧ z ≠ 4 := by
  rw [append_shift _ _ (by decide : 5 ∉ ({2, 1} : Finset ℕ)), seed2, seed2]
  omega
set_option maxHeartbeats 2000000 in
theorem seed4 (z : ℕ) : (∃ U ⊆ ({9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 17 ∧ z ≠ 4 ∧ z ≠ 13 := by
  rw [append_shift _ _ (by decide : 9 ∉ ({5, 2, 1} : Finset ℕ)), seed3, seed3]
  omega
set_option maxHeartbeats 2000000 in
theorem seed5 (z : ℕ) : (∃ U ⊆ ({13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 30 ∧ z ≠ 4 ∧ z ≠ 26 := by
  rw [append_shift _ _ (by decide : 13 ∉ ({9, 5, 2, 1} : Finset ℕ)), seed4, seed4]
  omega
set_option maxHeartbeats 2000000 in
theorem seed6 (z : ℕ) : (∃ U ⊆ ({31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 61 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 35 ∧ z ≠ 57 := by
  rw [append_shift _ _ (by decide : 31 ∉ ({13, 9, 5, 2, 1} : Finset ℕ)), seed5, seed5]
  omega
set_option maxHeartbeats 2000000 in
theorem seed7 (z : ℕ) : (∃ U ⊆ ({35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 96 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 92 := by
  rw [append_shift _ _ (by decide : 35 ∉ ({31, 13, 9, 5, 2, 1} : Finset ℕ)), seed6, seed6]
  omega
set_option maxHeartbeats 2000000 in
theorem seed8 (z : ℕ) : (∃ U ⊆ ({92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 188 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 118 ∧ z ≠ 162 ∧ z ≠ 184 := by
  rw [append_shift _ _ (by decide : 92 ∉ ({35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed7, seed7]
  omega
set_option maxHeartbeats 2000000 in
theorem seed9 (z : ℕ) : (∃ U ⊆ ({118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 306 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 280 ∧ z ≠ 302 := by
  rw [append_shift _ _ (by decide : 118 ∉ ({92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed8, seed8]
  omega
set_option maxHeartbeats 2000000 in
theorem seed10 (z : ℕ) : (∃ U ⊆ ({280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 586 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 516 ∧ z ≠ 560 ∧ z ≠ 582 := by
  rw [append_shift _ _ (by decide : 280 ∉ ({118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed9, seed9]
  omega
set_option maxHeartbeats 2000000 in
theorem seed11 (z : ℕ) : (∃ U ⊆ ({516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 1102 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 752 ∧ z ≠ 866 ∧ z ≠ 1032 ∧ z ≠ 1076 ∧ z ≠ 1098 := by
  rw [append_shift _ _ (by decide : 516 ∉ ({280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed10, seed10]
  omega
set_option maxHeartbeats 2000000 in
theorem seed12 (z : ℕ) : (∃ U ⊆ ({752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 1854 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 1504 ∧ z ≠ 1618 ∧ z ≠ 1784 ∧ z ≠ 1828 ∧ z ≠ 1850 := by
  rw [append_shift _ _ (by decide : 752 ∉ ({516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed11, seed11]
  omega
set_option maxHeartbeats 2000000 in
theorem seed13 (z : ℕ) : (∃ U ⊆ ({1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 3472 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 1504 ∧ z ≠ 1968 ∧ z ≠ 3122 ∧ z ≠ 3236 ∧ z ≠ 3402 ∧ z ≠ 3446 ∧ z ≠ 3468 := by
  rw [append_shift _ _ (by decide : 1618 ∉ ({752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed12, seed12]
  omega
set_option maxHeartbeats 2000000 in
theorem seed14 (z : ℕ) : (∃ U ⊆ ({1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 5440 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 1504 ∧ z ≠ 3936 ∧ z ≠ 5090 ∧ z ≠ 5204 ∧ z ≠ 5370 ∧ z ≠ 5414 ∧ z ≠ 5436 := by
  rw [append_shift _ _ (by decide : 1968 ∉ ({1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed13, seed13]
  omega
set_option maxHeartbeats 2000000 in
theorem seed15 (z : ℕ) : (∃ U ⊆ ({5090, 1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 10530 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 1504 ∧ z ≠ 3936 ∧ z ≠ 6594 ∧ z ≠ 9026 ∧ z ≠ 10180 ∧ z ≠ 10294 ∧ z ≠ 10460 ∧ z ≠ 10504 ∧ z ≠ 10526 := by
  rw [append_shift _ _ (by decide : 5090 ∉ ({1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed14, seed14]
  omega
set_option maxHeartbeats 2000000 in
theorem seed16 (z : ℕ) : (∃ U ⊆ ({6594, 5090, 1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i = z) ↔ z ≤ 17124 ∧ z ≠ 4 ∧ z ≠ 26 ∧ z ≠ 70 ∧ z ≠ 236 ∧ z ≠ 350 ∧ z ≠ 1504 ∧ z ≠ 3936 ∧ z ≠ 13188 ∧ z ≠ 15620 ∧ z ≠ 16774 ∧ z ≠ 16888 ∧ z ≠ 17054 ∧ z ≠ 17098 ∧ z ≠ 17120 := by
  rw [append_shift _ _ (by decide : 6594 ∉ ({5090, 1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ)), seed15, seed15]
  omega
theorem seed_gaps : ∀ z ≤ 17124,
    (¬∃ U ⊆ ({6594, 5090, 1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ), ∑ i ∈ U, i=z) ↔
      z∈({4, 26, 70, 236, 350, 1504, 3936} : Finset ℕ) ∨ 17124-z∈({4, 26, 70, 236, 350, 1504, 3936} : Finset ℕ) := by
  intro z hz
  rw [seed16]
  simp only [mem_insert, mem_singleton]
  omega
end Mex126326


namespace Mex126326
open Finset OMA.S_oeis_a126326

theorem mex_eq (L : List ℕ) (x : ℕ) (hx : 0<x) (hm : ¬Covered L x)
    (hl : ∀ z < x, 0<z → Covered L z) : OMA.S_oeis_a126326.next L=x := by
  let S := {z : ℕ | 0<z ∧ ¬Covered L z}
  have hw : x∈S := ⟨hx, hm⟩
  exact le_antisymm (csInf_le (OrderBot.bddBelow S) hw)
    (le_csInf ⟨x,hw⟩ (by intro z h; by_contra! hh; exact h.2 (hl _ hh h.1)))

theorem exact_mex (L : List ℕ) (H : Finset ℕ) (x : ℕ) (hx : 0<x)
   
    (sm : ∀ z ≤ x, (¬∃ U ⊆ L.toFinset, ∑ i ∈ U, i=z) ↔ z∈H ∨ z=x)
    (mul : ¬ ∃ U ⊆ L.toFinset, U.Nonempty ∧ ∏ i ∈ U, i=x)
    (pow : ¬ ∃ u∈L, ∃ k : ℕ, 2≤k ∧ u^k=x)
    (covered : ∀ z∈H, Covered L z) : OMA.S_oeis_a126326.next L=x := by
  apply mex_eq L x hx
  · rintro (⟨U,hU,ne,(hs|hm)⟩|hc)
    · exact ((sm _ le_rfl).mpr (Or.inr rfl)) ⟨U,hU,hs⟩
    · exact mul ⟨U,hU,ne,hm⟩
    · exact pow hc
  · intro z hz pz
    by_cases h : z∈H
    · exact covered _ h
    · have w : ∃ U ⊆ L.toFinset, ∑ i ∈ U, i=z := by
        by_contra hw
        exact ((sm _ hz.le).mp hw).elim h (by omega)
      obtain ⟨U,hu,hs⟩ := w
      refine Or.inl ⟨U,hu,?_,Or.inl hs⟩
      apply Finset.nonempty_iff_ne_empty.mpr
      rintro rfl; simp at hs; omega

theorem covered_mono {L M : List ℕ} (h : L.toFinset ⊆ M.toFinset) {z : ℕ}
    (w : Covered L z) : Covered M z := by
  rcases w with ⟨U,hU,ne,hw⟩|⟨x,hx,k,hk,he⟩
  · exact Or.inl ⟨U,hU.trans h,ne,hw⟩
  · exact Or.inr ⟨x,List.mem_toFinset.mp (h (List.mem_toFinset.mpr hx)), k,hk,he⟩

theorem double_cover (L : List ℕ) (e : ℕ) (h2 : 2 ∈ L) (he : e ∈ L) (big : 2<e) :
    Covered L (2*e) := by
  refine Or.inl ⟨{2,e}, ?_, by simp, Or.inr ?_⟩
  · simp [insert_subset_iff, h2, he]
  · rw [prod_insert (by simp; omega : 2∉({e} : Finset ℕ))]
    simp

theorem computed_not_prod (S : Finset ℕ) (x : ℕ)
    (hl : ∀ U ∈ (S.filter (fun d => d∣x)).powerset, ∏ i ∈ U, i ≠ x) :
    ¬∃ U⊆S, U.Nonempty ∧ ∏ i ∈ U, i=x := by
  rintro ⟨U,hs,_,hu⟩
  apply hl U _ hu
  apply mem_powerset.mpr
  intro i hi
  exact mem_filter.mpr ⟨hs hi, hu ▸ (Finset.dvd_prod_of_mem (fun j : ℕ => j) hi)⟩

theorem computed_not_pow (L : List ℕ) (x : ℕ) (ht : 1<x)
    (hl : ∀ u∈L, ∀ k∈Finset.Icc 2 (Nat.log 2 x), u^k≠x) :
    ¬ ∃ u∈L, ∃ k : ℕ, 2≤k ∧ u^k=x := by
  rintro ⟨u,hu,k,hk,h⟩
  have hbase : 2≤u := by
    by_contra! hlo
    interval_cases u <;> simp_all [zero_pow (by omega : k≠0)] <;> try omega
  exact hl _ hu _ (mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by decide) (h ▸ Nat.pow_le_pow_left hbase _)⟩) h

end Mex126326

namespace Mex126326
open Finset OMA.S_oeis_a126326
private theorem prefix0 : terms 0=[1] := rfl
private theorem mex1 : OMA.S_oeis_a126326.next [1]=2 := by
  apply exact_mex _ (∅ : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1] : List ℕ).toFinset = ({1} : Finset ℕ) by decide, seed1]
    simp
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · simp
private theorem prefix1 : terms 1=[1, 2] := by
  change terms 0 ++ [OMA.S_oeis_a126326.next (terms 0)] = _
  rw [prefix0, mex1]; rfl
private theorem mex2 : OMA.S_oeis_a126326.next [1, 2]=5 := by
  apply exact_mex _ ({4} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2] : List ℕ).toFinset = ({2, 1} : Finset ℕ) by decide, seed2]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
private theorem prefix2 : terms 2=[1, 2, 5] := by
  change terms 1 ++ [OMA.S_oeis_a126326.next (terms 1)] = _
  rw [prefix1, mex2]; rfl
private theorem mex3 : OMA.S_oeis_a126326.next [1, 2, 5]=9 := by
  apply exact_mex _ ({4} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5] : List ℕ).toFinset = ({5, 2, 1} : Finset ℕ) by decide, seed3]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
private theorem prefix3 : terms 3=[1, 2, 5, 9] := by
  change terms 2 ++ [OMA.S_oeis_a126326.next (terms 2)] = _
  rw [prefix2, mex3]; rfl
private theorem mex4 : OMA.S_oeis_a126326.next [1, 2, 5, 9]=13 := by
  apply exact_mex _ ({4} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9] : List ℕ).toFinset = ({9, 5, 2, 1} : Finset ℕ) by decide, seed4]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
private theorem prefix4 : terms 4=[1, 2, 5, 9, 13] := by
  change terms 3 ++ [OMA.S_oeis_a126326.next (terms 3)] = _
  rw [prefix3, mex4]; rfl
private theorem mex5 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13]=31 := by
  apply exact_mex _ ({4, 26} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13] : List ℕ).toFinset = ({13, 9, 5, 2, 1} : Finset ℕ) by decide, seed5]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix5 : terms 5=[1, 2, 5, 9, 13, 31] := by
  change terms 4 ++ [OMA.S_oeis_a126326.next (terms 4)] = _
  rw [prefix4, mex5]; rfl
private theorem mex6 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31]=35 := by
  apply exact_mex _ ({4, 26} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31] : List ℕ).toFinset = ({31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed6]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix6 : terms 6=[1, 2, 5, 9, 13, 31, 35] := by
  change terms 5 ++ [OMA.S_oeis_a126326.next (terms 5)] = _
  rw [prefix5, mex6]; rfl
private theorem mex7 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35]=92 := by
  apply exact_mex _ ({4, 26, 70} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35] : List ℕ).toFinset = ({35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed7]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix7 : terms 7=[1, 2, 5, 9, 13, 31, 35, 92] := by
  change terms 6 ++ [OMA.S_oeis_a126326.next (terms 6)] = _
  rw [prefix6, mex7]; rfl
private theorem mex8 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92]=118 := by
  apply exact_mex _ ({4, 26, 70} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92] : List ℕ).toFinset = ({92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed8]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix8 : terms 8=[1, 2, 5, 9, 13, 31, 35, 92, 118] := by
  change terms 7 ++ [OMA.S_oeis_a126326.next (terms 7)] = _
  rw [prefix7, mex8]; rfl
private theorem mex9 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118]=280 := by
  apply exact_mex _ ({4, 26, 70, 236} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118] : List ℕ).toFinset = ({118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed9]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix9 : terms 9=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280] := by
  change terms 8 ++ [OMA.S_oeis_a126326.next (terms 8)] = _
  rw [prefix8, mex9]; rfl
private theorem mex10 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280]=516 := by
  apply exact_mex _ ({4, 26, 70, 236, 350} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280] : List ℕ).toFinset = ({280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed10]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix10 : terms 10=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516] := by
  change terms 9 ++ [OMA.S_oeis_a126326.next (terms 9)] = _
  rw [prefix9, mex10]; rfl
private theorem mex11 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516]=752 := by
  apply exact_mex _ ({4, 26, 70, 236, 350} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516] : List ℕ).toFinset = ({516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed11]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix11 : terms 11=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752] := by
  change terms 10 ++ [OMA.S_oeis_a126326.next (terms 10)] = _
  rw [prefix10, mex11]; rfl
private theorem mex12 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752]=1618 := by
  apply exact_mex _ ({4, 26, 70, 236, 350, 1504} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752] : List ℕ).toFinset = ({752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed12]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 752} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix12 : terms 12=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618] := by
  change terms 11 ++ [OMA.S_oeis_a126326.next (terms 11)] = _
  rw [prefix11, mex12]; rfl
private theorem mex13 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618]=1968 := by
  apply exact_mex _ ({4, 26, 70, 236, 350, 1504} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618] : List ℕ).toFinset = ({1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed13]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 752} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix13 : terms 13=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968] := by
  change terms 12 ++ [OMA.S_oeis_a126326.next (terms 12)] = _
  rw [prefix12, mex13]; rfl
private theorem mex14 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968]=5090 := by
  apply exact_mex _ ({4, 26, 70, 236, 350, 1504, 3936} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968] : List ℕ).toFinset = ({1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed14]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 752} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 1968} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix14 : terms 14=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090] := by
  change terms 13 ++ [OMA.S_oeis_a126326.next (terms 13)] = _
  rw [prefix13, mex14]; rfl
private theorem mex15 : OMA.S_oeis_a126326.next [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090]=6594 := by
  apply exact_mex _ ({4, 26, 70, 236, 350, 1504, 3936} : Finset ℕ) _ (by decide)
  · intro z hz
    rw [show ([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090] : List ℕ).toFinset = ({5090, 1968, 1618, 752, 516, 280, 118, 92, 35, 31, 13, 9, 5, 2, 1} : Finset ℕ) by decide, seed15]
    simp only [mem_insert, mem_singleton]
    omega
  · apply computed_not_prod; decide +kernel
  · apply computed_not_pow _ _ (by decide); decide +kernel
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
    · exact Or.inl ⟨({2, 13} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 118} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 5, 35} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 752} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
    · exact Or.inl ⟨({2, 1968} : Finset ℕ),by decide,by decide,Or.inr (by decide)⟩
private theorem prefix15 : terms 15=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594] := by
  change terms 14 ++ [OMA.S_oeis_a126326.next (terms 14)] = _
  rw [prefix14, mex15]; rfl
theorem initial_terms : terms 15=[1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594] := prefix15
theorem initial_table : ∀ i : Fin 16, a (i.val+1)=([1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594] : List ℕ)[i.val]! := by
  intro i; fin_cases i <;> simp [a, prefix0, prefix1, prefix2, prefix3, prefix4, prefix5, prefix6, prefix7, prefix8, prefix9, prefix10, prefix11, prefix12, prefix13, prefix14, prefix15]
end Mex126326


namespace Mex126326
open Finset OMA.S_oeis_a126326

theorem evolution (q : ℕ → List ℕ × ℕ × ℕ × ℕ)
    (q0 : q 0=([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594],6594,3936,1504))
    (qs : ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
          q (k+1)=(L++[x,x+h], x+h, 2*e, h))
    (hm : ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
      (¬∃ U⊆L.toFinset, U.Nonempty ∧ ∏ i ∈ U, i=x) ∧
      (¬∃ U⊆(L++[x]).toFinset, U.Nonempty ∧ ∏ i ∈ U,i=x+h))
    (hp : ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
      (¬∃ u∈L, ∃ j : ℕ, 2≤j ∧ u^j=x) ∧
      (¬∃ u∈(L++[x]), ∃ j : ℕ, 2≤j ∧ u^j=x+h)) :
    ∀ k, let (_,e,h,d) := q k; let x:=2*e+h-d
      h<e ∧ 2*d<h ∧ 0<d ∧ a (17+2*k)=x ∧ a (18+2*k)=x+h := by
  let I (L : List ℕ) (e h d : ℕ) : Prop :=
    h<e ∧ 2*d<h ∧ 0<d ∧ 2∈L ∧ e∈L ∧ (∀ a∈L.toFinset, a≤e) ∧
    ∑ i ∈ L.toFinset, i=2*e+h ∧
    ∃ H : Finset ℕ, h∈H ∧ d∈H ∧ (∀ z∈H, 0<z) ∧
      (∀ z∈H, z=h ∨ z=d ∨ 2*z<d) ∧ (∀ z∈H, Covered L z) ∧
      ∀ z ≤ 2*e+h, (¬∃ U⊆L.toFinset, ∑ i ∈ U, i=z) ↔ z∈H ∨ 2*e+h-z∈H
  have init : I [1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594] 6594 3936 1504 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      {4,26,70,236,350,1504,3936},by decide,by decide,by decide,by decide,?_,?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inr ⟨2,by decide,2,by decide,by decide⟩
      · exact Or.inl ⟨{2,13},by decide,by decide,Or.inr (by decide)⟩
      · exact Or.inl ⟨{2,35},by decide,by decide,Or.inr (by decide)⟩
      · exact Or.inl ⟨{2,118},by decide,by decide,Or.inr (by decide)⟩
      · exact Or.inl ⟨{2,5,35},by decide,by decide,Or.inr (by decide)⟩
      · exact Or.inl ⟨{2,752},by decide,by decide,Or.inr (by decide)⟩
      · exact Or.inl ⟨{2,1968},by decide,by decide,Or.inr (by decide)⟩
    · rw [show ([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594] : List ℕ).toFinset =
         ({6594,5090,1968,1618,752,516,280,118,92,35,31,13,9,5,2,1} : Finset ℕ) by decide]
      exact seed_gaps
  have step (k : ℕ) (L : List ℕ) (e h d : ℕ) (eq : q k=(L,e,h,d)) (inv : I L e h d) :
      let x:=2*e+h-d; let y:=x+h
      OMA.S_oeis_a126326.next L=x ∧ OMA.S_oeis_a126326.next (L++[x])=y ∧
      I (L++[x,y]) y (2*e) h := by
    let x:=2*e+h-d
    let y:=x+h
    rcases inv with ⟨he,hd,pd,in2,ine,bd,tot,H,memh,memd,pos,shape,cov,holes⟩
    have m := hm k; have pw := hp k
    rw [eq] at m pw
    dsimp only at m pw
    obtain ⟨⟨_,_⟩,nextsum,sm1,sm2,newholes⟩ :=
      lacunary_pair L.toFinset H e h d he hd pd pos bd memh memd shape tot holes
    have s1 : (L++[x]).toFinset = insert x L.toFinset := by ext; simp [or_comm]
    have s2 : (L++[x,y]).toFinset = insert y (insert x L.toFinset) := by ext; simp [or_comm, or_left_comm, or_assoc]
    have sml : ∀ z∈(insert (2*e) H), Covered L z := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hi
      · exact double_cover L e in2 ine (by omega)
      · exact cov _ hi
    have grow : L.toFinset ⊆ (L++[x]).toFinset := by rw [s1]; exact subset_insert _ _
    have grow2 : L.toFinset ⊆ (L++[x,y]).toFinset := by
      rw [s2]; exact (subset_insert _ _).trans (subset_insert _ _)
    have xx : x=2*e+h-d := rfl
    have yy : y=x+h := rfl
    refine ⟨exact_mex L _ x (by omega) sm1 m.1 pw.1 sml, ?_, ?_⟩
    · apply exact_mex (L++[x]) (insert (2*e) H) y (by omega) _ m.2 pw.2
        (fun z hz => covered_mono grow (sml _ hz))
      simpa only [s1] using sm2
    · refine ⟨by omega,by omega,by omega,by simp [in2],by simp,?_,?_,
        insert (2*e) H, mem_insert_self _ _, mem_insert_of_mem memh, ?_, ?_, ?_, ?_⟩
      · intro z hz; rw [s2] at hz
        rcases mem_insert.mp hz with rfl|hz
        · exact le_rfl
        rcases mem_insert.mp hz with rfl|hz
        · omega
        · have := bd _ hz; omega
      · rw [s2]; exact nextsum
      · intro z hz; rcases mem_insert.mp hz with rfl|hz
        · omega
        · exact pos _ hz
      · intro z hz; rcases mem_insert.mp hz with rfl|hz
        · exact Or.inl rfl
        · rcases shape _ hz with q|q|q <;> omega
      · exact fun z hz => covered_mono grow2 (sml _ hz)
      · rw [s2]; exact newholes
  have runs : ∀ k, let (L,e,h,d) := q k; terms (15+2*k)=L ∧ I L e h d := by
    intro k; induction k with
    | zero => rw [q0]; exact ⟨initial_terms,init⟩
    | succ k ih =>
      obtain ⟨L,e,h,d,eq⟩ : ∃ L e h d, q k=(L,e,h,d) := by
        obtain ⟨L,e,h,d⟩ := q k; exact ⟨_,_,_,_,rfl⟩
      rw [eq] at ih
      have ns := qs k; rw [eq] at ns
      rw [ns]; dsimp only
      obtain ⟨nx,ny,inv⟩:=step k L e h d eq ih.2
      refine ⟨?_,inv⟩
      rw [show 15+2*(k+1)=(15+2*k)+1+1 by omega, terms, terms, ih.1,nx,ny]
      simp
  intro k
  obtain ⟨L,e,h,d,eq⟩ : ∃ L e h d, q k=(L,e,h,d) := by
    obtain ⟨L,e,h,d⟩ := q k; exact ⟨_,_,_,_,rfl⟩
  have w := runs k
  rw [eq] at w ⊢
  obtain ⟨nx,ny,_⟩:=step k L e h d eq w.2
  rcases w with ⟨list,inv⟩
  refine ⟨inv.1,inv.2.1,inv.2.2.1,?_,?_⟩
  · rw [a, show (17+2*k)-1=(15+2*k)+1 by omega,terms,list,nx]
    simp
  · rw [a, show (18+2*k)-1=(15+2*k)+1+1 by omega,terms,terms,list,nx,ny]
    simp

end Mex126326


namespace Mex126326
open OMA.S_oeis_a126326

theorem recurrence_from_pairs (q : ℕ → List ℕ × ℕ × ℕ × ℕ)
    (q0 : q 0=([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594],6594,3936,1504))
    (qs : ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
          q (k+1)=(L++[x,x+h], x+h, 2*e, h))
    (ev : ∀ k, let (_,e,h,d) := q k; let x:=2*e+h-d
      h<e ∧ 2*d<h ∧ 0<d ∧ a (17+2*k)=x ∧ a (18+2*k)=x+h) :
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by
  let E := fun k => ((q k).2.1 : ℤ)
  let H := fun k => ((q k).2.2.1 : ℤ)
  let D := fun k => ((q k).2.2.2 : ℤ)
  let X := fun k => (a (17+2*k):ℤ)
  let Y := fun k => (a (18+2*k):ℤ)
  have laws (k : ℕ) :
      X k=2*E k+H k-D k ∧ Y k=X k+H k ∧
      E (k+1)=Y k ∧ H (k+1)=2*E k ∧ D (k+1)=H k := by
    obtain ⟨L,e,h,d,eq⟩ : ∃ L e h d, q k=(L,e,h,d) := by
      obtain ⟨L,e,h,d⟩ := q k; exact ⟨_,_,_,_,rfl⟩
    have w:=ev k; have s:=qs k
    rw [eq] at w s
    rcases w with ⟨he,hd,_,x,y⟩
    dsimp only at s
    have hd' : d ≤ 2*e+h := by omega
    simp only [X,Y,E,H,D,s,eq,x,y,Nat.cast_add,Nat.cast_sub hd',Nat.cast_mul,
      Nat.cast_ofNat, and_self]
  have order3 (k : ℕ) :
      X (k+3)=2*X (k+2)+4*X (k+1)-2*X k ∧
      Y (k+3)=2*Y (k+2)+4*Y (k+1)-2*Y k := by
    obtain ⟨a,b,c,d,e⟩:=laws k
    obtain ⟨f,g,h,i,j⟩:=laws (k+1)
    obtain ⟨l,m,o,p,r⟩:=laws (k+2)
    obtain ⟨s,t,_,_,_⟩:=laws (k+3)
    constructor <;> linarith only [a,b,c,d,e,f,g,h,i,j,l,m,o,p,r,s,t]
  have init : E 0=6594 ∧ H 0=3936 ∧ D 0=1504 := by simp [E,H,D,q0]
  have vals : X 0=15620 ∧ Y 0=19556 ∧ X 1=48364 ∧ Y 1=61552 ∧
      X 2=149028 ∧ Y 2=188140 := by
    obtain ⟨e,h,d⟩ := init
    obtain ⟨a,b,c,f,g⟩:=laws 0
    obtain ⟨i,j,l,m,o⟩:=laws 1
    obtain ⟨p,r,_,_,_⟩:=laws 2
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [e,h,d,a,b,c,f,g,i,j,l,m,o,p,r]
  change (a 17:ℤ)=_ ∧ (a 18:ℤ)=_ ∧ (a 19:ℤ)=_ ∧ (a 20:ℤ)=_ ∧ (a 21:ℤ)=_ ∧ (a 22:ℤ)=_ at vals
  obtain ⟨v17,v18,v19,v20,v21,v22⟩ := vals
  have prior (n : ℕ) (h : n<16) :
      a (n+1)=([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594] : List ℕ)[n]! :=
    initial_table ⟨n,h⟩
  have v11:=prior 10 (by decide); have v12:=prior 11 (by decide)
  have v13:=prior 12 (by decide); have v14:=prior 13 (by decide)
  have v15:=prior 14 (by decide); have v16:=prior 15 (by decide)
  norm_num at v11 v12 v13 v14 v15 v16
  intro n hn
  by_cases small : n<23
  · interval_cases n <;> norm_num [v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]
  let k := (n-23)/2
  rcases (show n=23+2*k ∨ n=24+2*k by dsimp [k]; omega) with pn|pn
  · have w := (order3 k).1
    dsimp only [X] at w
    rwa [show 17+2*(k+3)=n by omega, show 17+2*(k+2)=n-2 by omega,
      show 17+2*(k+1)=n-4 by omega, show 17+2*k=n-6 by omega] at w
  · have w := (order3 k).2
    dsimp only [Y] at w
    rwa [show 18+2*(k+3)=n by omega, show 18+2*(k+2)=n-2 by omega,
      show 18+2*(k+1)=n-4 by omega, show 18+2*k=n-6 by omega] at w

end Mex126326

namespace Mex126326
open OMA.S_oeis_a126326 PowerSeries

theorem generating (rec : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)) :
 (mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) =
      X * (1 - X) * (1 + 3 * X + 6 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 15 * X ^ 5 + 6 * X ^ 6 +
        4 * X ^ 7 + 10 * X ^ 8 + 166 * X ^ 10 + 52 * X ^ 11 + 236 * X ^ 12 - 236 * X ^ 13 -
        210 * X ^ 14) := by
  let G : ℚ⟦X⟧ := mk fun n => if n=0 then 0 else (a n : ℚ)
  change G*_ = _
  rw [show G*(1-2*X^2-4*X^4+2*X^6) = G-(C (2:ℚ)*G)*X^2-(C (4:ℚ)*G)*X^4+(C (2:ℚ)*G)*X^6 by simp only [map_ofNat]; ring]
  rw [show X*(1-X)*(1+3*X+6*X^2+11*X^3+10*X^4+15*X^5+6*X^6+4*X^7+10*X^8+166*X^10+52*X^11+236*X^12-236*X^13-210*X^14) = (C (1 : ℚ) * X^1) + (C (2 : ℚ) * X^2) + (C (3 : ℚ) * X^3) + (C (5 : ℚ) * X^4) + (C (-1 : ℚ) * X^5) + (C (5 : ℚ) * X^6) + (C (-9 : ℚ) * X^7) + (C (-2 : ℚ) * X^8) + (C (6 : ℚ) * X^9) + (C (-10 : ℚ) * X^10) + (C (166 : ℚ) * X^11) + (C (-114 : ℚ) * X^12) + (C (184 : ℚ) * X^13) + (C (-472 : ℚ) * X^14) + (C (26 : ℚ) * X^15) + (C (210 : ℚ) * X^16) by simp only [map_ofNat, map_neg, map_one]; ring]
  have tab (n : ℕ) (hn : n<17) : coeff n G = (([0, 1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594] : List ℕ)[n]! : ℚ) := by
    cases n with
    | zero => norm_num [G]
    | succ n =>
      have q := initial_table ⟨n,by omega⟩
      simpa [G, List.getElem!_cons_succ] using congrArg (fun z : ℕ => (z:ℚ)) q
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_C_mul]
  by_cases hn : n<17
  · interval_cases n <;> norm_num [tab] 
  · have h := rec n (by omega)
    have hq : (a n : ℚ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by exact_mod_cast h
    simp (disch := omega) only [G, coeff_mk, if_pos, if_neg, add_zero] 
    linarith

end Mex126326

namespace OMA.R_oeis_a126326_R1
open Finset Mex126326

/-- Neither new term is a product of distinct earlier terms. -/
def H1 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (L,e,h,d) => let x:=2*e+h-d; (L++[x,x+h], x+h, 2*e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594],6594,3936,1504)
  let q := fun k : ℕ => step^[k] seed
  ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
    (¬∃ U⊆L.toFinset, U.Nonempty ∧ ∏ i ∈ U, i=x) ∧
    (¬∃ U⊆(L++[x]).toFinset, U.Nonempty ∧ ∏ i ∈ U, i=x+h)

/-- Neither new term is a power of an earlier term of exponent at least two. -/
def H2 : Prop :=
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (L,e,h,d) => let x:=2*e+h-d; (L++[x,x+h], x+h, 2*e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594],6594,3936,1504)
  let q := fun k : ℕ => step^[k] seed
  ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
    (¬∃ u∈L, ∃ j : ℕ, 2≤j ∧ u^j=x) ∧
    (¬∃ u∈(L++[x]), ∃ j : ℕ, 2≤j ∧ u^j=x+h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126326.main := by
  intro hm hp
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (L,e,h,d) => let x:=2*e+h-d; (L++[x,x+h], x+h, 2*e, h)
  let seed : List ℕ × ℕ × ℕ × ℕ :=
    ([1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594],6594,3936,1504)
  let q := fun k : ℕ => step^[k] seed
  have qs : ∀ k, let (L,e,h,d) := q k; let x:=2*e+h-d
          q (k+1)=(L++[x,x+h], x+h, 2*e, h) := by
    intro k
    have advanceEq : q (k+1)=step (q k) := Function.iterate_succ_apply' _ _ _
    obtain ⟨L,e,h,d,eq⟩ : ∃ L e h d, q k=(L,e,h,d) := by
      obtain ⟨L,e,h,d⟩ := q k; exact ⟨_,_,_,_,rfl⟩
    rw [eq] at advanceEq ⊢
    exact advanceEq
  have ev := evolution q rfl qs hm hp
  have actual := recurrence_from_pairs q rfl qs ev
  exact ⟨generating actual,actual⟩

end OMA.R_oeis_a126326_R1
