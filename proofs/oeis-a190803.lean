import OMAStatements.S_oeis_a190803
import Mathlib

open OMA.S_oeis_a190803

private theorem positive {i j x : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j)
    (h : Gen i j x) : 0 < x := by
  induction h <;> omega

private theorem double_forward (j : ℤ) {b : ℤ} (h : Gen (-1) (j-1) b) :
    Gen (-1) (2*j) (2*b-1) := by
  induction h with
  | one => convert Gen.one using 1 <;> norm_num
  | two h ih => convert Gen.two ih using 1 <;> ring
  | three h ih => convert Gen.three ih using 1 <;> ring

private theorem double_reverse (j : ℤ) {x : ℤ} (h : Gen (-1) (2*j) x) :
    ∃ b : ℤ, Gen (-1) (j-1) b ∧ x = 2*b-1 := by
  induction h with
  | one => exact ⟨1, Gen.one, by norm_num⟩
  | two h ih =>
    obtain ⟨b,hb,he⟩ := ih
    exact ⟨2*b-1, Gen.two hb, by rw [he]; ring⟩
  | three h ih =>
    obtain ⟨b,hb,he⟩ := ih
    exact ⟨3*b+(j-1), Gen.three hb, by rw [he]; ring⟩

private theorem double_set (j : ℤ) (hj : 0 ≤ j) :
    Dset (-1) (2*j) = fun b : ℕ => Gen (-1) (j-1) b := by
  funext b
  apply propext
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨c,hc,he⟩ := double_reverse j h
    exact (show c = b by omega) ▸ hc
  · intro h
    exact ⟨by have := positive (by omega) (by omega) h; omega, double_forward j h⟩

private theorem triple_forward {b : ℤ} (h : Gen 0 1 b) :
    Gen (-1) 1 (3*b+1) := by
  induction h with
  | one => convert (Gen.three (Gen.one (i := -1) (k := 1))) using 1 <;> norm_num
  | two h ih => convert Gen.two ih using 1 <;> ring
  | three h ih => convert Gen.three ih using 1 <;> ring

private theorem triple_reverse {x : ℤ} (h : Gen (-1) 1 x) :
    ∃ b : ℤ, (b = 0 ∨ Gen 0 1 b) ∧ x = 3*b+1 := by
  induction h with
  | one => exact ⟨0, Or.inl rfl, by norm_num⟩
  | two h ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨2*b, ?_, by rw [he]; ring⟩
    rcases hb with rfl | hb
    · exact Or.inl (by norm_num)
    · exact Or.inr (by simpa using Gen.two hb)
  | three h ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨3*b+1, ?_, by rw [he]⟩
    rcases hb with rfl | hb
    · exact Or.inr (by simpa using (Gen.one (i := 0) (k := 1)))
    · exact Or.inr (Gen.three hb)

private theorem triple_set :
    Eset (-1) 1 = fun b : ℕ => Gen 0 1 b := by
  funext b
  apply propext
  constructor
  · rintro ⟨hb,h⟩
    obtain ⟨c,hc,he⟩ := triple_reverse h
    rcases hc with hc | hc
    · omega
    · exact (show c = b by omega) ▸ hc
  · intro h
    exact ⟨by have := positive (by omega) (by omega) h; omega, triple_forward h⟩

private theorem last_reverse {x : ℤ} (h : Gen 1 2 x) :
    ∀ b : ℤ, x = 3*b+2 → Gen 1 2 b := by
  induction h with
  | one => intro b hb; omega
  | @two x h ih =>
    intro b hb
    have hx : x = 3*(x/3)+2 := by omega
    have he : b = 2*(x/3)+1 := by omega
    rw [he]
    exact Gen.two (ih _ hx)
  | @three x h ih =>
    intro b hb
    exact (show x = b by omega) ▸ h

private theorem last_set : Eset 1 2 = fun b : ℕ => Gen 1 2 b := by
  funext b
  apply propext
  constructor
  · rintro ⟨_,h⟩
    exact last_reverse h b rfl
  · intro h
    exact ⟨by have := positive (by omega) (by omega) h; omega, Gen.three h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a190803.main := by
  intro n _
  have h0 : Dset (-1) 0 = fun b : ℕ => Gen (-1) (-1) b := by
    simpa using double_set 0 (by norm_num)
  have h1 : Dset (-1) 2 = fun b : ℕ => Gen (-1) 0 b := by
    simpa using double_set 1 (by norm_num)
  simp [d, e, A, h0, h1, triple_set, last_set]