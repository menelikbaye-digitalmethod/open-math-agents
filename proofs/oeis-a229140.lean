import OMAStatements.S_oeis_a229140
import Mathlib

/-!
Shorter proof by Riccardo Trezzi with OpenAI Codex.
Ralf Stephan posed the conjecture, luciusacarr formalized it, and the
counterexample 628 and 673 was previously published by trureturing.
Using predecessor counts as symbolic indices removes the enumeration
of all sums of two squares below the witness.
-/

section
open OMA.S_oeis_a229140 Classical

noncomputable def index (m : ℕ) : ℕ := Nat.count IsSumTwoSq m + 1

lemma at_index {m : ℕ} (hm : IsSumTwoSq m) : A001481 (index m) = m := by
  simp only [A001481, index, Nat.add_sub_cancel]
  exact Nat.nth_count hm

lemma index_lt {m n : ℕ} (hm : IsSumTwoSq m) (h : m < n) : index m < index n :=
  Nat.add_lt_add_right (Nat.count_strict_mono (p := IsSumTwoSq) hm h) 1

lemma infinite_squares : (Set.ofPred IsSumTwoSq).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n^2)
    (Nat.pow_left_injective (by decide)) fun n => ⟨0,n,by simp⟩

lemma at_coord {m k : ℕ} (hm : ∃ l, k^2+l^2=m)
    (hmin : ∀ x < k, ∀ y, x^2+y^2 ≠ m) : a (index m) = k := by
  unfold a
  rw [at_index ⟨k,hm⟩]
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨k,hm⟩
  rintro x ⟨y,hy⟩
  by_contra h
  exact hmin x (by omega) y hy

lemma at_zero (l : ℕ) : a (index (l^2)) = 0 :=
  at_coord ⟨l,by simp⟩ (by intro x hx; omega)

lemma at_twelve {m : ℕ} (hm : m < 729) (he : ∃ l, 12^2+l^2=m)
    (hc : ∀ x < 12, ∀ y < 27, x^2+y^2 ≠ m) : a (index m) = 12 :=
  at_coord he (fun x hx y hy => hc x hx y (by nlinarith) hy)

lemma between {t : ℕ} (h1 : index 625 < t) (h2 : t < index 676) : a t ≠ 0 := by
  have hp : 0 < index 625 := by simp [index]
  have hl := Nat.nth_strictMono infinite_squares (show index 625-1 < t-1 by omega)
  have hu := Nat.nth_strictMono infinite_squares (show t-1 < index 676-1 by omega)
  change A001481 (index 625) < A001481 t at hl
  change A001481 t < A001481 (index 676) at hu
  rw [at_index ⟨0,25,by decide⟩] at hl
  rw [at_index ⟨0,26,by decide⟩] at hu
  intro hz
  obtain ⟨x,y,hxy⟩ := Nat.nth_mem_of_infinite infinite_squares (t-1)
  have hs := Nat.sInf_mem (show {k : ℕ | ∃ l, k^2+l^2=A001481 t}.Nonempty from ⟨x,y,hxy⟩)
  change ∃ l, (a t)^2+l^2=A001481 t at hs
  rw [hz] at hs
  obtain ⟨l,he⟩ := hs
  have : 25 < l := by nlinarith
  have : l < 26 := by nlinarith
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229140.main) := by
  intro h
  have h628 : a (index 628) = 12 := at_twelve (by decide) ⟨22,by decide⟩ (by decide)
  have h673 : a (index 673) = 12 := at_twelve (by decide) ⟨23,by decide⟩ (by decide)
  exact h (index 625) (index 676) (by simp [index])
    (index_lt ⟨0,25,by decide⟩ (by decide)) (at_zero 25) (at_zero 26)
    (fun t ht hu => between ht hu) (index 628) (index 673)
    (index_lt ⟨0,25,by decide⟩ (by decide))
    (index_lt ⟨12,22,by decide⟩ (by decide))
    (index_lt ⟨12,23,by decide⟩ (by decide)) (h628.trans h673.symm)

end
