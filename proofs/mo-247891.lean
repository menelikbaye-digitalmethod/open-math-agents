import OMAStatements.S_mo_247891
import Mathlib
open OMA.S_mo_247891
private def take {X : Type} (s : ℕ → X) (n : ℕ) : Word X n := fun i => s i
private def extend {X : Type} {n : ℕ} (w : Word X n) (i : Fin n) : ℕ → X :=
  fun k => if h : k < n then w ⟨k,h⟩ else w i
private def forward {X Y : Type} (f : Natural X Y) : Causal X Y :=
  ⟨fun s k => f.val (k+1) (take s (k+1)) ⟨k, Nat.lt_succ_self k⟩, by
    intro n s t h i hi
    change f.val (i+1) (take s (i+1)) ⟨i, Nat.lt_succ_self i⟩ =
      f.val (i+1) (take t (i+1)) ⟨i, Nat.lt_succ_self i⟩
    have eq : take s (i+1) = take t (i+1) := by
      funext j
      exact h j.val (by omega)
    rw [eq]⟩
private def backward {X Y : Type} (g : Causal X Y) : Natural X Y :=
  ⟨fun n w i => g.val (extend w i) i, by
    intro m n h w
    funext i
    apply g.property m
    · intro k hk
      simp [extend, restrict, hk, lt_of_lt_of_le hk h]
    · exact i.isLt⟩
private theorem back_forward {X Y : Type} (f : Natural X Y) : backward (forward f) = f := by
  apply Subtype.ext
  funext n w i
  change f.val (i.val+1) (take (extend w i) (i.val+1)) ⟨i.val, Nat.lt_succ_self _⟩ = f.val n w i
  have h : i.val+1 ≤ n := i.isLt
  have e : take (extend w i) (i.val+1) = restrict h w := by
    funext j
    simp [take, extend, restrict, lt_of_lt_of_le j.isLt h]
  rw [e, f.property (i.val+1) n h w]
  rfl
private theorem forward_back {X Y : Type} (g : Causal X Y) : forward (backward g) = g := by
  apply Subtype.ext
  funext s k
  change g.val (extend (take s (k+1)) ⟨k, Nat.lt_succ_self k⟩) k = g.val s k
  apply g.property (k+1)
  · intro i hi
    simp [extend, take, hi]
  · omega
theorem OMA.solution : type_of% @OMA.S_mo_247891.main := by
  intro X Y
  exact ⟨⟨forward, backward, back_forward, forward_back⟩⟩
