import OMAReductions.R_mo_294407_R1
/-! Classify weighted cube isometries by reconstructing the Boolean lattice
from squared distances based at one vertex. Credit: @RGerhardt-Pressmind. -/
namespace FactorBox
open OMA.S_mo_294407 Finset
variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → Bool
def o : V d := fun _ => false
def atom (i : Fin d) : V d := fun j => decide (i=j)
def inc (u v : V d) : Prop := ∀ j, u j = true → v j = true

theorem atom_inc {i : Fin d} {u : V d} : inc (atom i) u ↔ u i = true := by
  constructor
  · intro h; exact h i (by simp [atom])
  · intro h j hj
    have hij : i = j := by simpa [atom] using hj
    simpa [← hij] using h

theorem atom_inj : Function.Injective (atom (d := d)) := by
  intro i j h
  have := congrFun h i
  simpa [atom,eq_comm] using this

theorem below_atom {i : Fin d} {u : V d} (h : inc u (atom i)) : u=o ∨ u=atom i := by
  cases hi : u i with
  | false =>
    left; funext j
    cases hj : u j with
    | false => rfl
    | true =>
      have hij : i=j := by simpa [atom] using h j hj
      subst j; simp_all
  | true =>
    right; funext j
    by_cases hij : i=j
    · simpa [atom,hij] using hi
    · have hnot : u j ≠ true := fun hh => hij (by simpa [atom] using h j hh)
      simp [atom,hij,Bool.eq_false_iff.mpr hnot]

theorem between {w : Fin d → ℕ} (hw : ∀ i, 0<w i) (x y : V d) :
    sqDist w o x + sqDist w x y = sqDist w o y ↔ inc x y := by
  have he : sqDist w o x + sqDist w x y =
      sqDist w o y + ∑ i, (if x i=true ∧ y i=false then 2*(w i)^2 else 0) := by
    unfold sqDist; rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases hx : x i <;> cases hy : y i <;> simp [o,hx,hy,two_mul]
  rw [he,Nat.add_eq_left,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i hx
    cases hy : y i with
    | true => rfl
    | false =>
      have hi := h i (mem_univ i)
      simp [hx,hy,(hw i).ne'] at hi
  · intro h i _
    by_cases hx : x i=true
    · simp [hx,h i hx]
    · simp [hx]

theorem shift_dist (w : Fin d → ℕ) (u v t : V d) :
    sqDist w (fun i => (u i).xor (t i)) (fun i => (v i).xor (t i)) =
    sqDist w u v := by
  unfold sqDist
  apply sum_congr rfl
  intro i _
  change (if (u i).xor (t i) = (v i).xor (t i) then 0 else (w i)^2) = _
  cases u i <;> cases v i <;> cases t i <;> rfl

theorem axis_dist (w : Fin d → ℕ) (i : Fin d) : sqDist w o (atom i) = (w i)^2 := by
  classical
  simp [sqDist,o,atom]

theorem classify (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (e : Equiv.Perm (V d))
    (iso : ∀ x y, sqDist w (e x) (e y) = sqDist w x y) :
    ∃ (π : Equiv.Perm (Fin d)) (flip : V d), (∀ i, w (π i) = w i) ∧
      ∀ x i, e x (π i) = Bool.xor (x i) (flip (π i)) := by
  classical
  let t := e o
  let shift (v : V d) : V d := fun i => (v i).xor (t i)
  have ss (v : V d) : shift (shift v)=v := by funext i; simp [shift]
  let s : Equiv.Perm (V d) := ⟨shift,shift,ss,ss⟩
  let f := e.trans s
  have fo : f o = o := by funext i; simp [f,s,shift,t,o]
  have fd (x y : V d) : sqDist w (f x) (f y) = sqDist w x y :=
    (shift_dist w (e x) (e y) t).trans (iso x y)
  have fi (x y : V d) : inc (f x) (f y) ↔ inc x y := by
    rw [← between hw, ← between hw]
    conv_lhs => rw [← fo, fd, fd, fd]
  have exists_axis (i : Fin d) : ∃ j, f (atom i) = atom j := by
    have hn : f (atom i) ≠ o := by
      intro he
      have hh := congrFun (f.injective (he.trans fo.symm)) i
      simpa [atom,o] using hh
    obtain ⟨j,hj⟩ : ∃ j, f (atom i) j = true := by
      by_contra! h
      exact hn (funext fun j => Bool.eq_false_iff.mpr (h j))
    have hj₁ : inc (atom j) (f (atom i)) := atom_inc.mpr hj
    have hj₂ : inc (f.symm (atom j)) (atom i) :=
      (fi _ _).mp (by simpa using hj₁)
    rcases below_atom hj₂ with hz|hh
    · have hx : atom j = o := by simpa [fo] using congrArg f hz
      have := congrFun hx j; simp [atom,o] at this
    · exact ⟨j,(by simpa using congrArg f hh : atom j = f (atom i)).symm⟩
  choose g hg using exists_axis
  have hgi : Function.Injective g := fun i j he =>
    atom_inj (f.injective ((hg i).trans ((congrArg atom he).trans (hg j).symm)))
  let π := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hgi)
  refine ⟨π,t,?_,?_⟩
  · intro i
    have h := fd o (atom i)
    rw [fo,hg,axis_dist,axis_dist] at h
    change w (g i) = w i
    nlinarith
  · intro x i
    have hh := fi (atom i) x
    rw [hg,atom_inc,atom_inc] at hh
    change e x (g i) = (x i).xor (t (g i))
    change (e x (g i)).xor (t (g i)) = true ↔ x i = true at hh
    have cancel (a b c : Bool) : (a.xor b = true ↔ c = true) → a = c.xor b := by decide +revert
    exact cancel _ _ _ hh

end FactorBox

open OMA.S_mo_294407 FactorBox Finset in
theorem OMA.solution : OMA.R_mo_294407_R1.H1 := by
  intro d w hw e
  constructor
  · exact classify w hw e
  · rintro ⟨π,t,hp,he⟩ x y
    unfold sqDist
    rw [← Equiv.sum_comp π]
    apply sum_congr rfl
    intro i _
    rw [he,he,hp]
    cases x i <;> cases y i <;> cases t (π i) <;> rfl
