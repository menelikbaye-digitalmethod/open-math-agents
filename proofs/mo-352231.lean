import OMAStatements.S_mo_352231

open TopologicalSpace Cardinal OMA.S_mo_352231
open scoped Cardinal

namespace OMA.X_mo_352231

private lemma profile_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P Q : Opens Y → Opens X} (h : P = Q)
    (p : (x : X) → profileFiber P x) (q : (x : X) → profileFiber Q x)
    (hpq : ∀ x, (p x).val = (q x).val) :
    (⟨P, p⟩ : Σ R : Opens Y → Opens X, (x : X) → profileFiber R x) = ⟨Q, q⟩ := by
  subst Q
  congr 1
  exact funext fun x => Subtype.ext (hpq x)

end OMA.X_mo_352231

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let E : C(X, Y) ≃ Σ P : Opens Y → Opens X, (x : X) → profileFiber P x :=
    { toFun := fun f => ⟨Opens.comap f, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩
      invFun := fun ⟨P, y⟩ =>
        ⟨fun x => (y x).val, continuous_def.mpr fun U hU => by
          convert (P ⟨U, hU⟩).isOpen using 1
          ext x
          exact (y x).property ⟨U, hU⟩⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨P, y⟩
        apply OMA.X_mo_352231.profile_ext
        · funext U
          apply Opens.ext
          ext x
          exact (y x).property U
        · intro x
          rfl }
  exact (mk_congr E).trans (by rw [mk_sigma]; simp_rw [mk_pi])
