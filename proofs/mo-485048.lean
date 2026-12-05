import OMAStatements.S_mo_485048
import Mathlib

open OMA.S_mo_485048

private theorem same {α : Ordinal} {k r : ℕ} {arity : Fin k → ℕ}
    (P : (i : Fin k) → (Fin (arity i) → Below α) → Prop)
    (R S : Below α → Below α → Prop) (h : ∀ a, R a a ↔ S a a)
    (F : (Fin r → Below α) → Prop) (ξ : Below α)
    (Q : QF (Atom k arity r Unit)) :
    Q.val (Atom.val P R F (fun _ => ξ)) ↔ Q.val (Atom.val P S F (fun _ => ξ)) := by
  induction Q with
  | bot => rfl
  | atom a => cases a <;> first | exact h ξ | rfl
  | neg q ih => exact not_congr ih
  | conj q p ih1 ih2 => exact and_congr ih1 ih2
  | disj q p ih1 ih2 => exact or_congr ih1 ih2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485048.main) := by
  rintro ⟨k, r, arity, P, Q, H⟩
  let α : Ordinal := Ordinal.omega0
  have hc : ∀ a b : Ordinal, a < α → b < α → a + b < α := by
    intro a b ha hb
    rw [Ordinal.lt_omega0] at ha hb ⊢
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ⟨m + n, by simp⟩
  let R : Below α → Below α → Prop := fun a b => a ≠ b
  let S : Below α → Below α → Prop := fun _ _ => False
  have hR : ∃ a b, R a b := by
    refine ⟨⟨0, by simp [α]⟩, ⟨1, by simp [α]⟩, ?_⟩
    intro h
    have h' := congrArg Subtype.val h
    exact zero_ne_one h'
  obtain hs := (H α hc R).mp hR
  have ht := (H α hc S).mpr (fun F => by
    obtain ⟨ξ, hx⟩ := hs F
    exact ⟨ξ, (same (P α) R S (fun a => by simp [R, S]) F ξ Q).mp hx⟩)
  obtain ⟨_, _, h⟩ := ht
  exact h
