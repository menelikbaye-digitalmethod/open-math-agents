import Mathlib
/-! # Naive Schur-Weyl duality for the 0-Hecke algebra
https://mathoverflow.net/questions/406152

An explicit recursive spanning family for the intertwiner algebra, using the adjacent anti-sort action on all tensor words. -/
namespace OMA.S_mo_406152
abbrev Word (d N : ℕ) := Fin N → Fin d
abbrev Mat (d N : ℕ) := Matrix (Word d N) (Word d N) ℂ

def anti {d N : ℕ} (i : Fin (N-1)) (w : Word d N) : Word d N :=
  let a : Fin N := ⟨i.val, by omega⟩
  let b : Fin N := ⟨i.val+1, by omega⟩
  if w a < w b then w ∘ Equiv.swap a b else w

noncomputable def gen {d N : ℕ} (i : Fin (N-1)) : Mat d N := Matrix.of fun u w => if u = anti i w then 1 else 0
abbrev Test (d N : ℕ) := Fin (N-1) × Word d N × Word d N
noncomputable def weight {d N : ℕ} (t : Test d N) (A : Mat d N) : ℂ :=
  A t.2.1 (anti t.1 t.2.2) - ∑ v : Word d N, (if t.2.1 = anti t.1 v then A v t.2.2 else 0)
noncomputable def units (d N : ℕ) : Finset (Mat d N) := by
  classical
  exact (Finset.univ : Finset (Word d N × Word d N)).image fun p => Matrix.single p.1 p.2 1
noncomputable def step {d N : ℕ} (s : Finset (Mat d N)) (t : Test d N) : Finset (Mat d N) := by
  classical
  exact if h : ∃ p ∈ s, weight t p ≠ 0 then s.image (fun b => weight t h.choose • b - weight t b • h.choose) else s

theorem main : ∀ d N : ℕ, 0 < d → 0 < N → ∀ ts : List (Test d N), (∀ t, t ∈ ts) →
    ∀ A : Mat d N, (∀ i, A * gen i = gen i * A) ↔
      A ∈ Submodule.span ℂ (↑(ts.foldl step (units d N)) : Set (Mat d N)) := by sorry
end OMA.S_mo_406152
