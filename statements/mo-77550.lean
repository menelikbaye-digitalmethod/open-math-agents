import Mathlib

/-! # Harish-Chandra image of symmetrized gl(n) invariants by word contraction
https://mathoverflow.net/questions/77550 -/
namespace OMA.S_mo_77550
abbrev E (n : ℕ) := Fin n × Fin n
abbrev W (n : ℕ) := List (E n)
noncomputable def act {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : E n → V →ₗ[ℂ] V) (v : V) : W n → V
  | [] => v
  | a :: u => T a (act T v u)

/-- Commute a terminal generator to the left through a word; each contraction uses one matrix-unit bracket. -/
noncomputable def contractions {n : ℕ} (F : W n → ℂ) (a : E n) (u s : W n) : ℂ :=
  match s with
  | [] => 0
  | b :: t => (if a.2 = b.1 then F (u ++ (a.1,b.2) :: t) else 0) -
      (if b.2 = a.1 then F (u ++ (b.1,a.2) :: t) else 0) + contractions F a (u ++ [b]) t

/-- Weight polynomial of a word: move a leading raising operator all the way right. -/
noncomputable def hc {n : ℕ} (w : Fin n → ℂ) : ℕ → W n → ℂ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a :: s => if a.1 = a.2 then w a.1 * hc w k s else if a.2 < a.1 then 0 else contractions (hc w k) a [] s

/-- A permutation indexes a product of traces, one trace power per cycle. -/
structure TraceTerm where
  d : ℕ
  cycle : Equiv.Perm (Fin d)
  coeff : ℂ

/-- Product of traces on a matrix, expanded by contracting indices around each cycle. -/
noncomputable def invariant {n : ℕ} (q : TraceTerm) (X : Matrix (Fin n) (Fin n) ℂ) :=
  q.coeff * ∑ j : Fin q.d → Fin n, ∏ i, X (j i) (j (q.cycle i))

/-- Eigenvalue polynomial: sum over index assignments constant on each cycle. -/
noncomputable def eig {n : ℕ} (q : TraceTerm) (l : Fin n → ℂ) :=
  q.coeff * ∑ j : Fin q.d → Fin n, ∏ i, (if j i = j (q.cycle i) then l (j i) else 0)

/-- Compute the HC image for any power-sum product expansion of the input symmetric polynomial. -/
theorem main : ∀ (n : ℕ) [NeZero n] (V : Type) [AddCommGroup V] [Module ℂ V]
    (T : E n → V →ₗ[ℂ] V) (w : Fin n → ℂ) (v : V) (f : V →ₗ[ℂ] ℂ),
    (∀ a b x, T a (T b x) - T b (T a x) = (if a.2 = b.1 then T (a.1,b.2) x else 0) - (if b.2 = a.1 then T (b.1,a.2) x else 0)) →
    f v = 1 → (∀ a : E n, a.1 < a.2 → T a v = 0) →
    (∀ a : E n, a.2 < a.1 → ∀ x, f (T a x) = 0) →
    (∀ i x, f (T (i,i) x) = w i * f x) →
    ∀ (r : ℕ) (Q : Fin r → TraceTerm) (P : (Fin n → ℂ) → ℂ),
    (∀ l, P l = ∑ t, eig (Q t) l) →
    (∀ l, P l = ∑ t, invariant (Q t) (Matrix.diagonal l)) ∧
    f (∑ t, (Q t).coeff • ∑ j : Fin (Q t).d → Fin n, (((Q t).d.factorial : ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (Q t).d), act T v (List.ofFn (fun i => (j ((Q t).cycle (σ i)), j (σ i))))) =
    ∑ t, (Q t).coeff * ∑ j : Fin (Q t).d → Fin n, (((Q t).d.factorial : ℂ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (Q t).d), hc w (Q t).d (List.ofFn (fun i => (j ((Q t).cycle (σ i)), j (σ i)))) := by sorry
end OMA.S_mo_77550
