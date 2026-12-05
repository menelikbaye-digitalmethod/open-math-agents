import Mathlib
/-! # Applying a Hochschild cocycle to a Maurer–Cartan element
https://mathoverflow.net/questions/358036

We work on total spaces, using only the operations of the DG algebra and
bimodule needed in the computation; their other laws are unnecessary.
-/
namespace OMA.S_mo_358036
variable {k A M : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
structure Data (k A M : Type*) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] where
  GA : ℤ → Submodule k A
  GM : ℤ → Submodule k M
  dA : A →ₗ[k] A
  dM : M →ₗ[k] M
  l : A →ₗ[k] M →ₗ[k] M
  r : M →ₗ[k] A →ₗ[k] M
abbrev Cochains (k A M : Type*) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] :=
  ∀ n : ℕ, MultilinearMap k (fun _ : Fin n => A) M
def sign (k : Type*) [CommRing k] (i : ℤ) : k := if Even i then 1 else -1
def before {n : ℕ} (g : Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => i < j), (g i - 1)
def Homogeneous (D : Data k A M) (q : ℤ) (f : Cochains k A M) : Prop :=
  ∀ n (g : Fin n → ℤ) (x : Fin n → A), (∀ i, x i ∈ D.GA (g i)) →
    f n x ∈ D.GM (q + ∑ i, (g i - 1))
noncomputable def internal (D : Data k A M) (f : Cochains k A M)
    (n : ℕ) (g : Fin n → ℤ) (x : Fin n → A) : M :=
  ∑ j : Fin n, sign k (before g j) • f n (Function.update x j (-D.dA (x j)))
noncomputable def adjacent (f : Cochains k A M) (n : ℕ)
    (g : Fin (n+1) → ℤ) (x : Fin (n+1) → A) : M :=
  ∑ j : Fin n, sign k (before g j.castSucc + g j.castSucc) •
    f n (Function.update (fun i => if i < j then x i.castSucc else x i.succ)
      j (x j.castSucc * x j.succ))
/-- The suspended Hochschild coboundary on a homogeneous word. -/
noncomputable def coboundary (D : Data k A M) (q : ℤ) (f : Cochains k A M) :
    (n : ℕ) → (Fin n → ℤ) → (Fin n → A) → M
  | 0, g, x => D.dM (f 0 x) - sign k q • internal D f 0 g x
  | n+1, g, x => D.dM (f (n+1) x) - sign k q • internal D f (n+1) g x
      - sign k q • adjacent f n g x
      + sign k (q * (g 0 - 1)) • D.l (x 0) (f n (fun i => x i.succ))
      - sign k (q + ∑ i : Fin n, (g i.castSucc - 1)) •
          D.r (f n (fun i => x i.castSucc)) (x (Fin.last n))
def twisted (D : Data k A M) (a : A) (q : ℤ) (m : M) : M :=
  D.dM m + D.l a m - sign k q • D.r m a
/-- Pairing finite cochains with the completed bar series `(1,[a],[a|a],…)
intertwines the differentials and in particular sends cocycles to cycles. -/
theorem main : ∀ (D : Data k A M) (a : A), a ∈ D.GA 1 → D.dA a + a*a = 0 →
    ∀ (q : ℤ) (f : Cochains k A M), Homogeneous D q f →
    ∀ N : ℕ, (∀ n, N ≤ n → f n = 0) →
    (∑ n ∈ Finset.range N, f n (fun _ => a)) ∈ D.GM q ∧
    (∑ n ∈ Finset.range (N+1), coboundary D q f n (fun _ => 1) (fun _ => a)) =
      twisted D a q (∑ n ∈ Finset.range N, f n (fun _ => a)) ∧
    ((∀ n (g : Fin n → ℤ) (x : Fin n → A), (∀ i, x i ∈ D.GA (g i)) →
      coboundary D q f n g x = 0) →
      twisted D a q (∑ n ∈ Finset.range N, f n (fun _ => a)) = 0) := by
  sorry
end OMA.S_mo_358036
