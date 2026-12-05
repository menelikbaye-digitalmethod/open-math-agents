import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2

/-!
A small change of the configuration can preserve any prescribed finite group
of simple critical points. When the total charge is nonzero, the field at
infinity is asymptotically radial. The degree at infinity and the degrees at
the poles then bound the difference of the two determinant-sign counts.
The remaining estimate concerns pairs of opposite signs.
-/
open scoped BigOperators

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1

open Arxiv.«2607.27197»

/-- Arbitrarily small perturbations to Morse configurations of nonzero total
charge retain any prescribed finite set of equilibria in nearby points. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ →
    ∀ (T : Set (EuclideanSpace ℝ (Fin 3))), T.Finite → T ⊆ equilibria q a →
    ∀ δ : ℝ, 0 < δ →
    ∃ (q' : Fin n → ℝ) (a' : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ j, dist (q' j) (q j) < δ ∧ dist (a' j) (a j) < δ) ∧
      Function.Injective a' ∧ (∀ j, q' j ≠ 0) ∧
      (∀ x ∈ equilibria q' a', HasNondegenerateHessianAt (potential q' a') x) ∧
      affineSpan ℝ (Set.range a') = ⊤ ∧ (∑ j, q' j) ≠ 0 ∧
      ∃ f : T ↪ equilibria q' a', ∀ x : T, dist (f x).val x.val < δ

/-- The two index counts are finite. The outer sphere contributes at most
one and the inner spheres contribute at most one for each charge. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ → (∑ j, q j) ≠ 0 →
    let E := equilibria q a
    let P := {x ∈ E | 0 < (fderiv ℝ (gradient (potential q a)) x).det}
    ∃ u v : ℕ, P.encard = (u : ℕ∞) ∧ (E \ P).encard = (v : ℕ∞) ∧
      u ≤ v + (n+1) ∧ v ≤ u + (n+1)

/-- In a Morse configuration with nonzero total charge, the smaller of the
two groups of equilibria of opposite local index has polynomial size. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ → (∑ j, q j) ≠ 0 →
    let E := equilibria q a
    let P := {x ∈ E | 0 < (fderiv ℝ (gradient (potential q a)) x).det}
    P.encard ≤ ((C * n^d : ℕ) : ℕ∞) ∨ (E \ P).encard ≤ ((C * n^d : ℕ) : ℕ∞)

theorem bound_from_finite_subsets {α : Type} (s : Set α) (b : ℕ)
    (h : ∀ t : Set α, t.Finite → t ⊆ s → t.encard ≤ (b : ℕ∞)) :
    s.encard ≤ (b : ℕ∞) := by
  by_contra! hlarge
  have hnext : ((b+1 : ℕ) : ℕ∞) ≤ s.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨t,ht,he⟩ := Set.exists_subset_encard_eq hnext
  have hb := h t (Set.finite_of_encard_eq_coe he) ht
  rw [he] at hb
  have hbad : b+1 ≤ b := by exact_mod_cast hb
  omega

theorem size_from_indices {α : Type} (E P : Set α) (hP : P ⊆ E)
    (u v n k : ℕ) (hp : P.encard = (u : ℕ∞)) (hm : (E \ P).encard = (v : ℕ∞))
    (hu : u ≤ v+(n+1)) (hv : v ≤ u+(n+1))
    (small : P.encard ≤ (k : ℕ∞) ∨ (E \ P).encard ≤ (k : ℕ∞)) :
    E.encard ≤ ((2*k+(n+1) : ℕ) : ℕ∞) := by
  rw [hp,hm] at small
  have hsum : v+u ≤ 2*k+(n+1) := by
    rcases small with h | h
    · have : u ≤ k := by exact_mod_cast h
      omega
    · have : v ≤ k := by exact_mod_cast h
      omega
  calc
    E.encard = (E \ P).encard + P.encard := (Set.encard_sdiff_add_encard_of_subset hP).symm
    _ = ((v+u : ℕ) : ℕ∞) := by rw [hm,hp,Nat.cast_add]
    _ ≤ _ := by exact_mod_cast hsum

theorem polynomial_budget (C d n : ℕ) (hn : 0 < n) :
    2*(C*n^d)+(n+1) ≤ (2*C+2)*n^(d+1) := by
  have hd : 1 ≤ n^d := pow_pos hn _
  have h1 : n^d ≤ n^(d+1) := by
    calc
      n^d = n^d*1 := (Nat.mul_one _).symm
      _ ≤ n^d*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_succ _ _).symm
  have h2 : n ≤ n^(d+1) := by
    calc
      n = 1*n := (Nat.one_mul _).symm
      _ ≤ n^d*n := Nat.mul_le_mul_right _ hd
      _ = _ := (pow_succ _ _).symm
  calc
    2*(C*n^d)+(n+1) = (2*C)*n^d+(n+1) := by ring
    _ ≤ (2*C)*n^(d+1)+2*n^(d+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (by omega)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2.H2 := by
  intro persist balance minority
  obtain ⟨C,d,hsmall⟩ := minority
  refine ⟨2*C+2,d+1,?_⟩
  intro n hn q a ha hq hnd hspan
  let B := (2*C+2)*n^(d+1)
  have hE : (equilibria q a).encard ≤ (B : ℕ∞) := by
    apply bound_from_finite_subsets
    intro T hT hTE
    obtain ⟨q',a',_,ha',hq',hnd',hspan',htotal,f,_⟩ :=
      persist n hn q a ha hq hnd hspan T hT hTE 1 zero_lt_one
    let E := equilibria q' a'
    let P := {x ∈ E | 0 < (fderiv ℝ (gradient (potential q' a')) x).det}
    obtain ⟨u,v,hp,hm,hu,hv⟩ := balance n hn q' a' ha' hq' hnd' hspan' htotal
    have hsize := size_from_indices E P (fun _ hx => hx.1) u v n (C*n^d)
      hp hm hu hv (hsmall n hn q' a' ha' hq' hnd' hspan' htotal)
    have hbudget : ((2*(C*n^d)+(n+1) : ℕ) : ℕ∞) ≤ (B : ℕ∞) := by
      dsimp only [B]
      exact_mod_cast polynomial_budget C d n hn
    calc
      T.encard ≤ E.encard := f.encard_le
      _ ≤ _ := hsize.trans hbudget
  let N : ℕ∞ := ((2^n : ℕ) : ℕ∞)
  let M : ℕ∞ := ∑ ε : Fin n → Bool,
    (nondegenerateEquilibria (fun j => if ε j then |q j| else -|q j|) a).encard
  have hN0 : N ≠ 0 := by simp [N]
  have hNtop : N ≠ ⊤ := by simp [N]
  change N*(equilibria q a).encard ≤ (B : ℕ∞)*(M+N)
  calc
    _ ≤ N*(B : ℕ∞) := (ENat.mul_le_mul_left_iff hN0 hNtop).mpr hE
    _ = (B : ℕ∞)*N := mul_comm _ _
    _ ≤ (B : ℕ∞)*(M+N) := by
      rw [mul_add]
      simpa only [zero_add] using
        (add_le_add (zero_le : (0 : ℕ∞) ≤ (B : ℕ∞)*M) (le_refl ((B : ℕ∞)*N)))

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1
