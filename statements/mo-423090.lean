import Mathlib

/-!
# Joint permutation distributions from two one-point marginals and their agreement matrix

Source: https://mathoverflow.net/questions/423090
Credit: @strickvl

The canonical tensor and the joint weights minimize squared norms among signed
solutions. The weights give a full-support probability law near the uniform
input. A finite linear program identifies every possible atom for arbitrary
feasible data. Relative permutations on a graph give a multivariate extension.
-/

namespace OMA.S_mo_423090

namespace PermEntries
noncomputable section
open Finset

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) := (∑ a, f a)/(Fintype.card α : ℝ)

def score {n : ℕ} (H : Fin n → Fin n → ℝ) (σ : Perm n) := ∑ j, H j (σ j)

end
end PermEntries

namespace PermTensor
noncomputable section


abbrev Square (n : ℕ) := Fin n → Fin n → ℝ

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

structure Balanced {n : ℕ} (A : Square n) : Prop where
  row (i : Fin n) : ∑ l, A i l = 1
  col (l : Fin n) : ∑ i, A i l = 1

structure HasMargins {n : ℕ} (A B C : Square n) (Q : Tensor n) : Prop where
  sum_first (l j b : Fin n) : ∑ i, Q i l j b = B j b
  sum_second (i j b : Fin n) : ∑ l, Q i l j b = B j b
  sum_third (i l b : Fin n) : ∑ j, Q i l j b = A i l
  sum_fourth (i l j : Fin n) : ∑ b, Q i l j b = A i l
  diagonal (i j : Fin n) : ∑ l, Q i l j l = C i j

noncomputable def center {n : ℕ} (A : Square n) (i l : Fin n) : ℝ := A i l - (n:ℝ)⁻¹

noncomputable def kernel {n : ℕ} (l b : Fin n) : ℝ := (if l=b then 1 else 0) - (n:ℝ)⁻¹

noncomputable def canonical {n : ℕ} (A B C : Square n) (i l j b : Fin n) : ℝ :=
  ((n:ℝ)⁻¹)^2 + center A i l*(n:ℝ)⁻¹ + center B j b*(n:ℝ)⁻¹ +
    center C i j/(n-1)*kernel l b

noncomputable def energy {n : ℕ} (Q : Tensor n) : ℝ :=
  ∑ i, ∑ j, ∑ l, ∑ b, Q i l j b ^ 2

end
end PermTensor

namespace PermSupport
noncomputable section
open Finset

def Fits {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ) (p : Ω → ℝ) : Prop :=
  (∑ w, p w) = 1 ∧ ∀ j, (∑ w, p w * D w j) = b j

def Law {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ) (p : Ω → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ Fits D b p

def viable {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ) (w : Ω) : Prop :=
  ∃ p, Law D b p ∧ 0 < p w

def Lift {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)
    (x z : Ω → ℝ) (t : ℝ) : Prop :=
  1 ≤ t ∧ (∑ w, x w) = t ∧ (∀ j, (∑ w, x w * D w j) = t * b j) ∧
    ∀ w, 0 ≤ z w ∧ z w ≤ 1 ∧ z w ≤ x w

end
end PermSupport

namespace PermJoint
noncomputable section
open PermEntries
variable {n : ℕ}

def channel (c : Fin 3) (u : Perm n × Perm n) : Perm n :=
  ![u.1, u.2, u.2⁻¹ * u.1] c

def center (A : Fin 3 → Fin n → Fin n → ℝ) (c : Fin 3) (i l : Fin n) :=
  A c i l - 1 / (n : ℝ)

def density (A : Fin 3 → Fin n → Fin n → ℝ) (u : Perm n × Perm n) :=
  1 + ((n : ℝ)-1) * ∑ c, score (center A c) (channel c u)

def weight (A : Fin 3 → Fin n → Fin n → ℝ) (u : Perm n × Perm n) :=
  density A u / (Fintype.card (Perm n × Perm n) : ℝ)

end
end PermJoint

namespace PermModel
noncomputable section
open Finset PermEntries PermJoint

abbrev Ind (n : ℕ) := Fin 3 × Fin n × Fin n

def feature {n : ℕ} (u : Perm n × Perm n) (s : Ind n) : ℝ :=
  if channel s.1 u s.2.1 = s.2.2 then 1 else 0

def rhs {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℝ) (s : Ind n) : ℝ :=
  A s.1 s.2.1 s.2.2

def thin (n : ℕ) (ε : ℝ) (i l : Fin n) : ℝ :=
  1/n+ε/((n:ℝ)-1) - (if i=l then ε+ε/((n:ℝ)-1) else 0)

end
end PermModel

namespace PermNetwork
noncomputable section
open Finset PermEntries

abbrev Edge (v : ℕ) := {p : Fin v × Fin v // p.1 < p.2}

def relative {G : Type*} [Group G] {v : ℕ} (g : Fin v → G) (e : Edge v) : G :=
  (g e.1.2)⁻¹ * g e.1.1

noncomputable def density {v n : ℕ} (S : Finset (Edge v)) (H : Edge v → Fin n → Fin n → ℝ)
    (g : Fin v → Perm n) : ℝ := 1+((n:ℝ)-1)*∑ e ∈ S,score (H e) (relative g e)

end
end PermNetwork

open PermEntries PermTensor PermJoint PermSupport PermModel

theorem main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Square n), (∀ c, Balanced (A c)) →
      let Q := canonical (A 0) (A 1) (A 2)
      HasMargins (A 0) (A 1) (A 2) Q ∧
      (∀ U, HasMargins (A 0) (A 1) (A 2) U → energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q)) ∧
      Fits feature (rhs A) (weight A) ∧
      (∀ i l j b, (∑ u : Perm n × Perm n, if u.1 i=l ∧ u.2 j=b then weight A u else 0) = Q i l j b) ∧
      (∀ p, Fits feature (rhs A) p →
        (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A)) ∧
      (∀ ε : ℝ, ((n:ℝ)-1)*3*n*ε < 1 → (∀ c i l, -ε ≤ PermJoint.center A c i l) →
        ∀ u, 0 < weight A u) ∧
      (∀ ε : ℝ, Balanced (thin n ε) ∧
        PermJoint.density (fun _ => thin n ε) ((1,1) : Perm n × Perm n) = 1-((n:ℝ)-1)*3*n*ε)) ∧
    (∀ (n : ℕ) (A : Fin 3 → Square n), (∃ p, Law feature (rhs A) p) →
      (∃ x z t, Lift feature (rhs A) x z t ∧
        (∀ w, (z w=1 ↔ viable feature (rhs A) w) ∧ (z w=0 ↔ ¬viable feature (rhs A) w)) ∧
        ∀ x' z' t', Lift feature (rhs A) x' z' t' → ∀ w, z' w ≤ z w) ∧
      (∀ x z t, Lift feature (rhs A) x z t →
        (∀ x' z' t', Lift feature (rhs A) x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
        Law feature (rhs A) (fun w => x w/t) ∧
          ∀ w, (0<x w/t ↔ viable feature (rhs A) w) ∧ (z w=1 ↔ viable feature (rhs A) w))) ∧
    (∀ (v n : ℕ), 2 ≤ n → ∀ (S : Finset (PermNetwork.Edge v)) (H : PermNetwork.Edge v → Square n),
      (∀ e ∈ S, ∀ i, ∑ l, H e i l = 0) → (∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) →
      mean (PermNetwork.density S H) = 1 ∧
      (∀ e ∈ S, ∀ i l, mean (fun g : Fin v → Perm n =>
        if (PermNetwork.relative g e) i=l then PermNetwork.density S H g else 0) = 1/(n:ℝ)+H e i l) ∧
      (∀ δ : PermNetwork.Edge v → ℝ, (∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) →
        (n:ℝ)*((n:ℝ)-1)*(∑ e ∈ S, δ e) < 1 → ∀ g, 0 < PermNetwork.density S H g)) := by
  sorry

end OMA.S_mo_423090
