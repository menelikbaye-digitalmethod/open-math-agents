import Mathlib

/-!
# Distinct repeated binary subset products of independent uniform random matrices

Source: https://mathoverflow.net/questions/420885
Credit: @strickvl

Each binary word selects an increasing subsequence of the sampled matrices.
A matrix contributes one to the score if two or more words give that matrix.
The transfer counts the entire law and both centered and uncentered moments.
-/

namespace OMA.S_mo_420885

namespace SubsetProductTransfer
open Finset
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A] {k : ℕ}

def wordProduct : {k : ℕ} → (Fin k → A) → (Fin k → Bool) → A
  | 0, _, _ => 1
  | k+1, a, w =>
    let b := wordProduct (Fin.init a) (Fin.init w)
    if w (Fin.last k) then b * a (Fin.last k) else b

def multiplicity (a : Fin k → A) (z : A) : ℕ :=
  ∑ w : Fin k → Bool, if wordProduct a w = z then 1 else 0

abbrev Profile (A : Type*) := A → Fin 3

def cap (n : ℕ) : Fin 3 := ⟨min 2 n,by omega⟩

def empty (A : Type*) [Monoid A] [DecidableEq A] : Profile A := fun z => if z=1 then 1 else 0

def advance (c : Profile A) (s : A) : Profile A := fun z =>
  cap (c z + (∑ b ∈ univ.filter (fun b : A => b*s=z), ((c b).val) : ℕ))

def hits (a : Fin k → A) : ℕ := (univ.filter (fun z : A => 2 ≤ multiplicity a z)).card

def stateHits (c : Profile A) : ℕ := (univ.filter (fun z : A => c z = 2)).card

def transition (c c' : Profile A) : ℕ := ∑ s : A, if advance c s = c' then 1 else 0

def weight : ℕ → Profile A → ℕ
  | 0, c => if empty A = c then 1 else 0
  | k+1, c => ∑ b : Profile A, weight k b * transition b c

def transferMean (A : Type*) [Monoid A] [Fintype A] [DecidableEq A] (k : ℕ) : ℚ :=
  (∑ c : Profile A, (weight k c : ℚ) * stateHits c) / (Fintype.card A)^k

end SubsetProductTransfer

namespace MatrixCollisionCounts


abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

abbrev ZeroPairs (R : Type*) [Ring R] := {p : R × R // p.1*p.2=0}

abbrev Idempotents (R : Type*) [Mul R] := {x : R // x*x=x}

abbrev Involutions (R : Type*) [Monoid R] := {x : R // x*x=1}

noncomputable def T (F : Type*) [Field F] (n : ℕ) := Nat.card (ZeroPairs (Mat F n))

noncomputable def D (F : Type*) [Field F] (n : ℕ) := Nat.card (Idempotents (Mat F n))

noncomputable def J (F : Type*) [Field F] (n : ℕ) := Nat.card (Involutions (Mat F n))

noncomputable def G (F : Type*) [Field F] (n : ℕ) := Nat.card ((Mat F n)ˣ)

def rankRec (q n : ℕ) (weight : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => weight r
  | t+1, r => q^r * rankRec q n weight t r +
      (q^n-q^r) * rankRec q n weight t (r+1)

end MatrixCollisionCounts

namespace SubsetGroup
open Finset SubsetProductTransfer
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def pairMatches {k : ℕ} (u v : Fin k → Bool) : ℕ :=
  ∑ a : Fin k → G, if wordProduct a u = wordProduct a v then 1 else 0

end SubsetGroup

open Finset SubsetProductTransfer MatrixCollisionCounts

theorem main : ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ),
    let A := Mat F n
    (∀ j : ℕ,
      ((univ.filter (fun a : Fin k → A => hits a = j)).card : ℚ) / (Fintype.card A)^k =
      (∑ c ∈ univ.filter (fun c : Profile A => stateHits c=j), (weight k c : ℚ)) / (Fintype.card A)^k) ∧
    (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k = transferMean A k ∧
    (let μ := (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k
     (∑ a : Fin k → A, ((hits a : ℚ)-μ)^2) / (Fintype.card A)^k =
      (∑ c : Profile A, (weight k c : ℚ)*((stateHits c : ℚ)-transferMean A k)^2) / (Fintype.card A)^k) ∧
    (((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k) ∧
    (let M : ℚ := (Fintype.card F)^(n*n)
     let μ := (3*M+G F n+2*T F n-2*D F n-3)/M^2
     (∑ a : Fin 2 → A, (hits a : ℚ))/M^2 = μ ∧
     (∑ a : Fin 2 → A, ((hits a : ℚ)-μ)^2)/M^2 =
      (7*M+G F n+2*J F n+2*T F n-2*D F n-9)/M^2-μ^2) ∧
    T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F^(n*(n-r))) n 0 ∧
    G F n = (∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val)) ∧
    (∀ u v : Fin k → Bool, u ≠ v →
      SubsetGroup.pairMatches (G:=Aˣ) u v * Fintype.card Aˣ = (Fintype.card Aˣ)^k) := by
  sorry

end OMA.S_mo_420885
