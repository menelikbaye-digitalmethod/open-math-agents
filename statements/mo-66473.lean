import Mathlib

/-!
# Group cohomology of an abelian group with nontrivial action

Source: https://mathoverflow.net/questions/66473
-- Credit: @max-otc

How can one compute `H²(G,A)` for a finite abelian group `G` acting
nontrivially on a finite abelian group `A`?

Use the inhomogeneous cochain definition `H² = ker d₂ / im d₁`.
The algorithm enumerates the functions `G × G → A` killed by `d₂`.
For each such function it records the finite set of all its translates
by `d₁ b`. Removing duplicate sets gives the elements of `H²`; taking
all pairwise sums of two sets computes their sum. The theorem identifies
this finite table with the whole cohomology group.
-/

namespace OMA.S_mo_66473

abbrev C2 (G : Type*) (A : Type*) := G × G → A

def d1 (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A] :
    (G → A) →+ C2 G A where
  toFun b p := p.1 • b p.2 - b (p.1 * p.2) + b p.1
  map_zero' := by funext p; simp
  map_add' := by
    intro b c
    funext p
    simp only [Pi.add_apply, smul_add] <;> abel

def d2 (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A] :
    C2 G A →+ (G × G × G → A) where
  toFun c t := t.1 • c (t.2.1, t.2.2) - c (t.1 * t.2.1, t.2.2) +
    c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1)
  map_zero' := by funext t; simp
  map_add' := by
    intro b c
    funext t
    simp only [Pi.add_apply, smul_add] <;> abel

def cob (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A] :
    (G → A) →+ (d2 G A).ker where
  toFun b := ⟨d1 G A b, by
    change d2 G A (d1 G A b) = 0
    funext t
    rcases t with ⟨g, h, k⟩
    change g • (h • b k - b (h * k) + b h) -
        ((g * h) • b k - b ((g * h) * k) + b (g * h)) +
        (g • b (h * k) - b (g * (h * k)) + b g) -
        (g • b h - b (g * h) + b g) = 0
    rw [smul_add, smul_sub, ← mul_smul, mul_assoc] <;> abel⟩
  map_zero' := by apply Subtype.ext; exact map_zero (d1 G A)
  map_add' := by intro b c; apply Subtype.ext; exact map_add (d1 G A) b c

abbrev H2 (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A] :=
  ↥((d2 G A).ker) ⧸ (cob G A).range

def row (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] (c : C2 G A) :
    Finset (C2 G A) :=
  (Finset.univ : Finset (G → A)).image (fun b => c + d1 G A b)

def rows (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] : Finset (Finset (C2 G A)) :=
  ((Finset.univ : Finset (C2 G A)).filter (fun c => d2 G A c = 0)).image (row G A)

def addRows (G : Type*) (A : Type*) [AddCommGroup A] [Fintype G] [DecidableEq G]
    [DecidableEq A] (s t : Finset (C2 G A)) : Finset (C2 G A) :=
  s.biUnion (fun c => t.image (fun d => c + d))

theorem main :
    ∀ (G : Type*) (A : Type*) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
      [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A],
      (∃ (g : G) (a : A), g • a ≠ a) →
      ∃ e : H2 G A ≃ ↥(rows G A), ∀ x y : H2 G A,
        (e (x + y)).val = addRows G A (e x).val (e y).val := by
  sorry

end OMA.S_mo_66473
