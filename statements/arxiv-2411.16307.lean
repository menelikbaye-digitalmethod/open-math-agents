import Mathlib

/-!
# Three explicit STS(19)s with a unique Veblen point

Source: https://arxiv.org/abs/2411.16307 (Giuseppe Filippone, Mario Galici, On the number of small
Steiner triple systems with Veblen points, Section 2 (Steiner triple systems of order 19), the
three tables `tab:sts19veblen0`, `tab:sts19veblen1`, `tab:sts19veblen2`)

> A Steiner triple system consists of a pair (𝒮, 𝒯), where 𝒮 is a set of points and 𝒯 is a family
> of triples of elements of 𝒮, with the property that for any two different points in 𝒮 there
> exists precisely one triple in 𝒯 containing them. [...]
> A point x in an STS 𝒮 is a Veblen point if whenever {x,a,b}, {x,c,d}, {t,a,c} are triples
> of 𝒮, also {t,b,d} is a triple of 𝒮.
> [...] we obtain the representation of the STS(19) 𝒮_0 as in Table [tab:sts19veblen0], where the
> columns are the triples of 𝒮_0.
> Table caption: The STS(19) 𝒮_0 with unique Veblen point 0.
> [...] we find the representation of the STS(19) 𝒮_1 shown in Table [tab:sts19veblen1] [...]
> Table caption: The STS(19) 𝒮_1 with unique Veblen point 0.
> [...] we find the representation of the STS(19) 𝒮_2 shown in Table [tab:sts19veblen2] [...]
> Table caption (as printed): The STS(19) 𝒮_1 with unique Veblen point 0.

What is stated: for each of the three explicit tables of the paper (the systems 𝒮_0, 𝒮_1, 𝒮_2, the
three STS(19)s with exactly one Veblen point of the paper's Theorem; the third table's printed
caption says 𝒮_1 but the text and label make it the table of 𝒮_2), its 57 columns, read as
triples on the points 0, ..., 18, form a Steiner triple system of order 19 in which 0 is a Veblen
point and no other point is a Veblen point. The non-isomorphism of the three systems and the
count of the paper's Theorem (exactly 3 such STS(19)s up to isomorphism) are not stated here.

Conventions: points are `Fin 19`; a table is the list of its columns, each column a triple
`(top, middle, bottom)` transcribed from the TeX source. `IsTriple T a b c` says that {a, b, c}
is a triple of the system, i.e. some column of `T` consists of a, b, c in some order. `IsSTS T`:
every column has three distinct entries, and any two different points a ≠ b lie in precisely one
triple, i.e. there is exactly one point c with {a, b, c} a triple. Together with `T.length = 57`
this also says that the 57 columns are distinct triples (57 = C(19,2)/3). `IsVeblenPoint T x` is the
paper's definition verbatim, quantifying over all points a, b, c, d, t.
-/

namespace OMA.S_arxiv_2411_16307

/-- Table `tab:sts19veblen0`: the 57 columns (triples) of the STS(19) 𝒮_0. -/
def S0 : List (Fin 19 × Fin 19 × Fin 19) :=
  [
    (0, 1, 10), (0, 2, 11), (0, 3, 12), (0, 4, 13), (0, 5, 14), (0, 6, 15), (0, 7, 16),
    (0, 8, 17), (0, 9, 18), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8), (1, 11, 12),
    (1, 13, 16), (1, 14, 18), (1, 15, 17), (2, 4, 9), (2, 5, 8), (2, 6, 7), (2, 10, 12),
    (2, 13, 18), (2, 14, 17), (2, 15, 16), (3, 4, 8), (3, 5, 7), (3, 6, 9), (3, 10, 11),
    (3, 13, 17), (3, 14, 16), (3, 15, 18), (4, 5, 6), (4, 10, 16), (4, 11, 18), (4, 12, 17),
    (4, 14, 15), (5, 10, 18), (5, 11, 17), (5, 12, 16), (5, 13, 15), (6, 10, 17), (6, 11, 16),
    (6, 12, 18), (6, 13, 14), (7, 8, 9), (7, 10, 13), (7, 11, 15), (7, 12, 14), (7, 17, 18),
    (8, 10, 15), (8, 11, 14), (8, 12, 13), (8, 16, 18), (9, 10, 14), (9, 11, 13), (9, 12, 15),
    (9, 16, 17)]

/-- Table `tab:sts19veblen1`: the 57 columns (triples) of the STS(19) 𝒮_1. -/
def S1 : List (Fin 19 × Fin 19 × Fin 19) :=
  [
    (0, 1, 10), (0, 2, 11), (0, 3, 12), (0, 4, 13), (0, 5, 14), (0, 6, 15), (0, 7, 16),
    (0, 8, 17), (0, 9, 18), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8), (1, 11, 12),
    (1, 13, 16), (1, 14, 18), (1, 15, 17), (2, 4, 9), (2, 5, 8), (2, 6, 7), (2, 10, 12),
    (2, 13, 18), (2, 14, 17), (2, 15, 16), (3, 4, 8), (3, 5, 7), (3, 6, 18), (3, 9, 15),
    (3, 10, 11), (3, 13, 17), (3, 14, 16), (4, 5, 6), (4, 10, 16), (4, 11, 18), (4, 12, 17),
    (4, 14, 15), (5, 10, 18), (5, 11, 17), (5, 12, 16), (5, 13, 15), (6, 9, 12), (6, 10, 17),
    (6, 11, 16), (6, 13, 14), (7, 8, 9), (7, 10, 13), (7, 11, 15), (7, 12, 14), (7, 17, 18),
    (8, 10, 15), (8, 11, 14), (8, 12, 13), (8, 16, 18), (9, 10, 14), (9, 11, 13), (9, 16, 17),
    (12, 15, 18)]

/-- Table `tab:sts19veblen2`: the 57 columns (triples) of the STS(19) 𝒮_2. -/
def S2 : List (Fin 19 × Fin 19 × Fin 19) :=
  [
    (0, 1, 10), (0, 2, 11), (0, 3, 12), (0, 4, 13), (0, 5, 14), (0, 6, 15), (0, 7, 16),
    (0, 8, 17), (0, 9, 18), (1, 2, 3), (1, 4, 7), (1, 5, 9), (1, 6, 8), (1, 11, 12),
    (1, 13, 16), (1, 14, 18), (1, 15, 17), (2, 4, 9), (2, 5, 8), (2, 6, 7), (2, 10, 12),
    (2, 13, 18), (2, 14, 17), (2, 15, 16), (3, 4, 8), (3, 5, 7), (3, 6, 18), (3, 9, 15),
    (3, 10, 11), (3, 13, 17), (3, 14, 16), (4, 5, 6), (4, 10, 16), (4, 11, 18), (4, 12, 17),
    (4, 14, 15), (5, 10, 18), (5, 11, 17), (5, 12, 16), (5, 13, 15), (6, 9, 12), (6, 10, 17),
    (6, 11, 16), (6, 13, 14), (7, 8, 18), (7, 9, 17), (7, 10, 13), (7, 11, 15), (7, 12, 14),
    (8, 9, 16), (8, 10, 15), (8, 11, 14), (8, 12, 13), (9, 10, 14), (9, 11, 13), (12, 15, 18),
    (16, 17, 18)]

/-- `{a, b, c}` is a triple of the system `T`: some column of `T` is `a, b, c` in some order. -/
def IsTriple (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) : Prop :=
  (a, b, c) ∈ T ∨ (a, c, b) ∈ T ∨ (b, a, c) ∈ T ∨ (b, c, a) ∈ T ∨ (c, a, b) ∈ T ∨ (c, b, a) ∈ T

/-- The columns of `T` are 3-element sets and any two different points lie in precisely one
triple. -/
def IsSTS (T : List (Fin 19 × Fin 19 × Fin 19)) : Prop :=
  (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    ∀ a b : Fin 19, a ≠ b → ∃! c : Fin 19, IsTriple T a b c

/-- `x` is a Veblen point: whenever {x,a,b}, {x,c,d}, {t,a,c} are triples, {t,b,d} is a triple. -/
def IsVeblenPoint (T : List (Fin 19 × Fin 19 × Fin 19)) (x : Fin 19) : Prop :=
  ∀ a b c d t : Fin 19,
    IsTriple T x a b → IsTriple T x c d → IsTriple T t a c → IsTriple T t b d

theorem main : ∀ T ∈ [S0, S1, S2],
    IsSTS T ∧ T.length = 57 ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 := by
  sorry

end OMA.S_arxiv_2411_16307
