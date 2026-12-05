import Mathlib

/-!
# Thirty-four families of wild solutions of the Erdős–Straus equation

Source: https://arxiv.org/abs/2609.29250 (Xiaoping Xu, Congruence Classes of Supporting the
Erdös-Straus Conjecture II: Wild Solutions), Theorems 3.1–3.5, 4.1 and 4.2.

For n = 24m + 1 the paper writes the Erdős–Straus equation 4/n = 1/n₁ + 1/n₂ + 1/n₃ as
4/n = 1/(6m + k) + (4k − 1)/((6m + k) n), multiplies the second fraction by a multiplier ℓ and
splits the new numerator into two summands. For each of thirty-four explicit integral
polynomial parametrizations of m (with k ∈ {1, …, 6}) it obtains an explicit solution
(n₁, n₂, n₃) = (6m + k, Y₁ (24m + 1), Y₂ (24m + 1)) with polynomial cofactors Y₁, Y₂; these are the
thirty-four families of wild solutions announced in the abstract. Theorems 3.1–3.5 treat
k = 1, …, 5 (seventeen families) and Theorems 4.1 and 4.2 treat k = 6 (seventeen families).

`main` states all of them: one conjunct for each family, with the parameters of the paper
(ℓ, r, s, t and c) ranging over the natural numbers, the side conditions of the paper kept as
hypotheses (for example 0 < r where the paper writes ℓ = 3r with 0 < r), and the paper's
hypothesis that m is a positive integer. The equation is read in the rationals.

Transcription notes. Each m is the displayed equation named in the comment, and Y₁, Y₂ are
read off the displayed solution that the theorem names. Two misprints are corrected from the
paper's own derivation: (4.30) reads m = 138r + 89 + c(138r + 89), while (4.29) and (4.31) give
m = 138r + 88 + c(138r + 89); and in (3.79) the multiplier is ℓ = 3r + 2 (from (3.74)), so the
cofactors are 6(3r + 2)(2c + 1) and 2(3r + 2)(2c + 1)(66r + 41) rather than the printed
6(3r + 1)(2c + 1) and 2(3r + 1)(2c + 1)(66r + 41).
-/

namespace OMA.S_arxiv_2609_29250

/-- `WildSolution m k Y₁ Y₂`: the triple (6m + k, Y₁ (24m + 1), Y₂ (24m + 1)) solves the
Erdős–Straus equation 4/(24m + 1) = 1/n₁ + 1/n₂ + 1/n₃ in the rationals. -/
def WildSolution (m k Y₁ Y₂ : ℤ) : Prop :=
  (4 : ℚ) / (24 * m + 1) = 1 / (6 * m + k) + 1 / (Y₁ * (24 * m + 1)) + 1 / (Y₂ * (24 * m + 1))

theorem main :
    -- Theorem 3.1: m as in (3.6)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 5*(ℓ:ℤ)-1+(c:ℤ)*(6*(ℓ:ℤ)-1) → WildSolution (5*(ℓ:ℤ)-1+(c:ℤ)*(6*(ℓ:ℤ)-1)) 1 (2*(ℓ:ℤ)*(6*(c:ℤ)+5)) (2*(ℓ:ℤ)*(6*(c:ℤ)+5)*(6*(ℓ:ℤ)-1))) ∧
    -- Theorem 3.2: m as in (3.14)
    (∀ r c : ℕ, 0 < r → 0 < 28*(r:ℤ)-1+(c:ℤ)*(42*(r:ℤ)-1) → WildSolution (28*(r:ℤ)-1+(c:ℤ)*(42*(r:ℤ)-1)) 2 (12*(r:ℤ)*(3*(c:ℤ)+2)) (12*(r:ℤ)*(3*(c:ℤ)+2)*(42*(r:ℤ)-1))) ∧
    -- Theorem 3.2: m as in (3.19)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+4+(c:ℤ)*(42*(r:ℤ)+13) → WildSolution (14*(r:ℤ)+4+(c:ℤ)*(42*(r:ℤ)+13)) 2 (4*(3*(r:ℤ)+1)*(3*(c:ℤ)+1)) (4*(3*(r:ℤ)+1)*(3*(c:ℤ)+1)*(42*(r:ℤ)+13))) ∧
    -- Theorem 3.2: m as in (3.26)
    (∀ r c : ℕ, 0 < 7*(r:ℤ)+3+(c:ℤ)*(21*(r:ℤ)+10) → WildSolution (7*(r:ℤ)+3+(c:ℤ)*(21*(r:ℤ)+10)) 2 (3*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)) (6*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)*(21*(r:ℤ)+10))) ∧
    -- Theorem 3.2: m as in (3.32)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+11+(c:ℤ)*(21*(r:ℤ)+17) → WildSolution (14*(r:ℤ)+11+(c:ℤ)*(21*(r:ℤ)+17)) 2 ((6*(r:ℤ)+5)*(3*(c:ℤ)+2)) (2*(6*(r:ℤ)+5)*(3*(c:ℤ)+2)*(21*(r:ℤ)+17))) ∧
    -- Theorem 3.2: m as in (3.40)
    (∀ r c : ℕ, 0 < r → 0 < 28*(r:ℤ)+3+(c:ℤ)*(42*(r:ℤ)+5) → WildSolution (28*(r:ℤ)+3+(c:ℤ)*(42*(r:ℤ)+5)) 2 (2*(6*(r:ℤ)+1)*(3*(c:ℤ)+2)) ((6*(r:ℤ)+1)*(3*(c:ℤ)+2)*(42*(r:ℤ)+5))) ∧
    -- Theorem 3.2: m as in (3.45)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+6+(c:ℤ)*(42*(r:ℤ)+19) → WildSolution (14*(r:ℤ)+6+(c:ℤ)*(42*(r:ℤ)+19)) 2 (6*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)) (3*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)*(42*(r:ℤ)+19))) ∧
    -- Theorem 3.3: m as in (3.52)
    (∀ r c : ℕ, 0 < 11*(r:ℤ)+3+(c:ℤ)*(22*(r:ℤ)+7) → WildSolution (11*(r:ℤ)+3+(c:ℤ)*(22*(r:ℤ)+7)) 3 (2*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)) (6*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)*(22*(r:ℤ)+7))) ∧
    -- Theorem 3.3: m as in (3.58)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)-1+(c:ℤ)*(66*(r:ℤ)-1) → WildSolution (33*(r:ℤ)-1+(c:ℤ)*(66*(r:ℤ)-1)) 3 (18*(r:ℤ)*(2*(c:ℤ)+1)) (18*(r:ℤ)*(2*(c:ℤ)+1)*(66*(r:ℤ)-1))) ∧
    -- Theorem 3.3: m as in (3.64)
    (∀ r c : ℕ, 0 < 33*(r:ℤ)+21+(c:ℤ)*(66*(r:ℤ)+43) → WildSolution (33*(r:ℤ)+21+(c:ℤ)*(66*(r:ℤ)+43)) 3 (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)) (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)*(66*(r:ℤ)+43))) ∧
    -- Theorem 3.3: m as in (3.71)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)+9+(c:ℤ)*(66*(r:ℤ)+19) → WildSolution (33*(r:ℤ)+9+(c:ℤ)*(66*(r:ℤ)+19)) 3 (6*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)) (2*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)*(66*(r:ℤ)+19))) ∧
    -- Theorem 3.3: m as in (3.77)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)+20+(c:ℤ)*(66*(r:ℤ)+41) → WildSolution (33*(r:ℤ)+20+(c:ℤ)*(66*(r:ℤ)+41)) 3 (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)) (2*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)*(66*(r:ℤ)+41))) ∧
    -- Theorem 3.4: m as in (3.83)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 10*(ℓ:ℤ)-1+(c:ℤ)*(30*(ℓ:ℤ)-1) → WildSolution (10*(ℓ:ℤ)-1+(c:ℤ)*(30*(ℓ:ℤ)-1)) 4 (4*(ℓ:ℤ)*(3*(c:ℤ)+1)) (4*(ℓ:ℤ)*(3*(c:ℤ)+1)*(30*(ℓ:ℤ)-1))) ∧
    -- Theorem 3.4: m as in (3.89)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 10*(ℓ:ℤ)+4+(c:ℤ)*(15*(ℓ:ℤ)+7) → WildSolution (10*(ℓ:ℤ)+4+(c:ℤ)*(15*(ℓ:ℤ)+7)) 4 ((2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)) (2*(2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)*(15*(ℓ:ℤ)+7))) ∧
    -- Theorem 3.4: m as in (3.95)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 20*(ℓ:ℤ)+8+(c:ℤ)*(30*(ℓ:ℤ)+13) → WildSolution (20*(ℓ:ℤ)+8+(c:ℤ)*(30*(ℓ:ℤ)+13)) 4 (2*(2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)) ((2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)*(30*(ℓ:ℤ)+13))) ∧
    -- Theorem 3.5: m as in (3.103)
    (∀ r c : ℕ, 0 < r → 0 < 19*(r:ℤ)-1+(c:ℤ)*(114*(r:ℤ)-1) → WildSolution (19*(r:ℤ)-1+(c:ℤ)*(114*(r:ℤ)-1)) 5 (6*(r:ℤ)*(6*(c:ℤ)+1)) (6*(r:ℤ)*(6*(c:ℤ)+1)*(114*(r:ℤ)-1))) ∧
    -- Theorem 3.5: m as in (3.109)
    (∀ r c : ℕ, 0 < 95*(r:ℤ)+30+(c:ℤ)*(114*(r:ℤ)+37) → WildSolution (95*(r:ℤ)+30+(c:ℤ)*(114*(r:ℤ)+37)) 5 (2*(3*(r:ℤ)+1)*(6*(c:ℤ)+5)) (2*(3*(r:ℤ)+1)*(6*(c:ℤ)+5)*(114*(r:ℤ)+37))) ∧
    -- Theorem 4.1: m as in (4.5)
    (∀ r c : ℕ, 0 < 46*(r:ℤ)+14+(c:ℤ)*(46*(r:ℤ)+15) → WildSolution (46*(r:ℤ)+14+(c:ℤ)*(46*(r:ℤ)+15)) 6 (4*(3*(r:ℤ)+1)*((c:ℤ)+1)) (12*(3*(r:ℤ)+1)*((c:ℤ)+1)*(46*(r:ℤ)+15))) ∧
    -- Theorem 4.1: m as in (4.11)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)-2+(c:ℤ)*(138*(r:ℤ)-1) → WildSolution (138*(r:ℤ)-2+(c:ℤ)*(138*(r:ℤ)-1)) 6 (36*(r:ℤ)*((c:ℤ)+1)) (36*(r:ℤ)*((c:ℤ)+1)*(138*(r:ℤ)-1))) ∧
    -- Theorem 4.1: m as in (4.17)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+90+(c:ℤ)*(138*(r:ℤ)+91) → WildSolution (138*(r:ℤ)+90+(c:ℤ)*(138*(r:ℤ)+91)) 6 (12*(3*(r:ℤ)+2)*((c:ℤ)+1)) (12*(3*(r:ℤ)+2)*((c:ℤ)+1)*(138*(r:ℤ)+91))) ∧
    -- Theorem 4.1: m as in (4.24)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+42+(c:ℤ)*(138*(r:ℤ)+43) → WildSolution (138*(r:ℤ)+42+(c:ℤ)*(138*(r:ℤ)+43)) 6 (12*(3*(r:ℤ)+1)*((c:ℤ)+1)) (4*(3*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+43))) ∧
    -- Theorem 4.1: m as in (4.30)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+88+(c:ℤ)*(138*(r:ℤ)+89) → WildSolution (138*(r:ℤ)+88+(c:ℤ)*(138*(r:ℤ)+89)) 6 (12*(3*(r:ℤ)+2)*((c:ℤ)+1)) (4*(3*(r:ℤ)+2)*((c:ℤ)+1)*(138*(r:ℤ)+89))) ∧
    -- Theorem 4.2: m as in (4.37)
    (∀ r c : ℕ, 0 < 23*(r:ℤ)+18+(c:ℤ)*(23*(r:ℤ)+19) → WildSolution (23*(r:ℤ)+18+(c:ℤ)*(23*(r:ℤ)+19)) 6 ((6*(r:ℤ)+5)*((c:ℤ)+1)) (6*(6*(r:ℤ)+5)*((c:ℤ)+1)*(23*(r:ℤ)+19))) ∧
    -- Theorem 4.2: m as in (4.43)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+10+(c:ℤ)*(69*(r:ℤ)+11) → WildSolution (69*(r:ℤ)+10+(c:ℤ)*(69*(r:ℤ)+11)) 6 (3*(6*(r:ℤ)+1)*((c:ℤ)+1)) (6*(6*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+11))) ∧
    -- Theorem 4.2: m as in (4.49)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+33+(c:ℤ)*(69*(r:ℤ)+34) → WildSolution (69*(r:ℤ)+33+(c:ℤ)*(69*(r:ℤ)+34)) 6 (9*(2*(r:ℤ)+1)*((c:ℤ)+1)) (18*(2*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+34))) ∧
    -- Theorem 4.2: m as in (4.56)
    (∀ r c : ℕ, 0 < r → 0 < 46*(r:ℤ)+6+(c:ℤ)*(46*(r:ℤ)+7) → WildSolution (46*(r:ℤ)+6+(c:ℤ)*(46*(r:ℤ)+7)) 6 (2*(6*(r:ℤ)+1)*((c:ℤ)+1)) (3*(6*(r:ℤ)+1)*((c:ℤ)+1)*(46*(r:ℤ)+7))) ∧
    -- Theorem 4.2: m as in (4.62)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+66+(c:ℤ)*(138*(r:ℤ)+67) → WildSolution (138*(r:ℤ)+66+(c:ℤ)*(138*(r:ℤ)+67)) 6 (18*(2*(r:ℤ)+1)*((c:ℤ)+1)) (9*(2*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+67))) ∧
    -- Theorem 4.2: m as in (4.88)
    (∀ s t : ℕ, 0 < 73+74*(t:ℤ)+92*(s:ℤ)*((t:ℤ)+1) → WildSolution (73+74*(t:ℤ)+92*(s:ℤ)*((t:ℤ)+1)) 6 (4*(6*(s:ℤ)+5)*((t:ℤ)+1)) (3*(6*(s:ℤ)+5)*((t:ℤ)+1)*(46*(s:ℤ)+37))) ∧
    -- Theorem 4.2: m as in (4.92)
    (∀ ℓ t : ℕ, 0 < ℓ ∧ ¬ 3 ∣ 46 * ℓ + 19 → 0 < 37+38*(t:ℤ)+92*(ℓ:ℤ)*((t:ℤ)+1) → WildSolution (37+38*(t:ℤ)+92*(ℓ:ℤ)*((t:ℤ)+1)) 6 (12*(2*(ℓ:ℤ)+1)*((t:ℤ)+1)) (3*(2*(ℓ:ℤ)+1)*((t:ℤ)+1)*(46*(ℓ:ℤ)+19))) ∧
    -- Theorem 4.2: m as in (4.68)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+112+(c:ℤ)*(138*(r:ℤ)+113) → WildSolution (138*(r:ℤ)+112+(c:ℤ)*(138*(r:ℤ)+113)) 6 (6*(6*(r:ℤ)+5)*((c:ℤ)+1)) (3*(6*(r:ℤ)+5)*((c:ℤ)+1)*(138*(r:ℤ)+113))) ∧
    -- Theorem 4.2: m as in (4.75)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+9+(c:ℤ)*(69*(r:ℤ)+10) → WildSolution (69*(r:ℤ)+9+(c:ℤ)*(69*(r:ℤ)+10)) 6 (3*(6*(r:ℤ)+1)*((c:ℤ)+1)) (2*(6*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+10))) ∧
    -- Theorem 4.2: m as in (4.81)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+55+(c:ℤ)*(69*(r:ℤ)+56) → WildSolution (69*(r:ℤ)+55+(c:ℤ)*(69*(r:ℤ)+56)) 6 (3*(6*(r:ℤ)+5)*((c:ℤ)+1)) (2*(6*(r:ℤ)+5)*((c:ℤ)+1)*(69*(r:ℤ)+56))) ∧
    -- Theorem 4.2: m as in (4.98)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)+16+(c:ℤ)*(138*(r:ℤ)+17) → WildSolution (138*(r:ℤ)+16+(c:ℤ)*(138*(r:ℤ)+17)) 6 (6*(6*(r:ℤ)+1)*((c:ℤ)+1)) ((6*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+17))) ∧
    -- Theorem 4.2: m as in (4.104)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)+108+(c:ℤ)*(138*(r:ℤ)+109) → WildSolution (138*(r:ℤ)+108+(c:ℤ)*(138*(r:ℤ)+109)) 6 (6*(6*(r:ℤ)+5)*((c:ℤ)+1)) ((6*(r:ℤ)+5)*((c:ℤ)+1)*(138*(r:ℤ)+109))) := by
  sorry

end OMA.S_arxiv_2609_29250
