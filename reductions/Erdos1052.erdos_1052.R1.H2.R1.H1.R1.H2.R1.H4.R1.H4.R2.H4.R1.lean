import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4.R1

Credit: @Asynonymous.

The step bounds the 2-adic valuation `a` of a unitary perfect `n = 2^a * 17^e * prod P` with
`a % 8 = 4`, `64 ∣ e`, `5 ∤ n`, `{3, 7, 11, 13, 31} ∣ n` and at least two of `43, 61, 67` in `P`.
This reduction splits the pair disjunction into its three cases; in each case the balance
`v_q(2^a+1) + v_q(17^e+1) + sum_{p in P} v_q(p+1) = 1` (for `q` in `P`, `q` odd, `q ≠ 17`) forces
a different supplier chain, so each hypothesis below is a strictly narrower open problem:

* Shared to all cases (`a = 4u`, `u` odd, `e` even):
  - `3` is never a root (`3 ∤ 2^a+1` since `a` is even; `3 ∤ 17^e+1` since `e` is even and
    `17 ≡ -1 mod 3`), so `sum_{p in P} v_3(p+1) = 1`; `11 ∈ P` with `v_3(12) = 1` makes `11`
    the unique supplier of `3`, hence every `p ∈ P`, `p ≠ 11`, satisfies `p ≡ 1 (mod 3)`.
  - `7` is never a root (powers of 2 mod 7 avoid -1; `17 ≡ 3 mod 7` has order 6 and `e` is even),
    so `7`'s unique supplier is `13` (`v_7(14) = 1`).
  - `13` is never a root (`2^a ≡ -1 mod 13` needs `a ≡ 6 mod 12`, impossible for `a = 4u`;
    `17 ≡ 4 mod 13` has order 6 and `-1` needs `e ≡ 3 mod 6`, even `e` impossible), so `13`'s
    unique supplier is `p₁ ≡ -1 (mod 13)` with `p₁ ≡ 1 (mod 3)`, i.e. `p₁ ≡ 25 (mod 39)`,
    `p₁ ≥ 103`.
  - `11` is never a root (`2^a ≡ -1 mod 11` needs `a ≡ 5 mod 10`, `a = 4u` even; `17 ≡ 6 mod 11`
    has order 10, `-1` needs `e ≡ 5 mod 10`, impossible), `31` is never a root (`ord_31(2) = 5`
    is odd; `ord_31(17) = 30`, `-1` needs `e ≡ 15 mod 30`, impossible).
  - `17`-supply: by LTE `v_17(2^a+1) = 1 + v_17(u)`, so `e = 1 + v_17(u) + Σ_{p ∈ P, 17 ∣ p+1}
    v_17(p+1) ≥ 64`; every `17`-supplier `p ≠ 11` is `p ≡ 16 (mod 17)` and `p ≡ 1 (mod 3)`,
    i.e. `p ≡ 67 (mod 51)`, `p ∈ {67, 271, 373, ...}`.
  - `a ≠ 4` in every case: the forced abundance `(4/3)(8/7)(12/11)(14/13)(32/31)` times the
    smallest pair product `(62/61)(68/67)` exceeds `32/17 = 2/(1+2^-4)`.

* `H1` (`43, 61 ∈ P`): `11`'s unique supplier is `43` (`v_11(44) = 1`) and `31`'s unique supplier
  is `61` (`v_31(62) = 1`); `43` itself is a child with supplier `≡ 85 (mod 129)`, `≥ 601`
  (`ord_43(2) = 14`, `ord_43(17) = 21`, both miss `-1` for `a = 4u` even, `e` even).
* `H2` (`43, 67 ∈ P`, `61 ∉ P`): `11`'s unique supplier is `43`; `31`'s supplier is
  `p ≡ 30 (mod 31)`, `p ≡ 1 (mod 3)`, i.e. `p ≡ 61 (mod 93)` with `p ≠ 61`, so `p ≥ 433`.
* `H3` (`61, 67 ∈ P`, `43 ∉ P`): `31`'s unique supplier is `61`; `11`'s supplier is
  `p ≡ 10 (mod 11)`, `p ≡ 1 (mod 3)`, i.e. `p ≡ 10 (mod 33)` with `p ≠ 43`, so `p ≥ 109`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1

-- H1: 43 and 61 divide n (so 11 <- 43 and 31 <- 61 are forced suppliers).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 43 and 67 divide n and 61 does not (then 31's supplier is ≡ 61 mod 93, ≥ 433;
-- if 61 also divides, the situation is covered by H1).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ¬ 61 ∣ n → 43 ∣ n → 67 ∣ n →
    padicValNat 2 n ≤ A

-- H3: 61 and 67 divide n and 43 does not (then 11's supplier is ≡ 10 mod 33, ≥ 109;
-- if 43 also divides, the situation is covered by H1).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ¬ 43 ∣ n → 61 ∣ n → 67 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hu hsq he ha h5 hsmall hpair => ?_⟩
  rcases hpair with ⟨h43, h61⟩ | ⟨h43, h67⟩ | ⟨h61, h67⟩
  · exact (h1 n hu hsq he ha h5 hsmall h43 h61).trans (le_max_left _ _)
  · by_cases h61 : 61 ∣ n
    · exact (h1 n hu hsq he ha h5 hsmall h43 h61).trans (le_max_left _ _)
    · exact (h2 n hu hsq he ha h5 hsmall h61 h43 h67).trans
        (le_max_of_le_right (le_max_left _ _))
  · by_cases h43 : 43 ∣ n
    · exact (h1 n hu hsq he ha h5 hsmall h43 h61).trans (le_max_left _ _)
    · exact (h3 n hu hsq he ha h5 hsmall h43 h61 h67).trans
        (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1
