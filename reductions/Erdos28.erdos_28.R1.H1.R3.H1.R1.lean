import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3

/-!
# Erdős–Turán cap-7 prefix obstruction at 657: Sym² capacity pruning and involution-parity pigeonhole

Target `OMA.R_Erdos28_erdos_28_R1_H1_R3.H1` asks to show that every `S ⊆ [0, 657]` whose pairwise
sums cover `[0, 657]` admits some `n ≤ 657` with `7 < sumRep (S : Set ℕ) n`.

We establish three unconditional combinatorial reductions before splitting the surviving search
space into four balanced lower-half cardinality bands:

1. **Forced small and upper-half basis elements (`forced_elements`)**:
   Covering `0`, `1`, `3`, and `657` forces `0 ∈ S`, `1 ∈ S`, `2 ∈ S ∨ 3 ∈ S`, and at least one
   element of `S` in `[329, 657]` (`1 ≤ (S.filter (328 < ·)).card`).

2. **Unordered-pair `Sym²` prefix capacity bounds (`sym2_cover_capacity` & corollaries)**:
   For any prefix `[0, t]`, unordered pairs inside `S ∩ (t / 2, t]` exceed `t` and cannot help
   cover `[0, t]`, giving `2 (t + 1) + b (b + 1) ≤ a (a + 1)` where `a = |S ∩ [0, t]|` and
   `b = |S ∩ (t / 2, t]|`. Instantiating at `t = 164`, `328`, and `657` unconditionally yields:
   - `18 ≤ (S.filter (· ≤ 164)).card`,
   - `26 ≤ (S.filter (· ≤ 328)).card`,
   - `36 ≤ S.card`, and the sharp cross-capacity coupling
     `1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1)`.

3. **Involution-parity strict-pair pigeonhole upper bound (`half_card_le_63`)**:
   Under `∀ n ≤ 657, sumRep (S : Set ℕ) n ≤ 7`, swapping coordinates pairs off-diagonal
   representations `(a, b)` and `(b, a)`, so `2 * |{(a, b) ∈ S × S | a < b ∧ a + b = n}| ≤ 7`,
   forcing at most `3` strict pairs per sum `n` (improving the naive `7 / 2` bound by parity).
   Since all `k (k - 1) / 2` strict pairs from `S ∩ [0, 328]` have sums in `[1, 655]` (`655`
   sums), we obtain `k (k - 1) ≤ 2 * (3 * 655) = 3930`, forcing `k ≤ 63` (`64 * 63 = 4032 > 3930`).
   Hence every set with `64 ≤ (S.filter (· ≤ 328)).card` is resolved unconditionally.

The surviving interval `26 ≤ (S.filter (· ≤ 328)).card ≤ 63` (`38` cardinalities) is partitioned
into four balanced bands `H1` (`26..34`), `H2` (`35..43`), `H3` (`44..53`), and `H4` (`54..63`),
carrying all proved structural invariants.
-/

-- Credit: @7fff-zip

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1

open Finset AdditiveCombinatorics

/-- Algebraic helper `2 * C(m + 1, 2) = m * (m + 1)`. -/
private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose (m + 1) 2 = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

/-- Forced small elements (`0`, `1`, `2 ∨ 3`) and nonemptiness of the upper half `(328, 657]`. -/
private lemma forced_elements {S : Finset ℕ}
    (hcov : ∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) :
    0 ∈ S ∧ 1 ∈ S ∧ (2 ∈ S ∨ 3 ∈ S) ∧ 1 ≤ (S.filter (328 < ·)).card := by
  have h0 : 0 ∈ S := by
    obtain ⟨a, ha, b, _, hab⟩ := hcov 0 (by omega)
    have : a = 0 := by omega
    exact this ▸ ha
  have h1 : 1 ∈ S := by
    obtain ⟨a, ha, b, hb, hab⟩ := hcov 1 (by omega)
    rcases (show a = 1 ∨ b = 1 by omega) with rfl | rfl <;> assumption
  have h23 : 2 ∈ S ∨ 3 ∈ S := by
    obtain ⟨a, ha, b, hb, hab⟩ := hcov 3 (by omega)
    rcases (show a = 2 ∨ b = 2 ∨ a = 3 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inl hb
    · exact Or.inr ha
    · exact Or.inr hb
  have hup : 1 ≤ (S.filter (328 < ·)).card := by
    obtain ⟨a, ha, b, hb, hab⟩ := hcov 657 le_rfl
    have hne : (S.filter (328 < ·)).Nonempty := by
      by_cases h : 328 < a
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
      · exact ⟨b, Finset.mem_filter.mpr ⟨hb, by omega⟩⟩
    exact Finset.card_pos.mpr hne
  exact ⟨h0, h1, h23, hup⟩

/-- Unordered-pair `Sym²` prefix capacity inequality discarding unusable upper-half pairs. -/
private lemma sym2_cover_capacity {S : Finset ℕ} {t : ℕ}
    (hcov : ∀ n ≤ t, ∃ a ∈ S, ∃ b ∈ S, a + b = n) :
    2 * (t + 1) +
        ((S.filter (· ≤ t)).filter (fun a => t < 2 * a)).card *
          (((S.filter (· ≤ t)).filter (fun a => t < 2 * a)).card + 1) ≤
      (S.filter (· ≤ t)).card * ((S.filter (· ≤ t)).card + 1) := by
  classical
  let A := S.filter (· ≤ t)
  let B := A.filter (fun a => t < 2 * a)
  let pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨Nat.add, Nat.add_comm⟩
  have hincl : Finset.Iic t ⊆ (A.sym2 \ B.sym2).image pairSum := by
    intro n hn
    have hnt := Finset.mem_Iic.mp hn
    obtain ⟨a, ha, b, hb, hab⟩ := hcov n hnt
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, by omega⟩
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨hb, by omega⟩
    refine Finset.mem_image.mpr ⟨Sym2.mk a b, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mk_mem_sym2_iff.mpr ⟨haA, hbA⟩
    · intro hB
      obtain ⟨h1, h2⟩ := Finset.mk_mem_sym2_iff.mp hB
      have ha2 : t < 2 * a := (Finset.mem_filter.mp h1).2
      have hb2 : t < 2 * b := (Finset.mem_filter.mp h2).2
      omega
    · simpa [pairSum] using hab
  have hle := (Finset.card_le_card hincl).trans Finset.card_image_le
  rw [Nat.card_Iic] at hle
  have hb : B ⊆ A := Finset.filter_subset _ _
  have hsize := Finset.card_sdiff_add_card_eq_card (Finset.sym2_mono hb)
  rw [Finset.card_sym2, Finset.card_sym2] at hsize
  have hA2 := two_mul_choose_two A.card
  have hB2 := two_mul_choose_two B.card
  dsimp only [A, B] at hle hsize hA2 hB2
  omega

/-- Coordinate-swap involution gives `2 * |{(a, b) ∈ S × S | a < b ∧ a + b = n}| ≤ sumRep S n`. -/
private lemma two_mul_strict_pairs_le_sumRep (S : Finset ℕ) (n : ℕ) :
    2 * ((Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)).card ≤
      sumRep (S : Set ℕ) n := by
  classical
  let U := (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)
  have hdisj : Disjoint U (U.image Prod.swap) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    dsimp only [U] at hp1
    have hlt1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2.1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
    dsimp only [U] at hq
    have hlt2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
    change q.2 < q.1 at hlt1
    omega
  have hswap : (U.image Prod.swap).card = U.card :=
    Finset.card_image_of_injective U Prod.swap_injective
  simp only [sumRep_def, Finset.mem_coe]
  calc 2 * U.card = U.card + (U.image Prod.swap).card := by rw [hswap, two_mul]
    _ = (U ∪ U.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · dsimp only [U] at hp
        obtain ⟨hanti, _, h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hanti, h1, h2⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        dsimp only [U] at hq
        obtain ⟨hanti, _, h1, h2⟩ := Finset.mem_filter.mp hq
        have hsum : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
        exact Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change q.2 + q.1 = n; omega), h2, h1⟩

/-- Strict off-diagonal pair count inside `T ×ˢ T`: `2 * |{a < b}| + |T| = |T| ^ 2`. -/
private lemma two_mul_lt_filter_prod_card (T : Finset ℕ) :
    2 * ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)).card + T.card = T.card ^ 2 := by
  let P := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)
  let Q := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.2 < p.1)
  let D := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 = p.2)
  have hpart : P ∪ Q ∪ D = T ×ˢ T := by
    ext ⟨a, b⟩
    by_cases hab : a ∈ T ∧ b ∈ T
    · simp [P, Q, D, hab.1, hab.2]
      omega
    · simp [P, Q, D]
      tauto
  have hdisjPQ : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hdisjD : Disjoint (P ∪ Q) D := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have hd := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hp | hq
    · have h1 := (Finset.mem_filter.mp hp).2; omega
    · have h2 := (Finset.mem_filter.mp hq).2; omega
  have hQeq : Q = P.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Q, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
  have hDeq : D = T.image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hQcard : Q.card = P.card := by
    rw [hQeq]
    exact Finset.card_image_of_injective P Prod.swap_injective
  have hDcard : D.card = T.card := by
    rw [hDeq]
    exact Finset.card_image_of_injective T (fun _ _ h => (Prod.mk.inj h).1)
  have htot : (P ∪ Q ∪ D).card = T.card ^ 2 := by
    rw [hpart, Finset.card_product, sq]
  rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjPQ,
    hQcard, hDcard] at htot
  dsimp only [P] at htot
  omega

/-- Symbolic strict-pair pigeonhole over `[1, M]` under representation cap `7`. -/
private lemma strict_prod_le_three_mul {S T : Finset ℕ} {M : ℕ}
    (hTS : T ⊆ S)
    (hsum_le : ∀ a ∈ T, ∀ b ∈ T, a < b → a + b ≤ M)
    (hcap : ∀ n ≤ M, sumRep (S : Set ℕ) n ≤ 7) :
    ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ 3 * M := by
  let U := fun n : ℕ =>
    (Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)
  have hsub : (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2) ⊆ (Finset.Icc 1 M).biUnion U := by
    intro p hp
    obtain ⟨hpT, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpT
    have hleM : p.1 + p.2 ≤ M := hsum_le p.1 hp1 p.2 hp2 hlt
    refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_Icc.mpr ⟨by omega, hleM⟩, ?_⟩
    dsimp only [U]
    exact Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl, hlt, hTS hp1, hTS hp2⟩
  have hU3 : ∀ n ∈ Finset.Icc 1 M, (U n).card ≤ 3 := by
    intro n hn
    have h1 := two_mul_strict_pairs_le_sumRep S n
    have h2 := hcap n (Finset.mem_Icc.mp hn).2
    dsimp only [U]
    omega
  calc ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)).card
      ≤ ((Finset.Icc 1 M).biUnion U).card := Finset.card_le_card hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (U n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ Finset.Icc 1 M, 3 := Finset.sum_le_sum hU3
    _ = 3 * M := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega

/-- Parity-sharpened strict-pair pigeonhole: if `∀ n ≤ 657, sumRep S n ≤ 7`, then
`|S ∩ [0, 328]| ≤ 63`. -/
private lemma half_card_le_63 {S : Finset ℕ}
    (hcap : ∀ n ≤ 657, sumRep (S : Set ℕ) n ≤ 7) :
    (S.filter (· ≤ 328)).card ≤ 63 := by
  let T := S.filter (· ≤ 328)
  have hP_le : ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ 3 * 655 := by
    refine strict_prod_le_three_mul (Finset.filter_subset _ _) ?_ (fun n hn => hcap n (by omega))
    intro a ha b hb hlt
    have ha_le : a ≤ 328 := (Finset.mem_filter.mp ha).2
    have hb_le : b ≤ 328 := (Finset.mem_filter.mp hb).2
    omega
  have hprod := two_mul_lt_filter_prod_card T
  by_contra! hgt
  change 64 ≤ T.card at hgt
  nlinarith

/-- Band 1: lower-half cardinality `|S ∩ [0, 328]| ∈ [26, 34]`. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 26 34 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

/-- Band 2: lower-half cardinality `|S ∩ [0, 328]| ∈ [35, 43]`. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 35 43 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

/-- Band 3: lower-half cardinality `|S ∩ [0, 328]| ∈ [44, 53]`. -/
def H3 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 44 53 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

/-- Band 4: lower-half cardinality `|S ∩ [0, 328]| ∈ [54, 63]`. -/
def H4 : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Iic 657 →
    (∀ n ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    0 ∈ S → 1 ∈ S → (2 ∈ S ∨ 3 ∈ S) →
    18 ≤ (S.filter (· ≤ 164)).card →
    36 ≤ S.card →
    1 ≤ (S.filter (328 < ·)).card →
    1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) →
    (S.filter (· ≤ 328)).card ∈ Finset.Icc 54 63 →
    ∃ n ≤ 657, 7 < sumRep (S : Set ℕ) n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos28_erdos_28_R1_H1_R3.H1 := by
  intro h1 h2 h3 h4 S hS hcov
  obtain ⟨h0, h1S, h23, hup⟩ := forced_elements hcov
  have hcap164 := sym2_cover_capacity (S := S) (t := 164) (fun n hn => hcov n (by omega))
  have hk164 : 18 ≤ (S.filter (· ≤ 164)).card := by
    by_contra! hlt
    nlinarith
  have hcap328 := sym2_cover_capacity (S := S) (t := 328) (fun n hn => hcov n (by omega))
  have hk26 : 26 ≤ (S.filter (· ≤ 328)).card := by
    by_contra! hlt
    nlinarith
  have hcap657 := sym2_cover_capacity (S := S) (t := 657) hcov
  have hA657 : S.filter (· ≤ 657) = S :=
    Finset.filter_true_of_mem fun x hx => Finset.mem_Iic.mp (hS hx)
  have hB657 : S.filter (fun a => 657 < 2 * a) = S.filter (328 < ·) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
      omega
    · simp [hx]
  rw [hA657, hB657] at hcap657
  have hpartS : (S.filter (· ≤ 328)).card + (S.filter (328 < ·)).card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
        omega
      · simp [hx]
    · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have ha := (Finset.mem_filter.mp hx1).2
      have hb := (Finset.mem_filter.mp hx2).2
      omega
  have hcard36 : 36 ≤ S.card := by
    by_contra! hlt
    nlinarith
  have hcross :
      1316 ≤ (S.filter (· ≤ 328)).card * (2 * S.card - (S.filter (· ≤ 328)).card + 1) := by
    let k := (S.filter (· ≤ 328)).card
    let m := (S.filter (328 < ·)).card
    change k + m = S.card at hpartS
    have hsub_eq : 2 * S.card - k + 1 = k + 1 + 2 * m := by omega
    change 1316 ≤ k * (2 * S.card - k + 1)
    rw [hsub_eq]
    have hid : S.card * (S.card + 1) = k * (k + 1 + 2 * m) + m * (m + 1) := by
      rw [← hpartS]
      ring
    change 2 * (657 + 1) + m * (m + 1) ≤ S.card * (S.card + 1) at hcap657
    linarith
  by_contra! hcap
  have hk63 : (S.filter (· ≤ 328)).card ≤ 63 := half_card_le_63 hcap
  by_cases hb1 : (S.filter (· ≤ 328)).card ≤ 34
  · obtain ⟨n, hn, hgt⟩ := h1 S hS hcov h0 h1S h23 hk164 hcard36 hup hcross
      (Finset.mem_Icc.mpr ⟨hk26, hb1⟩)
    exact (hcap n hn).not_gt hgt
  · by_cases hb2 : (S.filter (· ≤ 328)).card ≤ 43
    · obtain ⟨n, hn, hgt⟩ := h2 S hS hcov h0 h1S h23 hk164 hcard36 hup hcross
        (Finset.mem_Icc.mpr ⟨by omega, hb2⟩)
      exact (hcap n hn).not_gt hgt
    · by_cases hb3 : (S.filter (· ≤ 328)).card ≤ 53
      · obtain ⟨n, hn, hgt⟩ := h3 S hS hcov h0 h1S h23 hk164 hcard36 hup hcross
          (Finset.mem_Icc.mpr ⟨by omega, hb3⟩)
        exact (hcap n hn).not_gt hgt
      · obtain ⟨n, hn, hgt⟩ := h4 S hS hcov h0 h1S h23 hk164 hcard36 hup hcross
          (Finset.mem_Icc.mpr ⟨by omega, hk63⟩)
        exact (hcap n hn).not_gt hgt

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1
