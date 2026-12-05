import OMAReductions.R_Erdos101_erdos_101_R6
import Mathlib.Algebra.MvPolynomial.Polynomial

-- Reduction Erdos101.erdos_101.R6.H2.R2 of step Erdos101.erdos_101.R6.H2
-- Credit: @Dolcruz

/-!
# Four-web rainbow regularization and dual cubic curve exclusion for 4-fold concurrencies

This reduction attacks `Erdos101.erdos_101.R6.H2` (dual minimum-degree 4-fold concurrency
sparsity for non-vertical lines `y = a 0 * x - a 1`) in three unconditional stages proved in
`main`:

1. **First-moment 4-web partitioning**: Averaging over all `4^|A|` four-colorings of the dual
   line set `A`, every 4-fold concurrency vertex `q ∈ Q` receives all four colors in exact
   proportion `4! / 4⁴ = 3 / 32`. Thus `A` partitions into four pairwise disjoint families
   `A0, A1, A2, A3` whose rainbow 4-web concurrency set `Q_rb ⊆ Q` has cardinality at least
   `(3 / 32) |Q|`.

2. **Minimum-degree 4-web peeling**: Choosing a minimum-cardinality subset `A' ⊆ A` preserving
   the surplus `(3η / 64) |A|² + |A'| · (3η / 64) |A| ≤ |Q_rb(A')|` yields four pairwise disjoint
   subfamilies `A0*, A1*, A2*, A3*` and a 4-web concurrency set `Q* ⊆ Q_rb` with `|Q*| ≥ ρ |A|²`,
   every surviving line incident to at least `ρ |A|` vertices of `Q*`, and every part of linear
   size `|A_i*| ≥ ρ |A|` (where `ρ = 3η / 64`).

3. **Unconditional dual low-degree curve exclusion (`deg F ≤ 3`)**: Since the incidence relation
   `q 1 = a 0 * q 0 - a 1` is linear in the dual parameters `(a 0, a 1)` (parametrized directly
   by `a 0`), any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree at most `3` vanishing on four
   dual parameters incident to `q` vanishes along the entire dual line `a 1 = q 0 * a 0 - q 1`.
   Intersecting with a generic transversal line through a non-zero point of `F` shows that at
   most `3` concurrency vertices can have all four incident line parameters on `Z(F)`.

This splits `Erdos101.erdos_101.R6.H2` cleanly into:
- `H1`: bounded-degree dual algebraic curve concentration for regularized 4-webs of lines, and
- `H2`: subquadratic 4-fold concurrency sparsity on dual algebraic curves of degree `4 ≤ deg F ≤ d`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Dual algebraic curve concentration for regularized 4-webs of non-vertical lines: given four
pairwise disjoint line families `A0, A1, A2, A3 ⊆ ℝ²` with no 5 concurrent, linear part sizes,
linear minimum degree on every line, and quadratically many rainbow 4-web concurrency vertices
`Q`, some nonzero bounded-degree polynomial in dual parameters `(a 0, a 1)` vanishes on all four
lines incident to quadratically many vertices of `Q`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A0 A1 A2 A3 Q : Finset ℝ²,
      let U := A0 ∪ A1 ∪ A2 ∪ A3
      N ≤ U.card →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      ρ * (U.card : ℝ) ≤ A0.card → ρ * (U.card : ℝ) ≤ A1.card →
      ρ * (U.card : ℝ) ≤ A2.card → ρ * (U.card : ℝ) ≤ A3.card →
      ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
      (∀ q ∈ Q,
        (A0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1) →
      (∀ a ∈ U, ρ * (U.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (U.card : ℝ) ^ 2 ≤
          (Q.filter (fun q => ∀ a ∈ U, q 1 = a 0 * q 0 - a 1 →
            MvPolynomial.eval (fun i => a i) F = 0)).card

/-- Subquadratic 4-fold concurrency sparsity for dual line parameters lying on an algebraic curve
of degree between `4` and `d`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ S Q : Finset ℝ², N ≤ S.card →
      (∀ q : ℝ², (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ a ∈ S, MvPolynomial.eval (fun i => a i) F = 0) →
        (Q.card : ℝ) < c * (S.card : ℝ) ^ 2

/- Section 1. Dual incidence geometry and pairwise intersection bounds -/

lemma r2_coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dual_unique_inter {a b q1 q2 : ℝ²} (hne : a ≠ b)
    (h1a : q1 1 = a 0 * q1 0 - a 1) (h1b : q1 1 = b 0 * q1 0 - b 1)
    (h2a : q2 1 = a 0 * q2 0 - a 1) (h2b : q2 1 = b 0 * q2 0 - b 1) : q1 = q2 := by
  have hd0 : a 0 - b 0 ≠ 0 := by
    intro h0
    apply hne
    apply r2_coords_eq
    · linarith
    · have ha0 : a 0 = b 0 := by linarith
      rw [ha0] at h1a
      linarith
  have hq0 : q1 0 = q2 0 := by
    have e1 : (a 0 - b 0) * q1 0 = a 1 - b 1 := by linarith
    have e2 : (a 0 - b 0) * q2 0 = a 1 - b 1 := by linarith
    exact mul_left_cancel₀ hd0 (e1.trans e2.symm)
  apply r2_coords_eq hq0
  rw [h1a, h2a, hq0]

lemma dual_card_le_prod_parts {X Y Q : Finset ℝ²} (hdisj : Disjoint X Y)
    (hQ : ∀ q ∈ Q, (∃ a ∈ X, q 1 = a 0 * q 0 - a 1) ∧ (∃ b ∈ Y, q 1 = b 0 * q 0 - b 1)) :
    Q.card ≤ X.card * Y.card := by
  have hex : ∀ q ∈ Q, ∃ p : ℝ² × ℝ², p.1 ∈ X ∧ p.2 ∈ Y ∧
      q 1 = p.1 0 * q 0 - p.1 1 ∧ q 1 = p.2 0 * q 0 - p.2 1 := by
    intro q hq
    obtain ⟨⟨a, ha, hqa⟩, ⟨b, hb, hqb⟩⟩ := hQ q hq
    exact ⟨(a, b), ha, hb, hqa, hqb⟩
  choose f hfX hfY hfa hfb using hex
  let g : ℝ² → ℝ² × ℝ² := fun q => if h : q ∈ Q then f q h else (0, 0)
  have hle : Q.card ≤ (X ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro q hq
      have hqm : q ∈ Q := hq
      change g q ∈ X ×ˢ Y
      dsimp only [g]
      rw [dif_pos hqm]
      exact Finset.mem_product.mpr ⟨hfX q hqm, hfY q hqm⟩
    · intro q1 hq1 q2 hq2 heq
      have h1 : q1 ∈ Q := hq1
      have h2 : q2 ∈ Q := hq2
      have hfeq : f q1 h1 = f q2 h2 := by
        change g q1 = g q2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have hne : (f q1 h1).1 ≠ (f q1 h1).2 := fun h =>
        Finset.disjoint_left.mp hdisj (hfX q1 h1) (h ▸ hfY q1 h1)
      have h2a : q2 1 = (f q1 h1).1 0 * q2 0 - (f q1 h1).1 1 := by rw [hfeq]; exact hfa q2 h2
      have h2b : q2 1 = (f q1 h1).2 0 * q2 0 - (f q1 h1).2 1 := by rw [hfeq]; exact hfb q2 h2
      exact dual_unique_inter hne (hfa q1 h1) (hfb q1 h1) h2a h2b
  simpa [Finset.card_product] using hle

lemma dual_card_le_sq {S Q : Finset ℝ²}
    (hQ : ∀ q ∈ Q, 2 ≤ (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card) :
    Q.card ≤ S.card * S.card := by
  have hex : ∀ q ∈ Q, ∃ p : ℝ² × ℝ², p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
      q 1 = p.1 0 * q 0 - p.1 1 ∧ q 1 = p.2 0 * q 0 - p.2 1 := by
    intro q hq
    have hgt : 1 < (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card := by
      have := hQ q hq
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨haS, hqa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hqb⟩ := Finset.mem_filter.mp hb
    exact ⟨(a, b), haS, hbS, hab, hqa, hqb⟩
  choose f hf1 hf2 hfne hfa hfb using hex
  let g : ℝ² → ℝ² × ℝ² := fun q => if h : q ∈ Q then f q h else (0, 0)
  have hle : Q.card ≤ (S ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro q hq
      have hqm : q ∈ Q := hq
      change g q ∈ S ×ˢ S
      dsimp only [g]
      rw [dif_pos hqm]
      exact Finset.mem_product.mpr ⟨hf1 q hqm, hf2 q hqm⟩
    · intro q1 hq1 q2 hq2 heq
      have h1 : q1 ∈ Q := hq1
      have h2 : q2 ∈ Q := hq2
      have hfeq : f q1 h1 = f q2 h2 := by
        change g q1 = g q2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have h2a : q2 1 = (f q1 h1).1 0 * q2 0 - (f q1 h1).1 1 := by rw [hfeq]; exact hfa q2 h2
      have h2b : q2 1 = (f q1 h1).2 0 * q2 0 - (f q1 h1).2 1 := by rw [hfeq]; exact hfb q2 h2
      exact dual_unique_inter (hfne q1 h1) (hfa q1 h1) (hfb q1 h1) h2a h2b
  simpa [Finset.card_product] using hle

/- Section 2. First-moment 4-web partitioning -/

lemma card_eq_four_iff {α : Type*} {S : Finset α} (hcard : S.card = 4) :
    ∃ a0 a1 a2 a3 : α, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      S = {a0, a1, a2, a3} := by
  obtain ⟨a0, S1, ha0, rfl, h1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨a1, S2, ha1, rfl, h2⟩ := Finset.card_eq_succ.mp h1
  obtain ⟨a2, S3, ha2, rfl, h3⟩ := Finset.card_eq_succ.mp h2
  obtain ⟨a3, rfl⟩ := Finset.card_eq_one.mp h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha0 ha1 ha2
  exact ⟨a0, a1, a2, a3, ha0.1, ha0.2.1, ha0.2.2, ha1.1, ha1.2, ha2, rfl⟩

lemma count_rainbow_colorings {A S : Finset ℝ²} (hSA : S ⊆ A) (hScard : S.card = 4) :
    32 * (Finset.univ.filter (fun c : {a // a ∈ A} → Fin 4 =>
      ∀ j : Fin 4, (S.filter (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j)).card = 1)).card =
      3 * 4 ^ A.card := by
  obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hSeq⟩ := card_eq_four_iff hScard
  have ha0 : a0 ∈ A := hSA (by rw [hSeq]; simp)
  have ha1 : a1 ∈ A := hSA (by rw [hSeq]; simp)
  have ha2 : a2 ∈ A := hSA (by rw [hSeq]; simp)
  have ha3 : a3 ∈ A := hSA (by rw [hSeq]; simp)
  let e : ({a // a ∈ A} → Fin 4) ≃ (Fin 4 → Fin 4) × ({a // a ∈ A \ S} → Fin 4) :=
    { toFun := fun c =>
        (fun k => match k with
          | ⟨0, _⟩ => c ⟨a0, ha0⟩
          | ⟨1, _⟩ => c ⟨a1, ha1⟩
          | ⟨2, _⟩ => c ⟨a2, ha2⟩
          | ⟨3, _⟩ => c ⟨a3, ha3⟩,
         fun x => c ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      invFun := fun fg x =>
        if h0 : x.1 = a0 then fg.1 0
        else if h1 : x.1 = a1 then fg.1 1
        else if h2 : x.1 = a2 then fg.1 2
        else if h3 : x.1 = a3 then fg.1 3
        else fg.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
          rw [hSeq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h0, h1, h2, h3⟩⟩⟩
      left_inv := fun c => by
        funext ⟨x, hx⟩
        by_cases h0 : x = a0
        · subst h0; simp
        · by_cases h1 : x = a1
          · subst h1; simp [h0]
          · by_cases h2 : x = a2
            · subst h2; simp [h0, h1]
            · by_cases h3 : x = a3
              · subst h3; simp [h0, h1, h2]
              · simp [h0, h1, h2, h3]
      right_inv := fun ⟨f, g⟩ => by
        ext k
        · fin_cases k
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
          · simp [h03.symm, h13.symm, h23.symm]
        · obtain ⟨x, hx⟩ := k
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          rw [hSeq] at hxnotS
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnotS
          simp [hxnotS.1, hxnotS.2.1, hxnotS.2.2.1, hxnotS.2.2.2] }
  let Bij4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter Function.Bijective
  have hBij4_card : Bij4.card = 24 := by decide
  let GoodC : Finset ({a // a ∈ A} → Fin 4) :=
    Finset.univ.filter (fun c =>
      ∀ j : Fin 4, (S.filter (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j)).card = 1)
  have hiff : ∀ c : {a // a ∈ A} → Fin 4, c ∈ GoodC ↔ e c ∈ Bij4 ×ˢ (Finset.univ : Finset ({a // a ∈ A \ S} → Fin 4)) := by
    intro c
    simp only [GoodC, Bij4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true]
    let f : Fin 4 → Fin 4 := (e c).1
    have hcard_eq : ∀ j : Fin 4,
        (S.filter (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j)).card =
          (Finset.univ.filter (fun k : Fin 4 => f k = j)).card := by
      intro j
      let φ : Fin 4 → ℝ² := fun k => match k with
        | ⟨0, _⟩ => a0
        | ⟨1, _⟩ => a1
        | ⟨2, _⟩ => a2
        | ⟨3, _⟩ => a3
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [φ, h01, h02, h03, h12, h13, h23,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hxy ⊢
      have himg : (Finset.univ.filter (fun k : Fin 4 => f k = j)).image φ =
          S.filter (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          fin_cases k
          · exact ⟨by rw [hSeq]; simp [φ], ha0, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha1, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha2, hk⟩
          · exact ⟨by rw [hSeq]; simp [φ], ha3, hk⟩
        · rintro ⟨haS, haA, hcj⟩
          rw [hSeq] at haS
          simp only [Finset.mem_insert, Finset.mem_singleton] at haS
          rcases haS with rfl | rfl | rfl | rfl
          · exact ⟨0, hcj, rfl⟩
          · exact ⟨1, hcj, rfl⟩
          · exact ⟨2, hcj, rfl⟩
          · exact ⟨3, hcj, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    constructor
    · intro hall
      have hsurj : Function.Surjective f := by
        intro j
        have hc1 : (Finset.univ.filter (fun k : Fin 4 => f k = j)).card = 1 := by
          rw [← hcard_eq j]; exact hall j
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
        have hkm : k ∈ Finset.univ.filter (fun k : Fin 4 => f k = j) := by
          rw [hk]; exact Finset.mem_singleton_self k
        exact ⟨k, (Finset.mem_filter.mp hkm).2⟩
      exact ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
    · intro hbij j
      rw [hcard_eq j]
      obtain ⟨k, hk⟩ := hbij.2 j
      have hflt : Finset.univ.filter (fun x : Fin 4 => f x = j) = {k} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          exact hbij.1 (hx.trans hk.symm)
        · rintro rfl
          exact hk
      rw [hflt, Finset.card_singleton]
  have himg_eq : GoodC.image e = Bij4 ×ˢ (Finset.univ : Finset ({a // a ∈ A \ S} → Fin 4)) := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hiff c).mp hc
    · intro hp
      refine ⟨e.symm p, (hiff (e.symm p)).mpr (by simpa using hp), e.apply_symm_apply p⟩
  have hGood_card : GoodC.card = 24 * 4 ^ (A.card - 4) := by
    have h1 := Finset.card_image_of_injective GoodC e.injective
    rw [← h1, himg_eq, Finset.card_product, hBij4_card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hSA, hScard]
  have h4le : 4 ≤ A.card := hScard ▸ Finset.card_le_card hSA
  change 32 * GoodC.card = 3 * 4 ^ A.card
  rw [hGood_card]
  calc
    32 * (24 * 4 ^ (A.card - 4)) = 3 * (4 ^ 4 * 4 ^ (A.card - 4)) := by ring
    _ = 3 * 4 ^ (4 + (A.card - 4)) := by rw [pow_add]
    _ = 3 * 4 ^ A.card := by rw [Nat.add_sub_of_le h4le]

lemma exists_rainbow_four_web {A Q : Finset ℝ²}
    (hQ : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    ∃ A0 A1 A2 A3 Qrb : Finset ℝ²,
      A0 ⊆ A ∧ A1 ⊆ A ∧ A2 ⊆ A ∧ A3 ⊆ A ∧ Qrb ⊆ Q ∧
      Disjoint A0 A1 ∧ Disjoint A0 A2 ∧ Disjoint A0 A3 ∧
      Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
      3 * Q.card ≤ 32 * Qrb.card ∧
      ∀ q ∈ Qrb,
        (A0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (A3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 := by
  let Colors := Finset.univ (α := {a // a ∈ A} → Fin 4)
  let IsRb : ({a // a ∈ A} → Fin 4) → ℝ² → Prop := fun c q =>
    ∀ j : Fin 4, ((A.filter (fun a => q 1 = a 0 * q 0 - a 1)).filter
      (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j)).card = 1
  have hdouble : (∑ c ∈ Colors, (Q.filter (IsRb c)).card) =
      ∑ q ∈ Q, (Colors.filter (fun c => IsRb c q)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Colors) (t := Q) (r := IsRb)
  have hsum : 32 * (∑ c ∈ Colors, (Q.filter (IsRb c)).card) = 3 * 4 ^ A.card * Q.card := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ q ∈ Q, 32 * (Colors.filter (fun c => IsRb c q)).card
          = ∑ _q ∈ Q, (3 * 4 ^ A.card) := by
            refine Finset.sum_congr rfl fun q hq =>
              count_rainbow_colorings (Finset.filter_subset ..) (hQ q hq)
      _ = Q.card * (3 * 4 ^ A.card) := by simp
      _ = 3 * 4 ^ A.card * Q.card := by ring
  have hColors_card : Colors.card = 4 ^ A.card := by
    simp [Colors, Fintype.card_fin]
  have hColors_ne : Colors.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hex : ∃ c ∈ Colors, 3 * Q.card ≤ 32 * (Q.filter (IsRb c)).card := by
    by_contra! hall
    have hlt : ∑ c ∈ Colors, (32 * (Q.filter (IsRb c)).card) < ∑ _c ∈ Colors, (3 * Q.card) :=
      Finset.sum_lt_sum_of_nonempty hColors_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hColors_card, hsum] at hlt
    have hring : 3 * 4 ^ A.card * Q.card = 4 ^ A.card * (3 * Q.card) := by ring
    omega
  obtain ⟨c, _, hc_card⟩ := hex
  let part : Fin 4 → Finset ℝ² := fun j => A.filter (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j)
  have hpart_sub : ∀ j, part j ⊆ A := fun j => Finset.filter_subset ..
  have hpart_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp hai
    obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp haj
    exact hij (hc1.symm.trans hc2)
  have hflt_eq : ∀ (j : Fin 4) (q : ℝ²),
      (part j).filter (fun a => q 1 = a 0 * q 0 - a 1) =
        (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).filter
          (fun a => ∃ h : a ∈ A, c ⟨a, h⟩ = j) := by
    intro j q
    ext a
    simp only [part, Finset.mem_filter]
    tauto
  refine ⟨part 0, part 1, part 2, part 3, Q.filter (IsRb c),
    hpart_sub 0, hpart_sub 1, hpart_sub 2, hpart_sub 3, Finset.filter_subset ..,
    hpart_disj 0 1 (by decide), hpart_disj 0 2 (by decide), hpart_disj 0 3 (by decide),
    hpart_disj 1 2 (by decide), hpart_disj 1 3 (by decide), hpart_disj 2 3 (by decide),
    hc_card, ?_⟩
  intro q hq
  have hrb := (Finset.mem_filter.mp hq).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflt_eq 0 q]; exact hrb 0
  · rw [hflt_eq 1 q]; exact hrb 1
  · rw [hflt_eq 2 q]; exact hrb 2
  · rw [hflt_eq 3 q]; exact hrb 3

/- Section 3. Minimum-degree 4-web peeling -/

lemma peel_four_web {A A0 A1 A2 A3 Qrb : Finset ℝ²} {ρ : ℝ} (hρ : 0 < ρ)
    (h0A : A0 ⊆ A) (h1A : A1 ⊆ A) (h2A : A2 ⊆ A) (h3A : A3 ⊆ A)
    (_hd01 : Disjoint A0 A1) (_hd02 : Disjoint A0 A2) (_hd03 : Disjoint A0 A3)
    (_hd12 : Disjoint A1 A2) (_hd13 : Disjoint A1 A3) (_hd23 : Disjoint A2 A3)
    (hQrb : ∀ q ∈ Qrb,
      (A0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      (A1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      (A2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      (A3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1)
    (hdense : 2 * ρ * (A.card : ℝ) ^ 2 ≤ Qrb.card) :
    ∃ B0 B1 B2 B3 Q' : Finset ℝ²,
      B0 ⊆ A0 ∧ B1 ⊆ A1 ∧ B2 ⊆ A2 ∧ B3 ⊆ A3 ∧ Q' ⊆ Qrb ∧
      ρ * (A.card : ℝ) ^ 2 ≤ Q'.card ∧
      (∀ q ∈ Q',
        (B0.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (B1.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (B2.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (B3.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1) ∧
      ∀ a ∈ B0 ∪ B1 ∪ B2 ∪ B3, ρ * (A.card : ℝ) ≤ (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
  let U0 : Finset ℝ² := A0 ∪ A1 ∪ A2 ∪ A3
  have hU0_sub : U0 ⊆ A := by
    intro a ha
    simp only [U0, Finset.mem_union] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact h0A ha
    · exact h1A ha
    · exact h2A ha
    · exact h3A ha
  let Qof : Finset ℝ² → Finset ℝ² := fun B =>
    Qrb.filter (fun q =>
      ((A0 ∩ B).filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      ((A1 ∩ B).filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      ((A2 ∩ B).filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
      ((A3 ∩ B).filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1)
  let valid : Finset (Finset ℝ²) := (Finset.powerset U0).filter (fun B =>
    ρ * (A.card : ℝ) ^ 2 + (B.card : ℝ) * (ρ * (A.card : ℝ)) ≤ (Qof B).card)
  have hQof_U0 : Qof U0 = Qrb := by
    ext q
    simp only [Qof, Finset.mem_filter, and_iff_left_iff_imp]
    intro hq
    have h0 : A0 ∩ U0 = A0 := Finset.inter_eq_left.mpr (by intro a ha; simp [U0, ha])
    have h1 : A1 ∩ U0 = A1 := Finset.inter_eq_left.mpr (by intro a ha; simp [U0, ha])
    have h2 : A2 ∩ U0 = A2 := Finset.inter_eq_left.mpr (by intro a ha; simp [U0, ha])
    have h3 : A3 ∩ U0 = A3 := Finset.inter_eq_left.mpr (by intro a ha; simp [U0, ha])
    rw [h0, h1, h2, h3]
    exact hQrb q hq
  have hU0_valid : U0 ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [hQof_U0]
    have hle : (U0.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hU0_sub
    have hterm : (U0.card : ℝ) * (ρ * (A.card : ℝ)) ≤ ρ * (A.card : ℝ) ^ 2 := by
      have hnonneg : 0 ≤ ρ * (A.card : ℝ) := by positivity
      calc
        (U0.card : ℝ) * (ρ * (A.card : ℝ)) ≤ (A.card : ℝ) * (ρ * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hnonneg
        _ = ρ * (A.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image valid Finset.card ⟨U0, hU0_valid⟩
  obtain ⟨hBU0_pow, hBfeas⟩ := Finset.mem_filter.mp hBmem
  have hBU0 : B ⊆ U0 := Finset.mem_powerset.mp hBU0_pow
  have hB_union : (A0 ∩ B) ∪ (A1 ∩ B) ∪ (A2 ∩ B) ∪ (A3 ∩ B) = B := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro haB
      have haU := hBU0 haB
      simp only [U0, Finset.mem_union] at haU
      rcases haU with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, haB⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, haB⟩))
      · exact Or.inl (Or.inr ⟨h, haB⟩)
      · exact Or.inr ⟨h, haB⟩
  refine ⟨A0 ∩ B, A1 ∩ B, A2 ∩ B, A3 ∩ B, Qof B,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.filter_subset .., ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ (B.card : ℝ) * (ρ * (A.card : ℝ)) := by positivity
    linarith
  · intro q hq
    exact (Finset.mem_filter.mp hq).2
  · intro a ha
    rw [hB_union] at ha
    let B' := B.erase a
    have hB'U0 : B' ⊆ U0 := (Finset.erase_subset a B).trans hBU0
    have hB'card : B'.card + 1 = B.card := Finset.card_erase_add_one ha
    have hB'not : B' ∉ valid := by
      intro hmem
      have := hBmin B' hmem
      omega
    have hB'lt : ((Qof B').card : ℝ) <
        ρ * (A.card : ℝ) ^ 2 + (B'.card : ℝ) * (ρ * (A.card : ℝ)) :=
      lt_of_not_ge fun hge => hB'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'U0, hge⟩)
    let Qhit := (Qof B).filter (fun q => q 1 = a 0 * q 0 - a 1)
    let Qmiss := (Qof B).filter (fun q => ¬ q 1 = a 0 * q 0 - a 1)
    have hmiss_sub : Qmiss ⊆ Qof B' := by
      intro q hq
      obtain ⟨hqB, hqmiss⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqrb, hc0, hc1, hc2, hc3⟩ := Finset.mem_filter.mp hqB
      have hsame : ∀ X : Finset ℝ²,
          (X ∩ B').filter (fun b => q 1 = b 0 * q 0 - b 1) =
            (X ∩ B).filter (fun b => q 1 = b 0 * q 0 - b 1) := by
        intro X
        ext b
        simp only [B', Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hbX, _, hbB⟩, hqb⟩
          exact ⟨⟨hbX, hbB⟩, hqb⟩
        · rintro ⟨⟨hbX, hbB⟩, hqb⟩
          refine ⟨⟨hbX, ?_, hbB⟩, hqb⟩
          rintro rfl
          exact hqmiss hqb
      refine Finset.mem_filter.mpr ⟨hqrb, ?_, ?_, ?_, ?_⟩
      · rw [hsame A0]; exact hc0
      · rw [hsame A1]; exact hc1
      · rw [hsame A2]; exact hc2
      · rw [hsame A3]; exact hc3
    have hsplit : (Qof B).card = Qhit.card + Qmiss.card := by
      have hd : Disjoint Qhit Qmiss := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Qhit ∪ Qmiss = Qof B := by
        ext q
        simp only [Qhit, Qmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hmiss_le : Qmiss.card ≤ (Qof B').card := Finset.card_le_card hmiss_sub
    have hcard_le : ((Qof B).card : ℝ) ≤ (Qhit.card : ℝ) + ((Qof B').card : ℝ) := by
      exact_mod_cast (show (Qof B).card ≤ Qhit.card + (Qof B').card by omega)
    have hB'real : (B'.card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hB'card
    nlinarith

/- Section 4. Unconditional exclusion of dual algebraic curves of degree at most 3 -/

lemma eval_line_poly (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
      F.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u F).natDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (F.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ F.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma dual_vanish_on_point_line {S : Finset ℝ²} {q : ℝ²}
    (hq4 : (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 3)
    (hS : ∀ a ∈ S, MvPolynomial.eval (fun i => a i) F = 0) :
    ∀ a : ℝ², q 1 = a 0 * q 0 - a 1 → MvPolynomial.eval (fun i => a i) F = 0 := by
  let a0 : ℝ² := WithLp.toLp 2 ![0, -q 1]
  let v : ℝ² := WithLp.toLp 2 ![1, q 0]
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hparam : ∀ a : ℝ², q 1 = a 0 * q 0 - a 1 → a = a0 + (a 0) • v := by
    intro a ha
    apply r2_coords_eq
    · simp [a0, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp [a0, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  have hg_zero : g = 0 := by
    by_contra hg0
    let U : Finset ℝ² := S.filter (fun a => q 1 = a 0 * q 0 - a 1)
    let R : Finset ℝ := U.image (fun a => a 0)
    have hinj : Set.InjOn (fun a : ℝ² => a 0) (U : Set ℝ²) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      apply r2_coords_eq hxy
      dsimp only at hxy
      rw [hxy] at hx'
      linarith
    have hR_card : R.card = 4 := by
      rw [Finset.card_image_of_injOn hinj]
      exact hq4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨haS, haq⟩ := Finset.mem_filter.mp haU
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam a haq]
      exact hS a haS
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le F a0 v).trans hd
    omega
  intro a ha
  have hev : g.eval (a 0) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam a ha, ← eval_line_poly F a0 v (a 0)]
  exact hev

lemma dual_four_concurrences_le_three_of_deg_le_three {S Q : Finset ℝ²}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 3)
    (hS : ∀ a ∈ S, MvPolynomial.eval (fun i => a i) F = 0)
    (hQ : ∀ q ∈ Q, (S.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    Q.card ≤ 3 := by
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (WithLp.toLp 2 x)
  obtain ⟨p0, hp0F⟩ := hp0_ex
  let r : ℝ² → ℝ := fun q => q 1 - p0 0 * q 0 + p0 1
  have hr_nz : ∀ q ∈ Q, r q ≠ 0 := by
    intro q hq hr0
    have hinc : q 1 = p0 0 * q 0 - p0 1 := by dsimp [r] at hr0; linarith
    exact hp0F (dual_vanish_on_point_line (hQ q hq) hd hS p0 hinc)
  let bad1 : Finset ℝ := Q.image (fun q => q 0)
  let bad2 : Finset ℝ := (Q ×ˢ Q).image (fun qq =>
    (r qq.1 * qq.2 0 - r qq.2 * qq.1 0) / (r qq.1 - r qq.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ q ∈ Q, q 0 - s ≠ 0 := by
    intro q hq h0
    apply hs1
    refine Finset.mem_image.mpr ⟨q, hq, by linarith⟩
  let v : ℝ² := WithLp.toLp 2 ![1, s]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly] at hev
    simp only [zero_smul, add_zero] at hev
    exact hp0F hev
  let tval : ℝ² → ℝ := fun q => r q / (q 0 - s)
  have ht_inj : Set.InjOn tval (Q : Set ℝ²) := by
    intro q1 hq1 q2 hq2 hxy
    have hd1 : q1 0 - s ≠ 0 := hden_nz q1 hq1
    have hd2 : q2 0 - s ≠ 0 := hden_nz q2 hq2
    have hcross : r q1 * (q2 0 - s) = r q2 * (q1 0 - s) := (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hreq : r q1 = r q2
    · have hq0 : q1 0 = q2 0 := by
        have h1 : r q1 * q2 0 = r q1 * q1 0 := by rw [← hreq] at hcross; linarith
        exact (mul_left_cancel₀ (hr_nz q1 hq1) h1).symm
      have hq1_eq : q1 1 = q2 1 := by
        dsimp [r] at hreq
        rw [hq0] at hreq
        linarith
      exact r2_coords_eq hq0 hq1_eq
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1, hq2⟩, ?_⟩
      have hdiff : r q1 - r q2 ≠ 0 := sub_ne_zero.mpr hreq
      field_simp [hdiff]
      linarith
  let R : Finset ℝ := Q.image tval
  have hR_card : R.card = Q.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hinc : q 1 = (p0 + tval q • v) 0 * q 0 - (p0 + tval q • v) 1 := by
      have hden := hden_nz q hqQ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, tval, r]
      have hmul : (q 1 - p0 0 * q 0 + p0 1) / (q 0 - s) * (q 0 - s) =
          q 1 - p0 0 * q 0 + p0 1 := div_mul_cancel₀ _ hden
      linear_combination -hmul
    exact dual_vanish_on_point_line (hQ q hqQ) hd hS _ hinc
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le F p0 v).trans hd
  omega

/- Section 5. Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h1 h2 η hη
  let ρ : ℝ := 3 * η / 64
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨d, c, hc, N1, hstruct⟩ := h1 ρ hρ
  obtain ⟨N2, hcurve⟩ := h2 d c hc
  obtain ⟨K1, hK1⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
  obtain ⟨K2, hK2⟩ := exists_nat_gt ((max 3 (N2 * N2) : ℝ) / (c * ρ ^ 2))
  refine ⟨max (max K1 K2) 1, ?_⟩
  intro A Q hAcard hno5 hQ4 _hdeg
  by_contra! hQdense
  have hK1_le : K1 ≤ A.card := (le_max_left K1 K2).trans ((le_max_left _ _).trans hAcard)
  have hK2_le : K2 ≤ A.card := (le_max_right K1 K2).trans ((le_max_left _ _).trans hAcard)
  have h1_le : 1 ≤ A.card := (le_max_right _ _).trans hAcard
  obtain ⟨A0, A1, A2, A3, Qrb, h0A, h1A, h2A, h3A, hQrbQ,
    hd01, hd02, hd03, hd12, hd13, hd23, hQrb_card, hQrb_rb⟩ := exists_rainbow_four_web hQ4
  have hQrb_dense : 2 * ρ * (A.card : ℝ) ^ 2 ≤ Qrb.card := by
    have hnat : (3 * Q.card : ℝ) ≤ (32 * Qrb.card : ℝ) := by exact_mod_cast hQrb_card
    dsimp [ρ]
    linarith
  obtain ⟨B0, B1, B2, B3, Q', hB0, hB1, hB2, hB3, hQ'rb, hQ'dense, hQ'rb_inc, hQ'deg⟩ :=
    peel_four_web hρ h0A h1A h2A h3A hd01 hd02 hd03 hd12 hd13 hd23 hQrb_rb hQrb_dense
  let U : Finset ℝ² := B0 ∪ B1 ∪ B2 ∪ B3
  have hU_sub : U ⊆ A := by
    intro a ha
    simp only [U, Finset.mem_union] at ha
    rcases ha with ((h | h) | h) | h
    · exact h0A (hB0 h)
    · exact h1A (hB1 h)
    · exact h2A (hB2 h)
    · exact h3A (hB3 h)
  have hU_le_A : (U.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hU_sub
  have hdB01 : Disjoint B0 B1 := hd01.mono hB0 hB1
  have hdB02 : Disjoint B0 B2 := hd02.mono hB0 hB2
  have hdB03 : Disjoint B0 B3 := hd03.mono hB0 hB3
  have hdB12 : Disjoint B1 B2 := hd12.mono hB1 hB2
  have hdB13 : Disjoint B1 B3 := hd13.mono hB1 hB3
  have hdB23 : Disjoint B2 B3 := hd23.mono hB2 hB3
  have hpart_ex : ∀ (X : Finset ℝ²) (q : ℝ²),
      (X.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 →
      ∃ a ∈ X, q 1 = a 0 * q 0 - a 1 := by
    intro X q hc1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have ham : a ∈ X.filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      rw [ha]; exact Finset.mem_singleton_self a
    exact ⟨a, (Finset.mem_filter.mp ham).1, (Finset.mem_filter.mp ham).2⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hpart_lb : ∀ {X Y : Finset ℝ²}, Disjoint X Y → Y ⊆ A →
      (∀ q ∈ Q', (X.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1 ∧
        (Y.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1) →
      ρ * (A.card : ℝ) ≤ X.card := by
    intro X Y hXY hYA hXYq
    have hprod : Q'.card ≤ X.card * Y.card :=
      dual_card_le_prod_parts hXY fun q hq =>
        ⟨hpart_ex X q (hXYq q hq).1, hpart_ex Y q (hXYq q hq).2⟩
    have hYA_le : Y.card ≤ A.card := Finset.card_le_card hYA
    have hprod2 : Q'.card ≤ X.card * A.card := hprod.trans (Nat.mul_le_mul_left X.card hYA_le)
    have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hprod2
    have hmul : (ρ * (A.card : ℝ)) * (A.card : ℝ) ≤ (X.card : ℝ) * (A.card : ℝ) := by
      have hsq : (ρ * (A.card : ℝ)) * (A.card : ℝ) = ρ * (A.card : ℝ) ^ 2 := by ring
      rw [hsq]
      exact hQ'dense.trans hreal
    exact le_of_mul_le_mul_right hmul hApos
  have hB0_lb : ρ * (A.card : ℝ) ≤ B0.card :=
    hpart_lb hdB01 (hB1.trans h1A) fun q hq => ⟨(hQ'rb_inc q hq).1, (hQ'rb_inc q hq).2.1⟩
  have hB1_lb : ρ * (A.card : ℝ) ≤ B1.card :=
    hpart_lb hdB01.symm (hB0.trans h0A) fun q hq => ⟨(hQ'rb_inc q hq).2.1, (hQ'rb_inc q hq).1⟩
  have hB2_lb : ρ * (A.card : ℝ) ≤ B2.card :=
    hpart_lb hdB02.symm (hB0.trans h0A) fun q hq => ⟨(hQ'rb_inc q hq).2.2.1, (hQ'rb_inc q hq).1⟩
  have hB3_lb : ρ * (A.card : ℝ) ≤ B3.card :=
    hpart_lb hdB03.symm (hB0.trans h0A) fun q hq => ⟨(hQ'rb_inc q hq).2.2.2, (hQ'rb_inc q hq).1⟩
  have hU_lb : ρ * (A.card : ℝ) ≤ U.card := by
    have h0U : B0 ⊆ U := by intro a ha; simp [U, ha]
    exact hB0_lb.trans (by exact_mod_cast Finset.card_le_card h0U)
  have hN1_le_U : N1 ≤ U.card := by
    have hlt : (N1 : ℝ) < (K1 : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK1
    have hKA : (K1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hK1_le
    have hNU : (N1 : ℝ) ≤ (U.card : ℝ) :=
      le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKA hρ.le) (by rw [mul_comm]; exact hU_lb))
    exact_mod_cast hNU
  have hU_no5 : ∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4 := by
    intro q
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hU_sub)).trans (hno5 q)
  have hU_sq_le : (U.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 := by gcongr
  have hB0_U : ρ * (U.card : ℝ) ≤ B0.card :=
    (mul_le_mul_of_nonneg_left hU_le_A hρ.le).trans hB0_lb
  have hB1_U : ρ * (U.card : ℝ) ≤ B1.card :=
    (mul_le_mul_of_nonneg_left hU_le_A hρ.le).trans hB1_lb
  have hB2_U : ρ * (U.card : ℝ) ≤ B2.card :=
    (mul_le_mul_of_nonneg_left hU_le_A hρ.le).trans hB2_lb
  have hB3_U : ρ * (U.card : ℝ) ≤ B3.card :=
    (mul_le_mul_of_nonneg_left hU_le_A hρ.le).trans hB3_lb
  have hQ'_U : ρ * (U.card : ℝ) ^ 2 ≤ Q'.card :=
    (mul_le_mul_of_nonneg_left hU_sq_le hρ.le).trans hQ'dense
  have hdeg_U : ∀ a ∈ U, ρ * (U.card : ℝ) ≤ (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card :=
    fun a ha => (mul_le_mul_of_nonneg_left hU_le_A hρ.le).trans (hQ'deg a ha)
  obtain ⟨F, hF0, hFdeg, hQF_card⟩ := hstruct B0 B1 B2 B3 Q' hN1_le_U
    hdB01 hdB02 hdB03 hdB12 hdB13 hdB23 hU_no5
    hB0_U hB1_U hB2_U hB3_U hQ'_U hQ'rb_inc hdeg_U
  let SF : Finset ℝ² := U.filter (fun a => MvPolynomial.eval (fun i => a i) F = 0)
  let QF : Finset ℝ² := Q'.filter (fun q => ∀ a ∈ U, q 1 = a 0 * q 0 - a 1 →
    MvPolynomial.eval (fun i => a i) F = 0)
  have hQF_four : ∀ q ∈ QF, (SF.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    obtain ⟨hqQ', hqF⟩ := Finset.mem_filter.mp hq
    have hflt_eq : SF.filter (fun a => q 1 = a 0 * q 0 - a 1) =
        U.filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      ext a
      simp only [SF, Finset.mem_filter]
      constructor
      · rintro ⟨⟨haU, _⟩, hqa⟩; exact ⟨haU, hqa⟩
      · rintro ⟨haU, hqa⟩; exact ⟨⟨haU, hqF a haU hqa⟩, hqa⟩
    rw [hflt_eq]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hQ'rb_inc q hqQ'
    have hpart_flt : U.filter (fun a => q 1 = a 0 * q 0 - a 1) =
        B0.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B1.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B2.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B3.filter (fun a => q 1 = a 0 * q 0 - a 1) := by
      ext a
      simp only [U, Finset.mem_filter, Finset.mem_union]
      tauto
    rw [hpart_flt]
    have hd_flt : ∀ {X Y : Finset ℝ²}, Disjoint X Y →
        Disjoint (X.filter (fun a => q 1 = a 0 * q 0 - a 1))
          (Y.filter (fun a => q 1 = a 0 * q 0 - a 1)) := fun hXY =>
      hXY.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hu1 : Disjoint (B0.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B1.filter (fun a => q 1 = a 0 * q 0 - a 1))
        (B2.filter (fun a => q 1 = a 0 * q 0 - a 1)) :=
      Finset.disjoint_union_left.mpr ⟨hd_flt hdB02, hd_flt hdB12⟩
    have hu2 : Disjoint (B0.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B1.filter (fun a => q 1 = a 0 * q 0 - a 1) ∪
        B2.filter (fun a => q 1 = a 0 * q 0 - a 1))
        (B3.filter (fun a => q 1 = a 0 * q 0 - a 1)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_flt hdB03, hd_flt hdB13⟩, hd_flt hdB23⟩
    rw [Finset.card_union_of_disjoint hu2, Finset.card_union_of_disjoint hu1,
      Finset.card_union_of_disjoint (hd_flt hdB01), hc0, hc1, hc2, hc3]
  have hUsq_gt : (max 3 (N2 * N2) : ℝ) < c * (U.card : ℝ) ^ 2 := by
    have hpos : 0 < c * ρ ^ 2 := by positivity
    have hlt : (max 3 (N2 * N2) : ℝ) < (K2 : ℝ) * (c * ρ ^ 2) := (div_lt_iff₀ hpos).mp hK2
    have hKA : (K2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hK2_le
    have h1A' : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h1_le
    have hAsq : (A.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1A'
    have hU2 : (ρ * (A.card : ℝ)) ^ 2 ≤ (U.card : ℝ) ^ 2 := by gcongr
    have hKAsq : (K2 : ℝ) * (c * ρ ^ 2) ≤ c * (U.card : ℝ) ^ 2 :=
      calc
        (K2 : ℝ) * (c * ρ ^ 2) ≤ (A.card : ℝ) * (c * ρ ^ 2) :=
          mul_le_mul_of_nonneg_right hKA hpos.le
        _ ≤ (A.card : ℝ) ^ 2 * (c * ρ ^ 2) :=
          mul_le_mul_of_nonneg_right hAsq hpos.le
        _ = c * (ρ * (A.card : ℝ)) ^ 2 := by ring
        _ ≤ c * (U.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hU2 hc.le
    exact hlt.trans_le hKAsq
  by_cases hdeg3 : F.totalDegree ≤ 3
  · have hle3 : QF.card ≤ 3 :=
      dual_four_concurrences_le_three_of_deg_le_three hF0 hdeg3
        (fun a ha => (Finset.mem_filter.mp ha).2) hQF_four
    have hle3_real : (QF.card : ℝ) ≤ 3 := by exact_mod_cast hle3
    have h3_lt : (3 : ℝ) < c * (U.card : ℝ) ^ 2 :=
      (le_max_left (3 : ℝ) (N2 * N2 : ℝ)).trans_lt (by simpa using hUsq_gt)
    linarith
  · have hdeg4 : 4 ≤ F.totalDegree := by omega
    by_cases hSF_big : N2 ≤ SF.card
    · have hSF_no5 : ∀ q : ℝ², (SF.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4 := fun q =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))).trans
          (hU_no5 q)
      have hlt := hcurve SF QF hSF_big hSF_no5 hQF_four F hF0 hdeg4 hFdeg
        (fun a ha => (Finset.mem_filter.mp ha).2)
      have hSF_le : (SF.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset ..)
      have hsq_le : c * (SF.card : ℝ) ^ 2 ≤ c * (U.card : ℝ) ^ 2 := by gcongr
      linarith
    · have hSF_lt : SF.card < N2 := by omega
      have hsq : QF.card ≤ SF.card * SF.card :=
        dual_card_le_sq fun q hq => by have := hQF_four q hq; omega
      have hQF_le : QF.card ≤ N2 * N2 := hsq.trans (Nat.mul_le_mul hSF_lt.le hSF_lt.le)
      have hQF_real : (QF.card : ℝ) ≤ (N2 * N2 : ℝ) := by exact_mod_cast hQF_le
      have hN2_lt : (N2 * N2 : ℝ) < c * (U.card : ℝ) ^ 2 :=
        (le_max_right (3 : ℝ) (N2 * N2 : ℝ)).trans_lt (by simpa using hUsq_gt)
      linarith

end OMA.R_Erdos101_erdos_101_R6_H2_R2
