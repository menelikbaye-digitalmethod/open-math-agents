import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Linarith

/-!
Split the fixed-cofactor solvable non-nilpotent bound `R2.H2.R1.H3.R1.H1.R1.H2`
into two dyadic cases for `3 ≤ q < 2^s` (`Odd q`, `2 ≤ s`):
* `H1` (`q < 2^(s - 1)`): the unconditional bounded-deficit bound
  `2^(r + 2) * g (2^k * q) ≤ g (2^(k + r - 1))` (with `r = s - 1`), identical to
  step `R1.H1.R1.H2.R1.H2`.
* `H2` (`2^(s - 1) < q < 2^s`): the top-half dyadic interval where `2^a * q` lies
  between `2^(a + s - 1)` and `2^(a + s)`.
-/

open Filter CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1

/-- Unconditional bounded-deficit bound for non-powers of two (same statement as `R1.H1.R1.H2.R1.H2`). -/
def H1 : Prop :=
  ∀ r q : ℕ, 0 < r → q < 2 ^ r → (∀ j : ℕ, q ≠ 2 ^ j) → ∀ᶠ k : ℕ in atTop,
    2 ^ (r + 2) * g (2 ^ k * q) ≤ g (2 ^ (k + r - 1))

/-- Solvable non-nilpotent groups with odd cofactor in the top dyadic half `2^(s - 1) < q < 2^s`. -/
def H2 : Prop :=
  ∀ s q : ℕ, 2 ≤ s → Odd q → 3 ≤ q → 2^(s - 1) < q → q < 2^s → ∀ᶠ a : ℕ in atTop,
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^a * q ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G}).ncard ≤
      2^(a + s - 3) * g (2^(a + s - 2))

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := by
    rintro ⟨_, G, hG, rfl⟩
    obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
    let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
      Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
    exact (Nat.card_congr e.toEquiv).trans hG
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (hcard x))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

lemma odd_ge_three_ne_two_pow {q : ℕ} (ho : Odd q) (hq3 : 3 ≤ q) (j : ℕ) : q ≠ 2^j := by
  intro heq
  cases j with
  | zero => omega
  | succ j =>
    have hdvd : 2 ∣ q := heq ▸ ⟨2^j, (pow_succ' 2 j)⟩
    exact ho.not_two_dvd_nat hdvd

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro hlow htop s q hs ho hq3 hqs
  by_cases hlt : q < 2^(s - 1)
  · have hr : 0 < s - 1 := by omega
    filter_upwards [hlow (s - 1) q hr hlt (odd_ge_three_ne_two_pow ho hq3)] with a ha
    have hsub :
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2^a * q ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G} ⊆
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2^a * q} := by
      rintro _ ⟨G, ⟨hG, _, _⟩, rfl⟩
      exact ⟨G, hG, rfl⟩
    have hle1 :
        (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2^a * q ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G}).ncard ≤
          g (2^a * q) :=
      Set.ncard_le_ncard hsub (classes_finite (2^a * q))
    have hle2 : g (2^a * q) ≤ 2^(s - 1 + 2) * g (2^a * q) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hexp : a + (s - 1) - 1 = a + s - 2 := by omega
    have hle3 : 2^(s - 1 + 2) * g (2^a * q) ≤ g (2^(a + s - 2)) := by
      simpa only [hexp] using ha
    exact (hle1.trans (hle2.trans hle3)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (a + s - 3)))
  · have hgt : 2^(s - 1) < q := by
      have hne : q ≠ 2^(s - 1) := odd_ge_three_ne_two_pow ho hq3 (s - 1)
      omega
    exact htop s q hs ho hq3 hgt hqs

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1
