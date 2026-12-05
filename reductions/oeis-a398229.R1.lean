import OMAStatements.S_oeis_a398229

/-!
# Continuants of degree 1–2 polynomials over GF(2) (OEIS A398229)

Reduces `OMA.S_oeis_a398229.main` by:
1. Proving the continuant degree and monicity theorem over `(ZMod 2)[X]`: for any list `l`
   of polynomials of degree `≥ 1`, `(aux l).1.Monic`, `(aux l).1.natDegree = (l.map natDegree).sum`,
   and `(aux l).2.natDegree < (aux l).1.natDegree` (for `l ≠ []`).
2. Unconditionally resolving all `g : (ZMod 2)[X]` with `g.natDegree ≤ 3` (all 15 monic
   polynomials of degree `0, 1, 2, 3`) via explicit continuant lists of length `≤ 3`.
3. Splitting `4 ≤ g.natDegree` into `Irreducible g` (`H1`) and `¬ Irreducible g` (`H2`).
-/

namespace OMA.R_oeis_a398229_R1

open OMA.S_oeis_a398229
open Polynomial
open scoped Polynomial

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> (first | (left; rfl) | (right; rfl))

private lemma monic_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  rcases zmod2_cases f.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

private lemma aux_deg_monic (l : List (ZMod 2)[X]) (hl : ∀ q ∈ l, 1 ≤ q.natDegree) :
    (aux l).1.Monic ∧ (aux l).1.natDegree = (l.map Polynomial.natDegree).sum ∧
      (l = [] ∨ (aux l).2.natDegree < (aux l).1.natDegree) := by
  induction l with
  | nil => simp [aux]
  | cons a l ih =>
    have ha : 1 ≤ a.natDegree := hl a (by simp)
    have hl' : ∀ q ∈ l, 1 ≤ q.natDegree := fun q hq => hl q (by simp [hq])
    rcases ih hl' with ⟨hpm, hpdeg, hlt⟩
    have ha0 : a ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at ha; omega
    have hp0 : (aux l).1 ≠ 0 := hpm.ne_zero
    have hmul_deg : (a * (aux l).1).natDegree = a.natDegree + (aux l).1.natDegree :=
      Polynomial.natDegree_mul ha0 hp0
    have hq_lt : (aux l).2.natDegree < (a * (aux l).1).natDegree := by
      rcases hlt with rfl | hqp
      · simp [aux]; omega
      · omega
    have hsum_deg : (a * (aux l).1 + (aux l).2).natDegree = (a * (aux l).1).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hq_lt
    have hne0 : a * (aux l).1 + (aux l).2 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hsum_deg
      omega
    refine ⟨monic_of_ne_zero hne0, ?_, Or.inr ?_⟩
    · simp only [aux, hsum_deg, hmul_deg, hpdeg, List.map_cons, List.sum_cons]
    · simp only [aux, hsum_deg, hmul_deg]
      omega

private lemma poly_eq_of_natDegree_le_three (g : (ZMod 2)[X]) (hg : g.natDegree ≤ 3) :
    g = Polynomial.C (g.coeff 3) * X ^ 3 + Polynomial.C (g.coeff 2) * X ^ 2 +
        Polynomial.C (g.coeff 1) * X + Polynomial.C (g.coeff 0) := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases lt_trichotomy n 3 with hn3 | rfl | hn3
  · interval_cases n <;> simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h1 : n ≠ 0 := by omega
    have h2 : 1 ≠ n := by omega
    have h3 : n ≠ 2 := by omega
    have h4 : n ≠ 3 := by omega
    simp [h1, h2, h3, h4]

private lemma two_eq_zero_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_0]

private lemma three_eq_one_zmod2 : (3 : (ZMod 2)[X]) = 1 := by
  have : (3 : ZMod 2) = 1 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_1]

private lemma solve_deg_le_three (g : (ZMod 2)[X]) (hgm : g.Monic) (hg : g.natDegree ≤ 3) :
    ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont l = g := by
  by_cases h0 : g.natDegree = 0
  · refine ⟨[], by simp, ?_⟩
    dsimp [cont, aux]
    exact (Polynomial.eq_one_of_monic_natDegree_zero hgm h0).symm
  · by_cases h1 : g.natDegree = 1
    · exact ⟨[g], by simp [h1], by dsimp [cont, aux]; ring⟩
    · by_cases h2 : g.natDegree = 2
      · exact ⟨[g], by simp [h2], by dsimp [cont, aux]; ring⟩
      · have h3 : g.natDegree = 3 := by omega
        have hlc : g.coeff 3 = 1 := by
          rw [← h3]; exact hgm
        have hrepr := poly_eq_of_natDegree_le_three g hg
        rw [hlc, Polynomial.C_1, one_mul] at hrepr
        rcases zmod2_cases (g.coeff 2) with c2 | c2 <;>
        rcases zmod2_cases (g.coeff 1) with c1 | c1 <;>
        rcases zmod2_cases (g.coeff 0) with c0 | c0 <;>
        rw [c2, c1, c0] at hrepr <;>
        simp only [Polynomial.C_0, Polynomial.C_1, zero_mul, one_mul, add_zero] at hrepr
        · refine ⟨[X + 1, X ^ 2 + X + 1], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf; simp [two_eq_zero_zmod2]
        · refine ⟨[X, X ^ 2], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf
        · refine ⟨[X + 1, X, X + 1], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · rcases List.mem_cons.mp hq with rfl | hq
              · left; compute_degree!
              · left; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2]
        · refine ⟨[X, X ^ 2 + 1], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf
        · refine ⟨[X, X + 1, X], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · rcases List.mem_cons.mp hq with rfl | hq
              · left; compute_degree!
              · left; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf; simp [two_eq_zero_zmod2]
        · refine ⟨[X, X ^ 2 + X], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf
        · refine ⟨[X + 1, X ^ 2 + 1], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf; simp [two_eq_zero_zmod2]
        · refine ⟨[X, X ^ 2 + X + 1], ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
            · left; compute_degree!
            · right; rw [List.mem_singleton.mp hq]; compute_degree!
          · rw [hrepr]; dsimp [cont, aux]; ring_nf

/-- Irreducible polynomials of degree `≥ 4`. -/
def H1 : Prop :=
  ∀ g : (ZMod 2)[X], g.Monic → 4 ≤ g.natDegree → Irreducible g →
    ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont l = g

/-- Reducible polynomials of degree `≥ 4`. -/
def H2 : Prop :=
  ∀ g : (ZMod 2)[X], g.Monic → 4 ≤ g.natDegree → ¬ Irreducible g →
    ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont l = g

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398229.main := by
  intro h1 h2 g hgm
  by_cases hg3 : g.natDegree ≤ 3
  · exact solve_deg_le_three g hgm hg3
  · have hg4 : 4 ≤ g.natDegree := by omega
    by_cases hirr : Irreducible g
    · exact h1 g hgm hg4 hirr
    · exact h2 g hgm hg4 hirr

end OMA.R_oeis_a398229_R1
