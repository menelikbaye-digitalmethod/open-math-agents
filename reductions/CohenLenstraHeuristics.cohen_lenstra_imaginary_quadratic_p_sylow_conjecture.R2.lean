import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Ordinary surjection moments and finite bounds on the isomorphism type

H1 is an arithmetic statement about unramified abelian quotients. H2 is
a group-theoretic approximation statement with no number fields. Finite
linear bounds pass to the field average one quotient at a time.
The moment method is due to Cohen–Lenstra, Wood and Sawin.
Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

/-- The mean number of surjections from the full class group to a fixed
finite abelian p-group tends to one. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
  Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    (Nat.card {f : ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)) →* B //
      Function.Surjective f} : ℝ)) / (imagQuadRadicandsUpTo X).card) atTop (nhds 1)

/-- Approximate the indicator for a Sylow isomorphism type above and
below using finitely many counts of ordinary quotient maps. The same
list and coefficients must work for every finite abelian source group. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (l u : Fin n → ℝ),
    (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧
    cohenLenstraWeight p 0 G - ε < ∑ i, l i ∧
    (∑ i, u i) < cohenLenstraWeight p 0 G + ε ∧
    ∀ (A : Type) [CommGroup A] [Finite A],
      let s (i : Fin n) : ℝ := Nat.card {f : A →* B i // Function.Surjective f}
      let event : ℝ := if ∃ P : Sylow p A, Nonempty (P ≃* G) then 1 else 0
      (∑ i, l i * s i) ≤ event ∧ event ≤ ∑ i, u i * s i

lemma small_universe_limit (h1 : H1) (h2 : H2) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (G : Type) [CommGroup G] [Fintype G] (hg : IsPGroup p G) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) := by
  classical
  let D := imagQuadRadicandsUpTo
  let N (X : ℕ) : ℝ := (D X).card
  let event (X : ℕ) (d : ↥(D X)) : ℝ := if HasQuadPSylowIso p G (d : ℤ) then 1 else 0
  let A (X : ℕ) (d : ↥(D X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let s (X : ℕ) (d : ↥(D X)) (B : CommGrpCat.{0}) : ℝ :=
    Nat.card {f : A X d →* B // Function.Surjective f}
  let f (X : ℕ) := (∑ d : ↥(D X), event X d) / N X
  let w := cohenLenstraWeight p 0 G
  have count (X : ℕ) : f X = (((D X).filter (HasQuadPSylowIso p G)).card : ℝ) / N X := by
    dsimp only [f, event]
    rw [Finset.sum_boole, Finset.univ_eq_attach]
    have hc := congrArg Finset.card (Finset.filter_attach (HasQuadPSylowIso p G) (D X))
    simp only [Finset.card_map, Finset.card_attach] at hc
    rw [hc]
  have approx (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X in atTop, w-ε < f X ∧ f X < w+ε := by
    obtain ⟨n, B, l, u, hB, hlo, hhi, hbound⟩ := h2 p hp G hg ε hε
    let q (a : Fin n → ℝ) (X : ℕ) := ∑ i, a i * ((∑ d : ↥(D X), s X d (B i)) / N X)
    have qlim (a : Fin n → ℝ) : Tendsto (q a) atTop (nhds (∑ i, a i)) := by
      have ht (i : Fin n) : Tendsto (fun X => (∑ d : ↥(D X), s X d (B i)) / N X)
          atTop (nhds 1) := h1 p hp (B i) (hB i).1 (hB i).2
      simpa [q] using tendsto_finsetSum Finset.univ (fun i _ => (ht i).const_mul (a i))
    have qform (a : Fin n → ℝ) (X : ℕ) :
        q a X = (∑ d : ↥(D X), ∑ i, a i * s X d (B i)) / N X := by
      simp only [q, Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
      rw [Finset.sum_comm]
    have bounds (X : ℕ) : q l X ≤ f X ∧ f X ≤ q u X := by
      have point (d : ↥(D X)) :
          (∑ i, l i * s X d (B i)) ≤ event X d ∧ event X d ≤ ∑ i, u i * s X d (B i) := by
        let : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
        let : Fact ((d : ℤ) ≠ 1) := ⟨by
          have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
          omega⟩
        let : Finite (A X d) := by dsimp [A]; infer_instance
        have he : (∃ P : Sylow p (A X d), Nonempty (P ≃* G)) ↔
            HasQuadPSylowIso p G (d : ℤ) := by
          constructor
          · rintro ⟨P, e⟩
            exact ⟨Fact.out, Fact.out, P, e⟩
          · rintro ⟨_, _, P, e⟩
            exact ⟨P, e⟩
        have b := hbound (A X d)
        simpa only [he, s, event] using b
      have hn : 0 ≤ N X := by dsimp [N]; positivity
      rw [qform, qform]
      exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => (point d).1) hn,
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => (point d).2) hn⟩
    filter_upwards [(tendsto_order.1 (qlim l)).1 (w-ε) hlo,
      (tendsto_order.1 (qlim u)).2 (w+ε) hhi] with X hL hU
    exact ⟨hL.trans_le (bounds X).1, (bounds X).2.trans_lt hU⟩
  have lim : Tendsto f atTop (nhds w) := by
    apply tendsto_order.2
    constructor
    · intro z hz
      filter_upwards [approx (w-z) (sub_pos.mpr hz)] with X h
      linarith [h.1]
    · intro z hz
      filter_upwards [approx (z-w) (sub_pos.mpr hz)] with X h
      linarith [h.2]
  exact lim.congr' (Eventually.of_forall count)

lemma transport_event {p : ℕ} {A G : Type*} [CommGroup A] [CommGroup G] (e : A ≃* G) :
    HasQuadPSylowIso p A = HasQuadPSylowIso p G := by
  funext d
  apply propext
  constructor
  · rintro ⟨hs, hn, P, ⟨f⟩⟩
    exact ⟨hs, hn, P, ⟨f.trans e⟩⟩
  · rintro ⟨hs, hn, P, ⟨f⟩⟩
    exact ⟨hs, hn, P, ⟨f.trans e.symm⟩⟩

theorem main : H1 → H2 → type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture := by
  intro h1 h2 p inst hp G comm fin hG
  let A := Shrink.{0} G
  let e : A ≃* G := Shrink.mulEquiv
  let : Fintype A := Fintype.ofEquiv G e.symm.toEquiv
  have h := small_universe_limit h1 h2 p hp A (hG.of_equiv e.symm)
  have hw : cohenLenstraWeight p 0 A = cohenLenstraWeight p 0 G := by
    have ha := Nat.card_congr (MulAut.congr e).toEquiv
    simpa only [cohenLenstraWeight, pow_zero, one_mul] using congrArg
      (fun k : ℕ => (∏' i : ℕ, (1 - (p : ℝ) ^ (-((i + 0 + 1 : ℕ) : ℤ)))) / (k : ℝ)) ha
  simpa only [transport_event e, hw] using h

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
