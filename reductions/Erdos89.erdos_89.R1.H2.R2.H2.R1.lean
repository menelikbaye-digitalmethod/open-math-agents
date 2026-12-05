import OMAReductions.R_Erdos89_erdos_89_R1_H2_R2

-- Credit: @AmfixXx (Symetria)
-- Isolate the middle-scale obstruction in the Elekes--Sharir method.
-- H1 follows from Guth--Katz (Ann. Math. 181 (2015), Prop. 2.5),
-- with elementary dyadic summation and the fixed-rotation count.
-- No universal improved energy bound is asserted: grids make that doubtful.
open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R1_H2_R2_H2_R1

/-- Counting ordered pairs in each fiber and applying Cauchy--Schwarz. -/
private theorem equal_fiber_energy {A B : Type} (E : Finset A) (f : A → B) :
    E.card^2 ≤ (E.image f).card *
      ((E ×ˢ E).filter fun t => f t.1 = f t.2).card := by
  classical
  let D := E.image f
  let Q := (E ×ˢ E).filter fun t => f t.1 = f t.2
  let r := fun d : B => (E.filter fun e => f e = d).card
  have hsum : E.card = ∑ d ∈ D, r d := by
    exact Finset.card_eq_sum_card_image f E
  have hmap : (Q : Set (A × A)).MapsTo (fun t => f t.1) D := by
    intro t ht
    have ht' : t ∈ Q := ht
    exact Finset.mem_image_of_mem f (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).1
  have hQsum := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber (d : B) : (Q.filter fun t => f t.1 = d).card = r d ^ 2 := by
    have he : (Q.filter fun t => f t.1 = d) =
        (E.filter fun e => f e = d) ×ˢ (E.filter fun e => f e = d) := by
      ext t
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,heq⟩,hd⟩
        exact ⟨⟨h1,hd⟩,⟨h2,heq.symm.trans hd⟩⟩
      · rintro ⟨⟨h1,hd1⟩,⟨h2,hd2⟩⟩
        exact ⟨⟨⟨h1,h2⟩,hd1.trans hd2.symm⟩,hd1⟩
    rw [he, Finset.card_product, pow_two]
  have hsq : Q.card = ∑ d ∈ D, r d ^ 2 := by
    calc
      _ = ∑ d ∈ D, (Q.filter fun t => f t.1 = d).card := hQsum
      _ = _ := Finset.sum_congr rfl fun d _ => hfiber d
  have hc := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ)) r
  change E.card^2 ≤ D.card * Q.card
  rw [hsum, hsq]
  simpa using hc

/-- A cardinal energy bound with cubic scale implies the desired finite
lower bound on distinct distances; the singleton and empty cases are explicit. -/
private theorem distance_from_energy {X : Type} [MetricSpace X]
    (S : Finset X) (B k : ℕ) (hk : 0 < k)
    (hE : ((S.offDiag ×ˢ S.offDiag).filter fun t =>
      dist t.1.1 t.1.2 = dist t.2.1 t.2.2).card ≤ B * k * S.card^3) :
    S.card ≤ k * (4*B+1) * (distinctDistances S+1) := by
  classical
  let n := S.card
  let E := S.offDiag
  let Q := (E ×ˢ E).filter fun t => dist t.1.1 t.1.2 = dist t.2.1 t.2.2
  let D := distinctDistances S
  have hc : E.card^2 ≤ D * Q.card :=
    equal_fiber_energy E (fun e => dist e.1 e.2)
  change n ≤ k * (4*B+1) * (D+1)
  by_cases hn : 2 ≤ n
  · have hnpos : 0 < n := by omega
    have hcard : E.card = n*n-n := Finset.offDiag_card S
    have hhalf : n*n ≤ 2*E.card := by
      have hnle : n ≤ n*n := by
        simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      have hn2 : 2*n ≤ n*n := by
        have hm := Nat.mul_le_mul_left n hn
        calc
          2*n = n*2 := by ring
          _ ≤ n*n := hm
      have he : E.card + n = n*n := by rw [hcard, Nat.sub_add_cancel hnle]
      omega
    have hfour : n^4 ≤ 4*E.card^2 := by
      calc
        n^4 = (n*n)*(n*n) := by ring
        _ ≤ (2*E.card)*(2*E.card) := Nat.mul_le_mul hhalf hhalf
        _ = _ := by ring
    have hb : n*n^3 ≤ (4*B*k*D)*n^3 := by
      calc
        n*n^3 = n^4 := by ring
        _ ≤ 4*E.card^2 := hfour
        _ ≤ 4*(D*Q.card) := Nat.mul_le_mul_left _ hc
        _ ≤ 4*(D*(B*k*n^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
        _ = _ := by ring
    have hh : n ≤ 4*B*k*D := by
      apply le_of_not_gt
      intro hlt
      exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hlt (pow_pos hnpos 3))
    calc
      n ≤ 4*B*k*D := hh
      _ = k*(4*B)*D := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left k (by omega)) (by omega)
  · have hsmall : n ≤ 1 := by omega
    have hpos : 0 < k*(4*B+1)*(D+1) := by positivity
    exact hsmall.trans (by omega)

/-- Sparse middle richness scales or few rotation multipliers imply the
required energy bound. This is the known easy regime: the outer scales and
translations cost O(k n^3), light middle shells cost O(k n^3), and there are
at most k heavy shells, each of cost O(n^3). For a fixed multiplier at most
n^3 ordered distance quadruples are possible. -/
def H1 : Prop :=
  let X := {x : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (x i)}
  ∃ C : ℕ, ∀ (S : Finset X) (k : ℕ), 0 < k →
    (S.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    let z := fun x : X => Complex.mk (x.val 0) (x.val 1)
    let E := S.offDiag
    let Q := (E ×ˢ E).filter fun t => dist t.1.1 t.1.2 = dist t.2.1 t.2.2
    let a := fun t : (X × X) × (X × X) =>
      (z t.2.2 - z t.2.1) / (z t.1.2 - z t.1.1)
    let b := fun t : (X × X) × (X × X) => z t.2.1 - a t * z t.1.1
    let m := fun t : (X × X) × (X × X) =>
      ((S ×ˢ S).filter fun e => z e.2 = a t * z e.1 + b t).card
    let M := Q.filter fun t => a t ≠ 1 ∧ 2^k < m t ∧ 2^k * m t < S.card
    let j := fun t => Nat.log 2 (m t)
    let J := (M.image j).filter fun l =>
      S.card^3 < k * (M.filter fun t => j t = l).card
    (J.card ≤ k ∨ (M.image a).card ≤ k) →
    Q.card ≤ C * k * S.card^3

/-- The outstanding inverse problem is restricted to minimizing sets with
many heavy middle richness scales and many distinct rotation multipliers.
Their distance counts need not be controlled by the full second moment. -/
def H2 : Prop :=
  let X := {x : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (x i)}
  ∃ C : ℕ, ∀ (S : Finset X) (k : ℕ), 0 < k →
    (S.card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    distinctDistances S = minimalDistinctDistances X S.card →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ P : MvPolynomial (Fin 2) ℝ,
      P ≠ 0 → P.totalDegree ≤ k →
      2 * (S.filter fun x => MvPolynomial.eval ![dist x p, dist x q] P = 0).card < S.card) →
    let z := fun x : X => Complex.mk (x.val 0) (x.val 1)
    let E := S.offDiag
    let Q := (E ×ˢ E).filter fun t => dist t.1.1 t.1.2 = dist t.2.1 t.2.2
    let a := fun t : (X × X) × (X × X) =>
      (z t.2.2 - z t.2.1) / (z t.1.2 - z t.1.1)
    let b := fun t : (X × X) × (X × X) => z t.2.1 - a t * z t.1.1
    let m := fun t : (X × X) × (X × X) =>
      ((S ×ˢ S).filter fun e => z e.2 = a t * z e.1 + b t).card
    let M := Q.filter fun t => a t ≠ 1 ∧ 2^k < m t ∧ 2^k * m t < S.card
    let j := fun t => Nat.log 2 (m t)
    let J := (M.image j).filter fun l =>
      S.card^3 < k * (M.filter fun t => j t = l).card
    k < J.card → k < (M.image a).card →
    S.card ≤ k * C * (distinctDistances S+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R2.H2 := by
  classical
  intro hlow hhard
  obtain ⟨B,hB⟩ := hlow
  obtain ⟨C,hC⟩ := hhard
  refine ⟨max (4*B+1) C, ?_⟩
  let X := {x : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (x i)}
  intro S k hk hsize hmin hnon
  let z := fun x : X => Complex.mk (x.val 0) (x.val 1)
  let E := S.offDiag
  let Q := (E ×ˢ E).filter fun t => dist t.1.1 t.1.2 = dist t.2.1 t.2.2
  let a := fun t : (X × X) × (X × X) =>
    (z t.2.2 - z t.2.1) / (z t.1.2 - z t.1.1)
  let b := fun t : (X × X) × (X × X) => z t.2.1 - a t * z t.1.1
  let m := fun t : (X × X) × (X × X) =>
    ((S ×ˢ S).filter fun e => z e.2 = a t * z e.1 + b t).card
  let M := Q.filter fun t => a t ≠ 1 ∧ 2^k < m t ∧ 2^k * m t < S.card
  let j := fun t => Nat.log 2 (m t)
  let J := (M.image j).filter fun l =>
    S.card^3 < k * (M.filter fun t => j t = l).card
  by_cases h : J.card ≤ k ∨ (M.image a).card ≤ k
  · have he : Q.card ≤ B*k*S.card^3 := hB S k hk hsize h
    have hb := distance_from_energy S B k hk he
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _)))
  · have hJ : k < J.card := lt_of_not_ge (fun e => h (Or.inl e))
    have ha : k < (M.image a).card := lt_of_not_ge (fun e => h (Or.inr e))
    have hb := hC S k hk hsize hmin hnon hJ ha
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _)))

end OMA.R_Erdos89_erdos_89_R1_H2_R2_H2_R1
