import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1
import Mathlib

/-! Within a fixed group order, compute the conditional shape law using
only lower-order quotient counts. The finite interpolation comes from Hall
algebra and the mass ratio from the abelian extension count of Hall and
Cohen–Lenstra. Syxtek (@Atlascassiel), working with Codex. -/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1

open CohenLenstraHeuristics Filter
open scoped Classical NumberField BigOperators

/-- In a fixed order slice, each strictly smaller target of order p^b
has the stated conditional mean number of surjections. -/
def H1 : Prop :=
  let slice (p k X : ℕ) : Finset ℤ :=
    (imagQuadRadicandsUpTo X).filter (fun d => ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = k)
  let fieldGroup {p k X : ℕ} (d : ↥(slice p k X)) : CommGrpCat.{0} := by
    have hmem := (Finset.mem_filter.mp d.property).1
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp hmem).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let mapsOnto (A B : CommGrpCat.{0}) : ℝ :=
    Nat.card {f : A →* B // Function.Surjective f}
  let scale (p k : ℕ) : ℝ :=
    ∏ i ∈ Finset.range k, ((p : ℝ) - ((p : ℝ)⁻¹)^i)
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k : ℕ, 2 ≤ k →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
  ∀ b : ℕ, Nat.card B = p^b → b < k →
  Tendsto (fun X => (∑ d : ↥(slice p k X), mapsOnto (fieldGroup d) B) /
    (slice p k X).card) atTop (nhds (scale p k / scale p (k-b)))

/-- On a fixed order slice, the indicator of a target type is a finite
linear combination of lower-order quotient counts. This statement uses
only finite abelian groups and the fixed-order Hall masses. -/
def H2 : Prop :=
  let mapsOnto (A B : CommGrpCat.{0}) : ℝ :=
    Nat.card {f : A →* B // Function.Surjective f}
  let scale (p k : ℕ) : ℝ :=
    ∏ i ∈ Finset.range k, ((p : ℝ) - ((p : ℝ)⁻¹)^i)
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
  ∀ k : ℕ, Nat.card G = p^k → 2 ≤ k →
  ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (b : Fin n → ℕ) (a : Fin n → ℝ),
    (∀ i, Finite (B i) ∧ IsPGroup p (B i) ∧ Nat.card (B i) = p^(b i) ∧ b i < k) ∧
    (∑ i, a i * (scale p k / scale p (k-b i))) = scale p k / Nat.card (G ≃* G) ∧
    ∀ (A : CommGrpCat.{0}), Finite A → (Nat.card A).factorization p = k →
      (if ∃ P : Sylow p A, Nonempty (P ≃* G) then (1:ℝ) else 0) =
        ∑ i, a i * mapsOnto A (B i)

theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H2 := by
  intro moments interpolate p inst hp G comm fin hg hunit hprime
  classical
  let slice (p k X : ℕ) : Finset ℤ :=
    (imagQuadRadicandsUpTo X).filter (fun d => ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = k)
  let fieldGroup {p k X : ℕ} (d : ↥(slice p k X)) : CommGrpCat.{0} := by
    have hmem := (Finset.mem_filter.mp d.property).1
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp hmem).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  let mapsOnto (A B : CommGrpCat.{0}) : ℝ :=
    Nat.card {f : A →* B // Function.Surjective f}
  let scale (p k : ℕ) : ℝ :=
    ∏ i ∈ Finset.range k, ((p : ℝ) - ((p : ℝ)⁻¹)^i)
  let k := (Nat.card G).factorization p
  obtain ⟨e,he⟩ := IsPGroup.iff_card.mp hg
  have hk : k = e := by dsimp [k]; rw [he,Nat.factorization_pow_self Fact.out]
  have ho : Nat.card G = p^k := by rw [hk]; exact he
  have hk2 : 2 ≤ k := by
    by_contra! h
    have z : k = 0 ∨ k = 1 := by omega
    rcases z with hz | hz
    · exact hunit (by simpa [hz] using ho)
    · exact hprime (by simpa [hz] using ho)
  obtain ⟨n,B,b,a,targets,mass,identity⟩ := interpolate p hp G hg k ho hk2
  let event (X : ℕ) (d : ↥(slice p k X)) : ℝ :=
    if HasQuadPSylowIso p G (d : ℤ) then 1 else 0
  have point (X : ℕ) (d : ↥(slice p k X)) :
      event X d = ∑ i, a i * mapsOnto (fieldGroup d) (B i) := by
    obtain ⟨hs,hn,hv⟩ := (Finset.mem_filter.mp d.property).2
    letI : Fact (Squarefree (d : ℤ)) := ⟨hs⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨hn⟩
    have hevent : (∃ P : Sylow p (fieldGroup d), Nonempty (P ≃* G)) ↔
        HasQuadPSylowIso p G (d : ℤ) := by
      constructor
      · rintro ⟨P,hP⟩
        exact ⟨hs,hn,P,hP⟩
      · rintro ⟨_,_,P,hP⟩
        exact ⟨P,hP⟩
    have hfin : Finite (fieldGroup d) := by unfold fieldGroup; infer_instance
    simpa only [hevent,event] using identity (fieldGroup d) hfin hv
  have count (X : ℕ) :
      (∑ d : ↥(slice p k X), event X d) =
        (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) := by
    dsimp only [event]
    rw [Finset.sum_boole,Finset.univ_eq_attach]
    have hc := congrArg Finset.card (Finset.filter_attach (HasQuadPSylowIso p G) (slice p k X))
    simp only [Finset.card_map,Finset.card_attach] at hc
    rw [hc]
    congr 2
    ext d
    simp only [slice,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,hi⟩
      exact ⟨h,hi⟩
    · rintro ⟨h,hi⟩
      exact ⟨⟨h,OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.valuation_of_iso hi⟩,hi⟩
  have lim (i : Fin n) := (moments p hp k hk2 (B i) (targets i).1 (targets i).2.1
    (b i) (targets i).2.2.1 (targets i).2.2.2).const_mul (a i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => lim i)
  rw [mass] at hsum
  apply hsum.congr'
  filter_upwards with X
  change (∑ i, a i * ((∑ d : ↥(slice p k X), mapsOnto (fieldGroup d) (B i)) /
    (slice p k X).card)) = _ / (slice p k X).card
  rw [← count]
  simp_rw [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg (fun z : ℝ => z / (slice p k X).card) (Finset.sum_congr rfl fun d _ => (point X d).symm)

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1
