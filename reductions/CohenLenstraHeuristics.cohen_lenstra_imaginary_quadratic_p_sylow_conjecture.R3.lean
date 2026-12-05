import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-!
# Initial class rank and successive lifts of p-power characters

The first step concerns only the rank at p. The second tests a single
transition, conditional on the finite history of earlier ranks. Its
kernel is the nullity law of a uniform square matrix over the residue
field. The final step is the finite abelian group mass calculation.
The partition process is due to Fulman and Kaplan.
Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

/-- The first p-rank has its predicted limiting distribution. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r : ℕ,
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p : ℝ)^(i+1))
  let B (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / (imagQuadRadicandsUpTo X).card)
    atTop (nhds (cohenLenstraWeight p 0 Unit * (1 / ((p : ℝ)^(r*r) * (η r)^2))))

/-- Extending a finite rank history by one term has the square-matrix
nullity probability. The signed difference avoids zero denominators. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ h : ℕ → ℕ, Antitone h → ∀ j : ℕ,
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p : ℝ)^(i+1))
  let E (m : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    ∀ j < m, Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker = p^(∑ i ∈ Finset.range (j+1), h i)
  let f (m X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (E m)).card : ℝ) / (imagQuadRadicandsUpTo X).card
  let transition := (η (h j))^2 / ((p : ℝ)^(h (j+1)*h (j+1)) * (η (h (j+1)))^2 * η (h j-h (j+1)))
  Tendsto (fun X => f (j+2) X - transition * f (j+1) X) atTop (nhds 0)

/-- A terminating rank history recognizes a finite Sylow group. Its path
mass without the common Euler product is the reciprocal automorphism count. -/
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
  ∃ (h : ℕ → ℕ) (k : ℕ), Antitone h ∧ h k = 0 ∧
    (∀ (A : Type) [CommGroup A] [Finite A],
      (∀ j < k+1, Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker = p^(∑ i ∈ Finset.range (j+1), h i)) ↔
        ∃ P : Sylow p A, Nonempty (P ≃* G)) ∧
    (let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p : ℝ)^(i+1))
     (1 / ((p : ℝ)^(h 0*h 0) * (η (h 0))^2)) *
       (∏ j ∈ Finset.range k, ((η (h j))^2 / ((p : ℝ)^(h (j+1)*h (j+1)) * (η (h (j+1)))^2 * η (h j-h (j+1))))) =
         1 / (Nat.card (G ≃* G) : ℝ))

lemma small_universe_limit (h1 : H1) (h2 : H2) (h3 : H3) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (G : Type) [CommGroup G] [Fintype G] (hg : IsPGroup p G) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) := by
  obtain ⟨h,k,hsort,_,shape,pathMass⟩ := h3 p hp G hg
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p : ℝ)^(i+1))
  let W := cohenLenstraWeight p 0 Unit
  let I : ℝ := 1 / ((p : ℝ)^(h 0*h 0) * (η (h 0))^2)
  let P (j : ℕ) := (η (h j))^2 / ((p : ℝ)^(h (j+1)*h (j+1)) * (η (h (j+1)))^2 * η (h j-h (j+1)))
  let E (m : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    ∀ j < m, Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker = p^(∑ i ∈ Finset.range (j+1), h i)
  let f (m X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (E m)).card : ℝ) / (imagQuadRadicandsUpTo X).card
  let B (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^(h 0)
  have one : E 1 = B := by
    funext d
    apply propext
    constructor
    · rintro ⟨hs,hn,H⟩
      refine ⟨hs,hn,?_⟩
      simpa using H 0 (by decide)
    · rintro ⟨hs,hn,H⟩
      refine ⟨hs,hn,?_⟩
      dsimp only
      intro j hj
      have : j = 0 := by omega
      subst j
      simpa using H
  have first : Tendsto (f 1) atTop (nhds (W*I)) := by
    simpa only [f,one,B,W,I,η] using h1 p hp (h 0)
  have history (n : ℕ) :
      Tendsto (f (n+1)) atTop (nhds ((W*I) * ∏ j ∈ Finset.range n, P j)) := by
    induction n with
    | zero => simpa using first
    | succ n ih =>
      have increment : Tendsto (fun X => f (n+2) X-P n*f (n+1) X) atTop (nhds 0) := h2 p hp h hsort n
      have joined := increment.add ((tendsto_const_nhds (x := P n)).mul ih)
      rw [Finset.prod_range_succ,← mul_assoc,mul_comm _ (P n)]
      simpa only [sub_add_cancel,zero_add] using joined
  have terminal : E (k+1) = HasQuadPSylowIso p G := by
    funext d
    apply propext
    constructor
    · rintro ⟨hs,hn,H⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      obtain ⟨S,v⟩ := (shape (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).mp H
      exact ⟨hs,hn,S,v⟩
    · rintro ⟨hs,hn,S,v⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      exact ⟨hs,hn,(shape (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).mpr ⟨S,v⟩⟩
  have m : I * ∏ j ∈ Finset.range k, P j = 1 / (Nat.card (G ≃* G) : ℝ) := pathMass
  have weight : (W*I) * ∏ j ∈ Finset.range k, P j = cohenLenstraWeight p 0 G := by
    rw [mul_assoc,m]
    simp [W,cohenLenstraWeight,div_eq_mul_inv]
  simpa only [f,terminal,weight] using history k

lemma iso_congr {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) :
    HasQuadPSylowIso p A = HasQuadPSylowIso p B := by
  funext d
  apply propext
  constructor
  · rintro ⟨hs,hn,S,⟨v⟩⟩
    exact ⟨hs,hn,S,⟨v.trans e⟩⟩
  · rintro ⟨hs,hn,S,⟨v⟩⟩
    exact ⟨hs,hn,S,⟨v.trans e.symm⟩⟩

theorem main : H1 → H2 → H3 → type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture := by
  intro h1 h2 h3 p inst hp G comm fin hg
  let A := Shrink.{0} G
  let e : A ≃* G := Shrink.mulEquiv
  let : Fintype A := Fintype.ofEquiv G e.symm.toEquiv
  have h := small_universe_limit h1 h2 h3 p hp A (hg.of_equiv e.symm)
  have hw : cohenLenstraWeight p 0 A = cohenLenstraWeight p 0 G := by
    have ha := Nat.card_congr (MulAut.congr e).toEquiv
    simpa only [cohenLenstraWeight,pow_zero,one_mul] using
      congrArg (fun n : ℕ => (∏' j : ℕ, (1 - (p : ℝ) ^ (-((j + 0 + 1 : ℕ) : ℤ)))) / (n : ℝ)) ha
  simpa only [iso_congr e,hw] using h

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3
