import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1

/-! Signed areas on the projective line of centers for two anchored wedges.
The target comes from @proxical's reduction #72331. Geometric concurrence here
uses an ordinary affine intersection or a shared direction at infinity.
Conversely, a potential of density d forces at least (d^4/8)n^3 genuine
concurrences once n ≥ max(2/d²,32/d⁴). Distinct original triples with fixed
row have distinct second points. Consequently at most four partners per
triple can have their second point on its connector, by the no-five hypothesis.
The proof of that elementary cap uses the five-point-subset argument also
used by Chad Mazzola in the proof of Erdos101.erdos_101.R2.H1.R1.H2.
The separate weighted-pair theorem eliminates all densities above 1/15.
The final theorem gives a necessary condition for H3: for every nonsingular
real conic, dense input families with all designated second points on that
conic must disappear. In a potential graph such a conic contributes E edges
with (E - 4n)^3 ≤ 4n^5 (natural subtraction). The proof rules out a complete
grid of two noncollinear triples by a three-by-three determinant.
Credit: @sarrazola -/
open EuclideanGeometry
open scoped BigOperators Classical
namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

/-- Two connectors intersect on the anchor axis (possibly at infinity) exactly
when the two wedges have the same ratio of their first barycentric coefficients. -/
def H1 : Prop :=
  let side (y b x : ℝ²) : ℝ :=
    (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0)
  let meeting (x a y b Y B : ℝ²) : Prop :=
    (side y b x = side y b a ∧ side Y B x = side Y B a) ∨
    ∃ t : ℝ, side y b (t • x + (1-t) • a) = 0 ∧
      side Y B (t • x + (1-t) • a) = 0
  ∀ (x a y b Y B z Z : ℝ²) (u v U V : ℝ),
    x ≠ y → x ≠ Y → b ≠ z → B ≠ Z →
    z ∈ line[ℝ, x,y] → z ∈ line[ℝ, a,b] →
    Z ∈ line[ℝ, x,Y] → Z ∈ line[ℝ, a,B] →
    line[ℝ, x,y] ≠ line[ℝ, a,b] → line[ℝ, x,Y] ≠ line[ℝ, a,B] →
    z = u • x + (1-u) • y → z = v • a + (1-v) • b →
    Z = U • x + (1-U) • Y → Z = V • a + (1-V) • B →
    v ≠ 0 → V ≠ 0 → (meeting x a y b Y B ↔ u / v = U / V)

/-- A cubic number of coincident projective centers gives a quadratic
subfamily having a single center on each row. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (U : Finset (S × S × S))
    (key : S × S × S → ℝ) (R : (S × S × S) → (S × S × S) → Prop),
    (∀ x, (U.filter fun e => e.1 = x).card ≤ S.card) →
    (∀ e ∈ U, ∀ f ∈ U, e.1 = f.1 → R e f → key e = key f) →
    ∃ mode : S → ℝ,
      (∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x),
        (U.filter fun f => f.1 = x ∧ R e f).card) ≤
        S.card * (U.filter fun e => key e = mode e.1).card

/-- Remaining plane-incidence problem. Select a base point and, in each used
column, its base triple. Count pairs of connectors concurrent on their shared
row axis, allowing parallel connectors. The second connector is genuinely
distinct even as a line: its point in the second color lies off the first
connector. No scalar weights on points are assumed. -/
def H3 : Prop :=
  let side (y b x : ℝ²) : ℝ :=
    (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0)
  let meeting (x a y b Y B : ℝ²) : Prop :=
    (side y b x = side y b a ∧ side Y B x = side Y B a) ∨
    ∃ t : ℝ, side y b (t • x + (1-t) • a) = 0 ∧
      side Y B (t • x + (1-t) • a) = 0
  ∀ ρ : ℝ, 0 < ρ → 15*ρ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S, ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card) →
    ∃ (a : S) (col : S → S × S × S) (U : Finset (S × S × S)), U ⊆ T ∧
      (∀ e ∈ U, e.1 ≠ a ∧ col e.2.2 ∈ T ∧ (col e.2.2).1 = a ∧
        (col e.2.2).2.2 = e.2.2) ∧
      δ * (S.card : ℝ)^3 ≤
        ((∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x),
          (U.filter fun f => f.1 = x ∧ meeting e.1 a e.2.1 (col e.2.2).2.1
            f.2.1 (col f.2.2).2.1 ∧ (f.2.1 : ℝ²) ∉ line[ℝ,(e.2.1 : ℝ²),((col e.2.2).2.1 : ℝ²)]).card : ℕ) : ℝ)

/-- In any three-color family of four-rich lines, 15 times the number of
represented lines is at most the square of the size of the ambient point set.
A weighted ordered-pair argument treats the fourth point in every color. -/
def H4 : Prop :=
  ∀ (S S1 S2 S3 : Finset ℝ²) (T : Finset (S × S × S)),
    Disjoint S1 S2 → Disjoint S1 S3 → Disjoint S2 S3 →
    (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    15*T.card ≤ S.card^2

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro projective modes pencils cap ρ hρ
  by_cases possible : 15*ρ ≤ 1
  case neg =>
    refine ⟨1, by norm_num, 1, ?_⟩
    intro S hN _ _ S1 S2 S3 parts T hT hinj geo _ _ _ r hr
    have bound := cap S S1 S2 S3 T parts.2.2.2.1 parts.2.2.2.2.1 parts.2.2.2.2.2 hinj geo
    have hb : 15*(T.card : ℝ) ≤ (S.card : ℝ)^2 := by exact_mod_cast bound
    have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge possible) (sq_pos_of_pos hn)
    exfalso
    nlinarith only [hlt,hb,hT]
  obtain ⟨δ, hδ, N, hp⟩ := pencils ρ hρ possible
  refine ⟨δ, hδ, max N 1, ?_⟩
  intro S hN hcap hmel S1 S2 S3 hparts T hsize hinj hgeo hdeg hsq hstar r hr
  have hn : 0 < S.card := by omega
  obtain ⟨a, col, U, hUT, hcol, hcount⟩ :=
    hp S ((le_max_left ..).trans hN) hcap hmel S1 S2 S3 hparts T hsize hinj hgeo hdeg hsq hstar
  let E := S × S × S
  let u (e : E) := 1 - r e
  let key (e : E) := u e / u (col e.2.2)
  let side (y b x : ℝ²) := (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0)
  let meets (e f : E) :=
    let x : ℝ² := e.1
    let b : ℝ² := (col e.2.2).2.1
    let B : ℝ² := (col f.2.2).2.1
    (side e.2.1 b x = side e.2.1 b a ∧ side f.2.1 B x = side f.2.1 B a) ∨
    ∃ t : ℝ, side e.2.1 b (t • x + (1-t) • (a : ℝ²)) = 0 ∧
      side f.2.1 B (t • x + (1-t) • (a : ℝ²)) = 0
  let R (e f : E) := meets e f ∧ (f.2.1 : ℝ²) ∉ line[ℝ,(e.2.1 : ℝ²),((col e.2.2).2.1 : ℝ²)]
  have hxy (e : E) (he : e ∈ T) : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := by
    intro h
    exact Finset.disjoint_left.mp hparts.2.2.2.1 (hgeo e he).1 (h ▸ (hgeo e he).2.1)
  have hyz (e : E) (he : e ∈ T) : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := by
    intro h
    exact Finset.disjoint_left.mp hparts.2.2.2.2.2 (hgeo e he).2.1 (h ▸ (hgeo e he).2.2.1)
  have form (e : E) (he : e ∈ T) :
      (e.2.2 : ℝ²) = u e • (e.1 : ℝ²) + (1-u e) • (e.2.1 : ℝ²) := by
    simpa [u] using hr e he
  have nz (e : E) (he : e ∈ T) : u e ≠ 0 := by
    intro h
    have hy : (e.2.2 : ℝ²) = (e.2.1 : ℝ²) := by simpa [h] using form e he
    exact hyz e he hy.symm
  have anchor (e : E) (he : e ∈ U) :
      let c := col e.2.2
      (c.2.1 : ℝ²) ≠ e.2.2 ∧ (e.2.2 : ℝ²) ∈ line[ℝ, (a : ℝ²), (c.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ≠ line[ℝ, (a : ℝ²), (c.2.1 : ℝ²)] ∧
      (e.2.2 : ℝ²) = u c • (a : ℝ²) + (1-u c) • (c.2.1 : ℝ²) := by
    obtain ⟨hne, hc, hrow, hthird⟩ := hcol e he
    refine ⟨by simpa only [hthird] using hyz _ hc, ?_, ?_, ?_⟩
    · simpa only [hrow, hthird] using (hgeo _ hc).2.2.2.2
    · intro hl
      have eqE := hinj (hUT he) hc (by simpa only [hrow] using hl)
      exact hne ((congrArg (fun f : E => f.1) eqE).trans hrow)
    · simpa only [hrow, hthird] using form _ hc
  have hkey (e : E) (he : e ∈ U) (f : E) (hf : f ∈ U) (hx : e.1 = f.1) (hc : R e f) :
      key e = key f := by
    obtain ⟨hb, hab, hl, ha⟩ := anchor e he
    obtain ⟨hB, haB, hL, hA⟩ := anchor f hf
    apply (projective e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1 e.2.2 f.2.2
      (u e) (u (col e.2.2)) (u f) (u (col f.2.2)) (hxy e (hUT he))
      (hx.symm ▸ hxy f (hUT hf)) hb hB (hgeo e (hUT he)).2.2.2.2 hab
      (hx.symm ▸ (hgeo f (hUT hf)).2.2.2.2) haB hl (hx.symm ▸ hL) (form e (hUT he)) ha
      (hx.symm ▸ form f (hUT hf)) hA (nz _ (hcol e he).2.1) (nz _ (hcol f hf).2.1)).mp hc.1
  have hudeg (x : S) : (U.filter fun e => e.1 = x).card ≤ S.card :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hUT)).trans (hdeg x)
  obtain ⟨mode, henergy⟩ := modes S U key R hudeg hkey
  let W := U.filter fun e => key e = mode e.1
  have hcount' : δ * (S.card : ℝ)^3 ≤
      ((∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x), (U.filter fun f => f.1 = x ∧ R e f).card : ℕ) : ℝ) := hcount
  have inequality : δ * (S.card : ℝ)^3 ≤ S.card * (W.card : ℝ) := by
    apply hcount'.trans
    rw [← Nat.cast_mul, Nat.cast_le]
    unfold W
    convert! henergy using 1
    congr!
  have hW : δ * (S.card : ℝ)^2 ≤ W.card := by
    have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
    apply le_of_mul_le_mul_right (a := (S.card : ℝ)) _ hn'
    nlinarith only [inequality]
  let unit (k : ℝ) : ℝˣ := if h : k = 0 then 1 else Units.mk0 k h
  let A (p : ℝ²) : ℝˣ := if h : p ∈ S then unit (mode ⟨p,h⟩) else 1
  let D (p : ℝ²) : ℝˣ := if h : p ∈ S then (unit (u (col ⟨p,h⟩)))⁻¹ else 1
  refine ⟨W, (Finset.filter_subset ..).trans hUT, hW, A, D, ?_⟩
  intro e he
  obtain ⟨heU, hm⟩ := Finset.mem_filter.mp he
  have hv := nz _ (hcol e heU).2.1
  have hm0 : mode e.1 ≠ 0 := hm ▸ div_ne_zero (nz _ (hUT heU)) hv
  change u e * (D e.2.2 : ℝ) = (A e.1 : ℝ)
  simpa [A,D,unit,e.1.property,e.2.2.property,hm0,hv,key,div_eq_mul_inv] using hm



-- The average number of accessible triples from a common anchor is controlled
-- by the square of the total column degree, with no density regularity assumption.
private theorem anchored_mass {I J : Type*} (X : Finset I) (Z : Finset J)
    (hX : X.Nonempty) (G : I → J → Prop) [∀ i j, Decidable (G i j)] :
    let d (z : J) := (X.filter fun x => G x z).card
    ∃ a ∈ X, (∑ z ∈ Z, d z)^2 ≤ Z.card * X.card * ∑ z ∈ Z, (if G a z then d z else 0) := by
  classical
  intro d
  let mass (a : I) := ∑ z ∈ Z, (if G a z then d z else 0)
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image X mass hX
  refine ⟨a, ha, ?_⟩
  have hsum : ∑ a ∈ X, mass a = ∑ z ∈ Z, d z ^ 2 := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_filter]
    simp [d, sq]
  have hmax : ∑ z ∈ Z, d z ^ 2 ≤ X.card * mass a := by
    rw [← hsum]
    calc ∑ x ∈ X, mass x ≤ ∑ _x ∈ X, mass a := Finset.sum_le_sum hm
      _ = _ := by simp
  calc
    (∑ z ∈ Z, d z) ^ 2 ≤ Z.card * ∑ z ∈ Z, d z ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ Z.card * (X.card * mass a) := Nat.mul_le_mul_left _ hmax
    _ = _ := by rw [Nat.mul_assoc]

-- With one common row coefficient on each retained row, their ordered
-- pair count is at least the square of the retained mass divided by row count.
private theorem fiber_collisions {E I : Type*} [Fintype I] (W : Finset E) (row : E → I) :
    W.card^2 ≤ Fintype.card I * ∑ x : I, ((W.filter fun e => row e = x).card)^2 := by
  classical
  have h : W.card = ∑ x : I, (W.filter fun e => row e = x).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  calc W.card^2 = (∑ x : I, (W.filter fun e => row e = x).card)^2 := by rw [← h]
       _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
          (f := fun x => (W.filter fun e => row e = x).card))

-- The restriction uses a genuine representative edge in every selected column.
private theorem choose_anchor {E I J : Type*} [Nonempty E] [Fintype I] [Fintype J] [Nonempty I]
    (W : Finset E) (row : E → I) (col : E → J)
    (simple : ∀ e ∈ W, ∀ f ∈ W, row e = row f → col e = col f → e = f) :
    ∃ (a : I) (anchor : J → E) (U : Finset E), U ⊆ W ∧
      (∀ e ∈ U, row e ≠ a ∧ anchor (col e) ∈ W ∧ row (anchor (col e)) = a ∧
          col (anchor (col e)) = col e) ∧
      W.card^2 ≤ Fintype.card J * Fintype.card I * (U.card + Fintype.card J) := by
  classical
  let fiber (z : J) := W.filter fun e => col e = z
  let G (x : I) (z : J) := x ∈ (fiber z).image row
  have card_d (z : J) : (Finset.univ.filter fun x => G x z).card = (fiber z).card := by
    have eqset : Finset.univ.filter (fun x => G x z) = (fiber z).image row := by ext x; simp [G]
    rw [eqset]
    apply Finset.card_image_of_injOn
    intro e he f hf hr
    obtain ⟨heW, hez⟩ := Finset.mem_filter.mp he
    obtain ⟨hfW, hfz⟩ := Finset.mem_filter.mp hf
    exact simple e heW f hfW hr (hez.trans hfz.symm)
  obtain ⟨a, _, hmass⟩ := anchored_mass (Finset.univ : Finset I)
    (Finset.univ : Finset J) Finset.univ_nonempty G
  change (∑ z : J, (Finset.univ.filter fun x => G x z).card)^2 ≤ (Finset.univ : Finset J).card * (Finset.univ : Finset I).card * (∑ z : J, if G a z then (Finset.univ.filter fun x => G x z).card else 0) at hmass
  simp_rw [card_d] at hmass
  have hsum : ∑ z : J, (fiber z).card = W.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  rw [hsum] at hmass
  let C := W.filter fun e => G a (col e)
  let U := C.filter fun e => row e ≠ a
  let good (z : J) (f : E) := G a z → f ∈ W ∧ row f = a ∧ col f = z
  have hanchor (z : J) : ∃ f : E, good z f := by
    by_cases h : G a z
    · obtain ⟨f, hf, hfa⟩ := Finset.mem_image.mp h
      obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hf
      exact ⟨f, fun _ => ⟨hw,hfa,hz⟩⟩
    · exact ⟨Classical.arbitrary E, fun hz => (h hz).elim⟩
  choose anch ha using hanchor
  refine ⟨a, anch, U, (Finset.filter_subset ..).trans (Finset.filter_subset ..), ?_, ?_⟩
  · intro e he
    obtain ⟨hc, hne⟩ := Finset.mem_filter.mp he
    exact ⟨hne, ha _ (Finset.mem_filter.mp hc).2⟩
  have hc : ∑ z : J, (if G a z then (fiber z).card else 0) = C.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ) (s := C)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs with h
    · apply congrArg Finset.card
      ext e
      simp only [fiber, C, Finset.mem_filter]
      exact ⟨fun ⟨hw,hz⟩ => ⟨⟨hw,hz.symm ▸ h⟩,hz⟩, fun ⟨⟨hw,_⟩,hz⟩ => ⟨hw,hz⟩⟩
    · symm
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heC,hz⟩ := Finset.mem_filter.mp he
      exact h (hz ▸ (Finset.mem_filter.mp heC).2)
  let B := C.filter fun e => row e = a
  have hsmall : B.card ≤ Fintype.card J := by
    have hi : (B : Set E).InjOn col := by
      intro e he f hf hz
      obtain ⟨heC,her⟩ := Finset.mem_filter.mp he
      obtain ⟨hfC,hfr⟩ := Finset.mem_filter.mp hf
      exact simple e (Finset.mem_filter.mp heC).1 f (Finset.mem_filter.mp hfC).1
        (her.trans hfr.symm) hz
    rw [← Finset.card_image_of_injOn hi]
    exact Finset.card_le_univ _
  have hpart : B.card + U.card = C.card := Finset.card_filter_add_card_filter_not ..
  rw [hc] at hmass
  simpa using hmass.trans (Nat.mul_le_mul_left _ (show C.card ≤ U.card + Fintype.card J by omega))


private theorem transfer_pencil_energy (n w v q d : ℝ) (hn : 0 < n) (hd : 0 < d)
    (hw : d * n^2 ≤ w) (hv : w^2 ≤ n*n*(v+n)) (hq : v^2 ≤ n*q)
    (hlarge : 2 ≤ d^2*n) : (d^4/4) * n^3 ≤ q := by
  have hA := pow_le_pow_left₀ (show 0 ≤ d*n^2 by positivity) hw 2
  have hB : d^2*n^2 ≤ v+n := by
    apply le_of_mul_le_mul_right (a := n^2) _ (by positivity)
    nlinarith only [hA,hv]
  have hC : d^2*n^2/2 ≤ v := by
    nlinarith only [hB, mul_le_mul_of_nonneg_right hlarge hn.le]
  have hD := pow_le_pow_left₀ (show 0 ≤ d^2*n^2/2 by positivity) hC 2
  apply le_of_mul_le_mul_right (a := n) _ hn
  nlinarith only [hD,hq]

private theorem proper_connector_count {E I : Type*} [Fintype I] (U : Finset E) (S : Finset ℝ²)
    (row : E → I) (y b : E → ℝ²) (R : E → E → Prop)
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (hy : ∀ e ∈ U, y e ∈ S)
    (hinj : ∀ e ∈ U, ∀ f ∈ U, row e = row f → y e = y f → e = f) :
    (∑ x : I, ∑ e ∈ U.filter (fun e => row e = x), (U.filter fun f => row f = x ∧ R e f).card)
      ≤ (∑ x : I, ∑ e ∈ U.filter (fun e => row e = x),
        (U.filter fun f => row f = x ∧ R e f ∧ y f ∉ line[ℝ,y e,b e]).card) + 4*U.card := by
  classical
  let F (x : I) (e : E) := U.filter fun f => row f = x ∧ R e f
  have local_bound (x : I) (e : E) : (F x e).card ≤
      (U.filter fun f => row f = x ∧ R e f ∧ y f ∉ line[ℝ,y e,b e]).card + 4 := by
    let L := line[ℝ,y e,b e]
    let bad := (F x e).filter fun f => y f ∈ L
    let good := (F x e).filter fun f => y f ∉ L
    have inj : (bad : Set E).InjOn y := by
      intro f hf g hg heq
      obtain ⟨⟨hfU,hfx,_⟩,_⟩ : (f ∈ U ∧ row f = x ∧ R e f) ∧ y f ∈ L := by
        simpa only [bad,F,Finset.mem_coe,Finset.mem_filter] using hf
      obtain ⟨⟨hgU,hgx,_⟩,_⟩ : (g ∈ U ∧ row g = x ∧ R e g) ∧ y g ∈ L := by
        simpa only [bad,F,Finset.mem_coe,Finset.mem_filter] using hg
      exact hinj f hfU g hgU (hfx.trans hgx.symm) heq
    have hb : bad.card ≤ 4 := by
      rw [← Finset.card_image_of_injOn inj]
      by_contra! h
      obtain ⟨B, hsub, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (bad.image y).card by omega)
      have data (p : ℝ²) (hp : p ∈ B) : p ∈ S ∧ p ∈ L := by
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (hsub hp)
        obtain ⟨hF,hL⟩ := Finset.mem_filter.mp hf
        exact ⟨hy f (Finset.mem_filter.mp hF).1,hL⟩
      apply hcap (B : Set ℝ²) (fun p hp => (data p hp).1) B.finite_toSet (by simpa using hcard)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y e, b e -ᵥ y e, fun q hq => ?_⟩
      obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (data q hq).2
      exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
    have hgood : good = U.filter (fun f => row f = x ∧ R e f ∧ y f ∉ line[ℝ,y e,b e]) := by
      ext f
      simp only [good,F,L,Finset.mem_filter,and_assoc]
    have hpart : bad.card + good.card = (F x e).card := Finset.card_filter_add_card_filter_not ..
    rw [← hgood]
    omega
  have hcard : ∑ x : I, (U.filter fun e => row e = x).card = U.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  calc
    _ ≤ ∑ x : I, ∑ e ∈ U.filter (fun e => row e = x),
           ((U.filter fun f => row f = x ∧ R e f ∧ y f ∉ line[ℝ,y e,b e]).card + 4) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => local_bound x e
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                      Nat.cast_id, ← Finset.sum_mul]
                rw [hcard, Nat.mul_comm U.card]

set_option maxHeartbeats 1500000 in
theorem converse (projective : H1) (potential : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1.H1) : H3 := by
  classical
  let side (y b x : ℝ²) : ℝ :=
    (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0)
  let meeting (x a y b Y B : ℝ²) : Prop :=
    (side y b x = side y b a ∧ side Y B x = side Y B a) ∨
    ∃ t : ℝ, side y b (t • x + (1-t) • a) = 0 ∧
      side Y B (t • x + (1-t) • a) = 0
  intro ρ hρ _
  obtain ⟨d, hd, N, hp⟩ := potential ρ hρ
  refine ⟨d^4/8, by positivity, max (max (max N 1) ⌈2/d^2⌉₊) ⌈32/d^4⌉₊, ?_⟩
  intro S hN hcap hmel S1 S2 S3 hparts T hsize hinj hgeo hdeg hsq hstar
  have hn : 0 < S.card := by omega
  let _ : Nonempty S := (Finset.card_pos.mp hn).to_subtype
  let E := S × S × S
  let represents (e : E) (t : ℝ) := e ∈ T →
      (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²)
  have choose_r (e : E) : ∃ t : ℝ, represents e t := by
    by_cases he : e ∈ T
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hgeo e he).2.2.2.2
      exact ⟨t, fun _ => by simpa only [AffineMap.lineMap_apply_module] using ht.symm⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose r hr using choose_r
  obtain ⟨W, hWT, hw, A, D, hpot⟩ := hp S (by omega) hcap hmel S1 S2 S3 hparts T hsize
    hinj hgeo hdeg hsq hstar r hr
  have simple (e : E) (he : e ∈ W) (f : E) (hf : f ∈ W) (hx : e.1 = f.1) (hz : e.2.2 = f.2.2) :
      e = f := by
    have through (g : E) (hg : g ∈ W) :
        line[ℝ, (g.1 : ℝ²), (g.2.2 : ℝ²)] = line[ℝ, (g.1 : ℝ²), (g.2.1 : ℝ²)] := by
      obtain ⟨hx1, _, hz3, _, hzL⟩ := hgeo g (hWT hg)
      have hxz : (g.1 : ℝ²) ≠ (g.2.2 : ℝ²) := by
        intro h
        exact Finset.disjoint_left.mp hparts.2.2.2.2.1 hx1 (h ▸ hz3)
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hzL hxz
    apply hinj (hWT he) (hWT hf)
    change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [← through e he, ← through f hf, hx, hz]
  obtain ⟨a,col,U,hUW,hcolW,hanchor⟩ := choose_anchor W (fun e : E => e.1) (fun e => e.2.2) simple
  let u (e : E) := 1-r e
  have hUT : U ⊆ T := hUW.trans hWT
  have hcol (e : E) (he : e ∈ U) :
      e.1 ≠ a ∧ col e.2.2 ∈ T ∧ (col e.2.2).1 = a ∧ (col e.2.2).2.2 = e.2.2 :=
    ⟨(hcolW e he).1,hWT (hcolW e he).2.1,(hcolW e he).2.2⟩
  refine ⟨a,col,U,hUT,hcol,?_⟩
  have hxy (e : E) (he : e ∈ T) : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := by
    intro h
    exact Finset.disjoint_left.mp hparts.2.2.2.1 (hgeo e he).1 (h ▸ (hgeo e he).2.1)
  have hyz (e : E) (he : e ∈ T) : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := by
    intro h
    exact Finset.disjoint_left.mp hparts.2.2.2.2.2 (hgeo e he).2.1 (h ▸ (hgeo e he).2.2.1)
  have form (e : E) (he : e ∈ T) :
      (e.2.2 : ℝ²) = u e • (e.1 : ℝ²) + (1-u e) • (e.2.1 : ℝ²) := by
    simpa [u] using hr e he
  have nz (e : E) (he : e ∈ T) : u e ≠ 0 := by
    intro h
    have hy : (e.2.2 : ℝ²) = (e.2.1 : ℝ²) := by simpa [h] using form e he
    exact hyz e he hy.symm
  have anchor (e : E) (he : e ∈ U) :
      let c := col e.2.2
      (c.2.1 : ℝ²) ≠ e.2.2 ∧ (e.2.2 : ℝ²) ∈ line[ℝ, (a : ℝ²), (c.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ≠ line[ℝ, (a : ℝ²), (c.2.1 : ℝ²)] ∧
      (e.2.2 : ℝ²) = u c • (a : ℝ²) + (1-u c) • (c.2.1 : ℝ²) := by
    obtain ⟨hne, hc, hrow, hthird⟩ := hcol e he
    refine ⟨by simpa only [hthird] using hyz _ hc, ?_, ?_, ?_⟩
    · simpa only [hrow, hthird] using (hgeo _ hc).2.2.2.2
    · intro hl
      have eqE := hinj (hUT he) hc (by simpa only [hrow] using hl)
      exact hne ((congrArg (fun f : E => f.1) eqE).trans hrow)
    · simpa only [hrow, hthird] using form _ hc

  have ratio (e : E) (he : e ∈ U) :
      u e / u (col e.2.2) = (A e.1 : ℝ) / (A a : ℝ) := by
    obtain ⟨_,hc,hr,hz⟩ := hcolW e he
    have h1 : u e * (D e.2.2 : ℝ) = (A e.1 : ℝ) := hpot e (hUW he)
    have h2 : u (col e.2.2) * (D e.2.2 : ℝ) = (A a : ℝ) := by
      simpa only [hr,hz] using hpot _ hc
    apply (div_eq_div_iff (nz _ (hWT hc)) (A a).ne_zero).mpr
    rw [← h1, ← h2]
    ring
  have meeting_all (x : S) (e : E) (he : e ∈ U) (f : E) (hf : f ∈ U) (hx : e.1 = x) (hy : f.1 = x) :
      meeting e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1 := by
    obtain ⟨hb,hab,hl,ha⟩ := anchor e he
    obtain ⟨hB,haB,hL,hA⟩ := anchor f hf
    have hrow := hx.trans hy.symm
    apply (projective e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1 e.2.2 f.2.2
      (u e) (u (col e.2.2)) (u f) (u (col f.2.2)) (hxy e (hUT he))
      (hrow.symm ▸ hxy f (hUT hf)) hb hB (hgeo e (hUT he)).2.2.2.2 hab
      (hrow.symm ▸ (hgeo f (hUT hf)).2.2.2.2) haB hl (hrow.symm ▸ hL) (form e (hUT he)) ha
      (hrow.symm ▸ form f (hUT hf)) hA (nz _ (hcol e he).2.1) (nz _ (hcol f hf).2.1)).mpr
    rw [ratio e he,ratio f hf,hrow]
  let deg (x : S) := (U.filter fun e => e.1 = x).card
  have heq (x : S) (e : E) (he : e ∈ U.filter (fun e => e.1 = x)) :
      (U.filter fun f => f.1 = x ∧ meeting e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1).card = deg x := by
    apply congrArg Finset.card
    ext f
    obtain ⟨heU,hx⟩ := Finset.mem_filter.mp he
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hf,hy,_⟩ => ⟨hf,hy⟩, fun ⟨hf,hy⟩ => ⟨hf,hy,meeting_all x e heU f hf hx hy⟩⟩
  have heqRow (x : S) : (∑ e ∈ U.filter (fun e => e.1=x), (U.filter fun f =>
      f.1 = x ∧ meeting e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1).card) = deg x^2 := by
    calc _ = ∑ _e ∈ U.filter (fun e => e.1=x), deg x := Finset.sum_congr rfl (heq x)
         _ = _ := by simp [deg,sq]
  have sumEq : (∑ x : S, ∑ e ∈ U.filter (fun e => e.1=x), (U.filter fun f =>
      f.1 = x ∧ meeting e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1).card) =
      ∑ x : S, deg x^2 := Finset.sum_congr rfl (fun x _ => heqRow x)
  have hh : W.card^2 ≤ S.card*S.card*(U.card+S.card) := by simpa using hanchor
  have hf : U.card^2 ≤ S.card*(∑ x : S, deg x^2) := by
    have bound := fiber_collisions U (fun e : E => e.1)
    simp only [Fintype.card_coe] at bound
    unfold deg
    convert! bound using 1
    congr!
  have hlarge : 2 / d^2 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2/d^2⌉₊ ≤ S.card by omega))
  have ans := transfer_pencil_energy S.card W.card U.card (∑ x : S, deg x^2 : ℕ) d
    (by exact_mod_cast hn) hd hw (by exact_mod_cast hh) (by exact_mod_cast hf)
    (by nlinarith only [(div_le_iff₀ (show 0 < d^2 by positivity)).mp hlarge])
  rw [← sumEq] at ans
  let meets (e f : E) := meeting e.1 a e.2.1 (col e.2.2).2.1 f.2.1 (col f.2.2).2.1
  let left (e : E) : ℝ² := e.2.1
  let right (e : E) : ℝ² := (col e.2.2).2.1
  let raw : ℕ := ∑ x : S, ∑ e ∈ U.filter (fun e => e.1=x),
    (U.filter fun f => f.1=x ∧ meets e f).card
  let proper : ℕ := ∑ x : S, ∑ e ∈ U.filter (fun e => e.1=x),
    (U.filter fun f => f.1=x ∧ meets e f ∧ left f ∉ line[ℝ,left e,right e]).card
  have row_inj (e : E) (he : e ∈ U) (f : E) (hf : f ∈ U) (hx : e.1 = f.1)
      (hy : left e = left f) : e = f := by
    apply hinj (hUT he) (hUT hf)
    change line[ℝ, (e.1 : ℝ²), left e] = line[ℝ, (f.1 : ℝ²), left f]
    rw [hx,hy]
  have bound := proper_connector_count U S (fun e : E => e.1) left right meets hcap
    (fun e _ => e.2.1.property) row_inj
  have hbad : raw ≤ proper + 4*U.card := by
    unfold raw proper
    convert! bound using 1 <;> congr!
  have hraw : d^4/4 * (S.card : ℝ)^3 ≤ raw := ans
  have htotal : U.card ≤ S.card^2 := by
    calc U.card = ∑ x : S, (U.filter fun e => e.1=x).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
         _ ≤ ∑ _x : S, S.card := Finset.sum_le_sum fun x _ =>
           (Finset.card_le_card (Finset.filter_subset_filter _ hUT)).trans (hdeg x)
         _ = _ := by simp [sq]
  have hbad' : (raw : ℝ) ≤ (proper : ℝ) + 4*(S.card : ℝ)^2 := by
    exact_mod_cast hbad.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 htotal) proper)
  have hN32 : 32 / d^4 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈32/d^4⌉₊ ≤ S.card by omega))
  have hlong := (div_le_iff₀ (show 0 < d^4 by positivity)).mp hN32
  have hfinal : d^4/8 * (S.card : ℝ)^3 ≤ proper := by
    nlinarith only [hraw,hbad',mul_le_mul_of_nonneg_right hlong (sq_nonneg (S.card : ℝ))]
  exact hfinal

/-- In three homogeneous coordinates the polar products of two independent
triples cannot have the additive form forced by null separations on all nine pairs. -/
private theorem conic_grid_obstruction (X J Z : Matrix (Fin 3) (Fin 3) ℝ)
    (hx : X.det ≠ 0) (hj : J.det ≠ 0) (hz : Z.det ≠ 0)
    (p q : Fin 3 → ℝ) :
    ¬ ∀ i j, (X*J*Z.transpose) i j = p i + q j := by
  intro h
  have heq : X*J*Z.transpose = Matrix.of (fun i j => p i + q j) := Matrix.ext h
  have hzero : (Matrix.of (fun i j => p i + q j) : Matrix (Fin 3) (Fin 3) ℝ).det = 0 := by
    simp only [Matrix.det_fin_three,Matrix.of_apply]
    ring
  rw [← heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hzero
  exact mul_ne_zero (mul_ne_zero hx hj) hz hzero

open Matrix in
private theorem conic_null_grid (X J Z : Matrix (Fin 3) (Fin 3) ℝ)
    (hx : X.det ≠ 0) (hj : J.det ≠ 0) (hz : Z.det ≠ 0) (hs : J.IsSymm) :
    ¬ ∀ i j, dotProduct (Z j - X i) (J.mulVec (Z j-X i)) = 0 := by
  intro h
  apply conic_grid_obstruction X J Z hx hj hz
    (fun i => dotProduct (X i) (J.mulVec (X i))/2)
    (fun j => dotProduct (Z j) (J.mulVec (Z j))/2)
  intro i j
  have hsym := J.dotProduct_transpose_mulVec (Z j) (X i)
  rw [hs.eq] at hsym
  have hij := h i j
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hsym] at hij
  have hval : (X*J*Z.transpose) i j = dotProduct (X i) (J.mulVec (Z j)) := by
    rw [dotProduct_mulVec]
    rfl
  rw [hval]
  linarith only [hij]

/-- Affine point in homogeneous coordinates. -/
private def homogeneousPoint (p : ℝ²) : Fin 3 → ℝ := ![p 0,p 1,1]

/-- For any two noncollinear triples of rows and columns, their nine edges
cannot all carry potentials with their second points on one nonsingular conic. -/
theorem conic_grid_forbids_potentials (x z : Fin 3 → ℝ²) (y : Fin 3 → Fin 3 → ℝ²)
    (u : Fin 3 → Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (hs : J.IsSymm)
    (hj : J.det ≠ 0) (hx : (Matrix.of fun i => homogeneousPoint (x i)).det ≠ 0)
    (hz : (Matrix.of fun j => homogeneousPoint (z j)).det ≠ 0)
    (hc : ∀ i j, dotProduct (homogeneousPoint (y i j)) (J.mulVec (homogeneousPoint (y i j))) = 0)
    (he : ∀ i j, z j = u i j • x i + (1-u i j) • y i j) :
    ¬ ∃ A D : ℝ² → ℝˣ, ∀ i j, u i j * (D (z j) : ℝ) = (A (x i) : ℝ) := by
  classical
  rintro ⟨A,D,hpot⟩
  let lift (p : Fin 3 → ℝ²) (F : ℝ² → ℝˣ) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (fun i => (F (p i) : ℝ)) * Matrix.of fun i => homogeneousPoint (p i)
  have detlift (p : Fin 3 → ℝ²) (F : ℝ² → ℝˣ)
      (h : (Matrix.of fun i => homogeneousPoint (p i)).det ≠ 0) : (lift p F).det ≠ 0 := by
    dsimp only [lift]; rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)) h
  apply conic_null_grid (lift x A) J (lift z D) (detlift x A hx) hj (detlift z D hz) hs
  intro i j
  let t := (D (z j) : ℝ)*(1-u i j)
  have rel : lift z D j - lift x A i = t • homogeneousPoint (y i j) := by
    have hcoord (k : Fin 2) : z j k = u i j * x i k + (1-u i j)*y i j k := by
      have hh := congrArg (fun p : ℝ² => p k) (he i j)
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hh
    ext k
    fin_cases k <;> simp [lift, Matrix.diagonal_mul, homogeneousPoint,t, ← hpot i j]
    all_goals first | rw [hcoord 0]; ring | rw [hcoord 1]; ring | ring
  rw [rel,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,hc,smul_zero,smul_zero]

private theorem area_zero_line (x y b : ℝ²) (hd : x ≠ y) (h : (x 0 - y 0) * (b 1 - y 1) - (x 1-y 1)*(b 0-y 0) = 0) :
    b ∈ line[ℝ, x, y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  have build (i : Fin 2) (hi : y i - x i ≠ 0) :
      ∀ j : Fin 2, (y i - x i) * (b j - x j) = (b i - x i) * (y j - x j) := by
    intro j
    fin_cases i <;> fin_cases j
    · ring
    · change (y 0 - x 0) * (b 1 - x 1) = (b 0 - x 0) * (y 1 - x 1)
      linear_combination -h
    · change (y 1 - x 1) * (b 0 - x 0) = (b 1 - x 1) * (y 0 - x 0)
      linear_combination h
    · ring
  have coord : ∃ i : Fin 2, y i - x i ≠ 0 := by
    by_contra! hall
    exact hd (by ext i; exact (sub_eq_zero.mp (hall i)).symm)
  obtain ⟨i, hi⟩ := coord
  refine ⟨(b i - x i) / (y i - x i), ?_⟩
  ext j
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hi]
  linear_combination -(build i hi j)


private theorem line_cap_four (S B : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hBS : B ⊆ S) (a b : ℝ²) (hall : ∀ p ∈ B, p ∈ line[ℝ,a,b]) : B.card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨F,hFB,hsize⟩ := Finset.exists_subset_card_eq (show 5 ≤ B.card by omega)
  apply hcap (F : Set ℝ²) (fun _ hp => hBS (hFB hp)) F.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun q hq => ?_⟩
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall _ (hFB hq))
  exact ⟨t,by simpa [AffineMap.lineMap_apply] using ht.symm⟩

private def nonflat (a b c : ℝ²) : Prop :=
  (Matrix.of fun i : Fin 3 => homogeneousPoint (![a,b,c] i)).det ≠ 0

private theorem outside_line_nonflat (a b c : ℝ²) (hab : a ≠ b)
    (hc : c ∉ line[ℝ,a,b]) : nonflat a b c := by
  intro h
  apply hc
  apply area_zero_line a b c hab
  change (Matrix.of fun i : Fin 3 => homogeneousPoint (![a,b,c] i)).det = 0 at h
  simp [Matrix.det_fin_three,homogeneousPoint] at h
  linear_combination -h

private theorem five_contains_triangle (S B : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hBS : B ⊆ S) (hsize : 4 < B.card) :
    ∃ x : Fin 3 → ℝ², (∀ i, x i ∈ B) ∧ (Matrix.of fun i => homogeneousPoint (x i)).det ≠ 0 := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  have outside : ∃ c ∈ B, c ∉ line[ℝ,a,b] := by
    by_contra! hall
    exact (Nat.not_le_of_gt hsize) (line_cap_four S B hcap hBS a b hall)
  obtain ⟨c,hc,hoff⟩ := outside
  exact ⟨![a,b,c],by intro i; fin_cases i <;> simp [ha,hb,hc],outside_line_nonflat a b c hab hoff⟩

/-- A noncollinear triple has at most four common neighbors in a conic-colored
potential graph. This uses only the no-five assumption for the column set. -/
private theorem conic_common_neighbors (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (G : ℝ² → ℝ² → Prop) [∀ p q, Decidable (G p q)]
    (y : ℝ² → ℝ² → ℝ²) (u : ℝ² → ℝ² → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : J.IsSymm) (hj : J.det ≠ 0) (A D : ℝ² → ℝˣ)
    (hedge : ∀ p q, G p q → q = u p q • p + (1-u p q) • y p q ∧
      u p q * (D q : ℝ) = (A p : ℝ) ∧
      dotProduct (homogeneousPoint (y p q)) (J.mulVec (homogeneousPoint (y p q))) = 0)
    (x : Fin 3 → ℝ²) (hx : (Matrix.of fun i => homogeneousPoint (x i)).det ≠ 0) :
    (S.filter fun q => ∀ i, G (x i) q).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨z,hz,hdet⟩ := five_contains_triangle S _ hcap (Finset.filter_subset ..) h
  have edge (i j : Fin 3) := hedge (x i) (z j) ((Finset.mem_filter.mp (hz j)).2 i)
  exact conic_grid_forbids_potentials x z (fun i j => y (x i) (z j))
    (fun i j => u (x i) (z j)) J hs hj hx hdet (fun i j => (edge i j).2.2)
    (fun i j => (edge i j).1) ⟨A,D,fun i j => (edge i j).2.1⟩

/-- Count ordered noncollinear triples in a fiber. No line contains more than
four of its points, so after two distinct choices at least d-4 choices remain. -/
private theorem nonflat_triple_mass (S B : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hBS : B ⊆ S) :
    (B.card-4)^3 ≤ ∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ B, (if nonflat a b c then 1 else 0 : ℕ) := by
  classical
  let d := B.card-4
  have pair (a b : ℝ²) (hab : a ≠ b) :
      d ≤ ∑ c ∈ B, (if nonflat a b c then 1 else 0 : ℕ) := by
    let F := B.filter fun c => c ∈ line[ℝ,a,b]
    have hF : F.card ≤ 4 := line_cap_four S F hcap
      ((Finset.filter_subset ..).trans hBS) a b (fun c hc => (Finset.mem_filter.mp hc).2)
    have ht : F.card + (B.filter fun c => c ∉ line[ℝ,a,b]).card = B.card :=
      Finset.card_filter_add_card_filter_not ..
    have hsub : (B.filter fun c => c ∉ line[ℝ,a,b]) ⊆ (B.filter fun c => nonflat a b c) := by
      intro c hc
      obtain ⟨hc,hoff⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc,outside_line_nonflat a b c hab hoff⟩
    have hl := Finset.card_le_card hsub
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    dsimp only [d]; omega
  have per (a : ℝ²) (ha : a ∈ B) :
      d*d ≤ ∑ b ∈ B, ∑ c ∈ B, (if nonflat a b c then 1 else 0 : ℕ) := by
    have hcnt : d ≤ (B.erase a).card := by rw [Finset.card_erase_of_mem ha]; dsimp [d]; omega
    calc d*d ≤ (B.erase a).card * d := Nat.mul_le_mul_right _ hcnt
         _ = ∑ _b ∈ B.erase a, d := by simp
         _ ≤ ∑ b ∈ B.erase a, ∑ c ∈ B, (if nonflat a b c then 1 else 0 : ℕ) :=
           Finset.sum_le_sum fun b hb => pair a b (Finset.mem_erase.mp hb).1.symm
         _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
  change d^3 ≤ _
  calc d^3 = d*(d*d) := by ring
       _ ≤ B.card*(d*d) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
       _ = ∑ _a ∈ B, d*d := by simp
       _ ≤ _ := Finset.sum_le_sum per

/-- Summing the third moment over columns gives a subquadratic bound for the
number of conic-colored edges in any potential graph in general position. -/
private theorem triangle_moment_bound (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (G : ℝ² → ℝ² → Prop) [∀ p q, Decidable (G p q)]
    (common : ∀ a b c, nonflat a b c →
      (S.filter fun q => G a q ∧ G b q ∧ G c q).card ≤ 4) :
    (∑ q ∈ S, ((S.filter fun p => G p q).card-4)^3) ≤ 4*S.card^3 := by
  classical
  let t (a b c q : ℝ²) : ℕ := if G a q ∧ G b q ∧ G c q ∧ nonflat a b c then 1 else 0
  have per (q : ℝ²) : ((S.filter fun p => G p q).card-4)^3 ≤
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, t a b c q := by
    apply (nonflat_triple_mass S _ hcap (Finset.filter_subset ..)).trans
    simp_rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : G a q
    · simp only [ha,if_true]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : G b q
      · simp only [hb,if_true]
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : G c q <;> simp [t,ha,hb,hc]
      · simp [t,ha,hb]
    · simp [t,ha]
  have cap (a b c : ℝ²) : (∑ q ∈ S, t a b c q) ≤ 4 := by
    by_cases h : nonflat a b c
    · simpa [t,h, ← Finset.sum_filter] using common a b c h
    · simp [t,h]
  calc
    _ ≤ ∑ q ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, t a b c q :=
      Finset.sum_le_sum fun q _ => per q
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ q ∈ S, t a b c q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, ∑ _c ∈ S, 4 := Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => cap a b c
    _ = _ := by simp; ring

/-- If E counts conic-colored potential edges, the cubic bound is
(E - 4n)^3 ≤ 4 n^5. In particular fixed positive edge density is impossible
for arbitrarily large n. Subtraction is truncated in the natural numbers. -/
private theorem sparse_from_triangle_moment {P : Type*} (S : Finset P) (degree : P → ℕ)
    (hm : (∑ q ∈ S, (degree q-4)^3) ≤ 4*S.card^3) :
    ((∑ q ∈ S, degree q)-4*S.card)^3 ≤ 4*S.card^5 := by
  let d q := degree q - 4
  have hsum : (∑ q ∈ S, degree q) ≤ (∑ q ∈ S, d q) + 4*S.card := by
    calc _ ≤ ∑ q ∈ S, (d q + 4) := Finset.sum_le_sum fun q _ => by dsimp [d]; omega
         _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]
  have htr : (∑ q ∈ S, degree q)-4*S.card ≤ ∑ q ∈ S, d q := by omega
  calc _ ≤ (∑ q ∈ S, d q)^3 := Nat.pow_le_pow_left htr _
       _ ≤ S.card^2 * ∑ q ∈ S, d q^3 :=
         pow_sum_le_card_mul_sum_pow (fun q _ => Nat.zero_le (d q)) 2
       _ ≤ S.card^2 * (4*S.card^3) := Nat.mul_le_mul_left _ hm
       _ = _ := by ring

/-- A nonsingular conic can account for at most a subquadratic number of
edges in a family carrying row and column potentials. -/
private theorem conic_edge_bound (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (G : ℝ² → ℝ² → Prop) [∀ p q, Decidable (G p q)]
    (y : ℝ² → ℝ² → ℝ²) (u : ℝ² → ℝ² → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : J.IsSymm) (hj : J.det ≠ 0) (A D : ℝ² → ℝˣ)
    (hedge : ∀ p q, G p q → q = u p q • p + (1-u p q) • y p q ∧
      u p q * (D q : ℝ) = (A p : ℝ) ∧
      dotProduct (homogeneousPoint (y p q)) (J.mulVec (homogeneousPoint (y p q))) = 0) :
    ((∑ q ∈ S, (S.filter fun p => G p q).card) - 4*S.card)^3 ≤ 4*S.card^5 := by
  classical
  apply sparse_from_triangle_moment
  apply triangle_moment_bound S hcap
  intro a b c h
  have bound := conic_common_neighbors S hcap G y u J hs hj A D hedge ![a,b,c] h
  have heq : (S.filter fun q => ∀ i : Fin 3, G (![a,b,c] i) q) =
      S.filter fun q => G a q ∧ G b q ∧ G c q := by
    ext q
    simp [Fin.forall_fin_succ]
  simpa only [heq] using bound

/-- The conic sparsity bound directly for the triples used in the proposed
potential extraction. Each original line is represented at most once. -/
private theorem conic_triple_bound (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (W : Finset (S × S × S)) (r : S × S × S → ℝ) (A D : ℝ² → ℝˣ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (hs : J.IsSymm) (hj : J.det ≠ 0)
    (simple : ∀ e ∈ W, ∀ f ∈ W, e.1 = f.1 → e.2.2 = f.2.2 → e = f)
    (form : ∀ e ∈ W, (e.2.2 : ℝ²) = (1-r e) • (e.1 : ℝ²) + r e • (e.2.1 : ℝ²))
    (pot : ∀ e ∈ W, (1-r e) * (D e.2.2 : ℝ) = (A e.1 : ℝ))
    (conic : ∀ e ∈ W, dotProduct (homogeneousPoint e.2.1) (J.mulVec (homogeneousPoint e.2.1)) = 0) :
    (W.card-4*S.card)^3 ≤ 4*S.card^5 := by
  classical
  let G (p q : ℝ²) := ∃ e ∈ W, (e.1 : ℝ²) = p ∧ (e.2.2 : ℝ²) = q
  have pick (p q : ℝ²) : ∃ v : ℝ × ℝ², G p q → q = v.1 • p + (1-v.1) • v.2 ∧
      v.1*(D q : ℝ) = (A p : ℝ) ∧ dotProduct (homogeneousPoint v.2) (J.mulVec (homogeneousPoint v.2)) = 0 := by
    by_cases h : G p q
    · obtain ⟨e,he,rfl,rfl⟩ := h
      refine ⟨(1-r e,e.2.1),fun _ => ⟨?_,pot e he,conic e he⟩⟩
      simpa using form e he
    · exact ⟨(0,0),fun h' => (h h').elim⟩
  choose v hv using pick
  have bound := conic_edge_bound S hcap G (fun p q => (v p q).2)
    (fun p q => (v p q).1) J hs hj A D hv
  have card (q : ℝ²) : (S.filter fun p => G p q).card =
      (W.filter fun e => (e.2.2 : ℝ²) = q).card := by
    let F := W.filter fun e => (e.2.2 : ℝ²) = q
    have heq : (S.filter fun p => G p q) = F.image (fun e => (e.1 : ℝ²)) := by
      ext p
      constructor
      · intro h
        obtain ⟨e,he,hp,hq⟩ := (Finset.mem_filter.mp h).2
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he,hq⟩,hp⟩
      · intro h
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨he,hq⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨e.1.property,e,he,rfl,hq⟩
    rw [heq]
    apply Finset.card_image_of_injOn
    intro e he f hf hx
    obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hfq⟩ := Finset.mem_filter.mp hf
    exact simple e he f hf (Subtype.ext hx) (Subtype.ext (heq.trans hfq.symm))
  simp_rw [card] at bound
  have total : W.card = ∑ q ∈ S, (W.filter fun e => (e.2.2 : ℝ²) = q).card :=
    Finset.card_eq_sum_card_fiberwise fun e _ => e.2.2.property
  rwa [← total] at bound

private theorem conic_density_cutoff (d : ℝ) (hd : 0 < d) (n w : ℕ)
    (hn : 0 < (n : ℝ)) (h8 : 8/d ≤ n) (h32 : 32/d^3 < n)
    (size : d*(n : ℝ)^2 ≤ w) (bound : (w-4*n)^3 ≤ 4*n^5) : False := by
  have step := (div_le_iff₀ hd).mp h8
  have h8' : 8*(n : ℝ) ≤ d*(n : ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right step hn.le]
  have hw : 4*n ≤ w := by exact_mod_cast (show (4:ℝ)*n ≤ w by linarith)
  have hb : ((w : ℝ) - 4*n)^3 ≤ 4*(n : ℝ)^5 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr bound
    simpa [Nat.cast_sub hw] using hh
  have lo : d*(n : ℝ)^2/2 ≤ (w : ℝ)-4*n := by linarith
  have power := pow_le_pow_left₀ (show 0 ≤ d*(n : ℝ)^2/2 by positivity) lo 3
  have step' := (div_lt_iff₀ (pow_pos hd 3)).mp h32
  nlinarith only [power,hb,mul_lt_mul_of_pos_right step' (pow_pos hn 5)]

/-- An unconditional necessary test for the remaining incidence conjecture. If the
target holds, a fixed nonsingular conic cannot contain every designated second
point of any sequence of admissible inputs of fixed positive density. The
matrix of the conic may vary with the finite configuration. -/
theorem potential_excludes_conic_inputs
    (potential : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1.H1) :
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S, ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card) →
    ∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.IsSymm → J.det ≠ 0 →
      (∀ e ∈ T, dotProduct (homogeneousPoint e.2.1) (J.mulVec (homogeneousPoint e.2.1)) = 0) → False := by
  classical
  intro ρ hρ
  obtain ⟨d, hd, N, hp⟩ := potential ρ hρ
  refine ⟨max (max (max N 1) ⌈8/d⌉₊) (⌈32/d^3⌉₊+1), ?_⟩
  intro S hN hcap hmel S1 S2 S3 hparts T hsize hinj hgeo hdeg hsq hstar J hs hj hc
  have h1 : 0 < S.card := by omega
  have h8 : 8/d ≤ (S.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8/d⌉₊ ≤ S.card by omega))
  have h32 : 32/d^3 < (S.card : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈32/d^3⌉₊ < S.card by omega))
  let E := S × S × S
  have choose_r (e : E) : ∃ t : ℝ, e ∈ T →
      (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) := by
    by_cases he : e ∈ T
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hgeo e he).2.2.2.2
      exact ⟨t, fun _ => by simpa only [AffineMap.lineMap_apply_module] using ht.symm⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose r hr using choose_r
  obtain ⟨W, hWT, hw, A, D, hpot⟩ := hp S (by omega) hcap hmel S1 S2 S3 hparts T hsize
    hinj hgeo hdeg hsq hstar r hr
  have simple (e : E) (he : e ∈ W) (f : E) (hf : f ∈ W) (hx : e.1 = f.1) (hz : e.2.2 = f.2.2) :
      e = f := by
    have through (g : E) (hg : g ∈ W) :
        line[ℝ, (g.1 : ℝ²), (g.2.2 : ℝ²)] = line[ℝ, (g.1 : ℝ²), (g.2.1 : ℝ²)] := by
      obtain ⟨hx1, _, hz3, _, hzL⟩ := hgeo g (hWT hg)
      have hxz : (g.1 : ℝ²) ≠ (g.2.2 : ℝ²) := by
        intro h
        exact Finset.disjoint_left.mp hparts.2.2.2.2.1 hx1 (h ▸ hz3)
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hzL hxz
    apply hinj (hWT he) (hWT hf)
    change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [← through e he, ← through f hf, hx, hz]
  have bound := conic_triple_bound S hcap W r A D J hs hj simple
    (fun e he => hr e (hWT he)) hpot (fun e he => hc e (hWT he))
  exact conic_density_cutoff d hd S.card W.card (by exact_mod_cast h1) h8 h32 hw bound

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1
