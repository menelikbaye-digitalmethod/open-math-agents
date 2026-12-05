import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1

/-!
A projective chart with horizon coordinate `k` multiplies a gain on an edge
`(i,j)` by `(k-i)/(k-j)`. For a generic horizon, a repeated product of two
observed gains forces the other two edges to complete a balanced rectangle.
The proof compares quartics, recovers the endpoint labels from their roots,
and recovers the product of the original gains from their leading coefficients.

The two open estimates concern scalar products in the two projected edge
families for infinitely many horizons. The competing pair may come from
anywhere in the observed support and may depend on the horizon. Nonzero
rescaling to assemble the two weights uses the proof by @radmickey in
Left to Solve PR #50478. The finite chart argument is by @UlteriorAI.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1

open EuclideanGeometry Finset Polynomial
open scoped Classical

private lemma separating (S : Finset ℝ²) :
    ∃ u : ℝ, (S : Set ℝ²).InjOn (fun p : ℝ² => p 0 + u * p 1) := by
  let bad := (S ×ˢ S).image fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset bad
  refine ⟨u, ?_⟩
  intro p hp q hq he
  change p 0 + u * p 1 = q 0 + u * q 1 at he
  by_cases h : p 1 = q 1
  · have h₀ : p 0 = q 0 := by rw [h] at he; linarith
    ext i
    fin_cases i <;> assumption
  · exfalso
    apply hu
    refine mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    nlinarith only [he]

private lemma crossPairs {q a b c : ℝ × ℝ}
    (hb : b ≠ q) (hc : c ≠ q)
    (r₁ : q.1 = b.1 ∨ q.1 = c.1) (_r₂ : a.1 = b.1 ∨ a.1 = c.1)
    (r₃ : b.1 = q.1 ∨ b.1 = a.1) (r₄ : c.1 = q.1 ∨ c.1 = a.1)
    (c₁ : q.2 = b.2 ∨ q.2 = c.2) (c₂ : a.2 = b.2 ∨ a.2 = c.2)
    (c₃ : b.2 = q.2 ∨ b.2 = a.2) (c₄ : c.2 = q.2 ∨ c.2 = a.2) :
    (b = (q.1,a.2) ∧ c = (a.1,q.2)) ∨ (c = (q.1,a.2) ∧ b = (a.1,q.2)) := by
  grind [Prod.ext_iff]

/-- One finite exceptional set works simultaneously for every marked pair
of edges. At every other horizon, alternative scalar product representations
are exactly the balanced rectangles in the original weighted graph. -/
theorem generic_product_rectangles (E : Finset (ℝ × ℝ)) (G : ℝ × ℝ → ℝˣ)
    (sep : ∀ p ∈ E, ∀ r ∈ E, p.1 ≠ r.2) :
    let g (k : ℝ) (p : ℝ × ℝ) := (G p : ℝ) * (k-p.1) / (k-p.2)
    ∃ bad : Finset ℝ, ∀ k ∉ bad, ∀ q ∈ E, ∀ a ∈ E,
      (∃ b ∈ E, ∃ c ∈ E, b ≠ q ∧ c ≠ q ∧ g k q * g k a = g k b * g k c) ↔
      q.1 ≠ a.1 ∧ q.2 ≠ a.2 ∧ (q.1,a.2) ∈ E ∧ (a.1,q.2) ∈ E ∧
        G q * G a = G (q.1,a.2) * G (a.1,q.2) := by
  let chartGain (G : ℝ × ℝ → ℝˣ) (k : ℝ) (p : ℝ × ℝ) : ℝ :=
      (G p : ℝ) * (k-p.1) / (k-p.2)

  let repeatedProduct (E : Finset (ℝ × ℝ)) (G : ℝ × ℝ → ℝˣ) (k : ℝ) (q a : ℝ × ℝ) :=
      ∃ b ∈ E, ∃ c ∈ E, b ≠ q ∧ c ≠ q ∧
        chartGain G k q * chartGain G k a = chartGain G k b * chartGain G k c

  let balancedRectangle (E : Finset (ℝ × ℝ)) (G : ℝ × ℝ → ℝˣ) (q a : ℝ × ℝ) :=
      q.1 ≠ a.1 ∧ q.2 ≠ a.2 ∧ (q.1,a.2) ∈ E ∧ (a.1,q.2) ∈ E ∧
        G q * G a = G (q.1,a.2) * G (a.1,q.2)

  let quartic (G : ℝ × ℝ → ℝˣ) (q a b c : ℝ × ℝ) : ℝ[X] :=
    C ((G q : ℝ) * G a) * (X - C q.1) * (X - C a.1) * (X - C b.2) * (X - C c.2)

  have genericChart (D : Finset ℝ) (E : Finset (ℝ × ℝ))
      (hD : ∀ p ∈ E, p.2 ∈ D) (G : ℝ × ℝ → ℝˣ) :
      ∃ bad : Finset ℝ, ∀ k ∉ bad, ∀ q ∈ E, ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E,
        chartGain G k q * chartGain G k a = chartGain G k b * chartGain G k c →
        quartic G q a b c = quartic G b c q a := by
    let polys := ((E ×ˢ E) ×ˢ (E ×ˢ E)).image fun w =>
      quartic G w.1.1 w.1.2 w.2.1 w.2.2 - quartic G w.2.1 w.2.2 w.1.1 w.1.2
    refine ⟨D ∪ polys.biUnion (fun P => P.roots.toFinset), ?_⟩
    intro k hk
    have hkD : k ∉ D := fun h => hk (mem_union_left _ h)
    intro q hq a ha b hb c hc collision
    let P := quartic G q a b c - quartic G b c q a
    have hP : P ∈ polys := mem_image.mpr ⟨((q,a),(b,c)), by simp [hq,ha,hb,hc], rfl⟩
    have nz (p) (hp : p ∈ E) : k - p.2 ≠ 0 := sub_ne_zero.mpr (fun e => hkD (e ▸ hD p hp))
    simp only [chartGain, div_mul_div_comm] at collision
    have cross := (div_eq_div_iff (mul_ne_zero (nz q hq) (nz a ha))
      (mul_ne_zero (nz b hb) (nz c hc))).mp collision
    have zero : P.eval k = 0 := by
      simp only [P, quartic, eval_sub, eval_mul, eval_C, eval_X]
      linear_combination cross
    by_contra hn
    have member := (Polynomial.mem_roots (sub_ne_zero.mpr hn)).mpr zero
    exact hk (mem_union_right _ (mem_biUnion.mpr ⟨P,hP,Multiset.mem_toFinset.mpr member⟩))

  have rowHit {G : ℝ × ℝ → ℝˣ} {q a b c : ℝ × ℝ}
      (h : quartic G q a b c = quartic G b c q a) {v : ℝ}
      (hv : v = q.1 ∨ v = a.1) (nq : v ≠ q.2) (na : v ≠ a.2) :
      v = b.1 ∨ v = c.1 := by
    have z : (quartic G q a b c).eval v = 0 := by
      rcases hv with h' | h' <;> simp [quartic,h']
    rw [h] at z
    simpa [quartic,mul_eq_zero,sub_eq_zero,nq,na] using z

  have colHit {G : ℝ × ℝ → ℝˣ} {q a b c : ℝ × ℝ}
      (h : quartic G q a b c = quartic G b c q a) {v : ℝ}
      (hv : v = q.2 ∨ v = a.2) (nq : v ≠ q.1) (na : v ≠ a.1) :
      v = b.2 ∨ v = c.2 := by
    have z : (quartic G b c q a).eval v = 0 := by
      rcases hv with h' | h' <;> simp [quartic,h']
    rw [← h] at z
    simpa [quartic,mul_eq_zero,sub_eq_zero,nq,na] using z

  have balanced {G : ℝ × ℝ → ℝˣ} {E : Finset (ℝ × ℝ)}
      (sep : ∀ p ∈ E, ∀ r ∈ E, p.1 ≠ r.2) {q a b c : ℝ × ℝ}
      (hq : q ∈ E) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (nb : b ≠ q) (nc : c ≠ q)
      (h : quartic G q a b c = quartic G b c q a) :
      balancedRectangle E G q a := by
    have prod : G q * G a = G b * G c := by
      apply Units.ext
      simpa [quartic, leadingCoeff_mul, (monic_X_sub_C _).leadingCoeff] using
        congrArg Polynomial.leadingCoeff h
    rcases crossPairs nb nc
      (rowHit h (.inl rfl) (sep _ hq _ hq) (sep _ hq _ ha))
      (rowHit h (.inr rfl) (sep _ ha _ hq) (sep _ ha _ ha))
      (rowHit h.symm (.inl rfl) (sep _ hb _ hb) (sep _ hb _ hc))
      (rowHit h.symm (.inr rfl) (sep _ hc _ hb) (sep _ hc _ hc))
      (colHit h (.inl rfl) (sep _ hq _ hq).symm (sep _ ha _ hq).symm)
      (colHit h (.inr rfl) (sep _ hq _ ha).symm (sep _ ha _ ha).symm)
      (colHit h.symm (.inl rfl) (sep _ hb _ hb).symm (sep _ hc _ hb).symm)
      (colHit h.symm (.inr rfl) (sep _ hb _ hc).symm (sep _ hc _ hc).symm)
      with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨fun hr => nc (Prod.ext hr.symm rfl), fun hv => nb (Prod.ext rfl hv.symm),
        hb, hc, prod⟩
    · exact ⟨fun hr => nb (Prod.ext hr.symm rfl), fun hv => nc (Prod.ext rfl hv.symm),
        hc, hb, by simpa only [mul_comm (G (a.1,q.2))] using prod⟩

  change ∃ bad : Finset ℝ, ∀ k ∉ bad, ∀ q ∈ E, ∀ a ∈ E,
    repeatedProduct E G k q a ↔ balancedRectangle E G q a
  obtain ⟨bad,charts⟩ := genericChart (E.image Prod.snd) E
    (fun p hp => mem_image_of_mem _ hp) G
  refine ⟨bad, ?_⟩
  intro k hk q hq a ha
  constructor
  · rintro ⟨b,hb,c,hc,nb,nc,coll⟩
    exact balanced sep hq ha hb hc nb nc (charts k hk _ hq _ ha _ hb _ hc coll)
  · rintro ⟨hr,hv,hb,hc,prod⟩
    refine ⟨(q.1,a.2),hb,(a.1,q.2),hc,fun e => hv (congrArg Prod.snd e).symm,
      fun e => hr (congrArg Prod.fst e).symm,?_⟩
    have realProd := congrArg (fun x : ℝˣ => (x : ℝ)) prod
    simp only [Units.val_mul] at realProd
    simp only [chartGain,div_eq_mul_inv]
    calc
      _ = ((G q : ℝ) * G a) * ((k-q.1)*(k-a.1)*(k-q.2)⁻¹*(k-a.2)⁻¹) := by ring
      _ = _ := by rw [realProd]; ring

private lemma extract {α : Type*} (T : Finset α) (p : α → ℝ × ℝ)
    (D : Finset ℝ) (G : ℝ × ℝ → ℝˣ) (mass : ℝ)
    (sep : ∀ e ∈ T, ∀ f ∈ T, (p e).1 ≠ (p f).2)
    (counts :
      let g (k : ℝ) (v : ℝ × ℝ) := (G v : ℝ) * (k-v.1) / (k-v.2)
      let E := T.image p
      Set.Infinite {k : ℝ | k ∉ D ∧ ∃ a ∈ E, mass ≤ ((T.filter fun e =>
        ∃ b ∈ E, ∃ c ∈ E, b ≠ p e ∧ c ≠ p e ∧
          g k (p e) * g k a = g k b * g k c).card : ℝ)}) :
    ∃ U ⊆ T, mass ≤ U.card ∧ ∃ A B : ℝ → ℝˣ,
      ∀ e ∈ U, G (p e) * B (p e).2 = A (p e).1 := by
  let E := T.image p
  have sep' (q) (hq : q ∈ E) (a) (ha : a ∈ E) : q.1 ≠ a.2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact sep i hi j hj
  obtain ⟨bad,charts⟩ := generic_product_rectangles E G sep'
  obtain ⟨k,⟨_,a,ha,large⟩,hk⟩ := counts.exists_notMem_finset bad
  have fixed := charts k hk
  refine ⟨_, filter_subset .., large, fun x => G (x,a.2) / G a,
    fun y => (G (a.1,y))⁻¹, ?_⟩
  intro e he
  obtain ⟨he,coll⟩ := mem_filter.mp he
  have hq : p e ∈ E := mem_image_of_mem _ he
  have rect := ((fixed _ hq _ ha).mp coll).2.2.2.2
  rw [← div_eq_mul_inv]
  exact div_eq_div_iff_mul_eq_mul.mpr rect

private lemma fromTest {S : Finset ℝ²} (d : ℝ² → ℝ) (hd : (S : Set ℝ²).InjOn d)
    (T : Finset (S × S × S)) (j : S × S × S → S) (value : ℝ → ℝ) (mass : ℝ)
    (sep : ∀ e ∈ T, ∀ f ∈ T, (e.1 : ℝ²) ≠ (j f : ℝ²))
    (test :
      let p (e : S × S × S) := (d e.1, d (j e))
      let E := T.image p
      ∃ G : ℝ × ℝ → ℝˣ,
        (∀ e ∈ T, ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (G (p e) : ℝ) = value t) ∧
        let g (k : ℝ) (v : ℝ × ℝ) := (G v : ℝ) * (k-v.1) / (k-v.2)
        Set.Infinite {k : ℝ | k ∉ S.image d ∧ ∃ a ∈ E, mass ≤ ((T.filter fun e =>
          ∃ b ∈ E, ∃ c ∈ E, b ≠ p e ∧ c ≠ p e ∧
            g k (p e) * g k a = g k b * g k c).card : ℝ)}) :
    ∃ U ⊆ T, mass ≤ U.card ∧ ∃ A B : ℝ² → ℝˣ, ∀ e ∈ U, ∀ t : ℝ,
      (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
      value t * (B (j e) : ℝ) = A e.1 := by
  let p (e : S × S × S) := (d e.1, d (j e))
  obtain ⟨G,agrees,counts⟩ := test
  obtain ⟨U,sub,large,A,B,fit⟩ := extract T p (S.image d) G mass
    (fun e he f hf eq => sep e he f hf (hd e.1.property (j f).property eq)) counts
  refine ⟨U,sub,large,fun x => A (d x),fun z => B (d z),?_⟩
  intro e he t aff
  have eq := congrArg (fun z : ℝˣ => (z : ℝ)) (fit e he)
  simp only [Units.val_mul] at eq
  rw [agrees e (sub he) t aff] at eq
  exact eq

/-- Glue two independently factored gains on disjoint vertex classes.
A common nonzero rescaling avoids all finitely many forbidden center weights. -/
lemma glue (S X Y Z : Finset ℝ²) (hXS : X ⊆ S)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (A B C D : ℝ² → ℝˣ) :
    ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ t : ℝ,
        (1-t) * (C z : ℝ) = A x → t / (1-t) * (D y : ℝ) = B x →
        (h z : ℝ) = (1-(s x : ℝ)) * (h x : ℝ) + (s x : ℝ) * (h y : ℝ) ∧
          t * (h z : ℝ) = (s x : ℝ) * (h y : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    (insert (0 : ℝ) (S.image fun x => (A x : ℝ) * (B x : ℝ)))
  have hk0 : k ≠ 0 := fun e => hk (by simp [e])
  let s (x : ℝ²) : ℝˣ := (A x * B x) / Units.mk0 k hk0
  have hs (x) (hx : x ∈ S) : (s x : ℝ) ≠ 1 := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    intro heq
    have he : (A x : ℝ) * (B x : ℝ) = k := (div_eq_one_iff_eq hk0).mp heq
    exact hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, he⟩))
  let h (x : ℝ²) : ℝˣ := if hx : x ∈ X then
      A x / Units.mk0 (1 - (s x : ℝ)) (sub_ne_zero.mpr (hs x (hXS hx)).symm)
    else if x ∈ Y then Units.mk0 k hk0 / D x else C x
  refine ⟨h, s, fun x hx he => hs x hx (by rw [he]; rfl), ?_⟩
  intro x hx y hy z hz t hc hd
  have hyx : y ∉ X := fun hy' => Finset.disjoint_left.mp hXY hy' hy
  have hzx : z ∉ X := fun hz' => Finset.disjoint_left.mp hXZ hz' hz
  have hzy : z ∉ Y := fun hz' => Finset.disjoint_left.mp hYZ hz' hz
  have ht : 1-t ≠ 0 := by
    intro he
    exact (A x).ne_zero (by rw [he, zero_mul] at hc; exact hc.symm)
  have hd' : t * (D y : ℝ) = (B x : ℝ) * (1-t) := by
    field_simp [ht] at hd
    linarith
  have hprod : t * (C z : ℝ) * (D y : ℝ) = (A x : ℝ) * (B x : ℝ) := by
    calc
      _ = (t * (D y : ℝ)) * (C z : ℝ) := by ring
      _ = (A x : ℝ) * (B x : ℝ) := by rw [hd', ← hc]; ring
  have hsecond : t * (C z : ℝ) = (s x : ℝ) * (k / (D y : ℝ)) := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    calc
      t * (C z : ℝ) = ((A x : ℝ) * (B x : ℝ)) / (D y : ℝ) :=
        (eq_div_iff (D y).ne_zero).mpr hprod
      _ = _ := by field_simp [hk0, (D y).ne_zero]
  have hfirst : (1 - (s x : ℝ)) * ((A x : ℝ) / (1 - (s x : ℝ))) = A x := by
    field_simp [sub_ne_zero.mpr (hs x (hXS hx)).symm]
  simp only [h, dif_pos hx, dif_neg hyx, dif_neg hzx, if_pos hy, if_neg hzy,
    Units.val_div_eq_div_val, Units.val_mk0]
  exact ⟨by rw [hfirst, ← hsecond, ← hc]; ring, hsecond⟩

/-- Positive density of alternative product representations for the first-to-third gain. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ X Y Z : Finset ℝ², X ⊆ S ∧ Y ⊆ S ∧ Z ⊆ S ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ)^2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ X ∧ (e.2.1 : ℝ²) ∈ Y ∧ (e.2.2 : ℝ²) ∈ Z ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      ∀ u : ℝ, let d (x : ℝ²) := x 0 + u*x 1
      (S : Set ℝ²).InjOn d →
      let p (e : S × S × S) := (d e.1, d e.2.2)
      let E := T.image p
      ∃ G : ℝ × ℝ → ℝˣ,
        (∀ e ∈ T, ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (G (p e) : ℝ) = 1-t) ∧
        let g (k : ℝ) (v : ℝ × ℝ) := (G v : ℝ) * (k-v.1) / (k-v.2)
        Set.Infinite {k : ℝ | k ∉ S.image d ∧ ∃ a ∈ E, δ * (S.card : ℝ)^2 ≤
          ((T.filter fun e => ∃ b ∈ E, ∃ c ∈ E, b ≠ p e ∧ c ≠ p e ∧
            g k (p e) * g k a = g k b * g k c).card : ℝ)}

/-- Positive density of alternative product representations for the first-to-second gain. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ X Y Z : Finset ℝ², X ⊆ S ∧ Y ⊆ S ∧ Z ⊆ S ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ)^2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ X ∧ (e.2.1 : ℝ²) ∈ Y ∧ (e.2.2 : ℝ²) ∈ Z ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      ∀ u : ℝ, let d (x : ℝ²) := x 0 + u*x 1
      (S : Set ℝ²).InjOn d →
      let p (e : S × S × S) := (d e.1, d e.2.1)
      let E := T.image p
      ∃ G : ℝ × ℝ → ℝˣ,
        (∀ e ∈ T, ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (G (p e) : ℝ) = (1-t)/t) ∧
        let g (k : ℝ) (v : ℝ × ℝ) := (G v : ℝ) * (k-v.1) / (k-v.2)
        Set.Infinite {k : ℝ | k ∉ S.image d ∧ ∃ a ∈ E, δ * (S.card : ℝ)^2 ≤
          ((T.filter fun e => ∃ b ∈ E, ∃ c ∈ E, b ≠ p e ∧ c ≠ p e ∧
            g k (p e) * g k a = g k b * g k c).card : ℝ)}

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro first second ρ hρ
  obtain ⟨δ,hδ,N₁,one⟩ := first ρ hρ
  obtain ⟨η,hη,N₂,two⟩ := second δ hδ
  refine ⟨η,hη,max N₁ N₂,?_⟩
  intro S hN no5 ordinary X Y Z parts T dense inj observed _cap _energy _packing
  obtain ⟨u,hu⟩ := separating S
  let d (p : ℝ²) := p 0 + u * p 1
  have sepZ (e) (he : e ∈ T) (f) (hf : f ∈ T) : (e.1 : ℝ²) ≠ (f.2.2 : ℝ²) := by
    intro eq
    exact Finset.disjoint_left.mp parts.2.2.2.2.1 (observed e he).1
      (eq.symm ▸ (observed f hf).2.2.1)
  obtain ⟨V,hVT,hV,A,C₀,hAC⟩ := fromTest d hu T (fun e => e.2.2) (fun t => 1-t) _ sepZ
    (one S ((le_max_left ..).trans hN) no5 ordinary X Y Z parts T dense inj observed u hu)
  have obsV := fun e (he : e ∈ V) => observed e (hVT he)
  have sepY (e) (he : e ∈ V) (f) (hf : f ∈ V) : (e.1 : ℝ²) ≠ (f.2.1 : ℝ²) := by
    intro eq
    exact Finset.disjoint_left.mp parts.2.2.2.1 (obsV e he).1 (eq.symm ▸ (obsV f hf).2.1)
  obtain ⟨U,hUV,hU,B,D,hBD⟩ := fromTest d hu V (fun e => e.2.1) (fun t => (1-t)/t) _ sepY
    (two S ((le_max_right ..).trans hN) no5 ordinary X Y Z parts V hV
      (inj.mono (Finset.coe_subset.mpr hVT)) obsV u hu)
  obtain ⟨h,s,hs,combine⟩ := glue S X Y Z parts.1 parts.2.2.2.1 parts.2.2.2.2.1
    parts.2.2.2.2.2 A (fun x => (B x)⁻¹) C₀ (fun y => (D y)⁻¹)
  refine ⟨U,hUV.trans hVT,hU,h,s,hs,?_⟩
  intro e he t ht
  have tm := obsV e (hUV he)
  apply combine _ tm.1 _ tm.2.1 _ tm.2.2.1 t
  · exact hAC e (hUV he) t ht
  · have eq : (1-t)/t * (D e.2.1 : ℝ) = B e.1 := hBD e he t ht
    have inv := congrArg (fun z : ℝ => z⁻¹) eq
    simpa [mul_comm] using inv

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R1_H2_R1
