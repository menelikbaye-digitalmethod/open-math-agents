import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2
import Mathlib

/-! The cubic alternative in Green and Tao, On sets defining few ordinary lines,
Theorem 1.5 and Section 8. A tangent through a given finite point has at most
six contacts. At most four contacts have a prescribed third intersection.
These bounds persist across a finite projective chart, including ideal points.
The outstanding steps are the structure trichotomy and the cyclic-polygon
endgame. -/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1

open EuclideanGeometry Finset Polynomial
open scoped Classical

lemma root_bound (S : Finset ℝ) (f : ℝ[X]) {d : ℕ} (hd : 0 < d) (hf : f.natDegree = d)
    (hz : ∀ x ∈ S, f.eval x = 0) : S.card ≤ d := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf; omega
  rw [← hf]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hn).mpr (hz x hx)

lemma linear_contact (A B u v x y : ℝ) (curve : y^2 = x^3+A*x+B)
    (tangent : 2*y*(v-y) = (3*x^2+A)*(u-x)) :
    2*v*y = -x^3+3*u*x^2+A*x+A*u+2*B := by
  nlinarith only [curve,tangent]

lemma two_ordinates (A B : ℝ) (T : Finset (ℝ × ℝ))
    (hc : ∀ z ∈ T, z.2^2 = z.1^3+A*z.1+B) : T.card ≤ 2*(T.image Prod.fst).card := by
  classical
  let tag := fun z : ℝ × ℝ ↦ (z.1, decide (0 ≤ z.2))
  have inj : Set.InjOn tag (T : Set (ℝ × ℝ)) := by
    intro z hz s hs he
    have hx : z.1 = s.1 := congrArg (fun w : ℝ × Bool ↦ w.1) he
    have hy : decide (0 ≤ z.2) = decide (0 ≤ s.2) := congrArg (fun w : ℝ × Bool ↦ w.2) he
    have same : z.2^2 = s.2^2 := by rw [hc z hz, hc s hs, hx]
    apply Prod.ext hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with h | h
    · exact h
    · by_cases hpos : 0 ≤ z.2
      · have hspos : 0 ≤ s.2 := by simpa [hpos] using hy.symm
        linarith
      · have hsneg : ¬0 ≤ s.2 := by simpa [hpos] using hy.symm
        linarith
  calc
    T.card ≤ ((T.image Prod.fst) ×ˢ (Finset.univ : Finset Bool)).card :=
      Finset.card_le_card_of_injOn tag (fun z hz ↦ Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩) inj
    _ = _ := by simp [Nat.mul_comm]

lemma six_contacts (A B u v : ℝ) (T : Finset (ℝ × ℝ))
    (hc : ∀ z ∈ T, z.2^2 = z.1^3+A*z.1+B)
    (ht : ∀ z ∈ T, 2*z.2*(v-z.2) = (3*z.1^2+A)*(u-z.1)) : T.card ≤ 6 := by
  classical
  let f : ℝ[X] := X^3-C (3*u)*X^2-C A*X-C (A*u+2*B)
  have df : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have ev (z : ℝ × ℝ) (hz : z ∈ T) : f.eval z.1 = -(2*v*z.2) := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linarith only [linear_contact A B u v z.1 z.2 (hc z hz) (ht z hz)]
  by_cases hv : v = 0
  · have hx : (T.image Prod.fst).card ≤ 3 := root_bound _ f (by decide) df (by
      intro x h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      simpa only [hv, mul_zero, zero_mul, neg_zero] using ev z hz)
    linarith only [two_ordinates A B T hc, hx]
  · let g : ℝ[X] := f^2-C (4*v^2)*(X^3+C A*X+C B)
    have dg : g.natDegree = 6 := by dsimp [g, f]; compute_degree!
    have hx : (T.image Prod.fst).card ≤ 6 := root_bound _ g (by decide) dg (by
      intro x h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      simp only [g, eval_sub, eval_pow, eval_add, eval_X, eval_mul, eval_C, ev z hz]
      linear_combination 4*v^2 * hc z hz)
    have inj : Set.InjOn Prod.fst (T : Set (ℝ × ℝ)) := by
      intro z hz s hs he
      apply Prod.ext he
      apply mul_left_cancel₀ (a := 2*v) (by exact mul_ne_zero (by norm_num) hv)
      have h := (ev z hz).symm.trans ((congrArg f.eval he).trans (ev s hs))
      exact neg_injective h
    rwa [Finset.card_image_of_injOn inj] at hx

lemma coords_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The eligible ordinary tangent secants after a finite perturbation. -/
lemma tangent_witnesses (curve : ℝ² → Prop) (third : ℝ² → ℝ²)
    (only_two : ∀ {p z}, curve p → p 1 ≠ 0 → curve z →
      z ∈ line[ℝ,p,third p] → z=p ∨ z=third p)
    (six_lines_through : ∀ (U : Finset ℝ²) (z : ℝ²), (∀ p ∈ U, curve p) →
      (∀ p ∈ U, p 1 ≠ 0) → (∀ p ∈ U, z ∈ line[ℝ,p,third p]) → U.card ≤ 6)
    (vertical_bound : ∀ U : Finset ℝ², (∀ p ∈ U, curve p) → (∀ p ∈ U, p 1=0) → U.card ≤ 3)
    (flex_bound : ∀ U : Finset ℝ², (∀ p ∈ U, curve p) → (∀ p ∈ U, p 1 ≠ 0) →
      (∀ p ∈ U, third p = p) → U.card ≤ 8)
    (four_partners : ∀ (U : Finset ℝ²) (w : ℝ²), curve w → (∀ p ∈ U, curve p) →
      (∀ p ∈ U, p 1 ≠ 0) → (∀ p ∈ U, third p = w) → U.card ≤ 4)
    (T P : Finset ℝ²) (hc : ∀ p ∈ T, curve p) (closed : ∀ p ∈ T, p 1 ≠ 0 → third p ∈ T) :
    ∃ W : Finset ℝ², (∀ p ∈ W, p ∈ P ∧ p ∈ T ∧ p 1 ≠ 0 ∧ third p ∈ P ∧
      p ≠ third p ∧ ∀ z ∈ P, z ∈ line[ℝ,p,third p] → z=p ∨ z=third p) ∧
      P.card ≤ W.card + 4*(T \ P).card + 7*(P \ T).card + 11 := by
  classical
  let S := P ∩ T
  let Z := P \ T
  let D := T \ P
  let V := S.filter fun p ↦ p 1 = 0
  let F := S.filter fun p ↦ p 1 ≠ 0 ∧ third p = p
  let G := S.filter fun p ↦ p 1 ≠ 0 ∧ third p ∈ S ∧ p ≠ third p
  let loss := fun w : ℝ² ↦ S.filter fun p ↦ p 1 ≠ 0 ∧ third p = w
  let L := D.biUnion loss
  have cs (p : ℝ²) (h : p ∈ S) := hc p (mem_inter.mp h).2
  have nv : V.card ≤ 3 := vertical_bound V
    (fun p h ↦ cs p (mem_filter.mp h).1) (fun _ h ↦ (mem_filter.mp h).2)
  have nf : F.card ≤ 8 := flex_bound F
    (fun p h ↦ cs p (mem_filter.mp h).1) (fun _ h ↦ (mem_filter.mp h).2.1)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have nl : L.card ≤ 4*D.card := calc
    L.card ≤ ∑ w ∈ D, (loss w).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, 4 := sum_le_sum fun w hw ↦ four_partners _ w (hc w (mem_sdiff.mp hw).1)
      (fun p h ↦ cs p (mem_filter.mp h).1) (fun _ h ↦ (mem_filter.mp h).2.1)
      (fun _ h ↦ (mem_filter.mp h).2.2)
    _ = _ := by simp [Nat.mul_comm]
  have union_eq : S ∪ Z = P := by ext p; simp [S,Z]; tauto
  let bad := fun z : ℝ² ↦ G.filter fun p ↦ z ∈ line[ℝ,p,third p]
  let E := Z.biUnion bad
  have ne : E.card ≤ 6*Z.card := calc
    E.card ≤ ∑ z ∈ Z, (bad z).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Z, 6 := sum_le_sum fun z _ ↦ six_lines_through _ z
      (fun p h ↦ cs p (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).2.1) (fun _ h ↦ (mem_filter.mp h).2)
    _ = _ := by simp [Nat.mul_comm]
  refine ⟨G \ E, ?_, ?_⟩
  · intro p h
    obtain ⟨hg,he⟩ := mem_sdiff.mp h
    obtain ⟨hps,hy,hqs,hpq⟩ := mem_filter.mp hg
    refine ⟨(mem_inter.mp hps).1,(mem_inter.mp hps).2,hy,(mem_inter.mp hqs).1,hpq,?_⟩
    intro z hz hline
    by_cases zt : z ∈ T
    · exact only_two (cs p hps) hy (hc z zt) hline
    · exact (he (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨hz,zt⟩,mem_filter.mpr ⟨hg,hline⟩⟩)).elim
  have good := card_le_card_sdiff_add_card (s := G) (t := E)
  have cover : S ⊆ ((G ∪ V) ∪ F) ∪ L := by
    intro p h
    by_cases y : p 1 = 0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,y⟩)))
    by_cases eq : third p = p
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,y,eq⟩))
    have t := closed p (mem_inter.mp h).2 y
    by_cases q : third p ∈ P
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨h,y,mem_inter.mpr ⟨q,t⟩,Ne.symm eq⟩)))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨third p,mem_sdiff.mpr ⟨t,q⟩,
        mem_filter.mpr ⟨h,y,rfl⟩⟩)
  have nS := card_le_card cover
  have nP : P.card ≤ S.card + Z.card := union_eq ▸ card_union_le S Z
  change P.card ≤ (G \ E).card + 4*D.card + 7*Z.card + 11
  have gu := card_union_le G V
  have fu := card_union_le (G ∪ V) F
  have lu := card_union_le ((G ∪ V) ∪ F) L
  omega

/-- Pull the surviving tangent secants back through a finite projective chart.
An omitted point represents one direction of nonvertical secants in the chart. -/
lemma chart_from_witnesses (T P F W : Finset ℝ²) (e : ℝ² → ℝ²) (dir slope : ℝ² → ℝ)
    (third : ℝ² → ℝ²)
    (hW : ∀ p ∈ W, p ∈ F.image e ∧ p ∈ T ∧ p 1 ≠ 0 ∧ third p ∈ F.image e ∧
      p ≠ third p ∧ ∀ z ∈ F.image e, z ∈ line[ℝ,p,third p] → z=p ∨ z=third p)
    (hcount : (F.image e).card ≤ W.card + 4*(T \ F.image e).card + 7*(F.image e \ T).card + 11)
    (eight_slopes : ∀ (U : Finset ℝ²) (m : ℝ), (∀ p ∈ U, p ∈ T) → (∀ p ∈ U, p 1 ≠ 0) →
      (∀ p ∈ U, slope p=m) → U.card ≤ 8)
    (partner_y : ∀ p : ℝ², third p 1 = p 1+slope p*(third p 0-p 0))
    (contact_line_injective : ∀ {p q : ℝ²}, p ∈ T → p 1 ≠ 0 → q ∈ T → q 1 ≠ 0 →
      line[ℝ,p,third p]=line[ℝ,q,third q] → p=q)
    (sub : F ⊆ P) (inj : Set.InjOn e (F : Set ℝ²))
    (inc : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z ∈ F, z ∈ line[ℝ,a,b] → e z ∈ line[ℝ,e a,e b])
    (ideal : ∀ a ∈ F, ∀ b ∈ F, e b 0 ≠ e a 0 → ∀ z ∈ P \ F, z ∈ line[ℝ,a,b] →
      e b 1-e a 1 = dir z*(e b 0-e a 0)) :
    P.card ≤ (ordinaryLines P).card + 4*(T \ F.image e).card + 7*(F.image e \ T).card +
      9*(P \ F).card + 11 := by
  classical
  let Q := F.image e
  let I := P \ F
  let bad := fun z : ℝ² ↦ W.filter fun p ↦ slope p = dir z
  let E := I.biUnion bad
  have ne : E.card ≤ 8*I.card := calc
    E.card ≤ ∑ z ∈ I, (bad z).card := card_biUnion_le
    _ ≤ ∑ _ ∈ I, 8 := sum_le_sum fun z _ ↦ eight_slopes _ (dir z)
      (fun p h ↦ (hW p (mem_filter.mp h).1).2.1)
      (fun p h ↦ (hW p (mem_filter.mp h).1).2.2.1) (fun _ h ↦ (mem_filter.mp h).2)
    _ = _ := by simp [Nat.mul_comm]
  have pre (p : ℝ²) (h : p ∈ Q) : ∃ a ∈ F, e a = p := mem_image.mp h
  let pick := fun p ↦ if h : p ∈ Q then (pre p h).choose else (0 : ℝ²)
  have chosen (p : ℝ²) (h : p ∈ Q) : pick p ∈ F ∧ e (pick p) = p := by
    simpa only [pick, dif_pos h] using (pre p h).choose_spec
  let L := fun p ↦ line[ℝ,pick p,pick (third p)]
  have record (p : ℝ²) (h : p ∈ W) :
      pick p ∈ F ∧ pick (third p) ∈ F ∧ e (pick p) = p ∧
      e (pick (third p)) = third p ∧ pick p ≠ pick (third p) := by
    obtain ⟨h0,_,_,h1,hpq,_⟩ := hW p h
    obtain ⟨a,ea⟩ := chosen p h0
    obtain ⟨b,eb⟩ := chosen _ h1
    exact ⟨a,b,ea,eb,fun he ↦ hpq (ea.symm.trans ((congrArg e he).trans eb))⟩
  have mapped (p : ℝ²) (hp : p ∈ W) (z : ℝ²) (hz : z ∈ F) (hl : z ∈ L p) :
      e z ∈ line[ℝ,p,third p] := by
    obtain ⟨a,b,ea,eb,ab⟩ := record p hp
    simpa only [ea,eb] using inc _ a _ b ab z hz hl
  have ord (p : ℝ²) (hp : p ∈ W \ E) : L p ∈ ordinaryLines P := by
    obtain ⟨h,he⟩ := mem_sdiff.mp hp
    obtain ⟨a,b,ea,eb,ab⟩ := record p h
    obtain ⟨_,_,_,_,hpq,only⟩ := hW p h
    apply mem_ordinaryLines.mpr
    refine ⟨⟨pick p,sub a,pick (third p),sub b,ab,rfl⟩,?_⟩
    have hits : P.filter (· ∈ L p) = {pick p,pick (third p)} := by
      ext w
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hw,hl⟩
        by_cases hf : w ∈ F
        · rcases only (e w) (mem_image_of_mem e hf) (mapped p h w hf hl) with eq | eq
          · exact Or.inl (inj hf a (eq.trans ea.symm))
          · exact Or.inr (inj hf b (eq.trans eb.symm))
        · have hx : third p 0 ≠ p 0 := by
            intro eq
            apply hpq
            apply coords_ext eq.symm
            rw [partner_y,eq]
            ring
          have dx : e (pick (third p)) 0 ≠ e (pick p) 0 := by rwa [eb,ea]
          have d := ideal _ a _ b dx w (mem_sdiff.mpr ⟨hw,hf⟩) hl
          rw [ea,eb,partner_y] at d
          have m : slope p = dir w := by
            apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
            linarith only [d]
          exact (he (mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨hw,hf⟩,mem_filter.mpr ⟨h,m⟩⟩)).elim
      · rintro (rfl | rfl)
        · exact ⟨sub a,left_mem_affineSpan_pair ℝ _ _⟩
        · exact ⟨sub b,right_mem_affineSpan_pair ℝ _ _⟩
    rw [hits]
    simp [ab]
  have contained {p q : ℝ²} (hp : p ∈ W) (hq : q ∈ W) (he : L p = L q) :
      line[ℝ,q,third q] ≤ line[ℝ,p,third p] := by
    obtain ⟨a,b,ea,eb,_⟩ := record q hq
    apply affineSpan_pair_le_of_mem_of_mem
    · rw [← ea]
      apply mapped p hp _ a
      rw [he]
      exact left_mem_affineSpan_pair ℝ _ _
    · rw [← eb]
      apply mapped p hp _ b
      rw [he]
      exact right_mem_affineSpan_pair ℝ _ _
  have count : (W \ E).card ≤ (ordinaryLines P).card := by
    apply card_le_card_of_injOn L ord
    intro p hp q hq he
    have pW := (mem_sdiff.mp hp).1
    have qW := (mem_sdiff.mp hq).1
    exact contact_line_injective (hW p pW).2.1 (hW p pW).2.2.1
      (hW q qW).2.1 (hW q qW).2.2.1
      (le_antisymm (contained qW pW he.symm) (contained pW qW he))
  change Q.card ≤ W.card + 4*(T \ Q).card + 7*(Q \ T).card + 11 at hcount
  have sz : Q.card = F.card := card_image_of_injOn inj
  have nP := card_sdiff_add_card_eq_card sub
  have survive := card_le_card_sdiff_add_card (s := W) (t := E)
  change P.card ≤ (ordinaryLines P).card + 4*(T \ Q).card + 7*(Q \ T).card + 9*I.card + 11
  change I.card + F.card = P.card at nP
  omega

/-- Uniform perturbation bound for a finite short Weierstrass model. A finite
missing model point invalidates at most four anchors through their third
intersections. An added chart point spoils at most six tangents, and an ideal
point spoils at most eight. The extra unit for each added or
omitted point accounts for its contribution to the size of the configuration. -/
lemma weierstrass_chart (A B : ℝ) (T P F : Finset ℝ²) (e : ℝ² → ℝ²) (dir : ℝ² → ℝ)
    (hc : ∀ p ∈ T, p 1^2 = p 0^3+A*p 0+B)
    (closed : ∀ p ∈ T, p 1 ≠ 0 →
      let m := (3*(p 0)^2+A)/(2*p 1)
      !₂[m^2-2*p 0,p 1+m*(m^2-3*p 0)] ∈ T)
    (sub : F ⊆ P) (inj : Set.InjOn e (F : Set ℝ²))
    (inc : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z ∈ F, z ∈ line[ℝ,a,b] → e z ∈ line[ℝ,e a,e b])
    (ideal : ∀ a ∈ F, ∀ b ∈ F, e b 0 ≠ e a 0 → ∀ z ∈ P \ F, z ∈ line[ℝ,a,b] →
      e b 1-e a 1 = dir z*(e b 0-e a 0)) :
    P.card ≤ (ordinaryLines P).card + 4*(T \ F.image e).card + 7*(F.image e \ T).card +
      9*(P \ F).card + 11 := by
  classical
  let onCurve (a b : ℝ) (p : ℝ²) : Prop := p 1^2 = p 0^3+a*p 0+b
  let slope (a : ℝ) (p : ℝ²) := (3*(p 0)^2+a)/(2*p 1)
  let partner (a : ℝ) (p : ℝ²) : ℝ² :=
    !₂[(slope a p)^2-2*p 0,p 1+slope a p*((slope a p)^2-3*p 0)]
  let coordinates (p : ℝ²) : ℝ × ℝ := (p 0,p 1)
  change ∀ p ∈ T, onCurve A B p at hc
  change ∀ p ∈ T, p 1 ≠ 0 → partner A p ∈ T at closed
  have partner_x (A : ℝ) (p : ℝ²) : partner A p 0 = (slope A p)^2-2*p 0 := by simp [partner]
  have partner_y (A : ℝ) (p : ℝ²) :
      partner A p 1 = p 1+slope A p*(partner A p 0-p 0) := by
    change p 1 + slope A p*((slope A p)^2-3*p 0) = p 1+slope A p*((slope A p)^2-2*p 0-p 0)
    ring
  have twice_ordinate_slope (A : ℝ) {p : ℝ²} (hp : p 1 ≠ 0) :
      2*p 1*slope A p = 3*(p 0)^2 + A := by
    unfold slope
    field_simp
  have on_contact_line {A : ℝ} {p z : ℝ²} (hz : z ∈ line[ℝ,p,partner A p]) :
      z 1 = p 1 + slope A p * (z 0-p 0) := by
    obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    change r * (partner A p 1 - p 1) + p 1 = p 1 + slope A p *
      (r * (partner A p 0 - p 0) + p 0 - p 0)
    rw [partner_y]
    ring
  have only_two {A B : ℝ} {p z : ℝ²} (hp : onCurve A B p) (hpy : p 1 ≠ 0)
      (hz : onCurve A B z) (hline : z ∈ line[ℝ,p,partner A p]) : z=p ∨ z=partner A p := by
    have hordinate := on_contact_line hline
    have hpc := hp
    have hzc := hz
    unfold onCurve at hpc hzc
    rw [hordinate] at hzc
    have hfactor : (z 0-p 0)^2 * (z 0-((slope A p)^2-2*p 0)) = 0 := by
      linear_combination hpc - hzc + (z 0-p 0)*twice_ordinate_slope A hpy
    rcases mul_eq_zero.mp hfactor with h | h
    · have hx : z 0 = p 0 := sub_eq_zero.mp ((sq_eq_zero_iff).mp h)
      exact Or.inl (coords_ext hx (by rw [hordinate,hx]; ring))
    · have hx : z 0 = partner A p 0 := (sub_eq_zero.mp h).trans (partner_x A p).symm
      exact Or.inr (coords_ext hx (by rw [hordinate,hx,partner_y]))
  have contact_line_injective {A B : ℝ} {p q : ℝ²}
      (hp : onCurve A B p) (hpy : p 1 ≠ 0) (hq : onCurve A B q) (hqy : q 1 ≠ 0)
      (h : line[ℝ,p,partner A p] = line[ℝ,q,partner A q]) : p = q := by
    by_contra hpq
    have qp : q ∈ line[ℝ,p,partner A p] := h ▸ left_mem_affineSpan_pair ℝ _ _
    have pq : p ∈ line[ℝ,q,partner A q] := h ▸ left_mem_affineSpan_pair ℝ p _
    have qpart := (only_two hp hpy hq qp).resolve_left (Ne.symm hpq)
    have ppart := (only_two hq hqy hp pq).resolve_left hpq
    have qy := on_contact_line qp
    have py := on_contact_line pq
    have hdiff : q 0-p 0 ≠ 0 := by
      intro hh
      have hx := sub_eq_zero.mp hh
      exact hpq (coords_ext hx (by rw [qy,hh]; ring)).symm
    have m : slope A p = slope A q := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (slope A p-slope A q)*(q 0-p 0)=0 by
        linear_combination -qy-py)).resolve_right hdiff
    have hq0 := (congrArg (fun r : ℝ² ↦ r 0) qpart).trans (partner_x A p)
    have hp0 := (congrArg (fun r : ℝ² ↦ r 0) ppart).trans (partner_x A q)
    rw [← m] at hp0
    apply hdiff
    linarith only [hp0,hq0]
  have coordinates_injective : Function.Injective coordinates :=
    fun _ _ h ↦ coords_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have six_lines_through (A B : ℝ) (T : Finset ℝ²) (z : ℝ²)
      (hc : ∀ p ∈ T, onCurve A B p) (hy : ∀ p ∈ T, p 1 ≠ 0)
      (ht : ∀ p ∈ T, z ∈ line[ℝ,p,partner A p]) : T.card ≤ 6 := by
    classical
    rw [← Finset.card_image_of_injective T coordinates_injective]
    apply six_contacts A B (z 0) (z 1)
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      exact hc p hp
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      change 2*p 1*(z 1-p 1) = (3*(p 0)^2+A)*(z 0-p 0)
      calc
        2*p 1*(z 1-p 1) = (2*p 1*slope A p)*(z 0-p 0) := by
          rw [on_contact_line (ht p hp)]; ring
        _ = _ := by rw [twice_ordinate_slope A (hy p hp)]
  have ordinate_bound (T : Finset ℝ²) {A B : ℝ} (hc : ∀ p ∈ T, onCurve A B p) :
      T.card ≤ 2*(T.image fun p ↦ p 0).card := by
    classical
    have h := two_ordinates A B (T.image coordinates) (by
      intro z hz; obtain ⟨p,hp,rfl⟩ := mem_image.mp hz; exact hc p hp)
    simpa only [card_image_of_injective T coordinates_injective, image_image, Function.comp_def, coordinates] using h
  have vertical_bound {A B : ℝ} (T : Finset ℝ²) (hc : ∀ p ∈ T, onCurve A B p)
      (hy : ∀ p ∈ T, p 1 = 0) : T.card ≤ 3 := by
    classical
    let f : ℝ[X] := X^3 + C A*X + C B
    have hf : f.natDegree = 3 := by dsimp [f]; compute_degree!
    have h := root_bound (T.image fun p ↦ p 0) f (by decide) hf (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have eq := hc p hp
      unfold onCurve at eq
      rw [hy p hp] at eq
      simpa [f] using eq.symm)
    have inj : Set.InjOn (fun p : ℝ² ↦ p 0) (T : Set ℝ²) :=
      fun p hp q hq he ↦ coords_ext he ((hy p hp).trans (hy q hq).symm)
    rwa [card_image_of_injOn inj] at h
  have duplication_equation {A B : ℝ} {p : ℝ²} (hc : onCurve A B p) (hy : p 1 ≠ 0) :
      (partner A p 0 + 2*p 0)*4*((p 0)^3+A*p 0+B) = (3*(p 0)^2 + A)^2 := by
    calc
      _ = (2*p 1*slope A p)^2 := by rw [partner_x, ← hc]; ring
      _ = _ := by rw [twice_ordinate_slope A hy]
  have flex_bound {A B : ℝ} (T : Finset ℝ²) (hc : ∀ p ∈ T, onCurve A B p)
      (hy : ∀ p ∈ T, p 1 ≠ 0) (hf : ∀ p ∈ T, partner A p = p) : T.card ≤ 8 := by
    classical
    let f : ℝ[X] := C 3*X^4 + C (6*A)*X^2 + C (12*B)*X - C (A^2)
    have df : f.natDegree = 4 := by dsimp [f]; compute_degree!
    have h := root_bound (T.image fun p ↦ p 0) f (by decide) df (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have eq := duplication_equation (hc p hp) (hy p hp)
      rw [hf p hp] at eq
      simp only [f, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination eq)
    linarith only [ordinate_bound T hc,h]
  have four_partners {A B : ℝ} (T : Finset ℝ²) (w : ℝ²) (hw : onCurve A B w)
      (hc : ∀ p ∈ T, onCurve A B p) (hy : ∀ p ∈ T, p 1 ≠ 0)
      (hp : ∀ p ∈ T, partner A p = w) : T.card ≤ 4 := by
    classical
    have eqn (p : ℝ²) (h : p ∈ T) := duplication_equation (hc p h) (hy p h)
    by_cases hz : w 1 = 0
    · have eb : B = -(w 0)^3-A*w 0 := by unfold onCurve at hw; rw [hz] at hw; linarith
      let f : ℝ[X] := X^2-C (2*w 0)*X-C (A+2*(w 0)^2)
      have d : f.natDegree = 2 := by dsimp [f]; compute_degree!
      have roots := root_bound (T.image fun p ↦ p 0) f (by decide) d (by
        intro x hx
        obtain ⟨p,h,rfl⟩ := mem_image.mp hx
        have eq := eqn p h
        rw [hp p h,eb] at eq
        simp only [f,eval_sub,eval_pow,eval_X,eval_mul,eval_C]
        apply sq_eq_zero_iff.mp
        linear_combination -eq)
      linarith only [ordinate_bound T hc,roots]
    · let f : ℝ[X] := X^4-C (4*w 0)*X^3-C (2*A)*X^2-C (8*B+4*w 0*A)*X+C (A^2-4*w 0*B)
      have d : f.natDegree = 4 := by dsimp [f]; compute_degree!
      have roots := root_bound (T.image fun p ↦ p 0) f (by decide) d (by
        intro x hx
        obtain ⟨p,h,rfl⟩ := mem_image.mp hx
        have eq := eqn p h
        rw [hp p h] at eq
        simp only [f,eval_sub,eval_add,eval_pow,eval_X,eval_mul,eval_C]
        linear_combination -eq)
      have lc (p : ℝ²) (h : p ∈ T) :
          2*w 1*p 1 = -(p 0)^3+3*w 0*(p 0)^2+A*p 0+A*w 0+2*B := by
        apply linear_contact A B _ _ _ _ (hc p h)
        have hline := partner_y A p
        rw [hp p h] at hline
        calc
          2*p 1*(w 1-p 1) = (2*p 1*slope A p)*(w 0-p 0) := by rw [hline]; ring
          _ = _ := by rw [twice_ordinate_slope A (hy p h)]
      have inj : Set.InjOn (fun p : ℝ² ↦ p 0) (T : Set ℝ²) := by
        intro p h q hq he
        change p 0 = q 0 at he
        apply coords_ext he
        apply mul_left_cancel₀ (a := 2*w 1) (mul_ne_zero (by norm_num) hz)
        rw [lc p h,lc q hq,he]
      rwa [card_image_of_injOn inj] at roots
  have eight_slopes {A B : ℝ} (T : Finset ℝ²) (m : ℝ) (hc : ∀ p ∈ T, onCurve A B p)
      (hy : ∀ p ∈ T, p 1 ≠ 0) (hm : ∀ p ∈ T, slope A p = m) : T.card ≤ 8 := by
    classical
    let f : ℝ[X] := (C 3*X^2+C A)^2-C (4*m^2)*(X^3+C A*X+C B)
    have df : f.natDegree = 4 := by dsimp [f]; compute_degree!
    have roots := root_bound (T.image fun p ↦ p 0) f (by decide) df (by
      intro x hx
      obtain ⟨p,h,rfl⟩ := mem_image.mp hx
      have eq := twice_ordinate_slope A (hy p h)
      rw [hm p h] at eq
      simp only [f,eval_sub,eval_add,eval_pow,eval_X,eval_mul,eval_C]
      rw [← eq, ← hc p h]
      ring)
    linarith only [ordinate_bound T hc,roots]
  obtain ⟨W,hW,hcount⟩ := tangent_witnesses (onCurve A B) (partner A)
    (fun hp hy hz hl ↦ only_two hp hy hz hl) (six_lines_through A B)
    (fun U ↦ vertical_bound U) (fun U ↦ flex_bound U) (fun U w ↦ four_partners U w)
    T (F.image e) hc closed
  exact chart_from_witnesses T P F W e dir (slope A) (partner A) hW hcount
    (fun U m hT ↦ eight_slopes U m (fun p h ↦ hc p (hT p h))) (partner_y A)
    (fun {p q} hp hy hq hqy ↦ contact_line_injective (hc p hp) hy (hc q hq) hqy)
    sub inj inc ideal

/-- The K=1 instance of the structure trichotomy. The polygon is represented
in homogeneous coordinates before applying an invertible real matrix. The
cubic case records only tangent closure and the incidence data of the chart,
which suffice even when some original or model points go to infinity. -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → ¬Collinear ℝ (s : Set ℝ²) →
    (ordinaryLines s).card ≤ s.card →
    (∃ a b : ℝ², s.card ≤ (s.filter (· ∈ line[ℝ,a,b])).card + K) ∨
    (∃ m : ℕ, 3 ≤ m ∧ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.det ≠ 0 ∧
      let t (j : ℕ) := Real.pi*j/m
      let J := Finset.range m
      let X := (J.image fun j ↦ ![Real.cos (2*t j),Real.sin (2*t j),1]) ∪
        (J.image fun j ↦ ![-Real.sin (t j),Real.cos (t j),0])
      let v := g.mulVec
      let inf := X.filter fun z ↦ v z 2=0
      let R := (X \ inf).image fun z ↦ !₂[v z 0/v z 2,v z 1/v z 2]
      (s \ R).card + (R \ s).card + inf.card ≤ K) ∨
    (∃ A B : ℝ, ∃ T F : Finset ℝ², ∃ e : ℝ² → ℝ², ∃ d : ℝ² → ℝ,
      F ⊆ s ∧ Set.InjOn e (F : Set ℝ²) ∧
      (∀ p ∈ T, p 1^2 = p 0^3+A*p 0+B) ∧
      (∀ p ∈ T, p 1 ≠ 0 →
        let m := (3*(p 0)^2+A)/(2*p 1)
        !₂[m^2-2*p 0,p 1+m*(m^2-3*p 0)] ∈ T) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z ∈ F, z ∈ line[ℝ,a,b] → e z ∈ line[ℝ,e a,e b]) ∧
      (∀ a ∈ F, ∀ b ∈ F, e b 0 ≠ e a 0 → ∀ z ∈ s \ F, z ∈ line[ℝ,a,b] →
        e b 1-e a 1 = d z*(e b 0-e a 0)) ∧
      (T \ F.image e).card + (F.image e \ T).card + (s \ F).card ≤ K)

/-- Near a cyclic polygon and its directions, suppose that every line has at
least two more points off it than on it. For fixed K the number of ordinary
lines is then within a constant of n from below. This is
the consequence of Green–Tao Proposition 8.2 needed for the structural step. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → ¬Collinear ℝ (s : Set ℝ²) →
    (∃ m : ℕ, 3 ≤ m ∧ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.det ≠ 0 ∧
      let t (j : ℕ) := Real.pi*j/m
      let J := Finset.range m
      let X := (J.image fun j ↦ ![Real.cos (2*t j),Real.sin (2*t j),1]) ∪
        (J.image fun j ↦ ![-Real.sin (t j),Real.cos (t j),0])
      let v := g.mulVec
      let inf := X.filter fun z ↦ v z 2=0
      let R := (X \ inf).image fun z ↦ !₂[v z 0/v z 2,v z 1/v z 2]
      (s \ R).card + (R \ s).card + inf.card ≤ K) →
    (∀ a b : ℝ², 2*(s.filter (· ∈ line[ℝ,a,b])).card + 1 < s.card) →
    s.card ≤ (ordinaryLines s).card + C

lemma off_line {s : Finset ℝ²} (hs : ¬Collinear ℝ (s : Set ℝ²)) (a b : ℝ²) :
    ∃ p ∈ s, p ∉ line[ℝ,a,b] := by
  by_contra! hall
  apply hs
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,fun p hp ↦ ?_⟩
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall p hp)
  exact ⟨r,by simpa only [AffineMap.lineMap_apply] using hr.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.H1 := by
  rintro ⟨K,N,structure_cases⟩ polygon_stability
  obtain ⟨C,M,polygon⟩ := polygon_stability K
  refine ⟨max (C+1) (9*K+12),max (max N M) (2*K),fun s hn hcol hgap ↦ ?_⟩
  have nN : N ≤ s.card := by omega
  have nM : M ≤ s.card := by omega
  have count : (ordinaryLines s).card ≤ s.card := by omega
  have majority : ∃ a b : ℝ², s.card ≤ 2*(s.filter (· ∈ line[ℝ,a,b])).card + 1 := by
    rcases structure_cases s nN hcol count with ⟨a,b,hl⟩ | hpoly | hcubic
    · exact ⟨a,b,by omega⟩
    · by_contra! h
      have := polygon s nM hcol hpoly h
      omega
    · obtain ⟨A,B,T,F,e,d,sub,inj,curve,closed,inc,ideal,budget⟩ := hcubic
      have bound := weierstrass_chart A B T s F e d curve closed sub inj inc ideal
      omega
  obtain ⟨a,b,h⟩ := majority
  obtain ⟨p,hp,off⟩ := off_line hcol a b
  exact ⟨a,b,p,hp,off,h⟩


end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1
