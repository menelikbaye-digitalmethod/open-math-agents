import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1

/-!
# Single-color curve capture at shared and isolated anchor secants

The four-color conclusion is equivalent to two geometric estimates on individual
high-degree color classes. In each, seek one nonlinear irreducible curve containing
a positive fraction of the selected points. The first class uses secants carrying
two original points. An isolated point uses two private anchor pairs in the second.

The four-point pencil bound and the linear-factor zero-set bound are reused from
the merged ancestors. The supplied four-color configuration is from #45473, and
the ambient incidence premises are those of #60997 (credit: @weed1231).
-/
-- uses note #346458
-- uses note #351660

namespace FourColourCapture
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private theorem cover {V V0 V1 V2 V3 : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (sub : V0⊆V ∧ V1⊆V ∧ V2⊆V ∧ V3⊆V)
    (dis : Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3)
    (four : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (one : (V0.filter (fun p => p∈L)).card=1 ∧ (V1.filter (fun p => p∈L)).card=1 ∧
      (V2.filter (fun p => p∈L)).card=1 ∧ (V3.filter (fun p => p∈L)).card=1)
    {p : ℝ²} (pv : p∈V) (pl : p∈L) : p∈V0 ∨ p∈V1 ∨ p∈V2 ∨ p∈V3 := by
  let f (S : Finset ℝ²) := S.filter (fun x => x∈L)
  have mono {x y : Finset ℝ²} (h : x⊆y) : f x ⊆ f y := filter_subset_filter _ h
  have dj {x y : Finset ℝ²} (h : Disjoint x y) : Disjoint (f x) (f y) :=
    h.mono (filter_subset _ _) (filter_subset _ _)
  have last : Disjoint (f V0 ∪ f V1 ∪ f V2) (f V3) := by
    simp only [disjoint_union_left]
    exact ⟨⟨dj dis.2.2.1,dj dis.2.2.2.2.1⟩,dj dis.2.2.2.2.2⟩
  have mid : Disjoint (f V0 ∪ f V1) (f V2) :=
    disjoint_union_left.mpr ⟨dj dis.2.1,dj dis.2.2.2.1⟩
  have num : (f V0 ∪ f V1 ∪ f V2 ∪ f V3).card=4 := by
    rw [card_union_of_disjoint last,card_union_of_disjoint mid,card_union_of_disjoint (dj dis.1)]
    rw [show (f V0).card=1 from one.1,show (f V1).card=1 from one.2.1,
      show (f V2).card=1 from one.2.2.1,show (f V3).card=1 from one.2.2.2]
  have tot : (f V).card=4 := by
    have h4 := four.2
    simpa [f,←Set.ncard_coe_finset,coe_filter,Set.inter_def,and_comm] using h4
  have s : f V0 ∪ f V1 ∪ f V2 ∪ f V3 ⊆ f V :=
    union_subset (union_subset (union_subset (mono sub.1) (mono sub.2.1)) (mono sub.2.2.1))
      (mono sub.2.2.2)
  have eq := eq_of_subset_of_card_le s (by omega)
  have h : p∈f V := mem_filter.mpr ⟨pv,pl⟩
  rw [←eq] at h
  simp only [mem_union] at h
  rcases h with ((h|h)|h)|h
  · exact Or.inl (mem_filter.mp h).1
  · exact Or.inr (Or.inl (mem_filter.mp h).1)
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mp h).1))
  · exact Or.inr (Or.inr (Or.inr (mem_filter.mp h).1))

private theorem assemble {V : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (C : Fin 4 → Finset ℝ²) (D : Fin 4 → ℕ) (M : ℕ → ℝ)
    (covers : ∀ L ∈ A, ∀ p ∈ V, p ∈ L → p∈C 0 ∨ p∈C 1 ∨ p∈C 2 ∨ p∈C 3)
    (initial : M 0 ≤ A.card)
    (step : ∀ i : Fin 4, ∀ X ⊆ A, M i.val ≤ X.card →
      ∃ P : MvPolynomial (Fin 2) ℝ, P≠0 ∧ P.totalDegree≤D i ∧
        M (i.val+1) ≤ (X.filter (fun L => ∀ p∈C i, p∈L → eval (fun j => p j) P=0)).card) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P≠0 ∧ P.totalDegree ≤ D 0+D 1+D 2+D 3 ∧
      M 4 ≤ (A.filter (fun L => ∀ p∈V, p∈L → eval (fun j => p j) P=0)).card := by
  let slice (X : Finset (AffineSubspace ℝ ℝ²)) (i : Fin 4) (P : MvPolynomial (Fin 2) ℝ) :=
    X.filter (fun L => ∀ p∈C i, p∈L → eval (fun j => p j) P=0)
  obtain ⟨p0,n0,d0,h0⟩ := step 0 A (fun _ h => h) initial
  let a0 := slice A 0 p0
  have s0 : a0⊆A := filter_subset _ _
  obtain ⟨p1,n1,d1,h1⟩ := step 1 a0 s0 h0
  let a1 := slice a0 1 p1
  have s1 : a1⊆a0 := filter_subset _ _
  obtain ⟨p2,n2,d2,h2⟩ := step 2 a1 (s1.trans s0) h1
  let a2 := slice a1 2 p2
  have s2 : a2⊆a1 := filter_subset _ _
  obtain ⟨p3,n3,d3,h3⟩ := step 3 a2 (s2.trans (s1.trans s0)) h2
  let a3 := slice a2 3 p3
  refine ⟨p0*p1*p2*p3, mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3, ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add d0 d1)) d2)) d3)
  · have incl : a3 ⊆ A.filter (fun L => ∀ p∈V, p∈L → eval (fun j => p j) (p0*p1*p2*p3)=0) := by
      intro L hL
      obtain ⟨l2,z3⟩ := mem_filter.mp hL
      obtain ⟨l1,z2⟩ := mem_filter.mp l2
      obtain ⟨l0,z1⟩ := mem_filter.mp l1
      obtain ⟨la,z0⟩ := mem_filter.mp l0
      refine mem_filter.mpr ⟨la, ?_⟩
      intro x hx xl
      simp only [map_mul]
      rcases covers L la x hx xl with c|c|c|c
      · simp [z0 x c xl]
      · simp [z1 x c xl]
      · simp [z2 x c xl]
      · simp [z3 x c xl]
    exact h3.trans (by exact_mod_cast card_le_card incl)

end FourColourCapture

namespace FourColourCapture
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private theorem uniform {ι : Type*} (V : ι → Finset ℝ²) (A : ι → Finset (AffineSubspace ℝ ℝ²))
    (C : ι → Fin 4 → Finset ℝ²) (eligible : ι → Prop) (η : ℝ) (positive : 0<η)
    (step : ∀ θ : ℝ, 0<θ → ∃ D : ℕ, ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ,
      ∀ x, N≤(V x).card → eligible x → ∀ i : Fin 4, ∀ X ⊆ A x,
      θ*((V x).card:ℝ)^2 ≤ X.card → ∃ P : MvPolynomial (Fin 2) ℝ,
      P≠0 ∧ P.totalDegree≤D ∧ ε*((V x).card:ℝ)^2 ≤
        (X.filter (fun L => ∀ p∈C x i, p∈L → eval (fun j => p j) P=0)).card) :
    ∃ D : ℕ, ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ x, N≤(V x).card → eligible x →
      (∀ L∈A x, ∀ p∈V x, p∈L → p∈C x 0 ∨ p∈C x 1 ∨ p∈C x 2 ∨ p∈C x 3) →
      η*((V x).card:ℝ)^2 ≤ (A x).card → ∃ P : MvPolynomial (Fin 2) ℝ,
      P≠0 ∧ P.totalDegree≤D ∧ ε*((V x).card:ℝ)^2 ≤
        ((A x).filter (fun L => ∀ p∈V x, p∈L → eval (fun j => p j) P=0)).card := by
  obtain ⟨D0,ε1,h1,N0,s0⟩ := step η positive
  obtain ⟨D1,ε2,h2,N1,s1⟩ := step ε1 h1
  obtain ⟨D2,ε3,h3,N2,s2⟩ := step ε2 h2
  obtain ⟨D3,ε4,h4,N3,s3⟩ := step ε3 h3
  refine ⟨D0+D1+D2+D3,ε4,h4,max (max N0 N1) (max N2 N3),?_⟩
  intro x hx eligible_x covers dense
  let degrees : Fin 4 → ℕ := ![D0,D1,D2,D3]
  let mass (i : ℕ) := (match i with
    | 0 => η | 1 => ε1 | 2 => ε2 | 3 => ε3 | _ => ε4) * ((V x).card:ℝ)^2
  apply assemble (V:=V x) (A:=A x) (C x) degrees mass covers dense
  intro i X sub initial
  fin_cases i
  · exact s0 x (by omega) eligible_x 0 X sub initial
  · exact s1 x (by omega) eligible_x 1 X sub initial
  · exact s2 x (by omega) eligible_x 2 X sub initial
  · exact s3 x (by omega) eligible_x 3 X sub initial

end FourColourCapture

open EuclideanGeometry Finset
open scoped Classical BigOperators

namespace RainbowEndpointBounds

theorem endpoint_mass {α β : Type*} [DecidableEq β] (A : Finset α) (e : α → β) (U : Finset β) :
    ((A.filter (fun a => e a∈U)).card : ℝ) =
      ∑p∈U, ((A.filter (fun a => e a=p)).card : ℝ) := by
  exact_mod_cast (sum_card_fiberwise_eq_card_filter A U e).symm

/-- A dense color class has a positive proportion of endpoints with linear degree. -/
theorem trim_color {α β : Type*} [DecidableEq β] {A : Finset α} {W : Finset β} {e : α → β}
    {n η : ℝ} (np : 0<n) (ep : 0≤η) (size : (W.card:ℝ)≤n)
    (maps : ∀ a∈A, e a∈W) (rich : η*n^2≤(A.card:ℝ))
    (pencil : ∀ p∈W, 3*((A.filter (fun a => e a=p)).card : ℝ)≤n) :
    ∃ H⊆W, (∀p∈H, η/2*n≤((A.filter (fun a => e a=p)).card : ℝ)) ∧
      η/2*n^2≤((A.filter (fun a => e a∈H)).card:ℝ) ∧ 3*η/2*n≤(H.card:ℝ) := by
  classical
  let D := fun p => ((A.filter (fun a => e a=p)).card : ℝ)
  let H := W.filter (fun p => η/2*n≤D p)
  let J := W \ H
  have hs : H⊆W := filter_subset _ _
  have hr (p) (ph : p∈H) : η/2*n≤D p := (mem_filter.mp ph).2
  have jl (p) (pj : p∈J) : D p≤η/2*n := by
    obtain ⟨pw,ph⟩ := mem_sdiff.mp pj
    exact (lt_of_not_ge (fun le => ph (mem_filter.mpr ⟨pw,le⟩))).le
  have js : (J.card:ℝ)≤n := (show (J.card:ℝ)≤W.card by exact_mod_cast card_le_card (sdiff_subset : J⊆W)).trans size
  have lo : (∑p∈J, D p)≤n*(η/2*n) := by
    calc
      _ ≤ ∑_p∈J, (η/2*n) := sum_le_sum jl
      _ = _ * (η/2*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right js (by positivity)
  have part : (∑p∈J,D p) + (∑p∈H,D p) = A.card := by
    rw [show (∑p∈J,D p)+(∑p∈H,D p)=∑p∈W,D p from sum_sdiff hs]
    rw [←endpoint_mass A e W,filter_eq_self.mpr maps]
  have hi : η/2*n^2≤∑p∈H,D p := by nlinarith only [rich,lo,part]
  have hiCap : (∑p∈H,D p)≤(H.card:ℝ)*(n/3) := by
    calc
      _ ≤ ∑_p∈H, n/3 := sum_le_sum (fun p hp => by dsimp [D]; linarith only [pencil p (hs hp)])
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  refine ⟨H,hs,hr,?_,?_⟩
  · rw [endpoint_mass]
    exact hi
  · apply (le_of_mul_le_mul_right (a:=n) (b:=_) (c:=_) ?_ np)
    nlinarith only [hi,hiCap]

/-- When every endpoint has linear degree, a point count gives a weighted incidence count. -/
theorem captured_mass {α β : Type*} [DecidableEq β] (A : Finset α) (e : α → β)
    (U : Finset β) {k : ℝ} (deg : ∀ p∈U, k≤((A.filter (fun a => e a=p)).card:ℝ)) :
    k * U.card ≤ ((A.filter (fun a => e a∈U)).card:ℝ) := by
  rw [endpoint_mass, mul_comm]
  calc
    _ = ∑_p∈U,k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum deg


/-- Present an exactly-once color by its endpoint function, including for restricted pencils. -/
theorem color_presentation {W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (one : ∀ L∈A, (W.filter (fun p => p∈L)).card=1) :
    ∃ e : AffineSubspace ℝ ℝ² → ℝ², (∀L∈A, e L∈W) ∧
      (∀p∈W, A.filter (fun L => e L=p) = A.filter (fun L => p∈L)) ∧
      (∀U⊆W, A.filter (fun L => e L∈U) = A.filter (fun L => ∃p∈U,p∈L)) := by
  classical
  have sel : ∀L∈A, ∃p, W.filter (fun p => p∈L)={p} := fun L h => card_eq_one.mp (one L h)
  let e := fun L => if h : L∈A then (sel L h).choose else 0
  have mem (L) (h:L∈A) (p:ℝ²) : p∈W ∧ p∈L ↔ p=e L := by
    simpa only [e,dif_pos h,←mem_filter,←mem_singleton] using
      (Finset.ext_iff.mp (sel L h).choose_spec p)
  have atE (L) (h:L∈A) : e L∈W ∧ e L∈L := (mem L h _).mpr rfl
  refine ⟨e,fun L h => (atE L h).1,?_,?_⟩
  · intro p pw
    ext L
    simp only [mem_filter]
    exact and_congr_right (fun la => ⟨fun h => h ▸ (atE L la).2,fun h => ((mem L la _).mp ⟨pw,h⟩).symm⟩)
  · intro U us
    ext L
    simp only [mem_filter]
    refine and_congr_right (fun la => ⟨fun hit => ⟨e L,hit,(atE L la).2⟩,?_⟩)
    rintro ⟨p,hp,pl⟩
    exact ((mem L la p).mp ⟨us hp,pl⟩) ▸ hp

theorem geometric_trim {V W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ}
    (np : 0<V.card) (ep : 0≤η) (wv : W⊆V)
    (rich : ∀L∈A,L∈linesWithPointsFor 4 (V:Set ℝ²))
    (one : ∀L∈A,(W.filter (fun p => p∈L)).card=1) (mass : η*V.card^2≤(A.card:ℝ)) :
    ∃H⊆W, (∀p∈H, η/2*V.card≤((A.filter (fun L => p∈L)).card:ℝ)) ∧
      η/2*V.card^2≤((A.filter (fun L => ∃p∈H,p∈L)).card:ℝ) ∧
      3*η/2*V.card≤(H.card:ℝ) := by
  obtain ⟨e,maps,pen,sel⟩ := color_presentation one
  obtain ⟨H,hs,hr,hm,hc⟩ := trim_color (e:=e) (by exact_mod_cast np) ep
    (by exact_mod_cast card_le_card wv) maps mass (by
      intro p pw
      rw [pen p pw]
      have cap := OMA.R_Erdos101_erdos_101_R3_H2_R1.pencil_bound rich (wv pw)
      exact_mod_cast cap.trans (Nat.sub_le _ _))
  exact ⟨H,hs,fun p ph => (pen p (hs ph)) ▸ hr p ph,(sel H hs) ▸ hm,hc⟩

theorem geometric_captured_mass {W U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {k : ℝ}
    (one : ∀L∈A,(W.filter (fun p => p∈L)).card=1) (uw : U⊆W)
    (deg : ∀p∈U,k≤((A.filter (fun L => p∈L)).card:ℝ)) :
    k * U.card ≤ ((A.filter (fun L => ∃p∈U,p∈L)).card:ℝ) := by
  obtain ⟨e,_,pen,sel⟩ := color_presentation one
  rw [←sel U uw]
  exact captured_mass A e U (fun p pu => (pen p (uw pu)).symm ▸ deg p pu)

/-- An inverse theorem for one monochromatic high-degree subset captures a positive fraction of the lines. -/
theorem oracle_step {V W : Finset ℝ²} {X : Finset (AffineSubspace ℝ ℝ²)} {η ε : ℝ} {D : ℕ}
    (np : 0<V.card) (ep : 0≤η) (epos : 0≤ε) (wv : W⊆V)
    (rich : ∀L∈X,L∈linesWithPointsFor 4 (V:Set ℝ²))
    (one : ∀L∈X,(W.filter (fun p => p∈L)).card=1) (mass : η*V.card^2≤(X.card:ℝ))
    (P : ℝ² → Prop)
    (inv : ∀ Z⊆W, ((∀p∈Z,P p) ∨ (∀p∈Z,¬P p)) →
      (∀p∈Z,η/2*V.card≤((X.filter (fun L => p∈L)).card:ℝ)) →
      3*η/4*V.card≤(Z.card:ℝ) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤D ∧
        ε*Z.card≤((Z.filter (fun p => MvPolynomial.eval (fun i => p i) F=0)).card:ℝ)) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤D ∧
      3*η^2*ε/8*V.card^2≤((X.filter (fun L =>
        ∀p∈W,p∈L → MvPolynomial.eval (fun i => p i) F=0)).card:ℝ) := by
  classical
  obtain ⟨H,hs,hd,_,hc⟩ := geometric_trim np ep wv rich one mass
  let I := H.filter P
  let J := H.filter (fun p => ¬P p)
  have parts : (I.card:ℝ)+(J.card:ℝ)=H.card := by exact_mod_cast card_filter_add_card_filter_not (s:=H) P
  have choose : ∃ Z⊆H, ((∀p∈Z,P p) ∨ (∀p∈Z,¬P p)) ∧ 3*η/4*V.card≤(Z.card:ℝ) := by
    by_cases big : (I.card:ℝ)≥3*η/4*V.card
    · exact ⟨I,filter_subset _ _,Or.inl (fun p hp => (mem_filter.mp hp).2),big⟩
    · exact ⟨J,filter_subset _ _,Or.inr (fun p hp => (mem_filter.mp hp).2),by linarith only [big,parts,hc]⟩
  obtain ⟨Z,zh,zp,zbig⟩ := choose
  obtain ⟨F,fn,fd,fc⟩ := inv Z (zh.trans hs) zp (fun p hp => hd p (zh hp)) zbig
  let U := Z.filter (fun p => MvPolynomial.eval (fun i => p i) F=0)
  have uz : U⊆Z := filter_subset _ _
  have lineMass := geometric_captured_mass one ((uz.trans zh).trans hs) (fun p hp => hd p (zh (uz hp)))
  have grow : (X.filter (fun L => ∃p∈U,p∈L)).card ≤
      (X.filter (fun L => ∀p∈W,p∈L → MvPolynomial.eval (fun i => p i) F=0)).card := by
    apply card_le_card
    intro L hl
    obtain ⟨la,p,pu,pl⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨la,?_⟩
    intro q qw ql
    obtain ⟨x,hx⟩ := card_eq_one.mp (one L la)
    have unique (a : ℝ²) (aw : a∈W) (al : a∈L) : a=x := by
      have mem : a∈W.filter (fun z => z∈L) := mem_filter.mpr ⟨aw,al⟩
      simpa only [hx,mem_singleton] using mem
    rw [(unique q qw ql).trans (unique p (hs (zh (uz pu))) pl).symm]
    exact (mem_filter.mp pu).2
  refine ⟨F,fn,fd,?_⟩
  calc
    _ = (η/2*V.card)*(ε*(3*η/4*V.card)) := by ring
    _ ≤ (η/2*V.card)*(U.card:ℝ) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left zbig epos).trans fc) (by positivity)
    _ ≤ _ := lineMass.trans (by exact_mod_cast grow)

end RainbowEndpointBounds

open EuclideanGeometry Finset
open scoped Classical BigOperators

namespace RainbowEndpointBounds

/-- Count twice at an isolated point, and once at every other point. -/
theorem isolated_count {V B H : Finset ℝ²} (sub : H⊆V)
    (cap : ∀a∈B,∀b∈B,a≠b → (V.filter (fun p => p∈line[ℝ,a,b])).card≤2)
    (gen : ∀p∈V,∃a∈B,∃b∈B,∃c∈B,∃d∈B,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      line[ℝ,a,b]≠line[ℝ,c,d] ∧ p∈line[ℝ,a,b] ∧ p∈line[ℝ,c,d])
    (isol : ∀p∈H,¬(∃a∈B,∃b∈B,a≠b ∧ p∈line[ℝ,a,b] ∧ ∃q∈V,q≠p ∧ q∈line[ℝ,a,b])) :
    V.card+H.card≤B.card.choose 2 := by
  classical
  let E := B.powersetCard 2
  let rel := fun (s : Finset ℝ²) (p : ℝ²) => p∈affineSpan ℝ (s : Set ℝ²)
  have rel_pair (a b p : ℝ²) : rel {a,b} p ↔ p∈line[ℝ,a,b] := by simp [rel]
  have edge {a b : ℝ²} (ab : a≠b) (aB : a∈B) (bB : b∈B) : {a,b}∈E :=
    mem_powersetCard.mpr ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro aB bB,card_pair ab⟩
  have degrees (p : ℝ²) (pv : p∈V) : 2≤(E.filter (fun s => rel s p)).card := by
    obtain ⟨a,aB,b,bB,c,cB,d,dB,ab,ac,ad,_,_,cd,_,pl,pm⟩ := gen p pv
    apply one_lt_card.mpr
    refine ⟨{a,b},mem_filter.mpr ⟨edge ab aB bB,(rel_pair ..).mpr pl⟩,
      {c,d},mem_filter.mpr ⟨edge cd cB dB,(rel_pair ..).mpr pm⟩,?_⟩
    intro eq
    have az : a∈({c,d}:Finset ℝ²) := eq ▸ mem_insert_self _ _
    simp [ac,ad] at az
  have weighted (s) (se:s∈E) :
      (V.filter (rel s)).card+(H.filter (rel s)).card≤2 := by
    obtain ⟨sb,sc⟩ := mem_powersetCard.mp se
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp sc
    have aB := sb (mem_insert_self _ _)
    have bB := sb (mem_insert_of_mem (mem_singleton_self b))
    by_cases hh : (H.filter (rel {a,b})).Nonempty
    · obtain ⟨p,ph⟩ := hh
      obtain ⟨pH,pl⟩ := mem_filter.mp ph
      have small : V.filter (rel {a,b}) ⊆ {p} := by
        intro q qh
        apply mem_singleton.mpr
        by_contra qp
        exact isol p pH ⟨a,aB,b,bB,ab,(rel_pair ..).mp pl,q,(mem_filter.mp qh).1,qp,(rel_pair ..).mp (mem_filter.mp qh).2⟩
      have v1 := card_le_card small
      have h1 := card_le_card ((filter_subset_filter _ sub).trans small)
      simp only [card_singleton] at v1 h1
      omega
    · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,add_zero]
      simpa only [funext (fun p => propext (rel_pair a b p))] using cap a aB b bB ab
  have sumH (U : Finset ℝ²) (us:U⊆V) :
      2*U.card ≤ ∑s∈E, (U.filter (rel s)).card := by
    calc
      _ = ∑ _p∈U, 2 := by simp [mul_comm]
      _ ≤ ∑p∈U,(E.filter (fun s => rel s p)).card := sum_le_sum (fun p hp => degrees p (us hp))
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p s => rel s p)
  have sums := add_le_add (sumH V (fun _ h => h)) (sumH H sub)
  rw [←sum_add_distrib] at sums
  have top := sum_le_sum weighted
  have count : (∑ _s∈E, 2)=2*B.card.choose 2 := by simp [E,card_powersetCard,mul_comm]
  omega

end RainbowEndpointBounds

open EuclideanGeometry Finset
open scoped Classical BigOperators

namespace RainbowEndpointBounds

theorem paired_cover {V B H : Finset ℝ²} (sub : H⊆V) (disj : Disjoint V B)
    (nc : NonCollinearFor 5 ((V∪B:Finset ℝ²):Set ℝ²))
    (paired : ∀p∈H,∃a∈B,∃b∈B,a≠b ∧ p∈line[ℝ,a,b] ∧ ∃q∈V,q≠p ∧ q∈line[ℝ,a,b]) :
    ∃J : Finset (AffineSubspace ℝ ℝ²), H.card≤2*J.card ∧
      (∀L∈J,L∈linesWithPointsFor 4 ((V∪B:Finset ℝ²):Set ℝ²) ∧
        (V.filter (fun p => p∈L)).card=2 ∧ (B.filter (fun p => p∈L)).card=2) ∧
      (∀p∈H,∃L∈J,p∈L) := by
  classical
  let good := fun L : AffineSubspace ℝ ℝ² =>
    L∈linesWithPointsFor 4 ((V∪B:Finset ℝ²):Set ℝ²) ∧
      (V.filter (fun p => p∈L)).card=2 ∧ (B.filter (fun p => p∈L)).card=2
  have point (p) (ph : p∈H) : ∃L, p∈L ∧ good L := by
    obtain ⟨a,aB,b,bB,ab,pl,q,qV,qp,ql⟩ := paired p ph
    let L := line[ℝ,a,b]
    have vl : (V.filter (fun z => z∈L)).card=2 := by
      apply Nat.le_antisymm (OMA.R_Erdos101_erdos_101_R3_H2_R1.anchor_line_cap disj nc aB bB ab)
      exact one_lt_card.mpr ⟨q,mem_filter.mpr ⟨qV,ql⟩,p,mem_filter.mpr ⟨sub ph,pl⟩,qp⟩
    have bl : (B.filter (fun z => z∈L)).card=2 := by
      have eq : line[ℝ,q,p]=L := affineSpan_pair_eq_of_mem_of_mem_of_ne ql pl qp
      have cap := OMA.R_Erdos101_erdos_101_R3_H2_R1.anchor_line_cap disj.symm
        (show NonCollinearFor 5 ((B∪V:Finset ℝ²):Set ℝ²) by simpa only [union_comm B V] using nc) qV (sub ph) qp
      rw [eq] at cap
      exact Nat.le_antisymm cap (one_lt_card.mpr ⟨a,mem_filter.mpr ⟨aB,left_mem_affineSpan_pair ..⟩,
        b,mem_filter.mpr ⟨bB,right_mem_affineSpan_pair ..⟩,ab⟩)
    refine ⟨L,pl,⟨⟨a,mem_union_right _ aB,b,mem_union_right _ bB,ab,rfl⟩,?_⟩,vl,bl⟩
    have eq : (L:Set ℝ²) ∩ ((V∪B:Finset ℝ²):Set ℝ²) =
        (((V∪B).filter (fun z => z∈L):Finset ℝ²):Set ℝ²) := by ext z; simp [and_comm]
    rw [eq,Set.ncard_coe_finset,filter_union,card_union_of_disjoint (disjoint_filter_filter disj),vl,bl]
  let f := fun p => if hp : p∈H then (point p hp).choose else ⊥
  have law (p) (ph:p∈H) : p∈f p ∧ good (f p) := by
    simpa only [f,dif_pos ph] using (point p ph).choose_spec
  let J := H.image f
  have good_line (L) (lj:L∈J) : good L := by
    obtain ⟨p,ph,rfl⟩ := mem_image.mp lj
    exact (law p ph).2
  have cover (p) (ph:p∈H) : ∃L∈J,p∈L := ⟨f p,mem_image_of_mem f ph,(law p ph).1⟩
  refine ⟨J,?_,good_line,cover⟩
  have inside : H ⊆ J.biUnion (fun L => V.filter (fun p => p∈L)) := by
    intro p ph
    obtain ⟨L,lj,pl⟩ := cover p ph
    exact mem_biUnion.mpr ⟨L,lj,mem_filter.mpr ⟨sub ph,pl⟩⟩
  calc
    _ ≤ _ := card_le_card inside
    _ ≤ ∑L∈J,(V.filter (fun p => p∈L)).card := card_biUnion_le
    _ = 2*J.card := by rw [sum_congr rfl (fun L lj => (good_line L lj).2.1)]; simp [mul_comm]

end RainbowEndpointBounds

namespace CaptureFactors
open Finset MvPolynomial
open scoped Classical

/-- An upper bound on the number of sample points on each irreducible factor
scales at most linearly with total degree, even if factors are repeated. -/
theorem count_bound {ι : Type*} (X : Finset ι) (pt : ι → Fin 2 → ℝ) (k : ℕ)
    (P : MvPolynomial (Fin 2) ℝ) (nz : P≠0)
    (cap : ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q∣P →
      (X.filter (fun x => eval (pt x) Q=0)).card≤k) :
    (X.filter (fun x => eval (pt x) P=0)).card≤P.totalDegree*k := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u h =>
    have hem : X.filter (fun x => eval (pt x) u=0)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x _
      exact (h.map (eval (pt x))).ne_zero
    simp [hem]
  | mul a i ha hi ih =>
    have de : 0 < MvPolynomial.totalDegree i := by
      by_contra! h
      have eq := (totalDegree_eq_zero_iff_eq_C (p:=i)).mp (by omega)
      have ne : i.coeff 0≠0 := by intro z; rw [z,map_zero] at eq; exact hi.ne_zero eq
      exact hi.not_isUnit (eq ▸ ((isUnit_iff_ne_zero.mpr ne).map (C : ℝ →+* MvPolynomial (Fin 2) ℝ)))
    have low := ih ha (fun Q hQ dv => cap Q hQ (dv.trans (dvd_mul_left a i)))
    have other := cap i hi (dvd_mul_right i a)
    have eq : X.filter (fun x => eval (pt x) (i*a)=0) =
        (X.filter (fun x => eval (pt x) i=0)) ∪ (X.filter (fun x => eval (pt x) a=0)) := by
      ext x; simp [and_or_left]
    rw [eq,totalDegree_mul_of_isDomain hi.ne_zero ha,add_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      (other.trans (by simpa using Nat.mul_le_mul_right k de)) low)

/-- If linear factors meet at most four sample points and the curve meets
more than k times its degree, some nonlinear irreducible divisor meets more than k. -/
theorem nonlinear {ι : Type*} (X : Finset ι) (pt : ι → Fin 2 → ℝ) {k : ℕ} (hk : 4≤k)
    (P : MvPolynomial (Fin 2) ℝ) (nz : P≠0)
    (linear : ∀ Q : MvPolynomial (Fin 2) ℝ, Q≠0 → Q.totalDegree≤1 →
      (X.filter (fun x => eval (pt x) Q=0)).card≤4)
    (mass : P.totalDegree*k < (X.filter (fun x => eval (pt x) P=0)).card) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ Q∣P ∧ 2≤Q.totalDegree ∧
      Q.totalDegree≤P.totalDegree ∧ k<(X.filter (fun x => eval (pt x) Q=0)).card := by
  classical
  by_contra! bad
  apply (not_le_of_gt mass)
  apply count_bound X pt k P nz
  intro Q hQ dv
  by_cases h : 2≤Q.totalDegree
  · exact bad Q hQ dv h (totalDegree_le_of_dvd_of_isDomain dv nz)
  · exact (linear Q hQ.ne_zero (by omega)).trans hk


end CaptureFactors

namespace CaptureFactors
open Finset MvPolynomial EuclideanGeometry
open scoped Classical

private theorem fraction {D : ℕ} {b : ℝ} (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ, ∀ (V H : Finset ℝ²),
      N≤V.card → H⊆V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ P : MvPolynomial (Fin 2) ℝ, P≠0 → P.totalDegree≤D →
      b*(V.card:ℝ) ≤ (H.filter (fun p => eval (fun i => p i) P=0)).card →
      ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ 2≤Q.totalDegree ∧ Q.totalDegree≤D ∧
        δ*(H.card:ℝ) ≤ (H.filter (fun p => eval (fun i => p i) Q=0)).card := by
  classical
  let δ : ℝ := b/(2*(D+1:ℕ))
  have dp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4/δ)
  refine ⟨δ,dp,N,?_⟩
  intro V H size sub hnc P nz deg mass
  have four : 4<δ*(V.card:ℝ) := by
    have h := (div_lt_iff₀ dp).mp hN
    have he : (N:ℝ)≤V.card := by exact_mod_cast size
    nlinarith [mul_nonneg (sub_nonneg.mpr he) dp.le]
  let k : ℕ := ⌊δ*(V.card:ℝ)⌋₊
  have ge : 4≤k := (Nat.le_floor_iff (by positivity)).mpr (by exact four.le)
  have floor_bound : (k:ℝ) ≤ δ*(V.card:ℝ) := Nat.floor_le (by positivity)
  have product : (D:ℝ)*δ < b := by
    dsimp [δ]
    push_cast
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D) hb.le]
  have vp : 0<(V.card:ℝ) := by by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos dp.le hh]
  have strict : P.totalDegree*k < (H.filter (fun p => eval (fun i => p i) P=0)).card := by
    have step : (P.totalDegree:ℝ)*(k:ℝ) ≤ (D:ℝ)*(δ*(V.card:ℝ)) :=
      mul_le_mul (by exact_mod_cast deg) floor_bound (by positivity) (by positivity)
    have h := mul_lt_mul_of_pos_right product vp
    rw [←mul_assoc] at step
    exact_mod_cast ((step.trans_lt h).trans_le mass)
  have lin (Q : MvPolynomial (Fin 2) ℝ) (qz : Q≠0) (dd : Q.totalDegree≤1) :
      (H.filter (fun p => eval (fun i => p i) Q=0)).card≤4 := by
    by_cases eq : Q.totalDegree=1
    · exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.linear_factor_card_le_four
        (hnc.subset (show (H:Set ℝ²)⊆V from sub)) eq
    · have constant := (totalDegree_eq_zero_iff_eq_C (p:=Q)).mp (by omega)
      have val : Q.coeff 0≠0 := by intro z; rw [z,map_zero] at constant; exact qz constant
      have hem : H.filter (fun p => eval (fun i => p i) Q=0)=∅ :=
        filter_eq_empty_iff.mpr (fun p _ h => val (by rw [constant,eval_C] at h; exact h))
      simp [hem]
  obtain ⟨Q,irr,_,lo,hi,points⟩ := nonlinear H (fun p i => p i) ge P nz lin strict
  refine ⟨Q,irr,lo,hi.trans deg,?_⟩
  have h : δ*(V.card:ℝ) < (H.filter (fun p => eval (fun i => p i) Q=0)).card :=
    (Nat.floor_lt (by positivity)).mp points
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) dp.le).trans h.le
end CaptureFactors

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1_H2_R1
open Finset EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  ∀ K : ℕ, ∀ θ : ℝ, 0<θ → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
  ∀ (V B H : Finset ℝ²) (C : Fin 4 → Finset ℝ²) (i : Fin 4) (A : Finset (AffineSubspace ℝ ℝ²)),
  N≤V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
 (∀j, C j⊆V) → (∀i j, i≠j → Disjoint (C i) (C j)) →
  (∀L∈A,L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ ∀j,((C j).filter (fun p=>p∈L)).card=1) →
  H⊆C i → θ*(V.card:ℝ)≤H.card →
  (∀p∈H, θ*(V.card:ℝ)≤(A.filter (fun L=>p∈L)).card) →
  (∀p∈H, (∃a∈B, ∃b∈B,a≠b ∧ p∈line[ℝ,a,b] ∧ ∃q∈V,q≠p ∧ q∈line[ℝ,a,b])) →
  (∃ J : Finset (AffineSubspace ℝ ℝ²), H.card≤2*J.card ∧
    (∀L∈J,L∈linesWithPointsFor 4 ((V∪B : Finset ℝ²):Set ℝ²) ∧
      (V.filter (fun p=>p∈L)).card=2 ∧ (B.filter (fun p=>p∈L)).card=2) ∧
    (∀p∈H,∃L∈J,p∈L)) →
  ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ 2≤Q.totalDegree ∧ Q.totalDegree≤D ∧
    δ*(H.card:ℝ)≤(H.filter (fun p=>eval (fun j=>p j) Q=0)).card

def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  ∀ K : ℕ, ∀ θ : ℝ, 0<θ → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
  ∀ (V B H : Finset ℝ²) (C : Fin 4 → Finset ℝ²) (i : Fin 4) (A : Finset (AffineSubspace ℝ ℝ²)),
  N≤V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
 (∀j, C j⊆V) → (∀i j, i≠j → Disjoint (C i) (C j)) →
  (∀L∈A,L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ ∀j,((C j).filter (fun p=>p∈L)).card=1) →
  H⊆C i → θ*(V.card:ℝ)≤H.card →
  (∀p∈H, θ*(V.card:ℝ)≤(A.filter (fun L=>p∈L)).card) →
  (∀p∈H, ¬(∃a∈B, ∃b∈B,a≠b ∧ p∈line[ℝ,a,b] ∧ ∃q∈V,q≠p ∧ q∈line[ℝ,a,b])) →
  V.card+H.card≤B.card.choose 2 →
  ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ 2≤Q.totalDegree ∧ Q.totalDegree≤D ∧
    δ*(H.card:ℝ)≤(H.filter (fun p=>eval (fun j=>p j) Q=0)).card

section

private theorem pairwise_four {W X Y Z : Finset ℝ²}
    (d : Disjoint W X ∧ Disjoint W Y ∧ Disjoint W Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :
    ∀ i j : Fin 4, i≠j → Disjoint (![W,X,Y,Z] i) (![W,X,Y,Z] j) := by
  obtain ⟨a,b,c,e,f,g⟩ := d
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | apply Disjoint.symm; assumption

set_option maxHeartbeats 2300000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1.H2 := by
  classical
  intro paired isolated pairCap anchorCap K η hp
  let Config := Finset ℝ² × (Fin 4 → Finset ℝ²) × Finset (AffineSubspace ℝ ℝ²)
  let V (x : Config) := x.1
  let C (x : Config) := x.2.1
  let A (x : Config) := x.2.2
  let eligible (x : Config) := ∃ B : Finset ℝ², Disjoint (V x) B ∧
    NonCollinearFor 5 (((V x)∪B : Finset ℝ²):Set ℝ²) ∧
    (5≤((V x)∪B).card → (linesWithPointsFor 4 (((V x)∪B : Finset ℝ²):Set ℝ²)).ncard≤
       (linesWithPointsFor 2 (((V x)∪B : Finset ℝ²):Set ℝ²)).ncard) ∧
    B.card^2≤K*(V x).card ∧
    (∀a∈B,∀b∈B,a≠b → ((V x).filter (fun p => p∈line[ℝ,a,b])).card≤2) ∧
    (∀p∈V x,∃a∈B,∃b∈B,∃c∈B,∃d∈B,a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      line[ℝ,a,b]≠line[ℝ,c,d] ∧ p∈line[ℝ,a,b] ∧ p∈line[ℝ,c,d]) ∧
    (∀j,C x j⊆V x) ∧ (∀i j,i≠j → Disjoint (C x i) (C x j)) ∧
    ∀L∈A x,L∈linesWithPointsFor 4 (V x:Set ℝ²) ∧ ∀ j,((C x j).filter (fun p=>p∈L)).card=1
  obtain ⟨D,c,cp,N,finish⟩ := FourColourCapture.uniform V A C eligible η hp (by
    intro θ θp
    have half : 0<θ/2 := by positivity
    obtain ⟨D1,e1,p1,N1,h1⟩ := paired pairCap anchorCap K (θ/2) half
    obtain ⟨D2,e2,p2,N2,h2⟩ := isolated pairCap anchorCap K (θ/2) half
    have emin : 0 < min e1 e2 := lt_min p1 p2
    refine ⟨max D1 D2,3*θ^2*(min e1 e2)/8,by positivity,max 1 (max N1 N2),?_⟩
    intro x size ambient i X xa density
    obtain ⟨B,dis,nc,mel,cap,sec,gen,cv,cd,rich⟩ := ambient
    let f (p : ℝ²) := ∃a∈B,∃b∈B,a≠b ∧ p∈line[ℝ,a,b] ∧ ∃q∈V x,q≠p ∧ q∈line[ℝ,a,b]
    refine RainbowEndpointBounds.oracle_step (by omega) θp.le emin.le (cv i)
      (fun L h => (rich L (xa h)).1) (fun L h => (rich L (xa h)).2 i) density f ?_
    intro Z zw cases degree many
    have num : θ/2*((V x).card:ℝ)≤Z.card :=
      (mul_le_mul_of_nonneg_right (by linarith : θ/2≤3*θ/4) (by positivity)).trans many
    rcases cases with yes|no
    · obtain ⟨Q,irr,_,d,m⟩ := h1 (V x) B Z (C x) i X (by omega)
        dis nc mel cap sec gen cv cd (fun L h => rich L (xa h)) zw num degree yes
        (RainbowEndpointBounds.paired_cover (zw.trans (cv i)) dis nc yes)
      exact ⟨Q,irr.ne_zero,d.trans (le_max_left _ _),
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans m⟩
    · obtain ⟨Q,irr,_,d,m⟩ := h2 (V x) B Z (C x) i X (by omega)
        dis nc mel cap sec gen cv cd (fun L h => rich L (xa h)) zw num degree no
        (RainbowEndpointBounds.isolated_count (zw.trans (cv i)) sec gen no)
      exact ⟨Q,irr.ne_zero,d.trans (le_max_right _ _),
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans m⟩)
  refine ⟨D,c,cp,N,?_⟩
  intro V' B size dis nc mel cap sec gen W X Y Z sub dj A' rich _ density
  let x : Config := ⟨V',![W,X,Y,Z],A'⟩
  apply finish x size ?_ ?_ density
  · refine ⟨B,dis,nc,mel,cap,sec,gen,?_,pairwise_four dj,?_⟩
    · intro j
      fin_cases j
      · exact sub.1
      · exact sub.2.1
      · exact sub.2.2.1
      · exact sub.2.2.2
    · intro L h
      obtain ⟨hl,h0,h1,h2,h3⟩ := rich L h
      refine ⟨hl,?_⟩
      intro j
      fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  · intro L h p pv pl
    exact FourColourCapture.cover sub dj (rich L h).1 (rich L h).2 pv pl

private theorem inverse_capture (parent : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1.H2) :
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  ∀ K : ℕ, ∀ θ : ℝ, 0<θ → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
  ∀ (V B H : Finset ℝ²) (C : Fin 4 → Finset ℝ²) (i : Fin 4) (A : Finset (AffineSubspace ℝ ℝ²)),
  N≤V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) →
  B.card ^ 2 ≤ K * V.card →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
 (∀j, C j⊆V) → (∀i j, i≠j → Disjoint (C i) (C j)) →
  (∀L∈A,L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ ∀j,((C j).filter (fun p=>p∈L)).card=1) →
  H⊆C i → θ*(V.card:ℝ)≤H.card →
  (∀p∈H, θ*(V.card:ℝ)≤(A.filter (fun L=>p∈L)).card) →
  ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ 2≤Q.totalDegree ∧ Q.totalDegree≤D ∧
    δ*(H.card:ℝ)≤(H.filter (fun p=>eval (fun j=>p j) Q=0)).card := by
  classical
  intro quad block K θ positive
  let η := min θ (θ^2)
  have etaPos : 0<η := lt_min positive (sq_pos_of_pos positive)
  obtain ⟨D,c,cp,Np,parentStep⟩ := parent quad block K η etaPos
  obtain ⟨δ,dp,Nf,factorStep⟩ := CaptureFactors.fraction (D:=D) cp
  refine ⟨D,δ,dp,max (max Np Nf) 1,?_⟩
  intro V B H C i A size vb nc mel bound sparse cross sub dis rich hc many deg
  let X := A.filter (fun L => ∃ p ∈ H, p∈L)
  have xv : X⊆A := filter_subset _ _
  have hv : H⊆V := hc.trans (sub i)
  have mass := RainbowEndpointBounds.geometric_captured_mass
    (fun L h => (rich L h).2 i) hc deg
  have density : η*(V.card:ℝ)^2≤X.card :=
    calc
      η*(V.card:ℝ)^2 ≤ θ^2*(V.card:ℝ)^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (θ*(V.card:ℝ))*(θ*(V.card:ℝ)) := by ring
      _ ≤ (θ*(V.card:ℝ))*H.card := mul_le_mul_of_nonneg_left many (by positivity)
      _ ≤ _ := mass
  have degree (p) (ph:p∈H) : η*(V.card:ℝ)≤(X.filter (fun L => p∈L)).card := by
    have eq : X.filter (fun L => p∈L)=A.filter (fun L => p∈L) := by
      ext L
      simp only [X,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,p,ph,h.2⟩,h.2⟩⟩
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (deg p ph)
  let e : Equiv.Perm (Fin 4) := Equiv.swap i 0
  have zero : e 0=i := Equiv.swap_apply_right i 0
  have hd (j : Fin 4) (hj : (0:Fin 4)≠j) : Disjoint H (C (e j)) :=
    (dis i (e j) (by rw [←zero]; exact e.injective.ne hj)).mono_left hc
  have cd (j k : Fin 4) (hjk : j≠k) : Disjoint (C (e j)) (C (e k)) :=
    dis _ _ (e.injective.ne hjk)
  have one (L) (h:L∈X) : (H.filter (fun p => p∈L)).card=1 := by
    obtain ⟨la,p,ph,pl⟩ := mem_filter.mp h
    have upper := (card_le_card (filter_subset_filter (fun p => p∈L) hc)).trans_eq ((rich L la).2 i)
    exact Nat.le_antisymm upper (card_pos.mpr ⟨p,mem_filter.mpr ⟨ph,pl⟩⟩)
  obtain ⟨P,nz,dd,full⟩ := parentStep V B (by omega) vb nc mel bound sparse cross
    H (C (e 1)) (C (e 2)) (C (e 3)) ⟨hv,sub _,sub _,sub _⟩
    ⟨hd _ (by decide),hd _ (by decide),hd _ (by decide),cd _ _ (by decide),cd _ _ (by decide),cd _ _ (by decide)⟩
    X (fun L h => ⟨(rich L (xv h)).1,one L h,(rich L (xv h)).2 _,(rich L (xv h)).2 _,(rich L (xv h)).2 _⟩)
    degree density
  let Z := H.filter (fun p => eval (fun j => p j) P=0)
  let Y := X.filter (fun L => ∀p∈V,p∈L → eval (fun j => p j) P=0)
  have zy : Y.filter (fun L => ∃p∈Z,p∈L)=Y := by
    apply filter_eq_self.mpr
    intro L h
    obtain ⟨lx,all⟩ := mem_filter.mp h
    obtain ⟨_,p,ph,pl⟩ := mem_filter.mp lx
    exact ⟨p,mem_filter.mpr ⟨ph, all p (hv ph) pl⟩, pl⟩
  have upper := block V Z Y (fun L h => (rich L (xv (mem_filter.mp h).1)).1)
  rw [zy] at upper
  have npos : 0<(V.card:ℝ) := by exact_mod_cast (by omega : 0<V.card)
  have zeros : c*(V.card:ℝ)≤Z.card := by
    apply le_of_mul_le_mul_right (a:=(V.card:ℝ)) _ npos
    calc c*(V.card:ℝ)*(V.card:ℝ) = c*(V.card:ℝ)^2 := by ring
         _ ≤ (Y.card:ℝ) := full
         _ ≤ _ := by exact_mod_cast upper
  exact factorStep V H (by omega) hv
    (nc.subset (show (V:Set ℝ²) ⊆ (↑(V∪B) : Set ℝ²) from fun _ h => mem_union_left _ h))
    P nz dd zeros


theorem necessary (parent : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro quad block K θ positive
  all_goals
    obtain ⟨D,δ,dp,N,work⟩ := inverse_capture parent quad block K θ positive
    refine ⟨D,δ,dp,N,?_⟩
    intro V B H C i A size vb nc mel bound sparse cross sub dis rich hc many deg _ _
    exact work V B H C i A size vb nc mel bound sparse cross sub dis rich hc many deg

end

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R1_H2_R1
