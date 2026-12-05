import OMAReductions.R_Erdos104_erdos_104_R3

-- Problem: Erdős 104, non-antipodal core rigidity (R3.H2)
-- Credit: @steves83
-- M3F1570 formulated this auxiliary step. The design-matrix method is due to
-- Dvir, Garg, Oliveira and Solymosi. Here log row weights and explicit
-- two-column orthogonalization give the rank bound used in the proof.

noncomputable section

section
namespace H2Field
open Set KaehlerDifferential

/-- Prescribe the derivative of each element in a transcendence basis. -/
theorem prescribeBasis {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {v : ι → K}
    (hv : IsTranscendenceBasis ℚ v) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (v i) = w i := by
  let P := MvPolynomial ι ℚ
  let F := IntermediateField.adjoin ℚ (range v)
  let : Algebra ℚ (FractionRing P) := OreLocalization.instAlgebra
  let : Algebra ℚ F := F.algebra'
  let : SMul ℚ F := (inferInstance : Algebra ℚ F).toSMul
  let e : FractionRing P ≃+* F := hv.1.aevalEquivField.toRingEquiv
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : IsScalarTower ℚ P F := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := P) (A := F)
    (fun r => (RingHom.map_rat_algebraMap (algebraMap P F) r).symm)
  let eP : FractionRing P ≃ₐ[P] F :=
    { e with commutes' := fun _ => rfl }
  let : IsFractionRing P F := IsLocalization.isLocalization_of_algEquiv _ eP
  let : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsAlgebraic F K := hv.isAlgebraic_field
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let bF := (isBaseChange_of_formallyEtale ℚ P F).basis (mvPolynomialBasis ℚ ι)
  let bK := (isBaseChange_of_formallyEtale ℚ F K).basis bF
  have hb (i : ι) : bK i = D ℚ K (v i) := by
    change ((isBaseChange_of_formallyEtale ℚ F K).basis _) i = _
    rw [IsBaseChange.basis_apply]
    change map ℚ ℚ F K (((isBaseChange_of_formallyEtale ℚ P F).basis _) i) = _
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_D]
    congr 1
    change (e (algebraMap P (FractionRing P) (.X i)) : K) = v i
    exact hv.1.aevalEquivField_algebraMap_apply_coe (.X i) |>.trans (MvPolynomial.aeval_X _ _)
  refine ⟨linearMapEquivDerivation ℚ K (bK.constr K w), fun i => ?_⟩
  change bK.constr K w (D ℚ K (v i)) = w i
  rw [← hb, Module.Basis.constr_basis]

/-- Any prescribed coordinate velocities on an algebraically independent family extend to a
rational derivation of the ambient field. -/
theorem prescribe {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (x i) = w i := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) hx.coe_range
  let f : ι → s := fun i => ⟨x i, hs (mem_range_self _)⟩
  have hf : Function.Injective f := fun i j h => hx.injective (congrArg Subtype.val h)
  let g : s → K := Function.extend f w (fun _ => 0)
  obtain ⟨δ, hδ⟩ := prescribeBasis hb g
  exact ⟨δ, fun i => (hδ (f i)).trans (hf.extend_apply _ _ _)⟩

/-- A bound on a single real subspace containing all coordinate motions implies the exact
polynomial-dependence conclusion for any selected coordinates. -/
theorem relation_of_motion_bound {ν : Type} {u : ν → ℝ} {D : ℕ}
    (W : Submodule ℝ (ν → ℝ)) [FiniteDimensional ℝ W]
    (bound : Module.finrank ℝ W ≤ D)
    (motion : ∀ δ : Derivation ℚ ℝ ℝ, (fun j => δ (u j)) ∈ W)
    (x : Fin (D + 1) → ℝ) (hx : ∀ i, ∃ j, x i = u j) :
    ∃ f : MvPolynomial (Fin (D + 1)) ℚ, f ≠ 0 ∧ MvPolynomial.aeval x f = 0 := by
  classical
  by_contra hn
  have hind : AlgebraicIndependent ℚ x := algebraicIndependent_iff.mpr (fun p hp => by
    by_contra hne
    exact hn ⟨p, hne, hp⟩)
  choose j hj using hx
  let g : W →ₗ[ℝ] (Fin (D + 1) → ℝ) :=
    { toFun := fun w i => w.val (j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sur : Function.Surjective g := by
    intro w
    obtain ⟨δ, hδ⟩ := prescribe hind w
    exact ⟨⟨_, motion δ⟩, funext (fun i => (congrArg δ (hj i).symm).trans (hδ i))⟩
  have hh := g.finrank_le_finrank_of_surjective sur
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
  omega

end H2Field
end

section
namespace OMA104Geometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

def determinant (p q c : Point) : ℝ :=
  (p 0 - c 0) * (q 1 - c 1) - (p 1 - c 1) * (q 0 - c 0)

theorem dist_sq_coords (p q : Point) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem radius_sq (p c : Point) (h : dist p c = 1) :
    (p 0-c 0)^2 + (p 1-c 1)^2 = 1 := by
  rw [← dist_sq_coords, h]
  norm_num

theorem radial_velocity (D : Derivation ℚ ℝ ℝ) (p c : Point) (h : dist p c = 1) :
    (p 0-c 0) * D (p 0) + (p 1-c 1) * D (p 1) =
    (p 0-c 0) * D (c 0) + (p 1-c 1) * D (c 1) := by
  have hd := congrArg D (radius_sq p c h)
  simp only [sq, map_add, Derivation.leibniz, map_sub, smul_eq_mul,
    Derivation.map_one_eq_zero] at hd
  linarith only [hd]

theorem triangle_kills_velocity (D : Derivation ℚ ℝ ℝ) (p q r c : Point)
    (hp : dist p c = 1) (hq : dist q c = 1) (hr : dist r c = 1) :
    determinant q r c * ((p 0-c 0) * D (p 0) + (p 1-c 1) * D (p 1)) +
    determinant r p c * ((q 0-c 0) * D (q 0) + (q 1-c 1) * D (q 1)) +
    determinant p q c * ((r 0-c 0) * D (r 0) + (r 1-c 1) * D (r 1)) = 0 := by
  rw [radial_velocity D p c hp, radial_velocity D q c hq, radial_velocity D r c hr]
  unfold determinant
  ring

theorem determinant_ne_zero (p q c : Point) (hp : dist p c = 1) (hq : dist q c = 1)
    (hpq : p ≠ q) (hshort : dist p q < 2) : determinant p q c ≠ 0 := by
  let a := p 0 - c 0
  let b := p 1 - c 1
  let x := q 0 - c 0
  let y := q 1 - c 1
  have h1 : a^2 + b^2 = 1 := radius_sq p c hp
  have h2 : x^2 + y^2 = 1 := radius_sq q c hq
  have hdist : dist p q ^ 2 = (a-x)^2 + (b-y)^2 := by
    rw [dist_sq_coords]
    dsimp [a,b,x,y]
    ring
  let dot := a*x + b*y
  have hdotdist : dist p q ^ 2 = 2 - 2*dot := by
    dsimp [dot]
    nlinarith only [hdist,h1,h2]
  intro hd
  change a*y-b*x = 0 at hd
  have hdot : dot^2 = 1 := by
    calc
      dot^2 = dot^2 + (a*y-b*x)^2 := by rw [hd]; ring
      _ = (a^2+b^2)*(x^2+y^2) := by dsimp [dot]; ring
      _ = 1 := by rw [h1,h2]; ring
  have hfac : (dot-1)*(dot+1) = 0 := by nlinarith only [hdot]
  rcases mul_eq_zero.mp hfac with h | h
  · have hpos : 0 < dist p q := dist_pos.mpr hpq
    nlinarith only [h,hdotdist,sq_pos_of_pos hpos]
  · have hpos := dist_nonneg (x := p) (y := q)
    nlinarith only [h,hdotdist, mul_pos (sub_pos.mpr hshort) (show 0 < 2 + dist p q by linarith)]

theorem parallel_unit_pairs {a b x y : ℝ} (hu : a^2+b^2=1)
    (hv : x^2+y^2=1) (hd : a*y-b*x=0) :
    (a=x ∧ b=y) ∨ (a = -x ∧ b = -y) := by
  have hsq : (a*x+b*y)^2=1 := by
    calc
      (a*x+b*y)^2 = (a*x+b*y)^2+(a*y-b*x)^2 := by rw [hd]; ring
      _ = (a^2+b^2)*(x^2+y^2) := by ring
      _ = 1 := by rw [hu,hv]; ring
  have hfac : (a*x+b*y-1)*(a*x+b*y+1)=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have e : (a-x)^2+(b-y)^2=0 := by nlinarith only [h,hu,hv]
    have w := (add_eq_zero_iff_of_nonneg (sq_nonneg (a-x)) (sq_nonneg (b-y))).mp e
    exact ⟨sub_eq_zero.mp (by simpa using w.1), sub_eq_zero.mp (by simpa using w.2)⟩
  · right
    have e : (a+x)^2+(b+y)^2=0 := by nlinarith only [h,hu,hv]
    have w := (add_eq_zero_iff_of_nonneg (sq_nonneg (a+x)) (sq_nonneg (b+y))).mp e
    have h₀ : a+x=0 := by simpa using w.1
    have h₁ : b+y=0 := by simpa using w.2
    exact ⟨by linarith only [h₀], by linarith only [h₁]⟩

/-- For a fixed unit vector at c, the parallel contacts on the unit circle consist
of the contact itself and its antipode. This also counts parallel center directions
at a fixed mark by interchanging the geometric roles. -/
theorem parallel_contacts (p q c : Point) (hp : dist p c=1) (hq : dist q c=1)
    (hd : determinant p q c=0) :
    p=q ∨ p= (2:ℝ) • c - q := by
  have h := parallel_unit_pairs (radius_sq p c hp) (radius_sq q c hq) hd
  rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · left
    ext i
    fin_cases i <;> simp <;> linarith
  · right
    ext i
    fin_cases i <;> simp <;> linarith

theorem pair_from_three (p a b d : Point) (ha : dist a p = 1) (hb : dist b p = 1)
    (hd : dist d p=1) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    determinant a b p ≠ 0 ∨ determinant a d p ≠ 0 := by
  by_contra! hf
  have h₁ := (parallel_contacts b a p hb ha (by unfold determinant at *; linarith only [hf.1])).resolve_left hab.symm
  have h₂ := (parallel_contacts d a p hd ha (by unfold determinant at *; linarith only [hf.2])).resolve_left had.symm
  exact hbd (h₁.trans h₂.symm)

theorem choose_companions (P : Finset Point) (p c : Point)
    (hc : ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
      dist a c=1 ∧ dist b c=1 ∧ dist d c=1 ∧
      dist a b<2 ∧ dist b d<2 ∧ dist a d<2) :
    ∃ q ∈ P, ∃ r ∈ P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ dist q c=1 ∧
      dist r c=1 ∧ determinant q r c ≠ 0 := by
  obtain ⟨a,ha,b,hb,d,hd,hab,hbd,had,ha1,hb1,hd1,hab2,hbd2,had2⟩ := hc
  by_cases h₁ : p=a
  · subst p
    exact ⟨b,hb,d,hd,hab,had,hbd,hb1,hd1,determinant_ne_zero b d c hb1 hd1 hbd hbd2⟩
  · by_cases h₂ : p=b
    · subst p
      exact ⟨a,ha,d,hd,hab.symm,hbd,had,ha1,hd1,determinant_ne_zero a d c ha1 hd1 had had2⟩
    · exact ⟨a,ha,b,hb,h₁,h₂,hab,ha1,hb1,determinant_ne_zero a b c ha1 hb1 hab hab2⟩

end OMA104Geometry
end

section
namespace OMA104Rows

variable {α β : Type*} [DecidableEq α] (P : Finset α) (C : Finset β)
    (R : α → β → Prop) [∀ p c, Decidable (R p c)]

def heavy (p : α) (T : ℕ) : Finset β :=
  (C.filter (R p)).filter fun c => T < (P.filter fun q => R q c).card

def light (p : α) (T : ℕ) : Finset β :=
  (C.filter (R p)).filter fun c => (P.filter fun q => R q c).card ≤ T

theorem heavy_mul_le (p : α) (hp : p ∈ P) (T : ℕ)
    (hcap : ∀ q ∈ P, p ≠ q → (C.filter fun c => R p c ∧ R q c).card ≤ 2) :
    (heavy P C R p T).card * T ≤ P.card * 2 := by
  classical
  let H := heavy P C R p T
  have habove : ∀ c ∈ H, T ≤ ((P.erase p).bipartiteAbove (fun c q => R q c) c).card := by
    intro c hc
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hc
    have rpc := (Finset.mem_filter.mp hr).2
    have he : ((P.erase p).filter fun q => R q c) = (P.filter fun q => R q c).erase p := by
      ext q
      simp [and_left_comm, and_comm]
    change T ≤ ((P.erase p).filter fun q => R q c).card
    rw [he, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp,rpc⟩)]
    omega
  have hbelow : ∀ q ∈ P.erase p, (H.bipartiteBelow (fun c q => R q c) q).card ≤ 2 := by
    intro q hq
    apply le_trans (Finset.card_le_card (t := C.filter fun c => R p c ∧ R q c) ?_)
      (hcap q (Finset.mem_of_mem_erase hq) (Ne.symm (Finset.ne_of_mem_erase hq)))
    intro c hc
    obtain ⟨hh,rqc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,_⟩ := Finset.mem_filter.mp hh
    obtain ⟨hcC,rpc⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hcC,rpc,rqc⟩
  exact (Finset.card_mul_le_card_mul (fun c q => R q c) habove hbelow).trans
    (Nat.mul_le_mul_right 2 (Finset.card_le_card (Finset.erase_subset p P)))

theorem many_light (p : α) (hp : p ∈ P) (T : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hT : 4 ≤ η * T)
    (hdeg : η * P.card ≤ (C.filter (R p)).card)
    (hcap : ∀ q ∈ P, p ≠ q → (C.filter fun c => R p c ∧ R q c).card ≤ 2) :
    η * P.card / 2 ≤ (light P C R p T).card := by
  classical
  let H := heavy P C R p T
  have hsum : (light P C R p T).card + H.card = (C.filter (R p)).card := by
    simpa [light, H, heavy, not_le] using
      (Finset.card_filter_add_card_filter_not (s := C.filter (R p))
        (fun c => (P.filter fun q => R q c).card ≤ T))
  have hH : (H.card : ℝ) * T ≤ (P.card : ℝ) * 2 := by
    exact_mod_cast heavy_mul_le P C R p hp T hcap
  have hHH : (H.card : ℝ)*4 ≤ η * (P.card * 2) := calc
    _ ≤ H.card*(η*T) := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    _ = η*(H.card*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hH hη
  have hsum' : ((light P C R p T).card : ℝ) + H.card = (C.filter (R p)).card := by
    exact_mod_cast hsum
  linarith only [hHH,hsum',hdeg]

/-- A set of owned rows all containing two specified marks, whose common centers
have cardinality at most two and whose light centers each carry at most T owners. -/
theorem overlap_rows [DecidableEq β] (p q : α) (T : ℕ) (S : Finset (α × β))
    (hcap : (C.filter fun c => R p c ∧ R q c).card ≤ 2)
    (hrows : ∀ z ∈ S, z.1 ∈ P ∧ z.2 ∈ C ∧ R z.1 z.2 ∧
      R p z.2 ∧ R q z.2 ∧ (P.filter fun v => R v z.2).card ≤ T) :
    S.card ≤ 2*T := by
  classical
  let K := S.image Prod.snd
  have hK : K.card ≤ 2 := by
    apply le_trans (Finset.card_le_card (t := C.filter fun c => R p c ∧ R q c) ?_) hcap
    intro c hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_,hzC,_,hzp,hzq,_⟩ := hrows z hz
    exact Finset.mem_filter.mpr ⟨hzC,hzp,hzq⟩
  have h₁ : ∀ z ∈ S, 1 ≤ (K.bipartiteAbove (fun (w : α × β) c => w.2 = c) z).card := by
    intro z hz
    apply Finset.card_pos.mpr
    exact ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,rfl⟩⟩
  have h₂ : ∀ c ∈ K, (S.bipartiteBelow (fun (w : α × β) c => w.2 = c) c).card ≤ T := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    apply le_trans (Finset.card_le_card_of_injOn Prod.fst (t := P.filter fun v => R v z.2) ?_ ?_)
      (hrows z hz).2.2.2.2.2
    · intro w hw
      obtain ⟨hwS,hc⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(hrows w hwS).1,hc ▸ (hrows w hwS).2.2.1⟩
    · intro u hu v hv heq
      have ha := (Finset.mem_filter.mp hu).2
      have hb := (Finset.mem_filter.mp hv).2
      exact Prod.ext heq (ha.trans hb.symm)
  simpa only [Nat.mul_one] using
    (Finset.card_mul_le_card_mul (fun (w : α × β) c => w.2 = c) h₁ h₂).trans
      (Nat.mul_le_mul_right T hK)

/-- Split the available directions into triples. Each triple offers two good
directions, with one fixed first choice. The retained pair labels remain injective. -/
theorem pick_pairs {γ : Type*} (G : γ → γ → Prop) (A : Finset γ) (h : ℕ)
    (hn : 3*h ≤ A.card)
    (hthree : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → G x y ∨ G x z) :
    ∃ e : Fin h × Fin 2 ↪ A, ∀ j, G (e (j,0)) (e (j,1)) := by
  classical
  have hsize : Fintype.card (Fin h × Fin 3) ≤ Fintype.card A := by
    simpa [Nat.mul_comm, Fintype.card_prod] using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsize
  let pick (j : Fin h) : Fin 3 :=
    if G (f (j,0)) (f (j,1)) then 1 else 2
  have hne (j : Fin h) : pick j ≠ 0 := by
    dsimp [pick]
    split <;> decide
  have hgood (j : Fin h) : G (f (j,0)) (f (j,pick j)) := by
    have hpair (u v : Fin 3) (huv : u ≠ v) :
        (f (j,u) : γ) ≠ (f (j,v) : γ) := by
      intro he
      exact huv (congrArg Prod.snd (f.injective (Subtype.ext he)))
    have hcases := hthree _ (f (j,0)).property _ (f (j,1)).property _ (f (j,2)).property
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
    dsimp [pick]
    split <;> tauto
  let g (u : Fin h × Fin 2) : Fin h × Fin 3 :=
    (u.1, if u.2=0 then 0 else pick u.1)
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    have hij : i=j := congrArg Prod.fst hab
    subst j
    have hv := congrArg Prod.snd hab
    fin_cases a <;> fin_cases b <;> simp [g,hne] at hv ⊢
    exact hne i hv.symm
  refine ⟨⟨fun u => f (g u), f.injective.comp hg⟩,?_⟩
  intro j
  simpa [g] using hgood j

end OMA104Rows
end

section
open scoped Classical BigOperators
open OMA104Geometry

namespace OMA104Construction

/-- Data of an owned circle row on the given set of sites. -/
structure Triple (P : Finset Point) (p : P) where
  c : Point
  q : P
  r : P
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  hu : dist (p : Point) c = 1
  hv : dist (q : Point) c = 1
  hw : dist (r : Point) c = 1
  hcoeff : determinant q r c ≠ 0

def coeff {P : Finset Point} {p : P} (u : Triple P p) (j : P) (a : Fin 2) : ℝ :=
  (if j=p then determinant u.q u.r u.c * ((p : Point) a - u.c a) else 0) +
  (if j=u.q then determinant u.r p u.c * ((u.q : Point) a - u.c a) else 0) +
  (if j=u.r then determinant p u.q u.c * ((u.r : Point) a - u.c a) else 0)

theorem owner_coeff {P : Finset Point} {p : P} (u : Triple P p) (a : Fin 2) :
    coeff u p a = determinant u.q u.r u.c * ((p : Point) a - u.c a) := by
  simp [coeff,u.pq,u.pr]

theorem points_on_circle {P : Finset Point} {p : P} (u : Triple P p) {j : P}
    (hn : ∃ a, coeff u j a ≠ 0) : dist (j : Point) u.c = 1 := by
  obtain ⟨a,ha⟩ := hn
  by_cases hp : j=p
  · simpa [hp] using u.hu
  by_cases hq : j=u.q
  · simpa [hq] using u.hv
  by_cases hr : j=u.r
  · simpa [hr] using u.hw
  simp [coeff,hp,hq,hr] at ha

theorem width_three {P : Finset Point} {p : P} (u : Triple P p) :
    (Finset.univ.filter (fun j : P => ∃ a, coeff u j a ≠ 0)).card ≤ 3 := by
  classical
  have hsub : Finset.univ.filter (fun j : P => ∃ a, coeff u j a ≠ 0) ⊆
      ({p,u.q,u.r} : Finset P) := by
    intro j hj
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hj).2
    by_contra hn
    simp at hn
    simp [coeff,hn] at ha
  exact (Finset.card_le_card hsub).trans (by simp [u.pq,u.pr,u.qr])

theorem row_derivation {P : Finset Point} {p : P} (u : Triple P p) (D : Derivation ℚ ℝ ℝ) :
    ∑ z : P × Fin 2, coeff u z.1 z.2 * D ((z.1 : Point) z.2) = 0 := by
  classical
  have single (j : P) (t : ℝ) :
      ∑ a : Fin 2, ∑ v : P,
        (if v=j then t*((j : Point) a-u.c a) else 0)*D ((v : Point) a) =
      t*(((j : Point) 0-u.c 0)*D ((j : Point) 0)+((j : Point) 1-u.c 1)*D ((j : Point) 1)) := by
    simp [ite_mul, Fin.sum_univ_two]
    ring
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [coeff, add_mul, Finset.sum_add_distrib, single]
  exact triangle_kills_velocity D p u.q u.r u.c u.hu u.hv u.hw

theorem owner_pair_det {P : Finset Point} {p : P} (u v : Triple P p)
    (h : determinant u.c v.c p ≠ 0) :
    coeff u p 0 * coeff v p 1 - coeff u p 1 * coeff v p 0 ≠ 0 := by
  simp only [owner_coeff]
  have hv := mul_ne_zero (mul_ne_zero u.hcoeff v.hcoeff) h
  convert hv using 1
  unfold determinant
  ring

theorem dense_rows (P C : Finset Point) (η : ℝ) (T h : ℕ)
    (hη : 0 ≤ η) (hT : 4 ≤ η * T) (hh : ((3*h:ℕ):ℝ) ≤ η*P.card/2)
    (hcap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (C.filter fun c => dist p c=1 ∧ dist q c=1).card ≤ 2)
    (hdeg : ∀ p ∈ P, η * P.card ≤ (C.filter fun c => dist p c=1).card)
    (htri : ∀ c ∈ C, ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
      dist a c=1 ∧ dist b c=1 ∧ dist d c=1 ∧
      dist a b<2 ∧ dist b d<2 ∧ dist a d<2) :
    ∃ W : Matrix ((P × Fin h) × Fin 2) (P × Fin 2) ℝ,
      (∀ p j, W ((p,j),0) (p,0) * W ((p,j),1) (p,1) -
        W ((p,j),0) (p,1) * W ((p,j),1) (p,0) ≠ 0) ∧
      (∀ p q : P, p ≠ q → (Finset.univ.filter (fun i : (P × Fin h) × Fin 2 =>
        (∃ a, W i (p,a) ≠ 0) ∧ (∃ b, W i (q,b) ≠ 0))).card ≤ 2*T) ∧
      (∀ D : Derivation ℚ ℝ ℝ, W.mulVec (fun z => D ((z.1 : Point) z.2)) = 0) ∧
      (∀ i, (Finset.univ.filter (fun p : P => ∃ a, W i (p,a) ≠ 0)).card ≤ 3) := by
  classical
  let R (p c : Point) := dist p c=1
  let L (p : P) := OMA104Rows.light P C R p T
  have hL {p : P} {c : Point} (h : c ∈ L p) :
      c ∈ C ∧ dist (p : Point) c=1 ∧ (P.filter fun v => R v c).card ≤ T := by
    obtain ⟨hC,hl⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hC).1,(Finset.mem_filter.mp hC).2,hl⟩
  have hchoice (p : P) : ∃ e : Fin h × Fin 2 ↪ L p, ∀ j,
      determinant (e (j,0)) (e (j,1)) p ≠ 0 := by
    apply OMA104Rows.pick_pairs (fun u v => determinant u v p ≠ 0) (L p) h
    · have hcard := hh.trans (OMA104Rows.many_light P C R p p.property T η hη hT
          (hdeg p p.property) (hcap p p.property))
      exact_mod_cast hcard
    · intro a ha b hb d hd hab had hbd
      exact pair_from_three p a b d ((dist_comm ..).trans (hL ha).2.1)
        ((dist_comm ..).trans (hL hb).2.1) ((dist_comm ..).trans (hL hd).2.1) hab had hbd
  choose E hE using hchoice
  let center (i : (P × Fin h) × Fin 2) : Point := E i.1.1 (i.1.2,i.2)
  have hcent (i : (P × Fin h) × Fin 2) : center i ∈ L i.1.1 := (E _ _).property
  have htr (i : (P × Fin h) × Fin 2) : ∃ u : Triple P i.1.1, u.c=center i := by
    have hm := hL (hcent i)
    obtain ⟨q,hq,r,hr,hpq,hpr,hqr,hv,hw,hdet⟩ :=
      choose_companions P i.1.1 (center i) (htri _ hm.1)
    exact ⟨⟨center i,⟨q,hq⟩,⟨r,hr⟩,
      fun h => hpq (congrArg Subtype.val h), fun h => hpr (congrArg Subtype.val h),
      fun h => hqr (congrArg Subtype.val h), hm.2.1,hv,hw,hdet⟩,rfl⟩
  choose U hU using htr
  let W : Matrix ((P × Fin h) × Fin 2) (P × Fin 2) ℝ :=
    fun i z => coeff (U i) z.1 z.2
  refine ⟨W,?_,?_,?_,?_⟩
  · intro p j
    apply owner_pair_det
    rw [hU,hU]
    exact hE p j
  · intro p q hpq
    let B := Finset.univ.filter (fun i : (P × Fin h) × Fin 2 =>
      (∃ a, W i (p,a) ≠ 0) ∧ (∃ b, W i (q,b) ≠ 0))
    let F (i : (P × Fin h) × Fin 2) : Point × Point := (i.1.1,center i)
    have hinj : Function.Injective F := by
      rintro ⟨⟨p,j⟩,a⟩ ⟨⟨q,k⟩,b⟩ hab
      have hp : p=q := Subtype.ext (congrArg Prod.fst hab)
      subst q
      have hj : (j,a)=(k,b) := (E p).injective (Subtype.ext (congrArg Prod.snd hab))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
      rfl
    change B.card ≤ 2*T
    rw [← Finset.card_image_of_injective B hinj]
    apply OMA104Rows.overlap_rows P C R p q T (B.image F)
      (hcap _ p.property _ q.property (fun eq => hpq (Subtype.ext eq)))
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp',hq'⟩ := (Finset.mem_filter.mp hi).2
    have hpC := points_on_circle (U i) hp'
    have hqC := points_on_circle (U i) hq'
    rw [hU] at hpC hqC
    have hmem := hL (hcent i)
    exact ⟨i.1.1.property,hmem.1,hmem.2.1,hpC,hqC,hmem.2.2⟩
  · intro D
    funext i
    exact row_derivation (U i) D
  · exact fun i => width_three (U i)

end OMA104Construction
end

section
open scoped BigOperators Matrix
open Finset Matrix Unitary

namespace Erdos104Rank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_sq_le_rank_mul_trace_mul_self
    (G : Matrix ι ι ℝ) (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank : ℝ) * (G * G).trace := by
  classical
  have hsq : (G * G).trace = ∑ i, (hG.eigenvalues i)^2 := by
    conv_lhs => rw [hG.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
      trace_mul_cycle, coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [pow_two]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) hG.eigenvalues
  have h1 : ∀ i, (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * hG.eigenvalues i =
      hG.eigenvalues i := by
    intro i
    by_cases hi : hG.eigenvalues i = 0 <;> simp [hi]
  have h2 : ∀ i, (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0)^2 =
      (if hG.eigenvalues i ≠ 0 then (1 : ℝ) else 0) := by
    intro i
    split <;> norm_num
  simp only [h1, h2] at hc
  rw [Finset.sum_boole] at hc
  rw [hsq, hG.trace_eq_sum_eigenvalues, hG.rank_eq_card_non_zero_eigs]
  simpa [Fintype.card_subtype] using hc

theorem gram_trace_sq_le_rank_mul_frobenius_sq
    {κ : Type*} [Fintype κ] (W : Matrix κ ι ℝ) :
    (Wᵀ * W).trace ^ 2 ≤ (W.rank : ℝ) *
      ∑ i, ∑ j, ((Wᵀ * W) i j) ^ 2 := by
  have hsym : (Wᵀ * W).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_self W
  have hh : ∀ i j, (Wᵀ * W) j i = (Wᵀ * W) i j := by
    intro i j
    simp [Matrix.mul_apply, mul_comm]
  have h := trace_sq_le_rank_mul_trace_mul_self (Wᵀ * W) hsym
  rw [Matrix.rank_transpose_mul_self] at h
  convert h using 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [sq, Matrix.mul_apply] using congrArg (fun a => (Wᵀ * W) i j * a) (hh i j).symm

end Erdos104Rank
end

section
open scoped BigOperators
open Finset

namespace Erdos104Rank

variable {ρ ι κ : Type*} [Fintype ρ] [Fintype ι] [Fintype κ]

/-- Squared sum controlled by the size of a supplied common support. -/
theorem sum_sq_le_overlap {t : ℕ} (s : Finset ρ) (u : ρ → ℝ)
    (hcard : s.card ≤ t) (hzero : ∀ r ∉ s, u r = 0) :
    (∑ r, u r)^2 ≤ (t : ℝ) * ∑ r, u r ^ 2 := by
  classical
  have hs : ∑ r ∈ s, u r = ∑ r, u r :=
    Finset.sum_subset (Finset.subset_univ s) (fun r _ hr => hzero r hr)
  have hs2 : ∑ r ∈ s, u r ^ 2 = ∑ r, u r ^ 2 :=
    Finset.sum_subset (Finset.subset_univ s) (fun r _ hr => by simp [hzero r hr])
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_one, hs, hs2] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (Finset.sum_nonneg fun i _ => sq_nonneg (u i)))

private theorem sumRotate (f : ι → κ → ρ → ℝ) :
    (∑ a, ∑ b, ∑ r, f a b r) = ∑ r, ∑ a, ∑ b, f a b r := by
  calc
    _ = ∑ a, ∑ r, ∑ b, f a b r := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The squared Frobenius norm of one off-diagonal Gram block. -/
theorem gram_block_le_overlap {t : ℕ} (s : Finset ρ)
    (u : ρ → ι → ℝ) (v : ρ → κ → ℝ) (hcard : s.card ≤ t)
    (hzero : ∀ r ∉ s, ∀ a b, u r a * v r b = 0) :
    (∑ a, ∑ b, (∑ r, u r a * v r b)^2) ≤
      (t : ℝ) * ∑ r, (∑ a, u r a ^ 2) * ∑ b, v r b ^ 2 := by
  classical
  calc
    _ ≤ ∑ a, ∑ b, (t : ℝ) * ∑ r, (u r a * v r b)^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact sum_sq_le_overlap s _ hcard (fun r hr => hzero r hr a b)
    _ = (t : ℝ) * ∑ a, ∑ b, ∑ r, u r a ^ 2 * v r b ^ 2 := by
      simp_rw [Finset.mul_sum, mul_pow]
    _ = (t : ℝ) * ∑ r, ∑ a, ∑ b, u r a ^ 2 * v r b ^ 2 := by
      rw [sumRotate (fun a b r => u r a ^ 2 * v r b ^ 2)]
    _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- For any normalized row supported on at most three blocks, its ordered
cross-products have mass at most two thirds. -/
theorem row_cross_sum_le_two_thirds [DecidableEq ι] (s : Finset ι) (w : ι → ℝ)
    (hsize : s.card ≤ 3) (hzero : ∀ i ∉ s, w i = 0) (hone : ∑ i, w i = 1) :
    (∑ i, ∑ j ∈ univ.erase i, w i * w j) ≤ 2 / 3 := by
  classical
  have hbound := sum_sq_le_overlap s w hsize hzero
  rw [hone] at hbound
  have hterm (i : ι) :
      (∑ j ∈ univ.erase i, w i * w j) + w i ^ 2 = w i := by
    calc
      _ = ∑ j, w i * w j := by
        simpa only [pow_two] using
          (Finset.sum_erase_add (univ : Finset ι) (fun j => w i * w j) (mem_univ i))
      _ = _ := by rw [← Finset.mul_sum, hone, mul_one]
  have hsplit :
      (∑ i, ∑ j ∈ univ.erase i, w i * w j) + ∑ i, w i ^ 2 = 1 := by
    rw [← Finset.sum_add_distrib]
    simpa only [hterm] using hone
  norm_num at hbound
  linarith

/-- Total off-diagonal mass of the Gram matrix of a row-normalized block
matrix, under the row-width and column-overlap assumptions. -/
theorem gram_off_diagonal_mass {J : Type*} [Fintype J] [DecidableEq J]
    (w : ρ → J → ι → ℝ) (S : ρ → Finset J) (T : J → J → Finset ρ) {t : ℕ}
    (width : ∀ r, (S r).card ≤ 3)
    (rowZero : ∀ r j, j ∉ S r → ∀ a, w r j a = 0)
    (normRow : ∀ r, ∑ j, ∑ a, (w r j a)^2 = 1)
    (overlap : ∀ j l, j ≠ l → (T j l).card ≤ t)
    (pairZero : ∀ j l, j ≠ l → ∀ r ∉ T j l, ∀ a b, w r j a * w r l b = 0) :
    (∑ j, ∑ l ∈ univ.erase j, ∑ a, ∑ b, (∑ r, w r j a * w r l b)^2) ≤
      (t : ℝ) * (Fintype.card ρ : ℝ) * (2 / 3) := by
  classical
  let x (r : ρ) (j : J) := ∑ a, (w r j a)^2
  have hr (r : ρ) : (∑ j, ∑ l ∈ univ.erase j, x r j * x r l) ≤ (2/3 : ℝ) :=
    row_cross_sum_le_two_thirds (S r) (x r) (width r)
      (fun j hj => by simp [x, rowZero r j hj]) (normRow r)
  have hp (j l : J) (h : j ≠ l) :=
    gram_block_le_overlap (T j l) (fun r => w r j) (fun r => w r l)
      (overlap j l h) (pairZero j l h)
  have hswap (j : J) :
      (∑ l ∈ univ.erase j, ∑ r, x r j * x r l) =
        ∑ r, ∑ l ∈ univ.erase j, x r j * x r l := Finset.sum_comm
  calc
    _ ≤ ∑ j, ∑ l ∈ univ.erase j, (t : ℝ) * ∑ r, x r j * x r l := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l hlj
      exact hp j l (Finset.ne_of_mem_erase hlj).symm
    _ = (t : ℝ) * ∑ j, ∑ l ∈ univ.erase j, ∑ r, x r j * x r l := by
      simp_rw [Finset.mul_sum]
    _ = (t : ℝ) * ∑ r, ∑ j, ∑ l ∈ univ.erase j, x r j * x r l := by
      simp_rw [hswap]
      congr 1
      exact Finset.sum_comm
    _ ≤ (t : ℝ) * ∑ _ : ρ, (2/3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hr r) (by positivity)
    _ = _ := by simp [mul_assoc]

end Erdos104Rank
end

section
open scoped BigOperators Matrix
open Finset Matrix

namespace Erdos104Rank

private theorem split_blocks {J : Type*} [Fintype J] [DecidableEq J]
    (f : (J × Fin 2) → (J × Fin 2) → ℝ) :
    (∑ i, ∑ b, f i b) =
      (∑ j, ∑ a : Fin 2, ∑ b : Fin 2, f (j,a) (j,b)) +
        ∑ j, ∑ l ∈ univ.erase j, ∑ a : Fin 2, ∑ b : Fin 2, f (j,a) (l,b) := by
  simp_rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (f := fun a l => ∑ b : Fin 2, f (j,a) (l,b)), add_comm]
  exact (Finset.sum_erase_add _ (fun l => ∑ a : Fin 2, ∑ b : Fin 2, f (j,a) (l,b)) (mem_univ j)).symm

/-- Exact whitening endgame. The two columns within every block are orthonormal;
every row has squared length at most 4/h, with finite overlap between blocks. -/
theorem rank_defect_of_whitened
    {ρ J : Type*} [Fintype ρ] [Fintype J] [DecidableEq J]
    (W : Matrix ρ (J × Fin 2) ℝ) (T : J → J → Finset ρ)
    {h : ℝ} (hh : 0 < h) {t : ℕ}
    (unitCol : ∀ j a, (∑ r, W r (j,a)^2) = 1)
    (orthCol : ∀ j, (∑ r, W r (j,0) * W r (j,1)) = 0)
    (rowMass : ∀ r, (∑ j, ∑ a, W r (j,a)^2) ≤ 4/h)
    (overlap : ∀ j l, j ≠ l → (T j l).card ≤ t)
    (pairZero : ∀ j l, j ≠ l → ∀ r ∉ T j l, ∀ a b, W r (j,a) * W r (l,b) = 0) :
    (2*(Fintype.card J : ℝ) - (W.rank : ℝ))*h ≤ 8*(t : ℝ)*(Fintype.card J : ℝ) := by
  classical
  let n : ℝ := Fintype.card J
  let G := Wᵀ * W
  let x (r : ρ) (j : J) := ∑ a, W r (j,a)^2
  have hxn (r : ρ) (j : J) : 0 ≤ x r j := Finset.sum_nonneg fun a _ => sq_nonneg _
  have g (j l : J) (a b : Fin 2) : G (j,a) (l,b) = ∑ r, W r (j,a)*W r (l,b) := rfl
  have gd (j : J) (a : Fin 2) : G (j,a) (j,a) = 1 := by
    simpa only [g, sq] using unitCol j a
  have go (j : J) : G (j,0) (j,1) = 0 := by simpa only [g] using orthCol j
  have gor (j : J) : G (j,1) (j,0) = 0 := by
    rw [g]
    simpa only [mul_comm] using orthCol j
  have hs : G.trace = 2*n := by
    change (∑ i : J × Fin 2, G i i) = _
    simp [gd, n, mul_comm]
  have hd : (∑ j, ∑ a : Fin 2, ∑ b : Fin 2, G (j,a) (j,b)^2) = 2*n := by
    simp [Fin.sum_univ_two, gd, go, gor, n, mul_comm] <;> ring
  have hxsum : (∑ r, ∑ j, x r j) = 2*n := by
    calc
      _ = ∑ j, ∑ r, x r j := Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ r, W r (j,a)^2 := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by simp [unitCol, n, mul_comm]
  have hrow (r : ρ) : (∑ j, ∑ l ∈ univ.erase j, x r j * x r l) ≤
      (4/h) * ∑ j, x r j := by
    calc
      _ ≤ ∑ j, ∑ l, x r j * x r l := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro l _ _
        exact mul_nonneg (hxn _ _) (hxn _ _)
      _ = (∑ j, x r j) * (∑ j, x r j) := by simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (rowMass r) (Finset.sum_nonneg fun j _ => hxn _ _)
  have hswap (j : J) : (∑ l ∈ univ.erase j, ∑ r, x r j * x r l) =
      ∑ r, ∑ l ∈ univ.erase j, x r j * x r l := Finset.sum_comm
  have ho : (∑ j, ∑ l ∈ univ.erase j, ∑ a : Fin 2, ∑ b : Fin 2, G (j,a) (l,b)^2) ≤
      (t : ℝ)*(4/h)*(2*n) := by
    calc
      _ ≤ ∑ j, ∑ l ∈ univ.erase j, (t : ℝ) * ∑ r, x r j * x r l := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro l hl
        have hjl := (Finset.ne_of_mem_erase hl).symm
        exact gram_block_le_overlap (T j l) (fun r => fun a => W r (j,a))
          (fun r => fun b => W r (l,b)) (overlap j l hjl) (pairZero j l hjl)
      _ = (t : ℝ)* ∑ j, ∑ r, ∑ l ∈ univ.erase j, x r j * x r l := by
        simp_rw [← hswap, Finset.mul_sum]
      _ = (t : ℝ)* ∑ r, ∑ j, ∑ l ∈ univ.erase j, x r j * x r l := by
        congr 1
        exact Finset.sum_comm
      _ ≤ (t : ℝ) * ∑ r, (4/h)* ∑ j, x r j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hrow r) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, hxsum, mul_assoc]
  have hsum : (∑ i, ∑ b, G i b^2) ≤ 2*n + (t : ℝ)*(4/h)*(2*n) := by
    rw [split_blocks (fun i b => G i b^2), hd]
    exact add_le_add le_rfl ho
  have hrank := gram_trace_sq_le_rank_mul_frobenius_sq W
  change G.trace ^ 2 ≤ (W.rank : ℝ) * ∑ i, ∑ b, G i b ^ 2 at hrank
  rw [hs] at hrank
  have hrl : (W.rank : ℝ) ≤ 2*n := by
    have hh' := W.rank_le_card_width
    simp only [Fintype.card_prod, Fintype.card_fin] at hh'
    dsimp [n]
    norm_cast
    omega
  by_cases hn : n = 0
  · change (2*n - W.rank) * h ≤ 8*(t:ℝ)*n
    rw [hn] at hrl ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) W.rank) hh.le]
  · have hn' : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
    have hm : (2*n)*(2*n) ≤ (W.rank*(1+(t:ℝ)*(4/h)))*(2*n) := by
      nlinarith only [hrank.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg W.rank))]
    have hcut := le_of_mul_le_mul_right hm (by positivity : 0 < 2*n)
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hhcut := mul_le_mul_of_nonneg_right hcut hh.le
    field_simp at hhcut
    change (2*n - W.rank) * h ≤ 8*(t:ℝ)*n
    nlinarith only [hhcut, mul_le_mul_of_nonneg_right hrl ht]

end Erdos104Rank
end

section
open Finset
open scoped BigOperators
namespace H2Weights
abbrev Rows (J : Type*) (h : ℕ) := (J × Fin h) × Fin 2

variable {J R : Type*} [Fintype J] [Fintype R]

def mass (B : J → R → R → ℝ) (w : R → ℝ) (j : J) (i : R) : ℝ :=
  ∑ s, B j i s * w i * w s

def total (B : J → R → R → ℝ) (w : R → ℝ) (j : J) : ℝ := ∑ i, mass B w j i

noncomputable def halfAt [DecidableEq R] (w : R → ℝ) (i r : R) : ℝ :=
  if r = i then w r / 2 else w r

omit [Fintype J] in
lemma halve_total [DecidableEq R] (B : J → R → R → ℝ) (w : R → ℝ)
    (symm : ∀ j i s, B j i s = B j s i) (diag : ∀ j i, B j i i = 0)
    (j : J) (i : R) :
    total B (halfAt w i) j = total B w j - mass B w j i := by
  classical
  have step (r s : R) :
      B j r s * halfAt w i r * halfAt w i s =
      B j r s * w r * w s - (if r = i then (B j r s * w r * w s)/2 else 0)
      - (if s = i then (B j s r * w s * w r)/2 else 0) := by
    by_cases hr : r = i <;> by_cases hs : s = i
    · subst r; subst s; simp [halfAt, diag]
    · subst r; simp [halfAt, hs]; ring
    · subst s; simp [halfAt, hr]; rw [symm j i r]; ring
    · simp [halfAt, hr, hs]
  simp only [total, mass, step, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.sum_div]
  ring

lemma owner_lower {h : ℕ} (B : J → Rows J h → Rows J h → ℝ)
    (hn : ∀ j i s, 0 ≤ B j i s)
    (_ho : ∀ j (b : Fin h), 0 < B j ((j,b),0) ((j,b),1))
    (w : Rows J h → ℝ) (hw : ∀ r, 0 < w r) (j : J) (b : Fin h) :
    B j ((j,b),0) ((j,b),1) * w ((j,b),0) * w ((j,b),1) ≤ total B w j := by
  have nn (i s) : 0 ≤ B j i s * w i * w s :=
    mul_nonneg (mul_nonneg (hn j i s) (hw i).le) (hw s).le
  exact (Finset.single_le_sum (f := fun s => B j ((j,b),0) s * w ((j,b),0) * w s)
    (fun s _ => nn _ s) (mem_univ ((j,b),1))).trans
    (Finset.single_le_sum (f := mass B w j)
      (fun r _ => sum_nonneg fun s _ => nn r s) (mem_univ ((j,b),0)))

lemma log_lower {h : ℕ} (B : J → Rows J h → Rows J h → ℝ)
    (hn : ∀ j i s, 0 ≤ B j i s)
    (ho : ∀ j (b : Fin h), 0 < B j ((j,b),0) ((j,b),1))
    (w : Rows J h → ℝ) (hw : ∀ r, 0 < w r) :
    (∑ j, ∑ b : Fin h, Real.log (B j ((j,b),0) ((j,b),1))) ≤
    (h:ℝ) * (∑ j, Real.log (total B w j)) - ∑ r, Real.log (w r) := by
  have cell (j : J) (b : Fin h) :
      Real.log (B j ((j,b),0) ((j,b),1)) ≤
      Real.log (total B w j) - (Real.log (w ((j,b),0)) + Real.log (w ((j,b),1))) := by
    have hp := Real.log_le_log (mul_pos (mul_pos (ho j b) (hw _)) (hw _)) (owner_lower B hn ho w hw j b)
    rw [Real.log_mul (mul_pos (ho j b) (hw _)).ne' (hw _).ne',
        Real.log_mul (ho j b).ne' (hw _).ne'] at hp
    linarith
  calc
    _ ≤ ∑ j, ∑ b : Fin h, (Real.log (total B w j) -
        (Real.log (w ((j,b),0)) + Real.log (w ((j,b),1)))) :=
      sum_le_sum fun j _ => sum_le_sum fun b _ => cell j b
    _ = _ := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, sum_sub_distrib,
        Finset.mul_sum, nsmul_eq_mul]

lemma log_half_sum [DecidableEq R] (w : R → ℝ) (hw : ∀ i, 0 < w i) (i : R) :
    (∑ r, Real.log (halfAt w i r)) = (∑ r, Real.log (w r)) - Real.log 2 := by
  classical
  have eqn (r : R) : Real.log (halfAt w i r) =
      Real.log (w r) - (if r = i then Real.log 2 else 0) := by
    by_cases hr : r = i
    · subst r; simp [halfAt,Real.log_div (hw i).ne' (by norm_num : (2:ℝ) ≠ 0)]
    · simp [halfAt,hr]
  simp [eqn, Finset.sum_sub_distrib]

/-- Positive row weights whose per-row sum of block leverage scores is at most 4/h.
    B consists of the squares of within-block 2×2 minors. -/
theorem exists_weights {h : ℕ} (hh : 0 < h)
    (B : J → Rows J h → Rows J h → ℝ)
    (hn : ∀ j i s, 0 ≤ B j i s)
    (hs : ∀ j i s, B j i s = B j s i)
    (hd : ∀ j i, B j i i = 0)
    (ho : ∀ j (b : Fin h), 0 < B j ((j,b),0) ((j,b),1)) :
    ∃ w : Rows J h → ℝ, (∀ r, 0 < w r) ∧
      (∀ j, 0 < total B w j) ∧
      ∀ i, (∑ j, (2 * mass B w j i / total B w j)) ≤ 4/(h:ℝ) := by
  classical
  let Pos := {w : Rows J h → ℝ // ∀ i, 0 < w i}
  let _ : Nonempty Pos := ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩⟩
  let cost (u : Pos) := (h:ℝ) * (∑ j, Real.log (total B u.val j)) - ∑ i, Real.log (u.val i)
  have hb : BddBelow (Set.range cost) := by
    refine ⟨∑ j, ∑ b : Fin h, Real.log (B j ((j,b),0) ((j,b),1)), ?_⟩
    rintro y ⟨u,rfl⟩
    exact log_lower B hn ho u.val u.property
  obtain ⟨z,hz,hnear⟩ := exists_lt_of_csInf_lt (s := Set.range cost)
    (Set.range_nonempty cost) (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1))
  obtain ⟨u,rfl⟩ := hz
  have near (v : Pos) : cost u - 1 ≤ cost v := by
    linarith [csInf_le hb (Set.mem_range_self v)]
  have pos (v : Pos) (j : J) : 0 < total B v.val j :=
    (mul_pos (mul_pos (ho j ⟨0,hh⟩) (v.property _)) (v.property _)).trans_le
      (owner_lower B hn ho v.val v.property j ⟨0,hh⟩)
  refine ⟨u.val, u.property, pos u, ?_⟩
  intro i
  let v : Pos := ⟨halfAt u.val i, fun r => by
    dsimp [halfAt]; split
    · exact div_pos (u.property _) (by norm_num)
    · exact u.property _⟩
  have hj (j : J) : Real.log (total B v.val j) - Real.log (total B u.val j)
      ≤ -(mass B u.val j i / total B u.val j) := by
    rw [← Real.log_div (pos v j).ne' (pos u j).ne']
    have ht : total B v.val j = total B u.val j - mass B u.val j i :=
      halve_total B u.val hs hd j i
    apply (Real.log_le_sub_one_of_pos (div_pos (pos v j) (pos u j))).trans
    rw [ht,sub_div,div_self (pos u j).ne']; linarith
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at sumle
  have nc := near v
  change (h:ℝ)*_ - _ - 1 ≤ (h:ℝ) * _ - ∑ r, Real.log (halfAt u.val i r) at nc
  rw [log_half_sum u.val u.property i] at nc
  have hr : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have small := mul_le_mul_of_nonneg_left sumle hr.le
  have logtwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum, le_div_iff₀ hr]
  linarith


end H2Weights
end

section
open scoped BigOperators
open Finset

namespace Erdos104Rank

variable {ρ : Type*} [Fintype ρ]

private theorem lin_sq_sum (u v : ρ → ℝ) (a b : ℝ) :
    (∑ r, (a*u r + b*v r)^2) =
    a^2*(∑ r, u r^2) + (2*a*b)*(∑ r, u r*v r)+b^2*∑ r, v r^2 := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- For a pair of real columns of positive Gram determinant, some column
basis change whitens the pair. Each row's leverage is an explicit ratio
of two sums of squared two-by-two minors. Both sums use ordered row pairs. -/
theorem whiten_two_columns (u v : ρ → ℝ)
    (hpos : 0 < ∑ r, ∑ s, (u r*v s-v r*u s)^2) :
    ∃ T : Fin 2 → Fin 2 → ℝ,
      let w (r : ρ) (a : Fin 2) := u r*T 0 a + v r*T 1 a
      (∀ a, (∑ r, (w r a)^2) = 1) ∧
      (∑ r, w r 0 * w r 1) = 0 ∧
      ∀ r, w r 0 ^ 2 + w r 1 ^ 2 =
        2*(∑ s, (u r*v s-v r*u s)^2)/(∑ i, ∑ s, (u i*v s-v i*u s)^2) := by
  classical
  let U := ∑ r, u r^2
  let V := ∑ r, v r^2
  let C := ∑ r, u r*v r
  let Z := U*V-C^2
  have ds (r : ρ) : (∑ s, (u r*v s-v r*u s)^2) =
      u r^2*V - 2*(u r*v r)*C + v r^2*U := by
    have h := lin_sq_sum v u (u r) (-v r)
    rw [show (∑ i, v i*u i) = C by simp [C, mul_comm]] at h
    dsimp only [U,V]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  have dsum : (∑ r, ∑ s, (u r*v s-v r*u s)^2) = 2*Z := by
    simp_rw [ds, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ←Finset.sum_mul, ←Finset.mul_sum]
    change U*V-2*C*C+V*U=2*Z
    dsimp [Z]; ring
  have hz : 0 < Z := by linarith [dsum, hpos]
  have hu : 0 < U := by
    have hn : 0 ≤ U := Finset.sum_nonneg fun r _ => sq_nonneg _
    by_contra! he
    have e := le_antisymm he hn
    dsimp only [Z] at hz
    rw [e, zero_mul] at hz
    linarith [sq_nonneg C]
  let D := Real.sqrt U * Real.sqrt Z
  have hu' : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hd' : D ≠ 0 := mul_ne_zero hu' (Real.sqrt_pos.mpr hz).ne'
  have su : (Real.sqrt U)^2 = U := Real.sq_sqrt hu.le
  have sd : D^2 = U*Z := by dsimp [D]; rw [mul_pow, su, Real.sq_sqrt hz.le]
  let T (b a : Fin 2) : ℝ := if a = 0 then
    (if b = 0 then 1 / Real.sqrt U else 0)
    else (if b = 0 then -C/D else U/D)
  let w (r : ρ) (a : Fin 2) := u r*T 0 a + v r*T 1 a
  have w0 (r : ρ) : w r 0 = u r / Real.sqrt U := by simp [w,T,div_eq_mul_inv]
  have w1 (r : ρ) : w r 1 = ((-C)*u r + U*v r)/D := by
    simp [w,T,div_eq_mul_inv]; ring
  refine ⟨T, ?_⟩
  change (∀ a, (∑ r, (w r a)^2) = 1) ∧ _ ∧ _
  constructor
  · intro a
    fin_cases a
    · change (∑ r, w r 0 ^ 2) = 1
      simp_rw [w0, div_pow, ←Finset.sum_div, su]; exact div_self hu.ne'
    · change (∑ r, w r 1 ^ 2) = 1
      simp_rw [w1, div_pow, ←Finset.sum_div, sd]
      rw [lin_sq_sum u v (-C) U, div_eq_one_iff_eq (mul_ne_zero hu.ne' hz.ne')]
      change (-C)^2*U + 2*(-C)*U*C + U^2*V = U*Z
      dsimp [Z]; ring
  constructor
  · change (∑ r, w r 0*w r 1)=0
    simp_rw [w0,w1,div_mul_div_comm,←Finset.sum_div]
    have h : (∑ r, u r * (-(C)*u r+U*v r)) = 0 := by
      calc
        _ = ∑ r, ((-C)*u r^2+U*(u r*v r)) := by
          apply Finset.sum_congr rfl
          intro r _
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; change -C*U + U*C = 0; ring
    rw [h,zero_div]
  · intro r
    change w r 0^2 + w r 1^2 = _
    rw [w0,w1,div_pow,div_pow,su,sd,dsum,ds]
    field_simp [hu.ne', hz.ne']
    dsimp [Z]
    ring

/-- Weighted, coefficient-form interface. The numerator counts all determinants
involving r in their first slot; the denominator counts every ordered pair. -/
theorem whiten_weighted_pair (A : ρ → Fin 2 → ℝ) (weight : ρ → ℝ)
    (hn : ∀ r, 0 ≤ weight r)
    (hpos : 0 < ∑ i, ∑ s, (A i 0*A s 1-A i 1*A s 0)^2*weight i*weight s) :
    ∃ T : Fin 2 → Fin 2 → ℝ,
      let w (r : ρ) (a : Fin 2) := Real.sqrt (weight r) * ∑ b, A r b*T b a
      (∀ a, (∑ r, (w r a)^2) = 1) ∧ (∑ r, w r 0*w r 1) = 0 ∧
      ∀ r, w r 0^2 + w r 1^2 =
        2*(∑ s, (A r 0*A s 1-A r 1*A s 0)^2*weight r*weight s) /
          (∑ i, ∑ s, (A i 0*A s 1-A i 1*A s 0)^2*weight i*weight s) := by
  classical
  let u (r : ρ) := Real.sqrt (weight r) * A r 0
  let v (r : ρ) := Real.sqrt (weight r) * A r 1
  have hm (r s : ρ) : (u r*v s-v r*u s)^2 =
      (A r 0*A s 1-A r 1*A s 0)^2*weight r*weight s := by
    have hfac : u r*v s-v r*u s =
        (A r 0*A s 1-A r 1*A s 0)*Real.sqrt (weight r)*Real.sqrt (weight s) := by
      dsimp [u,v]; ring
    rw [hfac, mul_pow, mul_pow, Real.sq_sqrt (hn r), Real.sq_sqrt (hn s)]
  obtain ⟨T,huv⟩ := whiten_two_columns u v (by simpa only [hm] using hpos)
  refine ⟨T, ?_⟩
  have hw (r : ρ) (a : Fin 2) :
      Real.sqrt (weight r) * (∑ b, A r b*T b a) = u r * T 0 a + v r * T 1 a := by
    simp only [Fin.sum_univ_two, u, v]; ring
  simpa only [hw, hm] using huv

end Erdos104Rank
end

section
open Finset Matrix
open scoped BigOperators
namespace H2BlockMap

variable {R J E : Type*} [Fintype R] [Fintype J] [Fintype E]
noncomputable def transform (A : Matrix R (J × E) ℝ) (v : R → ℝ)
    (T : J → Matrix E E ℝ) : Matrix R (J × E) ℝ :=
  Matrix.of fun r c => v r * ∑ b, A r (c.1,b) * T c.1 b c.2

theorem rank_transform_le (A : Matrix R (J × E) ℝ) (v : R → ℝ)
    (T : J → Matrix E E ℝ) : (transform A v T).rank ≤ A.rank := by
  classical
  let B : Matrix (J×E) (J×E) ℝ := Matrix.of fun i c =>
    if i.1 = c.1 then T c.1 i.2 c.2 else 0
  have mat : transform A v T = Matrix.diagonal v * (A * B) := by
    ext r c
    rcases c with ⟨j,a⟩
    simp [transform, Matrix.diagonal_apply, ite_mul, Matrix.mul_apply, B,
      Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]
  rw [mat]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

omit [Fintype R] [Fintype J] in
theorem zero_transform (A : Matrix R (J × E) ℝ) (v : R → ℝ)
    (T : J → Matrix E E ℝ) (r : R) (j : J) (h : ∀ b, A r (j,b) = 0) (a : E) :
    transform A v T r (j,a) = 0 := by simp [transform,h]

end H2BlockMap
end

section
namespace OMA104Glue
open scoped Classical
open Matrix

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Row (J : Type) (h : ℕ) := (J × Fin h) × Fin 2
abbrev Mat (J : Type) (h : ℕ) := Matrix (Row J h) (J × Fin 2) ℝ

def OwnerPairs {J : Type} {h : ℕ} (A : Mat J h) : Prop :=
  ∀ j i, A ((j,i),0) (j,0) * A ((j,i),1) (j,1) -
    A ((j,i),0) (j,1) * A ((j,i),1) (j,0) ≠ 0

def PairOverlap {J : Type} [Fintype J] {h : ℕ} (A : Mat J h) (t : ℕ) : Prop :=
  ∀ j l : J, j ≠ l →
    (Finset.univ.filter fun r : Row J h =>
      (∃ a, A r (j,a) ≠ 0) ∧ (∃ b, A r (l,b) ≠ 0)).card ≤ t

abbrev PairCap (P C : Finset Point) : Prop :=
  ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
    (C.filter (fun c => dist p₁ c = 1 ∧ dist p₂ c = 1)).card ≤ 2

abbrev MinDegree (P C : Finset Point) (η : ℝ) : Prop :=
  ∀ p ∈ P, η * (P.card : ℝ) ≤ (C.filter (fun c => dist p c = 1)).card

abbrev Triangles (P C : Finset Point) : Prop :=
  ∀ c ∈ C, ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
    p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
    dist p₁ c = 1 ∧ dist p₂ c = 1 ∧ dist p₃ c = 1 ∧
    dist p₁ p₂ < 2 ∧ dist p₂ p₃ < 2 ∧ dist p₁ p₃ < 2

def DenseRows : Prop :=
  ∀ (P C : Finset Point) (η : ℝ) (T h : ℕ), 0 ≤ η → 4 ≤ η * T →
    ((3*h : ℕ) : ℝ) ≤ η * P.card / 2 →
    PairCap P C → MinDegree P C η → Triangles P C →
    ∃ A : Mat (↥P) h, OwnerPairs A ∧ PairOverlap A (2*T) ∧
      ∀ δ : Derivation ℚ ℝ ℝ, A *ᵥ (fun j : P × Fin 2 => δ (j.1.val j.2)) = 0

def OwnerRank : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (h t : ℕ) (A : Mat J h), 0 < h →
    OwnerPairs A → PairOverlap A t →
    (2 * (Fintype.card J : ℝ) - A.rank) * h ≤ 8 * t * Fintype.card J

/-- The exact upstream statement after unfolding the definition H2. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ D N : ℕ,
    ∀ P C : Finset Point, N ≤ P.card →
      η * (P.card : ℝ) ^ 2 < (C.card : ℝ) →
      PairCap P C → MinDegree P C η → Triangles P C →
      ∀ x : Fin (D + 1) → ℝ, (∀ i, ∃ p ∈ P, x i = p 0 ∨ x i = p 1) →
        ∃ f : MvPolynomial (Fin (D + 1)) ℚ, f ≠ 0 ∧ MvPolynomial.aeval x f = 0

/-- Finite-dimensional rank-nullity for the matrix with two scalar columns per mark. -/
theorem rank_and_kernel {J I : Type} [Fintype J] (A : Matrix I (J × Fin 2) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 2 * Fintype.card J := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card, Nat.mul_comm] using h

theorem h2_of_rows_rank (rows : DenseRows) (rank : OwnerRank) : H2 := by
  classical
  intro η hη
  let T := ⌈4 / η⌉₊
  let D := ⌈128 * ((2*T : ℕ) : ℝ) / η⌉₊
  let N := ⌈32 / η⌉₊ + 1
  refine ⟨D, N, ?_⟩
  intro P C hN _ hcap hdeg htri
  let h := ⌊η * P.card / 6⌋₊
  have hn : 0 < (P.card : ℝ) := by
    have hp : 0 < P.card := by dsimp [N] at hN; omega
    exact_mod_cast hp
  have hsize : 32 ≤ η * (P.card : ℝ) := by
    have hh : ⌈32 / η⌉₊ ≤ P.card := by dsimp [N] at hN; omega
    have h' : (⌈32 / η⌉₊ : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hh
    have := (div_le_iff₀ hη).mp ((Nat.le_ceil (32 / η)).trans h')
    linarith
  have hT : 4 ≤ η * (T : ℝ) := by
    have := (div_le_iff₀ hη).mp (Nat.le_ceil (4 / η))
    simpa [T, mul_comm] using this
  have hup : ((3*h : ℕ) : ℝ) ≤ η * P.card / 2 := by
    have hf := Nat.floor_le (show 0 ≤ η * P.card / 6 by positivity)
    dsimp [h]; push_cast; linarith
  have hfloor : η * P.card / 6 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlarge : η * P.card ≤ 16 * (h : ℝ) := by linarith
  have hpos : 0 < h := by
    have : 0 < (h : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨A, ho, ht, hker⟩ := rows P C η T h hη.le hT hup hcap hdeg htri
  have hr := rank P h (2*T) A hpos ho ht
  let W := LinearMap.ker A.mulVecLin
  have hid : A.rank + Module.finrank ℝ W = 2 * P.card := by
    simpa [W] using rank_and_kernel A
  have hid' : (Module.finrank ℝ W : ℝ) = 2 * P.card - A.rank := by
    have he : (A.rank : ℝ) + Module.finrank ℝ W = 2 * P.card := by exact_mod_cast hid
    linarith
  have hne : 0 ≤ (Module.finrank ℝ W : ℝ) := by positivity
  have hr' : (Module.finrank ℝ W : ℝ) * h ≤ 8 * ((2*T : ℕ) : ℝ) * P.card := by
    rw [hid']; simpa using hr
  have he' := mul_le_mul_of_nonneg_left hlarge hne
  have hcancel : (Module.finrank ℝ W : ℝ) * η * P.card ≤
      128 * ((2*T : ℕ) : ℝ) * P.card := by
    calc
      _ = (Module.finrank ℝ W : ℝ) * (η * P.card) := by ring
      _ ≤ (Module.finrank ℝ W : ℝ) * (16 * (h : ℝ)) := he'
      _ = 16 * ((Module.finrank ℝ W : ℝ) * h) := by ring
      _ ≤ 16 * (8 * ((2*T : ℕ) : ℝ) * P.card) := by linarith only [hr']
      _ = _ := by ring
  have hw : Module.finrank ℝ W ≤ D := by
    have hu := (le_div_iff₀ hη).mpr ((mul_le_mul_iff_left₀ hn).mp hcancel)
    have hz : (Module.finrank ℝ W : ℝ) ≤ (D : ℝ) := hu.trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hz
  intro x hx
  refine H2Field.relation_of_motion_bound (u := fun j : P × Fin 2 => (j.1 : Point) j.2)
    W hw (fun δ => LinearMap.mem_ker.mpr (hker δ)) x ?_
  intro i
  obtain ⟨p, hp, hi | hi⟩ := hx i
  · exact ⟨(⟨p,hp⟩,0),hi⟩
  · exact ⟨(⟨p,hp⟩,1),hi⟩

theorem h2_of_owner_rank (rank : OwnerRank) : H2 := by
  apply h2_of_rows_rank _ rank
  intro P C η T h hη hT hh hcap hdeg htri
  obtain ⟨A, ho, ht, hk, _⟩ := OMA104Construction.dense_rows P C η T h hη hT hh hcap hdeg htri
  exact ⟨A, ho, ht, hk⟩

end OMA104Glue
end

section
open Finset Matrix
open scoped BigOperators Matrix
namespace H2Finish

theorem owner_rank : OMA104Glue.OwnerRank := by
  classical
  intro J _ _ h t A hh own overlap
  let det (j : J) (i s : H2Weights.Rows J h) :=
    A i (j,0) * A s (j,1) - A i (j,1) * A s (j,0)
  let B (j : J) (i s : H2Weights.Rows J h) := (det j i s)^2
  have symm (j i s) : B j i s = B j s i := by dsimp [B,det]; ring
  have diag (j i) : B j i i = 0 := by dsimp [B,det]; ring
  have owner (j : J) (b : Fin h) : 0 < B j ((j,b),0) ((j,b),1) :=
    sq_pos_of_ne_zero (own j b)
  obtain ⟨w,hw,hz,hm⟩ := H2Weights.exists_weights hh B
    (fun j i s => sq_nonneg _) symm diag owner
  have col (j : J) := Erdos104Rank.whiten_weighted_pair
    (fun r a => A r (j,a)) w (fun r => (hw r).le) (hz j)
  choose T hT using col
  let W := H2BlockMap.transform A (fun r => Real.sqrt (w r)) T
  have unitCol j a : (∑ r, W r (j,a)^2) = 1 := (hT j).1 a
  have orthCol j : (∑ r, W r (j,0) * W r (j,1)) = 0 := (hT j).2.1
  have rowMass r : (∑ j, ∑ a, W r (j,a)^2) ≤ 4/(h:ℝ) := by
    calc
      _ = ∑ j, 2 * H2Weights.mass B w j r / H2Weights.total B w j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Fin.sum_univ_two]
        exact (hT j).2.2 r
      _ ≤ _ := hm r
  let S (j l : J) := Finset.univ.filter fun r : H2Weights.Rows J h =>
      (∃ a, A r (j,a) ≠ 0) ∧ (∃ b, A r (l,b) ≠ 0)
  have zeros (j l : J) (_ : j ≠ l) (r) (hr : r ∉ S j l) (a b : Fin 2) :
      W r (j,a) * W r (l,b) = 0 := by
    by_cases first : ∃ c, A r (j,c) ≠ 0
    · have hzero (c : Fin 2) : A r (l,c) = 0 := by
        by_contra bad; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,⟨c,bad⟩⟩)
      exact mul_eq_zero_of_right _ (H2BlockMap.zero_transform A _ T r l hzero b)
    · push Not at first
      exact mul_eq_zero_of_left (H2BlockMap.zero_transform A _ T r j first a) _
  have bound := Erdos104Rank.rank_defect_of_whitened W S
    (Nat.cast_pos.mpr hh) unitCol orthCol rowMass overlap zeros
  have hle := H2BlockMap.rank_transform_le A (fun r => Real.sqrt (w r)) T
  have hle' : (W.rank : ℝ) ≤ A.rank := by exact_mod_cast hle
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hle' _) (Nat.cast_nonneg h)).trans bound
end H2Finish
end

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3.H2 := by
  exact OMA104Glue.h2_of_owner_rank H2Finish.owner_rank
