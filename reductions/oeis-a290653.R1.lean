import OMAStatements.S_oeis_a290653

/-!
A side-39 equilateral triangle admits a perfect dissection into 15 integer-sided
equilateral triangles in the exact Euclidean formulation of the statement.
The witness uses the integer oblique coordinates shared by @HainanZhao, reconstructed
from the order-15 dissection of Drápal and Hämäläinen (arXiv:0910.5199, Figure 8)
and the order-15 side data at https://www.squaring.net/tri/petts/o15/o15pett.pdf.

Each of the 24 closed cells in a subdivision by support lines is contained in a
specified tile. Pairwise separating lines certify disjoint interiors. Translation
preserves the width and orientation calculated from the three support projections.
The remaining lower-bound questions cover sizes 2 to 8 and 9 to 14.
-/

namespace OMA.R_oeis_a290653_R1

open OMA.S_oeis_a290653

/-- Coordinates in a basis of two unit vectors meeting at sixty degrees. -/
theorem oblique_chart :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ p q : ℝ × ℝ,
      dist (e p) (e q)^2 = (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 := by
  let f : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun p => WithLp.toLp 2 ![p.1+p.2/2, Real.sqrt 3*(p.2/2)]
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro k p
        ext i
        fin_cases i <;> simp <;> ring }
  let g (p : Plane) : ℝ × ℝ := (p 0-p 1/Real.sqrt 3,2*p 1/Real.sqrt 3)
  have nonzero : Real.sqrt 3 ≠ 0 := by positivity
  have left : Function.LeftInverse g f := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change (x+y/2)-Real.sqrt 3*(y/2)/Real.sqrt 3=x
      field_simp
      ring
    · change 2*(Real.sqrt 3*(y/2))/Real.sqrt 3=y
      field_simp
  have right : Function.RightInverse g f := by
    intro p
    ext i
    fin_cases i
    · change p 0-p 1/Real.sqrt 3+(2*p 1/Real.sqrt 3)/2=p 0
      ring
    · change Real.sqrt 3*((2*p 1/Real.sqrt 3)/2)=p 1
      field_simp
  let eqv := LinearEquiv.ofBijective f ⟨left.injective,right.surjective⟩
  refine ⟨eqv.toContinuousLinearEquiv,?_⟩
  intro p q
  change dist (f p) (f q)^2=_
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
  change ((p.1+p.2/2)-(q.1+q.2/2))^2 +
    (Real.sqrt 3*(p.2/2)-Real.sqrt 3*(q.2/2))^2 = _
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination ((p.2-q.2)/2)^2 * sq

/-- Barycentric parameters for three lattice-axis vertices. -/
theorem hull_parameters (a b d : ℝ) :
    convexHull ℝ {(a,b),(a+d,b),(a,b+d)} =
      {p : ℝ × ℝ | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p=(a+d*u,b+d*v)} := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rintro _ ⟨u,v,hu,hv,s,rfl⟩ _ ⟨x,y,hx,hy,t,rfl⟩ k l hk hl hkl
      refine ⟨k*u+l*x,k*v+l*y,by positivity,by positivity,?_,?_⟩
      · nlinarith [mul_nonneg hk (sub_nonneg.mpr s),mul_nonneg hl (sub_nonneg.mpr t)]
      · apply Prod.ext
        · change k*(a+d*u)+l*(a+d*x)=a+d*(k*u+l*x)
          linear_combination a*hkl
        · change k*(b+d*v)+l*(b+d*y)=b+d*(k*v+l*y)
          linear_combination b*hkl
  · rintro _ ⟨u,v,hu,hv,s,rfl⟩
    let w : Fin 3 → ℝ := ![1-u-v,u,v]
    let q : Fin 3 → ℝ × ℝ := ![(a,b),(a+d,b),(a,b+d)]
    let T : Set (ℝ × ℝ) := {(a,b),(a+d,b),(a,b+d)}
    have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      fin_cases i <;> simp [w] <;> linarith
    have sw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three,w]
      ring
    have hq (i : Fin 3) (_ : i ∈ Finset.univ) : q i ∈ convexHull ℝ T := by
      apply subset_convexHull
      fin_cases i <;> simp [q,T]
    have member := (convex_convexHull ℝ T).sum_mem hw sw hq
    have eq : (∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • q i) = (a+d*u,b+d*v) := by
      apply Prod.ext <;> simp [Fin.sum_univ_three,w,q] <;> ring
    rwa [eq] at member

/-- The sign of d determines which three closed halfplanes cut out the triangle. -/
theorem halfplanes_hull (a b d : ℝ) (hd : d≠0) :
    {p : ℝ × ℝ | if 0<d then a≤p.1 ∧ b≤p.2 ∧ p.1+p.2≤a+b+d
                          else p.1≤a ∧ p.2≤b ∧ a+b+d≤p.1+p.2} =
      convexHull ℝ {(a,b),(a+d,b),(a,b+d)} := by
  rw [hull_parameters]
  ext p
  obtain ⟨x,y⟩ := p
  by_cases pos : 0<d
  · simp only [Set.mem_ofPred_eq,if_pos pos]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      refine ⟨(x-a)/d,(y-b)/d,div_nonneg (by linarith) pos.le,
        div_nonneg (by linarith) pos.le,?_,?_⟩
      · rw [←add_div,div_le_iff₀ pos]
        linarith
      · apply Prod.ext <;> dsimp <;> field_simp <;> ring
    · rintro ⟨u,v,hu,hv,hs,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by nlinarith [mul_nonneg pos.le hu],by nlinarith [mul_nonneg pos.le hv],
        by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr hs)]⟩
  · have neg : d < 0 := by rcases lt_or_gt_of_ne hd with h|h <;> linarith
    simp only [Set.mem_ofPred_eq,if_neg pos]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      refine ⟨(x-a)/d,(y-b)/d,div_nonneg_of_nonpos (by linarith) neg.le,
        div_nonneg_of_nonpos (by linarith) neg.le,?_,?_⟩
      · rw [←add_div,div_le_iff_of_neg neg]
        linarith
      · apply Prod.ext <;> dsimp <;> field_simp <;> ring
    · rintro ⟨u,v,hu,hv,hs,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le hu],
        by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le hv],
        by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr hs)]⟩

theorem euclidean_tile (e : (ℝ × ℝ) ≃L[ℝ] Plane)
    (distSq : ∀ p q : ℝ × ℝ, dist (e p) (e q)^2 =
      (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2)
    (a b d : ℝ) (hd : d≠0) :
    IsEquilateralTriangle |d| (e '' convexHull ℝ {(a,b),(a+d,b),(a,b+d)}) := by
  have metric (u v : ℝ × ℝ)
      (eq : (u.1-v.1)^2+(u.1-v.1)*(u.2-v.2)+(u.2-v.2)^2=d^2) : dist (e u) (e v)=|d| := by
    have h := (distSq u v).trans eq
    exact (abs_of_nonneg dist_nonneg).symm.trans ((sq_eq_sq_iff_abs_eq_abs _ _).mp h)
  refine ⟨abs_pos.mpr hd, e (a,b),e (a+d,b),e (a,b+d),metric _ _ (by dsimp; ring),
    metric _ _ (by dsimp; ring),metric _ _ (by dsimp; ring),?_⟩
  change e.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

/-- The projections onto the three side normals are closed intervals, including both extrema. -/
theorem tile_projections (a b d : ℝ) :
    let S := convexHull ℝ {(a,b),(a+d,b),(a,b+d)}
    (Prod.fst '' S = Set.Icc (a+min 0 d) (a+max 0 d)) ∧
    (Prod.snd '' S = Set.Icc (b+min 0 d) (b+max 0 d)) ∧
    ((fun p : ℝ×ℝ => p.1+p.2) '' S = Set.Icc (a+b+min 0 d) (a+b+max 0 d)) := by
  let P : Set (ℝ×ℝ) := {(a,b),(a+d,b),(a,b+d)}
  have image (f : (ℝ×ℝ) →L[ℝ] ℝ) (c : ℝ)
      (h : f '' P = {c,c+d}) : f '' convexHull ℝ P = Set.Icc (c+min 0 d) (c+max 0 d) := by
    change f.toLinearMap '' convexHull ℝ P = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (f '' P) = _
    rw [h,convexHull_pair,segment_eq_uIcc]
    rcases le_total 0 d with pos|neg
    · simp [Set.uIcc_of_le (show c≤c+d by linarith),min_eq_left pos,max_eq_right pos]
    · simp [Set.uIcc_of_ge (show c+d≤c by linarith),min_eq_right neg,max_eq_left neg]
  refine ⟨image (ContinuousLinearMap.fst ℝ ℝ ℝ) a ?_,
    image (ContinuousLinearMap.snd ℝ ℝ ℝ) b ?_,
    image (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (a+b) ?_⟩
  all_goals
    ext x
    simp [P,Set.image_insert_eq,add_left_comm,add_comm]
    <;> tauto

/-- Under the three open projections each interior point goes to the open interval of
the corresponding support values. -/
theorem strict_support {S : Set (ℝ×ℝ)} {p : ℝ×ℝ} (hp : p∈interior S)
    {f : (ℝ×ℝ) →L[ℝ] ℝ} (onto : Function.Surjective f) {a b : ℝ}
    (bounds : f '' S = Set.Icc a b) : a < f p ∧ f p < b := by
  have inside := (f.isOpenMap onto).image_interior_subset S (Set.mem_image_of_mem f hp)
  rwa [bounds,interior_Icc] at inside

/-- Translating a set shifts the endpoints of any of its nonempty projection intervals. -/
theorem translate_support {S T : Set (ℝ×ℝ)} {w : ℝ×ℝ} (same : T=(fun p => p+w) '' S)
    (f : (ℝ×ℝ) →L[ℝ] ℝ) {a b c d : ℝ} (hab : a≤b)
    (source : f '' S = Set.Icc a b) (target : f '' T = Set.Icc c d) :
    c=a+f w ∧ d=b+f w := by
  have im : f '' T = (fun x => x+f w) '' (f '' S) := by
    rw [same,Set.image_image,Set.image_image]
    simp only [map_add]
  have shifted : (fun x : ℝ => x+f w) '' Set.Icc a b = Set.Icc (a+f w) (b+f w) := by
    ext x
    constructor
    · rintro ⟨z,⟨lo,hi⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨lo,hi⟩
      exact ⟨x-f w,⟨by linarith,by linarith⟩,by ring⟩
  rw [source,target,shifted] at im
  have feasible : a+f w ≤ b+f w := by linarith
  have lo0 := Set.left_mem_Icc.mpr feasible
  have hi0 := Set.right_mem_Icc.mpr feasible
  rw [←im] at lo0 hi0
  have feasible' : c≤d := le_trans lo0.1 lo0.2
  have lo := Set.left_mem_Icc.mpr feasible'
  have hi := Set.right_mem_Icc.mpr feasible'
  rw [im] at lo hi
  exact ⟨le_antisymm lo0.1 lo.1,le_antisymm hi.2 hi0.2⟩

/-- A separating support line prevents the interiors of the two closed triangles from meeting. -/
theorem separated_tiles (a b d a' b' d' : ℝ)
    (gap : a+max 0 d ≤ a'+min 0 d' ∨ a'+max 0 d' ≤ a+min 0 d ∨
      b+max 0 d ≤ b'+min 0 d' ∨ b'+max 0 d' ≤ b+min 0 d ∨
      a+b+max 0 d ≤ a'+b'+min 0 d' ∨ a'+b'+max 0 d' ≤ a+b+min 0 d) :
    Disjoint (interior (convexHull ℝ {(a,b),(a+d,b),(a,b+d)}))
      (interior (convexHull ℝ {(a',b'),(a'+d',b'),(a',b'+d')})) := by
  let fx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy := ContinuousLinearMap.snd ℝ ℝ ℝ
  let fs := fx+fy
  have sx : Function.Surjective fx := fun x => ⟨(x,0),rfl⟩
  have sy : Function.Surjective fy := fun y => ⟨(0,y),rfl⟩
  have ss : Function.Surjective fs := fun x => ⟨(x,0),show x+0=x by ring⟩
  obtain ⟨ix,iy,isum⟩ := tile_projections a b d
  obtain ⟨jx,jy,jsum⟩ := tile_projections a' b' d'
  apply Set.disjoint_left.mpr
  intro p hi hj
  rcases gap with h|h|h|h|h|h
  · exact (not_lt_of_ge h) ((strict_support hj sx jx).1.trans (strict_support hi sx ix).2)
  · exact (not_lt_of_ge h) ((strict_support hi sx ix).1.trans (strict_support hj sx jx).2)
  · exact (not_lt_of_ge h) ((strict_support hj sy jy).1.trans (strict_support hi sy iy).2)
  · exact (not_lt_of_ge h) ((strict_support hi sy iy).1.trans (strict_support hj sy jy).2)
  · exact (not_lt_of_ge h) ((strict_support hj ss jsum).1.trans (strict_support hi ss isum).2)
  · exact (not_lt_of_ge h) ((strict_support hi ss isum).1.trans (strict_support hj ss jsum).2)

/-- The three lower support values and one upper support value distinguish the signed
side length, so they detect both the size and the orientation under translation. -/
theorem translated_tiles (a b d a' b' d' : ℝ) (w : ℝ×ℝ)
    (same : convexHull ℝ {(a',b'),(a'+d',b'),(a',b'+d')} =
      (fun p => p+w) '' convexHull ℝ {(a,b),(a+d,b),(a,b+d)}) : d=d' := by
  let fx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy := ContinuousLinearMap.snd ℝ ℝ ℝ
  let fs := fx+fy
  obtain ⟨ix,iy,isum⟩ := tile_projections a b d
  obtain ⟨jx,jy,jsum⟩ := tile_projections a' b' d'
  have ordered (s : ℝ) : s+min 0 d ≤ s+max 0 d :=
    add_le_add_right (le_trans (min_le_left _ _) (le_max_left _ _)) _
  obtain ⟨lx,hx⟩ := translate_support same fx (ordered a) ix jx
  obtain ⟨ly,_⟩ := translate_support same fy (ordered b) iy jy
  obtain ⟨ls,_⟩ := translate_support same fs (ordered (a+b)) isum jsum
  change a'+b'+min 0 d' = a+b+min 0 d + (fx w+fy w) at ls
  have total (z : ℝ) : min 0 z + max 0 z = z := by
    rcases le_total 0 z with pos|neg
    · simp [min_eq_left pos,max_eq_right pos]
    · simp [min_eq_right neg,max_eq_left neg]
  linarith [total d,total d']

/-- Certificate for the fifteen triangles with the oblique coordinates published on the team board.
All comparisons are exact. Each leaf of the subdivision gives a specific covering triangle. -/
theorem side39_data :
    ∃ t : Fin 15 → ℤ × ℤ × ℤ,
      (∀ i, (t i).2.2 ≠ 0) ∧ Function.Injective (fun i => (t i).2.2) ∧
      (∀ i, let (a,b,d) := t i
        0 ≤ a+min 0 d ∧ 0 ≤ b+min 0 d ∧ a+b+max 0 d ≤ 39) ∧
      (∀ i j, i ≠ j →
        let (a,b,d) := t i
        let (a',b',d') := t j
        a+max 0 d ≤ a'+min 0 d' ∨ a'+max 0 d' ≤ a+min 0 d ∨
        b+max 0 d ≤ b'+min 0 d' ∨ b'+max 0 d' ≤ b+min 0 d ∨
        a+b+max 0 d ≤ a'+b'+min 0 d' ∨ a'+b'+max 0 d' ≤ a+b+min 0 d) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 39 → ∃ i,
        let (a,b,d) := t i
        if 0<d then a≤x ∧ b≤y ∧ x+y≤(a+b+d:ℤ)
        else x≤a ∧ y≤b ∧ (a+b+d:ℤ)≤x+y := by
  let t : Fin 15 → ℤ × ℤ × ℤ := ![(0,0,20),(20,12,-12),(20,0,19),(8,20,-8),(8,12,5),(13,17,-5),(13,12,7),(20,19,-7),(8,17,3),(11,28,-11),(11,17,2),(13,19,-2),(11,19,9),(0,20,8),(0,28,11)]
  refine ⟨t,by decide,?_,by decide,by decide,?_⟩
  · change ∀ i j : Fin 15, (t i).2.2 = (t j).2.2 → i=j
    decide
  · intro x y hx hy hs
    let covered := ∃ i : Fin 15, let (a,b,d) := t i
                        if 0<d then a≤x ∧ b≤y ∧ x+y≤(a+b+d:ℤ)
                        else x≤a ∧ y≤b ∧ (a+b+d:ℤ)≤x+y
    change covered
    have tile0 (u : 0≤x) (v : 0≤y) (w : x+y≤20) : covered := by
      refine ⟨0,?_⟩
      rw [show t (0 : Fin 15) = (0,0,20) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile1 (u : x≤20) (v : y≤12) (w : 20≤x+y) : covered := by
      refine ⟨1,?_⟩
      rw [show t (1 : Fin 15) = (20,12,-12) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile2 (u : 20≤x) (v : 0≤y) (w : x+y≤39) : covered := by
      refine ⟨2,?_⟩
      rw [show t (2 : Fin 15) = (20,0,19) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile3 (u : x≤8) (v : y≤20) (w : 20≤x+y) : covered := by
      refine ⟨3,?_⟩
      rw [show t (3 : Fin 15) = (8,20,-8) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile4 (u : 8≤x) (v : 12≤y) (w : x+y≤25) : covered := by
      refine ⟨4,?_⟩
      rw [show t (4 : Fin 15) = (8,12,5) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile5 (u : x≤13) (v : y≤17) (w : 25≤x+y) : covered := by
      refine ⟨5,?_⟩
      rw [show t (5 : Fin 15) = (13,17,-5) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile6 (u : 13≤x) (v : 12≤y) (w : x+y≤32) : covered := by
      refine ⟨6,?_⟩
      rw [show t (6 : Fin 15) = (13,12,7) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile7 (u : x≤20) (v : y≤19) (w : 32≤x+y) : covered := by
      refine ⟨7,?_⟩
      rw [show t (7 : Fin 15) = (20,19,-7) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile8 (u : 8≤x) (v : 17≤y) (w : x+y≤28) : covered := by
      refine ⟨8,?_⟩
      rw [show t (8 : Fin 15) = (8,17,3) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile9 (u : x≤11) (v : y≤28) (w : 28≤x+y) : covered := by
      refine ⟨9,?_⟩
      rw [show t (9 : Fin 15) = (11,28,-11) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile10 (u : 11≤x) (v : 17≤y) (w : x+y≤30) : covered := by
      refine ⟨10,?_⟩
      rw [show t (10 : Fin 15) = (11,17,2) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile11 (u : x≤13) (v : y≤19) (w : 30≤x+y) : covered := by
      refine ⟨11,?_⟩
      rw [show t (11 : Fin 15) = (13,19,-2) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile12 (u : 11≤x) (v : 19≤y) (w : x+y≤39) : covered := by
      refine ⟨12,?_⟩
      rw [show t (12 : Fin 15) = (11,19,9) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile13 (u : 0≤x) (v : 20≤y) (w : x+y≤28) : covered := by
      refine ⟨13,?_⟩
      rw [show t (13 : Fin 15) = (0,20,8) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile14 (u : 0≤x) (v : 28≤y) (w : x+y≤39) : covered := by
      refine ⟨14,?_⟩
      rw [show t (14 : Fin 15) = (0,28,11) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    rcases le_or_gt x 11 with h0|h0
    · rcases le_or_gt y 17 with h1|h1
      · rcases le_or_gt (x+y) 20 with h2|h2
        · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2]
        · rcases le_or_gt x 8 with h3|h3
          · apply tile3 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
          · rcases le_or_gt y 12 with h4|h4
            · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
            · rcases le_or_gt (x+y) 25 with h5|h5
              · apply tile4 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile5 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
      · rcases le_or_gt (x+y) 28 with h2|h2
        · rcases le_or_gt y 20 with h3|h3
          · rcases le_or_gt x 8 with h4|h4
            · rcases le_or_gt (x+y) 20 with h5|h5
              · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile3 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
            · apply tile8 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile13 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · rcases le_or_gt y 28 with h3|h3
          · apply tile9 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
          · apply tile14 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
    · rcases le_or_gt (x+y) 30 with h1|h1
      · rcases le_or_gt y 12 with h2|h2
        · rcases le_or_gt x 20 with h3|h3
          · rcases le_or_gt (x+y) 20 with h4|h4
            · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
            · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile2 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · rcases le_or_gt x 13 with h3|h3
          · rcases le_or_gt y 17 with h4|h4
            · rcases le_or_gt (x+y) 25 with h5|h5
              · apply tile4 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile5 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
            · apply tile10 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile6 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
      · rcases le_or_gt x 20 with h2|h2
        · rcases le_or_gt y 19 with h3|h3
          · rcases le_or_gt (x+y) 32 with h4|h4
            · rcases le_or_gt x 13 with h5|h5
              · apply tile11 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · rcases le_or_gt y 12 with h6|h6
                · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5,h6]
                · apply tile6 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5,h6]
            · apply tile7 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile12 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · apply tile2 <;> linarith only [hx,hy,hs,h0,h1,h2]

/-- A checked instance of the exact Euclidean predicate, including perfection up to translation. -/
theorem perfect_fifteen : HasPerfectDissection 15 := by
  classical
  obtain ⟨t,hnz,unique,contained,apart,covers⟩ := side39_data
  obtain ⟨e,distSq⟩ := oblique_chart
  let a (i : Fin 15) : ℝ := (t i).1
  let b (i : Fin 15) : ℝ := (t i).2.1
  let d (i : Fin 15) : ℝ := (t i).2.2
  let S (i : Fin 15) := convexHull ℝ {(a i,b i),(a i+d i,b i),(a i,b i+d i)}
  let outer := convexHull ℝ {((0:ℝ),(0:ℝ)),(39,0),(0,39)}
  have nonzero (i : Fin 15) : d i≠0 := by
    dsimp [d]
    exact_mod_cast hnz i
  have fits (i : Fin 15) : 0≤a i+min 0 (d i) ∧ 0≤b i+min 0 (d i) ∧
      a i+b i+max 0 (d i)≤39 := by
    have h := contained i
    obtain ⟨A,B,D⟩ := t i
    dsimp at h
    dsimp [a,b,d]
    exact_mod_cast h
  have gap (i j : Fin 15) (ne : i≠j) :
      a i+max 0 (d i) ≤ a j+min 0 (d j) ∨ a j+max 0 (d j) ≤ a i+min 0 (d i) ∨
      b i+max 0 (d i) ≤ b j+min 0 (d j) ∨ b j+max 0 (d j) ≤ b i+min 0 (d i) ∨
      a i+b i+max 0 (d i) ≤ a j+b j+min 0 (d j) ∨
      a j+b j+max 0 (d j) ≤ a i+b i+min 0 (d i) := by
    have h := apart i j ne
    dsimp [a,b,d]
    rcases ht : t i with ⟨A,B,D⟩
    rcases ht' : t j with ⟨A',B',D'⟩
    simp only [ht,ht'] at h ⊢
    exact_mod_cast h
  have outer_mem (p : ℝ×ℝ) : p∈outer ↔ 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤39 := by
    have H:= halfplanes_hull 0 0 39 (by norm_num)
    norm_num at H
    change p∈ convexHull ℝ _ ↔ _
    rw [←H]
    rfl
  have union_eq : (⋃ i, S i) = outer := by
    ext p
    rw [Set.mem_iUnion,outer_mem]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨hx,hy,hs⟩ := tile_projections (a i) (b i) (d i)
      have fx := Set.mem_image_of_mem Prod.fst hi
      have fy := Set.mem_image_of_mem Prod.snd hi
      have fs := Set.mem_image_of_mem (fun p : ℝ×ℝ => p.1+p.2) hi
      change p.1 ∈ Prod.fst '' convexHull ℝ _ at fx
      change p.2 ∈ Prod.snd '' convexHull ℝ _ at fy
      change p.1+p.2 ∈ (fun p : ℝ×ℝ => p.1+p.2) '' convexHull ℝ _ at fs
      rw [hx] at fx
      rw [hy] at fy
      rw [hs] at fs
      exact ⟨(fits i).1.trans fx.1,(fits i).2.1.trans fy.1,fs.2.trans (fits i).2.2⟩
    · rintro ⟨hx,hy,hs⟩
      obtain ⟨i,hi⟩ := covers p.1 p.2 hx hy hs
      refine ⟨i,?_⟩
      change p∈convexHull ℝ _
      rw [← halfplanes_hull (a i) (b i) (d i) (nonzero i)]
      rcases ht : t i with ⟨A,B,D⟩
      simp only [ht] at hi
      change (if 0<d i then a i≤p.1 ∧ b i≤p.2 ∧ p.1+p.2≤a i+b i+d i
                   else p.1≤a i ∧ p.2≤b i ∧ a i+b i+d i≤p.1+p.2)
      by_cases hD : 0<D
      · have hp : 0<d i := by dsimp [d]; simp only [ht]; exact_mod_cast hD
        rw [if_pos hp]
        simpa [a,b,d,ht,hD] using hi
      · have hp : ¬0<d i := by dsimp [d]; simp only [ht]; exact_mod_cast hD
        rw [if_neg hp]
        simpa [a,b,d,ht,hD] using hi
  let sides (i : Fin 15) := (t i).2.2.natAbs
  refine ⟨39,e '' outer,sides,fun i => e '' S i,?_,?_,?_,?_,?_⟩
  · have h := euclidean_tile e distSq 0 0 39 (by norm_num)
    norm_num [outer] at h ⊢
    exact h
  · intro i
    have eq : (sides i : ℝ)=|d i| := by simp [sides,d,Nat.cast_natAbs,Int.cast_abs]
    rw [eq]
    exact euclidean_tile e distSq _ _ _ (nonzero i)
  · rw [←Set.image_iUnion,union_eq]
  · intro i j ne
    have sep := separated_tiles (a i) (b i) (d i) (a j) (b j) (d j) (gap i j ne)
    change Disjoint (interior (e.toHomeomorph '' S i)) (interior (e.toHomeomorph '' S j))
    rw [←e.toHomeomorph.image_interior,←e.toHomeomorph.image_interior]
    exact Set.disjoint_image_of_injective e.injective sep
  · intro i j ne v he
    change e '' S j = (fun x => x+v) '' (e '' S i) at he
    have prior : S j=(fun p => p+e.symm v) '' S i := by
      apply (Set.image_injective.mpr e.injective)
      rw [he,Set.image_image,Set.image_image]
      simp only [map_add,e.apply_symm_apply]
    have eq := translated_tiles (a i) (b i) (d i) (a j) (b j) (d j) _ prior
    dsimp [d] at eq
    exact ne (unique (Int.cast_injective (α := ℝ) eq))

/-- Exclude a nontrivial perfect dissection using up to eight tiles. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 8 → ¬ HasPerfectDissection n

/-- Exclude perfect dissections with nine through fourteen tiles. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 14 → ¬ HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro small large
  refine ⟨⟨by decide,perfect_fifteen⟩,?_⟩
  rintro n ⟨lo,witness⟩
  by_contra h
  by_cases hn : n ≤ 8
  · exact small n lo hn witness
  · exact large n (by omega) (by omega) witness

theorem equivalent_lower_bounds : type_of% @OMA.S_oeis_a290653.main ↔ H1 ∧ H2 := by
  constructor
  · intro least
    constructor
    · intro n lo hi witness
      have bound := least.2 (show n ∈ {k : ℕ | 2 ≤ k ∧ HasPerfectDissection k} from ⟨lo,witness⟩)
      omega
    · intro n lo hi witness
      have bound := least.2 (show n ∈ {k : ℕ | 2 ≤ k ∧ HasPerfectDissection k} from ⟨by omega,witness⟩)
      omega
  · rintro ⟨small,large⟩
    exact main small large

end OMA.R_oeis_a290653_R1
