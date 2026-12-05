import OMAStatements.S_mo_242171

/-!
All configurations with at most three points in one clique are settled.
For larger inputs a minimal counterexample has distinct neighborhoods in
each part. If the smaller part has m points, the other has at most
1 + m + m.choose 2. H1 has four rows and at most eleven columns.
H2 concerns the larger cases after the certified sign representations.
The proof of the forbidden three-row pattern uses the graph F2 of
Atminas and Zamaraev, On forbidden induced subgraphs for unit disk
graphs, Lemmas 4 and 5 and Figure 5, arXiv 1602.08148. We give the
geometric exclusion directly and use the Sauer-Shelah lemma.

The point-versus-line construction places the two cliques in shrinking
neighborhoods of points one unit apart. The signed score is the quadratic
coefficient of the squared cross distance. The finite input allows the
perturbation to be chosen uniformly for every pair of points.
-/

noncomputable section
namespace OMA.R_mo_242171_R1
open OMA.S_mo_242171


def H1 : Prop := ∀ A B : Finset Plane, (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) → A.card=4 → B.card≤11 →
  (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) → (∀ j ∈ A, ∀ t ∈ A, (∀ i ∈ B, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) → (¬ (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0))) →
  (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))

def H2 : Prop := ∀ A B : Finset Plane, (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) → 5≤A.card →
  A.card≤B.card → B.card≤1+A.card+A.card.choose 2 → (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) → (∀ j ∈ A, ∀ t ∈ A, (∀ i ∈ B, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) →
  (¬ (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0))) →
  (¬(∀ j ∈ B, ∃ t ∈ B, ∀ i ∈ A, dist i j ≤ 1 ↔ 1 < dist i t)) →
  (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))


open Filter Topology
private theorem distance_sq (x y u v : ℝ) :
    dist ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) x y) ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) u v)^2=(x-u)^2+(y-v)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem small_diameter (S : Finset Plane) (g h : Plane → ℝ) (c : ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ i ∈ S, ∀ j ∈ S,
       dist ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*g i) (c+e^2*h i)) ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*g j) (c+e^2*h j)) ≤ 1 := by
  refine (eventually_all_finset _).2 (fun i _ => (eventually_all_finset _).2 (fun j _ => ?_))
  let w (e : ℝ) := (e*g i-e*g j)^2 + ((c+e^2*h i)-(c+e^2*h j))^2
  have hc : Continuous w := by dsimp [w]; fun_prop
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), w e < 1 := hc.continuousAt.eventually_lt continuousAt_const (by simp [w])
  filter_upwards [ev] with e he
  have fd := distance_sq (e*g i) (c+e^2*h i) (e*g j) (c+e^2*h j)
  change _ + _ < 1 at he
  by_contra! bad
  have ds : (1:ℝ)^2 < dist ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*g i) (c+e^2*h i)) ((fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*g j) (c+e^2*h j))^2 := by gcongr
  nlinarith only [he,fd,ds]

/-- Every strict score matrix can be realized with its positive entries at
    cross distances greater than one and with both color classes of diameter one or less. -/
theorem of_scored {A B : Finset Plane} (sep : Disjoint A B) (score : (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0))) :
    (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
  classical
  obtain ⟨u,a,v,b,hs⟩ := score
  let h (i : Plane) := ((u i)^2-a i)/2
  let l (j : Plane) := (b j-(v j)^2/4)/2
  let L (e : ℝ) (i : Plane) := (fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*u i) (0+e^2*h i)
  let R (e : ℝ) (j : Plane) := (fun x y : ℝ => (WithLp.toLp 2 ![x,y] : Plane)) (e*(-v j/2)) (1+e^2*l j)
  have left := small_diameter A u h 0
  have right := small_diameter B (fun j => -v j/2) l 1
  have cross : ∀ᶠ e : ℝ in 𝓝 0, ∀ i ∈ A, ∀ j ∈ B, e ≠ 0 →
      (dist i j ≤ 1 ↔ 1 < dist (L e i) (R e j)) := by
    refine (eventually_all_finset _).2 (fun i hi => (eventually_all_finset _).2 (fun j hj => ?_))
    let s := a i+b j+u i*v j
    let w (e : ℝ) := s+e^2*(h i-l j)^2
    have hc : Continuous w := by dsimp [w]; fun_prop
    have dd (e : ℝ) : dist (L e i) (R e j)^2 = 1+e^2*w e := by
      dsimp [L,R]; rw [distance_sq]; dsimp [s,w,h,l]; ring
    by_cases close : dist i j ≤ 1
    · have pos : 0<s := (hs i hi j hj).1 close
      filter_upwards with e
      intro ne
      have s' : 0 < w e := add_pos_of_pos_of_nonneg pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have gt := mul_pos (sq_pos_of_ne_zero ne) s'
      exact iff_of_true close (by
        by_contra! bad
        have ds : dist (L e i) (R e j)^2 ≤ (1:ℝ)^2 := by gcongr
        nlinarith only [gt,dd e,ds])
    · have neg : s<0 := (hs i hi j hj).2 (lt_of_not_ge close)
      have ev : ∀ᶠ e in 𝓝 (0:ℝ), w e < 0 := hc.continuousAt.eventually_lt continuousAt_const (by simpa [w] using neg)
      filter_upwards [ev] with e he
      intro ne
      have lt := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) he
      exact iff_of_false close (by
        intro bad
        have ds : (1:ℝ)^2 < dist (L e i) (R e j)^2 := by gcongr
        nlinarith only [ds,lt,dd e])
  have all := (left.and right).and cross
  have event := (all.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and
    (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioi 0)
  obtain ⟨e,⟨⟨hl,hr⟩,hc⟩,pe⟩ := event.exists
  let f (p : Plane) := if p ∈ A then L e p else R e p
  have fa (i : Plane) (hi : i∈A) : f i=L e i := if_pos hi
  have fb (j : Plane) (hj : j∈B) : f j=R e j := if_neg (fun ha => Finset.disjoint_left.mp sep ha hj)
  refine ⟨f,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [fa i hi,fa j hj]; exact hl i hi j hj
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [fb i hi,fb j hj]; exact hr i hi j hj
  · intro i hi j hj
    rw [fa i hi,fb j hj]; exact hc i hi j hj (ne_of_gt pe)


/-- On three rows, forbidding the pattern with precisely the two endpoints
    present makes every column an interval of the same order. -/
private theorem three_scores (x y z : Plane) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B : Finset Plane) (R : Plane → Plane → Prop)
    (miss : ∀ j ∈ B, R x j → R z j → R y j) :
    ∃ u a v b : Plane → ℝ, ∀ i ∈ ({x,y,z} : Finset Plane), ∀ j ∈ B,
      (R i j → 0 < a i + b j + u i*v j) ∧ (¬R i j → a i + b j + u i*v j < 0) := by
  classical
  let u (i : Plane) : ℝ := if i=x then -1 else if i=y then 0 else 1
  let b (j : Plane) : ℝ := if R y j then
    (if R x j then (if R z j then 2 else 1) else (if R z j then 1 else 1/2)) else -1
  let v (j : Plane) : ℝ := if R x j then (if R z j then 0 else -3) else (if R z j then 3 else 0)
  refine ⟨u,fun i => -(u i)^2,v,b,?_⟩
  intro i hi j hj
  have no := miss j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with h|h|h <;> subst i <;> by_cases hx : R x j <;> by_cases hy : R y j <;> by_cases hz : R z j <;>
    first | exact (hy (no hx hz)).elim | norm_num [u, b, v, hx, hy, hz, xy, xz, yz, Ne.symm xy, Ne.symm xz, Ne.symm yz]

theorem missing_three {A B : Finset Plane} {x y z : Plane}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (rows : A={x,y,z})
    (absent : (∀ j ∈ B, dist x j ≤ 1 → dist z j ≤ 1 → dist y j ≤ 1) ∨
              (∀ j ∈ B, 1 < dist x j → 1 < dist z j → 1 < dist y j)) : (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0)) := by
  subst A
  rcases absent with h|h
  · obtain ⟨u,a,v,b,ok⟩ := three_scores x y z xy xz yz B (fun i j => dist i j ≤ 1) h
    exact ⟨u,a,v,b,fun i hi j hj => ⟨(ok i hi j hj).1, fun d => (ok i hi j hj).2 (not_le_of_gt d)⟩⟩
  · obtain ⟨u,a,v,b,ok⟩ := three_scores x y z xy xz yz B (fun i j => 1 < dist i j) h
    refine ⟨u,fun i => -a i,fun j => -v j,fun j => -b j,?_⟩
    intro i hi j hj
    constructor
    · intro d
      have := (ok i hi j hj).2 (not_lt_of_ge d)
      linarith only [this]
    · intro d
      have := (ok i hi j hj).1 d
      linarith only [this]

/-- A column family closed under complement needs only a relabeling of its
    own representatives. Distinct vertices may have the same image. -/
theorem closed_columns {A B : Finset Plane} (sep : Disjoint A B)
    (da : DiamLeOne (A : Set Plane)) (db : DiamLeOne (B : Set Plane))
    (closure : ∀ j ∈ B, ∃ t ∈ B, ∀ i ∈ A, dist i j ≤ 1 ↔ 1 < dist i t) :
    (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
  classical
  let g (j : Plane) := if hj : j ∈ B then (closure j hj).choose else j
  have gb j (hj : j ∈ B) : g j ∈ B := by simpa [g,hj] using (closure j hj).choose_spec.1
  have gc j (hj : j ∈ B) : ∀ i ∈ A, dist i j ≤ 1 ↔ 1 < dist i (g j) := by
    simpa [g,hj] using (closure j hj).choose_spec.2
  let f (i : Plane) := if i ∈ A then i else g i
  have fa i (hi : i ∈ A) : f i=i := if_pos hi
  have fb j (hj : j ∈ B) : f j=g j := if_neg (fun h => Finset.disjoint_left.mp sep h hj)
  refine ⟨f,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [fa i hi,fa t ht]; exact da i hi t ht
  · rintro _ ⟨j,hj,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [fb j hj,fb t ht]; exact db _ (gb j hj) _ (gb t ht)
  · intro i hi j hj
    rw [fa i hi,fb j hj]; exact gc j hj i hi


open Finset

theorem small_scores {A B : Finset Plane} (small : A.card ≤ 2) : (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0)) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨0,0,0,0,by simp⟩
  let s (i j : Plane) : ℝ := if dist i j ≤ 1 then 1 else -1
  by_cases one : A.card=1
  · obtain ⟨z,rfl⟩ := card_eq_one.mp one
    refine ⟨0,0,0,s z,?_⟩
    intro i hi j _
    obtain rfl := mem_singleton.mp hi
    by_cases near : dist i j ≤ 1 <;> simp [s,near,not_lt_of_ge, *]
  · have two : A.card=2 := by have := card_pos.mpr ⟨x,hx⟩; omega
    obtain ⟨z,w,ne,rfl⟩ := card_eq_two.mp two
    refine ⟨fun i => if i=z then 0 else 1,0,fun j => s w j-s z j,s z,?_⟩
    intro i hi j _
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h <;> subst i
    · by_cases near : dist z j ≤ 1 <;> simp [s,near,not_lt_of_ge, *]
    · by_cases near : dist w j ≤ 1 <;> simp [s,near,Ne.symm ne,not_lt_of_ge, *]

theorem swap {A B : Finset Plane} (back : (∃ f : Plane → Plane, DiamLeOne (f '' (B : Set Plane)) ∧
    DiamLeOne (f '' (A : Set Plane)) ∧
    ∀ i ∈ B, ∀ j ∈ A, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))) : (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
  obtain ⟨f,fb,fa,h⟩ := back
  exact ⟨f,fa,fb,fun i hi j hj => by simpa only [dist_comm] using h j hj i hi⟩

/-- Selecting one original representative for each neighborhood preserves exactly
    the question about the two cliques. The larger side can therefore be bounded. -/
theorem compress {A B : Finset Plane} (sep : Disjoint A B) :
    ∃ C ⊆ B, C.card ≤ 2^A.card ∧
    (∀ j ∈ C, ∀ t ∈ C, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) ∧
    ((∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (C : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ C, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) → (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))) := by
  classical
  let N (j : Plane) := A.filter (fun i => dist i j ≤ 1)
  let patterns := B.image N
  let rep (s : Finset Plane) : Plane := if h : s ∈ patterns then
    (mem_image.mp h).choose else 0
  have spec (s : Finset Plane) (h : s ∈ patterns) : rep s ∈ B ∧ N (rep s)=s := by
    simpa only [rep,dif_pos h] using (mem_image.mp h).choose_spec
  let C := patterns.image rep
  have inC (j : Plane) (hj : j ∈ B) : rep (N j) ∈ C :=
    mem_image_of_mem _ (mem_image_of_mem _ hj)
  have sub : C ⊆ B := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (spec s hs).1
  refine ⟨C,sub,?_,?_,?_⟩
  · have h : patterns ⊆ A.powerset := by
      intro s hs
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (filter_subset _ _)
    exact card_image_le.trans ((card_le_card h).trans (by rw [card_powerset]))
  · intro j hj t ht equiv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have e : N (rep r)=N (rep s) := by
      ext i
      by_cases hi : i ∈ A <;> simp [N,hi,fun h => (equiv i h)]
    rw [(spec r hr).2,(spec s hs).2] at e
    rw [e]
  · rintro ⟨g,ga,gc,reverse⟩
    let f (i : Plane) := if i ∈ A then g i else g (rep (N i))
    have fa i (hi : i ∈ A) : f i=g i := if_pos hi
    have fb j (hj : j ∈ B) : f j=g (rep (N j)) := if_neg (fun h => disjoint_left.mp sep h hj)
    refine ⟨f,?_,?_,?_⟩
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      rw [fa i hi,fa j hj]; exact ga _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      rw [fb i hi,fb j hj]; exact gc _ ⟨_,inC i hi,rfl⟩ _ ⟨_,inC j hj,rfl⟩
    · intro i hi j hj
      rw [fa i hi,fb j hj,←reverse i hi _ (inC j hj)]
      have e := (spec _ (mem_image_of_mem N hj)).2
      have eq := congrArg (fun s : Finset Plane => i ∈ s) e
      simpa [N,hi] using (Iff.of_eq eq).symm

theorem triangle_patterns {A B : Finset Plane} (card : A.card=3) (fail : ¬(∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0))) : (∀ t ∈ A,
    (∃ j ∈ B, ∀ i ∈ A, (dist i j ≤ 1 ↔ i=t)) ∧
    (∃ j ∈ B, ∀ i ∈ A, (dist i j ≤ 1 ↔ i≠t))) := by
  classical
  intro t ht
  have card2 : (A.erase t).card=2 := by rw [card_erase_of_mem ht,card]
  obtain ⟨x,z,xz,pair⟩ := card_eq_two.mp card2
  have outside : t∉({x,z} : Finset Plane) := by rw [←pair]; exact notMem_erase _ _
  have xt : x≠t := by intro h; exact outside (by simp [h])
  have tz : t≠z := by intro h; exact outside (by simp [h])
  have rows : A={x,t,z} := by
    calc A=insert t (A.erase t) := (insert_erase ht).symm
         _={x,t,z} := by rw [pair,insert_comm]
  have one : ∃ j ∈ B, 1<dist x j ∧ dist t j≤1 ∧ 1<dist z j := by
    by_contra bad
    apply fail (missing_three xt xz tz rows (Or.inr ?_))
    intro j hj hx hz
    by_contra! mid
    exact bad ⟨j,hj,hx,mid,hz⟩
  have two : ∃ j ∈ B, dist x j≤1 ∧ 1<dist t j ∧ dist z j≤1 := by
    by_contra bad
    apply fail (missing_three xt xz tz rows (Or.inl ?_))
    intro j hj hx hz
    by_contra! mid
    exact bad ⟨j,hj,hx,mid,hz⟩
  obtain ⟨j,hj,hx,hy,hz⟩ := one
  obtain ⟨w,hw,wx,wy,wz⟩ := two
  constructor
  · refine ⟨j,hj,?_⟩
    intro i hi
    rw [rows] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h <;> subst i <;> simp [xt,tz.symm,not_le_of_gt hx,not_le_of_gt hz,hy]
  · refine ⟨w,hw,?_⟩
    intro i hi
    rw [rows] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h <;> subst i <;> simp [xt,tz.symm,wx,wz,not_le_of_gt wy]

theorem cartesian_square (i j : Plane) : dist i j ^ 2 = (i 0-j 0)^2+(i 1-j 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq]

private theorem rotated_dist (a b c d : Plane) :
    ((fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b c-(fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b d)^2+((fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b c-(fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b d)^2=dist a b^2*dist c d^2 := by
  rw [cartesian_square a b,cartesian_square c d]
  dsimp only; ring

/-- On either (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) of the axis, the intersection of two closed unit disks
    whose centers are more than a unit apart has diameter at most one. -/
private theorem half_lens (D x y u v : ℝ) (big : 1<D)
    (cx : x^2+y^2≤D) (dx : (x-D)^2+y^2≤D)
    (cu : u^2+v^2≤D) (du : (u-D)^2+v^2≤D) (same : 0≤y*v) :
    (x-u)^2+(y-v)^2≤D := by
  have positive : 0<D := by linarith
  have dd : D<D^2 := by nlinarith [mul_pos positive (sub_pos.mpr big)]
  have bounds (t h : ℝ) (a : t^2+h^2≤D) (b : (t-D)^2+h^2≤D) : 0≤t ∧ t≤D := by
    constructor
    · by_contra! bad
      have sq : D^2≤(D-t)^2 := by gcongr <;> linarith
      nlinarith [sq_nonneg h]
    · by_contra! bad
      have sq : D^2≤t^2 := by gcongr <;> linarith
      nlinarith [sq_nonneg h]
  have bx := bounds x y cx dx
  have bu := bounds u v cu du
  have hh (x y u v : ℝ) (hx : 0≤x ∧ x≤D) (hu : 0≤u ∧ u≤D)
      (lo : x^2+y^2≤D) (hi : (x-D)^2+y^2≤D) (vert : (y-v)^2≤y^2) :
      (x-u)^2+(y-v)^2≤D := by
    rcases le_total u x with h|h
    · have sq : (x-u)^2≤x^2 := by gcongr <;> linarith
      linarith
    · have sq : (u-x)^2≤(D-x)^2 := by gcongr <;> linarith
      nlinarith only [sq,hi,vert]
  have vertical : (y-v)^2 ≤ y^2 ∨ (y-v)^2 ≤ v^2 := by
    rcases mul_nonneg_iff.mp same with ⟨hy,hv⟩|⟨hy,hv⟩ <;> rcases le_total y v with h|h
    · right; nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]
    · left; nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]
    · left; nlinarith [mul_nonneg (neg_nonneg.mpr hv) (sub_nonneg.mpr h)]
    · right; nlinarith [mul_nonneg (neg_nonneg.mpr hy) (sub_nonneg.mpr h)]
  rcases vertical with h|h
  · exact hh x y u v bx bu cx dx h
  · have h' : (v-y)^2≤v^2 := by nlinarith only [h]
    nlinarith only [hh u v x y bu bx cu du h']

theorem crossing_sign {a b c d : Plane} (ab : 1<dist a b) (cd : 1<dist c d)
    (ac : dist a c≤1) (ad : dist a d≤1) (bc : dist b c≤1) (bd : dist b d≤1) :
    (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b c * (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b d < 0 := by
  let D := dist a b^2
  have big : 1<D := by dsimp [D]; nlinarith [sq_pos_of_pos (sub_pos.mpr ab)]
  have pa : (fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b a=0 := by simp
  have pb : (fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b b=D := by dsimp [D]; rw [cartesian_square]; ring
  have sa : (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b a=0 := by simp
  have sb : (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b b=0 := by dsimp only; ring
  have small (i j : Plane) (h : dist i j≤1) : D*dist i j^2≤D := by
    have sq : dist i j^2 ≤ (1:ℝ)^2 := by gcongr
    nlinarith only [mul_nonneg (show 0≤D by linarith) (show 0≤1-dist i j^2 by linarith)]
  have bounds (i : Plane) (p : dist a i≤1) (q : dist b i≤1) :
      ((fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b i)^2+((fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b i)^2≤D ∧ ((fun a b u : Plane => (b 0-a 0)*(u 0-a 0)+(b 1-a 1)*(u 1-a 1)) a b i-D)^2+((fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) a b i)^2≤D := by
    have h := rotated_dist a b i a
    have k := rotated_dist a b i b
    rw [pa,sa,sub_zero,sub_zero,dist_comm i a] at h
    rw [pb,sb,sub_zero,dist_comm i b] at k
    exact ⟨h.trans_le (small _ _ p), k.trans_le (small _ _ q)⟩
  by_contra! same
  obtain ⟨c1,c2⟩ := bounds c ac bc
  obtain ⟨d1,d2⟩ := bounds d ad bd
  have h := half_lens D _ _ _ _ big c1 c2 d1 d2 same
  rw [rotated_dist] at h
  have sq : (1:ℝ)^2<dist c d^2 := by gcongr
  nlinarith only [h, mul_pos (show 0<D by linarith) (show 0<dist c d^2-1 by linarith)]


private theorem orientation {x z t : ℝ} (tx : t*x<0) (tz : t*z<0) :
    0<x*(z-t) := by
  rcases mul_neg_iff.mp tx with ⟨ht,hx⟩|⟨ht,hx⟩
  · have hz := ((mul_neg_iff.mp tz).resolve_right (by rintro ⟨h,_⟩; linarith)).2
    exact mul_pos_of_neg_of_neg hx (by linarith)
  · have hz := ((mul_neg_iff.mp tz).resolve_left (by rintro ⟨h,_⟩; linarith)).2
    exact mul_pos hx (by linarith)

/-- The graph F2 of Atminas and Zamaraev, Figure 5 and Lemma 4.
    Three directions cannot each orient both of the other directions alike. -/
private theorem no_six (u w v : Fin 3 → Plane)
    (rows : ∀ i j, dist (u i) (u j) ≤ 1)
    (ww : ∀ i j, dist (w i) (w j) ≤ 1) (wv : ∀ i j, dist (w i) (v j) ≤ 1)
    (off : ∀ i j, dist (u i) (w j) ≤ 1 ↔ i≠j)
    (single : ∀ i j, dist (u i) (v j) ≤ 1 ↔ i=j) : False := by
  let e (i j : Fin 3) := (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) (u i) (w i) (w j)-(fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) (u i) (w i) (u j)
  let g (i : Fin 3) := (fun a b u : Plane => (b 0-a 0)*(u 1-a 1)-(b 1-a 1)*(u 0-a 0)) (u i) (w i) (v i)
  have skew (i j) : e j i = -e i j := by dsimp [e]; ring
  have pos (i j) (ne : i≠j) : 0<g i*e i j := by
    have diag k : 1<dist (u k) (w k) := lt_of_not_ge (fun h => (off k k).mp h rfl)
    have c1 := crossing_sign (diag i) (lt_of_not_ge (fun h => ne ((single j i).mp h).symm))
      (rows i j) ((single i i).mpr rfl) (by rw [dist_comm]; exact (off j i).mpr ne.symm) (wv i i)
    have c2 := crossing_sign (diag i) (diag j)
      (rows i j) ((off i j).mpr ne) (by rw [dist_comm]; exact (off j i).mpr ne.symm) (ww i j)
    exact orientation c1 c2
  have pair (i j : Fin 3) (ne : i≠j) : g i*g j<0 := by
    have p := pos i j ne
    have q := pos j i ne.symm
    rw [skew] at q
    rcases mul_pos_iff.mp p with ⟨a,b⟩|⟨a,b⟩
    · have neg := ((mul_pos_iff.mp q).resolve_left (by rintro ⟨_,h⟩; linarith)).1
      exact mul_neg_of_pos_of_neg a neg
    · have plus := ((mul_pos_iff.mp q).resolve_right (by rintro ⟨_,h⟩; linarith)).1
      exact mul_neg_of_neg_of_pos a plus
  have p := pair 0 1 (by decide)
  have q := pair 1 2 (by decide)
  have r := pair 0 2 (by decide)
  rcases mul_neg_iff.mp p with ⟨h0,h1⟩|⟨h0,h1⟩
  · have h2 := ((mul_neg_iff.mp q).resolve_left (by rintro ⟨h,_⟩; linarith)).2
    exact (not_lt_of_ge (mul_nonneg h0.le h2.le)) r
  · have h2 := ((mul_neg_iff.mp q).resolve_right (by rintro ⟨h,_⟩; linarith)).2
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h0.le h2.le)) r

theorem forbidden_three {A B : Finset Plane} (card : A.card=3) (valid : (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane))) : ¬ (∀ t ∈ A,
    (∃ j ∈ B, ∀ i ∈ A, (dist i j ≤ 1 ↔ i=t)) ∧
    (∃ j ∈ B, ∀ i ∈ A, (dist i j ≤ 1 ↔ i≠t))) := by
  classical
  intro mixed
  obtain ⟨x,y,z,xy,xz,yz,rows⟩ := card_eq_three.mp card
  let u : Fin 3 → Plane := ![x,y,z]
  have um (i : Fin 3) : u i∈A := by fin_cases i <;> simp [u,rows]
  have inj : Function.Injective u := by
    intro i j eqn
    fin_cases i <;> fin_cases j <;> simp_all [u,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  choose v vm vp using fun i => (mixed (u i) (um i)).1
  choose w wm wp using fun i => (mixed (u i) (um i)).2
  exact no_six u w v (fun i j => valid.2.1 _ (um i) _ (um j))
    (fun i j => valid.2.2 _ (wm i) _ (wm j)) (fun i j => valid.2.2 _ (wm i) _ (vm j))
    (fun i j => (wp j _ (um i)).trans (not_congr inj.eq_iff))
    (fun i j => (vp j _ (um i)).trans inj.eq_iff)

theorem three_complete {A B : Finset Plane} (card : A.card=3) (valid : (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane))) : (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
  apply of_scored valid.1
  by_contra fail
  exact forbidden_three card valid (triangle_patterns card fail)


theorem shattered_bound {A B : Finset Plane} (valid : (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane))) (free : (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t)) :
    B.card≤1+A.card+A.card.choose 2 := by
  classical
  let N (j : Plane) := A.filter (fun i => dist i j≤1)
  let F := B.image N
  have cardF : F.card=B.card := by
    apply card_image_of_injOn
    intro j hj t ht eqn
    apply free j hj t ht
    intro i hi
    have h := congrArg (fun T : Finset Plane => i∈T) eqn
    simpa [N,hi] using Iff.of_eq h
  have sub (T : Finset Plane) (sh : F.Shatters T) : T⊆A := by
    obtain ⟨s,hs,h⟩ := sh.exists_superset
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    exact h.trans (filter_subset _ _)
  have small (T : Finset Plane) (sh : F.Shatters T) : T.card≤2 := by
    by_contra! lt
    obtain ⟨S,st,three⟩ := exists_subset_card_eq (show 3≤T.card by omega)
    have sa := st.trans (sub T sh)
    have mix : (∀ t ∈ S,
    (∃ j ∈ B, ∀ i ∈ S, (dist i j ≤ 1 ↔ i=t)) ∧
    (∃ j ∈ B, ∀ i ∈ S, (dist i j ≤ 1 ↔ i≠t))) := by
      have shS := sh.mono_right st
      have trace (U : Finset Plane) (us : U⊆S) : ∃ j∈B, ∀ i∈S, dist i j≤1 ↔ i∈U := by
        obtain ⟨s,hs,eqn⟩ := shS us
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
        refine ⟨j,hj,fun i hi => ?_⟩
        have eq' := congrArg (fun V : Finset Plane => i ∈ V) eqn
        simpa [N,hi,sa hi] using Iff.of_eq eq'
      intro i hi
      obtain ⟨x,hx,single⟩ := trace {i} (singleton_subset_iff.mpr hi)
      obtain ⟨y,hy,other⟩ := trace (S.erase i) (erase_subset _ _)
      exact ⟨⟨x,hx,fun j hj => by simpa using single j hj⟩,
             ⟨y,hy,fun j hj => by simpa [hj] using other j hj⟩⟩
    exact forbidden_three three ⟨valid.1.mono_left sa,fun i hi j hj => valid.2.1 i (sa hi) j (sa hj),valid.2.2⟩ mix
  let bound := A.powersetCard 0 ∪ A.powersetCard 1 ∪ A.powersetCard 2
  have cover : F.shatterer ⊆ bound := by
    intro s hs
    have sh := mem_shatterer.mp hs
    have a := sub s sh
    have c := small s sh
    simp only [bound,mem_union,mem_powersetCard,a,true_and]
    omega
  rw [←cardF]
  have h := (card_le_card_shatterer F).trans (card_le_card cover)
  have h1 := card_union_le (A.powersetCard 0) (A.powersetCard 1)
  have h2 := card_union_le (A.powersetCard 0 ∪ A.powersetCard 1) (A.powersetCard 2)
  dsimp [bound] at h
  simp only [card_powersetCard,Nat.choose_zero_right,Nat.choose_one_right] at h1 h2
  omega

private theorem minimal_columns {A B : Finset Plane} (valid : (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane))) (fail : ¬(∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))))
    (least : ∀ C D : Finset Plane, (Disjoint C D ∧ DiamLeOne (C:Set Plane) ∧ DiamLeOne (D:Set Plane)) → (¬(∃ f : Plane → Plane, DiamLeOne (f '' (C : Set Plane)) ∧
    DiamLeOne (f '' (D : Set Plane)) ∧
    ∀ i ∈ C, ∀ j ∈ D, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))) → A.card+B.card≤C.card+D.card) :
    (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) ∧ B.card≤2^A.card := by
  obtain ⟨C,sub,bound,twins,lift⟩ := compress valid.1
  have dc : DiamLeOne (C : Set Plane) := fun i hi j hj => valid.2.2 i (sub hi) j (sub hj)
  have small := least A C ⟨valid.1.mono_right sub,valid.2.1,dc⟩ (fun r => fail (lift r))
  have e : C=B := eq_of_subset_of_card_le sub (by omega)
  exact e ▸ ⟨twins,bound⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_242171.main := by
  intro four large
  classical
  by_contra failure
  let Bad (k : ℕ) : Prop := ∃ A B : Finset Plane, A.card+B.card=k ∧ (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) ∧ ¬(∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))
  have ex : ∃ k, Bad k := by
    by_contra h
    apply failure
    intro A B sep da db
    change (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))
    by_contra nr
    exact h ⟨_,A,B,rfl,⟨sep,da,db⟩,nr⟩
  obtain ⟨U,V,eqn,valid,fail⟩ := Nat.find_spec ex
  obtain ⟨A,B,ordered,base,valid,fail⟩ : ∃ A B : Finset Plane,
      A.card≤B.card ∧ A.card+B.card=Nat.find ex ∧ (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) ∧ ¬ (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
    rcases le_total U.card V.card with h|h
    · exact ⟨U,V,h,eqn,valid,fail⟩
    · exact ⟨V,U,h,by omega,⟨valid.1.symm,valid.2.2,valid.2.1⟩,fun r => fail (swap r)⟩
  have least (C D : Finset Plane) (v : (Disjoint C D ∧ DiamLeOne (C:Set Plane) ∧ DiamLeOne (D:Set Plane))) (f : ¬(∃ f : Plane → Plane, DiamLeOne (f '' (C : Set Plane)) ∧
    DiamLeOne (f '' (D : Set Plane)) ∧
    ∀ i ∈ C, ∀ j ∈ D, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j)))) :
      A.card+B.card≤C.card+D.card := by
    rw [base]; exact Nat.find_min' ex (show Bad _ from ⟨C,D,rfl,v,f⟩)
  have ab := minimal_columns valid fail least
  have ba := minimal_columns (A:=B) (B:=A) ⟨valid.1.symm,valid.2.2,valid.2.1⟩
    (fun r => fail (swap r)) (fun C D v f => by have := least C D v f; omega)
  have ns : ¬ (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0)) := fun s => fail (of_scored valid.1 s)
  have nc := fun h => fail (closed_columns valid.1 valid.2.1 valid.2.2 h)
  by_cases small : A.card≤2
  · exact ns (small_scores small)
  by_cases tri : A.card=3
  · exact fail (three_complete tri valid)
  have quad := shattered_bound valid ab.1
  by_cases row4 : A.card=4
  · exact fail (four A B valid row4 (by rw [row4] at quad; exact quad.trans (by decide)) ab.1 ba.1 ns)
  · exact fail (large A B valid (by omega) ordered quad ab.1 ba.1 ns nc)


end OMA.R_mo_242171_R1
end
