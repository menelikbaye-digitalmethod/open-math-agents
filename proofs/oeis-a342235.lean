import OMAStatements.S_oeis_a342235
import Mathlib.Tactic

/-! The distance from the center of the tetrastix graph and the cardinalities
of its spheres. Source: https://oeis.org/A342235. -/

namespace Tetrastix

open OMA.S_oeis_a342235

def mag (t : ℤ) : ℤ := max t (-t)

def height (x y z : ℤ) : ℤ :=
  mag (x-1) + mag y + mag z + (if x ≠ 1 ∧ y = 0 ∧ z = 0 then 2 else 0)

def level (p : Vertex) : ℕ := (height p.val.1 p.val.2.1 p.val.2.2).toNat

lemma height_nonneg (x y z : ℤ) : 0 ≤ height x y z := by
  dsimp [height, mag]; split <;> omega

lemma level_cast (p : Vertex) : (level p : ℤ) = height p.val.1 p.val.2.1 p.val.2.2 :=
  Int.toNat_of_nonneg (height_nonneg _ _ _)

lemma level_zero (p : Vertex) : level p = 0 ↔ p = center := by
  rcases p with ⟨⟨x,y,z⟩, hp⟩
  constructor
  · intro h
    have e := level_cast (⟨(x,y,z),hp⟩ : Vertex)
    rw [h] at e
    simp only [height, mag, Nat.cast_zero] at e
    apply Subtype.ext
    change (x,y,z) = (1,0,0)
    simp only [Prod.mk.injEq]; split at e <;> omega
  · intro h; rw [h]; rfl

set_option maxHeartbeats 1500000 in
lemma level_step {p q : Vertex} (h : graph.Adj p q) : level p ≤ level q + 1 := by
  have hp := level_cast p
  have hq := level_cast q
  rcases p with ⟨⟨x,y,z⟩, ha⟩
  rcases q with ⟨⟨u,v,w⟩, hb⟩
  change near (x,y,z) (u,v,w) at h
  simp only [near, unitStep] at h
  simp only [admissible] at ha hb
  dsimp only [height, mag] at hp hq
  rcases h with ⟨hs,rfl,rfl⟩ | ⟨rfl,hs,rfl⟩ | ⟨rfl,rfl,hs⟩ <;>
    rcases hs with hs | hs <;> split at hp <;> split at hq <;> omega

def direction (t : ℤ) : ℤ := if 0 < t then -1 else 1

lemma direction_unit (t : ℤ) : direction t = 1 ∨ direction t = -1 := by
  dsimp [direction]; split <;> simp

lemma direction_down {t : ℤ} (ht : t ≠ 0) : mag (t + direction t) + 1 = mag t := by
  dsimp [direction, mag]; split <;> omega

lemma descend (p : Vertex) (hp : p ≠ center) :
    ∃ q : Vertex, graph.Adj p q ∧ level q + 1 = level p := by
  rcases p with ⟨⟨x,y,z⟩, ha⟩
  have mixed : ¬ (x%2 = y%2 ∧ y%2 = z%2) := ha
  have noncentral : ¬ (x=1 ∧ y=0 ∧ z=0) := by
    rintro ⟨rfl,rfl,rfl⟩; exact hp rfl
  have use (i j k : ℤ) (hb : admissible (i,j,k)) (h : near (x,y,z) (i,j,k))
      (he : height i j k + 1 = height x y z) :
      ∃ q : Vertex, graph.Adj ⟨(x,y,z),ha⟩ q ∧ level q + 1 = level ⟨(x,y,z),ha⟩ := by
    refine ⟨⟨(i,j,k),hb⟩,h,?_⟩
    have h₁ := level_cast (⟨(x,y,z),ha⟩ : Vertex)
    have h₂ := level_cast (⟨(i,j,k),hb⟩ : Vertex)
    dsimp only at h₁ h₂; omega
  by_cases haxis : y=0 ∧ z=0
  · obtain ⟨rfl,rfl⟩ := haxis
    apply use x 1 0
    · dsimp [admissible]; omega
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
    · dsimp [height, mag]; split_ifs <;> omega
  by_cases hx : x ≠ 1 ∧ y%2 ≠ z%2
  · let d := direction (x-1)
    have hd : d = 1 ∨ d = -1 := direction_unit _
    apply use (x+d) y z
    · dsimp [admissible]; omega
    · exact Or.inl ⟨by unfold unitStep; omega,rfl,rfl⟩
    · have he := direction_down (t := x-1) (by omega)
      change mag ((x-1)+d) + 1 = mag (x-1) at he
      unfold height
      rw [show x+d-1 = x-1+d by omega]
      simp only [if_neg (show ¬(x+d≠1 ∧ y=0 ∧ z=0) by omega),
        if_neg (show ¬(x≠1 ∧ y=0 ∧ z=0) by omega)]; omega
  by_cases hy : y ≠ 0 ∧ x%2 ≠ z%2
  · let d := direction y
    have hd : d = 1 ∨ d = -1 := direction_unit _
    have hn : ¬(x ≠ 1 ∧ y+d = 0 ∧ z=0) := by omega
    apply use x (y+d) z
    · dsimp [admissible]; omega
    · exact Or.inr (Or.inl ⟨rfl, by dsimp [unitStep]; omega, rfl⟩)
    · have he := direction_down hy.1
      change mag (y+d) + 1 = mag y at he
      simp only [height, if_neg hn, if_neg (show ¬(x≠1 ∧ y=0 ∧ z=0) by omega)]
      omega
  · have hz : z ≠ 0 ∧ x%2 ≠ y%2 := by omega
    let d := direction z
    have hd : d = 1 ∨ d = -1 := direction_unit _
    have hn : ¬(x ≠ 1 ∧ y=0 ∧ z+d=0) := by omega
    apply use x y (z+d)
    · dsimp [admissible]; omega
    · exact Or.inr (Or.inr ⟨rfl, rfl, by dsimp [unitStep]; omega⟩)
    · have he := direction_down hz.1
      change mag (z+d) + 1 = mag z at he
      simp only [height, if_neg hn, if_neg (show ¬(x≠1 ∧ y=0 ∧ z=0) by omega)]
      omega

lemma shortest_walk (n : ℕ) (p : Vertex) (he : level p = n) :
    ∃ w : graph.Walk p center, w.length = n := by
  induction n generalizing p with
  | zero =>
    obtain rfl := (level_zero p).mp he
    exact ⟨.nil,rfl⟩
  | succ n ih =>
    have h : p ≠ center := by intro h; have := (level_zero p).mpr h; omega
    obtain ⟨q, hq, hlev⟩ := descend p h
    obtain ⟨w, hw⟩ := ih q (by omega)
    exact ⟨.cons hq w, by simp [hw]⟩

lemma walk_bound {p q : Vertex} (w : graph.Walk p q) : level p ≤ level q + w.length := by
  induction w with
  | nil => simp
  | cons adj _ ih => have := level_step adj; simp only [SimpleGraph.Walk.length_cons]; omega

theorem distance (p : Vertex) : graph.dist center p = level p := by
  obtain ⟨w, hw⟩ := shortest_walk (level p) p rfl
  have reachable : graph.Reachable p center := ⟨w⟩
  obtain ⟨v, hv⟩ := reachable.exists_walk_length_eq_dist
  have low := walk_bound v
  have hc := (level_zero center).mpr rfl
  have high := graph.dist_le w
  rw [graph.dist_comm]; omega

-- In a transverse diamond, each of the four half-open sides has one copy of
-- every parameter 0 ≤ t < m. At even radius only one parity is admissible.
def side (i : Fin 4) (m t : ℤ) : ℤ × ℤ :=
  if i.val = 0 then (t,m-t) else if i.val = 1 then (m-t,-t)
  else if i.val = 2 then (-t,t-m) else (t-m,t)

lemma side_spec (i : Fin 4) (x m t : ℤ) (ht : 0 ≤ t) (hm : t < m) :
    mag (side i m t).1 + mag (side i m t).2 = m ∧
    (admissible (x,side i m t) ↔ m%2=1 ∨ t%2 ≠ x%2) := by
  fin_cases i <;> norm_num [side, mag, admissible] <;> omega

lemma side_unique (i j : Fin 4) (m t u : ℤ)
    (ht : 0 ≤ t ∧ t < m) (hu : 0 ≤ u ∧ u < m) (h : side i m t = side j m u) :
    i=j ∧ t=u := by
  fin_cases i <;> fin_cases j <;> norm_num [side, Prod.mk.injEq] at h ⊢ <;> omega

lemma side_cover (y z m : ℤ) (h : 0 < m) (he : mag y + mag z = m) :
    ∃ (i : Fin 4) (t : ℤ), (0 ≤ t ∧ t < m) ∧ side i m t = (y,z) := by
  dsimp [mag] at he
  by_cases h₀ : 0 ≤ y ∧ 0 < z
  · exact ⟨0,y,by omega,by norm_num [side]; omega⟩
  by_cases h₁ : 0 < y ∧ z ≤ 0
  · exact ⟨1,-z,by omega,by norm_num [side]; omega⟩
  by_cases h₂ : y ≤ 0 ∧ z < 0
  · exact ⟨2,-y,by omega,by norm_num [side]; omega⟩
  · exact ⟨3,z,by omega,by norm_num [side]; omega⟩

def width (m : ℕ) : ℕ := if m%2=1 then m else m/2

def parameter (x : ℤ) (m : ℕ) (j : Fin (width m)) : ℤ :=
  if m%2=1 then (j.val : ℤ) else 2 * (j.val : ℤ) + (1 - x%2)

lemma parameter_spec (x : ℤ) (m : ℕ) (j : Fin (width m)) :
    (0 ≤ parameter x m j ∧ parameter x m j < (m : ℤ)) ∧
    ((m:ℤ)%2=1 ∨ (parameter x m j)%2 ≠ x%2) := by
  have hj := j.isLt
  dsimp only [width] at hj
  by_cases h : m%2=1 <;> simp [parameter,h] at hj ⊢ <;> omega

lemma parameter_inj (x : ℤ) (m : ℕ) : Function.Injective (parameter x m) := by
  intro j k h
  apply Fin.ext
  by_cases hp : m%2=1 <;> simp [parameter,hp] at h <;> omega

lemma parameter_cover (x : ℤ) (m : ℕ) (t : ℤ) (h : 0 ≤ t ∧ t < (m:ℤ))
    (hp : (m:ℤ)%2=1 ∨ t%2 ≠ x%2) : ∃ j : Fin (width m), parameter x m j = t := by
  by_cases hm : m%2=1
  · refine ⟨⟨t.toNat,by simp [width,hm]; omega⟩,?_⟩
    simp [parameter,hm]; omega
  · refine ⟨⟨(t/2).toNat,by simp [width,hm]; omega⟩,?_⟩
    simp only [parameter,if_neg hm]; omega

def plane (x : ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.univ.image (fun p : Fin 4 × Fin (width m) => side p.1 m (parameter x m p.2))

lemma plane_mem (x y z : ℤ) (m : ℕ) : (y,z) ∈ plane x m ↔
    0 < m ∧ mag y + mag z = (m:ℤ) ∧ admissible (x,y,z) := by
  simp only [plane, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,j⟩,he⟩
    have ⟨hb,hp⟩ := parameter_spec x m j
    have hs := side_spec i x m _ hb.1 hb.2
    change side i m (parameter x m j) = (y,z) at he
    rw [he] at hs
    exact ⟨by omega,hs.1,hs.2.mpr hp⟩
  · rintro ⟨hm,he,hp⟩
    obtain ⟨i,t,hb,hs⟩ := side_cover y z m (by exact_mod_cast hm) he
    have ha := (side_spec i x m t hb.1 hb.2).2
    rw [hs] at ha
    obtain ⟨j,hj⟩ := parameter_cover x m t hb (ha.mp hp)
    exact ⟨(i,j),by simpa [hj] using hs⟩

def sliceNumber (m : ℕ) : ℕ := 4 * width m

lemma plane_card (x : ℤ) (m : ℕ) : (plane x m).card = sliceNumber m := by
  unfold plane
  rw [Finset.card_image_of_injective]
  · simp [sliceNumber]
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨hik,hjl⟩ := side_unique i k m _ _ (parameter_spec x m j).1 (parameter_spec x m l).1 h
    exact Prod.ext hik (parameter_inj x m hjl)

def slice (x : ℤ) (m : ℕ) : Finset Point := (plane x m).image (Prod.mk x)

lemma slice_mem (c x y z : ℤ) (m : ℕ) : (x,y,z) ∈ slice c m ↔
    x=c ∧ 0 < m ∧ mag y + mag z = (m:ℤ) ∧ admissible (x,y,z) := by
  simp only [slice, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    exact ⟨rfl,(plane_mem _ _ _ _).mp hp⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(y,z),(plane_mem _ _ _ _).mpr h,rfl,rfl⟩

lemma slice_card (x : ℤ) (m : ℕ) : (slice x m).card = sliceNumber m := by
  unfold slice
  rw [Finset.card_image_of_injective _ (by intro y z h; exact congrArg Prod.snd h), plane_card]

def twins (n m : ℕ) : Finset Point :=
  slice (1 + ((n:ℤ)-m)) m ∪ slice (1 - ((n:ℤ)-m)) m

lemma twins_mem (x y z : ℤ) (n m : ℕ) (hm : m ≤ n) : (x,y,z) ∈ twins n m ↔
    mag (x-1) = (n:ℤ)-m ∧ 0 < m ∧ mag y + mag z = (m:ℤ) ∧ admissible (x,y,z) := by
  simp only [twins, Finset.mem_union, slice_mem, ← or_and_right]
  have hx : (x = 1 + ((n:ℤ)-m) ∨ x = 1 - ((n:ℤ)-m)) ↔ mag (x-1) = (n:ℤ)-m := by
    unfold mag; omega
  rw [hx]

lemma twins_card (n m : ℕ) (hm : m < n) : (twins n m).card = 2 * sliceNumber m := by
  have h : Disjoint (slice (1 + ((n:ℤ)-m)) m) (slice (1 - ((n:ℤ)-m)) m) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y,z⟩ h₁ h₂
    rw [slice_mem] at h₁ h₂; omega
  rw [twins, Finset.card_union_of_disjoint h, slice_card, slice_card]; omega

def wings (n : ℕ) : Finset Point := (Finset.range n).biUnion (twins n)

lemma wings_card (n : ℕ) : (wings n).card = 2 * ∑ m ∈ Finset.range n, sliceNumber m := by
  unfold wings
  rw [Finset.card_biUnion, Finset.mul_sum]
  · exact Finset.sum_congr rfl (fun m hm => twins_card n m (Finset.mem_range.mp hm))
  · intro i hi j hj hij
    change Disjoint (twins n i) (twins n j)
    rw [Finset.disjoint_left]
    rintro ⟨x,y,z⟩ h₁ h₂
    rw [twins_mem x y z n i (by simpa using (Finset.mem_range.mp hi).le)] at h₁
    rw [twins_mem x y z n j (by simpa using (Finset.mem_range.mp hj).le)] at h₂
    omega

def body (n : ℕ) : Finset Point := slice 1 n ∪ wings n

lemma body_mem (x y z : ℤ) (n : ℕ) : (x,y,z) ∈ body n ↔
    admissible (x,y,z) ∧ ¬(y=0 ∧ z=0) ∧ mag (x-1) + mag y + mag z = (n:ℤ) := by
  simp only [body, wings, Finset.mem_union, slice_mem, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro (⟨rfl,hn,he,ha⟩ | ⟨m,hm,h⟩)
    · exact ⟨ha, by dsimp [mag] at he; omega, by simpa [mag] using he⟩
    · obtain ⟨hd,hm',he,ha⟩ := (twins_mem _ _ _ _ _ hm.le).mp h
      exact ⟨ha, by dsimp [mag] at he; omega, by omega⟩
  · rintro ⟨ha,hp,he⟩
    have hpos : 0 < mag y + mag z := by dsimp [mag]; omega
    by_cases hx : x = 1
    · left; subst x
      have he' : mag y + mag z = (n:ℤ) := by simpa [mag] using he
      exact ⟨rfl,by omega,he',ha⟩
    · right
      let m := (mag y + mag z).toNat
      have hcast : (m : ℤ) = mag y + mag z := Int.toNat_of_nonneg hpos.le
      have hxpos : 0 < mag (x-1) := by dsimp [mag]; omega
      have hm : m < n := by omega
      refine ⟨m,hm,(twins_mem _ _ _ _ _ hm.le).mpr ?_⟩
      exact ⟨by omega,by omega,hcast.symm,ha⟩

lemma body_card (n : ℕ) : (body n).card = sliceNumber n + 2 * ∑ m ∈ Finset.range n, sliceNumber m := by
  unfold body
  rw [Finset.card_union_of_disjoint, slice_card, wings_card]
  rw [Finset.disjoint_left]
  rintro ⟨x,y,z⟩ h₁ h₂
  obtain ⟨_,_,he,_⟩ := (slice_mem _ _ _ _ _).mp h₁
  obtain ⟨m,hm,h⟩ := Finset.mem_biUnion.mp h₂
  have hlt := Finset.mem_range.mp hm
  obtain ⟨_,_,he',_⟩ := (twins_mem _ _ _ _ _ hlt.le).mp h
  omega

def axis (n : ℕ) : Finset Point :=
  if n=0 then {(1,0,0)} else if 4 ≤ n ∧ n%2=0 then
    {(1+((n:ℤ)-2),0,0),(1-((n:ℤ)-2),0,0)} else ∅

def axisNumber (n : ℕ) : ℕ := if n=0 then 1 else if 4 ≤ n ∧ n%2=0 then 2 else 0

lemma axis_mem (x y z : ℤ) (n : ℕ) : (x,y,z) ∈ axis n ↔
    admissible (x,y,z) ∧ y=0 ∧ z=0 ∧ height x y z = (n:ℤ) := by
  unfold axis
  split_ifs <;>
    simp only [Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, Prod.mk.injEq,
      admissible, height, mag] <;> split_ifs <;> try omega
  all_goals
    simp only [false_iff]
    rintro ⟨hp,rfl,rfl,he⟩
    norm_num at hp he
    omega

lemma axis_card (n : ℕ) : (axis n).card = axisNumber n := by
  unfold axis axisNumber
  split_ifs with h h <;> try simp
  have hne : (1+((n:ℤ)-2), (0:ℤ), (0:ℤ)) ≠ (1-((n:ℤ)-2),0,0) := by
    simp only [ne_eq, Prod.mk.injEq]; omega
  simp [hne]

def shell (n : ℕ) : Finset Point := body n ∪ axis n

lemma shell_mem (x y z : ℤ) (n : ℕ) : (x,y,z) ∈ shell n ↔
    admissible (x,y,z) ∧ height x y z = (n:ℤ) := by
  rw [shell, Finset.mem_union, body_mem, axis_mem]
  by_cases h : y=0 ∧ z=0
  · obtain ⟨rfl,rfl⟩ := h; simp
  · have h' : ¬(x≠1 ∧ y=0 ∧ z=0) := by tauto
    simp only [height, if_neg h', add_zero]; tauto

def shellEquiv (n : ℕ) : {p : Vertex // graph.dist center p = n} ≃ ↥(shell n) where
  toFun p := ⟨p.val.val, (shell_mem _ _ _ _).mpr ⟨p.val.property, by
    rw [← level_cast, ← distance, p.property]⟩⟩
  invFun q :=
    let h := (shell_mem _ _ _ _).mp q.property
    ⟨⟨q.val,h.1⟩, by rw [distance]; exact_mod_cast (level_cast (⟨q.val,h.1⟩ : Vertex)).trans h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma count (n : ℕ) : a n = sliceNumber n + 2 * ∑ m ∈ Finset.range n, sliceNumber m + axisNumber n := by
  have h : Disjoint (body n) (axis n) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y,z⟩ h₁ h₂
    rw [body_mem] at h₁; rw [axis_mem] at h₂; tauto
  have he := Nat.card_congr (shellEquiv n)
  change a n = Nat.card ↥(shell n) at he
  rw [he, Nat.card_eq_fintype_card, Fintype.card_coe, shell, Finset.card_union_of_disjoint h,
    body_card,axis_card]

lemma second (i : ℕ) : (a (i+2) : ℤ) - 2*(a (i+1):ℤ) + a i =
    (sliceNumber (i+2) : ℤ) - sliceNumber i + axisNumber (i+2) - 2 * axisNumber (i+1) + axisNumber i := by
  simp only [count, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

end Tetrastix

theorem OMA.solution : type_of% @OMA.S_oeis_a342235.main := by
  intro i
  rw [Tetrastix.second]
  rcases i with _ | _ | _ | i
  · decide
  · decide
  · decide
  · by_cases h : i%2=0
    · have h₃ : (i+3)%2=1 := by omega
      have h₄ : (i+4)%2=0 := by omega
      have h₅ : (i+5)%2=1 := by omega
      simp [Tetrastix.sliceNumber, Tetrastix.width, Tetrastix.axisNumber, Nat.add_assoc,h₃,h₄,h₅]
      omega
    · have h₃ : (i+3)%2=0 := by omega
      have h₄ : (i+4)%2=1 := by omega
      have h₅ : (i+5)%2=0 := by omega
      simp [Tetrastix.sliceNumber, Tetrastix.width, Tetrastix.axisNumber, Nat.add_assoc,h₃,h₄,h₅]
      omega
