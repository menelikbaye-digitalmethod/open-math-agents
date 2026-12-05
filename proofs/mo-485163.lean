import OMAStatements.S_mo_485163
import Mathlib

open Set OMA.S_mo_485163

namespace DoubleMaze

variable {p q : ℂ} {A B : Set ℂ}

private lemma recover (hp : p ∉ B) (hq : q ∉ A) {c : Pair}
    (hc : c ∈ matching p q A B) : contacts p q (pose p q c) = c := by
  obtain ⟨hx,hy,_⟩ := hc
  have h : q - c.1 ≠ 0 := sub_ne_zero.mpr (fun e ↦ hq (e.symm ▸ hx))
  have k : c.2 - p ≠ 0 := sub_ne_zero.mpr (fun e ↦ hp (e ▸ hy))
  refine Prod.ext ?_ ?_
  · rfl
  · dsimp [contacts,pose]
    field_simp
    ring

private theorem geometric (p q : ℂ) (A B : Set ℂ) (a b : Pair)
    (hp : p ∉ B) (hq : q ∉ A) (ha : a ∈ matching p q A B) (hb : b ∈ matching p q A B) :
    JoinedIn (legal p q A B) (pose p q a) (pose p q b) ↔ JoinedIn (matching p q A B) a b := by
  constructor
  · intro h
    have hu {s : Pair} (hs : s ∈ legal p q A B) : s.1 ≠ 0 := by
      have := hs.1
      rintro hz
      simp [hz] at this
    have hcont : ContinuousOn (contacts p q) (legal p q A B) := by
      unfold contacts
      fun_prop (disch := exact fun _ hs ↦ hu hs)
    have hh := h.map_continuousOn hcont
    rw [recover hp hq ha, recover hp hq hb] at hh
    apply hh.mono
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hs.2.1,hs.2.2,?_⟩
    simp [contacts,hs.1]
  · intro h
    have dn {c : Pair} (hc : c ∈ matching p q A B) : c.2 - p ≠ 0 :=
      sub_ne_zero.mpr (fun e ↦ hp (e ▸ hc.2.1))
    have hcont : ContinuousOn (pose p q) (matching p q A B) := by
      unfold pose
      fun_prop (disch := exact fun _ hc ↦ dn hc)
    apply (h.map_continuousOn hcont).mono
    rintro _ ⟨c,hc,rfl⟩
    refine ⟨?_,?_,?_⟩
    · simp [pose,hc.2.2, norm_ne_zero_iff.mpr (dn hc)]
    · simpa only [recover hp hq hc] using hc.1
    · simpa only [recover hp hq hc] using hc.2.1

/-- Closedness and finiteness prevent a continuous path from crossing a gap
between two components of the intersection graph. -/
private lemma finite_chain {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hj : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, JoinedIn (C i) x y)
    {i j : ι} {a b : X} (ha : a ∈ C i) (hb : b ∈ C j) :
    JoinedIn (⋃ k, C k) a b ↔ Relation.ReflTransGen (fun h k ↦ (C h ∩ C k).Nonempty) i j := by
  classical
  let reaches := Relation.ReflTransGen (fun h k ↦ (C h ∩ C k).Nonempty) i
  constructor
  · rintro ⟨γ,hγ⟩
    let L := ⋃ k : {k // reaches k}, C k
    let R := ⋃ k : {k // ¬reaches k}, C k
    have dis : Disjoint L R := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,hu⟩ := mem_iUnion.mp hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hy
      exact v.property (u.property.tail ⟨x,hu,hv⟩)
    have cover : range γ ⊆ L ∪ R := by
      rintro _ ⟨t,rfl⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hγ t)
      by_cases h : reaches k
      · exact Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
    have split := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_range γ.continuous) L R
      (isClosed_iUnion_of_finite fun k ↦ hc k) (isClosed_iUnion_of_finite fun k ↦ hc k)
      cover (by rw [dis.inter_eq, inter_empty])
    have al : a ∈ L := mem_iUnion.mpr ⟨⟨i,.refl⟩,ha⟩
    by_contra hn
    have br : b ∈ R := mem_iUnion.mpr ⟨⟨j,hn⟩,hb⟩
    rcases split with hl | hr
    · exact Set.disjoint_left.mp dis (hl ⟨1,γ.target⟩) br
    · exact Set.disjoint_left.mp dis al (hr ⟨0,γ.source⟩)
  · intro h
    induction h generalizing b with
    | refl => exact (hj _ _ ha _ hb).mono (subset_iUnion C _)
    | tail _ edge ih =>
      obtain ⟨v,hv,hv'⟩ := edge
      exact (ih hv).trans ((hj _ _ hv' _ hb).mono (subset_iUnion C _))

private lemma off {ι : Type*} {p : ℂ} (F : ι → Branch p) : p ∉ groove F := by
  intro h
  obtain ⟨i,r,hr,he⟩ := mem_iUnion.mp h
  have := (F i).radial r hr
  rw [he, sub_self, norm_zero] at this
  linarith [(F i).positive, hr.1]

private lemma cells {ι κ : Type*} (F : ι → Branch q) (G : κ → Branch p) :
    matching p q (groove F) (groove G) = ⋃ k, cell F G k := by
  ext c
  constructor
  · rintro ⟨hx,hy,he⟩
    obtain ⟨i,r,hr,hx⟩ := mem_iUnion.mp hx
    obtain ⟨j,s,hs,hy⟩ := mem_iUnion.mp hy
    have eq : r = s := by
      rw [← (F i).radial r hr, ← (G j).radial s hs, hx, hy, norm_sub_rev]
      exact he
    subst s
    exact mem_iUnion.mpr ⟨(i,j), r, ⟨hr,hs⟩, Prod.ext hx hy⟩
  · intro h
    obtain ⟨⟨i,j⟩,r,⟨hr,hs⟩,rfl⟩ := mem_iUnion.mp h
    refine ⟨mem_iUnion.mpr ⟨i,r,hr,rfl⟩,mem_iUnion.mpr ⟨j,r,hs,rfl⟩,?_⟩
    dsimp
    rw [norm_sub_rev, (F i).radial r hr, (G j).radial r hs]

private theorem graph (n m : ℕ) (p q : ℂ) (F : Fin n → Branch q) (G : Fin m → Branch p)
    (a b : Pair) (i j : Fin n × Fin m) (ha : a ∈ cell F G i) (hb : b ∈ cell F G j) :
    JoinedIn (legal p q (groove F) (groove G)) (pose p q a) (pose p q b) ↔
    Relation.ReflTransGen (fun h k ↦ (cell F G h ∩ cell F G k).Nonempty) i j := by
  have mem {z k} (hz : z ∈ cell F G k) : z ∈ matching p q (groove F) (groove G) := by
    rw [cells]; exact mem_iUnion.mpr ⟨k,hz⟩
  rw [geometric _ _ _ _ _ _ (off G) (off F) (mem ha) (mem hb), cells]
  let dom (k : Fin n × Fin m) := Icc (F k.1).lo (F k.1).hi ∩ Icc (G k.2).lo (G k.2).hi
  have ct (k) : ContinuousOn (fun r ↦ ((F k.1).loc r, (G k.2).loc r)) (dom k) :=
    ((F k.1).cont.mono inter_subset_left).prodMk ((G k.2).cont.mono inter_subset_right)
  apply finite_chain _ _ _ ha hb
  · intro k
    exact ((isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn (ct k)).isClosed
  · rintro k _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    have convex : Convex ℝ (dom k) := (convex_Icc _ _).inter (convex_Icc _ _)
    exact ((convex.isPathConnected ⟨r,hr⟩).joinedIn r hr s hs).map_continuousOn (ct k)

end DoubleMaze

theorem OMA.solution : type_of% @OMA.S_mo_485163.main :=
  ⟨DoubleMaze.geometric, DoubleMaze.graph⟩