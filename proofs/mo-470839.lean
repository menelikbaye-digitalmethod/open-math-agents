import OMAStatements.S_mo_470839

namespace ChainOfOpens

def Point := ℕ ⊕ Option ℕ

def left (i : ℕ) : Point := Sum.inl i
def right (i : ℕ) : Point := Sum.inr (some i)
def middle : Point := Sum.inr none

theorem casesPoint (x : Point) : (∃ i, x=left i) ∨ x=middle ∨ ∃ i, x=right i := by
  rcases x with i | (_ | i)
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i,rfl⟩)

def nice (s : Set Point) : Prop :=
  (∀ i j, i ≤ j → right j ∈ s → right i ∈ s) ∧
  (∀ i j, i ≤ j → left i ∈ s → left j ∈ s) ∧
  (∀ i, left i ∈ s → middle ∈ s) ∧
  (middle ∈ s → (∀ i, right i ∈ s) ∧ ∃ i, left i ∈ s)

def space : TopologicalSpace Point where
  IsOpen := nice
  isOpen_univ := by simp [nice]
  isOpen_inter s t hs ht := by
    obtain ⟨sr,sl,sm,st⟩ := hs
    obtain ⟨tr,tl,tm,tt⟩ := ht
    refine ⟨fun i j hij h => ⟨sr i j hij h.1,tr i j hij h.2⟩,
      fun i j hij h => ⟨sl i j hij h.1,tl i j hij h.2⟩,
      fun i h => ⟨sm i h.1,tm i h.2⟩,?_⟩
    intro h
    obtain ⟨a,ha⟩ := (st h.1).2
    obtain ⟨b,hb⟩ := (tt h.2).2
    exact ⟨fun i => ⟨(st h.1).1 i,(tt h.2).1 i⟩,
      max a b,sl _ _ (le_max_left _ _) ha,tl _ _ (le_max_right _ _) hb⟩
  isOpen_sUnion S hs := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro i j h ⟨s,hs',hj⟩
      exact ⟨s,hs',(hs s hs').1 i j h hj⟩
    · rintro i j h ⟨s,hs',hi⟩
      exact ⟨s,hs',(hs s hs').2.1 i j h hi⟩
    · rintro i ⟨s,hs',hi⟩
      exact ⟨s,hs',(hs s hs').2.2.1 i hi⟩
    · rintro ⟨s,hs',hm⟩
      obtain ⟨hr,i,hi⟩ := (hs s hs').2.2.2 hm
      exact ⟨fun j => ⟨s,hs',hr j⟩,i,s,hs',hi⟩

def member : Point → Point → Prop
  | .inl i, .inr (some j) => j < i
  | .inl _, _ => False
  | .inr none, .inr (some _) => True
  | .inr none, _ => False
  | .inr (some i), .inl j => i ≤ j
  | .inr (some _), _ => True

def cut (x : Point) : Set Point := {y | member x y}

theorem cut_nice (x : Point) : nice (cut x) := by
  rcases casesPoint x with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩
  · refine ⟨fun a b ab h => lt_of_le_of_lt ab h,fun _ _ _ h => h.elim,
      fun _ h => h.elim, fun h => h.elim⟩
  · exact ⟨fun _ _ _ _ => trivial,fun _ _ _ h => h.elim,fun _ h => h.elim,fun h => h.elim⟩
  · exact ⟨fun _ _ _ _ => trivial,fun _ _ ab h => le_trans h ab,fun _ _ => trivial,
      fun _ => ⟨fun _ => trivial,i,(show i ≤ i from le_rfl)⟩⟩

theorem classify {s : Set Point} (h : nice s) : ∃ x, s=cut x := by
  classical
  obtain ⟨hr,hl,hm,ht⟩ := h
  by_cases a : ∃ i, left i ∈ s
  · let i := Nat.find a
    have inS : left i ∈ s := Nat.find_spec a
    have mid := hm i inS
    refine ⟨right i,?_⟩
    ext x
    rcases casesPoint x with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
    · exact ⟨fun hj => Nat.find_min' a hj,fun hj => hl i j hj inS⟩
    · exact iff_true_intro mid
    · exact iff_true_intro ((ht mid).1 j)
  · have mid : middle ∉ s := fun h => a (ht h).2
    by_cases b : ∃ i, right i ∉ s
    · let i := Nat.find b
      have out : right i ∉ s := Nat.find_spec b
      refine ⟨left i,?_⟩
      ext x
      rcases casesPoint x with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
      · exact iff_false_intro (fun h => a ⟨j,h⟩)
      · exact iff_false_intro mid
      · change right j ∈ s ↔ j < i
        exact ⟨fun h => lt_of_not_ge (fun hij => out (hr i j hij h)),
          fun h => not_not.mp (Nat.find_min b h)⟩
    · refine ⟨middle,?_⟩
      ext x
      rcases casesPoint x with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
      · exact iff_false_intro (fun h => a ⟨j,h⟩)
      · exact iff_false_intro mid
      · exact iff_true_intro (by by_contra z; exact b ⟨j,z⟩)

theorem cut_inj : Function.Injective cut := by
  intro x y eq
  have both (p : Point) := Set.ext_iff.mp eq p
  rcases casesPoint x with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ <;>
    rcases casesPoint y with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
  · have a : (i < i ↔ i < j) := both (right i)
    have b : (j < i ↔ j < j) := both (right j)
    congr 1 <;> omega
  · exact (lt_irrefl i ((both (right i)).mpr trivial)).elim
  · exact False.elim ((both middle).mpr trivial)
  · exact (lt_irrefl j ((both (right j)).mp trivial)).elim
  · rfl
  · exact False.elim ((both middle).mpr trivial)
  · exact False.elim ((both middle).mp trivial)
  · exact False.elim ((both middle).mp trivial)
  · have a : (i ≤ i ↔ j ≤ i) := both (left i)
    have b : (i ≤ j ↔ j ≤ j) := both (left j)
    congr 1 <;> omega

def nextPoint : Point → Point
  | .inl j => left (j+1)
  | .inr none => middle
  | .inr (some j) => right (j+1)

theorem cylinder (v x : Point) : v ∈ cut x ↔ x ∈ cut (nextPoint v) := by
  rcases casesPoint v with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ <;>
    rcases casesPoint x with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
  all_goals first | rfl | exact (Nat.lt_succ_iff).symm | exact Nat.lt_succ_iff | exact Nat.succ_le_iff.symm

end ChainOfOpens

open ChainOfOpens

theorem OMA.solution : type_of% @OMA.S_mo_470839.main := by
  classical
  letI : TopologicalSpace Point := space
  have op x : IsOpen (cut x) := cut_nice x
  refine ⟨Point,space,?_,Prop,sierpinskiSpace,?_⟩
  · intro eq
    have h : @IsOpen _ space (cut (left 1)) := op _
    rw [eq, TopologicalSpace.isOpen_top_iff] at h
    rcases h with h | h
    · have e : right 0 ∈ cut (left 1) := (by decide : 0 < 1)
      rw [h] at e
      exact e
    · have e : middle ∉ cut (left 1) := id
      exact e (h.symm ▸ Set.mem_univ _)
  · letI : TopologicalSpace C(Point,Prop) :=
      TopologicalSpace.induced (fun f : C(Point,Prop) => (f : Point → Prop)) inferInstance
    let F (x : Point) : C(Point,Prop) :=
      ⟨fun v => v ∈ cut x, continuous_Prop.mpr (op x)⟩
    have inj : Function.Injective F := by
      intro x y eq
      apply cut_inj
      ext v
      exact Iff.of_eq (congrArg (fun m : C(Point,Prop) => m v) eq)
    have surj : Function.Surjective F := by
      intro m
      obtain ⟨x,hx⟩ := classify (s := {v | m v}) (continuous_Prop.mp m.continuous)
      exact ⟨x,ContinuousMap.ext fun v => propext (Set.ext_iff.mp hx v).symm⟩
    let e := Equiv.ofBijective F ⟨inj,surj⟩
    have forward : Continuous F := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro v
      apply continuous_Prop.mpr
      convert op (nextPoint v) using 1
      ext x
      exact cylinder v x
    have inverse : Continuous e.symm := by
      apply continuous_def.mpr
      intro s hs
      obtain ⟨x,rfl⟩ := classify hs
      have evalOpen (v : Point) : IsOpen (e.symm ⁻¹' cut (nextPoint v)) := by
        have coeCont : Continuous (fun m : C(Point,Prop) => (m : Point → Prop)) := continuous_induced_dom
        have heval := continuous_Prop.mp ((continuous_apply v).comp coeCont)
        convert heval using 1
        ext m
        change e.symm m ∈ cut (nextPoint v) ↔ m v
        rw [← cylinder]
        change F (e.symm m) v ↔ m v
        rw [show F (e.symm m) = m from e.apply_symm_apply m]
      rcases casesPoint x with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩
      · cases i with
        | zero =>
          have he : cut (left 0) = ∅ := by
            ext v
            rcases casesPoint v with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩ <;> first | rfl | exact iff_false_intro (Nat.not_lt_zero _) | exact iff_true_intro (Nat.zero_le _)
          simp [he]
        | succ j => exact evalOpen (left j)
      · exact evalOpen middle
      · cases i with
        | zero =>
          have he : cut (right 0) = Set.univ := by
            ext v
            rcases casesPoint v with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩ <;> first | rfl | exact iff_false_intro (Nat.not_lt_zero _) | exact iff_true_intro (Nat.zero_le _)
          simp [he]
        | succ j => exact evalOpen (right j)
    exact ⟨(show Point ≃ₜ C(Point,Prop) from ⟨e,forward,inverse⟩).symm⟩
