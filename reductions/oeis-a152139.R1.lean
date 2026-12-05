import OMAStatements.S_oeis_a152139
-- Credit: @minimumnz
/-! Count realizations from connected components of forced position equalities. -/
namespace OMA.R_oeis_a152139_R1
open OMA.S_oeis_a152139
noncomputable section
private abbrev Posn (m : ℕ) := Bool × Fin m
private abbrev Shift (m : ℕ) := Bool × Bool × Fin m
private def hit {m : ℕ} {α : Type} (f : Posn m → α) (s : Shift m) : Prop :=
  ∀ j k : Fin m, k.val = s.2.2.val+j.val → f (s.1,k) = f (s.2.1,j)

private def forced {m : ℕ} (R : Finset (Shift m)) (a b : Posn m) : Prop :=
  ∃ s ∈ R, ∃ j k : Fin m, k.val=s.2.2.val+j.val ∧ a=(s.1,k) ∧ b=(s.2.1,j)

private def components {m : ℕ} (R : Finset (Shift m)) := Nat.card (Quot (forced R))

private def closed {m : ℕ} (R : Finset (Shift m)) : Prop :=
  ∀ s, hit (Quot.mk (forced R)) s → s ∈ R

/-- Deletion and contraction of forbidden overlaps. The base case only counts
components in a finite graph on the two rows of positions. -/
private def ways {m : ℕ} (q : ℕ) (R : Finset (Shift m)) : List (Shift m) → ℕ
  | [] => q ^ components R
  | s::L => ways q R L - ways q (insert s R) L
termination_by L => L.length

/-- The binary autocorrelation realization theorem of Guibas and Odlyzko. -/
def H1 : Prop := ∀ (m q : ℕ) (_ : 0 < m) (x : Fin m → Fin q),
  ∃ y : Fin m → Fin 2, cor y y = cor x x

/-- Positivity of the component-count recursion when there is a proper cross
overlap. This criterion involves only subsets of 4m shifts and integer arithmetic. -/
def H2 : Prop := ∀ (m : ℕ) (_ : 0 < m) (R : Finset (Shift m)), closed R →
  (∀ i : Fin m, i.val=0 → (false,true,i) ∉ R) →
  (∃ s ∈ R, s.1 ≠ s.2.1) → 0 < ways 4 R (Finset.univ \ R).toList

private theorem respects {m : ℕ} {α : Type} {R : Finset (Shift m)} {f : Posn m → α} :
    (∀ s ∈ R, hit f s) ↔ ∀ a b, forced R a b → f a=f b := by
  constructor
  · rintro h _ _ ⟨s,hs,j,k,hk,rfl,rfl⟩
    exact h s hs j k hk
  · intro h s hs j k hk
    exact h _ _ ⟨s,hs,j,k,hk,rfl,rfl⟩

private def pool {m : ℕ} (q : ℕ) (R : Finset (Shift m)) (L : List (Shift m)) :
    Finset (Posn m → Fin q) := by
  classical
  exact Finset.univ.filter fun f => (∀ s ∈ R, hit f s) ∧ ∀ s ∈ L, ¬hit f s

private theorem mem_pool {m q : ℕ} {R : Finset (Shift m)} {L : List (Shift m)}
    {f : Posn m → Fin q} : f ∈ pool q R L ↔ (∀ s ∈ R, hit f s) ∧ ∀ s ∈ L, ¬hit f s := by
  classical
  simp [pool]

private def assignments {m : ℕ} (q : ℕ) (R : Finset (Shift m)) :
    ↥(pool q R []) ≃ (Quot (forced R) → Fin q) where
  toFun f := Quot.lift f.val (respects.mp (mem_pool.mp f.property).1)
  invFun g := ⟨fun x => g (Quot.mk _ x),mem_pool.mpr ⟨respects.mpr
    (fun _ _ h => congrArg g (Quot.sound h)), by simp⟩⟩
  left_inv _ := rfl
  right_inv g := by funext x; induction x using Quot.inductionOn; rfl

theorem count_ways {m : ℕ} (q : ℕ) (R : Finset (Shift m)) (L : List (Shift m)) :
    ways q R L = (pool q R L).card := by
  classical
  induction L generalizing R with
  | nil =>
    have e := Nat.card_congr (assignments q R)
    rw [Nat.card_fun] at e
    simpa [ways, components, Nat.card_eq_fintype_card] using e.symm
  | cons s L ih =>
    have pos : (pool q R L).filter (fun f => hit f s) = pool q (insert s R) L := by
      ext f; simp [mem_pool]; tauto
    have neg : (pool q R L).filter (fun f => ¬hit f s) = pool q R (s::L) := by
      ext f; simp [mem_pool]; tauto
    have e := Finset.card_filter_add_card_filter_not (s := pool q R L) (fun f => hit f s)
    rw [pos,neg] at e
    rw [ways,ih,ih]; omega

private def observed {m : ℕ} {α : Type} (f : Posn m → α) : Finset (Shift m) := by
  classical
  exact Finset.univ.filter (hit f)

private theorem mem_observed {m : ℕ} {α : Type} {f : Posn m → α} {s : Shift m} :
    s ∈ observed f ↔ hit f s := by classical simp [observed]

theorem observed_closed {m : ℕ} {α : Type} (f : Posn m → α) : closed (observed f) := by
  let g : Quot (forced (observed f)) → α := Quot.lift f
    (respects.mp (fun _ h => mem_observed.mp h))
  intro s hs
  apply mem_observed.mpr
  intro j k hk
  exact congrArg g (hs j k hk)

private def encode {m q : ℕ} (x y : Fin m → Fin q) : Posn m → Fin q :=
  fun p => if p.1 then y p.2 else x p.2

private theorem cor_comp {m q v : ℕ} (g : Fin q → Fin v) (hg : Function.Injective g)
    (x y : Fin m → Fin q) : cor (g ∘ x) (g ∘ y) = cor x y := by
  funext i; simp [cor,hg.eq_iff]

private theorem distinct_of_same {m q v : ℕ} (hm : 0 < m) {x y : Fin m → Fin q}
    {x' y' : Fin m → Fin v} (hxy : x ≠ y) (h : cor x' y'=cor x y) : x' ≠ y' := by
  intro e; subst y'
  let z : Fin m := ⟨0,hm⟩
  have t : cor x' x' z = true := by
    apply decide_eq_true
    intro j k hk
    exact congrArg x' (Fin.ext (by simpa [z] using hk))
  rw [congrFun h z] at t
  have hh := of_decide_eq_true t
  apply hxy; funext j; exact hh j j (by simp [z])

private theorem realize {m q : ℕ} (hm : 0 < m) (h1 : H1) (h2 : H2)
    (x y : Fin m → Fin q) (hxy : x ≠ y) :
    ∃ u v : Fin m → Fin 4, u ≠ v ∧ corMat u v = corMat x y := by
  classical
  let f := encode x y
  let R := observed f
  have hzero (i : Fin m) (hi : i.val=0) : (false,true,i) ∉ R := by
    intro h
    have hh := mem_observed.mp h
    apply hxy; funext j
    exact hh j j (by simp [hi])
  by_cases cross : ∃ s ∈ R, s.1 ≠ s.2.1
  · have positive := h2 m hm R (observed_closed f) hzero cross
    rw [count_ways,Finset.card_pos] at positive
    obtain ⟨g,hg⟩ := positive
    obtain ⟨pos,neg⟩ := mem_pool.mp hg
    have eq (s : Shift m) : hit g s ↔ hit f s := by
      by_cases hs : s ∈ R
      · exact iff_of_true (pos s hs) (mem_observed.mp hs)
      · exact iff_of_false (neg s (by simpa using hs)) (fun h => hs (mem_observed.mpr h))
    let u := fun j => g (false,j)
    let v := fun j => g (true,j)
    have c (a b : Bool) :
        cor (fun j => g (a,j)) (fun j => g (b,j)) =
        cor (fun j => f (a,j)) (fun j => f (b,j)) := by
      funext i
      exact decide_eq_decide.mpr (eq (a,b,i))
    have hxy' : cor u v=cor x y := by simpa [corMat,u,v,f,encode] using c false true
    refine ⟨u,v,distinct_of_same hm hxy hxy',?_⟩
    exact Prod.ext (by simpa [corMat,u,f,encode] using c false false)
      (Prod.ext hxy' (Prod.ext (by simpa [corMat,u,v,f,encode] using c true false)
        (by simpa [corMat,v,f,encode] using c true true)))
  · obtain ⟨u,hu⟩ := h1 m q hm x
    obtain ⟨v,hv⟩ := h1 m q hm y
    let a : Fin 2 → Fin 4 := fun i => ⟨i.val,by omega⟩
    let b : Fin 2 → Fin 4 := fun i => ⟨i.val+2,by omega⟩
    have ia : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun t : Fin 4 => t.val) h)
    have ib : Function.Injective b := by
      intro i j h; have e := congrArg Fin.val h; apply Fin.ext; simpa [b] using e
    have split (i j : Fin 2) : a i ≠ b j := by
      intro h; have e := congrArg Fin.val h; simp only [a,b] at e; omega
    have old (c d : Bool) (cd : c ≠ d) (i : Fin m) : ¬hit f (c,d,i) :=
      fun h => cross ⟨_,mem_observed.mpr h,cd⟩
    let z : Fin m := ⟨0,hm⟩
    have uv (i : Fin m) : ¬hit (encode (a ∘ u) (b ∘ v)) (false,true,i) :=
      fun h => split _ _ (h z i (by simp [z]))
    have vu (i : Fin m) : ¬hit (encode (a ∘ u) (b ∘ v)) (true,false,i) :=
      fun h => split _ _ (h z i (by simp [z])).symm
    have xy : cor (a ∘ u) (b ∘ v)=cor x y := by
      funext i; exact decide_eq_decide.mpr (iff_of_false (uv i) (old false true (by decide) i))
    have yx : cor (b ∘ v) (a ∘ u)=cor y x := by
      funext i; exact decide_eq_decide.mpr (iff_of_false (vu i) (old true false (by decide) i))
    exact ⟨_,_,distinct_of_same hm hxy xy,Prod.ext ((cor_comp a ia u u).trans hu)
      (Prod.ext xy (Prod.ext yx ((cor_comp b ib v v).trans hv)))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152139.main := by
  classical
  intro h1 h2 m q hm hq
  have eq : attained m q = attained m 4 := by
    ext M
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,v,hu,he⟩ := realize hm h1 h2 x y (Finset.mem_filter.mp hp).2
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,he⟩
    · intro h
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp h
      let e : Fin 4 → Fin q := Fin.castLE (by omega)
      have ie : Function.Injective e := Fin.castLE_injective _
      have huv : u ≠ v := (Finset.mem_filter.mp hp).2
      have ne : e ∘ u ≠ e ∘ v := by intro h; exact huv (funext fun i => ie (congrFun h i))
      exact Finset.mem_image.mpr ⟨(e ∘ u,e ∘ v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,
        Prod.ext (cor_comp e ie u u) (Prod.ext (cor_comp e ie u v)
          (Prod.ext (cor_comp e ie v u) (cor_comp e ie v v)))⟩
  simp [b,eq]
end
end OMA.R_oeis_a152139_R1
