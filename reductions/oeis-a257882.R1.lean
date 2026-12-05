import OMAStatements.S_oeis_a257882

/-!
# Negative differences in Kimberling’s backward-first rule

Source: Clark Kimberling, OEIS A257882. Statement formalization by Sudharsan Rajendiran.
Credit: @Brean0.

A missing negative difference would force eventual visits within each residue class to occur in
increasing order. A fixed unused positive multiple of that difference’s magnitude would then
bound every sufficiently late forward step, contradicting their distinctness.
-/

namespace Kimberling

open OMA.S_oeis_a257882 (step state x y)

/-- The two alternatives of the greedy rule, including their optimality. -/
theorem step_cases (A D : List ℤ) :
    let a := A.headD 0
    let h := step A D
    (1-a≤h ∧ h<0 ∧ h∉D ∧ a+h∉A ∧
      ∀ t, 1-a≤t → t<0 → t∉D → a+t∉A → t≤h) ∨
    (0<h ∧ h∉D ∧ a+h∉A ∧
      (∀ t, 1-a≤t → t<0 → t∉D → a+t∉A → False) ∧
      ∀ t, 0<t → t∉D → a+t∉A → h≤t) := by
  classical
  let a := A.headD 0
  let B : Set ℤ := {h | 1-a≤h ∧ h<0 ∧ h∉D ∧ a+h∉A}
  let F : Set ℤ := {h | 0<h ∧ h∉D ∧ a+h∉A}
  have bb : BddAbove B := ⟨0,fun t ht => le_of_lt ht.2.1⟩
  have bf : BddBelow F := ⟨0,fun t ht => le_of_lt ht.1⟩
  have fnon : F.Nonempty := by
    obtain ⟨b,hb⟩ := A.toFinset.finite_toSet.bddAbove
    obtain ⟨c,hc⟩ := D.toFinset.finite_toSet.bddAbove
    let t := max 0 (max c (b-a))+1
    have ht : 0<t ∧ c<t ∧ b<a+t := by dsimp [t]; omega
    refine ⟨t,ht.1,?_,?_⟩
    · intro mem
      have := hc (show t∈(D.toFinset : Set ℤ) by simpa using mem)
      omega
    · intro mem
      have := hb (show a+t∈(A.toFinset : Set ℤ) by simpa using mem)
      omega
  dsimp only
  change (1-a ≤ step A D ∧ _ ∧ _ ∧ _ ∧ _) ∨ _
  by_cases b : B.Nonempty
  · have hs : step A D = sSup B := if_pos b
    have hm := Int.csSup_mem b bb
    exact Or.inl (hs ▸ ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,
      fun t h1 h2 h3 h4 => le_csSup bb (show t∈B from ⟨h1,h2,h3,h4⟩)⟩)
  · have hs : step A D = sInf F := if_neg b
    have hm := Int.csInf_mem fnon bf
    exact Or.inr (hs ▸ ⟨hm.1,hm.2.1,hm.2.2,
      fun t h1 h2 h3 h4 => b ⟨t,h1,h2,h3,h4⟩,
      fun t h1 h2 h3 => csInf_le bf (show t∈F from ⟨h1,h2,h3⟩)⟩)

theorem x_add (a d : ℤ) (n : ℕ) : x a d (n+1)=x a d n+y a d (n+1) := rfl

theorem pos_mem (a d z : ℤ) (n : ℕ) : z∈(state a d n).1 ↔ ∃ i≤n, x a d i=z := by
  induction n with
  | zero => simp [state,x,eq_comm]
  | succ n ih =>
    change z∈(x a d (n+1) :: (state a d n).1) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,hi,he⟩)
      · exact ⟨_,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨i,by omega,he⟩

theorem diff_mem (a d z : ℤ) (n : ℕ) : z∈(state a d n).2 ↔ ∃ i≤n, y a d i=z := by
  induction n with
  | zero => simp [state,y,eq_comm]
  | succ n ih =>
    change z∈(y a d (n+1) :: (state a d n).2) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,hi,he⟩)
      · exact ⟨_,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨i,by omega,he⟩

theorem choices (a d : ℤ) (n : ℕ) :
    let X := x a d n
    let Y := y a d (n+1)
    (1-X≤Y ∧ Y<0 ∧ (¬∃i≤n, y a d i=Y) ∧ (¬∃i≤n,x a d i=X+Y) ∧
      ∀ t, 1-X≤t → t<0 → (¬∃i≤n,y a d i=t) → (¬∃i≤n,x a d i=X+t) → t≤Y) ∨
    (0<Y ∧ (¬∃i≤n,y a d i=Y) ∧ (¬∃i≤n,x a d i=X+Y) ∧
      (∀ t, 1-X≤t → t<0 → (¬∃i≤n,y a d i=t) → (¬∃i≤n,x a d i=X+t) → False) ∧
      ∀ t, 0<t → (¬∃i≤n,y a d i=t) → (¬∃i≤n,x a d i=X+t) → Y≤t) := by
  have h := step_cases (state a d n).1 (state a d n).2
  dsimp only at h ⊢
  simp only [diff_mem,pos_mem] at h
  exact h

theorem basics (a d : ℤ) (ha:0≤a) :
    Function.Injective (x a d) ∧ Function.Injective (y a d) ∧
    (∀ n, 0≤x a d n) ∧ (∀ n, 0<x a d (n+1)) ∧ (∀ n, y a d (n+1)≠0) := by
  have fresh (n) : (¬∃i≤n, y a d i=y a d (n+1)) ∧
      (¬∃i≤n, x a d i=x a d (n+1)) := by
    rw [x_add]
    rcases choices a d n with ⟨_,_,hy,hx,_⟩|⟨_,hy,hx,_⟩ <;> exact ⟨hy,hx⟩
  have inj (f:ℕ→ℤ) (h:∀ n,¬∃i≤n,f i=f (n+1)) : Function.Injective f := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      exact h j ⟨i,by omega,he⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      exact h i ⟨j,by omega,he.symm⟩
  have hnon (n) : 0≤x a d n := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [x_add]
      rcases choices a d n with ⟨h,_,_,_,_⟩|⟨h,_,_,_,_⟩ <;> omega
  refine ⟨inj _ (fun n => (fresh n).2),inj _ (fun n => (fresh n).1), hnon,?_,?_⟩
  · intro n
    rw [x_add]
    have := hnon n
    rcases choices a d n with ⟨h,_,_,_,_⟩|⟨h,_,_,_,_⟩ <;> omega
  · intro n
    rcases choices a d n with ⟨_,h,_,_,_⟩|⟨h,_,_,_,_⟩ <;> omega

end Kimberling

namespace Kimberling

open OMA.S_oeis_a257882 (x y)

/-- An injective integer sequence eventually leaves each bounded interval. -/
theorem avoid_Icc (f : ℕ→ℤ) (hi:Function.Injective f) (l u : ℤ) :
    ∃ N : ℕ, ∀ n≥N, ¬(l≤f n ∧ f n≤u) := by
  have hfinite : (f ⁻¹' Set.Icc l u).Finite := Set.Finite.preimage hi.injOn (Set.finite_Icc ..)
  obtain ⟨b,hb⟩ := hfinite.bddAbove
  refine ⟨b+1,fun n hn hy => ?_⟩
  have := hb (show n∈f ⁻¹' Set.Icc l u from hy)
  omega

lemma initial_bound (f : ℕ→ℤ) (b : ℕ) : ∃ K : ℤ, ∀ i≤b, f i≤K := by
  obtain ⟨K,hK⟩ := ((Set.finite_Iic b).image f).bddAbove
  exact ⟨K,fun i hi => hK ⟨i,hi,rfl⟩⟩

/-- For every nonnegative initial position and every initial difference,
Kimberling's backward-first rule uses every negative integer as a difference. -/
theorem all_negative (a d : ℤ) (ha:0≤a) (h : ℤ) (hh:h<0) :
    ∃ n : ℕ, y a d n=h := by
  classical
  by_contra! missing
  let X := x a d
  let Y := y a d
  let k := -h
  have hk : 0<k := by dsimp [k]; omega
  obtain ⟨injX,injY,nonneg,_,nonzero⟩ := basics a d ha
  have move (n:ℕ) : X (n+1)=X n+Y (n+1) := x_add a d n
  obtain ⟨nx,ex⟩ := avoid_Icc X injX 0 k
  obtain ⟨ny,ey⟩ := avoid_Icc Y injY (-k) (-1)
  let N := max nx ny
  have predLate (n:ℕ) (hn : N≤n) : ∃ j<n, X j=X n-k := by
    have hx := ex n (by dsimp [N] at hn; omega)
    have hy := ey (n+1) (by dsimp [N] at hn; omega)
    have hx₀ : 0≤X n := nonneg n
    have hxk : 1-X n ≤ -k := by omega
    have never : ¬∃j≤n, Y j= -k := by
      rintro ⟨j,_,hj⟩
      exact missing j (by simpa [k,Y] using hj)
    by_contra! bad
    have free : ¬∃j≤n, X j=X n+(-k) := by
      rintro ⟨j,hj,he⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|hlt
      · omega
      · exact bad j hlt (by omega)
    rcases choices a d n with ⟨_,neg,_,_,opt⟩|⟨_,_,_,back,_⟩
    · have force := opt (-k) hxk (by omega) never free
      change -k≤Y (n+1) at force
      change Y (n+1)<0 at neg
      omega
    · exact back (-k) hxk (by omega) never free
  obtain ⟨M,hM⟩ := initial_bound X N
  have pred (j:ℕ) (hj:M<X j) : ∃ i<j, X i=X j-k := by
    apply predLate
    by_contra! hbad
    exact (not_lt_of_ge (hM j hbad.le)) hj
  -- Within a residue class above M, each upward step of size k needs
  -- one more time index than its predecessor.
  have chain (n:ℕ) (hn:M<X n) (l:ℕ) :
      ∀ j : ℕ, X j=X n+(l:ℤ)*k → n+l≤j := by
    induction l with
    | zero =>
      intro j he
      have same := injX (show X j=X n by simpa using he)
      omega
    | succ l ih =>
      intro j he
      have same : X j=X n+(l:ℤ)*k+k := by push_cast at he; linarith
      have positive : 0≤(l:ℤ)*k := by positivity
      obtain ⟨i,hi,eq⟩ := pred j (by omega)
      have := ih i (by omega)
      omega
  obtain ⟨NX,large⟩ := avoid_Icc X injX 0 M
  have grows (n:ℕ) (hn:NX≤n) : M<X n := by
    have := large n hn
    have hn0 : 0≤X n := nonneg n
    omega
  obtain ⟨B,hB⟩ := initial_bound Y (NX+1)
  let l := B.natAbs+2
  let H : ℤ := (l:ℤ)*k
  have hl : 2≤l := by dsimp [l]; omega
  have hBl : B<(l:ℤ) := by dsimp [l]; omega
  have hlH : (l:ℤ)≤H := by
    change (l:ℤ)≤(l:ℤ)*k
    nlinarith [mul_nonneg (Int.natCast_nonneg l) (show 0≤k-1 by omega)]
  have Hpos : 0<H := by omega
  have noH (j:ℕ) : Y j≠H := by
    intro he
    by_cases hj : j≤NX+1
    · have := hB j hj
      omega
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      have e : X (i+1)=X i+(l:ℤ)*k := by rw [move,he]
      have := chain i (grows i (by omega)) l (i+1) e
      omega
  have smallForward (n:ℕ) (hn:NX≤n) (hp:0<Y (n+1)) : Y (n+1)≤H := by
    have hf : ¬∃i≤n, X i=X n+H := by
      rintro ⟨i,hi,he⟩
      have := chain n (grows n hn) l i he
      omega
    rcases choices a d n with ⟨_,neg,_,_,_⟩|⟨_,_,_,_,opt⟩
    · change Y (n+1)<0 at neg
      omega
    · apply opt H Hpos _ hf
      rintro ⟨i,_,hi⟩
      exact noH i hi
  obtain ⟨ny',ey'⟩ := avoid_Icc Y injY 1 H
  let t := max NX ny'
  have neg (n:ℕ) (hn:t≤n) : Y (n+1)<0 := by
    have hNZ : Y (n+1)≠0 := nonzero n
    have exc := ey' (n+1) (by dsimp [t] at hn; omega)
    by_contra! hbad
    have := smallForward n (by dsimp [t] at hn; omega) (by omega)
    omega
  have descend (i:ℕ) : X (t+i)+(i:ℤ)≤X t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have stepNeg := neg (t+i) (by omega)
      have stepMove := move (t+i)
      rw [show t+(i+1)=t+i+1 by omega,Int.natCast_succ]
      omega
  let m := (X t).natAbs+1
  have bound := descend m
  have positive : 0≤X (t+m) := nonneg _
  have beyond : X t < (m:ℤ) := by dsimp [m]; omega
  omega

end Kimberling

namespace OMA.R_oeis_a257882_R1
open OMA.S_oeis_a257882

/-- Every positive position is reached. The initial value supplies zero when it is required. -/
def H1 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → ∀ v : ℤ, 0 < v → ∃ n : ℕ, x a d n = v

/-- Every positive difference occurs for the initial differences covered by Kimberling's conjecture. -/
def H2 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ h : ℤ, 0 < h → ∃ n : ℕ, y a d n = h

theorem assemble_at (a d : ℤ) (ha : 0 ≤ a)
    (xi : Function.Injective (x a d)) (yi : Function.Injective (y a d))
    (xp : ∀ n : ℕ, 0 < x a d (n+1)) (yn : ∀ n : ℕ, y a d (n+1) ≠ 0)
    (neg : ∀ h : ℤ, h < 0 → ∃ n : ℕ, y a d n = h)
    (hp : H1) (hd : H2) :
    (a = 0 → Set.BijOn (x a d) Set.univ {m : ℤ | 0 ≤ m}) ∧
    (0 < a → Set.BijOn (x a d) Set.univ {m : ℤ | 0 < m}) ∧
    (d = 0 → Set.BijOn (y a d) Set.univ Set.univ) ∧
    (0 < d → Set.BijOn (y a d) Set.univ {m : ℤ | m ≠ 0}) := by
  have x0 : x a d 0 = a := rfl
  have y0 : y a d 0 = d := rfl
  have posX (v : ℤ) (hv : 0 < v) : v ∈ (x a d) '' Set.univ := by
    obtain ⟨n,hn⟩ := hp a d ha v hv
    exact ⟨n,Set.mem_univ _,hn⟩
  have diff (h : ℤ) (hn : h ≠ 0) (hd' : 0 ≤ d) : h ∈ (y a d) '' Set.univ := by
    obtain ⟨n,hv⟩ := (lt_or_gt_of_ne hn).elim (neg h) (hd a d ha hd' h)
    exact ⟨n,Set.mem_univ _,hv⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro hz
    refine ⟨?_,xi.injOn,?_⟩
    · intro n _
      cases n with
      | zero => exact x0 ▸ ha
      | succ n => exact (xp n).le
    · intro v hv
      change 0 ≤ v at hv
      rcases hv.eq_or_lt with he | ht
      · exact ⟨0,Set.mem_univ _,x0.trans (hz.trans he)⟩
      · exact posX v ht
  · intro hpos
    refine ⟨?_,xi.injOn,fun v hv => posX v hv⟩
    intro n _
    cases n with
    | zero => exact x0 ▸ hpos
    | succ n => exact xp n
  · intro hz
    refine ⟨fun _ _ => Set.mem_univ _, yi.injOn, ?_⟩
    intro v _
    by_cases hv : v = 0
    · exact ⟨0,Set.mem_univ _,y0.trans (hz.trans hv.symm)⟩
    · exact diff v hv (le_of_eq hz.symm)
  · intro hpos
    refine ⟨?_,yi.injOn,fun v hv => diff v hv hpos.le⟩
    intro n _
    cases n with
    | zero => exact y0 ▸ hpos.ne'
    | succ n => exact yn n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257882.main := by
  intro hPos hDiff a d ha
  obtain ⟨xi, yi, _, xp, yn⟩ := Kimberling.basics a d ha
  exact assemble_at a d ha xi yi xp yn (Kimberling.all_negative a d ha) hPos hDiff

end OMA.R_oeis_a257882_R1
