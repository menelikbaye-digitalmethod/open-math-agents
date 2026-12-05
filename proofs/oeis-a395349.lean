import OMAStatements.S_oeis_a395349

namespace Queens395349

open OMA.S_oeis_a395349

abbrev Pt := ℤ × ℤ

def base (k : ℕ) := (2*k-1)^2
def cell (k r : ℕ) : Pt :=
  if r < 2*k then (k, (r:ℤ)-k+1)
  else if r < 4*k then (3*(k:ℤ)-1-r, k)
  else if r < 6*k then (-(k:ℤ), 5*(k:ℤ)-1-r)
  else ((r:ℤ)-7*k+1,-(k:ℤ))

theorem base_eq (k : ℕ) (hk : 0 < k) : base k + 8*k = (2*k+1)^2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [base, Nat.mul_succ]
  ring

theorem ring_coord (k r : ℕ) (hk : 0 < k) (hr : r < 8*k) :
    spiral (base k+r) = cell k r := by
  have hl : 2*k-1 ≤ (base k+r).sqrt := Nat.le_sqrt.mpr (by simp [base, pow_two])
  have hu : (base k+r).sqrt < 2*k+1 := Nat.sqrt_lt.mpr (by
    rw [← pow_two, ← base_eq k hk]; omega)
  have hpos : 0 < base k := pow_pos (show 0 < 2*k-1 by omega) 2
  simp only [spiral, if_neg (show base k+r ≠ 0 by omega), show ((base k+r).sqrt+1)/2=k by omega,
    show base k + r - (2*k-1)^2 = r by change base k+r-base k = r; omega, cell]

theorem decode (c : ℕ) (hc : 0 < c) :
    ∃ k r, 0 < k ∧ r < 8*k ∧ c = base k+r := by
  let k := (c.sqrt+1)/2
  have hs : 1 ≤ c.sqrt := Nat.le_sqrt.mpr (by omega)
  have hk : 0 < k := by dsimp [k]; omega
  have hl : base k ≤ c := by
    have h : 2*k-1 ≤ c.sqrt := by dsimp [k]; omega
    exact (Nat.pow_le_pow_left h 2).trans (Nat.sqrt_le' c)
  have hu : c < base k + 8*k := by
    rw [base_eq k hk]
    have h : c.sqrt+1 ≤ 2*k+1 := by dsimp [k]; omega
    exact (Nat.lt_succ_sqrt' c).trans_le (Nat.pow_le_pow_left h 2)
  exact ⟨k,c-base k,hk,by omega,by omega⟩

theorem cell_bounds (k r : ℕ) (hr : r < 8*k) :
    -(k:ℤ) ≤ (cell k r).1 ∧ (cell k r).1 ≤ k ∧
    -(k:ℤ) ≤ (cell k r).2 ∧ (cell k r).2 ≤ k ∧
    ((cell k r).1 = k ∨ (cell k r).1 = -(k:ℤ) ∨
      (cell k r).2 = k ∨ (cell k r).2 = -(k:ℤ)) := by
  unfold cell
  split_ifs <;> simp <;> omega

theorem spiral_inj : Function.Injective spiral := by
  intro a b eq
  by_cases ha : a = 0
  · subst a
    by_contra hb
    obtain ⟨k,r,hk,hr,rfl⟩ := decode b (by omega)
    rw [ring_coord k r hk hr] at eq
    change ((0,0):Pt) = _ at eq
    have h := cell_bounds k r hr
    rw [← eq] at h
    simp at h
    omega
  by_cases hb : b = 0
  · subst b
    obtain ⟨k,r,hk,hr,rfl⟩ := decode a (by omega)
    rw [ring_coord k r hk hr] at eq
    change _ = ((0,0):Pt) at eq
    have h := cell_bounds k r hr
    rw [eq] at h
    simp at h
    omega
  obtain ⟨k,r,hk,hr,rfl⟩ := decode a (by omega)
  obtain ⟨l,s,hl,hs,rfl⟩ := decode b (by omega)
  rw [ring_coord k r hk hr,ring_coord l s hl hs] at eq
  have h := cell_bounds k r hr
  rw [eq] at h
  have h' := cell_bounds l s hs
  obtain rfl : k = l := by omega
  congr 1
  unfold cell at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

def bp (x : ℤ) : Pt := (x,x%2)
def rp (y : ℤ) : Pt := (if y%2=0 then -1 else 2,y)
abbrev validB (x : ℤ) := x ≠ -1 ∧ x ≠ 2
abbrev validR (y : ℤ) := y ≠ 0 ∧ y ≠ 1

def blackFile (k : ℕ) (right : Bool) : ℕ :=
  base k + (if right then k-1+k%2 else 5*k-1-k%2)
def redFile (k : ℕ) (top : Bool) : ℕ :=
  base k + (if top then (if k%2=0 then 3*k else 3*k-3)
    else (if k%2=0 then 7*k-2 else 7*k+1))

theorem black_coord (k : ℕ) (hk : 3 ≤ k) (right : Bool) :
    spiral (blackFile k right) = bp (if right then (k:ℤ) else -k) := by
  unfold blackFile
  rw [ring_coord _ _ (by omega) (by cases right <;> simp <;> omega)]
  cases right <;> simp [cell, bp, show k-1+k%2 < 2*k by omega,
    show ¬ 5*k-1-k%2 < 2*k by omega, show ¬ 5*k-1-k%2 < 4*k by omega,
    show 5*k-1-k%2 < 6*k by omega] <;> omega

theorem red_coord (k : ℕ) (hk : 3 ≤ k) (top : Bool) :
    spiral (redFile k top) = rp (if top then (k:ℤ) else -k) := by
  unfold redFile
  rw [ring_coord _ _ (by omega) (by cases top <;> simp <;> split <;> omega)]
  cases top <;> unfold rp cell <;> simp only [Bool.false_eq_true, reduceIte, ite_true]
    <;> split_ifs <;> simp_all <;> omega

theorem earlier_shell (k r c : ℕ) (hk : 3 ≤ k) (hr : r < 8*k) (hc : c < base k+r) :
    (∃ s, s < r ∧ spiral c = cell k s) ∨
    (-(k:ℤ) < (spiral c).1 ∧ (spiral c).1 < k ∧
      -(k:ℤ) < (spiral c).2 ∧ (spiral c).2 < k) := by
  by_cases h0 : c = 0
  · subst c
    right
    change -(k:ℤ) < 0 ∧ 0 < (k:ℤ) ∧ -(k:ℤ) < 0 ∧ 0 < (k:ℤ)
    omega
  obtain ⟨l,s,hl,hs,rfl⟩ := decode c (by omega)
  rw [ring_coord l s hl hs]
  by_cases h : l = k
  · subst l
    exact Or.inl ⟨s, by omega, rfl⟩
  right
  have hlt : l < k := by
    by_contra! hn
    have h' : 2*k+1 ≤ 2*l-1 := by omega
    have hsq := Nat.pow_le_pow_left h' 2
    rw [← base_eq k (by omega)] at hsq
    change base k + 8*k ≤ base l at hsq
    omega
  have := cell_bounds l s hs
  omega

theorem black_prefix (k c : ℕ) (hk : 3 ≤ k) (right : Bool) (hc : c < blackFile k right) :
    (if right then 1-(k:ℤ) else -k) ≤ (spiral c).1 ∧ (spiral c).1 ≤ k ∧
    1-(k:ℤ) ≤ (spiral c).2 ∧ (spiral c).2 ≤ (if right then (k:ℤ)-1 else k) := by
  unfold blackFile at hc
  rcases earlier_shell _ _ _ hk (by cases right <;> simp <;> omega) hc with ⟨s,hs,eq⟩|h
  · rw [eq]
    cases right <;> unfold cell <;> simp at hs ⊢ <;> split_ifs <;> simp only <;> omega
  · cases right <;> simp <;> omega

theorem red_prefix (k c : ℕ) (hk : 3 ≤ k) (top : Bool) (hc : c < redFile k top) :
    (if top then 1-(k:ℤ) else -k) ≤ (spiral c).1 ∧ (spiral c).1 ≤ k ∧
    (if top then 1-(k:ℤ) else -k) ≤ (spiral c).2 ∧ (spiral c).2 ≤ k := by
  unfold redFile at hc
  rcases earlier_shell _ _ _ hk (by cases top <;> simp <;> split <;> omega) hc with ⟨s,hs,eq⟩|h
  · rw [eq]
    cases top <;> unfold cell <;> simp at hs ⊢ <;> split_ifs at * <;> simp only <;> omega
  · cases top <;> simp <;> omega

def covers (s : Finset ℕ) (f : ℤ → Pt) (v : ℤ → Prop) (l h : ℤ) :=
  ∀ p, (∃ e ∈ s, spiral e = p) ↔ ∃ u, l ≤ u ∧ u ≤ h ∧ v u ∧ f u = p

theorem extend (s : Finset ℕ) (f : ℤ → Pt) (v : ℤ → Prop) (l h t : ℤ)
    (c : ℕ) (hc : spiral c = f t) (hv : v t) (hs : covers s f v l h)
    (ha : t = h+1 ∨ t = l-1) :
    covers (insert c s) f v (min l t) (max h t) := by
  intro p
  simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left, hc, hs p]
  constructor
  · rintro (hp|⟨u,hu1,hu2,hv',he⟩)
    · exact ⟨t, min_le_right .., le_max_right .., hv, hp⟩
    · exact ⟨u,(min_le_left ..).trans hu1,hu2.trans (le_max_left ..),hv',he⟩
  · rintro ⟨u,hu1,hu2,hv',he⟩
    by_cases h : u = t
    · exact Or.inl (h ▸ he)
    · exact Or.inr ⟨u,by omega,by omega,hv',he⟩

theorem separated {x y : ℤ} (hx : validB x) (hy : validR y) :
    ¬ queenAttacks (bp x) (rp y) ∧ ¬ queenAttacks (rp y) (bp x) := by
  unfold validB at hx
  unfold validR at hy
  unfold queenAttacks bp rp
  split_ifs <;> simp only <;> omega

def allowed (c : ℕ) (own enemy : Finset ℕ) :=
  c ∉ own ∪ enemy ∧ ∀ e ∈ enemy, ¬ queenAttacks (spiral c) (spiral e)

theorem least_cell (own enemy : Finset ℕ) (c : ℕ) (hc : allowed c own enemy)
    (hmin : ∀ i < c, ¬ allowed i own enemy) : nextCell (own ∪ enemy) enemy = c := by
  classical
  unfold nextCell
  rw [dif_pos ⟨c,hc⟩]
  exact le_antisymm (Nat.find_min' _ hc) (Nat.le_of_not_gt fun h => hmin _ h (Nat.find_spec (p := fun c => c ∉ own ∪ enemy ∧ ∀ e ∈ enemy, ¬ queenAttacks (spiral c) (spiral e)) ⟨c,hc⟩))

def Board (s : GameState) (bl bh rl rh : ℤ) :=
  covers s.black bp validB bl bh ∧ covers s.red rp validR rl rh

theorem own_blocks {s : Finset ℕ} {f : ℤ → Pt} {v : ℤ → Prop} {l h x : ℤ} {c : ℕ}
    (hs : covers s f v l h) (hl : l ≤ x) (hh : x ≤ h) (hv : v x)
    (he : f x = spiral c) : c ∈ s := by
  obtain ⟨e,hm,eq⟩ := (hs _).2 ⟨x,hl,hh,hv,he⟩
  simpa [spiral_inj eq] using hm

theorem enemy_blocks {own enemy : Finset ℕ} {f : ℤ → Pt} {v : ℤ → Prop}
    {l h : ℤ} {c : ℕ} (hc : allowed c own enemy) (hs : covers enemy f v l h)
    (u : ℤ) (hu : l ≤ u ∧ u ≤ h ∧ v u) : ¬ queenAttacks (spiral c) (f u) := by
  obtain ⟨e,hm,eq⟩ := (hs _).2 ⟨u,hu.1,hu.2.1,hu.2.2,rfl⟩
  exact eq ▸ hc.2 e hm

theorem good_black {s : GameState} {bl bh rl rh x : ℤ} {c : ℕ}
    (hs : Board s bl bh rl rh) (hv : validB x) (hnew : x < bl ∨ bh < x)
    (he : spiral c = bp x) : allowed c s.black s.red := by
  have hatk (e) (hm : e ∈ s.red) : ¬queenAttacks (spiral c) (spiral e) := by
    obtain ⟨y,_,_,hy,eq⟩ := (hs.2 _).1 ⟨e,hm,rfl⟩
    simpa [he,←eq] using (separated hv hy).1
  refine ⟨?_,hatk⟩
  intro hm
  rcases Finset.mem_union.mp hm with hb|hr
  · obtain ⟨u,h1,h2,_,eq⟩ := (hs.1 _).1 ⟨c,hb,he⟩
    have := congrArg Prod.fst eq
    change u = x at this
    omega
  · exact hatk c hr (Or.inl rfl)

theorem good_red {s : GameState} {bl bh rl rh y : ℤ} {c : ℕ}
    (hs : Board s bl bh rl rh) (hv : validR y) (hnew : y < rl ∨ rh < y)
    (he : spiral c = rp y) : allowed c s.red s.black := by
  have hatk (e) (hm : e ∈ s.black) : ¬queenAttacks (spiral c) (spiral e) := by
    obtain ⟨x,_,_,hx,eq⟩ := (hs.1 _).1 ⟨e,hm,rfl⟩
    simpa [he,←eq] using (separated hx hv).2
  refine ⟨?_,hatk⟩
  intro hm
  rcases Finset.mem_union.mp hm with hr|hb
  · obtain ⟨u,h1,h2,_,eq⟩ := (hs.2 _).1 ⟨c,hr,he⟩
    have := congrArg Prod.snd eq
    change u = y at this
    omega
  · exact hatk c hb (Or.inl rfl)

theorem black_pattern {s : GameState} {bl bh rl rh k : ℤ} (hs : Board s bl bh rl rh)
    (hk : 3 ≤ k) (hl : rl ≤ 1-k) (hh : k-1 ≤ rh) {c : ℕ}
    (hc : allowed c s.black s.red) (x y : ℤ) (hp : spiral c = (x,y))
    (hx : -k ≤ x ∧ x ≤ k) (hy : rl ≤ y ∧ y ≤ rh) :
    validB x ∧ bp x = (x,y) := by
  have nohit (t : ℤ) (ht : rl ≤ t ∧ t ≤ rh ∧ validR t) :=
    enemy_blocks hc hs.2 t ht
  have boundsY : y = 0 ∨ y = 1 := by
    by_contra! h
    exact nohit y ⟨hy.1,hy.2,h⟩ (by rw [hp]; exact Or.inr (Or.inl rfl))
  have h1 := nohit (-1) ⟨by omega,by omega,by decide⟩
  have h2 := nohit 2 ⟨by omega,by omega,by decide⟩
  rw [hp] at h1 h2
  norm_num [queenAttacks,rp] at h1 h2
  have hv : validB x := by unfold validB; omega
  refine ⟨hv,?_⟩
  have test (t : ℤ) : rl ≤ t → t ≤ rh → t ≠ 0 → t ≠ 1 →
      (x - y ≠ (if t%2=0 then -1 else 2) - t ∧ x+y ≠ (if t%2=0 then -1 else 2) + t) := by
    intro tl th h0 h1'
    have h := nohit t ⟨tl,th,h0,h1'⟩
    rw [hp] at h
    simp only [rp,queenAttacks,not_or] at h
    tauto
  change (x,x%2)=(x,y)
  congr 1
  by_contra hn
  have ts : (rl ≤ 2-x+y ∧ 2-x+y ≤ rh ∧ validR (2-x+y)) ∨
      (rl ≤ -1-x+y ∧ -1-x+y ≤ rh ∧ validR (-1-x+y)) ∨
      (rl ≤ x+y-2 ∧ x+y-2 ≤ rh ∧ validR (x+y-2)) ∨
      (rl ≤ x+y+1 ∧ x+y+1 ≤ rh ∧ validR (x+y+1)) := by
    unfold validR
    rcases boundsY with rfl|rfl <;> omega
  rcases ts with h|h|h|h
  all_goals obtain ⟨l,u,v,w⟩ := h
  all_goals have eq := test _ l u v w
  all_goals rcases boundsY with rfl|rfl <;> split_ifs at eq <;> omega

theorem red_pattern {s : GameState} {bl bh rl rh k : ℤ} (hs : Board s bl bh rl rh)
    (hk : 4 ≤ k) (hl : bl ≤ 1-k) (hh : k-1 ≤ bh) {c : ℕ}
    (hc : allowed c s.red s.black) (x y : ℤ) (hp : spiral c = (x,y))
    (hy : -k ≤ y ∧ y ≤ k) (hx : bl ≤ x ∧ x ≤ bh) :
    validR y ∧ rp y = (x,y) := by
  have nohit (t : ℤ) (ht : bl ≤ t ∧ t ≤ bh ∧ validB t) := enemy_blocks hc hs.1 t ht
  have boundsX : x = -1 ∨ x = 2 := by
    by_contra! h
    exact nohit x ⟨hx.1,hx.2,h⟩ (by rw [hp]; exact Or.inl rfl)
  have h1 := nohit 0 ⟨by omega,by omega,by decide⟩
  have h2 := nohit 1 ⟨by omega,by omega,by decide⟩
  rw [hp] at h1 h2
  norm_num [bp,queenAttacks] at h1 h2
  refine ⟨by unfold validR; omega,?_⟩
  have test (t : ℤ) : bl ≤ t → t ≤ bh → t ≠ -1 → t ≠ 2 →
      (x-y ≠ t-t%2 ∧ x+y ≠ t+t%2) := by
    intro tl th hm h2'
    have h := nohit t ⟨tl,th,hm,h2'⟩
    rw [hp] at h
    simp only [bp,queenAttacks,not_or] at h
    tauto
  unfold rp
  congr 1
  by_contra hn
  have ts : (bl ≤ x-y ∧ x-y ≤ bh ∧ validB (x-y)) ∨
      (bl ≤ x-y+1 ∧ x-y+1 ≤ bh ∧ validB (x-y+1)) ∨
      (bl ≤ x+y ∧ x+y ≤ bh ∧ validB (x+y)) ∨
      (bl ≤ x+y-1 ∧ x+y-1 ≤ bh ∧ validB (x+y-1)) := by
    unfold validB
    rcases boundsX with rfl|rfl <;> split_ifs at hn <;> omega
  rcases ts with h|h|h|h
  all_goals obtain ⟨l,u,v,w⟩ := h
  all_goals have eq := test _ l u v w
  all_goals rcases boundsX with rfl|rfl <;> split_ifs at hn <;> omega

def oldHi (k : ℕ) (first : Bool) : ℤ := if first then (k:ℤ)-1 else k
def newLo (k : ℕ) (first : Bool) : ℤ := if first then 1-(k:ℤ) else -k
def edge (k : ℕ) (first : Bool) : ℤ := if first then (k:ℤ) else -k

theorem halfRing (s : GameState) (k : ℕ) (hk : 4 ≤ k) (first : Bool)
    (hs : Board s (1-k) (oldHi k first) (1-k) (oldHi k first)) :
    blackMove s = blackFile k first ∧ redMove (afterBlack s) = redFile k first ∧
    Board (afterRed (afterBlack s)) (newLo k first) k (newLo k first) k := by
  have h0 : (4:ℤ) ≤ k := by exact_mod_cast hk
  have hright : oldHi k first ≥ (k:ℤ)-1 := by cases first <;> simp [oldHi]
  have hnew : edge k first < 1-k ∨ oldHi k first < edge k first := by
    cases first <;> simp [edge,oldHi]
  have hstep : edge k first = oldHi k first + 1 ∨ edge k first = (1-k)-1 := by
    cases first <;> simp [edge,oldHi]
  have hext (z : ℤ) (hz : newLo k first ≤ z ∧ z ≤ k) (hne : z ≠ edge k first) :
      1-(k:ℤ) ≤ z ∧ z ≤ oldHi k first := by
    cases first <;> simp [newLo,edge,oldHi] at * <;> omega
  have hbv : validB (edge k first) := by cases first <;> simp [edge,validB] <;> omega
  have hrv : validR (edge k first) := by cases first <;> simp [edge,validR] <;> omega
  have coordB : spiral (blackFile k first) = bp (edge k first) := black_coord k (by omega) first
  have coordR : spiral (redFile k first) = rp (edge k first) := red_coord k (by omega) first
  have hb : blackMove s = blackFile k first := by
    apply least_cell s.black s.red
    · exact good_black hs hbv hnew coordB
    · intro c hc ha
      have hp := black_prefix k c (by omega) first hc
      have ⟨hv,he⟩ := black_pattern hs (by omega : (3:ℤ) ≤ k) le_rfl hright ha
        (spiral c).1 (spiral c).2 rfl ⟨by cases first <;> simp_all; omega,hp.2.1⟩ hp.2.2
      have hne : (spiral c).1 ≠ edge k first := by
        intro heq
        exact (Nat.ne_of_lt hc) (spiral_inj (he.symm.trans ((congrArg bp heq).trans coordB.symm)))
      have h1 := hext _ ⟨hp.1,hp.2.1⟩ hne
      exact ha.1 (Finset.mem_union_left _ (own_blocks hs.1 h1.1 h1.2 hv he))
  have hbounds : min (1-(k:ℤ)) (edge k first) = newLo k first ∧
      max (oldHi k first) (edge k first) = k := by
    cases first <;> simp [edge,oldHi,newLo]; omega
  have hsB : Board (afterBlack s) (newLo k first) k (1-k) (oldHi k first) := by
    refine ⟨?_,hs.2⟩
    have e := extend _ _ _ _ _ _ _ coordB hbv hs.1 hstep
    simpa only [afterBlack,hb,hbounds.1,hbounds.2] using e
  have hr : redMove (afterBlack s) = redFile k first := by
    unfold redMove
    rw [Finset.union_comm]
    apply least_cell
    · exact good_red hsB hrv hnew coordR
    · intro c hc ha
      have hp := red_prefix k c (by omega) first hc
      have ⟨hv,he⟩ := red_pattern hsB h0
        (by cases first <;> simp [newLo]) (by omega) ha
        (spiral c).1 (spiral c).2 rfl ⟨by cases first <;> simp_all; omega,hp.2.2.2⟩
        ⟨hp.1,hp.2.1⟩
      have hne : (spiral c).2 ≠ edge k first := by
        intro heq
        exact (Nat.ne_of_lt hc) (spiral_inj (he.symm.trans ((congrArg rp heq).trans coordR.symm)))
      have h1 := hext _ hp.2.2 hne
      exact ha.1 (Finset.mem_union_left _ (own_blocks hsB.2 h1.1 h1.2 hv he))
  refine ⟨hb,hr,hsB.1,?_⟩
  have e := extend _ _ _ _ _ _ _ coordR hrv hsB.2 hstep
  simpa only [afterRed,hr,hbounds.1,hbounds.2] using e

def initB : Fin 5 → ℕ := ![0,2,18,28,38]
def initR : Fin 5 → ℕ := ![9,15,21,31,47]
def seed (n : ℕ) : GameState :=
  let earlier := Finset.univ.filter (fun i : Fin 5 => i.val < n)
  ⟨earlier.image initB, earlier.image initR⟩

theorem seeds (i : Fin 5) :
    blackMove (seed i) = initB i ∧ redMove (afterBlack (seed i)) = initR i ∧
    afterRed (afterBlack (seed i)) = seed (i+1) := by
  have hB : ∀ j : Fin 5,
      allowed (initB j) (seed j).black (seed j).red ∧
      ∀ t : Fin (initB j), ¬ allowed t.val (seed j).black (seed j).red := by
    unfold allowed
    decide +kernel
  let mid (i : Fin 5) : GameState := ⟨insert (initB i) (seed i).black,(seed i).red⟩
  have hR : ∀ j : Fin 5,
      allowed (initR j) (mid j).red (mid j).black ∧
      ∀ t : Fin (initR j), ¬ allowed t.val (mid j).red (mid j).black := by
    unfold allowed
    dsimp [mid]
    decide +kernel
  have hb : blackMove (seed i) = initB i := least_cell _ _ _ (hB i).1
    (fun t ht => (hB i).2 ⟨t,ht⟩)
  have hm : afterBlack (seed i) = mid i := by simp [afterBlack,mid,hb]
  have hr : redMove (mid i) = initR i := by
    unfold redMove
    rw [Finset.union_comm]
    exact least_cell _ _ _ (hR i).1 (fun t ht => (hR i).2 ⟨t,ht⟩)
  refine ⟨hb,hm ▸ hr,?_⟩
  rw [hm]
  simp only [afterRed,hr]
  change GameState.mk _ _ = GameState.mk _ _
  rw [GameState.mk.injEq]
  dsimp [mid]
  fin_cases i <;> decide +kernel

theorem state_seed (n : ℕ) (hn : n ≤ 5) : state n = seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih (by omega)]
    exact (seeds ⟨n,by omega⟩).2.2

theorem seed_board : Board (state 5) (-3) 3 (-3) 3 := by
  rw [state_seed 5 le_rfl]
  have hb : (seed 5).black = {0,2,18,28,38} := by decide
  have hr : (seed 5).red = {9,15,21,31,47} := by decide
  have c0 : spiral 0 = bp 0 := by decide +kernel
  have c2 : spiral 2 = bp 1 := by decide +kernel
  have c18 : spiral 18 = bp (-2) := by decide +kernel
  have c28 : spiral 28 = bp 3 := by decide +kernel
  have c38 : spiral 38 = bp (-3) := by decide +kernel
  have c9 : spiral 9 = rp (-1) := by decide +kernel
  have c15 : spiral 15 = rp 2 := by decide +kernel
  have c21 : spiral 21 = rp (-2) := by decide +kernel
  have c31 : spiral 31 = rp 3 := by decide +kernel
  have c47 : spiral 47 = rp (-3) := by decide +kernel
  constructor
  all_goals
    intro p
    simp only [hb,hr,Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,
      exists_eq_left,c0,c2,c18,c28,c38,c9,c15,c21,c31,c47]
    constructor
    · rintro (h|h|h|h|h)
      all_goals exact ⟨_,by decide,by decide,by decide,h⟩
    · rintro ⟨x,hl,hu,hv,rfl⟩
      interval_cases x <;> tauto

theorem rings (k : ℕ) (hk : 4 ≤ k) :
    Board (state (2*k-3)) (1-k) (k-1) (1-k) (k-1) := by
  induction k, hk using Nat.le_induction with
  | base => exact seed_board
  | succ k hk ih =>
    have h := (halfRing _ k hk true ih).2.2
    change Board (state ((2*k-3)+1)) (1-k) k (1-k) k at h
    have h' := (halfRing _ k hk false h).2.2
    change Board (state ((2*k-3)+1+1)) (-k) k (-k) k at h'
    convert h' using 2 <;> push_cast <;> omega

theorem high_values (k : ℕ) (hk : 4 ≤ k) :
    a (2*k-3) = redFile k true ∧ a (2*k-2) = redFile k false := by
  have h := halfRing _ k hk true (rings k hk)
  refine ⟨h.2.1,?_⟩
  have b := h.2.2
  change Board (state ((2*k-3)+1)) (1-k) k (1-k) k at b
  rw [show 2*k-2 = (2*k-3)+1 by omega]
  exact (halfRing _ k hk false b).2.1

theorem seed_value (i : Fin 5) : a i = initR i := by
  unfold a
  rw [state_seed i (by omega)]
  exact (seeds i).2.1

theorem base_jump (k : ℕ) (hk : 4 ≤ k) : base (k+2) = base k + 16*k + 8 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [base,Nat.mul_succ]
  ring

theorem jump (k : ℕ) (hk : 4 ≤ k) (top : Bool) : redFile (k+2) top =
    redFile k top + 8*(if top then 2*k-3 else 2*k-2) + 38 := by
  simp only [redFile,base_jump k hk,show (k+2)%2 = k%2 by omega]
  cases top <;> simp only [Bool.false_eq_true,reduceIte,ite_true] <;> split_ifs <;> omega

end Queens395349

open Queens395349 OMA.S_oeis_a395349 in
theorem OMA.solution : type_of% @OMA.S_oeis_a395349.main := by
  intro n
  by_cases h : n < 5
  · have s0 : a 0 = 9 := seed_value 0
    have s1 : a 1 = 15 := seed_value 1
    have s2 : a 2 = 21 := seed_value 2
    have s3 : a 3 = 31 := seed_value 3
    have s4 : a 4 = 47 := seed_value 4
    have s5 := (high_values 4 (by decide)).1
    have s6 := (high_values 4 (by decide)).2
    have s7 := (high_values 5 (by decide)).1
    have s8 := (high_values 5 (by decide)).2
    interval_cases n <;> norm_num [redFile,base] at * <;> omega
  let k := (n+3)/2
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hk' : 4 ≤ k+2 := by omega
  have hcases : n = 2*k-3 ∨ n = 2*k-2 := by dsimp [k]; omega
  rcases hcases with ho|he
  · rw [show n+4 = 2*(k+2)-3 by omega,(high_values _ hk').1,ho,(high_values _ hk).1]
    exact jump k hk true
  · rw [show n+4 = 2*(k+2)-2 by omega,(high_values _ hk').2,he,(high_values _ hk).2]
    exact jump k hk false
