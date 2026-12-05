import OMAStatements.S_oeis_a377092

namespace FibGreedy

open OMA.S_oeis_a377092

private def Seen (z : ℕ → ℤ) (t : ℕ) (x : ℤ) : Prop := ∃ j ≤ t, z j = x

private theorem seen_succ {z : ℕ → ℤ} {t : ℕ} {x : ℤ} :
    Seen z (t+1) x ↔ Seen z t x ∨ x = z (t+1) := by
  constructor
  · rintro ⟨j,h,rfl⟩
    rcases Nat.le_or_eq_of_le_succ h with h | rfl
    · exact Or.inl ⟨j,h,rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j,h,rfl⟩ | rfl)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨_,le_rfl,rfl⟩

private def Reach (u x : ℤ) : Prop := ∃ j, (Nat.fib j : ℤ) = |u-x|

private structure Greedy (z : ℕ → ℤ) : Prop where
  fresh : ∀ t, ¬ Seen z t (z (t+1))
  best : ∀ t x, ¬ Seen z t x → Reach (z t) x → |z (t+1)| ≤ |x|

private theorem nearby {u x : ℤ} (h : |u-x| = 1 ∨ |u-x| = 2) : Reach u x := by
  rcases h with h | h
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨3, by rw [h]; decide⟩

private theorem reflected {z : ℕ → ℤ} (g : Greedy z) : Greedy (fun n => -z n) := by
  constructor
  · rintro t ⟨i,h,e⟩
    exact g.fresh t ⟨i,h,by dsimp at e; omega⟩
  · rintro t x hx ⟨i,hi⟩
    have h := g.best t (-x) (by rintro ⟨j,h,e⟩; exact hx ⟨j,h,by dsimp; omega⟩)
      ⟨i, by rw [show z t - -x = -(-z t - x) by ring, abs_neg]; exact hi⟩
    simpa using h

private def Full (z : ℕ → ℤ) (t : ℕ) (l r : ℤ) : Prop := ∀ x, Seen z t x ↔ -l ≤ x ∧ x ≤ r

private theorem flip {z : ℕ → ℤ} {t l r} (h : Full z t l r) :
    Full (fun n => -z n) t r l := by
  intro x
  have e : Seen (fun n => -z n) t x ↔ Seen z t (-x) := by
    constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by dsimp at *; omega⟩
  rw [e,h]; omega

private def Finished (z : ℕ → ℤ) (l y : ℤ) := ∃ t, Full z t l y ∧ y-1 ≤ z t ∧ z t ≤ y

/- Once the descent turns, its visited points above the current position are isolated.
   Thus the next missing point is either one or two steps to the right. -/
private theorem sweep {z : ℕ → ℤ} (g : Greedy z) (l y : ℤ) (t : ℕ)
    (hc : 0 ≤ z t) (hy : z t ≤ y) (hyb : y ≤ l+1)
    (top : Seen z t y) (inside : ∀ x, Seen z t x → -l ≤ x ∧ x ≤ y)
    (filled : ∀ x, -l ≤ x → x ≤ z t → Seen z t x)
    (sep : ∀ i, z t < i → i < y → ¬ (Seen z t i ∧ Seen z t (i+1))) : Finished z l y := by
  by_cases done : ∀ x, -l ≤ x → x ≤ y → Seen z t x
  · refine ⟨t, fun x => ⟨inside x, fun h => done x h.1 h.2⟩, ?_,hy⟩
    by_contra! hh
    exact sep (z t+1) (by omega) (by omega) ⟨done _ (by omega) (by omega),done _ (by omega) (by omega)⟩
  · have hole : ∃ x, z t < x ∧ x ≤ y ∧ ¬ Seen z t x ∧ |z t-x| ≤ 2 ∧
          (∀ j, z t < j → j < x → Seen z t j) := by
      by_cases h1 : Seen z t (z t+1)
      · have far : z t+1 < y := by
          by_contra! h
          apply done; intro x hxl hxy
          by_cases hx : x ≤ z t
          · exact filled _ hxl hx
          · convert h1 using 1; omega
        exact ⟨z t+2, by omega,by omega,fun h => sep _ (by omega) far ⟨h1,by convert h using 1; omega⟩,
          by rw [abs_le]; omega,fun j hj hj' => by convert h1 using 1; omega⟩
      · have hlt : z t < y := by
          by_contra! h; apply done; intro x hl hr; exact filled _ hl (by omega)
        exact ⟨_,by omega,by omega,h1,by rw [abs_le]; omega,by intros; omega⟩
    obtain ⟨x,hx,hxy,missing,hd,nearer⟩ := hole
    have hxy' : x < y := lt_of_le_of_ne hxy (fun e => missing (e ▸ top))
    have bound := g.best t x missing (nearby (by rw [abs_of_nonpos (by omega : z t-x ≤ 0)] at *; omega))
    rw [abs_of_nonneg (by omega : 0 ≤ x),abs_le] at bound
    have fresh := g.fresh t
    have eq : z (t+1) = x := by
      by_contra! ne
      by_cases h : z (t+1) ≤ z t
      · exact fresh (filled _ (by omega) h)
      · exact fresh (nearer _ (by omega) (by omega))
    apply sweep g l y (t+1) (by omega) (by omega) hyb (seen_succ.mpr (.inl top))
    · intro j hj; rcases seen_succ.mp hj with hj | hj
      · exact inside _ hj
      · omega
    · intro j hj hje; apply seen_succ.mpr
      by_cases h : j ≤ z t
      · exact .inl (filled _ hj h)
      · by_cases e : j = x
        · exact .inr (by omega)
        · exact .inl (nearer j (by omega) (by omega))
    · intro j hj hjy hboth
      exact sep j (by omega) hjy ⟨(seen_succ.mp hboth.1).resolve_right (by omega),
        (seen_succ.mp hboth.2).resolve_right (by omega)⟩
termination_by (y-z t).toNat

/- On entry into the gap the walk descends to its bottom. While its distance to the
   bottom is at least two, a jump of two guarantees it leaves no adjacent visited pair. -/
private theorem descend {z : ℕ → ℤ} (g : Greedy z) (l r y : ℤ) (t : ℕ)
    (hr : 0 ≤ r) (hc : r < z t) (hy : z t ≤ y) (hb : y ≤ l+1)
    (top : Seen z t y) (inside : ∀ x, Seen z t x → -l ≤ x ∧ x ≤ y)
    (filled : ∀ x, -l ≤ x → x ≤ r → Seen z t x)
    (gap : ∀ x, r < x → x < z t → ¬ Seen z t x)
    (sep : ∀ i, z t ≤ i → i < y → ¬ (Seen z t i ∧ Seen z t (i+1))) : Finished z l y := by
  by_cases bottom : z t = r+1
  · apply sweep g l y t (by omega) hy hb top inside
    · intro x hl hx; by_cases e : x = z t
      · exact ⟨t,le_rfl,e.symm⟩
      · exact filled x hl (by omega)
    · intro i hi; exact sep i (by omega)
  · let b := max (r+1) (z t-2)
    have b1 : r < b := by dsimp [b]; omega
    have b2 : b < z t := by dsimp [b]; omega
    have bound := g.best t b (gap b b1 b2) (nearby (by dsimp [b]; rw [abs_of_nonneg (by omega)]; omega))
    rw [abs_of_nonneg (by omega : 0 ≤ b),abs_le] at bound
    have fresh := g.fresh t
    have lo : r < z (t+1) := by by_contra! h; exact fresh (filled _ (by omega) h)
    have hi : z (t+1) < z t := by omega
    have top' := seen_succ.mpr (Or.inl top : Seen z t y ∨ y = z (t+1))
    have inside' : ∀ j, Seen z (t+1) j → -l ≤ j ∧ j ≤ y := by
      intro j hj; rcases seen_succ.mp hj with hj | hj
      · exact inside _ hj
      · omega
    have fill' : ∀ j, -l ≤ j → j ≤ r → Seen z (t+1) j := fun j hl hr' => seen_succ.mpr (.inl (filled j hl hr'))
    have upper : ∀ j, z (t+1) < j → j < y → ¬ (Seen z (t+1) j ∧ Seen z (t+1) (j+1)) := by
      intro j hj hjy hboth
      have h1 := (seen_succ.mp hboth.1).resolve_right (by omega)
      have h2 := (seen_succ.mp hboth.2).resolve_right (by omega)
      by_cases h : j < z t
      · exact gap j (by omega) h h1
      · exact sep j (by omega) hjy ⟨h1,h2⟩
    by_cases bot : z (t+1) = r+1
    · apply sweep g l y (t+1) (by omega) (by omega) hb top' inside' _ upper
      intro j hl hj; by_cases e : j = z (t+1)
      · exact seen_succ.mpr (.inr e)
      · exact fill' j hl (by omega)
    · apply descend g l r y (t+1) hr lo (by omega) hb top' inside' fill'
      · intro j hj hj' h; exact gap j hj (by omega) ((seen_succ.mp h).resolve_right (by omega))
      · intro j hj hjy; by_cases e : j = z (t+1)
        · subst j
          rintro ⟨_,h⟩
          have skip : z (t+1)+1 < z t := by dsimp [b] at bound; omega
          exact gap _ (by omega) skip ((seen_succ.mp h).resolve_right (by omega))
        · exact upper j (by omega) hjy
termination_by (z t-r).toNat

private def Edge (z : ℕ → ℤ) (t : ℕ) (l r : ℤ) := z t ≤ -l+1 ∨ r-1 ≤ z t

private def Progress (z : ℕ → ℤ) (B total : ℤ) := ∃ t l r,
  0 ≤ l ∧ 0 ≤ r ∧ l ≤ B ∧ r ≤ B ∧ total < l+r ∧ Full z t l r ∧ Edge z t l r

private theorem left_step {z : ℕ → ℤ} (g : Greedy z) {t l r B K} (j : ℕ)
    (fib : (Nat.fib j : ℤ) = B+K) (large : K+2 ≤ B) (hk : 0 ≤ K)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hlb : l ≤ B) (hrb : r ≤ B)
    (small : l < K ∨ r < K) (h : Full z t l r) (edge : z t ≤ -l+1) : Progress z B (l+r) := by
  have curr := (h (z t)).mp ⟨t,le_rfl,rfl⟩
  have bound := g.best t (-l-1) (by rw [h]; omega) (nearby (by rw [abs_of_nonneg (by omega)]; omega))
  rw [abs_of_nonpos (by omega : -l-1 ≤ 0),abs_le] at bound
  have cap : -B ≤ z (t+1) ∧ z (t+1) ≤ B := by
    by_cases eq : l = B
    · let x := z t + Nat.fib j
      have hx : K ≤ x ∧ x ≤ K+1 := by dsimp [x]; omega
      have bd := g.best t x (by rw [h]; omega) ⟨j,by dsimp [x]; rw [abs_of_nonpos (by omega)]; omega⟩
      rw [abs_of_nonneg (by omega : 0 ≤ x),abs_le] at bd
      omega
    · omega
  have outside := g.fresh t
  rw [h] at outside
  by_cases left : z (t+1) < -l
  · refine ⟨t+1,l+1,r,by omega,hr,by omega,hrb,by omega,?_,Or.inl (by omega)⟩
    intro x; rw [seen_succ,h]; omega
  · have hy : r < z (t+1) := by omega
    obtain ⟨u,full,low,high⟩ := descend g l r (z (t+1)) (t+1) hr hy le_rfl (by omega)
      ⟨_,le_rfl,rfl⟩ (by intro x; rw [seen_succ,h]; omega)
      (by intro x hl hr; exact seen_succ.mpr (.inl ((h x).mpr ⟨hl,hr⟩)))
      (by intro x hx hx'; rw [seen_succ,h]; omega) (by intros; omega)
    exact ⟨u,l,z (t+1),hl,by omega,hlb,cap.2,by omega,full,Or.inr low⟩

private theorem cover {z : ℕ → ℤ} (g : Greedy z) {K B : ℤ} (j : ℕ)
    (fib : (Nat.fib j : ℤ) = B+K) (large : K+2 ≤ B) (hk : 0 ≤ K)
    (t : ℕ) (l r : ℤ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlb : l ≤ B) (hrb : r ≤ B)
    (h : Full z t l r) (edge : Edge z t l r) : ∃ u, ∀ x, -K ≤ x → x ≤ K → Seen z u x := by
  by_cases small : l < K ∨ r < K
  · have progress : Progress z B (l+r) := by
      rcases edge with e | e
      · exact left_step g j fib large hk hl hr hlb hrb small h e
      · obtain ⟨u,L,R,hL,hR,hLb,hRb,grows,full,ed⟩ := left_step (reflected g) j fib large hk hr hl hrb hlb small.symm (flip h) (by omega)
        have full' := flip full
        refine ⟨u,R,L,hR,hL,hRb,hLb,by omega,by simpa using full',?_⟩
        rcases ed with e | e <;> dsimp at e <;> unfold Edge <;> omega
    obtain ⟨u,L,R,hL,hR,hLb,hRb,grows,full,ed⟩ := progress
    exact cover g j fib large hk u L R hL hR hLb hRb full ed
  · exact ⟨t,fun x h₁ h₂ => (h x).mpr (by constructor <;> omega)⟩
termination_by (2*B-l-r).toNat

private theorem decode_onto (x : ℤ) : ∃ c, decode c = x := by
  cases x with
  | ofNat n => exact ⟨2*n-1,by change decode _ = (n : ℤ); unfold decode; split <;> omega⟩
  | negSucc n => exact ⟨2*(n+1),by unfold decode; split <;> omega⟩

private theorem decode_mag (c : ℕ) : |decode c| = (((c+1)/2 : ℕ) : ℤ) := by
  unfold decode
  split
  · exact abs_of_nonneg (by positivity)
  · rw [abs_neg,abs_of_nonneg (by positivity)]; omega

private theorem mem_pre (x : ℤ) (t : ℕ) : x ∈ pre (t+1) ↔ Seen a t x := by
  induction t with
  | zero => simp [pre,Seen,a,eq_comm]
  | succ t ih => rw [seen_succ,pre,List.mem_append,ih]; simp [a]

private theorem a_greedy : Greedy a := by
  classical
  have step (t : ℕ) : a (t+1) = decode (sInf {c : ℕ | ¬ Seen a t (decode c) ∧ Reach (a t) (decode c)}) := by
    unfold a next
    rw [if_neg (by simp [pre])]
    congr 2
    ext c
    simp only [Set.mem_ofPred_eq,mem_pre,Reach]
    have last : (pre (t+1)).getLastD 0 = next (pre t) := by simp [pre]
    rw [last]
    rfl
  have nonempty (t : ℕ) : ({c : ℕ | ¬ Seen a t (decode c) ∧ Reach (a t) (decode c)} : Set ℕ).Nonempty := by
    let B := (Finset.range (t+1)).sup (fun i => (a i).natAbs)
    let j := 2*B+5
    have big := Nat.le_fib_self (n := j) (by dsimp [j]; omega)
    have hb (i : ℕ) (hi : i ≤ t) : (a i).natAbs ≤ B := Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_range.mpr (by omega))
    have ht := hb t le_rfl
    obtain ⟨c,hc⟩ := decode_onto (a t + Nat.fib j)
    refine ⟨c,?_,j,?_⟩
    · rw [hc]; rintro ⟨i,hi,eq⟩; have hi' := hb i hi
      have size : 2*B+5 ≤ Nat.fib j := big
      omega
    · rw [hc,abs_of_nonpos (by omega)]; ring
  constructor
  · intro t; rw [step t]; exact (Nat.sInf_mem (nonempty t)).1
  · intro t x hx reach
    obtain ⟨c,rfl⟩ := decode_onto x
    have le := Nat.sInf_le (s := {d : ℕ | ¬ Seen a t (decode d) ∧ Reach (a t) (decode d)}) (m := c) ⟨hx,reach⟩
    rw [step t,decode_mag,decode_mag]; omega

end FibGreedy

open FibGreedy OMA.S_oeis_a377092 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377092.main := by
  intro x
  let K := x.natAbs
  let j := 2*K+5
  let B : ℤ := (Nat.fib j : ℤ)-K
  have big := Nat.le_fib_self (n := j) (by dsimp [j]; omega)
  have large : (K : ℤ)+2 ≤ B := by dsimp [j] at big; dsimp [B,j]; omega
  have init : a 0 = 0 := by simp [a,pre,next]
  obtain ⟨u,hu⟩ := cover a_greedy j (K := (K : ℤ)) (B := B) (by dsimp [B]; ring) large
    (by positivity) 0 0 0 (by decide) (by decide) (by omega) (by omega)
    (by intro y; simp [Seen,init]; omega) (.inl (by rw [init]; decide))
  obtain ⟨n,_,eq⟩ := hu x (by dsimp [K]; omega) (by dsimp [K]; omega)
  exact ⟨n,eq⟩
