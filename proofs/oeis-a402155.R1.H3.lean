import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
First occurrence order for the horizontal landing coordinates in A402155.
The energy certificate is a degree-ten integer harmonic polynomial on the square lattice.
The large-radius bound uses finite hypergeometric and binomial averages.
-/


namespace A402155Work

open OMA.S_oeis_a402155

def atAxis (t : ℕ) : Prop := (st t).pos.2 = 0

def timedOrder : Prop :=
  ∀ (m : ℤ), 1 ≤ m → ∀ t : ℕ, atAxis t → (st t).pos.1 = -m →
    ∃ u < t, atAxis u ∧ (st u).pos.1 = m

instance : DecidablePred atAxis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

private theorem start_x : (st 0).pos.1 = 0 := rfl

private theorem time_nonzero {n : ℕ} {x : ℤ} (hx : x ≠ 0) (ha : a n = x) :
    Nat.nth atAxis (n-1) ≠ 0 := by
  intro hz
  change (st (Nat.nth atAxis (n-1))).pos.1 = x at ha
  rw [hz, start_x] at ha
  exact hx ha.symm

theorem landingIndex (t : ℕ) (ht : atAxis t) :
    a (Nat.count atAxis t + 1) = (st t).pos.1 := by
  change (st (Nat.nth atAxis ((Nat.count atAxis t + 1) - 1))).pos.1 = _
  rw [Nat.add_sub_cancel, Nat.nth_count ht]

theorem official_iff_timedOrder : OMA.R_oeis_a402155_R1.H3 ↔ timedOrder := by
  constructor
  · intro h m hm t ht hneg
    have hland := (landingIndex t ht).trans hneg
    obtain ⟨k,hk,hlt,hpos⟩ := h m hm (Nat.count atAxis t + 1) (by omega) hland
    have hnon := time_nonzero (by omega : m ≠ 0) hpos
    refine ⟨Nat.nth atAxis (k-1), ?_, Nat.nth_mem_of_ne_zero hnon, hpos⟩
    exact Nat.nth_lt_of_lt_count (by omega)
  · intro h m hm n hn heq
    have hnon := time_nonzero (by omega : -m ≠ 0) heq
    obtain ⟨u,hu,ha,hpos⟩ := h m hm _ (Nat.nth_mem_of_ne_zero hnon) heq
    have hu' := Nat.count_strict_mono ha hu
    rw [Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hnon)] at hu'
    exact ⟨_, by omega, by omega, (landingIndex u ha).trans hpos⟩

theorem firstPositiveUnit (t : ℕ) (ht : atAxis t) (hneg : (st t).pos.1 = -1) :
    ∃ u < t, atAxis u ∧ (st u).pos.1 = 1 := by
  refine ⟨4, ?_, by rfl, by rfl⟩
  by_contra! h
  interval_cases t <;> contradiction

end A402155Work


namespace A402155Work
open OMA.S_oeis_a402155

theorem evolution (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

def visited (t : ℕ) (v : ℤ × ℤ) : Prop := ∃ i < t, (st i).pos = v

theorem freshSouth (t : ℕ) (v : ℤ × ℤ) (hf : ¬visited t v) : (st t).rot v = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev : ¬visited t v := fun ⟨i,hi,he⟩ => hf ⟨i, by omega, he⟩
    have ne : v ≠ (st t).pos := fun he => hf ⟨t, by omega, he.symm⟩
    rw [evolution]
    simp only [step]
    split
    · exact ih prev
    · simpa [Function.update_of_ne ne] using ih prev

theorem firstSouth {T : ℕ} {x y : ℤ} (hy : y ≠ 0) (seen : visited T (x,y)) :
    ∃ i < T, (st i).pos = (x,y) ∧ (st (i+1)).pos = (x,y-1) := by
  classical
  let i := Nat.find seen
  have hi : i < T ∧ (st i).pos = (x,y) := Nat.find_spec seen
  have hf : ¬visited i (x,y) := by
    rintro ⟨j,hj,hjv⟩
    exact Nat.find_min seen hj ⟨by omega,hjv⟩
  refine ⟨i, hi.1, hi.2, ?_⟩
  rw [evolution]
  simp [step, hi.2, hy, freshSouth i (x,y) hf, dir, sub_eq_add_neg]

theorem columnLanded (T : ℕ) (endAtAxis : (st T).pos.2 = 0) (x : ℤ) (height : ℕ)
    (seen : visited T (x, (height : ℤ) + 1)) : ∃ j ≤ T, (st j).pos = (x,0) := by
  induction height with
  | zero =>
    obtain ⟨i,hi,_,hs⟩ := firstSouth (by norm_num : (0:ℤ)+1 ≠ 0) seen
    exact ⟨i+1,by omega,by simpa using hs⟩
  | succ h ih =>
    obtain ⟨i,hi,_,hs⟩ := firstSouth (by omega : (h.succ : ℤ)+1 ≠ 0) seen
    have below : (st (i+1)).pos = (x,(h:ℤ)+1) := by simpa using hs
    have earlier : i+1 < T := by
      by_contra! hle
      have eqt : i+1 = T := by omega
      rw [eqt] at below
      have := congrArg Prod.snd below
      simp only at this
      omega
    exact ih ⟨_, earlier, below⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem altitude (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [evolution]
    simp only [step]
    split
    · exact zero_le_one
    · simp only [Prod.snd_add, dir]
      split_ifs <;> dsimp <;> omega

theorem posStep (t : ℕ) :
    (st (t+1)).pos.1 = 0 ∨ (st (t+1)).pos.1 ≤ (st t).pos.1+1 := by
  rw [evolution]
  simp only [step]
  split
  · exact Or.inl rfl
  · right
    simp only [Prod.fst_add, dir]
    split_ifs <;> dsimp <;> omega

theorem crosses {i : ℕ} {m : ℤ} (hm : 1 ≤ m) (hi : m ≤ (st i).pos.1) :
    ∃ s ≤ i, (st s).pos.1 = m := by
  induction i with
  | zero => change m ≤ (0:ℤ) at hi; omega
  | succ i ih =>
    by_cases he : m ≤ (st i).pos.1
    · obtain ⟨s,hs,ha⟩ := ih he
      exact ⟨s,by omega,ha⟩
    · have := posStep i
      exact ⟨i+1,le_rfl,by omega⟩

theorem hitFromRight {T i : ℕ} {m : ℤ} (hm : 1 ≤ m)
    (done : atAxis T) (ht : (st T).pos.1 = -m)
    (hi : i ≤ T) (he : m ≤ (st i).pos.1) :
    ∃ u < T, atAxis u ∧ (st u).pos.1 = m := by
  obtain ⟨s,hs,hx⟩ := crosses hm he
  have hst : s < T := by
    by_contra! h
    have he : s = T := by omega
    rw [he] at hx
    omega
  by_cases hz : (st s).pos.2 = 0
  · exact ⟨s,hst,hz,hx⟩
  · have ha := altitude s
    lift (st s).pos.2 to ℕ using ha with y hy
    have hypos : 0 < y := by omega
    have yEq : ((y-1:ℕ):ℤ)+1 = (st s).pos.2 := by omega
    have hv : visited T (m, ((y-1:ℕ):ℤ)+1) :=
      ⟨s,hst,Prod.ext hx yEq.symm⟩
    obtain ⟨j,hj,hv'⟩ := columnLanded T done m (y-1) hv
    have e₁ := congrArg Prod.fst hv'
    have e₂ := congrArg Prod.snd hv'
    simp only at e₁ e₂
    have jne : j ≠ T := by intro hh; subst j; omega
    exact ⟨j,by omega,e₂,e₁⟩

def reachesRight : Prop :=
  ∀ (m : ℤ), 1 ≤ m → ∀ T : ℕ, atAxis T → (st T).pos.1 = -m →
    ∃ i ≤ T, m ≤ (st i).pos.1

theorem official_iff_reachesRight : OMA.R_oeis_a402155_R1.H3 ↔ reachesRight := by
  rw [official_iff_timedOrder]
  constructor
  · intro h m hm t done neg
    obtain ⟨u,hu,_,hx⟩ := h m hm t done neg
    exact ⟨u,by omega,by omega⟩
  · intro h m hm t done neg
    obtain ⟨i,hi,hx⟩ := h m hm t done neg
    exact hitFromRight hm done neg hi hx

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def atSite (v : ℤ × ℤ) (i : ℕ) : Prop := (st i).pos = v
instance (v : ℤ × ℤ) : DecidablePred (atSite v) := fun _ => inferInstanceAs (Decidable (_ = v))

theorem rotCount (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = Nat.count (atSite v) t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolution, Nat.count_succ]
    by_cases he : (st t).pos = v
    · simp [step,he,hy,atSite,ih,Nat.add_mod]
    · simp only [step]
      split <;> simp [atSite,he,Function.update_of_ne (Ne.symm he),ih]

theorem secondEast {T : ℕ} {x y : ℤ} (hy : y ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < T)
    (h1 : atSite (x,y) i) (h2 : atSite (x,y) j) :
    ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y) := by
  let p := atSite (x,y)
  let t := Nat.nth p 1
  have ci : Nat.count p i < Nat.count p j := Nat.count_strict_mono h1 hij
  have cj : Nat.count p j < Nat.count p T := Nat.count_strict_mono h2 hj
  have bound : 1 < Nat.count p T := by omega
  have ht : t < T := Nat.nth_lt_of_lt_count bound
  have good : ∀ hf : (Set.ofPred p).Finite, 1 < hf.toFinset.card := by
    intro hf
    have := Nat.count_le_card hf T
    omega
  have hp : p t := Nat.nth_mem 1 good
  have ct : Nat.count p t = 1 := Nat.count_nth good
  have hs : (st t).pos = (x,y) := hp
  have hr : (st t).rot (x,y) = 1 := by rw [rotCount (x,y) hy,show Nat.count _ t = 1 from ct]
  exact ⟨t, ht, hp,by rw [evolution]; simp [step,hs,hy,hr,dir]⟩

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

def sendsEast (T : ℕ) (x y : ℤ) : Prop :=
  ∃ t < T, atSite (x,y) t ∧ (st (t+1)).pos = (x+1,y)

theorem beforeAxis {T j : ℕ} {x y : ℤ} (done : atAxis T) (hj : j ≤ T)
    (hs : (st j).pos = (x,y)) (hy : y ≠ 0) : j < T := by
  change (st T).pos.2 = 0 at done
  by_contra! h
  have e : j = T := by omega
  subst j
  rw [hs] at done
  exact hy done

theorem downLevels {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 1 ≤ b) (k : ℕ)
    (seen : visited T (x,b+(k:ℤ))) : visited T (x,b) := by
  induction k with
  | zero => simpa using seen
  | succ k ih =>
    obtain ⟨i,hi,_,hn⟩ := firstSouth (by omega : b + (k.succ:ℤ) ≠ 0) seen
    have hs : (st (i+1)).pos = (x,b+(k:ℤ)) := by convert hn using 2 <;> omega
    exact ih ⟨_,beforeAxis done (by omega) hs (by omega),hs⟩

theorem floorSeen {T t : ℕ} {b : ℤ} (done : atAxis T) (hb : 1 ≤ b)
    (ht : t < T) (hh : b ≤ (st t).pos.2) : visited T ((st t).pos.1,b) := by
  apply downLevels done hb ((st t).pos.2-b).toNat
  exact ⟨t,ht,Prod.ext rfl (by omega)⟩

theorem higherStep {t : ℕ} {b : ℤ} (hb : 2 ≤ b)
    (ho : (st t).pos.2 < b) (hn : b ≤ (st (t+1)).pos.2) :
    (st t).pos.2 = b-1 ∧ (st (t+1)).pos.1 = (st t).pos.1 ∧
    (st t).rot (st t).pos % 4 = 2 := by
  rw [evolution] at hn ⊢
  simp only [step] at hn ⊢
  split at hn
  · change b ≤ 1 at hn
    omega
  · rename_i h
    simp only [h,if_false,Prod.snd_add,Prod.fst_add,dir] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all <;> omega

theorem horizontalStep (t : ℕ) (hp : (st t).pos.2 ≠ 0) :
    (st t).pos.1 - 1 ≤ (st (t+1)).pos.1 ∧ (st (t+1)).pos.1 ≤ (st t).pos.1 + 1 := by
  rw [evolution]
  simp only [step,hp,if_false,Prod.fst_add,dir]
  split_ifs <;> dsimp <;> omega

theorem eastBeforeNorth {T t : ℕ} {x y : ℤ} (hy : y ≠ 0) (ht : t < T)
    (hp : (st t).pos = (x,y)) (hr : (st t).rot (st t).pos % 4 = 2) : sendsEast T x y := by
  rw [hp,rotCount (x,y) hy,Nat.mod_mod] at hr
  let p := atSite (x,y)
  have hc : 1 < Nat.count p t := by change 1 < Nat.count (atSite (x,y)) t; omega
  have h0 : Nat.nth p 0 < t := Nat.nth_lt_of_lt_count (by omega : 0 < Nat.count p t)
  have nz : p (Nat.nth p 0) := Nat.nth_mem 0 (by
    intro hf
    have := Nat.count_le_card hf t
    omega)
  exact secondEast hy h0 ht nz hp

theorem entryChain {T : ℕ} {b : ℤ} (done : atAxis T) (hb : 2 ≤ b) (t : ℕ)
    (ht : t < T) (high : b ≤ (st t).pos.2) :
    ∃ j : ℤ, sendsEast T j (b-1) ∧
      ∀ k : ℤ, min j (st t).pos.1 ≤ k → k ≤ max j (st t).pos.1 → visited T (k,b) := by
  induction t with
  | zero => change b ≤ 1 at high; omega
  | succ t ih =>
    have cur := floorSeen done (by omega : 1 ≤ b) ht high
    by_cases prev : b ≤ (st t).pos.2
    · obtain ⟨j,he,hspan⟩ := ih (by omega) prev
      obtain ⟨hl,hr⟩ := horizontalStep t (by omega)
      refine ⟨j,he,fun k hk hk' => ?_⟩
      by_cases atCur : k = (st (t+1)).pos.1
      · simpa [atCur] using cur
      · exact hspan k (by omega) (by omega)
    · obtain ⟨hy,hx,hr⟩ := higherStep hb (by omega) high
      refine ⟨(st t).pos.1,eastBeforeNorth (by omega) (by omega) (Prod.ext rfl hy) hr,?_⟩
      intro k hl hh
      rw [hx,min_self] at hl
      rw [hx,max_self] at hh
      have hk : k = (st (t+1)).pos.1 := by omega
      simpa [hk] using cur

end A402155Work

namespace A402155Work
open OMA.S_oeis_a402155

theorem walkEast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (fromWest : sendsEast T (x-1) (b-1)) (fromNorth : visited T (x,b)) :
    sendsEast T x (b-1) := by
  obtain ⟨w,hw,pw,qw⟩ := fromWest
  obtain ⟨n,hn,pn,qn⟩ := firstSouth (by omega : b ≠ 0) fromNorth
  have qw' : (st (w+1)).pos = (x,b-1) := by simpa using qw
  have wlt := beforeAxis done (by omega : w+1 ≤ T) qw' (by omega)
  have nlt := beforeAxis done (by omega : n+1 ≤ T) qn (by omega)
  have ne : w ≠ n := by
    intro he
    subst w
    change (st n).pos = (x-1,b-1) at pw
    have bad := congrArg Prod.fst (pw.symm.trans pn)
    simp only at bad
    omega
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact secondEast (by omega) (by omega : w+1 < n+1) nlt qw' qn
  · exact secondEast (by omega) (by omega : n+1 < w+1) wlt qn qw'

theorem rowForward {T : ℕ} {j b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (origin : sendsEast T j (b-1)) (d : ℕ)
    (occupied : ∀ k, j ≤ k → k ≤ j+(d:ℤ) → visited T (k,b)) :
    sendsEast T (j+(d:ℤ)) (b-1) := by
  induction d with
  | zero => simpa using origin
  | succ d ih =>
    apply walkEast done hb
    · convert ih (fun k h₁ h₂ => occupied k h₁ (by omega)) using 1 <;> omega
    · exact occupied _ (by omega) le_rfl

theorem southeast {T : ℕ} {x b : ℤ} (done : atAxis T) (hb : 2 ≤ b)
    (seen : visited T (x,b)) : visited T (x+1,b-1) := by
  obtain ⟨t,ht,hp⟩ := seen
  have hy : (st t).pos.2 = b := congrArg Prod.snd hp
  obtain ⟨j,hj,interval⟩ := entryChain done hb t ht (by omega)
  rw [hp] at interval
  simp only at interval
  by_cases h : j ≤ x
  · have e : j + ((x-j).toNat:ℤ) = x := by omega
    have he := rowForward done hb hj (x-j).toNat (fun k h₁ h₂ => interval k (by omega) (by omega))
    rw [e] at he
    obtain ⟨s,hs,_,hse⟩ := he
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩
  · have upper := interval (x+1) (by omega) (by omega)
    obtain ⟨s,hs,_,hse⟩ := firstSouth (by omega : b ≠ 0) upper
    exact ⟨_,beforeAxis done (by omega) hse (by omega),hse⟩

theorem diagonalFoot {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : visited T (x+(h:ℤ),1) := by
  induction h generalizing x with
  | zero => simpa using seen
  | succ h ih =>
    have hs := southeast done (by omega : 2 ≤ (h.succ:ℤ)+1) seen
    have hs' : visited T (x+1,(h:ℤ)+1) := by convert hs using 2 <;> omega
    convert ih hs' using 2 <;> omega

theorem diagonalLanding {T : ℕ} {x : ℤ} (done : atAxis T) (h : ℕ)
    (seen : visited T (x,(h:ℤ)+1)) : ∃ i ≤ T, (st i).pos = (x+(h:ℤ),0) := by
  obtain ⟨s,hs,_,dest⟩ := firstSouth (by decide : (1:ℤ) ≠ 0) (diagonalFoot done h seen)
  exact ⟨s+1,by omega,by simpa using dest⟩

end A402155Work

namespace A402155Work

open OMA.S_oeis_a402155

private theorem negStep (t : ℕ) :
    (st (t+1)).pos.1 = 0 ∨ (st t).pos.1-1 ≤ (st (t+1)).pos.1 := by
  by_cases h : (st t).pos.2 = 0
  · exact Or.inl (by rw [evolution]; simp [step,h])
  · exact Or.inr (horizontalStep t h).1

private theorem crossesLeft {t : ℕ} {x : ℤ} (nonpos : x ≤ 0)
    (reached : (st t).pos.1 ≤ x) : ∃ s ≤ t, (st s).pos.1 = x := by
  induction t with
  | zero =>
    change (0:ℤ) ≤ x at reached
    exact ⟨0,le_rfl,by change (0:ℤ)=x; omega⟩
  | succ t ih =>
    by_cases old : (st t).pos.1 ≤ x
    · obtain ⟨s,hs,eq⟩ := ih old
      exact ⟨s,by omega,eq⟩
    · have := negStep t
      exact ⟨t+1,le_rfl,by omega⟩

/-- A column occupied anywhere in a completed prefix has a landing no later
than the endpoint, including when its first certified occurrence was interior. -/
theorem occupiedColumn {T s : ℕ} (done : atAxis T) (hs : s ≤ T) :
    ∃ j ≤ T, (st j).pos = ((st s).pos.1,0) := by
  by_cases hz : (st s).pos.2=0
  · exact ⟨s,hs,Prod.ext rfl hz⟩
  · have nonneg := altitude s
    let h := ((st s).pos.2 - 1).toNat
    have he : (h:ℤ)+1 = (st s).pos.2 := by dsimp [h]; omega
    have pos : (st s).pos = ((st s).pos.1,(h:ℤ)+1) := Prod.ext rfl he.symm
    exact columnLanded T done _ h
      ⟨s,beforeAxis done hs pos (by omega),pos⟩

private def badAxis (t : ℕ) : Prop :=
  ∃ m : ℤ, 1 ≤ m ∧ atAxis t ∧ (st t).pos.1 = -m ∧
    ¬∃ u < t, atAxis u ∧ (st u).pos.1=m

/-- Time-indexed domain and completed landings at the first failure of signed order. -/
structure FailureGeometry (m : ℤ) (T : ℕ) : Prop where
  positive : 1 ≤ m
  finish : (st T).pos = (-m,0)
  missing : ¬∃ u < T, atAxis u ∧ (st u).pos.1=m
  horizontal : ∀ t ≤ T, -m ≤ (st t).pos.1 ∧ (st t).pos.1 < m
  interior : ∀ t < T, (st t).pos.2 ≠ 0 →
    1 ≤ (st t).pos.2 ∧ (st t).pos.2 ≤ m-(st t).pos.1
  landed : ∀ x : ℤ, -m ≤ x → x < m → ∃ j ≤ T, (st j).pos = (x,0)
  prefixOrder : ∀ s < T, ∀ n : ℤ, 1 ≤ n → atAxis s → (st s).pos.1 = -n →
    ∃ j < s, atAxis j ∧ (st j).pos.1=n

theorem failureGeometryOfNotH3 (failure : ¬OMA.R_oeis_a402155_R1.H3) :
    ∃ m : ℤ, ∃ T : ℕ, FailureGeometry m T := by
  classical
  have existsBad : ∃ t : ℕ, badAxis t := by
    by_contra no
    apply failure (official_iff_timedOrder.mpr ?_)
    intro m hm t ht neg
    by_contra absent
    exact no ⟨t,m,hm,ht,neg,absent⟩
  let T := Nat.find existsBad
  obtain ⟨m,hm,done,neg,absent⟩ := (Nat.find_spec existsBad : badAxis T)
  change (st T).pos.1 = -m at neg
  change atAxis T at done
  have finish : (st T).pos = (-m,0) := Prod.ext neg done
  have prior : ∀ s < T, ∀ n : ℤ, 1 ≤ n → atAxis s → (st s).pos.1 = -n →
      ∃ j < s, atAxis j ∧ (st j).pos.1=n := by
    intro s hs n hn ax hsx
    by_contra miss
    exact Nat.find_min existsBad hs ⟨n,hn,ax,hsx,miss⟩
  have right : ∀ i ≤ T, (st i).pos.1 < m := by
    intro i hi
    by_contra! atRight
    exact absent (hitFromRight hm done neg hi atRight)
  have horiz : ∀ t ≤ T, -m ≤ (st t).pos.1 ∧ (st t).pos.1 < m := by
    intro t ht
    refine ⟨?_,right t ht⟩
    by_contra! far
    obtain ⟨s,hs,land⟩ := occupiedColumn done ht
    have sx := congrArg Prod.fst land
    change (st s).pos.1 = (st t).pos.1 at sx
    have sy : atAxis s := congrArg Prod.snd land
    have early : s<T := by
      by_contra! le
      have e : s=T := by omega
      rw [e] at sx
      omega
    obtain ⟨v,hv,_,vx⟩ := prior s early (-(st t).pos.1) (by omega) sy (by omega)
    have bound := right v (by omega)
    omega
  refine ⟨m,T,hm,finish,absent,horiz,?_,?_,prior⟩
  · intro t ht nz
    have height := altitude t
    let h := ((st t).pos.2-1).toNat
    have he : (h:ℤ)+1 = (st t).pos.2 := by dsimp [h]; omega
    have seen : visited T ((st t).pos.1,(h:ℤ)+1) := ⟨t,ht,Prod.ext rfl he.symm⟩
    obtain ⟨j,hj,landing⟩ := diagonalLanding done h seen
    have endx : (st j).pos.1 = (st t).pos.1+(h:ℤ) := congrArg Prod.fst landing
    have upper := right j hj
    omega
  · intro x lower upper
    have landLeft : ∀ b : ℤ, -m ≤ b → b ≤ 0 → ∃ s ≤ T, (st s).pos=(b,0) := by
      intro b lo hi
      obtain ⟨u,hu,ux⟩ := crossesLeft hi (by omega : (st T).pos.1 ≤ b)
      obtain ⟨j,hj,landing⟩ := occupiedColumn done hu
      exact ⟨j,hj,ux ▸ landing⟩
    by_cases zero : x ≤ 0
    · exact landLeft x lower zero
    · obtain ⟨s,hs,landing⟩ := landLeft (-x) (by omega) (by omega)
      have sx : (st s).pos.1 = -x := congrArg Prod.fst landing
      have sy : atAxis s := congrArg Prod.snd landing
      have early : s<T := by
        by_contra! le
        have e : s=T := by omega
        rw [e] at sx
        omega
      obtain ⟨j,hj,ay,hx⟩ := prior s early x (by omega) sy sx
      exact ⟨j,by omega,Prod.ext hx ay⟩


end A402155Work

namespace A402155Work.Energy
open OMA.S_oeis_a402155

abbrev Site := ℤ × ℤ

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sum of four neighbour differences from the central value. -/
def lap (f : Site → K) (v : Site) : K :=
  f (v + (0,-1)) + f (v + (1,0)) + f (v + (0,1)) + f (v + (-1,0)) - 4*f v

/-- Potential carried by the rotor in each of its four positions. The north
move is the one on which a full discrete Laplacian is charged. -/
def phase (f : Site → K) (v : Site) (k : ℕ) : K :=
  if k%4=0 then 0 else if k%4=1 then f (v+(0,-1))-f v
  else if k%4=2 then f (v+(0,-1))+f (v+(1,0))-2*f v
  else f v-f (v+(-1,0))

def allowance (f : Site → K) (v : Site) : K :=
  max (max (max 0 (f (v+(0,-1))-f v)) (f (v+(0,-1))+f (v+(1,0))-2*f v))
    (f v-f (v+(-1,0)))

theorem phase_le (f : Site → K) (v : Site) (k : ℕ) : phase f v k ≤ allowance f v := by
  unfold phase allowance
  split_ifs <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rotorIncrement (f : Site → K) (v : Site) (k : ℕ) :
    f (v+dir k)-f v =
      phase f v ((k+1)%4) - phase f v k + (if k%4=2 then lap f v else 0) := by
  have bound := Nat.mod_lt k (by decide : 0<4)
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h
  all_goals
    have hn : (k+1)%4=(k%4+1)%4 := by omega
    simp [phase, lap, dir, hn, h] <;> ring

def floorTimes (t : ℕ) : Finset ℕ := (Finset.range t).filter atAxis

def rotorSum (f : Site → K) (D : Finset Site) (t : ℕ) : K :=
  ∑ v ∈ D, phase f v ((st t).rot v)

def defects (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ Finset.range t,
    (if ¬atAxis i ∧ (st i).rot (st i).pos % 4 = 2 then lap f (st i).pos else 0)

def beforeRestart (f : Site → K) (t : ℕ) : K :=
  ∑ i ∈ floorTimes t, (f (st i).pos - f (0,1))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem beforeRestart_succ (f : Site → K) (t : ℕ) :
    beforeRestart f (t+1) = beforeRestart f t +
      (if atAxis t then f (st t).pos - f (0,1) else 0) := by
  classical
  simp only [beforeRestart, floorTimes, Finset.sum_filter, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem defects_succ (f : Site → K) (t : ℕ) :
    defects f (t+1) = defects f t +
      (if ¬atAxis t ∧ (st t).rot (st t).pos % 4 = 2 then lap f (st t).pos else 0) := by
  simp [defects, Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_stays (f : Site → K) (D : Finset Site) {t : ℕ} (h : atAxis t) :
    rotorSum f D (t+1)=rotorSum f D t := by
  change (st t).pos.2=0 at h
  simp [rotorSum,evolution,step,h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rotorSum_moves (f : Site → K) (D : Finset Site) {t : ℕ}
    (h : ¬atAxis t) (mem : (st t).pos ∈ D) :
    rotorSum f D (t+1)=rotorSum f D t +
      (phase f (st t).pos ((((st t).rot (st t).pos)+1)%4) -
       phase f (st t).pos ((st t).rot (st t).pos)) := by
  classical
  change (st t).pos.2≠0 at h
  let v := (st t).pos
  let delta := phase f v ((((st t).rot v)+1)%4) - phase f v ((st t).rot v)
  change rotorSum f D (t+1) = rotorSum f D t + delta
  calc
    rotorSum f D (t+1) = ∑ w ∈ D, (phase f w ((st t).rot w) + if w=v then delta else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      by_cases e : w=v
      · subst w
        simp [v,delta,evolution,step,h]
      · have ne : w ≠ (st t).pos := e
        simp [v,evolution,step,h,ne]
    _ = rotorSum f D t + delta := by
      simp [rotorSum,Finset.sum_add_distrib,v,mem]

/-- At an arbitrary time, the completed walks plus the current walk telescope
to the rotor phases and the Laplacians paid at north turns. -/
theorem prefixIdentity (f : Site → K) (D : Finset Site) (T : ℕ)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    beforeRestart f T + (f (st T).pos-f (0,1)) = rotorSum f D T + defects f T := by
  induction T with
  | zero =>
    change beforeRestart f 0 + (f (0,1)-f (0,1)) = (∑ v ∈ D, phase f v 0) + defects f 0
    simp [beforeRestart,floorTimes,phase,defects]
  | succ t ih =>
    have prev := ih (fun i hi ha => contains i (by omega) ha)
    rw [beforeRestart_succ,defects_succ]
    by_cases h : atAxis t
    · rw [rotorSum_stays f D h]
      have restart : (st (t+1)).pos=(0,1) := by
        change (st t).pos.2=0 at h
        simp [evolution,step,h]
      simpa [h,restart] using prev
    · rw [rotorSum_moves f D h (contains t (by omega) h)]
      have move : (st (t+1)).pos=(st t).pos+dir ((st t).rot (st t).pos) := by
        change (st t).pos.2≠0 at h
        simp [evolution,step,h]
      have incr := rotorIncrement f (st t).pos ((st t).rot (st t).pos)
      simp only [h,if_false,not_false_eq_true,true_and,add_zero,move]
      linarith only [prev,incr]

/-- The finite discrepancy on all landings through a completed time T,
including the landing at T itself. -/
theorem completedIdentity (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) = rotorSum f D T + defects f T := by
  have eqn := prefixIdentity f D T contains
  have full : beforeRestart f (T+1) = rotorSum f D T + defects f T := by
    simpa [beforeRestart_succ,done] using eqn
  simpa [beforeRestart,Finset.sum_sub_distrib,nsmul_eq_mul] using full

theorem completedBound (f : Site → K) (D : Finset Site) (T : ℕ) (done : atAxis T)
    (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D)
    (superharmonic : ∀ v ∈ D, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) -
        ((floorTimes (T+1)).card : K)*f (0,1) ≤ ∑ v ∈ D, allowance f v := by
  rw [completedIdentity f D T done contains]
  have cost : defects f T ≤ 0 := by
    apply Finset.sum_nonpos
    intro t ht
    split_ifs with h
    · exact superharmonic _ (contains t (Finset.mem_range.mp ht) h.1)
    · exact le_rfl
  exact (add_le_of_nonpos_right cost).trans (Finset.sum_le_sum (fun v _ => phase_le f v _))

/-- The actual finite support of the off-axis moves of a completed prefix. -/
def activeSites (T : ℕ) : Finset Site :=
  ((Finset.range T).filter (fun t => ¬atAxis t)).image (fun t => (st t).pos)

theorem visitedBound (f : Site → K) (T : ℕ) (done : atAxis T)
    (superharmonic : ∀ v ∈ activeSites T, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ activeSites T, allowance f v := by
  apply completedBound f _ T done _ superharmonic
  intro t ht ha
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,ha⟩,rfl⟩

/-- Integer sites above the axis, from x=-m through the diagonal x+y=m. -/
noncomputable def triangle (m : ℤ) : Finset Site :=
  ((Finset.Icc (-m) (m-1)).product (Finset.Icc 1 (2*m))).filter (fun v => v.1+v.2 ≤ m)

theorem mem_triangle {m : ℤ} {v : Site} :
    v ∈ triangle m ↔ -m ≤ v.1 ∧ 1 ≤ v.2 ∧ v.1 + v.2 ≤ m := by
  rcases v with ⟨x,y⟩
  simp only [triangle,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc]
  omega

theorem triangleBound (f : Site → K) (m : ℤ) (T : ℕ) (done : atAxis T)
    (left : ∀ t < T, ¬atAxis t → -m ≤ (st t).pos.1)
    (diagonal : ∀ t < T, ¬atAxis t → (st t).pos.1 + (st t).pos.2 ≤ m)
    (superharmonic : ∀ v ∈ triangle m, lap f v ≤ 0) :
    (∑ i ∈ floorTimes (T+1), f (st i).pos) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ triangle m, allowance f v := by
  apply completedBound f _ T done _ superharmonic
  intro t ht ha
  have alt := altitude t
  have nz : (st t).pos.2 ≠ 0 := ha
  exact mem_triangle.mpr ⟨left t ht ha,by omega,diagonal t ht ha⟩


/-- Number of completed walker landings strictly before the given time. -/
theorem card_floorTimes (t : ℕ) : (floorTimes t).card = Nat.count atAxis t :=
  (Nat.count_eq_card_filter_range atAxis t).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The native time-indexed reward equals the sum on the official positive
walker indices, including repeated landing coordinates with multiplicity. -/
theorem indexedLandings (f : Site → K) (t : ℕ) :
    ∑ i ∈ floorTimes t, f (st i).pos =
      ∑ k ∈ Finset.range (Nat.count atAxis t), f (a (k+1),0) := by
  induction t with
  | zero => simp [floorTimes]
  | succ t ih =>
    have inc : ∑ i ∈ floorTimes (t+1), f (st i).pos =
        (∑ i ∈ floorTimes t, f (st i).pos) + (if atAxis t then f (st t).pos else 0) := by
      simp only [floorTimes, Finset.sum_filter, Finset.sum_range_succ]
    rw [inc,ih,Nat.count_succ]
    by_cases h : atAxis t
    · have pos : (a (Nat.count atAxis t + 1),0) = (st t).pos :=
        Prod.ext (landingIndex t h) (by exact h.symm)
      simp [h,Finset.sum_range_succ,pos]
    · simp [h]

/-- The required distinct boundary sites count once each. Other nonnegative
landings, including repeat visits, can only increase the total measured reward. -/
theorem boundaryReward (f : Site → K) (T : ℕ) (A : Finset ℤ)
    (hit : ∀ x ∈ A, ∃ i ≤ T, (st i).pos = (x,0))
    (nonneg : ∀ i ∈ floorTimes (T+1), 0 ≤ f (st i).pos) :
    ∑ x ∈ A, f (x,0) ≤ ∑ i ∈ floorTimes (T+1), f (st i).pos := by
  let X : ℕ → ℤ := fun i => (st i).pos.1
  let g : ℤ → K := fun x => f (x,0)
  let L := floorTimes (T+1)
  have landed {i : ℕ} (hi : i ∈ L) : g (X i) = f (st i).pos := by
    have hz : (st i).pos.2 = 0 := (Finset.mem_filter.mp hi).2
    exact congrArg f (Prod.ext rfl hz.symm)
  have nonnegX (x : ℤ) (hx : x ∈ L.image X) : 0 ≤ g x := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (landed hi).symm ▸ nonneg i hi
  have covered : A ⊆ L.image X := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hit x hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by exact congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
  calc
    ∑ x ∈ A, f (x,0) ≤ ∑ x ∈ L.image X, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg covered (fun x hx _ => nonnegX x hx)
    _ ≤ ∑ i ∈ L, g (X i) := Finset.sum_image_le_of_nonneg nonnegX
    _ = ∑ i ∈ floorTimes (T+1), f (st i).pos :=
      Finset.sum_congr rfl (fun _ hi => landed hi)

theorem boundaryRewardBound (f : Site → K) (D : Finset Site) (T : ℕ) (A : Finset ℤ)
    (done : atAxis T) (contains : ∀ t < T, ¬atAxis t → (st t).pos ∈ D)
    (superharmonic : ∀ v ∈ D, lap f v ≤ 0)
    (hit : ∀ x ∈ A, ∃ i ≤ T, (st i).pos = (x,0))
    (nonneg : ∀ i ∈ floorTimes (T+1), 0 ≤ f (st i).pos) :
    (∑ x ∈ A, f (x,0)) - ((floorTimes (T+1)).card : K)*f (0,1)
      ≤ ∑ v ∈ D, allowance f v :=
  (sub_le_sub_right (boundaryReward f T A hit nonneg) _).trans
    (completedBound f D T done contains superharmonic)


end A402155Work.Energy

namespace A402155Cert
open Finset

def potential (n : ℕ) (x y : ℤ) : ℤ :=
  let m : ℤ := n
  (x * (x * (x * (x * (x * (x * (x * (x * (x * (x * -3171 + (y * 49590 + (m * -36162))) + (y * (y * 142695 + (m * -83187)) + (m^2 * 10116))) + (y * (y * (y * -595080 + (m * 1301832)) + (m^2 * -777528)) + (m^3 * 158898))) + (y * (y * (y * (y * -665910 + (m * 776412)) + (m^2 * -283248 + 1331820)) + (m^3 * 246372)) + (m^4 * -83427))) + (y * (y * (y * (y * (y * 1249668 + (m * -4556412)) + (m^2 * 5442696 + -4165560)) + (m * (m^2 * -3336858 + 9112824))) + (m^4 * 1205622)) + (m^5 * -154602))) + (y * (y * (y * (y * (y * (y * 665910 + (m * -1164618)) + (m^2 * 708120 + -6659100)) + (m * (m^2 * -1231860 + 3882060))) + (m^2 * (m^2 * 1251405 + -1416240) + 6659100)) + (m^5 * -552195)) + (m^6 * 128913))) + (y * (y * (y * (y * (y * (y * (y * -595080 + (m * 3037608)) + (m^2 * -5442696 + 8331120)) + (m * (m^2 * 5561430 + -30376080))) + (m^2 * (m^2 * -4018740 + 18142320) + -13885200)) + (m * (m^2 * (m^2 * 1546020 + -11122860) + 30376080))) + (m^6 * -189972)) + (m^7 * -20436))) + (y * (y * (y * (y * (y * (y * (y * (y * -142695 + (m * 332748)) + (m^2 * -283248 + 3995460)) + (m * (m^2 * 739116 + -4658472))) + (m^2 * (m^2 * -1251405 + 2832480) + -19977300)) + (m * (m^2 * (m^2 * 1104390 + -2463720) + 7764120))) + (m^2 * (m^2 * (m^2 * -773478 + 2502810) + -2832480) + 16267230)) + (m^7 * 232875)) + (m^8 * 1020))) + (y * (y * (y * (y * (y * (y * (y * (y * (y * 49590 + (m * -325458)) + (m^2 * 777528 + -1785240)) + (m * (m^2 * -1112286 + 9112824))) + (m^2 * (m^2 * 1205622 + -10885392) + 12496680)) + (m * (m^2 * (m^2 * -773010 + 11122860) + -45564120))) + (m^2 * (m^2 * (m^2 * 189972 + -4018740) + 18142320) + -16959780)) + (m * (m^2 * (m^2 * (m^2 * 61308 + 1546020) + -11122860) + 37102212))) + (m^8 * -161880)))) + (y * (y * (y * (y * (y * (y * (y * (y * (y * (y * 3171 + (m * -9243)) + (m^2 * 10116 + -190260)) + (m * (m^2 * -35196 + 332748))) + (m^2 * (m^2 * 83427 + -283248) + 2663640)) + (m * (m^2 * (m^2 * -110439 + 492744) + -2329236))) + (m^2 * (m^2 * (m^2 * 128913 + -834270) + 1416240) + -9861810)) + (m * (m^2 * (m^2 * (m^2 * -77625 + 368130) + -821240) + 3161106))) + (m^2 * (m^2 * (m^2 * (m^2 * -1020 + -257826) + 834270) + -1153224) + 7388430)) + (m * (m * (m * (m * (m * (m * (m * (m * 1020 + 77625) + 128913) + -257691) + -83427) + 363692) + 10116) + -1155375) + -3171))))

def gain (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  max 0 (max (f x (y-1) - f x y)
    (max (f x (y-1) + f (x+1) y - 2 * f x y) (f x y - f (x-1) y)))

def bottom (m : ℕ) (f : ℤ → ℤ → ℤ) : ℤ :=
  ∑ a ∈ range (2*m), f ((a:ℤ)-(m:ℤ)) 0

def interior (m : ℕ) (f : ℤ → ℤ → ℤ) : ℤ :=
  ∑ a ∈ range (2*m), ∑ b ∈ range (2*m-a), f ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1)

set_option maxHeartbeats 4000000 in
theorem potentialSource (m : ℕ) : potential m 0 1 = 0 := by
  unfold potential
  ring

set_option maxHeartbeats 8000000 in
theorem potentialHarmonic (m : ℕ) (x y : ℤ) :
    potential m x (y-1) + potential m (x+1) y + potential m x (y+1) + potential m (x-1) y =
      4 * potential m x y := by
  unfold potential
  ring

end A402155Cert

namespace A402155Cert
theorem floorNonnegative (m : ℕ) (x : ℤ) (hL : -(m:ℤ) ≤ x) (hR : x ≤ (m:ℤ)) :
    0 ≤ potential m x 0 := by
  have hm : 0 ≤ (m:ℤ) := by positivity
  by_cases hr0 : 1*x ≤ (0)*(m:ℤ)
  · have hu : 0 ≤ (1*x-(-1)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((0)*(m:ℤ)-1*x) := by omega
    have cert : 1 * potential m x 0 = x^2 * (105753 * (1*x-(-1)*(m:ℤ))^0 * ((0)*(m:ℤ)-1*x)^8 + 943692 * (1*x-(-1)*(m:ℤ))^1 * ((0)*(m:ℤ)-1*x)^7 + 2970291 * (1*x-(-1)*(m:ℤ))^2 * ((0)*(m:ℤ)-1*x)^6 + 4404054 * (1*x-(-1)*(m:ℤ))^3 * ((0)*(m:ℤ)-1*x)^5 + 3409938 * (1*x-(-1)*(m:ℤ))^4 * ((0)*(m:ℤ)-1*x)^4 + 1414356 * (1*x-(-1)*(m:ℤ))^5 * ((0)*(m:ℤ)-1*x)^3 + 300525 * (1*x-(-1)*(m:ℤ))^6 * ((0)*(m:ℤ)-1*x)^2 + 28596 * (1*x-(-1)*(m:ℤ))^7 * ((0)*(m:ℤ)-1*x)^1 + 1020 * (1*x-(-1)*(m:ℤ))^8 * ((0)*(m:ℤ)-1*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 1 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr1 : 8*x ≤ (1)*(m:ℤ)
  · have hu : 0 ≤ (8*x-(0)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((1)*(m:ℤ)-8*x) := by omega
    have cert : 16777216 * potential m x 0 = x^2 * (17112760320 * (8*x-(0)*(m:ℤ))^0 * ((1)*(m:ℤ)-8*x)^8 + 94044684288 * (8*x-(0)*(m:ℤ))^1 * ((1)*(m:ℤ)-8*x)^7 + 212949270528 * (8*x-(0)*(m:ℤ))^2 * ((1)*(m:ℤ)-8*x)^6 + 256005832704 * (8*x-(0)*(m:ℤ))^3 * ((1)*(m:ℤ)-8*x)^5 + 179119116288 * (8*x-(0)*(m:ℤ))^4 * ((1)*(m:ℤ)-8*x)^4 + 82235532288 * (8*x-(0)*(m:ℤ))^5 * ((1)*(m:ℤ)-8*x)^3 + 33592896768 * (8*x-(0)*(m:ℤ))^6 * ((1)*(m:ℤ)-8*x)^2 + 13211124720 * (8*x-(0)*(m:ℤ))^7 * ((1)*(m:ℤ)-8*x)^1 + 2723126925 * (8*x-(0)*(m:ℤ))^8 * ((1)*(m:ℤ)-8*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 16777216 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr2 : 8*x ≤ (2)*(m:ℤ)
  · have hu : 0 ≤ (8*x-(1)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((2)*(m:ℤ)-8*x) := by omega
    have cert : 16777216 * potential m x 0 = x^2 * (2723126925 * (8*x-(1)*(m:ℤ))^0 * ((2)*(m:ℤ)-8*x)^8 + 30358906080 * (8*x-(1)*(m:ℤ))^1 * ((2)*(m:ℤ)-8*x)^7 + 153627366288 * (8*x-(1)*(m:ℤ))^2 * ((2)*(m:ℤ)-8*x)^6 + 431105614848 * (8*x-(1)*(m:ℤ))^3 * ((2)*(m:ℤ)-8*x)^5 + 723124833888 * (8*x-(1)*(m:ℤ))^4 * ((2)*(m:ℤ)-8*x)^4 + 744002895360 * (8*x-(1)*(m:ℤ))^5 * ((2)*(m:ℤ)-8*x)^3 + 461193344256 * (8*x-(1)*(m:ℤ))^6 * ((2)*(m:ℤ)-8*x)^2 + 158385819648 * (8*x-(1)*(m:ℤ))^7 * ((2)*(m:ℤ)-8*x)^1 + 23184561408 * (8*x-(1)*(m:ℤ))^8 * ((2)*(m:ℤ)-8*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 16777216 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr3 : 4*x ≤ (2)*(m:ℤ)
  · have hu : 0 ≤ (4*x-(1)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((2)*(m:ℤ)-4*x) := by omega
    have cert : 65536 * potential m x 0 = x^2 * (90564693 * (4*x-(1)*(m:ℤ))^0 * ((2)*(m:ℤ)-4*x)^8 + 936163416 * (4*x-(1)*(m:ℤ))^1 * ((2)*(m:ℤ)-4*x)^7 + 4043275104 * (4*x-(1)*(m:ℤ))^2 * ((2)*(m:ℤ)-4*x)^6 + 9527791584 * (4*x-(1)*(m:ℤ))^3 * ((2)*(m:ℤ)-4*x)^5 + 13442655648 * (4*x-(1)*(m:ℤ))^4 * ((2)*(m:ℤ)-4*x)^4 + 11672037504 * (4*x-(1)*(m:ℤ))^5 * ((2)*(m:ℤ)-4*x)^3 + 6111648768 * (4*x-(1)*(m:ℤ))^6 * ((2)*(m:ℤ)-4*x)^2 + 1769703936 * (4*x-(1)*(m:ℤ))^7 * ((2)*(m:ℤ)-4*x)^1 + 217549056 * (4*x-(1)*(m:ℤ))^8 * ((2)*(m:ℤ)-4*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 65536 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr4 : 4*x ≤ (3)*(m:ℤ)
  · have hu : 0 ≤ (4*x-(2)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((3)*(m:ℤ)-4*x) := by omega
    have cert : 65536 * potential m x 0 = x^2 * (217549056 * (4*x-(2)*(m:ℤ))^0 * ((3)*(m:ℤ)-4*x)^8 + 1711080960 * (4*x-(2)*(m:ℤ))^1 * ((3)*(m:ℤ)-4*x)^7 + 5701287936 * (4*x-(2)*(m:ℤ))^2 * ((3)*(m:ℤ)-4*x)^6 + 10474594176 * (4*x-(2)*(m:ℤ))^3 * ((3)*(m:ℤ)-4*x)^5 + 11559047328 * (4*x-(2)*(m:ℤ))^4 * ((3)*(m:ℤ)-4*x)^4 + 7809460512 * (4*x-(2)*(m:ℤ))^5 * ((3)*(m:ℤ)-4*x)^3 + 3139828512 * (4*x-(2)*(m:ℤ))^6 * ((3)*(m:ℤ)-4*x)^2 + 684851880 * (4*x-(2)*(m:ℤ))^7 * ((3)*(m:ℤ)-4*x)^1 + 62271525 * (4*x-(2)*(m:ℤ))^8 * ((3)*(m:ℤ)-4*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 65536 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr5 : 8*x ≤ (7)*(m:ℤ)
  · have hu : 0 ≤ (8*x-(6)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((7)*(m:ℤ)-8*x) := by omega
    have cert : 16777216 * potential m x 0 = x^2 * (15941510400 * (8*x-(6)*(m:ℤ))^0 * ((7)*(m:ℤ)-8*x)^8 + 103637084160 * (8*x-(6)*(m:ℤ))^1 * ((7)*(m:ℤ)-8*x)^7 + 284823253248 * (8*x-(6)*(m:ℤ))^2 * ((7)*(m:ℤ)-8*x)^6 + 429599781888 * (8*x-(6)*(m:ℤ))^3 * ((7)*(m:ℤ)-8*x)^5 + 387016142688 * (8*x-(6)*(m:ℤ))^4 * ((7)*(m:ℤ)-8*x)^4 + 213806052480 * (8*x-(6)*(m:ℤ))^5 * ((7)*(m:ℤ)-8*x)^3 + 72972098256 * (8*x-(6)*(m:ℤ))^6 * ((7)*(m:ℤ)-8*x)^2 + 15603272448 * (8*x-(6)*(m:ℤ))^7 * ((7)*(m:ℤ)-8*x)^1 + 1893183213 * (8*x-(6)*(m:ℤ))^8 * ((7)*(m:ℤ)-8*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 16777216 * potential m x 0 := cert ▸ (by positivity)
    omega
  by_cases hr6 : 8*x ≤ (8)*(m:ℤ)
  · have hu : 0 ≤ (8*x-(7)*(m:ℤ)) := by omega
    have hv : 0 ≤ ((8)*(m:ℤ)-8*x) := by omega
    have cert : 16777216 * potential m x 0 = x^2 * (1893183213 * (8*x-(7)*(m:ℤ))^0 * ((8)*(m:ℤ)-8*x)^8 + 14687658960 * (8*x-(7)*(m:ℤ))^1 * ((8)*(m:ℤ)-8*x)^7 + 66562803840 * (8*x-(7)*(m:ℤ))^2 * ((8)*(m:ℤ)-8*x)^6 + 199330320384 * (8*x-(7)*(m:ℤ))^3 * ((8)*(m:ℤ)-8*x)^5 + 378730426368 * (8*x-(7)*(m:ℤ))^4 * ((8)*(m:ℤ)-8*x)^4 + 444574728192 * (8*x-(7)*(m:ℤ))^5 * ((8)*(m:ℤ)-8*x)^3 + 311616602112 * (8*x-(7)*(m:ℤ))^6 * ((8)*(m:ℤ)-8*x)^2 + 119487332352 * (8*x-(7)*(m:ℤ))^7 * ((8)*(m:ℤ)-8*x)^1 + 19277021184 * (8*x-(7)*(m:ℤ))^8 * ((8)*(m:ℤ)-8*x)^0) := by
      unfold potential
      ring
    have hn : 0 ≤ 16777216 * potential m x 0 := cert ▸ (by positivity)
    omega
  omega
end A402155Cert

namespace A402155Work.Energy
open OMA.S_oeis_a402155 A402155Cert

/-- The shifted horizontal range used by the algebra certificate is exactly
the interval of axis sites forced by the first-failure geometry. -/
theorem bottom_eq (m : ℕ) (f : ℤ → ℤ → ℤ) :
    bottom m f = ∑ x ∈ Finset.Ico (-(m:ℤ)) (m:ℤ), f x 0 := by
  unfold bottom
  apply Finset.sum_bij (fun (a:ℕ) _ => (a:ℤ)-(m:ℤ))
  · intro a ha
    have := Finset.mem_range.mp ha
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro a _ b _ h
    omega
  · intro x hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
    exact ⟨(x+m).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

/-- Reindex the nested natural sums bijectively by integer rotor sites. -/
theorem interior_eq (m : ℕ) (f : ℤ → ℤ → ℤ) :
    interior m f = ∑ v ∈ triangle (m:ℤ), f v.1 v.2 := by
  unfold A402155Cert.interior
  rw [Finset.sum_sigma' (Finset.range (2*m)) (fun a => Finset.range (2*m-a))
    (fun a b => f ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1))]
  apply Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => ((p.1:ℤ)-(m:ℤ),(p.2:ℤ)+1))
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp hp
    simp only [Finset.mem_range] at ha hb
    apply mem_triangle.mpr
    dsimp at *
    omega
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp at h₁ h₂
    obtain rfl : a=c := by omega
    obtain rfl : b=d := by omega
    rfl
  · rintro ⟨x,y⟩ hv
    obtain ⟨lo,hi,diag⟩ := mem_triangle.mp hv
    change -(m:ℤ) ≤ x at lo
    change 1 ≤ y at hi
    change x+y ≤ (m:ℤ) at diag
    refine ⟨⟨(x+m).toNat,(y-1).toNat⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,?_⟩
    · apply Finset.mem_range.mpr
      dsimp
      omega
    · apply Finset.mem_range.mpr
      dsimp
      omega
    · apply Prod.ext <;> dsimp <;> omega
  · intro _ _
    rfl

theorem allowance_eq (f : ℤ → ℤ → ℤ) (v : Site) :
    allowance (fun v => f v.1 v.2) v = gain f v.1 v.2 := by
  rcases v with ⟨x,y⟩
  simp [allowance,gain,max_assoc,sub_eq_add_neg]

/-- The potential certificate excludes the first failure whenever the
floor reward strictly exceeds the total rotor allowance on its triangle. -/
theorem impossibleOfScore {m T : ℕ} (geom : FailureGeometry (m:ℤ) T)
    (f : ℤ → ℤ → ℤ) (src : f 0 1 = 0)
    (harm : ∀ x y : ℤ, f x (y-1) + f (x+1) y + f x (y+1) + f (x-1) y ≤ 4*f x y)
    (floorNonneg : ∀ x : ℤ, -(m:ℤ) ≤ x → x < m → 0 ≤ f x 0)
    (score : interior m (gain f) < bottom m f) : False := by
  let F : Site → ℤ := fun v => f v.1 v.2
  have done : atAxis T := congrArg Prod.snd geom.finish
  have contains (t : ℕ) (ht : t < T) (ha : ¬atAxis t) : (st t).pos ∈ triangle (m:ℤ) := by
    obtain ⟨hl,_⟩ := geom.horizontal t (by omega)
    obtain ⟨hy,hd⟩ := geom.interior t ht ha
    exact mem_triangle.mpr ⟨hl,hy,by omega⟩
  have super (v : Site) (_ : v ∈ triangle (m:ℤ)) : lap F v ≤ 0 := by
    rcases v with ⟨x,y⟩
    simpa [lap,F,sub_eq_add_neg] using sub_nonpos.mpr (harm x y)
  have hits (x : ℤ) (hx : x ∈ Finset.Ico (-(m:ℤ)) (m:ℤ)) :
      ∃ i ≤ T, (st i).pos=(x,0) := geom.landed x (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
  have floor (i : ℕ) (hi : i ∈ floorTimes (T+1)) : 0 ≤ F (st i).pos := by
    obtain ⟨time,haxis⟩ := Finset.mem_filter.mp hi
    have ht := Finset.mem_range.mp time
    have hz : (st i).pos.2=0 := haxis
    obtain ⟨xl,xh⟩ := geom.horizontal i (by omega)
    simpa [F,hz] using floorNonneg _ xl xh
  have lim := boundaryRewardBound F _ T _ done contains super hits floor
  have s : F (0,1)=0 := src
  rw [s,mul_zero,sub_zero] at lim
  rw [bottom_eq,interior_eq] at score
  have eqg : (∑ v ∈ triangle (m:ℤ), allowance F v) =
      ∑ v ∈ triangle (m:ℤ), gain f v.1 v.2 :=
    Finset.sum_congr rfl fun v _ => allowance_eq f v
  exact (not_lt_of_ge (lim.trans_eq eqg)) score

theorem impossibleOfPolynomialScore {m T : ℕ} (geom : FailureGeometry (m:ℤ) T)
    (floorNonneg : ∀ x : ℤ, -(m:ℤ) ≤ x → x < m → 0 ≤ potential m x 0)
    (score : interior m (gain (potential m)) < bottom m (potential m)) : False :=
  impossibleOfScore geom _ (potentialSource m) (fun x y => (potentialHarmonic m x y).le)
    floorNonneg score

/-- Assembly with the polynomial floor certificate leaves just the strict
score at the proposed radius. -/
theorem noFailureOfScore {m T : ℕ}
    (score : interior m (gain (potential m)) < bottom m (potential m)) :
    ¬FailureGeometry (m:ℤ) T := fun geom =>
  impossibleOfPolynomialScore geom (fun x lo hi => floorNonnegative m x lo hi.le) score

/-- A finite set of small-radius exclusions and the score bound above the
chosen cutoff together establish the native reduction step. -/
theorem h3OfScoreAbove (M : ℕ)
    (small : ∀ m : ℕ, 1 ≤ m → m < M → ∀ T, ¬FailureGeometry (m:ℤ) T)
    (large : ∀ m : ℕ, M ≤ m → interior m (gain (potential m)) < bottom m (potential m)) :
    OMA.R_oeis_a402155_R1.H3 := by
  by_contra fail
  obtain ⟨r,T,geom⟩ := failureGeometryOfNotH3 fail
  have positive := geom.positive
  lift r to ℕ using (by omega : 0 ≤ r) with m
  by_cases h : m < M
  · exact small m (by omega) h T geom
  · exact noFailureOfScore (large m (by omega)) geom

end A402155Work.Energy

namespace A402155Bernstein

open Finset Polynomial

/-- The three-cell sampling weight on the integer simplex of degree D. -/
def weight (a b c D i j : ℕ) : ℕ :=
  a.choose i * b.choose j * c.choose (D-i-j)

private noncomputable def marked (a h : ℕ) : ℕ[X] :=
  C (a.choose h) * (X^h * (X+1)^(a-h))

private theorem markedCoeff (a h i : ℕ) :
    (marked a h).coeff i = a.choose i * i.choose h := by
  rw [marked,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul']
  by_cases hi : h ≤ i
  · simp [hi,Polynomial.coeff_X_add_one_pow,Nat.choose_mul hi]
  · simp [hi,Nat.choose_eq_zero_of_lt (by omega : i<h)]

private theorem coeffTriple (f g p : ℕ[X]) (D : ℕ) :
    (f * (g*p)).coeff D =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D-i+1), f.coeff i * g.coeff j * p.coeff (D-i-j) := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact (Nat.mul_assoc _ _ _).symm

/-- Joint factorial moments of the two recorded coordinates. -/
theorem weightMoment (a b c N D h l : ℕ) (total : a+b+c=N) (degree : h+l≤D) :
    (∑ i ∈ range (D+1), ∑ j ∈ range (D-i+1),
      weight a b c D i j * i.choose h * j.choose l) =
      a.choose h * b.choose l * (N-h-l).choose (D-h-l) := by
  have ident : marked a h * (marked b l * (X+1)^c) =
      C (a.choose h*b.choose l) * (X^(h+l) * (X+1)^((a-h)+(b-l)+c)) := by
    simp only [marked,map_mul,pow_add]; ring
  have sumEq := coeffTriple (marked a h) (marked b l) ((X+1)^c) D
  rw [ident,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',if_pos degree,
      Polynomial.coeff_X_add_one_pow] at sumEq
  simp only [markedCoeff,Polynomial.coeff_X_add_one_pow,Nat.cast_id] at sumEq
  calc
    _ = ∑ i ∈ range (D+1), ∑ j ∈ range (D-i+1),
        (a.choose i * i.choose h) * (b.choose j * j.choose l) * c.choose (D-i-j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          unfold weight
          ring
    _ = _ := by
      rw [←sumEq]
      by_cases ha : h≤a
      · by_cases hb : l≤b
        · rw [show (a-h)+(b-l)+c=N-h-l by omega, show D-(h+l)=D-h-l by omega]
        · simp [Nat.choose_eq_zero_of_lt (by omega : b<l)]
      · simp [Nat.choose_eq_zero_of_lt (by omega : a<h)]

theorem weightSum (a b c N D : ℕ) (total : a+b+c=N) :
    (∑ i ∈ range (D+1), ∑ j ∈ range (D-i+1), weight a b c D i j) = N.choose D := by
  simpa using weightMoment a b c N D 0 0 total (by omega)

private theorem columnTwo (n i j : ℕ) :
    (∑ p ∈ antidiagonal n, p.1.choose i * p.2.choose j) = (n+1).choose (i+j+1) := by
  induction n generalizing i j with
  | zero =>
    cases i <;> cases j <;> simp [Nat.choose]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    cases i with
    | zero =>
      simp only [Nat.choose_zero_right,one_mul,zero_add]
      have h := ih 0 j
      simp only [Nat.choose_zero_right,one_mul,zero_add] at h
      rw [h]
      exact (Nat.choose_succ_succ (n+1) j).symm
    | succ i =>
      simp only [Nat.choose_zero_succ,zero_mul,zero_add]
      calc
        _ = ∑ p ∈ antidiagonal n, (p.1.choose i + p.1.choose (i+1)) * p.2.choose j := by rfl
        _ = _ := by
          simp only [Nat.add_mul,Finset.sum_add_distrib,ih]
          rw [show i+1+j=i+j+1 by omega]
          exact (Nat.choose_succ_succ (n+1) (i+j+1)).symm

/-- The sum down a fixed column over all weak compositions of N into three counts. -/
theorem weightColumn (N D i j : ℕ) (valid : i+j≤D) :
    (∑ a ∈ range (N+1), ∑ b ∈ range (N-a+1), weight a b (N-a-b) D i j) =
      (N+2).choose (D+2) := by
  let k := D-i-j
  have inner (s : ℕ) :
      (∑ b ∈ range (s+1), b.choose j * (s-b).choose k) = (s+1).choose (j+k+1) := by
    simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using columnTwo s j k
  calc
    _ = ∑ a ∈ range (N+1), a.choose i * (N-a+1).choose (j+k+1) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [←inner,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      unfold weight
      exact Nat.mul_assoc _ _ _
    _ = ∑ p ∈ antidiagonal N, p.1.choose i * (p.2+1).choose (j+k+1) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ p ∈ antidiagonal (N+1), p.1.choose i * p.2.choose (j+k+1) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp
    _ = _ := by
      rw [columnTwo]
      congr 1
      dsimp [k]; omega


end A402155Bernstein

namespace A402155Bernstein

open Finset

def triangle (n : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j

def peak (x y z : ℚ) : ℚ := max 0 (max x (max y z))

def mix (N D E : ℕ) (Q : ℕ → ℚ) (H : ℕ → ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  ∑ t ∈ range (E+1), Q t * (triangle D (fun i j =>
    (weight a b (N-a-b) D i j : ℚ) * H t i j) / (N.choose D : ℚ))

private theorem triSum {α : Type*} (n : ℕ) (s : Finset α) (f : ℕ → ℕ → α → ℚ) :
    triangle n (fun a b => ∑ x ∈ s, f a b x) =
      ∑ x ∈ s, triangle n (fun a b => f a b x) := by
  unfold triangle
  calc
    _ = ∑ a ∈ range (n+1), ∑ x ∈ s, ∑ b ∈ range (n-a+1), f a b x := by
      apply sum_congr rfl; intro a ha; exact sum_comm
    _ = _ := sum_comm

private theorem triSwap (n d : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) :
    triangle n (fun a b => triangle d (fun i j => f a b i j)) =
    triangle d (fun i j => triangle n (fun a b => f a b i j)) := by
  change triangle n (fun a b => ∑ i ∈ range (d+1), ∑ j ∈ range (d-i+1), f a b i j) = _
  rw [triSum]
  apply sum_congr rfl
  intro i hi
  exact triSum _ _ _

private theorem triScale (n : ℕ) (r : ℚ) (f : ℕ → ℕ → ℚ) :
    triangle n (fun i j => r * f i j) = r * triangle n f := by
  simp [triangle,mul_sum]

private theorem triRight (n : ℕ) (f : ℕ → ℕ → ℚ) (r : ℚ) :
    triangle n (fun i j => f i j * r) = triangle n f * r := by
  simp [triangle,sum_mul]

private theorem triMono {n : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ i j : ℕ, i+j≤n → f i j ≤ g i j) : triangle n f ≤ triangle n g := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact h _ _ (by have := mem_range.mp hi; have := mem_range.mp hj; omega)

private theorem triCongr {n : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ i j : ℕ, i+j≤n → f i j = g i j) : triangle n f = triangle n g := by
  exact le_antisymm (triMono (fun i j p => (h i j p).le)) (triMono (fun i j p => (h i j p).ge))

private theorem massColumns (N D : ℕ) (H : ℕ → ℕ → ℚ) :
    triangle N (fun a b => triangle D (fun i j => (weight a b (N-a-b) D i j : ℚ) * H i j)) =
      ((N+2).choose (D+2) : ℚ) * triangle D H := by
  rw [triSwap,←triScale]
  apply triCongr
  intro i j h
  rw [triRight]
  congr 1
  unfold triangle
  dsimp only
  exact_mod_cast weightColumn N D i j h

theorem sumMix (N D E : ℕ) (Q : ℕ → ℚ) (H : ℕ → ℕ → ℕ → ℚ) :
    triangle N (mix N D E Q H) =
    ((N+2).choose (D+2) : ℚ) / (N.choose D : ℚ) *
      ∑ t ∈ range (E+1), Q t * triangle D (H t) := by
  unfold mix
  rw [triSum,mul_sum]
  apply sum_congr rfl
  intro t ht
  simp_rw [div_eq_mul_inv]
  rw [triScale,triRight,massColumns]
  ring

private theorem mixMono (N D E : ℕ) {Q : ℕ → ℚ} (hq : ∀ t ∈ range (E+1), 0≤Q t)
    {f g : ℕ → ℕ → ℕ → ℚ} (h : ∀ t i j, f t i j ≤ g t i j) (a b : ℕ) :
    mix N D E Q f a b ≤ mix N D E Q g a b := by
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hq t ht)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply triMono
  intro i j hdeg
  exact mul_le_mul_of_nonneg_left (h t i j) (by positivity)

theorem peakMix (N D E : ℕ) {Q : ℕ → ℚ} (hq : ∀ t ∈ range (E+1), 0≤Q t)
    (A B C : ℕ → ℕ → ℕ → ℚ) (a b : ℕ) :
    peak (mix N D E Q A a b) (mix N D E Q B a b) (mix N D E Q C a b) ≤
    mix N D E Q (fun t i j => peak (A t i j) (B t i j) (C t i j)) a b := by
  let F := fun t i j => peak (A t i j) (B t i j) (C t i j)
  have hz : mix N D E Q (fun _ _ _ => 0) a b = 0 := by simp [mix,triangle]
  have nonneg : 0 ≤ mix N D E Q F a b := hz ▸
    mixMono N D E hq (f:=fun _ _ _ => 0) (g:=F) (fun _ _ _ => le_max_left _ _) a b
  apply max_le nonneg
  apply max_le (mixMono N D E hq (fun t i j => le_trans (le_max_left _ _) (le_max_right _ _)) a b)
  apply max_le (mixMono N D E hq (fun t i j =>
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) a b)
  exact mixMono N D E hq (fun t i j =>
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) a b

theorem envelopeStrict (N D E : ℕ) (hd : D≤N) {Q : ℕ → ℚ}
    (hq : ∀ t ∈ range (E+1), 0≤Q t) (norm : ∑ t ∈ range (E+1), Q t = 1)
    (A B C : ℕ → ℕ → ℕ → ℚ) (bottom : ℕ → ℚ)
    (col : ∀ t ∈ range (E+1),
      triangle D (fun i j => peak (A t i j) (B t i j) (C t i j)) <
        ((D+2).choose 2 : ℚ) * bottom t) :
    triangle N (fun a b => peak (mix N D E Q A a b) (mix N D E Q B a b)
      (mix N D E Q C a b)) <
      ((N+2).choose 2 : ℚ) * ∑ t ∈ range (E+1), Q t * bottom t := by
  let F := fun t i j => peak (A t i j) (B t i j) (C t i j)
  have cmp := triMono (n:=N) (fun a b _ => peakMix N D E hq A B C a b)
  have witness : ∃ t ∈ range (E+1), 0 < Q t := by
    by_contra! none
    have zero : ∑ t ∈ range (E+1), Q t = 0 := sum_eq_zero (fun t ht => le_antisymm (none t ht) (hq t ht))
    linarith
  obtain ⟨t,ht,positive⟩ := witness
  have avg : (∑ t ∈ range (E+1), Q t * triangle D (F t)) <
      ∑ t ∈ range (E+1), Q t * (((D+2).choose 2 : ℚ) * bottom t) :=
    sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (col t ht).le (hq t ht))
      ⟨t,ht,mul_lt_mul_of_pos_left (col t ht) positive⟩
  have den : 0 < (N.choose D : ℚ) := by exact_mod_cast Nat.choose_pos hd
  have num : 0 < ((N+2).choose (D+2) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : D+2≤N+2)
  have area : ((N+2).choose (D+2) : ℚ) / (N.choose D : ℚ) * ((D+2).choose 2 : ℚ) =
      ((N+2).choose 2 : ℚ) := by
    have prod := Nat.choose_mul (n:=N+2) (by omega : 2≤D+2)
    simp only [Nat.add_sub_cancel] at prod
    have h : ((N+2).choose (D+2) : ℚ) * ((D+2).choose 2 : ℚ) =
        ((N+2).choose 2 : ℚ) * (N.choose D : ℚ) := by exact_mod_cast prod
    field_simp [den.ne']; linarith
  apply lt_of_le_of_lt cmp
  change triangle N (mix N D E Q F) < _
  rw [sumMix]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left avg (div_pos num den))
  rw [←area,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  ring

def simpleBinomial (E : ℕ) (u : ℚ) (t : ℕ) : ℚ := (E.choose t : ℚ) * u^t * (1-u)^(E-t)

theorem simpleBinomial_nonneg (E : ℕ) {u : ℚ} (hu : 0≤u) (hu' : u≤1) (t : ℕ) :
    0 ≤ simpleBinomial E u t := by unfold simpleBinomial; positivity

theorem simpleBinomial_sum (E : ℕ) (u : ℚ) :
    ∑ t ∈ range (E+1), simpleBinomial E u t = 1 := by
  have id := add_pow u (1-u) E
  simp only [add_sub_cancel,one_pow] at id
  rw [id]
  apply sum_congr rfl
  intro i hi
  unfold simpleBinomial
  ring

/-- Cancellation of the falling-factorial elevation denominator. -/
theorem translatedMoment (N D h : ℕ) (hd : h≤D) (hn : D≤N) (q : ℚ)
    (scaled : q*((N:ℚ)+1)=2) :
    (∏ k ∈ range h, (2-((k:ℚ)+1)*q)) * ((N-h).choose (D-h) : ℚ) =
      q^h * (D.descFactorial h : ℚ) * (N.choose D : ℚ) := by
  have fac : (∏ k ∈ range h, (2-((k:ℚ)+1)*q)) = q^h*(N.descFactorial h : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    calc
      _ = ∏ k ∈ range h, q * ((N-k : ℕ) : ℚ) := by
        apply prod_congr rfl
        intro k hk
        have small := mem_range.mp hk
        rw [Nat.cast_sub (by omega : k≤N)]
        linarith
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  have product : N.descFactorial h * (N-h).choose (D-h) = D.descFactorial h * N.choose D := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc,←Nat.choose_mul hd]
    ac_rfl
  rw [fac,mul_assoc]
  have casted : (N.descFactorial h : ℚ) * ((N-h).choose (D-h) : ℚ) =
      (D.descFactorial h : ℚ) * (N.choose D : ℚ) := by exact_mod_cast product
  rw [casted,mul_assoc]


end A402155Bernstein

namespace A402155Cert
open Finset

def coefficientScale : ℤ := 4277855790997870977496777752576000

def floorCoeff (t : ℕ) : ℤ :=
  (#[42893159999922481310712976917292646400, 43026338817530082886823117673254092800, 43159629371081885271836483012001792000, 43293031660577888465753072933535744000, 43426545697144864301544102227387351040, 43560171503036356445152000472619417600, 43693909111631399291271575429746636800, 43827758567431955754912339824576563200, 43961719926059074776711523291655117760, 44095793254247770177936813012684716480, 44229978629840623316828592811318093125] : Array ℤ)[t]?.getD 0

def coef_0_0_0 : Array ℤ := #[804142775880197790607889288373731328000, 800964489447078534891770838632733081600, 797785947773413926269801832465511219200, 794606980852663892429050283153345740800, 791427425937941501894368361238655795200, 788247127635132497151359860682858496000, 785065937995670583733300464332457369600, 781883716608960304405202461962657820800, 778700330694435325622522868874320638400, 775515655193235798287595358037904075000, 772329572859484126473722054107210422000]
def coef_0_0_1 : Array ℤ := #[-79236467219963765238748316009968435200, -78987834352431158979471678289918033920, -78734239266979902122920540325176934400, -78475743934130091079835906557339238400, -78212412531745158796912188616192819200, -77944311436119261051047326425614131200, -77671509213281316644917401768991549440, -77394076610494995799870353317592111360, -77112086547933768961181420840154456000, -76825614110509967018161095032285461140, -76534736539836663735421859813884571325]
def coef_0_0_2 : Array ℤ := #[2554759739784578076970956389508710400, 2630461517875393061920141111103324160, 2703691659798276644420483092725104640, 2774475909049854720271229669246238720, 2842839938433360427823350802220318720, 2908809354605360988776071963008614400, 2972409702414006128083107543821721600, 3033666469030147081763346982775289600, 3092605087872790669537168839149546880, 3149250942330466199102341791829240920, 3203629369280193956533391326239373500]
def coef_0_0_3 : Array ℤ := #[554910561365937896895239512129536000, 533922241133167652199061568618496000, 513362964599404937877348389014732800, 493227622320787070754214869703065600, 473511133700054356721954877501603840, 454208446692105338227140857965363200, 435314537531861842698717176026214400, 416824410483844239109253993955964800, 398733097612855545666629959530372480, 381035658575171920095985996299600360, 363727180429636577794641925373099250]
def coef_0_0_4 : Array ℤ := #[-96880214270434507360949061550080000, -94557037013743499094068822016000000, -92269795389160963370963104589414400, -90018329717747003675219326166630400, -87802469865618145876698126247526400, -85622035619068345284454839767040000, -83476837053888358156881856424755200, -81366674898863636985716029184313600, -79291340893434039229386735785740800, -77250618139501729499028516633114000, -75244281447376703057081284523925000]
def coef_0_0_5 : Array ℤ := #[6528439996452900727008780091392000, 6427523421157873307275090722816000, 6326497524296486243790031631155200, 6225439728415682007154071856742400, 6124424078037886151632257377894400, 6023521333788662684936344596480000, 5922799064777717410090479589785600, 5822321739245161390640498486169600, 5722150813485508306912373937043200, 5622344819062414150701389086782000, 5522959448327676124587957764625000]
def coef_0_0_6 : Array ℤ := #[-68661601206635237852727528652800, -73188290392732830976466107760640, -77399485018219061292191019171840, -81308313765999621816549554257920, -84927480801671968476635080949760, -88269276805699427175687841382400, -91345589789111320017636911185920, -94167915694922878848864266158080, -96747368787520926696915487073280, -99094691832309574668539734250880, -101220266067954650750236927824000]
def coef_0_0_7 : Array ℤ := #[-17700889869675849053960876851200, -16927079174840399651219429130240, -16182504826932503688367791144960, -15466188301495833635191447879680, -14777180066484519210933068759040, -14114558839718204215772523724800, -13477430861620380434772346798080, -12864929183053642706173806712320, -12276212968062582032446211589120, -11710466811332409572405884324800, -11166900070169070452389390380000]
def coef_0_0_8 : Array ℤ := #[943553280908872346149217894400, 909980602932522640280754585600, 877544206809955291169921433600, 846207915923420172230905036800, 815936617822247972765926686720, 786696236235954783410208768000, 758453703698154648959270092800, 731176934772812168223957427200, 704834799874273481820147256320, 679397099672433054161897020800, 654834540074324931200159280000]
def coef_0_0_9 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]
def coef_0_1_0 : Array ℤ := #[-63790452205005852480945950549449113600, -63380237224110480210010532753619025920, -62972802344068805057446149793272299520, -62568143788487952578740694997068021760, -62166257299567896472295686747281162240, -61767138161510374838585217447673958400, -61370781223330069878209810337594316800, -60977180921075364695065394713604948160, -60586331299466056971044904562219865280, -60198226032955464672971184544895554590, -59812858446224404247390921349178531575]
def coef_0_1_1 : Array ℤ := #[10984865769194063277845597331338035200, 10844285040352603544136453025620295680, 10705286181471035344661739308863979520, 10567852141436839807528195792290447360, 10431966226082810609214613722350223360, 10297612089655270149619090944847872000, 10164773726420530840945117825420984320, 10033435462408844024149879550451886080, 9903581947295036614423337525361262080, 9775198146414995365259168397518905440, 9648269332917120555880089406515754500]
def coef_0_1_2 : Array ℤ := #[-976995504169316007094513834131456000, -964376019305041699295522757122457600, -951867295242595571825800535605248000, -939468506261103444295719354551500800, -927178843415076612688897464704040960, -914997513993028488961383780253900800, -902923740987783582421275964839014400, -890956762578356064551070373139385600, -879095831623272722298412961128278720, -867340215165212877891481886484344340, -855689193946835827080423091220085750]
def coef_0_1_3 : Array ℤ := #[25331801019765723087767366270976000, 25622944178878340977002694469222400, 25891197202917662798126965063680000, 26137291570281993513369900102451200, 26361941596836434406324209280614400, 26565844756996288787449060601856000, 26749682000156230013906297192448000, 26914118062499521806312507750220800, 27059801774222775646290291983712000, 27187366362212836156563979461068400, 27297429748213406592547092000645000]
def coef_0_1_4 : Array ℤ := #[4245631449037864538985562374144000, 4077872857312627133834454682828800, 3915306639037541305407576106598400, 3757798070137256800384230359040000, 3605215369784907145130269094707200, 3457429648501862547718639239168000, 3314314856883915104034610226995200, 3175747734953765152581962181984000, 3041607762139414241311379894707200, 2911777107877816051658600969571600, 2786140582842891556234952504505000]
def coef_0_1_5 : Array ℤ := #[-503068634320320534136041662054400, -487916482073224502054644560691200, -473167694408939263695708990996480, -458813055012997973555390384701440, -444843514517813161310234251100160, -431250188719007628001352259993600, -418024356774482115269737491824640, -405157459387536847929172443586560, -392641096975344199801253614233600, -380467027824048964692814408750080, -368627166231751104422783719824000]
def coef_0_1_6 : Array ℤ := #[19194203708711541979608829132800, 18711081696989462915905675591680, 18237705673189079789195514347520, 17773970806273037017708819906560, 17319769440960338781322818355200, 16874991325314704489397770649600, 16439523829878269159220082728960, 16013252158538476594694033917440, 15596059551315805348322326882560, 15187827479259544049927901650400, 14788435831638206105018421540000]
def coef_0_1_7 : Array ℤ := #[71400391049348149593872793600, 63942373450870740413212262400, 56911834257757614312416870400, 50289375024962083663065907200, 44056342870604883779313991680, 38194806143420398736474112000, 32687530732158950525010739200, 27517957005749287061853388800, 22670177372976096410418478080, 18128914450392791827242115200, 13879499827169194997098320000]
def coef_0_1_8 : Array ℤ := #[-15594425030993669900992512000, -14981786904776061440596377600, -14391940375515953294947123200, -13824091807247861078084812800, -13277472964717833077391360000, -12751340289855109794496512000, -12244974195337529541061017600, -11757678374986726454147635200, -11288779130727122103238118400, -10837624715841039898145616000, -10403584694250954553947600000]
def coef_0_2_0 : Array ℤ := #[-2554759739784578076970956389508710400, -2482742004413065006892557752713871360, -2412073105681534956385330544026583040, -2342727869958010111364961917581393920, -2274681622580467425529934946187345920, -2207910178099698508161988432850534400, -2142389830676852725993845941157273600, -2078097344634778904389054568666054400, -2015009945162226984873012505431972480, -1953105309169919532664894940342780520, -1892361556297454021121770914904203500]
def coef_0_2_1 : Array ℤ := #[-554910561365937896895239512129536000, -545597853308213567072287155919257600, -536421316555143013259109306728448000, -527379328629434433669953726133043200, -518470283902760189575131746044477440, -509692593425967139883673513288499200, -501044684759006085909133564729651200, -492525001800706954797933693101769600, -484132004618522985456242859972449280, -475864169278363732463072330358045360, -467719987674633181807230842442261750]
def coef_0_2_2 : Array ℤ := #[96880214270434507360949061550080000, 94773088536980993590435305121382400, 92709534529814965227395005965926400, 90688668439664346992447508578304000, 88709624224876239339293460607795200, 86771553265968234064990718717952000, 84873624026112854759929877810380800, 83015021717493055441735616794771200, 81194947973465404463503143175987200, 79412620526466394690037141562171600, 77667272891596249793991254200005000]
def coef_0_2_3 : Array ℤ := #[-6528439996452900727008780091392000, -6386797761803465310748530022809600, -6247947390571736928524216932761600, -6111840500889540325026693120000000, -5978429409256237830052183316889600, -5847667122960112067861605060608000, -5719507332547159610745854522572800, -5593904404337398309440311094336000, -5470813372988774538208688386233600, -5350189934108741512897417269394800, -5231990436913566092549733215265000]
def coef_0_2_4 : Array ℤ := #[68661601206635237852727528652800, 69762317417596858951920349347840, 70742772542611551185675904614400, 71608548356101884648755508019200, 72365030458651970621350021693440, 73017413899848008806869113241600, 73570708674139601676001775616000, 74029745091482515617032856268800, 74399179024543473651617950141440, 74683497034264850730441764979840, 74887021375601929222290365232000]
def coef_0_2_5 : Array ℤ := #[17700889869675849053960876851200, 17007286092389980894295501045760, 16338750214903029780983096279040, 15694448763642174350120473067520, 15073573449073607406890338222080, 14475340493708622183152669491200, 13898989974854554616827027537920, 13343785181906630782659760212480, 12809011987974484491357285849600, 12293978235635133782892177912000, 11798013136602522360696858000000]
def coef_0_2_6 : Array ℤ := #[-943553280908872346149217894400, -909468538133410545830933299200, -876555637267224997718183116800, -844776666779143838616885657600, -814094848555821846841912197120, -784474507601605436917432320000, -755881042411240036241397350400, -728280896005852813555098854400, -701641527622545594457554693120, -675931385047848901182758332800, -651119877585217723773570480000]
def coef_0_2_7 : Array ℤ := #[9971752727017730844131328000, 9580005298456319989540454400, 9202831806969366384004300800, 8839724767248027319743283200, 8490192936301723873443840000, 8153760850802692711907328000, 7829968375361021612160614400, 7518370261561385276487628800, 7218535717591390237823769600, 6930047988290368525311504000, 6652503945446617642784400000]
def coef_0_3_0 : Array ℤ := #[976995504169316007094513834131456000, 957540590539129592226567005877043200, 938434862995775401619983174100582400, 919672528455614767643858584888934400, 901247881279460465907771499053711360, 883155302206657331509490303949004800, 865389257293645688137206755972198400, 847944296857266765482510950807641600, 830815054423061430763637654042905920, 813996245678805669278932911581944140, 797482667433518329043730065131050750]
def coef_0_3_1 : Array ℤ := #[-25331801019765723087767366270976000, -24603255274215822121471087057305600, -23895502873467334614460193675673600, -23207975153930311034488140437913600, -22540117918943272854283297003929600, -21891391106644665797224784744448000, -21261268464275399404160928400588800, -20649237228834003629913369043238400, -20054797814004770921434016628614400, -19477463503278221716520775378466800, -18916760149182326542002031605465000]
def coef_0_3_2 : Array ℤ := #[-4245631449037864538985562374144000, -4131472566893279237458401794457600, -4020245655983806618755941164646400, -3911879286060362405542807732224000, -3806303648685520811028196766515200, -3703450524239584632109136486400000, -3603253249470218111256969420595200, -3505646685581154929415079533600000, -3410567186855347248590337694963200, -3317952569807785295128313987816400, -3227742082863090184887261711945000]
def coef_0_3_3 : Array ℤ := #[503068634320320534136041662054400, 488055146929706387826311870545920, 473471122238388422994849221836800, 459304894999797854996987589427200, 445545095851966093447822961541120, 432180644540661403442142629068800, 419200743271584821970565700812800, 406594870190160366764173494988800, 394352772987428166011177243013120, 382464462630525286876181502232320, 370920207216217638750517025136000]
def coef_0_3_4 : Array ℤ := #[-19194203708711541979608829132800, -18617742207514733709600730644480, -18057559171470911033868571115520, -17513228956987965218727143669760, -16984335973269042923131109376000, -16470474477714061734693902745600, -15971248374505414319010000936960, -15486271016358515960466517962240, -15015165009416839445900083004160, -14557562021270124299470618634400, -14113102592073542595427598940000]
def coef_0_3_5 : Array ℤ := #[-71400391049348149593872793600, -66270721782403921552500326400, -61406840064467505678542438400, -56797236066889707981845299200, -52430830642441798635151687680, -48296961511015581614702592000, -44385369805210293587821363200, -40686186969608097720589516800, -37189922007510617807441710080, -33887449068887849836412995200, -30769995373277470376386320000]
def coef_0_3_6 : Array ℤ := #[15594425030993669900992512000, 14981786904776061440596377600, 14391940375515953294947123200, 13824091807247861078084812800, 13277472964717833077391360000, 12751340289855109794496512000, 12244974195337529541061017600, 11757678374986726454147635200, 11288779130727122103238118400, 10837624715841039898145616000, 10403584694250954553947600000]
def coef_0_4_0 : Array ℤ := #[-96880214270434507360949061550080000, -94989140060218488086801788226764800, -93129435398431037777049221175705600, -91300728565771922421837888513638400, -89502647706584710985368093851648000, -87734821012929777105051701612544000, -85996876901888472158900755113984000, -84288444186235071943148521137696000, -82609152238613237957303292470361600, -80958631149353715227747421131005200, -79336511878069820206632247332885000]
def coef_0_4_1 : Array ℤ := #[6528439996452900727008780091392000, 6346072102449057314221969322803200, 6168654623965400559550857845145600, 5996058870101598382669211212185600, 5828159287689651478143119956377600, 5664833392138415410635618103296000, 5505961699540785260127816113356800, 5351427660030256555743259109606400, 5201117592373296362821623223161600, 5054920619783703089058304902471600, 4912728606944901827836188742305000]
def coef_0_4_2 : Array ℤ := #[-68661601206635237852727528652800, -66336344442460886927374590935040, -64088769962798119230303255920640, -61916355089580989624897104773120, -59816654818688150271314739855360, -57787299641980910836064511590400, -55825993420796694331295239864320, -53930511310092659543752092794880, -52098697732428392191895406228480, -50328464400971832669156654698880, -48617788390708952468272128624000]
def coef_0_4_3 : Array ℤ := #[-17700889869675849053960876851200, -17087493009939562137371572961280, -16494415121618681938309357240320, -15921020258565907532350236917760, -15366690934938063846386612305920, -14830827644606931590053788057600, -14312848390974932410645336719360, -13812188227052717779945280202240, -13328298805654087931413665607680, -12860647939562262585913427803200, -12408719171520328165840813020000]
def coef_0_4_4 : Array ℤ := #[943553280908872346149217894400, 908956473334298451381112012800, 875567067724494704266444800000, 843345417634867505002866278400, 812253079289395720917897707520, 782252778967256090424655872000, 753308381124325423523524608000, 725384857238893458886240281600, 698448255370817707094962129920, 672465670423264748203619644800, 647405215096110516346981680000]
def coef_0_4_5 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]
def coef_0_5_0 : Array ℤ := #[4245631449037864538985562374144000, 4185072276473931341082348906086400, 4124499817072018997468289879244800, 4063958350867440674929432225382400, 4003489994848280629161689441894400, 3943134775189803200155074920448000, 3882930697667397209763805760102400, 3822913816277035083926852909433600, 3763118300092430330299377656217600, 3703576498388241752646636162714000, 3644319004058799904355689196025000]
def coef_0_5_1 : Array ℤ := #[-503068634320320534136041662054400, -488193811786188273597979180400640, -473738738904483359502847338086400, -459692261267097304747929187123200, -446043497761901528467012394680320, -432781834635414810498927860121600, -419896919659558680244687122432000, -407378656401533871980320823500800, -395217198595825053770568392939520, -383402944617317056425972282071040, -371926532054483716709378474352000]
def coef_0_5_2 : Array ℤ := #[19194203708711541979608829132800, 18524402718040004503295785697280, 17877041484824489556460248760320, 17251407108698479528600204738560, 16646807754919588706452242432000, 16062572094863353191468358041600, 15498048758909157916570128015360, 14952605801542019064463528189440, 14425630178492138478184788860160, 13916527235732607546175736594400, 13424720210154349181999006940000]
def coef_0_5_3 : Array ℤ := #[71400391049348149593872793600, 68599070113937102691788390400, 65901845871177397044668006400, 63305097108817332300624691200, 60805318414278713490989383680, 58399116878610764492931072000, 56083208878261636650631987200, 53854416933466908379325644800, 51709666642045139204464942080, 49645983687382907845583875200, 47660490919385745755674320000]
def coef_0_5_4 : Array ℤ := #[-15594425030993669900992512000, -14981786904776061440596377600, -14391940375515953294947123200, -13824091807247861078084812800, -13277472964717833077391360000, -12751340289855109794496512000, -12244974195337529541061017600, -11757678374986726454147635200, -11288779130727122103238118400, -10837624715841039898145616000, -10403584694250954553947600000]
def coef_0_6_0 : Array ℤ := #[68661601206635237852727528652800, 62910371467324914902828832522240, 57437477278778765426073073090560, 52232065350197132634594402631680, 47283645602151883241170686443520, 42582080733651821592271473868800, 38117576032558835745138828410880, 33880669425723054720869176504320, 29862221765173166932451147750400, 26053407346671131832307964880000, 22445704656918561485593011600000]
def coef_0_6_1 : Array ℤ := #[17700889869675849053960876851200, 17167699927489143380447644876800, 16649499547079460160346574028800, 16145902786267033181880739430400, 15656532524077888529421891010560, 15181020292413132436475879424000, 14719006109981513816227274342400, 14270138318491903698030366681600, 13834073421101392352615350863360, 13410475923113795981469633998400, 12999018174922487867821255440000]
def coef_0_6_2 : Array ℤ := #[-943553280908872346149217894400, -908444408535186356931290726400, -874578498181764410814706483200, -841914168490591171388846899200, -810411310022969594993883217920, -780031050332906743931879424000, -750735719837410810805651865600, -722488818471934104217381708800, -695254983119089819732369566720, -668999955798680595224480956800, -643690552607003308920392880000]
def coef_0_6_3 : Array ℤ := #[9971752727017730844131328000, 9580005298456319989540454400, 9202831806969366384004300800, 8839724767248027319743283200, 8490192936301723873443840000, 8153760850802692711907328000, 7829968375361021612160614400, 7518370261561385276487628800, 7218535717591390237823769600, 6930047988290368525311504000, 6652503945446617642784400000]
def coef_0_7_0 : Array ℤ := #[-19194203708711541979608829132800, -18431063228565275296990840750080, -17696152613249815356970547281920, -16988505261404579947328003112960, -16307184785911976131286217523200, -15651284176762578859721136537600, -15019924983089499951900463964160, -14412256514088985906685064599040, -13827455058541702445176444450560, -13264723122646993790043255530400, -12723288685880625864732645540000]
def coef_0_7_1 : Array ℤ := #[-71400391049348149593872793600, -70927418445470283831076454400, -70396851677887288410793574400, -69812958150744956619404083200, -69179806186115628346827079680, -68501272246205947371159552000, -67781047951312979713442611200, -67022646897325719038061772800, -66229411276579660601488174080, -65404518305877965854754755200, -64550986465494021134962320000]
def coef_0_7_2 : Array ℤ := #[15594425030993669900992512000, 14981786904776061440596377600, 14391940375515953294947123200, 13824091807247861078084812800, 13277472964717833077391360000, 12751340289855109794496512000, 12244974195337529541061017600, 11757678374986726454147635200, 11288779130727122103238118400, 10837624715841039898145616000, 10403584694250954553947600000]
def coef_0_8_0 : Array ℤ := #[943553280908872346149217894400, 907932343736074262481469440000, 873589928639034117362968166400, 840482919346314837774827520000, 808569540756543469069868728320, 777809321698557397439102976000, 748163058550496198087779123200, 719592779704974749548523136000, 692061710867361932369777003520, 665534241174096442245342268800, 639975890117896101493804080000]
def coef_0_8_1 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]
def coef_0_9_0 : Array ℤ := #[-15594425030993669900992512000, -14981786904776061440596377600, -14391940375515953294947123200, -13824091807247861078084812800, -13277472964717833077391360000, -12751340289855109794496512000, -12244974195337529541061017600, -11757678374986726454147635200, -11288779130727122103238118400, -10837624715841039898145616000, -10403584694250954553947600000]
def coef_1_0_0 : Array ℤ := #[479487744189787366383703831175233536000, 478393644376098669828789588329496576000, 477253356572835275796069049633760870400, 476067429161009564001204532161341030400, 474836417777658039363080314001296588800, 473560885051652671697446266888483840000, 472241400362627976721814829786434304000, 470878539622352504211407579465678553600, 469472885077872897664383339048028579200, 468025025135758455231605486151027924300, 466535554206774087204657057703938465375]
def coef_1_0_1 : Array ℤ := #[-15446015014957912757802365460519321600, -16676659957644029570608618848009584640, -17873401522460432776158222507111874560, -19036707582572660569375037678775828480, -20167043320719395546605238952198144000, -21264871406330550661759964756025446400, -22330652167983832733340271189244067840, -23364843761236090563139694066608029120, -24367902331866603852410706042481265280, -25340282174570252234019581226131827470, -26282435887139224402493936149344378300]
def coef_1_0_2 : Array ℤ := #[-8430106029409485200874640941829324800, -8119613241718026438675055223368581120, -7815317360001739964570781060515758080, -7517157067440358035128267464955658240, -7225071646338139858422336713191587840, -6939000955392948975078227541126758400, -6658885407628255964010576196994703360, -6384665948981051109938228052352899840, -6116284037538458820251635159336222080, -5853681623415663466122987282690431640, -5596801129267584678936737586223452000]
def coef_1_0_3 : Array ℤ := #[1531906065535253903989753346260992000, 1495878168733642447592449407713280000, 1460309059201034722276345914379468800, 1425199917315748043362529558554214400, 1390551714965759610412429508453990400, 1356365220813635376967936659440640000, 1322641005488822886443919414690508800, 1289379446707702140621699189396566400, 1256580734321803334033997226901390400, 1224244875294613828494605664711368100, 1192371698607409122417634101370323750]
def coef_1_0_4 : Array ℤ := #[-122212015290200230448716427821056000, -120581799883334352250654078638489600, -118933333709080411234508954664960000, -117268507462868690413053676172083200, -115589145006978570312731683887513600, -113897004929138541990095181987840000, -112193782077926259058056460325683200, -110481109075024974668434159844755200, -108760557804401691242302893005088000, -107033640878481017642870836262191200, -105301813081397086331505993024360000]
def coef_1_0_5 : Array ℤ := #[2282808547415036188023217717248000, 2396813248312776223515889945804800, 2502921016338568722921663391334400, 2601433669501076439560779254988800, 2692644512267079805213603528704000, 2776838514147482408602700746752000, 2854292485996625307913003034419200, 2925275254016730361597071733075200, 2990047831460521492683811926009600, 3048863588026278917681968494112800, 3101968416940764435941611775040000]
def coef_1_0_6 : Array ℤ := #[434407033113685296283314133401600, 412945872764682742180071918796800, 392278508973404792465119154012160, 372380959395903888833000012513280, 353229830300388757911515336540160, 334802305788264528456328327987200, 317076137113551398807989023866880, 300029632102515478987696065822720, 283641644675259937244245084093440, 267891564470939205121409619749760, 252759306578173849530433307808000]
def coef_1_0_7 : Array ℤ := #[-36895093578387391033569705984000, -35644727157792436548739541237760, -34431923140449623144576518717440, -33255707559781480838965462302720, -32115126888150264294636068536320, -31009247752252477511581979443200, -29937156648233690435453589381120, -28897959656669746244494645025280, -27890782157557410581487187088640, -26914768545454378289743620009600, -25969081944905338356299168910000]
def coef_1_0_8 : Array ℤ := #[872152889859524196555345100800, 847458436046974537662096998400, 823374160226917769266436505600, 799888095991560067534238515200, 776988403470774609376538787840, 754663372093506649359237120000, 732901423145978676324601036800, 711691112132471963825901388800, 691021130944428589789536675840, 670880309843579867828809689600, 651257619264763477605999360000]
def coef_1_0_9 : Array ℤ := #[5622672303975939056861184000, 5401781606319741451055923200, 5189108568546586910942822400, 4984367039999833758341529600, 4787280028416109203947520000, 4597579439052417082589184000, 4415005819976507928900403200, 4239308113425341177660006400, 4070243413135731865414348800, 3907576727550671372834112000, 3751080748804336911163200000]
def coef_1_1_0 : Array ℤ := #[-143026919424969617719694266559417548800, -141299008747218288388334737731826483200, -139595077011499371469682858143241994240, -137914780285687521590296775435902648320, -136257781742770922047219138280187494400, -134623751465907971440334688095202816000, -133012366258578800556494532348739031040, -131423309459753901036601012568576193600, -129856270764000934069952135637827646720, -128310946046449681802302608838439094810, -126787037192534103068349783478424764350]
def coef_1_1_1 : Array ℤ := #[13539625508978641354816553720846745600, 13380536277468812562515337445575229440, 13222700679598293253411747245965967360, 13066108885540067475670726803448135680, 12910751523204860714069038317632225280, 12756619664603670952630371467143987200, 12603704812456268220176791284638146560, 12451998887041345273464922017903479040, 12301494213284040159325972837635315840, 12152183508076595864327670866348913480, 12004059867827972592003520238702199000]
def coef_1_1_2 : Array ℤ := #[-422084942803378110199274322001920000, -428033686467307143194326270476288000, -433583130002224846521649136350003200, -438744672674173901854099819148083200, -443529447565650896968519753450782720, -447948327429424700513654943509913600, -452011930425099201046485062638080000, -455730625740013662403191201484636800, -459114539096092242700737307840645440, -462173558144269988302633672112167380, -464917337748135966828350250624125250]
def coef_1_1_3 : Array ℤ := #[-71548413250668784273181695279104000, -68532274144152645937483565393510400, -65606257069241515507417254513868800, -62768151972625316937384976161177600, -60015794724257721440664568607539200, -57347066308998148578814497546240000, -54759892029850457255707252523827200, -52252240722702299302997898523872000, -49822123982466387216470578566393600, -47467595400522441355186197004036800, -45186749813356319782656576023490000]
def coef_1_1_4 : Array ℤ := #[10774071445490765265994342465536000, 10458233594002970391034291499827200, 10150074032254403764658399870976000, 9849445787330287574747364458496000, 9556203643808692498050911227084800, 9270204153429842961269988446208000, 8991305643558809512267956145152000, 8719368224473592419683925239264000, 8454253795510495121140935948076800, 8195826050098549383720809679451200, 7943950479714587813234303754210000]
def coef_1_1_5 : Array ℤ := #[-571730235526955771988769190707200, -559322453550148404133004134318080, -547077479009842915049501192355840, -534997586927903132466099121029120, -523084791903732694864785498439680, -511340859399663382807704010752000, -499767316691774038843262846238720, -488365463492361236685424598138880, -477136382250301790638076058240000, -466080948135558354458489088251520, -455199838714083151030907163456000]
def coef_1_1_6 : Array ℤ := #[1493313839035692925647952281600, 1790568808111637246300682977280, 2066913486584615767840936427520, 2323330956789813568582566543360, 2560766755181225872769931018240, 2780130072816069080036931993600, 2982294924992929565908895784960, 3168101290562460832147031600640, 3338356221432246516594763910400, 3493834922789559144931851360000, 3635281804567197451520388150000]
def coef_1_1_7 : Array ℤ := #[1014953671958220495743090688000, 972502769818070742899412172800, 931714253392992813073406361600, 892527735855280276927571558400, 854884832173721336155314585600, 818729100378402917461180416000, 784005984250330621593939148800, 750662757413152372622013465600, 718648468804118373850757836800, 687913889501286240494984352000, 658411460883886384794319200000]
def coef_1_1_8 : Array ℤ := #[-25566177758011400745123840000, -24561792203232381430136832000, -23594772182485319678951424000, -22663816574495888397828096000, -21767665901019556950835200000, -20905101140657802506403840000, -20074942570698551153221632000, -19276048636548111730635264000, -18507314848318512341061888000, -17767672704131408423457120000, -17056088639697572196732000000]
def coef_1_2_0 : Array ℤ := #[8430106029409485200874640941829324800, 8308033803236394525757568605665361920, 8187871683343777435911731371761991680, 8069595397333612139385664781132759040, 7953180928960760504360189127068221440, 7838604514706869346607810422551756800, 7725842640384793461713444366203822080, 7614872037776342774834837083000293120, 7505669681306033069520702213087208320, 7398212784753394866190665928688897400, 7292478798006268519756658574329310000]
def coef_1_2_1 : Array ℤ := #[-1531906065535253903989753346260992000, -1500718352142776255396719243768627200, -1470151460482966297129951934860492800, -1440192339848032986737338889954918400, -1410828239264502328409275175957299200, -1382046700556632277409112616997888000, -1353835551550467963796066867039948800, -1326182899416698466698949544794134400, -1299077124150453201896088614415912000, -1272506872186155767480330100856521300, -1246461050145535687332495931816046250]
def coef_1_2_2 : Array ℤ := #[122212015290200230448716427821056000, 119778162501909327891488954331955200, 117388651475076841103671184641228800, 115042735113189303964124776366080000, 112739677917930590253312987168768000, 110478755822990726153712618749952000, 108259256030162917283519846908723200, 106080476847701342915622914024313600, 103941727530911938509051162533817600, 101842328124948113668314155926173600, 99781609309783132967750760024780000]
def coef_1_2_3 : Array ℤ := #[-2282808547415036188023217717248000, -2302487879377716123365382134169600, -2319460754179321153843247657779200, -2333849647055773973978903740416000, -2345772904238878207790373037670400, -2355344856426117865832709967872000, -2362675929790979304198735691161600, -2367872754566062114520000875296000, -2371038271231666638518176158662400, -2372271834342917280403607740308000, -2371669314028804700764398745200000]
def coef_1_2_4 : Array ℤ := #[-434407033113685296283314133401600, -416510510596300599976284987064320, -399257909808035612341916789637120, -382628523098092814644681648373760, -366602237131893627755683003760640, -351159518038351873195000509235200, -336281396857190191696212137410560, -321949455282712459172920289034240, -308145811700386608964431170227200, -294853107512539574927139729248640, -282054493749419057814660276192000]
def coef_1_2_5 : Array ℤ := #[36895093578387391033569705984000, 35631594585867288585510668206080, 34408497859793543810550092267520, 33224610655756260466835073269760, 32078772126739451689875705692160, 30969852577813339898758609305600, 29896752734763608752531269672960, 28858403026514492357241036234240, 27853762881199364180049889854720, 26881820035729528954923951940800, 25941589858709214758516454930000]
def coef_1_2_6 : Array ℤ := #[-872152889859524196555345100800, -844618022916329262072987648000, -817890584877477584448572620800, -791948985805356109601439744000, -766772146432511568596686602240, -742339488091562119988232192000, -718630922786012720543917670400, -695626843401653798498306688000, -673308114058166181029920880640, -651656060600500656840500121600, -630652461229547994800122560000]
def coef_1_2_7 : Array ℤ := #[-5622672303975939056861184000, -5401781606319741451055923200, -5189108568546586910942822400, -4984367039999833758341529600, -4787280028416109203947520000, -4597579439052417082589184000, -4415005819976507928900403200, -4239308113425341177660006400, -4070243413135731865414348800, -3907576727550671372834112000, -3751080748804336911163200000]
def coef_1_3_0 : Array ℤ := #[422084942803378110199274322001920000, 409522645526349121252144931930112000, 397308827372680270611733321403596800, 385433682589164119397431437688832000, 373887671458981949259011683868344320, 362661513704697997641765590420889600, 351746182032455791977799737580646400, 341132895815284557103082158590595200, 330813114913407230983602894471013440, 320778533629428302554185440140430580, 311021074796269323718034246931522750]
def coef_1_3_1 : Array ℤ := #[71548413250668784273181695279104000, 69768014572052659289381655910809600, 68030417584553089351118827290624000, 66334601766139390020770240790528000, 64679570531821888425273934046822400, 63064350708945741976268818685952000, 61487992022062792236339908712038400, 59949566587284767967848319565228800, 58448168416018870417955123818156800, 56982912927984675711760127198169600, 55552936473409366620231748375230000]
def coef_1_3_2 : Array ℤ := #[-10774071445490765265994342465536000, -10471107644229214498131677911449600, -10176434026964152703205186207744000, -9889831354723306676074482499584000, -9611085914273597452313993596108800, -9339989389494106269890500153344000, -9076338735303339917292973353984000, -8819936054108734504360621313376000, -8570588474745882437899200613804800, -8328108033874565745391226798481600, -8092311559798327484335067685330000]
def coef_1_3_3 : Array ℤ := #[571730235526955771988769190707200, 556035145431494317880125685760000, 540743454893258714713268598865920, 525845619810296583942192664412160, 511332298049197568998383047147520, 497194345838047890808738735718400, 483422814205469395048215688642560, 470008945465677490406986001571840, 456944169749473556267667070510080, 444220101581069276388023259208320, 431828536500622916259241006656000]
def coef_1_3_4 : Array ℤ := #[-1493313839035692925647952281600, -1617022401087326796919666114560, -1730997429987484248583899709440, -1835713128471911766594127134720, -1931625228592236876095029248000, -2019171590396095532453270323200, -2098772785054499518877214597120, -2170832662701230791921515809280, -2235738905250395197335318155520, -2293863564459261389139596116800, -2345563585504170037122738930000]
def coef_1_3_5 : Array ℤ := #[-1014953671958220495743090688000, -974319053350491829588878950400, -935220689656972410987793612800, -897604347752931567632331571200, -861417550679132125087137792000, -826609527111648753846632448000, -793131162036467351938877030400, -760934948610051828611891020800, -729974941186925007885188505600, -700206709495197145525016544000, -671587293940887452747018400000]
def coef_1_3_6 : Array ℤ := #[25566177758011400745123840000, 24561792203232381430136832000, 23594772182485319678951424000, 22663816574495888397828096000, 21767665901019556950835200000, 20905101140657802506403840000, 20074942570698551153221632000, 19276048636548111730635264000, 18507314848318512341061888000, 17767672704131408423457120000, 17056088639697572196732000000]
def coef_1_4_0 : Array ℤ := #[-122212015290200230448716427821056000, -118974525120484303532323830025420800, -115821423331487758580039214641971200, -112750552074000012089746521666355200, -109759806369708434133840528054681600, -106847132922235073570718388174848000, -104010528950613591044661765513216000, -101248041044952775227675057651705600, -98557764044028412260823157075385600, -95937839934541119144801677955103200, -93386456771774019704235811586160000]
def coef_1_4_1 : Array ℤ := #[2282808547415036188023217717248000, 2208162510442656023214874322534400, 2135942714996539465693303878451200, 2066072782602581864988867035136000, 1998478616902555830257600063078400, 1933088341014937005672227180544000, 1869832236362903694779034512793600, 1808642682946424645530462246176000, 1749454101035187940718525223878400, 1692202894258995155134598822848800, 1636827394072147114560544261440000]
def coef_1_4_2 : Array ℤ := #[434407033113685296283314133401600, 420075148427918457772498055331840, 406198789583518131276429844807680, 392764170189299126051782514442240, 379757893654734617897262875934720, 367166943243274916075546522419200, 354978672337700248892915712983040, 343180794914643243121360988405760, 331761376225382775754687415516160, 320708823679981297364339745256320, 310011877931812361241793043616000]
def coef_1_4_3 : Array ℤ := #[-36895093578387391033569705984000, -35618462013942140622281795174400, -34384120912954337819153242521600, -33190744785504018670860160204800, -32037046717945848970167189504000, -30921777365032027936934535168000, -29843723963956329119142787276800, -28801709370015801129011520115200, -27794591113583283694464847852800, -26821260478080987209801641152000, -25880641598642915153732458950000]
def coef_1_4_4 : Array ℤ := #[872152889859524196555345100800, 841777609785683986483878297600, 812407009528037399630708736000, 784009875619152151668640972800, 756555889394248527816834416640, 730015604089617590617227264000, 704360422426046764763234304000, 679562574670835633170711987200, 655595097171903772270305085440, 632431811357421445852190553600, 610047303194332511994245760000]
def coef_1_4_5 : Array ℤ := #[5622672303975939056861184000, 5401781606319741451055923200, 5189108568546586910942822400, 4984367039999833758341529600, 4787280028416109203947520000, 4597579439052417082589184000, 4415005819976507928900403200, 4239308113425341177660006400, 4070243413135731865414348800, 3907576727550671372834112000, 3751080748804336911163200000]
def coef_1_5_0 : Array ℤ := #[10774071445490765265994342465536000, 10483981694455458605229064323072000, 10201366532934261653408411811840000, 9926044957600614900349555389235200, 9657839958476747126028639849676800, 9396578443261893815599009026048000, 9142091162718666825476597713920000, 8894212637114088465956055973036800, 8652781083711404784924721222444800, 8417638345308411022982010982094400, 8188629819817656541111833223170000]
def coef_1_5_1 : Array ℤ := #[-571730235526955771988769190707200, -552747837312840231627247237201920, -534376329509114369737036356648960, -516596880368461105301576723988480, -499391203292110918439892355645440, -482741542527236737747675545600000, -466630659179293637555506192711680, -451041817534828562208865173995520, -435958771690239560138478227973120, -421365752481924962702653054654080, -407247454713230266178337300864000]
def coef_1_5_2 : Array ℤ := #[1493313839035692925647952281600, 1443475994063016347538649251840, 1395290669716973942534528040960, 1348704268372203606159686369280, 1303664848069721277393964892160, 1260122075818164756826959052800, 1218027182006464297852113838080, 1177332915910365569120959710720, 1137993502275107831637516637440, 1099964598956462037974785545600, 1063203255602258822050832910000]
def coef_1_5_3 : Array ℤ := #[1014953671958220495743090688000, 976135336882912916278345728000, 938727125920952008902180864000, 902680959650582858337091584000, 867950269184542914018960998400, 834489953844894590232084480000, 802256339822604082283814912000, 771207139806951284601768576000, 741301413569731641919619174400, 712499529489108050555048736000, 684763126997888520699717600000]
def coef_1_5_4 : Array ℤ := #[-25566177758011400745123840000, -24561792203232381430136832000, -23594772182485319678951424000, -22663816574495888397828096000, -21767665901019556950835200000, -20905101140657802506403840000, -20074942570698551153221632000, -19276048636548111730635264000, -18507314848318512341061888000, -17767672704131408423457120000, -17056088639697572196732000000]
def coef_1_6_0 : Array ℤ := #[-434407033113685296283314133401600, -423639786259536315568711123599360, -413101148299852349268658319523840, -402787642165733504194281650257920, -392695792231692138494132433715200, -382822126743592883250180174643200, -373163180139823722933868052152320, -363715495268239181751776473006080, -354475625501410547402658557905920, -345440136752709150149291509488000, -336605609395737167240419647840000]
def coef_1_6_1 : Array ℤ := #[36895093578387391033569705984000, 35605329442016992659052922142720, 34358792299932005170385969479680, 33154109949024755451040723107840, 31989950661769456135510519971840, 30865022113908541626109757030400, 29778070335811851535288142192640, 28727878687173672559806096668160, 27713266854709169124732061082880, 26733089872508753054376687643200, 25786237164706439541947180970000]
def coef_1_6_2 : Array ℤ := #[-872152889859524196555345100800, -838937196655038710894768947200, -806923434178597214812844851200, -776070765432948193735842201600, -746339632355985487036982231040, -717691720087673061246222336000, -690089922066080808982550937600, -663498305940017467843117286400, -637882080285641363510689290240, -613207562114342234863880985600, -589442145159117029188368960000]
def coef_1_6_3 : Array ℤ := #[-5622672303975939056861184000, -5401781606319741451055923200, -5189108568546586910942822400, -4984367039999833758341529600, -4787280028416109203947520000, -4597579439052417082589184000, -4415005819976507928900403200, -4239308113425341177660006400, -4070243413135731865414348800, -3907576727550671372834112000, -3751080748804336911163200000]
def coef_1_7_0 : Array ℤ := #[-1493313839035692925647952281600, -1269929587038705898157632389120, -1059793205773084849692821422080, -862304376490689087279244247040, -676885613613679076666737950720, -502981529082276753157998182400, -340058115848823902833593507840, -187602050189865163745363304960, -45120012506384419501359356160, 87861973718838908562580353600, 211799185138536193695329910000]
def coef_1_7_1 : Array ℤ := #[-1014953671958220495743090688000, -977951620415334002967812505600, -942233562184931606816568115200, -907757571548234149041851596800, -874482987689953702950784204800, -842370380578140426617536512000, -811381517608740812628752793600, -781479331003850740591646131200, -752627885952538275954049843200, -724792349483018955585080928000, -697938960054889588652416800000]
def coef_1_7_2 : Array ℤ := #[25566177758011400745123840000, 24561792203232381430136832000, 23594772182485319678951424000, 22663816574495888397828096000, 21767665901019556950835200000, 20905101140657802506403840000, 20074942570698551153221632000, 19276048636548111730635264000, 18507314848318512341061888000, 17767672704131408423457120000, 17056088639697572196732000000]
def coef_1_8_0 : Array ℤ := #[872152889859524196555345100800, 836096783524393435305659596800, 801439858829157029994980966400, 768131655246744235803043430400, 736123375317722446257130045440, 705367836085728531875217408000, 675819421706114853201867571200, 647434037209199302515522585600, 620169063399378954751073495040, 593983312871263023875571417600, 568836987123901546382492160000]
def coef_1_8_1 : Array ℤ := #[5622672303975939056861184000, 5401781606319741451055923200, 5189108568546586910942822400, 4984367039999833758341529600, 4787280028416109203947520000, 4597579439052417082589184000, 4415005819976507928900403200, 4239308113425341177660006400, 4070243413135731865414348800, 3907576727550671372834112000, 3751080748804336911163200000]
def coef_1_9_0 : Array ℤ := #[-25566177758011400745123840000, -24561792203232381430136832000, -23594772182485319678951424000, -22663816574495888397828096000, -21767665901019556950835200000, -20905101140657802506403840000, -20074942570698551153221632000, -19276048636548111730635264000, -18507314848318512341061888000, -17767672704131408423457120000, -17056088639697572196732000000]
def coef_2_0_0 : Array ℤ := #[-324655031690410424224185457198497792000, -314788692040447709548461326409400320000, -305007109469669209549863391840331366400, -295311523185280975891109957345614233600, -285703147606472912086368268530430771200, -276183170730659911999492125704254464000, -266752752465434303559616817237299353600, -257413022926351188509678078226342729600, -248165080700706103171263968138328331200, -239009991077504294799378619630281743700, -229948784243862895026755045236359318375]
def coef_2_0_1 : Array ℤ := #[63790452205005852480945950549449113600, 62062541527254523149586421721858048000, 60346213359559486895911394738889031680, 58641847595176579780611880758928343040, 56949822726920964351193810170178437120, 55270515624746237117484535083857817600, 53604301312111995112881263584702371840, 51951552741247609922597638113146495040, 50312640567423271124066607750997667520, 48687932922342604953967868024917305450, 47077795186774338048726654077630268375]
def coef_2_0_2 : Array ℤ := #[-10984865769194063277845597331338035200, -10803583992296563512081523001712967680, -10621848495351086865311678920466104320, -10439736873839551177336422635494440960, -10257326168442761080380025914835599360, -10074692845857226957643944156166553600, -9891912779693605922866468872125644800, -9709061231471270089470760592911411200, -9526212831723329036621142225839888640, -9343441561226243749803188537149720080, -9160820732367969006129040177970116500]
def coef_2_0_3 : Array ℤ := #[976995504169316007094513834131456000, 971211448070953806364478508367872000, 965037377835079826498576040591360000, 958486835789919516806769730859827200, 951573187765416511954838525661020160, 944309622139776509843886566951116800, 936709148941993480169875794203750400, 928784599011085263839345424177907200, 920548623212706217561805134492269120, 912013691713744527152663506446643740, 903192093315451315244359744923705750]
def coef_2_0_4 : Array ℤ := #[-25331801019765723087767366270976000, -26642633083540859832534301881139200, -27884183894820407895777222642892800, -29058212324567082335132295836467200, -30166455300602286496479738318028800, -31210627607935797089608184107008000, -32192421704501961653160605101670400, -33113507552048580573453891723532800, -33975532461921273872420119261804800, -34780120955483025081753432526633200, -35528874638905744668876330211185000]
def coef_2_0_5 : Array ℤ := #[-4245631449037864538985562374144000, -4024273147731975030210507571200000, -3809682766233223057423194705100800, -3601726340262500472803699982336000, -3400270776136587875790894229094400, -3205183907565671356664714059776000, -3016334549660436805371683709542400, -2833592550211755604974085596576000, -2656828838305955687376643312089600, -2485915470338583533412926411902800, -2320725673489409440261677334665000]
def coef_2_0_6 : Array ℤ := #[503068634320320534136041662054400, 487777817216742616282977250836480, 472828455416135881605426645565440, 458216668426726783393538475294720, 443938469676290946081727331696640, 429989775128340569695345508352000, 416366411580032169844812669419520, 403064124648762220464712159457280, 390078586454413560738449476239360, 377405403004202700811965598437120, 365040121287057865300179727056000]
def coef_2_0_7 : Array ℤ := #[-19194203708711541979608829132800, -18804421186464192122210620538880, -18417480989978995822441078456320, -18033632656553694925545233448960, -17653108157993476281027369369600, -17276122637665281455579961753600, -16902875125027722437200373391360, -16533549228081900967146076055040, -16168313804189036185451520495360, -15807323609700866797547585642400, -15450719928848339710771474740000]
def coef_2_0_8 : Array ℤ := #[-71400391049348149593872793600, -61614025119337559273924198400, -52416828451047722946291302400, -43781513983034459344286515200, -35681855098767968923476295680, -28092650775825215858245632000, -20989691659107607462200115200, -14349727041890476403117260800, -8150432738441575013395246080, -2370379831897733818071235200, 3010995718939080382189680000]
def coef_2_0_9 : Array ℤ := #[15594425030993669900992512000, 14981786904776061440596377600, 14391940375515953294947123200, 13824091807247861078084812800, 13277472964717833077391360000, 12751340289855109794496512000, 12244974195337529541061017600, 11757678374986726454147635200, 11288779130727122103238118400, 10837624715841039898145616000, 10403584694250954553947600000]
def coef_2_1_0 : Array ℤ := #[-79236467219963765238748316009968435200, -78987834352431158979471678289918033920, -78734239266979902122920540325176934400, -78475743934130091079835906557339238400, -78212412531745158796912188616192819200, -77944311436119261051047326425614131200, -77671509213281316644917401768991549440, -77394076610494995799870353317592111360, -77112086547933768961181420840154456000, -76825614110509967018161095032285461140, -76534736539836663735421859813884571325]
def coef_2_1_1 : Array ℤ := #[2554759739784578076970956389508710400, 2630461517875393061920141111103324160, 2703691659798276644420483092725104640, 2774475909049854720271229669246238720, 2842839938433360427823350802220318720, 2908809354605360988776071963008614400, 2972409702414006128083107543821721600, 3033666469030147081763346982775289600, 3092605087872790669537168839149546880, 3149250942330466199102341791829240920, 3203629369280193956533391326239373500]
def coef_2_1_2 : Array ℤ := #[554910561365937896895239512129536000, 533922241133167652199061568618496000, 513362964599404937877348389014732800, 493227622320787070754214869703065600, 473511133700054356721954877501603840, 454208446692105338227140857965363200, 435314537531861842698717176026214400, 416824410483844239109253993955964800, 398733097612855545666629959530372480, 381035658575171920095985996299600360, 363727180429636577794641925373099250]
def coef_2_1_3 : Array ℤ := #[-96880214270434507360949061550080000, -94557037013743499094068822016000000, -92269795389160963370963104589414400, -90018329717747003675219326166630400, -87802469865618145876698126247526400, -85622035619068345284454839767040000, -83476837053888358156881856424755200, -81366674898863636985716029184313600, -79291340893434039229386735785740800, -77250618139501729499028516633114000, -75244281447376703057081284523925000]
def coef_2_1_4 : Array ℤ := #[6528439996452900727008780091392000, 6427523421157873307275090722816000, 6326497524296486243790031631155200, 6225439728415682007154071856742400, 6124424078037886151632257377894400, 6023521333788662684936344596480000, 5922799064777717410090479589785600, 5822321739245161390640498486169600, 5722150813485508306912373937043200, 5622344819062414150701389086782000, 5522959448327676124587957764625000]
def coef_2_1_5 : Array ℤ := #[-68661601206635237852727528652800, -73188290392732830976466107760640, -77399485018219061292191019171840, -81308313765999621816549554257920, -84927480801671968476635080949760, -88269276805699427175687841382400, -91345589789111320017636911185920, -94167915694922878848864266158080, -96747368787520926696915487073280, -99094691832309574668539734250880, -101220266067954650750236927824000]
def coef_2_1_6 : Array ℤ := #[-17700889869675849053960876851200, -16927079174840399651219429130240, -16182504826932503688367791144960, -15466188301495833635191447879680, -14777180066484519210933068759040, -14114558839718204215772523724800, -13477430861620380434772346798080, -12864929183053642706173806712320, -12276212968062582032446211589120, -11710466811332409572405884324800, -11166900070169070452389390380000]
def coef_2_1_7 : Array ℤ := #[943553280908872346149217894400, 909980602932522640280754585600, 877544206809955291169921433600, 846207915923420172230905036800, 815936617822247972765926686720, 786696236235954783410208768000, 758453703698154648959270092800, 731176934772812168223957427200, 704834799874273481820147256320, 679397099672433054161897020800, 654834540074324931200159280000]
def coef_2_1_8 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]
def coef_2_2_0 : Array ℤ := #[10984865769194063277845597331338035200, 10844285040352603544136453025620295680, 10705286181471035344661739308863979520, 10567852141436839807528195792290447360, 10431966226082810609214613722350223360, 10297612089655270149619090944847872000, 10164773726420530840945117825420984320, 10033435462408844024149879550451886080, 9903581947295036614423337525361262080, 9775198146414995365259168397518905440, 9648269332917120555880089406515754500]
def coef_2_2_1 : Array ℤ := #[-976995504169316007094513834131456000, -964376019305041699295522757122457600, -951867295242595571825800535605248000, -939468506261103444295719354551500800, -927178843415076612688897464704040960, -914997513993028488961383780253900800, -902923740987783582421275964839014400, -890956762578356064551070373139385600, -879095831623272722298412961128278720, -867340215165212877891481886484344340, -855689193946835827080423091220085750]
def coef_2_2_2 : Array ℤ := #[25331801019765723087767366270976000, 25622944178878340977002694469222400, 25891197202917662798126965063680000, 26137291570281993513369900102451200, 26361941596836434406324209280614400, 26565844756996288787449060601856000, 26749682000156230013906297192448000, 26914118062499521806312507750220800, 27059801774222775646290291983712000, 27187366362212836156563979461068400, 27297429748213406592547092000645000]
def coef_2_2_3 : Array ℤ := #[4245631449037864538985562374144000, 4077872857312627133834454682828800, 3915306639037541305407576106598400, 3757798070137256800384230359040000, 3605215369784907145130269094707200, 3457429648501862547718639239168000, 3314314856883915104034610226995200, 3175747734953765152581962181984000, 3041607762139414241311379894707200, 2911777107877816051658600969571600, 2786140582842891556234952504505000]
def coef_2_2_4 : Array ℤ := #[-503068634320320534136041662054400, -487916482073224502054644560691200, -473167694408939263695708990996480, -458813055012997973555390384701440, -444843514517813161310234251100160, -431250188719007628001352259993600, -418024356774482115269737491824640, -405157459387536847929172443586560, -392641096975344199801253614233600, -380467027824048964692814408750080, -368627166231751104422783719824000]
def coef_2_2_5 : Array ℤ := #[19194203708711541979608829132800, 18711081696989462915905675591680, 18237705673189079789195514347520, 17773970806273037017708819906560, 17319769440960338781322818355200, 16874991325314704489397770649600, 16439523829878269159220082728960, 16013252158538476594694033917440, 15596059551315805348322326882560, 15187827479259544049927901650400, 14788435831638206105018421540000]
def coef_2_2_6 : Array ℤ := #[71400391049348149593872793600, 63942373450870740413212262400, 56911834257757614312416870400, 50289375024962083663065907200, 44056342870604883779313991680, 38194806143420398736474112000, 32687530732158950525010739200, 27517957005749287061853388800, 22670177372976096410418478080, 18128914450392791827242115200, 13879499827169194997098320000]
def coef_2_2_7 : Array ℤ := #[-15594425030993669900992512000, -14981786904776061440596377600, -14391940375515953294947123200, -13824091807247861078084812800, -13277472964717833077391360000, -12751340289855109794496512000, -12244974195337529541061017600, -11757678374986726454147635200, -11288779130727122103238118400, -10837624715841039898145616000, -10403584694250954553947600000]
def coef_2_3_0 : Array ℤ := #[-554910561365937896895239512129536000, -545597853308213567072287155919257600, -536421316555143013259109306728448000, -527379328629434433669953726133043200, -518470283902760189575131746044477440, -509692593425967139883673513288499200, -501044684759006085909133564729651200, -492525001800706954797933693101769600, -484132004618522985456242859972449280, -475864169278363732463072330358045360, -467719987674633181807230842442261750]
def coef_2_3_1 : Array ℤ := #[96880214270434507360949061550080000, 94773088536980993590435305121382400, 92709534529814965227395005965926400, 90688668439664346992447508578304000, 88709624224876239339293460607795200, 86771553265968234064990718717952000, 84873624026112854759929877810380800, 83015021717493055441735616794771200, 81194947973465404463503143175987200, 79412620526466394690037141562171600, 77667272891596249793991254200005000]
def coef_2_3_2 : Array ℤ := #[-6528439996452900727008780091392000, -6386797761803465310748530022809600, -6247947390571736928524216932761600, -6111840500889540325026693120000000, -5978429409256237830052183316889600, -5847667122960112067861605060608000, -5719507332547159610745854522572800, -5593904404337398309440311094336000, -5470813372988774538208688386233600, -5350189934108741512897417269394800, -5231990436913566092549733215265000]
def coef_2_3_3 : Array ℤ := #[68661601206635237852727528652800, 69762317417596858951920349347840, 70742772542611551185675904614400, 71608548356101884648755508019200, 72365030458651970621350021693440, 73017413899848008806869113241600, 73570708674139601676001775616000, 74029745091482515617032856268800, 74399179024543473651617950141440, 74683497034264850730441764979840, 74887021375601929222290365232000]
def coef_2_3_4 : Array ℤ := #[17700889869675849053960876851200, 17007286092389980894295501045760, 16338750214903029780983096279040, 15694448763642174350120473067520, 15073573449073607406890338222080, 14475340493708622183152669491200, 13898989974854554616827027537920, 13343785181906630782659760212480, 12809011987974484491357285849600, 12293978235635133782892177912000, 11798013136602522360696858000000]
def coef_2_3_5 : Array ℤ := #[-943553280908872346149217894400, -909468538133410545830933299200, -876555637267224997718183116800, -844776666779143838616885657600, -814094848555821846841912197120, -784474507601605436917432320000, -755881042411240036241397350400, -728280896005852813555098854400, -701641527622545594457554693120, -675931385047848901182758332800, -651119877585217723773570480000]
def coef_2_3_6 : Array ℤ := #[9971752727017730844131328000, 9580005298456319989540454400, 9202831806969366384004300800, 8839724767248027319743283200, 8490192936301723873443840000, 8153760850802692711907328000, 7829968375361021612160614400, 7518370261561385276487628800, 7218535717591390237823769600, 6930047988290368525311504000, 6652503945446617642784400000]
def coef_2_4_0 : Array ℤ := #[-25331801019765723087767366270976000, -24603255274215822121471087057305600, -23895502873467334614460193675673600, -23207975153930311034488140437913600, -22540117918943272854283297003929600, -21891391106644665797224784744448000, -21261268464275399404160928400588800, -20649237228834003629913369043238400, -20054797814004770921434016628614400, -19477463503278221716520775378466800, -18916760149182326542002031605465000]
def coef_2_4_1 : Array ℤ := #[-4245631449037864538985562374144000, -4131472566893279237458401794457600, -4020245655983806618755941164646400, -3911879286060362405542807732224000, -3806303648685520811028196766515200, -3703450524239584632109136486400000, -3603253249470218111256969420595200, -3505646685581154929415079533600000, -3410567186855347248590337694963200, -3317952569807785295128313987816400, -3227742082863090184887261711945000]
def coef_2_4_2 : Array ℤ := #[503068634320320534136041662054400, 488055146929706387826311870545920, 473471122238388422994849221836800, 459304894999797854996987589427200, 445545095851966093447822961541120, 432180644540661403442142629068800, 419200743271584821970565700812800, 406594870190160366764173494988800, 394352772987428166011177243013120, 382464462630525286876181502232320, 370920207216217638750517025136000]
def coef_2_4_3 : Array ℤ := #[-19194203708711541979608829132800, -18617742207514733709600730644480, -18057559171470911033868571115520, -17513228956987965218727143669760, -16984335973269042923131109376000, -16470474477714061734693902745600, -15971248374505414319010000936960, -15486271016358515960466517962240, -15015165009416839445900083004160, -14557562021270124299470618634400, -14113102592073542595427598940000]
def coef_2_4_4 : Array ℤ := #[-71400391049348149593872793600, -66270721782403921552500326400, -61406840064467505678542438400, -56797236066889707981845299200, -52430830642441798635151687680, -48296961511015581614702592000, -44385369805210293587821363200, -40686186969608097720589516800, -37189922007510617807441710080, -33887449068887849836412995200, -30769995373277470376386320000]
def coef_2_4_5 : Array ℤ := #[15594425030993669900992512000, 14981786904776061440596377600, 14391940375515953294947123200, 13824091807247861078084812800, 13277472964717833077391360000, 12751340289855109794496512000, 12244974195337529541061017600, 11757678374986726454147635200, 11288779130727122103238118400, 10837624715841039898145616000, 10403584694250954553947600000]
def coef_2_5_0 : Array ℤ := #[6528439996452900727008780091392000, 6346072102449057314221969322803200, 6168654623965400559550857845145600, 5996058870101598382669211212185600, 5828159287689651478143119956377600, 5664833392138415410635618103296000, 5505961699540785260127816113356800, 5351427660030256555743259109606400, 5201117592373296362821623223161600, 5054920619783703089058304902471600, 4912728606944901827836188742305000]
def coef_2_5_1 : Array ℤ := #[-68661601206635237852727528652800, -66336344442460886927374590935040, -64088769962798119230303255920640, -61916355089580989624897104773120, -59816654818688150271314739855360, -57787299641980910836064511590400, -55825993420796694331295239864320, -53930511310092659543752092794880, -52098697732428392191895406228480, -50328464400971832669156654698880, -48617788390708952468272128624000]
def coef_2_5_2 : Array ℤ := #[-17700889869675849053960876851200, -17087493009939562137371572961280, -16494415121618681938309357240320, -15921020258565907532350236917760, -15366690934938063846386612305920, -14830827644606931590053788057600, -14312848390974932410645336719360, -13812188227052717779945280202240, -13328298805654087931413665607680, -12860647939562262585913427803200, -12408719171520328165840813020000]
def coef_2_5_3 : Array ℤ := #[943553280908872346149217894400, 908956473334298451381112012800, 875567067724494704266444800000, 843345417634867505002866278400, 812253079289395720917897707520, 782252778967256090424655872000, 753308381124325423523524608000, 725384857238893458886240281600, 698448255370817707094962129920, 672465670423264748203619644800, 647405215096110516346981680000]
def coef_2_5_4 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]
def coef_2_6_0 : Array ℤ := #[-503068634320320534136041662054400, -488193811786188273597979180400640, -473738738904483359502847338086400, -459692261267097304747929187123200, -446043497761901528467012394680320, -432781834635414810498927860121600, -419896919659558680244687122432000, -407378656401533871980320823500800, -395217198595825053770568392939520, -383402944617317056425972282071040, -371926532054483716709378474352000]
def coef_2_6_1 : Array ℤ := #[19194203708711541979608829132800, 18524402718040004503295785697280, 17877041484824489556460248760320, 17251407108698479528600204738560, 16646807754919588706452242432000, 16062572094863353191468358041600, 15498048758909157916570128015360, 14952605801542019064463528189440, 14425630178492138478184788860160, 13916527235732607546175736594400, 13424720210154349181999006940000]
def coef_2_6_2 : Array ℤ := #[71400391049348149593872793600, 68599070113937102691788390400, 65901845871177397044668006400, 63305097108817332300624691200, 60805318414278713490989383680, 58399116878610764492931072000, 56083208878261636650631987200, 53854416933466908379325644800, 51709666642045139204464942080, 49645983687382907845583875200, 47660490919385745755674320000]
def coef_2_6_3 : Array ℤ := #[-15594425030993669900992512000, -14981786904776061440596377600, -14391940375515953294947123200, -13824091807247861078084812800, -13277472964717833077391360000, -12751340289855109794496512000, -12244974195337529541061017600, -11757678374986726454147635200, -11288779130727122103238118400, -10837624715841039898145616000, -10403584694250954553947600000]
def coef_2_7_0 : Array ℤ := #[17700889869675849053960876851200, 17167699927489143380447644876800, 16649499547079460160346574028800, 16145902786267033181880739430400, 15656532524077888529421891010560, 15181020292413132436475879424000, 14719006109981513816227274342400, 14270138318491903698030366681600, 13834073421101392352615350863360, 13410475923113795981469633998400, 12999018174922487867821255440000]
def coef_2_7_1 : Array ℤ := #[-943553280908872346149217894400, -908444408535186356931290726400, -874578498181764410814706483200, -841914168490591171388846899200, -810411310022969594993883217920, -780031050332906743931879424000, -750735719837410810805651865600, -722488818471934104217381708800, -695254983119089819732369566720, -668999955798680595224480956800, -643690552607003308920392880000]
def coef_2_7_2 : Array ℤ := #[9971752727017730844131328000, 9580005298456319989540454400, 9202831806969366384004300800, 8839724767248027319743283200, 8490192936301723873443840000, 8153760850802692711907328000, 7829968375361021612160614400, 7518370261561385276487628800, 7218535717591390237823769600, 6930047988290368525311504000, 6652503945446617642784400000]
def coef_2_8_0 : Array ℤ := #[-71400391049348149593872793600, -70927418445470283831076454400, -70396851677887288410793574400, -69812958150744956619404083200, -69179806186115628346827079680, -68501272246205947371159552000, -67781047951312979713442611200, -67022646897325719038061772800, -66229411276579660601488174080, -65404518305877965854754755200, -64550986465494021134962320000]
def coef_2_8_1 : Array ℤ := #[15594425030993669900992512000, 14981786904776061440596377600, 14391940375515953294947123200, 13824091807247861078084812800, 13277472964717833077391360000, 12751340289855109794496512000, 12244974195337529541061017600, 11757678374986726454147635200, 11288779130727122103238118400, 10837624715841039898145616000, 10403584694250954553947600000]
def coef_2_9_0 : Array ℤ := #[-9971752727017730844131328000, -9580005298456319989540454400, -9202831806969366384004300800, -8839724767248027319743283200, -8490192936301723873443840000, -8153760850802692711907328000, -7829968375361021612160614400, -7518370261561385276487628800, -7218535717591390237823769600, -6930047988290368525311504000, -6652503945446617642784400000]

def coef0 : ℕ → ℕ → Array ℤ
  | 0, 0 => coef_0_0_0
  | 0, 1 => coef_0_0_1
  | 0, 2 => coef_0_0_2
  | 0, 3 => coef_0_0_3
  | 0, 4 => coef_0_0_4
  | 0, 5 => coef_0_0_5
  | 0, 6 => coef_0_0_6
  | 0, 7 => coef_0_0_7
  | 0, 8 => coef_0_0_8
  | 0, 9 => coef_0_0_9
  | 1, 0 => coef_0_1_0
  | 1, 1 => coef_0_1_1
  | 1, 2 => coef_0_1_2
  | 1, 3 => coef_0_1_3
  | 1, 4 => coef_0_1_4
  | 1, 5 => coef_0_1_5
  | 1, 6 => coef_0_1_6
  | 1, 7 => coef_0_1_7
  | 1, 8 => coef_0_1_8
  | 2, 0 => coef_0_2_0
  | 2, 1 => coef_0_2_1
  | 2, 2 => coef_0_2_2
  | 2, 3 => coef_0_2_3
  | 2, 4 => coef_0_2_4
  | 2, 5 => coef_0_2_5
  | 2, 6 => coef_0_2_6
  | 2, 7 => coef_0_2_7
  | 3, 0 => coef_0_3_0
  | 3, 1 => coef_0_3_1
  | 3, 2 => coef_0_3_2
  | 3, 3 => coef_0_3_3
  | 3, 4 => coef_0_3_4
  | 3, 5 => coef_0_3_5
  | 3, 6 => coef_0_3_6
  | 4, 0 => coef_0_4_0
  | 4, 1 => coef_0_4_1
  | 4, 2 => coef_0_4_2
  | 4, 3 => coef_0_4_3
  | 4, 4 => coef_0_4_4
  | 4, 5 => coef_0_4_5
  | 5, 0 => coef_0_5_0
  | 5, 1 => coef_0_5_1
  | 5, 2 => coef_0_5_2
  | 5, 3 => coef_0_5_3
  | 5, 4 => coef_0_5_4
  | 6, 0 => coef_0_6_0
  | 6, 1 => coef_0_6_1
  | 6, 2 => coef_0_6_2
  | 6, 3 => coef_0_6_3
  | 7, 0 => coef_0_7_0
  | 7, 1 => coef_0_7_1
  | 7, 2 => coef_0_7_2
  | 8, 0 => coef_0_8_0
  | 8, 1 => coef_0_8_1
  | 9, 0 => coef_0_9_0
  | _, _ => #[]

def coef1 : ℕ → ℕ → Array ℤ
  | 0, 0 => coef_1_0_0
  | 0, 1 => coef_1_0_1
  | 0, 2 => coef_1_0_2
  | 0, 3 => coef_1_0_3
  | 0, 4 => coef_1_0_4
  | 0, 5 => coef_1_0_5
  | 0, 6 => coef_1_0_6
  | 0, 7 => coef_1_0_7
  | 0, 8 => coef_1_0_8
  | 0, 9 => coef_1_0_9
  | 1, 0 => coef_1_1_0
  | 1, 1 => coef_1_1_1
  | 1, 2 => coef_1_1_2
  | 1, 3 => coef_1_1_3
  | 1, 4 => coef_1_1_4
  | 1, 5 => coef_1_1_5
  | 1, 6 => coef_1_1_6
  | 1, 7 => coef_1_1_7
  | 1, 8 => coef_1_1_8
  | 2, 0 => coef_1_2_0
  | 2, 1 => coef_1_2_1
  | 2, 2 => coef_1_2_2
  | 2, 3 => coef_1_2_3
  | 2, 4 => coef_1_2_4
  | 2, 5 => coef_1_2_5
  | 2, 6 => coef_1_2_6
  | 2, 7 => coef_1_2_7
  | 3, 0 => coef_1_3_0
  | 3, 1 => coef_1_3_1
  | 3, 2 => coef_1_3_2
  | 3, 3 => coef_1_3_3
  | 3, 4 => coef_1_3_4
  | 3, 5 => coef_1_3_5
  | 3, 6 => coef_1_3_6
  | 4, 0 => coef_1_4_0
  | 4, 1 => coef_1_4_1
  | 4, 2 => coef_1_4_2
  | 4, 3 => coef_1_4_3
  | 4, 4 => coef_1_4_4
  | 4, 5 => coef_1_4_5
  | 5, 0 => coef_1_5_0
  | 5, 1 => coef_1_5_1
  | 5, 2 => coef_1_5_2
  | 5, 3 => coef_1_5_3
  | 5, 4 => coef_1_5_4
  | 6, 0 => coef_1_6_0
  | 6, 1 => coef_1_6_1
  | 6, 2 => coef_1_6_2
  | 6, 3 => coef_1_6_3
  | 7, 0 => coef_1_7_0
  | 7, 1 => coef_1_7_1
  | 7, 2 => coef_1_7_2
  | 8, 0 => coef_1_8_0
  | 8, 1 => coef_1_8_1
  | 9, 0 => coef_1_9_0
  | _, _ => #[]

def coef2 : ℕ → ℕ → Array ℤ
  | 0, 0 => coef_2_0_0
  | 0, 1 => coef_2_0_1
  | 0, 2 => coef_2_0_2
  | 0, 3 => coef_2_0_3
  | 0, 4 => coef_2_0_4
  | 0, 5 => coef_2_0_5
  | 0, 6 => coef_2_0_6
  | 0, 7 => coef_2_0_7
  | 0, 8 => coef_2_0_8
  | 0, 9 => coef_2_0_9
  | 1, 0 => coef_2_1_0
  | 1, 1 => coef_2_1_1
  | 1, 2 => coef_2_1_2
  | 1, 3 => coef_2_1_3
  | 1, 4 => coef_2_1_4
  | 1, 5 => coef_2_1_5
  | 1, 6 => coef_2_1_6
  | 1, 7 => coef_2_1_7
  | 1, 8 => coef_2_1_8
  | 2, 0 => coef_2_2_0
  | 2, 1 => coef_2_2_1
  | 2, 2 => coef_2_2_2
  | 2, 3 => coef_2_2_3
  | 2, 4 => coef_2_2_4
  | 2, 5 => coef_2_2_5
  | 2, 6 => coef_2_2_6
  | 2, 7 => coef_2_2_7
  | 3, 0 => coef_2_3_0
  | 3, 1 => coef_2_3_1
  | 3, 2 => coef_2_3_2
  | 3, 3 => coef_2_3_3
  | 3, 4 => coef_2_3_4
  | 3, 5 => coef_2_3_5
  | 3, 6 => coef_2_3_6
  | 4, 0 => coef_2_4_0
  | 4, 1 => coef_2_4_1
  | 4, 2 => coef_2_4_2
  | 4, 3 => coef_2_4_3
  | 4, 4 => coef_2_4_4
  | 4, 5 => coef_2_4_5
  | 5, 0 => coef_2_5_0
  | 5, 1 => coef_2_5_1
  | 5, 2 => coef_2_5_2
  | 5, 3 => coef_2_5_3
  | 5, 4 => coef_2_5_4
  | 6, 0 => coef_2_6_0
  | 6, 1 => coef_2_6_1
  | 6, 2 => coef_2_6_2
  | 6, 3 => coef_2_6_3
  | 7, 0 => coef_2_7_0
  | 7, 1 => coef_2_7_1
  | 7, 2 => coef_2_7_2
  | 8, 0 => coef_2_8_0
  | 8, 1 => coef_2_8_1
  | 9, 0 => coef_2_9_0
  | _, _ => #[]

def indexedCoef (g h l t : ℕ) : ℤ :=
  ((match g with | 0 => coef0 h l | 1 => coef1 h l | _ => coef2 h l)[t]?).getD 0

def coefValue (g t i j : ℕ) : ℤ :=
  ∑ h ∈ range 10, ∑ l ∈ range (10-h),
    indexedCoef g h l t * (i.choose h : ℤ) * (j.choose l : ℤ)

end A402155Cert

namespace A402155Cert
open Finset

def auxData : ℕ → ℕ → ℕ → List ℤ
  | 0, 0, 0 => [804142775880197790607889288373731328000, -1779840402546783201026331854959017984000, -36019545760202073630522868676689920000, -3582704224960716943653551367782400000000, 14992956252740891238124089222006571008000, 12923539235989880154889045487420178432000, -2229532881152270396051770629087559680000, -1693423437712835209409919447579230208000, -17417627803655320516685352865055637504000, -8839119528149350907252717031260160000000]
  | 0, 0, 1 => [-4358005697098007088131157380548263936000, 5478889471455269241654863087278227456000, 41254195333126110426588530734962573312000, -51200800391295318155463433565031628800000, -276329061614916241310245273199418802176000, -70133281098379849753345057883940716544000, -112241644453006087073752325226315644928000, 179899895082099880611389027399503970304000, 133535638448106755383083450761534767104000, 4603084055364275116431947777993342976000]
  | 0, 0, 2 => [7657892320004272785720441777552359424000, 138559843183248442914282136335047196672000, -841509076200521813979547692622487224320000, 294649338379751067592537333654156738560000, 425096193832525720215029011007221530624000, 2381786457283831557807472285770156343296000, -687190407964414339988169241447612022784000, -1383625989528659548796775194070758719488000, -225451641454285616213454731051815403520000]
  | 0, 0, 3 => [89820598015497537680947943630847344640000, -1633011900460826555295388151899572142080000, 4654340638995085046824957769540268195840000, 1092192537795502712707313018085656494080000, -1104465637614182948575815633509352996864000, -9440677393140500953229875494470918602752000, -1077444715513153372469812426719205785600000, 1786792431549849661109281418420284293120000]
  | 0, 0, 4 => [-838961099734287662067931061857497907200000, 7071385457491091681092701057340932096000000, -1217941991028433169154060898704839147520000, -44067158271792444618546187301830797557760000, 22757814303428286108658768728808772075520000, 30321275694673987131188394735410777948160000, 4273000424675088393937318909826826240000000]
  | 0, 0, 5 => [2996346402943294204850666635307872419840000, -3465201793235903822792060875185743462400000, -96742087919414758882733674895351344005120000, 181193070011782276938275933129832262533120000, 63979518124022146225769337737642759946240000, -25091058493692119049199936638503123681280000]
  | 0, 0, 6 => [-1654458331569183641739131397613226557440000, -78453441278070107578619547415573734359040000, 321430275850961832655170075010064418078720000, -11308728071891664781369354226017826242560000, -95715209512721980024195943580120907776000000]
  | 0, 0, 7 => [-22178917746367290216499994776219177451520000, 232455362697816641449977652776474960199680000, -129821854219369061355915512328311254548480000, -125797132502434602317514668705301764505600000]
  | 0, 0, 8 => [60886205392750071639556912541146137231360000, -117231791980396019074695285253042046238720000, -73837447338385527447236870761807557427200000]
  | 0, 0, 9 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | 0, 1, 0 => [-3508474871275321886452027280219701248000, 10880383975939805001584854471456849920000, -16137838798085651447831551851928485888000, -3691832326189072632289494168250613760000, 52836365829434907159902709093507268608000, -152265408680679061866825412769860288512000, 136789016222853292227405390190812856320000, -14972700605570516319045641979348123648000, -23309107910440752418377825173014315008000, 20237226723338882246018141533444767744000]
  | 0, 1, 1 => [32927135143159204675342178000685760512000, -186588108718535501991156364576768917504000, 372796651848447344886221395057107271680000, -424613976816341276206961664231840153600000, 1386375427335514954444206058087227850752000, -1257405364703197004844823863356351840256000, 104543112502987334513745664060113813504000, 314939593403475159447192525244622438400000, -133170591902037743061089740728796446720000]
  | 0, 1, 2 => [-158141377282366335488353481761688125440000, 669461501984127059389806335549390192640000, -86768005680157276908825792962164162560000, 596712115288185625631657033217972633600000, -3077011636663437083014479435115322671104000, 1224749633842841869095777990923400511488000, 326064756287775862626109745339081687040000, -579483307761289160142047410626137948160000]
  | 0, 1, 3 => [219367760505444264066678363667656867840000, 2508730390522147603780040726660524277760000, -17349112980849772055450408073085939875840000, 26165578182529619717410175868466228101120000, -8961124659765536747190281532248067932160000, -57932776492472847755330562778705428480000, 6641301814260380527053912013074648268800000]
  | 0, 1, 4 => [1948609855870536287086017431240316026880000, -28503107757610642685181760950242000240640000, 81126649748100710844209488050945282539520000, -34140623886309209060808664753750168043520000, -25165312487826870254138291107505677271040000, 7935669239023075420454504745169248583680000]
  | 0, 1, 5 => [-12121856740532201059837734145867508613120000, 77178575228944718859686649694284247203840000, -30896129678012490035273434233024188252160000, -134681998051499031337682023478879091425280000, -49212028656345040736321963585281248460800000]
  | 0, 1, 6 => [24050014908675724760451839793036137594880000, -2292301003602423957330385349695556812800000, -244823180403821909218856254454973459333120000, -118832263087425883025039050915933323264000000]
  | 0, 1, 7 => [4607369782409928423492043149816983715840000, -186570533918032229617862095014792454471680000, -94437109404618596914804058294850473164800000]
  | 0, 1, 8 => [-51320635109997383315581855300858989772800000, -25660317554998691657790927650429494886400000]
  | 0, 2, 0 => [-7657892320004272785720441777552359424000, 109402132114615430255019289057488273408000, -402635466004699874571037369301320335360000, 931540786399305096593235102235424194560000, -1490279205734826075144622873718663675904000, 1357842180543828646998754280438878961664000, -221059122016665838302277129668359356416000, -460955225887737971730734245589079293952000, 123946337017024853829732988796471869440000]
  | 0, 2, 1 => [-89820598015497537680947943630847344640000, 574683040221094629160778726374417367040000, -1139422119098898887276946642927416770560000, 468470896614114729297936829493469511680000, -662617001164223121791747131093712633856000, -316500103861761690805331619807429132288000, 1518516459128621657901399694320756326400000, 680988612198549922525769152881481482240000]
  | 0, 2, 2 => [838961099734287662067931061857497907200000, -6023648910418333763328051853273375703040000, 15788449546440154613445158225506813870080000, -24398495543751213647042613103863162470400000, 18718302156767799391225488646526415667200000, -383138967122995437676256704822845112320000, -9109082858008780110688962584376414044160000]
  | 0, 2, 3 => [-2996346402943294204850666635307872419840000, 13932600202198921240890663623440025518080000, -12660995932557052578620687645251322511360000, -7335492573886876439075592621585019699200000, -4772824239724121439373846923082255564800000, -3099586805689383703702861070619660779520000]
  | 0, 2, 4 => [1654458331569183641739131397613226557440000, 32224508623027092601667712846318419312640000, -142961447759882910463926906275223054581760000, 75475304167201006551286532664318587043840000, 77402673955726543489224761294404032921600000]
  | 0, 2, 5 => [22178917746367290216499994776219177451520000, -176176527087476498233912783385145806684160000, 180656604308512567448939076016672698531840000, 137144798644421319560010233201650198118400000]
  | 0, 2, 6 => [-60886205392750071639556912541146137231360000, 135735783828888723524838531326431010488320000, 83089443262631879672308493798502039552000000]
  | 0, 2, 7 => [32816643261504678865438609227470025523200000, 16408321630752339432719304613735012761600000]
  | 0, 3, 0 => [158141377282366335488353481761688125440000, -1289054841212970457391059033739231232000000, 3674191047806808152080234306347875696640000, -5074881754869933070031664301609435791360000, 2936409125895698738704184542396975939584000, 1575622035202500829341553660179001638912000, -2454927199338956640794126903317490565120000, -800942426405836463372204399001474170880000]
  | 0, 3, 1 => [-219367760505444264066678363667656867840000, 2436225868291682888156643339887664168960000, -11310279906858407169045150957115350712320000, 24539098054518951991352907996581509201920000, -21518673825813142089662820297628817817600000, 2512001410174176215844273862801253990400000, 10489508592175905734203214394004026163200000]
  | 0, 3, 2 => [-1948609855870536287086017431240316026880000, 14726792685509257983604895406761265070080000, -38043680304491519130142396219796414791680000, 37815291059465555275928694451461905448960000, 2318755606042418071284903623059707002880000, -14031223600746902557554265336459013652480000]
  | 0, 3, 3 => [12121856740532201059837734145867508613120000, -75307478066636284315734804677467287060480000, 139286780586726564248806876577511317176320000, -52628747285416554368433145179872616775680000, -71307119594002716352125000703114267852800000]
  | 0, 3, 4 => [-24050014908675724760451839793036137594880000, 67785876178762424020379341040658677760000000, 6654141028403018257176092642079009669120000, -16625650394073562471563268913254681804800000]
  | 0, 3, 5 => [-4607369782409928423492043149816983715840000, 102433255546530167436841630486463439175680000, 52368470218867565824293826030685965516800000]
  | 0, 3, 6 => [51320635109997383315581855300858989772800000, 25660317554998691657790927650429494886400000]
  | 0, 4, 0 => [-838961099734287662067931061857497907200000, 4975912363345575845563402649205819310080000, -6115243620787473938060787260573771366400000, -11521874118934681741886361276122136576000000, 30695574900590464568276752098685700014080000, -12616549182002816339079335224273167974400000, -14871593826178744918322183836908210094080000]
  | 0, 4, 1 => [2996346402943294204850666635307872419840000, -24399998611161938658989266371694307573760000, 73964049967177414519071370599781713838080000, -87229168116823819235430935196674021130240000, 10680932543083393705470688306036306083840000, 38011900284934427586565411757743637790720000]
  | 0, 4, 2 => [-1654458331569183641739131397613226557440000, 14004424032015922375284121722936895733760000, -44722119896015868574300348759252276346880000, 46720638982057282102336303796918566256640000, 36394806114757672469262450015990290841600000]
  | 0, 4, 3 => [-22178917746367290216499994776219177451520000, 119897691477136355017847913993816653168640000, -128850084177661306910798929103316162969600000, -97171829676410653486923942397139641958400000]
  | 0, 4, 4 => [60886205392750071639556912541146137231360000, -154239775677381427974981777399819974737920000, -92341439186878231897380116835196521676800000]
  | 0, 4, 5 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | 0, 5, 0 => [1948609855870536287086017431240316026880000, -950477613407873282028029863280529899520000, -49397124631852253016924685163790807859200000, 132811849546490808481598148147496542535680000, -64636614227171046479226430987291664056320000, -71575611170355810648030148264812525649920000]
  | 0, 5, 1 => [-12121856740532201059837734145867508613120000, 73436380904327849771782959660650326917120000, -125905020709940495183226493839706171637760000, 15597219639071346305605223567313390796800000, 49212028656345040736321963585281248460800000]
  | 0, 5, 2 => [24050014908675724760451839793036137594880000, -133279451353922424083428296731621798707200000, 165881611824006514973626850715875388948480000, 119266920614068329102726979514972661350400000]
  | 0, 5, 3 => [4607369782409928423492043149816983715840000, -18295977175028105255821165958134423879680000, -10299831033116534733783593766521457868800000]
  | 0, 5, 4 => [-51320635109997383315581855300858989772800000, -25660317554998691657790927650429494886400000]
  | 0, 6, 0 => [1654458331569183641739131397613226557440000, -60233356687058937352235956292192210780160000, 241620427116734504459511690093361574707200000, -187004544632879076817458226101035603066880000, -161539952327228605670245225822733048217600000]
  | 0, 6, 1 => [22178917746367290216499994776219177451520000, -63618855866796211801783044602487499653120000, -25597706173184720258504928411758352138240000, 5878225598402604098255796291770096025600000]
  | 0, 6, 2 => [-60886205392750071639556912541146137231360000, 172743767525874132425125023473208938987520000, 101593435111124584122451739871891003801600000]
  | 0, 6, 3 => [32816643261504678865438609227470025523200000, 16408321630752339432719304613735012761600000]
  | 0, 7, 0 => [-24050014908675724760451839793036137594880000, 198773026529082424146477252422584919654400000, -272784078153406690473552575618889736519680000, -189091547572558416868452080889220615372800000]
  | 0, 7, 1 => [-4607369782409928423492043149816983715840000, -65841301196473956925199298570194591416320000, -31768808152634496356726638497643049779200000]
  | 0, 7, 2 => [51320635109997383315581855300858989772800000, 25660317554998691657790927650429494886400000]
  | 0, 8, 0 => [60886205392750071639556912541146137231360000, -191247759374366836875268269546597903237120000, -110845431035370936347523362908585485926400000]
  | 0, 8, 1 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | 0, 9, 0 => [-51320635109997383315581855300858989772800000, -25660317554998691657790927650429494886400000]
  | 1, 0, 0 => [479487744189787366383703831175233536000, -612695895665670070751975993612697600000, -6518049088781308068024470351822979072000, 11556537584409137490417017666251259904000, 14985461449395062968171514867384057856000, -36665266702574247265221119794552504320000, 149711541607020705886872768941905674240000, -139134932448655450701270938155436998656000, -2182587691701859759944720990030790656000, 14454596657155391171348074735400386560000, -20241748416909966995641355627529240576000]
  | 1, 0, 1 => [-849530825822685201679130100328562688000, -38328629647643740435272169384864382976000, 243980142849747263865576447163659976704000, -420305619913553590409395334453888286720000, 95448549371990127736813681938914082816000, -1304243299753215742330725703201308278784000, 1008374704027337625543666147939223339008000, 90329483184683062416689005318738280448000, -158094847044927651645731249310073356288000, 117536449234063135931503546973345021952000]
  | 1, 0, 2 => [-25269242823154931889621736223133401088000, 483289329184150280393791982673504239616000, -1883767230033096218255575423228984688640000, 806031320876249620708324790848161054720000, -1557991348791174859860834080297978953728000, 6716203458650465645666775584241830854656000, -2016483154310243543597692896431126347776000, -2024630339219910570870077464654462844928000, 487202258209041286989682420303118991360000]
  | 1, 0, 3 => [247961975297863873169301425392535470080000, -2521841162950397878751872851116619202560000, 2232378254153094719953742835841908080640000, 17844593403357089142526064057953623736320000, -24193032183480365582971512066860258426880000, -1704302367217806075135371953146251182080000, -1345576695308456387340591609279582044160000, -4275026074949241705802583184028226027520000]
  | 1, 0, 4 => [-1058328860239731926134609425525154775040000, 2614045211098407790226642899440091791360000, 44634278747431981571478108124623100968960000, -151359386202422775180165851221242308198400000, 65859562849503031916657715014807008051200000, 55544520958993330233082016405695160647680000, -10303970628608367553571097848417070612480000]
  | 1, 0, 5 => [1047736547072757917764649204067556392960000, 37159762704906939922227434220923765391360000, -255047312896460188586629812640580873748480000, 246229823576103976034358032116606618828800000, 223826828663348047817589652324027528642560000, 16185300923629846266667522201608876195840000]
  | 1, 0, 6 => [10467398408963017418098602748254282055680000, -179682031415690551198758036902894119157760000, 354618706532576746647773894592784163143680000, 368196450383429275775168923707834724515840000, 72329082231048943737165070921093663948800000]
  | 1, 0, 7 => [-46228932655043014976951834569255315046400000, 230140293919009136983815994976353533296640000, 301571860102485077480802837141454659256320000, 87472239989609877622328440505482031923200000]
  | 1, 0, 8 => [56278835610340143216064869391329153515520000, 120659377047633593858748665062609398005760000, 46259979621231761125358115183472410624000000]
  | 1, 0, 9 => [18503991848492704450143246073388964249600000, 9251995924246352225071623036694482124800000]
  | 1, 1, 0 => [-7866480568373328974583184660767965184000, 49286408590554278918581895559420837888000, -161471752183495043012399385693734830080000, 317904019130962954098468467323825029120000, -648106672601822610357304228337751687168000, 1163976737556456042824035587433426845696000, -1232857992933349799691170798391854628864000, 269470306979516698806089049480269660160000, 425166123941141162411898150833142890496000, -108330281123334585698639651417358336000000]
  | 1, 1, 1 => [40585027463163477461062619778238119936000, -206169642817653394565227710003409846272000, 200749077632052590296480037984010240000000, -216732644116747485523250123539847577600000, 2408183736456226300290892102312422014976000, -1952630544082802530051831012701518168064000, 642102338381414863621354413535902302208000, -742621639837408526723472923487054594048000, -938105541117612519416591882406749798400000]
  | 1, 1, 2 => [-68320779266868797807405538130840780800000, -744182637971255231838903452682525081600000, 7076303023837075373696172703238628311040000, -15660208327766083717111438021782310748160000, 21984100908251999685819880799841552433152000, -17177052419063195831324379035795586023424000, -809312735717850357599033244158829527040000, 7848610938048941028021146020868794613760000]
  | 1, 1, 3 => [-619593339228843398001252698189841039360000, 11528725703883775571958759215241772400640000, -47070162729488847909786229922032779264000000, 63225069658837885943073476617580713082880000, -20343934242646459699340177557189463900160000, 5098030430354644029294773065126395248640000, 18849971477958544341445735668070723092480000]
  | 1, 1, 4 => [4944956258813830491936684066548188446720000, -44090166291378747567811555971295252316160000, 61563137057630670821162462849878185738240000, 116156316447460577842193834143057906237440000, -95867792415303755366050976848742008750080000, -66367417911014084365067395478615123558400000]
  | 1, 1, 5 => [-13776315072101384701576865543480735170560000, 22775148859550336041518942071746650439680000, 288241845169346918662566255427344673013760000, -390813906527212605337907632159870377000960000, -263759501256492903785556958081335479500800000]
  | 1, 1, 6 => [1871097162308434543951845016816960143360000, 234770431476624145916139310576596387102720000, -561215568541223200192633861798077168353280000, -339066504994479082257357777916085560934400000]
  | 1, 1, 7 => [65493575175160000063048955690963120947200000, -355122961008425632008139235568693490483200000, -193934874298002816019831856707087525478400000]
  | 1, 1, 8 => [-84137278371502062181020464528329015296000000, -42068639185751031090510232264164507648000000]
  | 1, 2, 0 => [25269242823154931889621736223133401088000, -167006574619417609417085019150127988736000, 544844226064842099475962752130204303360000, -632495309515935066890673204923832729600000, 364567118214803608597520013862033686528000, -562180185323591479637816714011185512448000, -433016113375440194593863085415674675200000, 1372500826644358845617857973976299470848000, 671764357313537033294412400949156904960000]
  | 1, 2, 1 => [-247961975297863873169301425392535470080000, 2083105641939509350618516123781305466880000, -7249839035197389927513824289162956636160000, 16853632558342454968374752088218256015360000, -28138124181578873851848839670072197775360000, 19626551686748879569515935017642387046400000, 1461442248293402082851252734836992901120000, -9007577553571519348305240842121070510080000]
  | 1, 2, 2 => [1058328860239731926134609425525154775040000, -6511264922839480364398677761920723845120000, 12371936767789303798885413775860899512320000, -10893913293778646508253124880648256880640000, 2421684923115386204959614492693328035840000, -5213895983339589724805434190683806105600000, -5567367849437783287337911641921426554880000]
  | 1, 2, 3 => [-1047736547072757917764649204067556392960000, -12916049223842537802551965929188748165120000, 100690162438570750867256513252012379340800000, -184437564220078995963811163650558242324480000, 45537167439650014857774394633730654208000000, 82238756389060235205976404968953620725760000]
  | 1, 2, 4 => [-10467398408963017418098602748254282055680000, 131582001598339101677854357316821843968000000, -350034104525371898733113123893393049518080000, 121449910424214542662543585202112194150400000, 165335443943802822312913030910772982579200000]
  | 1, 2, 5 => [46228932655043014976951834569255315046400000, -239355033483828993830800081275987500728320000, 71569207733579381754921352888130249687040000, 101401978819627316207279676084218914406400000]
  | 1, 2, 6 => [-56278835610340143216064869391329153515520000, -18018106827638827227584954460891418460160000, 5060655488765622190223740117386579148800000]
  | 1, 2, 7 => [-18503991848492704450143246073388964249600000, -9251995924246352225071623036694482124800000]
  | 1, 3, 0 => [68320779266868797807405538130840780800000, -933739561497320092296958671032470732800000, 4970994796999592152959931003308123095040000, -15916690765114225509778878429231316992000000, 26812890179250427608265345407884772507648000, -20259551894472402951126598257257245310976000, 1575590669963841232951546653804519751680000, 10369554777968619193356779147884033474560000]
  | 1, 3, 1 => [619593339228843398001252698189841039360000, -5536032897997187162257425944626027560960000, 19204962325091005428004902675152728227840000, -37903077793723780785832101327078068060160000, 35014919390420212577491362800359503298560000, 4447618049093598849452920781038115880960000, -12650797866579776934040013526831401533440000]
  | 1, 3, 2 => [-4944956258813830491936684066548188446720000, 40781249628240380284333293176068799201280000, -126012154303684856024497888542515024363520000, 169766579072305243085659978407388202926080000, -55082815919098257736522088479895165337600000, -88437930000439002613382127110192942284800000]
  | 1, 3, 3 => [13776315072101384701576865543480735170560000, -67132984352284916474518931624185005342720000, 64111209005606077805259311342946940354560000, 29500697910187470440029480126524979937280000, -10530096032349735334463508321964916736000000]
  | 1, 3, 4 => [-1871097162308434543951845016816960143360000, -112998020691124002637025485494304112640000000, 289744000883445753142956799145215147376640000, 172887618469215322912740790319081481830400000]
  | 1, 3, 5 => [-65493575175160000063048955690963120947200000, 289489674485416274277262017113753439436800000, 161118231036498137154393247479617499955200000]
  | 1, 3, 6 => [84137278371502062181020464528329015296000000, 42068639185751031090510232264164507648000000]
  | 1, 4, 0 => [-1058328860239731926134609425525154775040000, 10408484634580552938570712624401355898880000, -41825522138807819766095204589383429652480000, 86981273902761684768537917320241086464000000, -78052267042046496756817003395617138933760000, 576384771254753582235626944564392099840000, 33629815050931588402446442314839453859840000]
  | 1, 4, 1 => [1047736547072757917764649204067556392960000, -11327664257221864317123502362546269061120000, 49924793694701817764213096102922194780160000, -94135996953374132533802589504464392028160000, 59720327131183093879091895726014579343360000, 60375482798945197498273596437274914979840000]
  | 1, 4, 2 => [10467398408963017418098602748254282055680000, -83481971780987652156950677730749568778240000, 214462352167847050692354441812075693998080000, -134758192481020579176895770486270213488640000, -132084143155655697369786493084263618969600000]
  | 1, 4, 3 => [-46228932655043014976951834569255315046400000, 248569773048648850677784167575621468160000000, -276435718826639716628604613861057128038400000, -206138919257362447855867328145590845440000000]
  | 1, 4, 4 => [56278835610340143216064869391329153515520000, -84623163392355939403578756140826561085440000, -56381290598763005505805595418245568921600000]
  | 1, 4, 5 => [18503991848492704450143246073388964249600000, 9251995924246352225071623036694482124800000]
  | 1, 5, 0 => [4944956258813830491936684066548188446720000, -37472332965102013000855030380842346086400000, 98003306239653011273929645096641232896000000, -80322339280273505937059280888883650232320000, -38358462045016306468150519113941967175680000, 15648317770923657674857227078212360601600000]
  | 1, 5, 1 => [-13776315072101384701576865543480735170560000, 111490819845019496907518921176623360245760000, -303906591959878787840955139330580246691840000, 228199470445135143381568378080107346001920000, 204873755385171042308311393116244200652800000]
  | 1, 5, 2 => [1871097162308434543951845016816960143360000, -8774390094376140642088339587988161822720000, 18735550471317102807006755654424802099200000, 11795259904541140882019443351311561523200000]
  | 1, 5, 3 => [65493575175160000063048955690963120947200000, -223856387962406916546384798658813388390400000, -128301587774993458288954638252147474432000000]
  | 1, 5, 4 => [-84137278371502062181020464528329015296000000, -42068639185751031090510232264164507648000000]
  | 1, 6, 0 => [-10467398408963017418098602748254282055680000, 35381941963636202636046998144677293588480000, 52096550539997797474502151651167903416320000, -197005031166992450770357930945480564408320000, -106449698072480960835667465945681703731200000]
  | 1, 6, 1 => [46228932655043014976951834569255315046400000, -257784512613468707524768253875255435591680000, 313027673176695927140246945777325975797760000, 226738581323595517323434515678633761177600000]
  | 1, 6, 2 => [-56278835610340143216064869391329153515520000, 187264433612350706034742466742544540631040000, 107701925708760388821387450719104558694400000]
  | 1, 6, 3 => [-18503991848492704450143246073388964249600000, -9251995924246352225071623036694482124800000]
  | 1, 7, 0 => [-1871097162308434543951845016816960143360000, 130546800879876283921202164670280436285440000, -364223085523065367657256802600842680074240000, -214982130126790309126922923095093569126400000]
  | 1, 7, 1 => [-65493575175160000063048955690963120947200000, 158223101439397558815507580203873337344000000, 95484944513488779423516029024677448908800000]
  | 1, 7, 2 => [84137278371502062181020464528329015296000000, 42068639185751031090510232264164507648000000]
  | 1, 8, 0 => [56278835610340143216064869391329153515520000, -289905703832345472665906177344262520176640000, -159022560818757772136969306019963548467200000]
  | 1, 8, 1 => [18503991848492704450143246073388964249600000, 9251995924246352225071623036694482124800000]
  | 1, 9, 0 => [-84137278371502062181020464528329015296000000, -42068639185751031090510232264164507648000000]
  | 2, 0, 0 => [-324655031690410424224185457198497792000, 5525150203979120218405513241894584320000, -11960919014476375236048810570424516608000, -26114953523756255992517961700928913408000, 51193305587949489885510859210409115648000, 226740255676352113890135107917446119424000, 222074355586552826036269597454933950464000, -25199864557936528418108693481542123520000, -164664854970146419854648395524479123456000, -110241922262802013304482658994874220544000, -24844832472274242112073303405522583552000]
  | 2, 0, 1 => [3508474871275321886452027280219701248000, -51465411439103282462647474249694969856000, 64166104333372710524705780093650206720000, 472404256678263541725615791733630566400000, 77128272607155301454521621484176146432000, -1659206212487361612792409656324589092864000, -1261170108803487845190053812604617359360000, 597619996066997521793469219366846332928000, 1091995504035625141767960493999150596096000, 338385006632984477028526330247167082496000]
  | 2, 0, 2 => [-32927135143159204675342178000685760512000, 254908887985404299798561902707609698304000, 590753746628252151019360421293074677760000, -4142958656498586493709170312346263879680000, -3075280080419203292783176109390856978432000, 5438882638980817036435118931981027508224000, 8111384646794671749620351839487404277760000, 436440365821902350396510156135501660160000, -1074138531886522757906144267065349898240000]
  | 2, 0, 3 => [158141377282366335488353481761688125440000, -49868162755283661388553637359549153280000, -9493347842333082007963915991039292211200000, 17970342856590019598972811938572806389760000, 20978591725926261984150490868479892127744000, -15021439277505591230564265187484104654848000, -30589407674469290146059173917971154206720000, -10334818931174179760849183512275336560640000]
  | 2, 0, 4 => [-219367760505444264066678363667656867840000, -7453686649335978095716724793208712724480000, 49317422531696318563424229898513683578880000, -10550140011215571678885989024060166635520000, -138091321465707531130276986843834026557440000, -38756272859702803123875716067358377246720000, 10514087440408663101691519880259226828800000]
  | 2, 0, 5 => [-1948609855870536287086017431240316026880000, 42279422829712027386758626493722735411200000, -79851783698975322125276590329655795384320000, -256393522286640133559087976023290061783040000, 171156038611217566373189668812402594938880000, 136991568930043945340063402420232907653120000]
  | 2, 0, 6 => [12121856740532201059837734145867508613120000, -79049672391253153403638494711101207347200000, -199266932016201727457373833193755215134720000, 509327032674690001912453790262163805306880000, 293841424246205526078875683206516336230400000]
  | 2, 0, 7 => [-24050014908675724760451839793036137594880000, -63201274171557576105718570341267564134400000, 548625506302250157911413634722807960043520000, 287106819830430007387079979972591353856000000]
  | 2, 0, 8 => [-4607369782409928423492043149816983715840000, 270707812289534291798882559543121469767680000, 136505748590369628005314290559014980812800000]
  | 2, 0, 9 => [51320635109997383315581855300858989772800000, 25660317554998691657790927650429494886400000]
  | 2, 1, 0 => [-4358005697098007088131157380548263936000, 5478889471455269241654863087278227456000, 41254195333126110426588530734962573312000, -51200800391295318155463433565031628800000, -276329061614916241310245273199418802176000, -70133281098379849753345057883940716544000, -112241644453006087073752325226315644928000, 179899895082099880611389027399503970304000, 133535638448106755383083450761534767104000, 4603084055364275116431947777993342976000]
  | 2, 1, 1 => [7657892320004272785720441777552359424000, 138559843183248442914282136335047196672000, -841509076200521813979547692622487224320000, 294649338379751067592537333654156738560000, 425096193832525720215029011007221530624000, 2381786457283831557807472285770156343296000, -687190407964414339988169241447612022784000, -1383625989528659548796775194070758719488000, -225451641454285616213454731051815403520000]
  | 2, 1, 2 => [89820598015497537680947943630847344640000, -1633011900460826555295388151899572142080000, 4654340638995085046824957769540268195840000, 1092192537795502712707313018085656494080000, -1104465637614182948575815633509352996864000, -9440677393140500953229875494470918602752000, -1077444715513153372469812426719205785600000, 1786792431549849661109281418420284293120000]
  | 2, 1, 3 => [-838961099734287662067931061857497907200000, 7071385457491091681092701057340932096000000, -1217941991028433169154060898704839147520000, -44067158271792444618546187301830797557760000, 22757814303428286108658768728808772075520000, 30321275694673987131188394735410777948160000, 4273000424675088393937318909826826240000000]
  | 2, 1, 4 => [2996346402943294204850666635307872419840000, -3465201793235903822792060875185743462400000, -96742087919414758882733674895351344005120000, 181193070011782276938275933129832262533120000, 63979518124022146225769337737642759946240000, -25091058493692119049199936638503123681280000]
  | 2, 1, 5 => [-1654458331569183641739131397613226557440000, -78453441278070107578619547415573734359040000, 321430275850961832655170075010064418078720000, -11308728071891664781369354226017826242560000, -95715209512721980024195943580120907776000000]
  | 2, 1, 6 => [-22178917746367290216499994776219177451520000, 232455362697816641449977652776474960199680000, -129821854219369061355915512328311254548480000, -125797132502434602317514668705301764505600000]
  | 2, 1, 7 => [60886205392750071639556912541146137231360000, -117231791980396019074695285253042046238720000, -73837447338385527447236870761807557427200000]
  | 2, 1, 8 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | 2, 2, 0 => [32927135143159204675342178000685760512000, -186588108718535501991156364576768917504000, 372796651848447344886221395057107271680000, -424613976816341276206961664231840153600000, 1386375427335514954444206058087227850752000, -1257405364703197004844823863356351840256000, 104543112502987334513745664060113813504000, 314939593403475159447192525244622438400000, -133170591902037743061089740728796446720000]
  | 2, 2, 1 => [-158141377282366335488353481761688125440000, 669461501984127059389806335549390192640000, -86768005680157276908825792962164162560000, 596712115288185625631657033217972633600000, -3077011636663437083014479435115322671104000, 1224749633842841869095777990923400511488000, 326064756287775862626109745339081687040000, -579483307761289160142047410626137948160000]
  | 2, 2, 2 => [219367760505444264066678363667656867840000, 2508730390522147603780040726660524277760000, -17349112980849772055450408073085939875840000, 26165578182529619717410175868466228101120000, -8961124659765536747190281532248067932160000, -57932776492472847755330562778705428480000, 6641301814260380527053912013074648268800000]
  | 2, 2, 3 => [1948609855870536287086017431240316026880000, -28503107757610642685181760950242000240640000, 81126649748100710844209488050945282539520000, -34140623886309209060808664753750168043520000, -25165312487826870254138291107505677271040000, 7935669239023075420454504745169248583680000]
  | 2, 2, 4 => [-12121856740532201059837734145867508613120000, 77178575228944718859686649694284247203840000, -30896129678012490035273434233024188252160000, -134681998051499031337682023478879091425280000, -49212028656345040736321963585281248460800000]
  | 2, 2, 5 => [24050014908675724760451839793036137594880000, -2292301003602423957330385349695556812800000, -244823180403821909218856254454973459333120000, -118832263087425883025039050915933323264000000]
  | 2, 2, 6 => [4607369782409928423492043149816983715840000, -186570533918032229617862095014792454471680000, -94437109404618596914804058294850473164800000]
  | 2, 2, 7 => [-51320635109997383315581855300858989772800000, -25660317554998691657790927650429494886400000]
  | 2, 3, 0 => [-89820598015497537680947943630847344640000, 574683040221094629160778726374417367040000, -1139422119098898887276946642927416770560000, 468470896614114729297936829493469511680000, -662617001164223121791747131093712633856000, -316500103861761690805331619807429132288000, 1518516459128621657901399694320756326400000, 680988612198549922525769152881481482240000]
  | 2, 3, 1 => [838961099734287662067931061857497907200000, -6023648910418333763328051853273375703040000, 15788449546440154613445158225506813870080000, -24398495543751213647042613103863162470400000, 18718302156767799391225488646526415667200000, -383138967122995437676256704822845112320000, -9109082858008780110688962584376414044160000]
  | 2, 3, 2 => [-2996346402943294204850666635307872419840000, 13932600202198921240890663623440025518080000, -12660995932557052578620687645251322511360000, -7335492573886876439075592621585019699200000, -4772824239724121439373846923082255564800000, -3099586805689383703702861070619660779520000]
  | 2, 3, 3 => [1654458331569183641739131397613226557440000, 32224508623027092601667712846318419312640000, -142961447759882910463926906275223054581760000, 75475304167201006551286532664318587043840000, 77402673955726543489224761294404032921600000]
  | 2, 3, 4 => [22178917746367290216499994776219177451520000, -176176527087476498233912783385145806684160000, 180656604308512567448939076016672698531840000, 137144798644421319560010233201650198118400000]
  | 2, 3, 5 => [-60886205392750071639556912541146137231360000, 135735783828888723524838531326431010488320000, 83089443262631879672308493798502039552000000]
  | 2, 3, 6 => [32816643261504678865438609227470025523200000, 16408321630752339432719304613735012761600000]
  | 2, 4, 0 => [-219367760505444264066678363667656867840000, 2436225868291682888156643339887664168960000, -11310279906858407169045150957115350712320000, 24539098054518951991352907996581509201920000, -21518673825813142089662820297628817817600000, 2512001410174176215844273862801253990400000, 10489508592175905734203214394004026163200000]
  | 2, 4, 1 => [-1948609855870536287086017431240316026880000, 14726792685509257983604895406761265070080000, -38043680304491519130142396219796414791680000, 37815291059465555275928694451461905448960000, 2318755606042418071284903623059707002880000, -14031223600746902557554265336459013652480000]
  | 2, 4, 2 => [12121856740532201059837734145867508613120000, -75307478066636284315734804677467287060480000, 139286780586726564248806876577511317176320000, -52628747285416554368433145179872616775680000, -71307119594002716352125000703114267852800000]
  | 2, 4, 3 => [-24050014908675724760451839793036137594880000, 67785876178762424020379341040658677760000000, 6654141028403018257176092642079009669120000, -16625650394073562471563268913254681804800000]
  | 2, 4, 4 => [-4607369782409928423492043149816983715840000, 102433255546530167436841630486463439175680000, 52368470218867565824293826030685965516800000]
  | 2, 4, 5 => [51320635109997383315581855300858989772800000, 25660317554998691657790927650429494886400000]
  | 2, 5, 0 => [2996346402943294204850666635307872419840000, -24399998611161938658989266371694307573760000, 73964049967177414519071370599781713838080000, -87229168116823819235430935196674021130240000, 10680932543083393705470688306036306083840000, 38011900284934427586565411757743637790720000]
  | 2, 5, 1 => [-1654458331569183641739131397613226557440000, 14004424032015922375284121722936895733760000, -44722119896015868574300348759252276346880000, 46720638982057282102336303796918566256640000, 36394806114757672469262450015990290841600000]
  | 2, 5, 2 => [-22178917746367290216499994776219177451520000, 119897691477136355017847913993816653168640000, -128850084177661306910798929103316162969600000, -97171829676410653486923942397139641958400000]
  | 2, 5, 3 => [60886205392750071639556912541146137231360000, -154239775677381427974981777399819974737920000, -92341439186878231897380116835196521676800000]
  | 2, 5, 4 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | 2, 6, 0 => [-12121856740532201059837734145867508613120000, 73436380904327849771782959660650326917120000, -125905020709940495183226493839706171637760000, 15597219639071346305605223567313390796800000, 49212028656345040736321963585281248460800000]
  | 2, 6, 1 => [24050014908675724760451839793036137594880000, -133279451353922424083428296731621798707200000, 165881611824006514973626850715875388948480000, 119266920614068329102726979514972661350400000]
  | 2, 6, 2 => [4607369782409928423492043149816983715840000, -18295977175028105255821165958134423879680000, -10299831033116534733783593766521457868800000]
  | 2, 6, 3 => [-51320635109997383315581855300858989772800000, -25660317554998691657790927650429494886400000]
  | 2, 7, 0 => [22178917746367290216499994776219177451520000, -63618855866796211801783044602487499653120000, -25597706173184720258504928411758352138240000, 5878225598402604098255796291770096025600000]
  | 2, 7, 1 => [-60886205392750071639556912541146137231360000, 172743767525874132425125023473208938987520000, 101593435111124584122451739871891003801600000]
  | 2, 7, 2 => [32816643261504678865438609227470025523200000, 16408321630752339432719304613735012761600000]
  | 2, 8, 0 => [-4607369782409928423492043149816983715840000, -65841301196473956925199298570194591416320000, -31768808152634496356726638497643049779200000]
  | 2, 8, 1 => [51320635109997383315581855300858989772800000, 25660317554998691657790927650429494886400000]
  | 2, 9, 0 => [-32816643261504678865438609227470025523200000, -16408321630752339432719304613735012761600000]
  | _, _, _ => []

def bernData : ℕ → List ℤ
  | 0 => [1, -560, 141120, -21073920, 2065244160, -138784407552, 6476605685760, -207251381944320, 4352279020830720, -54161694481448960, 303305489096114176]
  | 1 => [0, 560, -282240, 63221760, -8260976640, 693922037760, -38859634114560, 1450759673610240, -34818232166645760, 487455250333040640, -3033054890961141760]
  | 2 => [0, 0, 141120, -63221760, 12391464960, -1387844075520, 97149085286400, -4352279020830720, 121863812583260160, -1949821001332162560, 13648747009325137920]
  | 3 => [0, 0, 0, 21073920, -8260976640, 1387844075520, -129532113715200, 7253798368051200, -243727625166520320, 4549582336441712640, -36396658691533701120]
  | 4 => [0, 0, 0, 0, 2065244160, -693922037760, 97149085286400, -7253798368051200, 304659531458150400, -6824373504662568960, 63694152710183976960]
  | 5 => [0, 0, 0, 0, 0, 138784407552, -38859634114560, 4352279020830720, -243727625166520320, 6824373504662568960, -76432983252220772352]
  | 6 => [0, 0, 0, 0, 0, 0, 6476605685760, -1450759673610240, 121863812583260160, -4549582336441712640, 63694152710183976960]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 207251381944320, -34818232166645760, 1949821001332162560, -36396658691533701120]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 4352279020830720, -487455250333040640, 13648747009325137920]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 54161694481448960, -3033054890961141760]
  | 10 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 303305489096114176]
  | _ => []
end A402155Cert

namespace A402155Cert
open Finset

def polyEval (q : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: p => a + q * polyEval q p

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], p => p
  | p, [] => p
  | a::p,b::r => (a+b)::polyAdd p r

def polyScale (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)

def polyMul (p : List ℤ) : List ℤ → List ℤ
  | [] => []
  | b::r => polyAdd (polyScale b p) (0 :: polyMul p r)

def polyTrim : List ℤ → List ℤ
  | [] => []
  | a::p => match polyTrim p with
    | [] => if a=0 then [] else [a]
    | b::r => a::b::r

theorem evalAdd (q : ℚ) (p r : List ℤ) :
    polyEval q (polyAdd p r) = polyEval q p + polyEval q r := by
  induction p generalizing r with
  | nil => simp [polyAdd,polyEval]
  | cons a p ih =>
    cases r with
    | nil => simp [polyAdd,polyEval]
    | cons b r => simp only [polyAdd,polyEval,ih,Int.cast_add]; ring

theorem evalScale (q : ℚ) (p : List ℤ) (v : ℤ) :
    polyEval q (polyScale v p) = v * polyEval q p := by
  induction p with
  | nil => simp [polyScale,polyEval]
  | cons a p ih =>
    change (_ : ℚ) + q * polyEval q (polyScale v p) = _
    rw [ih]
    simp only [polyEval,Int.cast_mul]
    ring

theorem evalMul (q : ℚ) (p r : List ℤ) :
    polyEval q (polyMul p r) = polyEval q p * polyEval q r := by
  induction r with
  | nil => simp [polyMul,polyEval]
  | cons a r ih =>
    simp only [polyMul,evalAdd,evalScale,polyEval,Int.cast_zero,zero_add,ih]
    ring

theorem evalTrim (q : ℚ) (p : List ℤ) :
    polyEval q (polyTrim p) = polyEval q p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [polyTrim,polyEval,← ih]
    cases he : polyTrim p with
    | nil => by_cases h : a=0 <;> simp [h,polyEval]
    | cons b r => rfl

def auxCoeff (g h l : ℕ) (q : ℚ) : ℚ := polyEval q (auxData g h l)

theorem bernDataSpec (q : ℚ) (t : ℕ) (ht : t<11) :
    polyEval q (bernData t) = A402155Bernstein.simpleBinomial 10 (56*q) t := by
  interval_cases t <;> norm_num [bernData,polyEval,A402155Bernstein.simpleBinomial,Nat.choose] <;> ring

def blendData (g h l : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => polyAdd (blendData g h l n) (polyScale (indexedCoef g h l n) (bernData n))

theorem blendDataEval (g h l : ℕ) (q : ℚ) (n : ℕ) (hn : n≤11) :
    polyEval q (blendData g h l n) =
      ∑ t ∈ range n, A402155Bernstein.simpleBinomial 10 (56*q) t * (indexedCoef g h l t : ℚ) := by
  induction n with
  | zero => simp [blendData,polyEval]
  | succ n ih =>
    rw [blendData,evalAdd,evalScale,bernDataSpec q n (by omega),ih (by omega),sum_range_succ,mul_comm (indexedCoef g h l n : ℚ)]

def linearFactors : ℕ → List ℤ
  | 0 => [1]
  | n+1 => polyMul (linearFactors n) [2,-((n:ℤ)+1)]

theorem evalFactors (q : ℚ) (n : ℕ) : polyEval q (linearFactors n) =
    ∏ k ∈ range n, (2-((k+1:ℕ):ℚ)*q) := by
  induction n with
  | zero => simp [linearFactors,polyEval]
  | succ n ih =>
    rw [linearFactors,evalMul,ih,prod_range_succ]
    congr 1
    simp only [polyEval,Int.cast_ofNat,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one,mul_zero,add_zero]
    ring

def blendTest (g h l : ℕ) : Bool :=
  polyTrim (polyScale ((110:ℕ).descFactorial (h+l)) (blendData g h l 11)) ==
    polyTrim (polyMul (auxData g h l) (linearFactors (h+l)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem blendTestAll : ∀ (g : Fin 3) (h l : Fin 10), h.val+l.val≤9 → blendTest g h l = true := by
  decide +kernel

theorem blendAux (g h l : ℕ) (hg : g<3) (hl : h+l≤9) (q : ℚ) :
    (∑ t ∈ range 11, A402155Bernstein.simpleBinomial 10 (56*q) t * (indexedCoef g h l t : ℚ)) *
        ((110:ℕ).descFactorial (h+l) : ℚ) =
      auxCoeff g h l q * ∏ k ∈ range (h+l), (2-((k+1:ℕ):ℚ)*q) := by
  have test := blendTestAll ⟨g,hg⟩ ⟨h,by omega⟩ ⟨l,by omega⟩ hl
  change (_ == _) = true at test
  have eq := congrArg (polyEval q) (eq_of_beq test)
  simpa only [evalTrim,evalScale,Int.cast_natCast,blendDataEval g h l q 11 (by omega),evalMul,evalFactors,auxCoeff,
    mul_comm ((110:ℕ).descFactorial (h+l) : ℚ)] using eq

end A402155Cert

namespace A402155Cert
open Finset A402155Bernstein

/-- Linearity of the full two-stage average in its coefficient table. -/
private theorem mixSum {ι : Type*} (s : Finset ι) (N D E : ℕ) (Q : ℕ → ℚ)
    (H : ι → ℕ → ℕ → ℕ → ℚ) (a b : ℕ) :
    mix N D E Q (fun t i j => ∑ k ∈ s, H k t i j) a b =
      ∑ k ∈ s, mix N D E Q (H k) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mix,triangle]
  | @insert k s fresh ih =>
    simp only [sum_insert fresh,←ih]
    simp [mix,triangle,mul_add,sum_add_distrib,add_div]

/-- Integrating one binomial basis term against the simplex weights leaves a
single ratio of binomial coefficients. -/
private theorem mixBasis (N D E a b h l : ℕ) (Q c : ℕ → ℚ)
    (inside : a+b ≤ N) (degree : h+l ≤ D) :
    mix N D E Q (fun t i j => c t*(i.choose h : ℚ)*(j.choose l : ℚ)) a b =
      (∑ t ∈ range (E+1), Q t*c t) *
      (((a.choose h : ℚ)*(b.choose l : ℚ)*((N-(h+l)).choose (D-(h+l)) : ℚ)) /
        (N.choose D : ℚ)) := by
  let W := fun i j => (weight a b (N-a-b) D i j : ℚ)
  let M := (a.choose h : ℚ)*(b.choose l : ℚ)*((N-(h+l)).choose (D-(h+l)) : ℚ)
  have moment : triangle D (fun i j => W i j*(i.choose h : ℚ)*(j.choose l : ℚ)) = M := by
    have eqn := weightMoment a b (N-a-b) N D h l (by omega) degree
    unfold triangle M W
    rw [Nat.sub_add_eq,Nat.sub_add_eq]
    have sumCast := congrArg (fun n : ℕ => (n:ℚ)) eqn
    simpa only [Nat.cast_sum,Nat.cast_mul] using sumCast
  have each (t : ℕ) :
      triangle D (fun i j => W i j*(c t*(i.choose h : ℚ)*(j.choose l : ℚ))) = c t*M := by
    rw [←moment]
    unfold triangle
    simp only [mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  change (∑ t ∈ range (E+1), Q t * (triangle D (fun i j =>
      W i j*(c t*(i.choose h : ℚ)*(j.choose l : ℚ))) / (N.choose D : ℚ))) =
    (∑ t ∈ range (E+1), Q t*c t) * (M / (N.choose D : ℚ))
  simp_rw [each]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro t ht
  dsimp [M]
  ring

/-- Contract the time blending and simplex elevation of all binomial basis
terms. The input identities are pointwise in the polynomial degree indices. -/
theorem contractCoef (N g a b : ℕ) (q : ℚ) (aux : ℕ → ℕ → ℚ)
    (inside : a+b≤N) (wide : 110≤N) (scale : q*((N:ℚ)+1)=2)
    (blend : ∀ h l : ℕ, h+l≤9 →
      (∑ t ∈ range 11, simpleBinomial 10 (56*q) t*(indexedCoef g h l t : ℚ)) *
        ((110:ℕ).descFactorial (h+l) : ℚ) =
      aux h l * ∏ k ∈ range (h+l), (2-((k:ℚ)+1)*q)) :
    mix N 110 10 (simpleBinomial 10 (56*q)) (fun t i j => (coefValue g t i j : ℚ)) a b =
      ∑ h ∈ range 10, ∑ l ∈ range (10-h),
        (a.choose h : ℚ)*(b.choose l : ℚ)*q^(h+l)*aux h l := by
  let Q := simpleBinomial 10 (56*q)
  have expand (t i j : ℕ) : (coefValue g t i j : ℚ) =
      ∑ h ∈ range 10, ∑ l ∈ range (10-h),
        (indexedCoef g h l t : ℚ)*(i.choose h : ℚ)*(j.choose l : ℚ) := by
    simp [coefValue]
  simp_rw [expand]
  rw [mixSum]
  apply sum_congr rfl
  intro h hh
  rw [mixSum]
  apply sum_congr rfl
  intro l hl
  have wh := mem_range.mp hh
  have wl := mem_range.mp hl
  have small : h+l ≤ 9 := by omega
  have hd : h+l ≤ 110 := by omega
  have den : (N.choose 110 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos wide).ne'
  have factorial : ((110:ℕ).descFactorial (h+l) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hd).ne'
  have term := blend h l small
  have dim := translatedMoment N 110 (h+l) hd wide q scale
  rw [mixBasis N 110 10 a b h l Q _ inside hd,←mul_div_assoc]
  apply (div_eq_iff den).mpr
  apply (mul_left_inj' factorial).mp
  calc
    _ = (a.choose h : ℚ)*(b.choose l : ℚ)*
        ((∑ t ∈ range 11, simpleBinomial 10 (56*q) t*(indexedCoef g h l t : ℚ))*
          ((110:ℕ).descFactorial (h+l) : ℚ)) * ((N-(h+l)).choose (110-(h+l)) : ℚ) := by
        dsimp [Q]
        ring
    _ = (a.choose h : ℚ)*(b.choose l : ℚ)*aux h l*
        ((∏ k ∈ range (h+l), (2-((k:ℚ)+1)*q)) * ((N-(h+l)).choose (110-(h+l)) : ℚ)) := by
        rw [term]
        ring
    _ = _ := by rw [dim]; ring

theorem contractAux (N g a b : ℕ) (q : ℚ) (hg : g < 3)
    (inside : a+b≤N) (wide : 110≤N) (scale : q*((N:ℚ)+1)=2) :
    mix N 110 10 (simpleBinomial 10 (56*q)) (fun t i j => (coefValue g t i j : ℚ)) a b =
      ∑ h ∈ range 10, ∑ l ∈ range (10-h),
        (a.choose h : ℚ)*(b.choose l : ℚ)*q^(h+l)*auxCoeff g h l q := by
  apply contractCoef N g a b q _ inside wide scale
  intro h l hl
  simpa only [Nat.cast_add,Nat.cast_one] using blendAux g h l hg hl q

end A402155Cert

namespace A402155Cert
open Finset

/-- Discrete antiderivative of the boundary polynomial, multiplied by 1540
so all coefficients are integral. -/
private def primitive (m x : ℤ) : ℤ :=
  (523600)*m^8*x^3 +
  (-785400)*m^8*x^2 +
  (261800)*m^8*x +
  (-7867860)*m^7*x^4 +
  (15735720)*m^7*x^3 +
  (-7867860)*m^7*x^2 +
  (39705204)*m^6*x^5 +
  (-99263010)*m^6*x^4 +
  (66175340)*m^6*x^3 +
  (-6617534)*m^6*x +
  (-39681180)*m^5*x^6 +
  (119043540)*m^5*x^5 +
  (-99202950)*m^5*x^4 +
  (19840590)*m^5*x^2 +
  (-18353940)*m^4*x^7 +
  (64238790)*m^4*x^6 +
  (-64238790)*m^4*x^5 +
  (21412930)*m^4*x^3 +
  (-3058990)*m^4*x +
  (30587865)*m^3*x^8 +
  (-122351460)*m^3*x^7 +
  (142743370)*m^3*x^6 +
  (-71371685)*m^3*x^4 +
  (20391910)*m^3*x^2 +
  (1730960)*m^2*x^9 +
  (-7789320)*m^2*x^8 +
  (10385760)*m^2*x^7 +
  (-7270032)*m^2*x^5 +
  (3461920)*m^2*x^3 +
  (-519288)*m^2*x +
  (-5568948)*m*x^10 +
  (27844740)*m*x^9 +
  (-41767110)*m*x^8 +
  (38982636)*m*x^6 +
  (-27844740)*m*x^4 +
  (8353422)*m*x^2 +
  (-443940)*x^11 +
  (2441670)*x^10 +
  (-4069450)*x^9 +
  (4883340)*x^7 +
  (-4883340)*x^5 +
  (2441670)*x^3 +
  (-369950)*x

set_option maxHeartbeats 3000000 in
private theorem primitiveStep (m : ℕ) (x : ℤ) :
    primitive m (x+1) - primitive m x = 1540 * potential m x 0 := by
  simp [primitive,potential]
  ring

private theorem floorPrefix (m k : ℕ) :
    1540*(∑ a ∈ range k, potential m ((a:ℤ)-(m:ℤ)) 0) =
      primitive m ((k:ℤ)-(m:ℤ)) - primitive m (-(m:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih,←primitiveStep]
    rw [Nat.cast_succ,show (k:ℤ)+1-m = ((k:ℤ)-m)+1 by ring]
    ring

/-- Integer numerator for the exact unnormalized boundary sum. -/
def floorNumerator (m : ℤ) : ℤ :=
  (46323768)*m^11 + (80545080)*m^10 + (17029320)*m^9 + (24817408)*m^7 + (-8960820)*m^5 + (3844764)*m^3 + (-739900)*m

set_option maxHeartbeats 1000000 in
theorem bottomClosed (m : ℕ) : 1540 * bottom m (potential m) = floorNumerator m := by
  unfold bottom
  rw [floorPrefix]
  push_cast
  unfold floorNumerator primitive
  ring

/-- The normalized floor as a degree-ten polynomial in 1/m. -/
def floorSeries (q : ℚ) : ℚ :=
  (3860314/385) + (17434)*q + (3686)*q^2 + (80576/15)*q^4 + (-13577/7)*q^6 + (4161/5)*q^8 + (-5285/33)*q^10

theorem floorSeriesAt (m : ℕ) (hm : 0 < m) : floorSeries (1/(m:ℚ)) =
    (bottom m (potential m) : ℚ) / (3*(m:ℚ)^11) := by
  have hc : (1540:ℚ) * (bottom m (potential m) : ℚ) = (floorNumerator m : ℚ) := by
    exact_mod_cast bottomClosed m
  unfold floorNumerator at hc
  push_cast at hc
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold floorSeries
  field_simp [nz]
  linarith only [hc]

set_option maxHeartbeats 3000000 in
theorem floorBernsteinExpansion (q : ℚ) :
    ∑ t ∈ range 11, ((10:ℕ).choose t : ℚ) * (56*q)^t * (1-56*q)^(10-t) *
        (floorCoeff t : ℚ) = (coefficientScale : ℚ)*floorSeries q := by
  norm_num [sum_range_succ, Nat.choose, floorCoeff, coefficientScale, floorSeries]
  ring

theorem normalizedBottom (m : ℕ) (hm : 0 < m) :
    ∑ t ∈ range 11, ((10:ℕ).choose t : ℚ)*(56/(m:ℚ))^t*(1-56/(m:ℚ))^(10-t)*
      (floorCoeff t : ℚ) =
      (coefficientScale:ℚ)*(bottom m (potential m):ℚ)/(3*(m:ℚ)^11) := by
  have eqn := floorBernsteinExpansion (1/(m:ℚ))
  rw [floorSeriesAt m hm] at eqn
  simpa only [mul_one_div, mul_div_assoc] using eqn

end A402155Cert

namespace A402155Cert
open Finset

def signedGain (g : ℕ) (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  match g with
  | 0 => f x (y-1)-f x y
  | 1 => f x (y-1)+f (x+1) y-2*f x y
  | _ => f x y - f (x-1) y

def numericChoose (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => numericChoose a k * (a-k) / (k+1)

theorem evalNumericChoose (a k : ℕ) : (a.choose k : ℚ) = numericChoose a k := by
  induction k with
  | zero => simp [numericChoose]
  | succ k ih =>
    rw [numericChoose,← ih,eq_div_iff (by positivity)]
    by_cases h : k≤a
    · have eqn := Nat.choose_succ_right_eq a k
      exact_mod_cast (by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using
        (congrArg (fun n : ℕ => (n:ℚ)) eqn) : (a.choose (k+1):ℚ)*(k+1)=(a.choose k:ℚ)*(a-k))
    · simp [Nat.choose_eq_zero_of_lt (by omega : a<k),Nat.choose_eq_zero_of_lt (by omega : a<k+1)]

def normalGain0 (X Y q : ℚ) : ℚ :=
  (X * (X * (X * (X * (X * (X * (X * (X * (X * -49590 + (Y * -285390 + (q * 142695 + 83187))) + (Y * (Y * 1785240 + (q * -1785240 + -2603664)) + (q * (q * 595080 + 1301832) + 777528))) + (Y * (Y * (Y * 2663640 + (q * -3995460 + -2329236)) + (q * 2329236 + 566496)) + (q * (q * (q * 665910 + -776412) + -283248) + -246372))) + (Y * (Y * (Y * (Y * -6248340 + (q * 12496680 + 18225648)) + (q * -27338472 + -16328088)) + (q * (q^2 * -6248340 + 16328088) + 6673716)) + (q * (q * (q * (q * 2915892 + 4556412) + -5442696) + -3336858) + -1205622))) + (Y * (Y * (Y * (Y * (Y * -3995460 + (q * 9988650 + 5823090)) + (q * (q * 13318200 + -11646180) + -2832480)) + (q * (q^2 * -29965950 + 4248720) + 3695580)) + (q * (q^2 * (q * 9322740 + 5823090) + -3695580) + -2502810)) + (q * (q * (q * (q * (q * 665910 + -2717442) + -708120) + 1231860) + 1251405) + 552195))) + (Y * (Y * (Y * (Y * (Y * (Y * 4165560 + (q * -12496680 + -18225648)) + (q * (q * -20827800 + 45564120) + 27213480)) + (q * (q * (q * 62483400 + 60752160) + -54426960) + -22245720)) + (q * (q^2 * (q * -29158920 + -136692360) + 33368580) + 12056220)) + (q * (q^2 * (q * (q * -4165560 + 42526512) + 27213480) + -12056220) + -3092040)) + (q * (q * (q * (q * (q * (q * 6149160 + 3037608) + -12699624) + -5561430) + 4018740) + 1546020) + 189972))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * 1141560 + (q * -3995460 + -2329236)) + (q * (q * -15981840 + 6987708) + 1699488)) + (q * (q * (q * 49943250 + 11646180) + -4248720) + -3695580)) + (q * (q * (q * (q * 7990920 + -34938540) + -5664960) + 7391160) + 5005620)) + (q * (q^2 * (q * (q * -63927360 + 16304652) + 12746160) + -7508430) + -3313170)) + (q * (q^2 * (q * (q * (q * 24543540 + 2329236) + -3965472) + -3695580) + 3313170) + 1546956)) + (q * (q * (q * (q * (q * (q * (q * 142695 + -3438396) + -283248) + 1724604) + 1251405) + -1104390) + -773478) + -232875))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * -446310 + (q * 1785240 + 2603664)) + (q * (q * 8331120 + -9112824) + -5442696)) + (q * (q * (q * -31241700 + -36451296) + 16328088) + 6673716)) + (q * (q * (q * (q * -6248340 + 113910300) + 27213480) + -16684290) + -6028110)) + (q * (q * (q * (q * (q * 66648960 + 18225648) + -81640440) + -22245720) + 12056220) + 3092040)) + (q * (q^2 * (q * (q * (q * -38382660 + -145805184) + 38098872) + 50052870) + -4638060) + -569916)) + (q * (q^2 * (q * (q * (q * (q * -446310 + 55978776) + 5442696) + -15572004) + -6028110) + 569916) + -122616)) + (q * (q * (q * (q * (q * (q * (q * (q * 6198750 + 325458) + -8034456) + -1112286) + 2813118) + 773010) + -189972) + 61308) + 161880))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * -31710 + (q * 142695 + 83187)) + (q * (q * 1141560 + -332748) + -80928)) + (q * (q * (q * -4661370 + -1552824) + 283248) + 246372)) + (q * (q * (q * (q * -6126372 + 5823090) + 1132992) + -739116) + -500562)) + (q * (q * (q * (q * (q * 27302310 + 1164618) + -3540600) + -1231860) + 1251405) + 552195)) + (q * (q * (q * (q * (q * (q * -3551520 + -12422592) + -566496) + 3695580) + 1668540) + -1104390) + -515652)) + (q * (q^2 * (q * (q * (q * (q * -24400845 + 7154082) + 4531968) + -1724604) + -3754215) + 773478) + 232875)) + (q * (q^2 * (q * (q * (q * (q * (q * 10178910 + 83187) + -1739952) + -246372) + 1167978) + 552195) + -232875) + 2040)) + (q * (q^2 * (q^2 * (q^2 * (q^2 * 6342 + -20232) + 166854) + -257826) + -2040))))

def normalGain1 (X Y q : ℚ) : ℚ :=
  (X * (X * (X * (X * (X * (X * (X * (X * (X * -81300 + (Y * 160920 + -242271)) + (Y * (Y * 2926800 + -3269160) + (q^2 * 214560 + 858456))) + (Y * (Y * (Y * -1501920 + 6783588) + (q^2 * 4165560 + -4876200)) + (q^2 * -3814020 + 865914))) + (Y * (Y * (Y * (Y * -10243800 + 22884120) + (q^2 * 15981840 + -18027576)) + (q^2 * -4658472 + 8151948)) + (q^2 * (q^2 * 2116800 + -4876200) + -1706184))) + (Y * (Y * (Y * (Y * (Y * 2252880 + -16958970) + (q^2 * -28337400 + 24381000)) + (q^2 * 91128240 + -12988710)) + (q^2 * (q^2 * 15571080 + -27213480) + 3525300)) + (q^2 * (q^2 * -7273854 + 6793290) + -220815))) + (Y * (Y * (Y * (Y * (Y * (Y * 6829200 + -22884120) + (q^2 * -60782400 + 30045960)) + (q^2 * 91808640 + -27173160)) + (q^2 * (q^2 * 32104800 + -11329920) + 17061840)) + (q^2 * (q^2 * 37868040 + 4927440) + -5300820)) + (q^2 * (q^2 * (q^2 * 5768640 + -12133128) + 2350200) + 705624))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * -643680 + 6783588) + (q^2 * 21508200 + -14628600)) + (q^2 * -125046180 + 12988710)) + (q^2 * (q^2 * -87816960 + 103188960) + -7050600)) + (q^2 * (q^2 * 225899604 + -66737160) + 1324890)) + (q^2 * (q^2 * (q^2 * 26328780 + -20293560) + 12056220) + 977040)) + (q^2 * (q^2 * (q^2 * -4740228 + 5061462) + -2650410) + -294183))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * -731700 + 3269160) + (q^2 * 18985680 + -6009192)) + (q^2 * -50426712 + 8151948)) + (q^2 * (q^2 * -76834800 + 35710920) + -8530920)) + (q^2 * (q^2 * 53940600 + -32100600) + 5300820)) + (q^2 * (q^2 * (q^2 * 29920680 + 25069464) + 10011240) + -2116872)) + (q^2 * (q^2 * (q^2 * 55313280 + -14093772) + -2208780) + 343134)) + (q^2 * (q^2 * (q^2 * (q^2 * 6167040 + -7953528) + 2312556) + 325680) + 163920))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * 17880 + -242271) + (q^2 * -1238760 + 696600)) + (q^2 * 10597608 + -865914)) + (q^2 * (q^2 * 15951096 + -15195096) + 705060)) + (q^2 * (q^2 * -79331994 + 15452430) + -220815)) + (q^2 * (q^2 * (q^2 * -39157140 + 41160840) + -6368940) + -325680)) + (q^2 * (q^2 * (q^2 * 85047030 + -27307182) + 3092040) + 294183)) + (q^2 * (q^2 * (q^2 * (q^2 * 10228500 + -2517480) + 2373600) + -189972) + -159840)) + (q * (q * (q * (q * (q * (q * (q * (q * (q * 3171 + -36162) + -10116) + 158898) + 83427) + -154602) + -128913) + -20436) + -1020))))

def normalGain2 (X Y q : ℚ) : ℚ :=
  (X * (X * (X * (X * (X * (X * (X * (X * (X * -31710 + (Y * 446310 + (q * 142695 + -325458))) + (Y * (Y * 1141560 + (q * -1785240 + -665496)) + (q * (q * -380520 + 1301832) + 80928))) + (Y * (Y * (Y * -4165560 + (q * -3995460 + 9112824)) + (q * (q * 4165560 + 2329236) + -5442696)) + (q * (q * (q * 665910 + -3037608) + -283248) + 1112286))) + (Y * (Y * (Y * (Y * -3995460 + (q * 12496680 + 4658472)) + (q * (q * 15981840 + -27338472) + -1699488)) + (q * (q * (q * -6248340 + -4658472) + 16328088) + 1478232)) + (q * (q * (q * (q * -799092 + 4556412) + 566496) + -3336858) + -500562))) + (Y * (Y * (Y * (Y * (Y * 6248340 + (q * 9988650 + -22782060)) + (q * (q * -41655600 + -11646180) + 27213480)) + (q * (q * (q * -29965950 + 91128240) + 4248720) + -16684290)) + (q * (q * (q * (q * 6248340 + 5823090) + -27213480) + -3695580) + 6028110)) + (q * (q * (q * (q * (q * 665910 + -4556412) + -708120) + 5561430) + 1251405) + -773010))) + (Y * (Y * (Y * (Y * (Y * (Y * 2663640 + (q * -12496680 + -4658472)) + (q * (q * -39954600 + 45564120) + 2832480)) + (q * (q * (q * 62483400 + 31056480) + -54426960) + -4927440)) + (q * (q * (q * (q * 61263720 + -136692360) + -11329920) + 33368580) + 5005620)) + (q * (q * (q * (q * (q * -4165560 + -4658472) + 27213480) + 4927440) + -12056220) + -2208780)) + (q * (q * (q * (q * (q * (q * -380520 + 3037608) + 566496) + -5561430) + -1668540) + 1546020) + 515652))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * -1785240 + (q * -3995460 + 9112824)) + (q * (q * 37490040 + 6987708) + -16328088)) + (q * (q * (q * 49943250 + -136692360) + -4248720) + 16684290)) + (q * (q * (q * (q * -95807880 + -34938540) + 108853920) + 7391160) + -12056220)) + (q * (q * (q * (q * (q * -63927360 + 209594952) + 12746160) + -66737160) + -7508430) + 4638060)) + (q * (q * (q * (q * (q * (q * 1785240 + 2329236) + -16328088) + -3695580) + 12056220) + 3313170) + -569916)) + (q * (q * (q * (q * (q * (q * (q * 142695 + -1301832) + -283248) + 3336858) + 1251405) + -1546020) + -773478) + -61308))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * -285390 + (q * 1785240 + 665496)) + (q * (q * 10654560 + -9112824) + -566496)) + (q * (q * (q * -31241700 + -13975416) + 16328088) + 1478232)) + (q * (q * (q * (q * -70586460 + 113910300) + 8497440) + -16684290) + -2502810)) + (q * (q * (q * (q * (q * 66648960 + 35714952) + -81640440) + -9854880) + 12056220) + 2208780)) + (q * (q * (q * (q * (q * (q * 68303340 + -145805184) + -13029408) + 50052870) + 10011240) + -4638060) + -1546956)) + (q * (q * (q * (q * (q * (q * (q * -446310 + -665496) + 5442696) + 1478232) + -6028110) + -2208780) + 569916) + 465750)) + (q * (q * (q * (q * (q * (q * (q * (q * -31710 + 325458) + 80928) + -1112286) + -500562) + 773010) + 515652) + 61308) + 2040))) + (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * (Y * 49590 + (q * 142695 + -325458)) + (q * (q * -2380320 + -332748) + 777528)) + (q * (q * (q * -4661370 + 12150432) + 283248) + -1112286)) + (q * (q * (q * (q * 22077468 + 5823090) + -16328088) + -739116) + 1205622)) + (q * (q * (q * (q * (q * 27302310 + -80496612) + -3540600) + 16684290) + 1251405) + -773010)) + (q * (q * (q * (q * (q * (q * -35605620 + -12422592) + 41727336) + 3695580) + -8037480) + -1104390) + 189972)) + (q * (q * (q * (q * (q * (q * (q * -24400845 + 77892948) + 4531968) + -25582578) + -3754215) + 3092040) + 773478) + 61308)) + (q * (q * (q * (q * (q * (q * (q * (q * 49590 + 83187) + -777528) + -246372) + 1205622) + 552195) + -189972) + -232875) + -161880)) + (q * (q * (q * (q * (q * (q * (q * (q * (q * 3171 + -36162) + -10116) + 158898) + 83427) + -154602) + -128913) + -20436) + -1020))))

def normalGain (g : ℕ) (X Y q : ℚ) : ℚ :=
  match g with | 0 => normalGain0 X Y q | 1 => normalGain1 X Y q | _ => normalGain2 X Y q

end A402155Cert

namespace A402155Cert
open Finset
theorem expandRange1 (F : ℕ → ℚ) : ∑ i ∈ range 1, F i = F 0 := by
  simp [sum_range_succ]

theorem expandRange2 (F : ℕ → ℚ) : ∑ i ∈ range 2, F i = F 0 + F 1 := by
  simp [sum_range_succ]

theorem expandRange3 (F : ℕ → ℚ) : ∑ i ∈ range 3, F i = F 0 + F 1 + F 2 := by
  simp [sum_range_succ]

theorem expandRange4 (F : ℕ → ℚ) : ∑ i ∈ range 4, F i = F 0 + F 1 + F 2 + F 3 := by
  simp [sum_range_succ]

theorem expandRange5 (F : ℕ → ℚ) : ∑ i ∈ range 5, F i = F 0 + F 1 + F 2 + F 3 + F 4 := by
  simp [sum_range_succ]

theorem expandRange6 (F : ℕ → ℚ) : ∑ i ∈ range 6, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [sum_range_succ]

theorem expandRange7 (F : ℕ → ℚ) : ∑ i ∈ range 7, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := by
  simp [sum_range_succ]

theorem expandRange8 (F : ℕ → ℚ) : ∑ i ∈ range 8, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 := by
  simp [sum_range_succ]

theorem expandRange9 (F : ℕ → ℚ) : ∑ i ∈ range 9, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 := by
  simp [sum_range_succ]

theorem expandRange10 (F : ℕ → ℚ) : ∑ i ∈ range 10, F i = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 := by
  simp [sum_range_succ]

def coordRow0_0 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -45216935710847496232140940844728320000 + -90433871421694992464281881689456640000)) + (q^8 * (q * (q * -203476210698813733044634233801277440000 + 348084847857705763567935308949356544000) + 1510074538510666459314407553103822848000))) + (q^7 * (q * (q * (q * 1627809685590509864357073870410219520000 + 6275768448202352647342962847028084736000) + 3840008695077656887208027556044341248000) + -4400578917930017900099205312741900288000))) + (q^6 * (q * (q * (q * (q * 6646889549494581946124718304175063040000 + -800249927110389728018367220618887168000) + -35889071158576638565709216955236352000000) + -16550955609678106845999393176272502784000) + -2297858793846088391304349163351703552000))) + (q^5 * (q * (q * (q * (q * (q * -8735911979335736272049629771201511424000 + -70324432806544798620103523901036822528000) + -74901165270236526851314091528074297344000) + 58161316660251118014432350633359048704000) + 5591200297392127346298063490394357760000) + 24969553357860785040422221960898936832000))) + (q^4 * (q * (q * (q * (q * (q * (q * -38931781647039694255873350067311083520000 + -67293041524504723296545847262895407104000) + 117403707368868471995071821959682588672000) + 198269974644053504107601105340837396480000) + 42701235666556423257049523267882188800000) + 44945527150187636307973657780216135680000) + -34956712488928652586163794244062412800000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -5064296799614919577999785374609571840000 + 102623638609566589806142859882532962304000) + 210102438204837795273937642668907560960000) + -13570111471664462365911818464055525376000) + -7148040355409982531138465817889341440000) + -118188557015131269387571200780392202240000) + -62428375143232510365581926518887546880000) + 14970099669249589613491323938474557440000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 34794432029497148350632453980018442240000 + 134522069214952954451784432743501266944000) + 6650200609876814298261300810155556864000) + -238389913625619693035990275441815453696000) + -77550813535055325162452888209909088256000) + -187271650183955887803166664706742026240000) + 11227574751937192210118492953855918080000) + 24369622583875452616667096352099926016000) + 3828946160002136392860220888776179712000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * 14514636363182046290517242011157790720000 + 28274235457108759351377280245763670016000) + -48816297906258358885380864665079250944000) + -95761376132418429047785088805626707968000) + -31429004378017004271796941451067129856000) + -40783934923877505467903287453399646208000) + 34956712488928652586163794244062412800000) + 1914473080001068196430110444388089856000) + 1649943311453132848794642198502047744000) + -4358005697098007088131157380548263936000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * -8839119528149350907252717031260160000000 + -17417627803655320516685352865055637504000) + -1693423437712835209409919447579230208000) + -2229532881152270396051770629087559680000) + 12923539235989880154889045487420178432000) + 14992956252740891238124089222006571008000) + -3582704224960716943653551367782400000000) + -36019545760202073630522868676689920000) + -1779840402546783201026331854959017984000) + 804142775880197790607889288373731328000))
def coordRow0_1 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -636416606026753265322195626250731520000 + -1272833212053506530644391252501463040000)) + (q^8 * (q * (q * -917856738516503196931708634592706560000 + -1378633141476465875659841559878172672000) + 914160671113081036407151418614480896000))) + (q^7 * (q * (q * (q * 23516998868315875954271236081456250880000 + 27492735371930313291853281402034323456000) + -22381125487266957260842381665481261056000) + 33402798484271839945071999712550191104000))) + (q^6 * (q * (q * (q * (q * 33882157892787897375326378640392847360000 + -5257501878559547422827449845026914304000) + -49733358963597736478310758899009978368000) + 142112816310461724654642085097449193472000) + -101015472837768342165314451215562571776000))) + (q^5 * (q * (q * (q * (q * (q * -132979115076832678356136984956591144960000 + -135396574162883485224230189032349368320000) + 209624516155867513128331702658389770240000) + -212032991744757224467372163500867584000000) + -177474761522760023562762194104457625600000) + 81192077327939011961917392968346501120000))) + (q^4 * (q * (q * (q * (q * (q * (q * -167772199581755662377411527451617525760000 + 104340804146919463199477886446638989312000) + 231205032376137636839993607373920927744000) + -925944623789195411716603142482836848640000) + 698716559939140019601033099501486735360000) + -69030732213942804474830903366658293760000) + 36561293417574044011113060611276144640000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 45819300584777906444482262120068546560000 + 272877422335680117137600268108419825664000) + -166388741018946950903289069526434447360000) + -443620002420184643202688413153871527936000) + 959761801052518051431781345069168066560000) + -404636347493823308763341937159532707840000) + 225046870739341397661563985940866662400000) + -79070688641183167744176740880844062720000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 65916538755212174360632799098338017280000 + 53534173943918270871622960977285218304000) + -98697371230319251848544587299885678592000) + 148676638456206709942125770971224735744000) + 6387300704385249139468258836593246208000) + -32138974436514174930706216673995653120000) + 111188487691531903213544348504964464640000) + -107517420077352334246979623695924854784000) + 32927135143159204675342178000685760512000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * 20237226723338882246018141533444767744000 + -23309107910440752418377825173014315008000) + -14972700605570516319045641979348123648000) + 136789016222853292227405390190812856320000) + -152265408680679061866825412769860288512000) + 52836365829434907159902709093507268608000) + -3691832326189072632289494168250613760000) + -16137838798085651447831551851928485888000) + 10880383975939805001584854471456849920000) + -3508474871275321886452027280219701248000)))
def coordRow0_2 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * 3255619371181019728714147740820439040000 + 6511238742362039457428295481640878080000)) + (q^8 * (q * (q * 47033997736631751908542472162912501760000 + 51785908394964842956281532838917963776000) + -84564174156597321721606822973814079488000))) + (q^7 * (q * (q * (q * -18423355977974710981365822811464007680000 + -182890347284220106309692059874553233408000) + -199675113380010992791837516935670530048000) + 184824314553060751804166623135159812096000))) + (q^6 * (q * (q * (q * (q * -787331658192734357240522451161658163200000 + -671309792357185599524343593345168179200000) + 1536695463983814570492530901186993192960000) + -505555286237811992972178196088330649600000) + 68935763815382651739130474900551106560000))) + (q^5 * (q * (q * (q * (q * (q * -545025179364801309418310865829138268160000 + 1184032112630119605574800340944609607680000) + 2159898629043333611939434480315567964160000) + -3697442135159155600374544342724231823360000) + 1908485450807524296380327754503364280320000) + -499391067157215700808444439217978736640000))) + (q^4 * (q * (q * (q * (q * (q * (q * 1205048105888786486240787860880799825920000 + 1683286733299025638290546542939392180224000) + -2260796957078121268405901159769153994752000) + -340399081029367348654925498167968399360000) + 1686218074089825855407682524939456348160000) + -1513651253737519779238692608982751641600000) + 419480549867143831033965530928748953600000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 776431082737461042287923811899209154560000 + -552899394296444762543621364664082890752000) + -1468057952274180290317951501631351685120000) + 3695955186709051068405734282751658426368000) + -3195168392098618074229203924849902223360000) + 873620201795836592770190405273313607680000) + 155202490353950798126813195445668413440000) + -89820598015497537680947943630847344640000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 123946337017024853829732988796471869440000 + -460955225887737971730734245589079293952000) + -221059122016665838302277129668359356416000) + 1357842180543828646998754280438878961664000) + -1490279205734826075144622873718663675904000) + 931540786399305096593235102235424194560000) + -402635466004699874571037369301320335360000) + 109402132114615430255019289057488273408000) + -7657892320004272785720441777552359424000)))
def coordRow0_3 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (q^9 * (q * 35639329937498182858042955070040965120000 + 71278659874996365716085910140081930240000)) + (q^8 * (q * (q * -98186030571909694334862442461564764160000 + -215569435237194090434275064714033627136000) + -38394748186749403529100359581808197632000))) + (q^7 * (q * (q * (q * -2027431573304683378739303859655960166400000 + -2200162663319363773153829651878363791360000) + 3208358989315928369473476139178860216320000) + -1002083954528155198352159991376505733120000))) + (q^6 * (q * (q * (q * (q * -472819422582779885103981854014518067200000 + 3403674591193602923926598419868213575680000) + 4924178199894258912854464917390596505600000) + -6538742617270449529176174164652180111360000) + 2020309456755366843306289024311251435520000))) + (q^5 * (q * (q * (q * (q * (q * 8962838711023873774133544941157970083840000 + 7373395745108970695254926871441723883520000) + -17747480772360256633976875106965735342080000) + 7608975381262675410922444323693873070080000) + 1302467972488528461883580630446878228480000) + -974304927935268143543008715620158013440000))) + (q^4 * (q * (q * (q * (q * (q * (q * 4089467577673906735389774653908058112000000 + -5920615487446835905465232622056367980544000) + -11865335494476323334484785887650730999808000) + 24470949245054881307958797828916321976320000) + -14633057336102302474235020611873480376320000) + 3410530796226951031699652055507822182400000) + -219367760505444264066678363667656867840000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -800942426405836463372204399001474170880000 + -2454927199338956640794126903317490565120000) + 1575622035202500829341553660179001638912000) + 2936409125895698738704184542396975939584000) + -5074881754869933070031664301609435791360000) + 3674191047806808152080234306347875696640000) + -1289054841212970457391059033739231232000000) + 158141377282366335488353481761688125440000)))
def coordRow0_4 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (q^9 * (q * -136736013589602828605994205114458439680000 + -273472027179205657211988410228916879360000)) + (q^8 * (q * (q * -2480199830223898042997562816988604006400000 + -3691937048098836260171023289369996820480000) + 2536925224697919651648204689214422384640000))) + (q^7 * (q * (q * (q * 2104294375015016725314574963603144704000000 + 7513408938462941172859361808056875745280000) + 4761397231335207926418757530349574553600000) + -3696486291061215036083332462703196241920000))) + (q^6 * (q * (q * (q * (q * 31296958947745114788760352912822815948800000 + 30765732420019756211967055653312386826240000) + -54403728214898995627943879795175818526720000) + 18091670889191606295892058249578036592640000) + -827229165784591820869565698806613278720000))) + (q^5 * (q * (q * (q * (q * (q * 7227582805987796944094040903420739584000000 + -23632799740121261761972717455734042787840000) + -40123762357957951185554017621062199541760000) + 59568865369047023259262644812906873487360000) + -23572769445377346838119700672887694295040000) + 2996346402943294204850666635307872419840000))) + (q^4 * (q * (q * (q * (q * (q * (q * -14871593826178744918322183836908210094080000 + -12616549182002816339079335224273167974400000) + 30695574900590464568276752098685700014080000) + -11521874118934681741886361276122136576000000) + -6115243620787473938060787260573771366400000) + 4975912363345575845563402649205819310080000) + -838961099734287662067931061857497907200000)))
def coordRow0_5 (b q : ℚ) : ℚ := (b * (b * (b * (b * (q^9 * (q * -1069179898124945485741288652101228953600000 + -2138359796249890971482577304202457907200000)) + (q^8 * (q * (q * 4698440883230250458817132951520464076800000 + 9780829248327994952925269498859010129920000) + 767894963734988070582007191636163952640000))) + (q^7 * (q * (q * (q * 53022396944218031575101111467633541120000000 + 68566836740768509428415657990777869434880000) + -68943410568166176253460169940719391211520000) + 12025007454337862380225919896518068797440000))) + (q^6 * (q * (q * (q * (q * -7439629272978295811854992181771527782400000 + -60612086553775267104253126618121030860800000) + -57729505105509307000348331090622944378880000) + 61411373449989987391557039764132258119680000) + -12121856740532201059837734145867508613120000))) + (q^5 * (q * (q * (q * (q * (q * -71575611170355810648030148264812525649920000 + -64636614227171046479226430987291664056320000) + 132811849546490808481598148147496542535680000) + -49397124631852253016924685163790807859200000) + -950477613407873282028029863280529899520000) + 1948609855870536287086017431240316026880000)))
def coordRow0_6 (b q : ℚ) : ℚ := (b * (b * (b * (q^9 * (q * 2734720271792056572119884102289168793600000 + 5469440543584113144239768204578337587200000)) + (q^8 * (q * (q * 42592556740186122344866217629077995520000000 + 69963562132184726779843207122869456732160000) + -30443102696375035819778456270573068615680000))) + (q^7 * (q * (q * (q * -39449051413575574818730305439597068288000000 + -101030708848953560182587903739206146457600000) + -33175753170421175982004588331914431037440000) + 22178917746367290216499994776219177451520000))) + (q^6 * (q * (q * (q * (q * -161539952327228605670245225822733048217600000 + -187004544632879076817458226101035603066880000) + 241620427116734504459511690093361574707200000) + -60233356687058937352235956292192210780160000) + 1654458331569183641739131397613226557440000)))
def coordRow0_7 (b q : ℚ) : ℚ := (b * (b * (q^9 * (q * 12830158777499345828895463825214747443200000 + 25660317554998691657790927650429494886400000)) + (q^8 * (q * (q * -44598966930133842185622102322857797222400000 + -91501618751472648582990226220624086302720000) + -4607369782409928423492043149816983715840000))) + (q^7 * (q * (q * (q * -189091547572558416868452080889220615372800000 + -272784078153406690473552575618889736519680000) + 198773026529082424146477252422584919654400000) + -24050014908675724760451839793036137594880000)))
def coordRow0_8 (b q : ℚ) : ℚ := (b * (q^9 * (q * -16408321630752339432719304613735012761600000 + -32816643261504678865438609227470025523200000)) + (q^8 * (q * (q * -110845431035370936347523362908585485926400000 + -191247759374366836875268269546597903237120000) + 60886205392750071639556912541146137231360000)))
def coordRow0_9 (b q : ℚ) : ℚ := (q^9 * (q * -25660317554998691657790927650429494886400000 + -51320635109997383315581855300858989772800000))
def coordRow1_0 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * 25496020514347311025880795405352960000 + 50992041028694622051761590810705920000)) + (q^8 * (q * (q * 229464184629125799232927158648176640000 + 1156830596569017263347611130184859648000) + 1395804454621531329763513625777012736000))) + (q^7 * (q * (q * (q * -848555474702337687096260835000975360000 + 3886106869081449944861532833106100224000) + 6580232000559253120553363513234423808000) + -9172407272825995035109490985963356160000))) + (q^6 * (q * (q * (q * (q * -10223219769326712062021799473106124800000 + -12866164634121016709338858704202629120000) + -16942875645826167793473737966852505600000) + -56937824236890980927642407215455797248000) + 14538053345781968636248059372575391744000))) + (q^5 * (q * (q * (q * (q * (q * -11136661760666905456104731433058172928000 + -54956723552945120890737784457571336192000) + -80768826275977682607403861777506631680000) + 12810107611835780608049740928532873216000) + 91593889020828303141507727919067168768000) + 8731137892272982648038743367229636608000))) + (q^4 * (q * (q * (q * (q * (q * (q * 55115551782753289844390284821968977920000 + -23891431029990337605189574044583723008000) + -24220945705859321610844195841309147136000) + 476558953001038583997670437254709903360000) + -1150743207778427292946633215442944000000) + 21607171539703831445722687137707458560000) + -44097035843322163588942059396881448960000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 111936000212450871188152135449449594880000 + 9491261532063812346288190812529360896000) + 76357809389917629902119564327048445952000) + 673520331558625839373255278281034301440000) + -617268666834899334954661399223536189440000) + 24141565813801565116985765633332346880000) + -155724645431799998258326452138147840000000) + 41326995882977312194883570898755911680000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 23769563474216390256782645839968337920000 + -55092169022999695481627287434773397504000) + 77171372004249605004619901520033349632000) + 152410658996206603577995338361671254016000) + -743722460468106008862112169306124976128000) + 48373693834698555162565138051686727680000) + -166030427817892969230213939421878681600000) + 117663676943143203612245278640484384768000) + -12634621411577465944810868111566700544000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * -51331189435804933262857535350930145280000 + -25873549843614455135386841035573297152000) + 50756912962998215071354457918313332736000) + -240815115630652206050552748685305839616000) + -48233371609042242998761288747846729728000) + -7405019708486806636498652251042086912000) + -54453510820538459331912883496980316160000) + 84989470023626748058447597624419680256000) + -25694008236066274490461301273297682432000) + -849530825822685201679130100328562688000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * -20241748416909966995641355627529240576000 + 14454596657155391171348074735400386560000) + -2182587691701859759944720990030790656000) + -139134932448655450701270938155436998656000) + 149711541607020705886872768941905674240000) + -36665266702574247265221119794552504320000) + 14985461449395062968171514867384057856000) + 11556537584409137490417017666251259904000) + -6518049088781308068024470351822979072000) + -612695895665670070751975993612697600000) + 479487744189787366383703831175233536000))
def coordRow1_1 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -1043369027424380731411464093853286400000 + -2086738054848761462822928187706572800000)) + (q^8 * (q * (q * -9264808957911549048223421385418997760000 + -12032239426223891740985636849115463680000) + 12994756979198412710922411843445063680000))) + (q^7 * (q * (q * (q * 1171448029806856988477717619765411840000 + 28283283122106719848494685930710368256000) + 53180147154366869065267282644037533696000) + 2598746058761714644377562523356889088000))) + (q^6 * (q * (q * (q * (q * 177043168652006248359842544197000232960000 + 194556676037505204158746532341824356352000) + -214952807992056493320094769181666312192000) + 150811716281493747346994412747535417344000) + -114802625600844872513140546195672793088000))) + (q^5 * (q * (q * (q * (q * (q * 405568962834818754615146009677371801600000 + -17646283473539947718303533132708577280000) + -1015499909188535261439526735957469429760000) + 888095054100162358860616927251372441600000) + -689064006132332423527409370180574248960000) + 206039844117242937164028502772841185280000))) + (q^4 * (q * (q * (q * (q * (q * (q * -26659426175267092016920819082943528960000 + -816369914416259545350609678417254154240000) + -621471146806859823445534683752111800320000) + 1204761232879442169013036926964712079360000) + -840577444766358297638068444363531223040000) + 685215219277171639008955519236581621760000) + -103265556538140566333542116364973506560000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -810470580166241841357802522025341747200000 + -604107740825355400943489102545070063616000) + 1141424463614702842741125514683620524032000) + -1181635495257482540334109501170061934592000) + 1237115597355033086747460106398549934080000) + 40226945266322209673020274499680993280000) + -62294649371205916918825377246342021120000) + -34160389633434398903702769065420390400000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * -674450936307399516225699927313329684480000 + 486781317199207096485496737372265512960000) + 1286426834620598317309195393256046723072000) + -3017261798145179979582747341018433060864000) + 2815512215600728807222050356653650345984000) + -1148214652777484271369254420048951377920000) + 366309283541399073548847531595325767680000) + -172009253184218995661524940937989455872000) + 40585027463163477461062619778238119936000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * -108330281123334585698639651417358336000000 + 425166123941141162411898150833142890496000) + 269470306979516698806089049480269660160000) + -1232857992933349799691170798391854628864000) + 1163976737556456042824035587433426845696000) + -648106672601822610357304228337751687168000) + 317904019130962954098468467323825029120000) + -161471752183495043012399385693734830080000) + 49286408590554278918581895559420837888000) + -7866480568373328974583184660767965184000)))
def coordRow1_2 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -1835713477033006393863417269185413120000 + -3671426954066012787726834538370826240000)) + (q^8 * (q * (q * 45578671196534276201998068371486146560000 + 52074817663665675170617755221215936512000) + -78165049458805754466756763043512713216000))) + (q^7 * (q * (q * (q * 418336309000167720504904692815489925120000 + 329287573060751510680168447788095373312000) + -822149537149821964921982564980538474496000) + 385241105458691791474598621410460958720000))) + (q^6 * (q * (q * (q * (q * 385499830176931342711317626528936755200000 + -332326510480406906248130428742192332800000) + -1282530768903235424320698247924332625920000) + 1630172345343877988497945340762967244800000) + -436141600373459059087441781177261752320000))) + (q^5 * (q * (q * (q * (q * (q * -2614477958990225134854726473477542379520000 + -2230336433584051436136183623820603555840000) + 4544183456777646910346668344215894753280000) + -2630367968768770906643218704503930880000000) + 464174731600331387432656365532112486400000) + -174622757845459652960774867344592732160000))) + (q^4 * (q * (q * (q * (q * (q * (q * -5211082352028734605106115010020381818880000 + 88013837066458004877860224553491365888000) + 11311367064017708203983888078226279366656000) + -14745675739870533325801503033310020894720000) + 7846435391707871150756830259574944563200000) + -2731764187883361223317014278926583726080000) + 529164430119865963067304712762577387520000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -2029596339449159941368756329069873725440000 + 3558400391521051247294647194375356940288000) + 5953846521465387598894816171148596740096000) + -12777493923742139399376661894431674204160000) + 8979164035407711489272707244288460718080000) + -4343452089468569051236035142891780177920000) + 1553941211819643387551211411018728079360000) + -247961975297863873169301425392535470080000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 671764357313537033294412400949156904960000 + 1372500826644358845617857973976299470848000) + -433016113375440194593863085415674675200000) + -562180185323591479637816714011185512448000) + 364567118214803608597520013862033686528000) + -632495309515935066890673204923832729600000) + 544844226064842099475962752130204303360000) + -167006574619417609417085019150127988736000) + 25269242823154931889621736223133401088000)))
def coordRow1_3 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (q^9 * (q * 58428665535765320959041989255784038400000 + 116857331071530641918083978511568076800000)) + (q^8 * (q * (q * 466221942267671328567647223493385256960000 + 659553987972175990205923798274424176640000) + -545779793126333333858741297424692674560000))) + (q^7 * (q * (q * (q * -1256431912950820693316668606598086656000000 + -2118599695894345245778163288278868951040000) + 749547069133166562044684411984255385600000) + -77962381762851439331326875700706672640000))) + (q^6 * (q * (q * (q * (q * -11130552982597360496348866034427494400000000 + -9377628335344840979768426605474354298880000) + 19832413914293680275076977854202941276160000) + -10721056434803710776431860683159927521280000) + 2296052512016897450262810923913455861760000))) + (q^5 * (q * (q * (q * (q * (q * -10836900427395469842672795224957465395200000 + 1905787834945721038941918286452589854720000) + 28325915206234414791167384218565880053760000) + -30297171175091335607634074091872782909440000) + 13502467278069497791378213816294032015360000) + -2472478129406915245968342033274094223360000))) + (q^4 * (q * (q * (q * (q * (q * (q * 10048436848560437448771627126402475622400000 + 13261646926343357403933584611552757022720000) + -13347177006114715716938942386968880742400000) + 3193112197934117037565160323655349043200000) + 3406442535004610186363877934945240350720000) + -3063554768590271916289083911351933337600000) + 619593339228843398001252698189841039360000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 10369554777968619193356779147884033474560000 + 1575590669963841232951546653804519751680000) + -20259551894472402951126598257257245310976000) + 26812890179250427608265345407884772507648000) + -15916690765114225509778878429231316992000000) + 4970994796999592152959931003308123095040000) + -933739561497320092296958671032470732800000) + 68320779266868797807405538130840780800000)))
def coordRow1_4 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (q^9 * (q * 77099966035386268542263525305787351040000 + 154199932070772537084527050611574702080000)) + (q^8 * (q * (q * -3120220101968987914831201728818105548800000 + -5067964462055889512661052011983520399360000) + 2344951483764172634002702891305381396480000))) + (q^7 * (q * (q * (q * -17562665081964470533880599117334524723200000 + -19519831333873929122580966503564433162240000) + 27358586605523105975614477248104622981120000) + -7704822109173835829491972428209219174400000))) + (q^6 * (q * (q * (q * (q * 7330964891317684292433010032011693260800000 + 24343150014441136311654472592269215006720000) + 8740755881004998981314868922586308280320000) + -18626519562972318589999421580747126865920000) + 5233699204481508709049301374127141027840000))) + (q^5 * (q * (q * (q * (q * (q * 73650303125525585386010123726110064640000000 + 59810772980601003665594914598681743196160000) + -132580290923666410124734638566460704686080000) + 76256135366847972183704490111878540820480000) + -16561363461703373026172803736673410088960000) + 1047736547072757917764649204067556392960000))) + (q^4 * (q * (q * (q * (q * (q * (q * 33629815050931588402446442314839453859840000 + 576384771254753582235626944564392099840000) + -78052267042046496756817003395617138933760000) + 86981273902761684768537917320241086464000000) + -41825522138807819766095204589383429652480000) + 10408484634580552938570712624401355898880000) + -1058328860239731926134609425525154775040000)))
def coordRow1_5 (b q : ℚ) : ℚ := (b * (b * (b * (b * (q^9 * (q * -1752859966072959628771259677673521152000000 + -3505719932145919257542519355347042304000000)) + (q^8 * (q * (q * -10866438166061151942198214975983452160000000 + -16275078400858970545809016977719977574400000) + 10915595862526666677174825948493853491200000))) + (q^7 * (q * (q * (q * 50766964212964743669003184347320785305600000 + 82733049963256897843728064247801629900800000) + -37133982634768070352568647639475641384960000) + 935548581154217271975922508408480071680000))) + (q^6 * (q * (q * (q * (q * 166726089304340410210277683422580388659200000 + 165247218814883135341191850165372735979520000) + -277688205187637384165561317639598458798080000) + 110555271263865279635542998668214880174080000) + -13776315072101384701576865543480735170560000))) + (q^5 * (q * (q * (q * (q * (q * 15648317770923657674857227078212360601600000 + -38358462045016306468150519113941967175680000) + -80322339280273505937059280888883650232320000) + 98003306239653011273929645096641232896000000) + -37472332965102013000855030380842346086400000) + 4944956258813830491936684066548188446720000)))
def coordRow1_6 (b q : ℚ) : ℚ := (b * (b * (b * (q^9 * (q * -1541999320707725370845270506115747020800000 + -3083998641415450741690541012231494041600000)) + (q^8 * (q * (q * 58476960816503370523229536877899520409600000 + 102884212730421705242442856407966752440320000) + -28139417805170071608032434695664576757760000))) + (q^7 * (q * (q * (q * 169803619827799872171050249306849987788800000 + 213227459087689672639494630381590717399040000) + -229645094808298635916735819179590858833920000) + 46228932655043014976951834569255315046400000))) + (q^6 * (q * (q * (q * (q * -106449698072480960835667465945681703731200000 + -197005031166992450770357930945480564408320000) + 52096550539997797474502151651167903416320000) + 35381941963636202636046998144677293588480000) + -10467398408963017418098602748254282055680000)))
def coordRow1_7 (b q : ℚ) : ℚ := (b * (b * (q^9 * (q * 21034319592875515545255116132082253824000000 + 42068639185751031090510232264164507648000000)) + (q^8 * (q * (q * 74450624920613263878260912892595195084800000 + 116154462253646527724997347939708829696000000) + -65493575175160000063048955690963120947200000))) + (q^7 * (q * (q * (q * -214982130126790309126922923095093569126400000 + -364223085523065367657256802600842680074240000) + 130546800879876283921202164670280436285440000) + -1871097162308434543951845016816960143360000)))
def coordRow1_8 (b q : ℚ) : ℚ := (b * (q^9 * (q * 9251995924246352225071623036694482124800000 + 18503991848492704450143246073388964249600000)) + (q^8 * (q * (q * -159022560818757772136969306019963548467200000 + -289905703832345472665906177344262520176640000) + 56278835610340143216064869391329153515520000)))
def coordRow1_9 (b q : ℚ) : ℚ := (q^9 * (q * -42068639185751031090510232264164507648000000 + -84137278371502062181020464528329015296000000))
def coordRow2_0 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * 70712956225194807258021736250081280000 + 141425912450389614516043472500162560000)) + (q^8 * (q * (q * 839892816725566998366829860052008960000 + 1622650591506566431958212756440612864000) + -114270083889135129550893927326810112000))) + (q^7 * (q * (q * (q * 779254210888172177260813035409244160000 + -1918720990801529082310764744696397824000) + -9340373002603735441169924467640500224000) + -4771828354895977135010285673221455872000))) + (q^6 * (q * (q * (q * (q * -18769220618676888849896437292759777280000 + -58146224385020477525623742001447960576000) + -50215952431091788299024125390833582080000) + -9582816201702748780948576849989992448000) + 16835912139628057027552408535927095296000))) + (q^5 * (q * (q * (q * (q * (q * -59374088776999014436552687126214344704000 + -119720012276885343206031137228703399936000) + 44262409192490559285190129831240531968000) + 146366681886183679571697060920388747264000) + 99789841486512706143035759408783032320000) + -16238415465587802392383478593669300224000))) + (q^4 * (q * (q * (q * (q * (q * (q * 990879736868836854517578630829178880000 + 174404356195906047655889746853212717056000) + 531111718631639775932003200989105487872000) + 389766991328451719011370662337131315200000) + -37340098453604161411921236485021368320000) + -148186122399787730064362080447003361280000) + -9140323354393511002778265152819036160000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 185368303806867205069149023381288386560000 + 663740913660480410437922904519091421184000) + 644469139099188673701332100769514520576000) + -202563247827322131412100781480433680384000) + -790880396242714551088614678114085109760000) + -287147519350425561131559884316129361920000) + 46530579667147122451910651356989358080000) + 26356896213727722581392246960281354240000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * 198555628464497386942123452675265658880000 + 483239278271395605303355270373799100416000) + -99782937027266035579278079609490374656000) + -999045616008310542486134859971294134272000) + -922379060932389223241956420703509020672000) + 70842318584314582876381238809319178240000) + 219767397793439285173396112645302517760000) + 48383755351518982155104210472960786432000) + -16463567571579602337671089000342880256000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * 29923644036588017466299735347046645760000 + -51368162943406527861716040001045659648000) + -462769738311470792676033188827722940416000) + -581340273625891843958927031887198158848000) + -25232410484794440220505488966683721728000) + 457858011238641812166445826031658991616000) + 215246602572070645103087292884157726720000) + -10574547231873994211790677339591933952000) + -35001843867523680124976385249352089600000) + 3508474871275321886452027280219701248000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * -24844832472274242112073303405522583552000 + -110241922262802013304482658994874220544000) + -164664854970146419854648395524479123456000) + -25199864557936528418108693481542123520000) + 222074355586552826036269597454933950464000) + 226740255676352113890135107917446119424000) + 51193305587949489885510859210409115648000) + -26114953523756255992517961700928913408000) + -11960919014476375236048810570424516608000) + 5525150203979120218405513241894584320000) + -324655031690410424224185457198497792000))
def coordRow2_1 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -406952421397627466089268467602554880000 + -813904842795254932178536935205109760000)) + (q^8 * (q * (q * -3255619371181019728714147740820439040000 + -470940588319373620170665269225586688000) + 12080596308085331674515260424830582784000))) + (q^7 * (q * (q * (q * 1899111299855594841749919515478589440000 + 46080309678009850544303250517864218624000) + 69162147943842259071259604379217428480000) + -30804052425510125300694437189193302016000))) + (q^6 * (q * (q * (q * (q * 56973338995667845252497585464357683200000 + 135087721530485020935396876672168886272000) + -50130070198231715041279900080672866304000) + -191717890934599016978079670625214922752000) + -13787152763076530347826094980110221312000))) + (q^5 * (q * (q * (q * (q * (q * 93056453692924147245746056258450882560000 + -131002745701391661964533473634901032960000) + -672736371706367569537919218790097223680000) + -111478012971466639121301330423258808320000) + -6511880420730689138074919998303764480000) + 124847766789303925202111109804494684160000))) + (q^4 * (q * (q * (q * (q * (q * (q * -68368006794801414302997102557229219840000 + -756873290737983187897777573589095022592000) + -778213767914108839073150179111373635584000) + 889653690857612433151267878225523507200000) + 180759769763225198665091744708438261760000) + 429477642179358395636116850729853911040000) + -139826849955714610344655176976249651200000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -209580497019778145035973260815315763200000 + -672853516509348255236766990552073764864000) + 170304108421638826285636680319368167424000) + 1389846188630136839100120473774780841984000) + 256207413999338539542297139607293132800000) + 164803025434339860089350563949109575680000) + -397025400363269446613728545021037117440000) + 44910299007748768840473971815423672320000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * -95769469835574997019674512709134581760000 + -2779622357316686625048081280291307520000) + 562342949180727366632768511411115524096000) + 436286534127658066956159372007519027200000) + 8428043253769201493541141669904121856000) + -424479096023251113335041190829301432320000) + -304656825881537757021163970625200455680000) + 93649544175499674073808164519623524352000) + 7657892320004272785720441777552359424000))) + (q * (q * (q * (q * (q * (q * (q * (q * (q * (q * 4603084055364275116431947777993342976000 + 133535638448106755383083450761534767104000) + 179899895082099880611389027399503970304000) + -112241644453006087073752325226315644928000) + -70133281098379849753345057883940716544000) + -276329061614916241310245273199418802176000) + -51200800391295318155463433565031628800000) + 41254195333126110426588530734962573312000) + 5478889471455269241654863087278227456000) + -4358005697098007088131157380548263936000)))
def coordRow2_2 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (b * (q^9 * (q * -5091332848214026122577565010005852160000 + -10182665696428052245155130020011704320000)) + (q^8 * (q * (q * -24244662138364613807543437977169428480000 + -45289761927833443987661845989188173824000) + 6399124697791567254850059930301366272000))) + (q^7 * (q * (q * (q * 86187671763550505732018580092249702400000 + 64726456385579730646177105514682384384000) + -115089378830227041800504110201983467520000) + 200416790905631039670431998275301146624000))) + (q^6 * (q * (q * (q * (q * 445491624218727285725536938375512064000000 + 248753036390735199470460129534541824000000) + -552388053638035205029939219825761976320000) + 1211606058816386222449290421175498833920000) + -505077364188841710826572256077812858880000))) + (q^5 * (q * (q * (q * (q * (q * 209480780201289984663487810925903216640000 + -163837427825195820652309991274798120960000) + -74462411268888621212378112014659092480000) + 1241052165811025147578372191222025420800000) + -1720053774468723515904193288573456220160000) + 324768309311756047847669571873386004480000))) + (q^4 * (q * (q * (q * (q * (q * (q * -646709383731241602766311523330094530560000 + -204131646651687262844322380101416124416000) + 1137509096212010967358777903890686803968000) + -2127861681467434736231541561790971248640000) + 21146382303176495773381621722088734720000) + 280060267325805658347011647710104125440000) + 109683880252722132033339181833828433920000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * -644598005227036693566658213702533120000000 + 436026765612605512238921857675271602176000) + 822781256670190202524971469144816877568000) + -3602224970729044756481032483997176823808000) + 2800696871642574356589040956147152977920000) + -691596582317718983103507012545654292480000) + 559777621731404927356467153715561758720000) + -158141377282366335488353481761688125440000))) + (q^2 * (q * (q * (q * (q * (q * (q * (q * (q * -133170591902037743061089740728796446720000 + 314939593403475159447192525244622438400000) + 104543112502987334513745664060113813504000) + -1257405364703197004844823863356351840256000) + 1386375427335514954444206058087227850752000) + -424613976816341276206961664231840153600000) + 372796651848447344886221395057107271680000) + -186588108718535501991156364576768917504000) + 32927135143159204675342178000685760512000)))
def coordRow2_3 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (b * (q^9 * (q * 22789335598267138100999034185743073280000 + 45578671196534276201998068371486146560000)) + (q^8 * (q * (q * 350571993214591925754251935534704230400000 + 447451463959391886343683402147966222336000) + -507385044939583930329640937842884476928000))) + (q^7 * (q * (q * (q * 727339864150938414226303139315082854400000 + 90230245486043493805753035068434022400000) + -2266838179249014789783289929285563842560000) + 924121572765303759020833115675799060480000))) + (q^6 * (q * (q * (q * (q * -2278933559826713810099903418574307328000000 + -3250531118388975221058673973490415042560000) + 2458747239003201919619611975914985881600000) + -173977999420640453847046553001724477440000) + 275743055261530606956521899602204426240000))) + (q^5 * (q * (q * (q * (q * (q * -5769421074186279488580591347571087114240000 + -1391141249580880370568363938284484689920000) + 12434654924883818505031011334104746557440000) + -12277414977373731240915035973351081246720000) + 6139070935314868799575766112913399480320000) + -1498173201471647102425333317653936209920000))) + (q^4 * (q * (q * (q * (q * (q * (q * -2161429416959584290090021927266549760000000 + 3675273020204890497599346701364168228864000) + 6599123217069377686687796203635131547648000) + -12871224139722145711301363693186155806720000) + 9373635555863755206912870212991209963520000) + -4525475708946686660902718535619439493120000) + 838961099734287662067931061857497907200000))) + (q^3 * (q * (q * (q * (q * (q * (q * (q * 680988612198549922525769152881481482240000 + 1518516459128621657901399694320756326400000) + -316500103861761690805331619807429132288000) + -662617001164223121791747131093712633856000) + 468470896614114729297936829493469511680000) + -1139422119098898887276946642927416770560000) + 574683040221094629160778726374417367040000) + -89820598015497537680947943630847344640000)))
def coordRow2_4 (b q : ℚ) : ℚ := (b * (b * (b * (b * (b * (q^9 * (q * 213835979624989097148257730420245790720000 + 427671959249978194296515460840491581440000)) + (q^8 * (q * (q * 43659796202924271196332113742790656000000 + -8667278061024966430086671468939182080000) + -191973740933747017645501797909040988160000))) + (q^7 * (q * (q * (q * -8378800000187866801144980761838669004800000 + -9530771808149468682636351051852152832000000) + 12449488475396219442602900960897358888960000) + -4008335818112620793408639965506022932480000))) + (q^6 * (q * (q * (q * (q * -14030318064233064128225748818544348364800000 + -4076466660582369285744644646704649338880000) + 33638741053710852920113247991426868838400000) + -25628731578980279777641482442215574732800000) + 6060928370266100529918867072933754306560000))) + (q^5 * (q * (q * (q * (q * (q * 8120398687846115003471874399760967270400000 + 15506989393585302811799470532244956774400000) + -8080964728707770069141952702953281290240000) + -8406612907398618559092273812074817126400000) + 8665864315243157453686028333827510763520000) + -1948609855870536287086017431240316026880000))) + (q^4 * (q * (q * (q * (q * (q * (q * 10489508592175905734203214394004026163200000 + 2512001410174176215844273862801253990400000) + -21518673825813142089662820297628817817600000) + 24539098054518951991352907996581509201920000) + -11310279906858407169045150957115350712320000) + 2436225868291682888156643339887664168960000) + -219367760505444264066678363667656867840000)))
def coordRow2_5 (b q : ℚ) : ℚ := (b * (b * (b * (b * (q^9 * (q * -683680067948014143029971025572292198400000 + -1367360135896028286059942051144584396800000)) + (q^8 * (q * (q * -11288159456791620458050193319099000422400000 + -17502468464187401612803977259769156075520000) + 10147700898791678606592818756857689538560000))) + (q^7 * (q * (q * (q * -9935675992194366368101594062266774323200000 + -2346115744996250614567938414338522480640000) + 29505743042193141689145500726335257968640000) + -11089458873183645108249997388109588725760000))) + (q^6 * (q * (q * (q * (q * 58302321631691673438444208422928357785600000 + 67936583327136962615768161522170829209600000) + -84375563837000688870038668242445223854080000) + 25093882905199567483534119111046484459520000) + -1654458331569183641739131397613226557440000))) + (q^5 * (q * (q * (q * (q * (q * 38011900284934427586565411757743637790720000 + 10680932543083393705470688306036306083840000) + -87229168116823819235430935196674021130240000) + 73964049967177414519071370599781713838080000) + -24399998611161938658989266371694307573760000) + 2996346402943294204850666635307872419840000)))
def coordRow2_6 (b q : ℚ) : ℚ := (b * (b * (b * (q^9 * (q * -4276719592499781942965154608404915814400000 + -8553439184999563885930309216809831628800000)) + (q^8 * (q * (q * 7680243260941078462003666941954018508800000 + 16512328967484639029880344671362282946560000) + 2303684891204964211746021574908491857920000))) + (q^7 * (q * (q * (q * 115863396945627032583688467181423558656000000 + 157922722041521439829676815261322937630720000) + -135583136245127388295174318306530290565120000) + 24050014908675724760451839793036137594880000))) + (q^6 * (q * (q * (q * (q * 49212028656345040736321963585281248460800000 + 15597219639071346305605223567313390796800000) + -125905020709940495183226493839706171637760000) + 73436380904327849771782959660650326917120000) + -12121856740532201059837734145867508613120000)))
def coordRow2_7 (b q : ℚ) : ℚ := (b * (b * (q^9 * (q * 8204160815376169716359652306867506380800000 + 16408321630752339432719304613735012761600000)) + (q^8 * (q * (q * 93389274295748414406092087565023497420800000 + 156335445895121792992405718859473926225920000) + -60886205392750071639556912541146137231360000))) + (q^7 * (q * (q * (q * 5878225598402604098255796291770096025600000 + -25597706173184720258504928411758352138240000) + -63618855866796211801783044602487499653120000) + 22178917746367290216499994776219177451520000)))
def coordRow2_8 (b q : ℚ) : ℚ := (b * (q^9 * (q * 25660317554998691657790927650429494886400000 + 51320635109997383315581855300858989772800000)) + (q^8 * (q * (q * -31768808152634496356726638497643049779200000 + -65841301196473956925199298570194591416320000) + -4607369782409928423492043149816983715840000)))
def coordRow2_9 (b q : ℚ) : ℚ := (q^9 * (q * -16408321630752339432719304613735012761600000 + -32816643261504678865438609227470025523200000))
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_0 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 10, (b.choose l:ℚ)*q^(0+l)*auxCoeff 0 0 l q) = coordRow0_0 b q := by
  rw [expandRange10]
  change ((b.choose 0:ℚ)*q^0*((804142775880197790607889288373731328000) + q*((-1779840402546783201026331854959017984000) + q*((-36019545760202073630522868676689920000) + q*((-3582704224960716943653551367782400000000) + q*((14992956252740891238124089222006571008000) + q*((12923539235989880154889045487420178432000) + q*((-2229532881152270396051770629087559680000) + q*((-1693423437712835209409919447579230208000) + q*((-17417627803655320516685352865055637504000) + q*((-8839119528149350907252717031260160000000) + q*0))))))))))) + ((b.choose 1:ℚ)*q^1*((-4358005697098007088131157380548263936000) + q*((5478889471455269241654863087278227456000) + q*((41254195333126110426588530734962573312000) + q*((-51200800391295318155463433565031628800000) + q*((-276329061614916241310245273199418802176000) + q*((-70133281098379849753345057883940716544000) + q*((-112241644453006087073752325226315644928000) + q*((179899895082099880611389027399503970304000) + q*((133535638448106755383083450761534767104000) + q*((4603084055364275116431947777993342976000) + q*0))))))))))) + ((b.choose 2:ℚ)*q^2*((7657892320004272785720441777552359424000) + q*((138559843183248442914282136335047196672000) + q*((-841509076200521813979547692622487224320000) + q*((294649338379751067592537333654156738560000) + q*((425096193832525720215029011007221530624000) + q*((2381786457283831557807472285770156343296000) + q*((-687190407964414339988169241447612022784000) + q*((-1383625989528659548796775194070758719488000) + q*((-225451641454285616213454731051815403520000) + q*0)))))))))) + ((b.choose 3:ℚ)*q^3*((89820598015497537680947943630847344640000) + q*((-1633011900460826555295388151899572142080000) + q*((4654340638995085046824957769540268195840000) + q*((1092192537795502712707313018085656494080000) + q*((-1104465637614182948575815633509352996864000) + q*((-9440677393140500953229875494470918602752000) + q*((-1077444715513153372469812426719205785600000) + q*((1786792431549849661109281418420284293120000) + q*0))))))))) + ((b.choose 4:ℚ)*q^4*((-838961099734287662067931061857497907200000) + q*((7071385457491091681092701057340932096000000) + q*((-1217941991028433169154060898704839147520000) + q*((-44067158271792444618546187301830797557760000) + q*((22757814303428286108658768728808772075520000) + q*((30321275694673987131188394735410777948160000) + q*((4273000424675088393937318909826826240000000) + q*0)))))))) + ((b.choose 5:ℚ)*q^5*((2996346402943294204850666635307872419840000) + q*((-3465201793235903822792060875185743462400000) + q*((-96742087919414758882733674895351344005120000) + q*((181193070011782276938275933129832262533120000) + q*((63979518124022146225769337737642759946240000) + q*((-25091058493692119049199936638503123681280000) + q*0))))))) + ((b.choose 6:ℚ)*q^6*((-1654458331569183641739131397613226557440000) + q*((-78453441278070107578619547415573734359040000) + q*((321430275850961832655170075010064418078720000) + q*((-11308728071891664781369354226017826242560000) + q*((-95715209512721980024195943580120907776000000) + q*0)))))) + ((b.choose 7:ℚ)*q^7*((-22178917746367290216499994776219177451520000) + q*((232455362697816641449977652776474960199680000) + q*((-129821854219369061355915512328311254548480000) + q*((-125797132502434602317514668705301764505600000) + q*0))))) + ((b.choose 8:ℚ)*q^8*((60886205392750071639556912541146137231360000) + q*((-117231791980396019074695285253042046238720000) + q*((-73837447338385527447236870761807557427200000) + q*0)))) + ((b.choose 9:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_0] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_1 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 9, (b.choose l:ℚ)*q^(1+l)*auxCoeff 0 1 l q) = coordRow0_1 b q := by
  rw [expandRange9]
  change ((b.choose 0:ℚ)*q^1*((-3508474871275321886452027280219701248000) + q*((10880383975939805001584854471456849920000) + q*((-16137838798085651447831551851928485888000) + q*((-3691832326189072632289494168250613760000) + q*((52836365829434907159902709093507268608000) + q*((-152265408680679061866825412769860288512000) + q*((136789016222853292227405390190812856320000) + q*((-14972700605570516319045641979348123648000) + q*((-23309107910440752418377825173014315008000) + q*((20237226723338882246018141533444767744000) + q*0))))))))))) + ((b.choose 1:ℚ)*q^2*((32927135143159204675342178000685760512000) + q*((-186588108718535501991156364576768917504000) + q*((372796651848447344886221395057107271680000) + q*((-424613976816341276206961664231840153600000) + q*((1386375427335514954444206058087227850752000) + q*((-1257405364703197004844823863356351840256000) + q*((104543112502987334513745664060113813504000) + q*((314939593403475159447192525244622438400000) + q*((-133170591902037743061089740728796446720000) + q*0)))))))))) + ((b.choose 2:ℚ)*q^3*((-158141377282366335488353481761688125440000) + q*((669461501984127059389806335549390192640000) + q*((-86768005680157276908825792962164162560000) + q*((596712115288185625631657033217972633600000) + q*((-3077011636663437083014479435115322671104000) + q*((1224749633842841869095777990923400511488000) + q*((326064756287775862626109745339081687040000) + q*((-579483307761289160142047410626137948160000) + q*0))))))))) + ((b.choose 3:ℚ)*q^4*((219367760505444264066678363667656867840000) + q*((2508730390522147603780040726660524277760000) + q*((-17349112980849772055450408073085939875840000) + q*((26165578182529619717410175868466228101120000) + q*((-8961124659765536747190281532248067932160000) + q*((-57932776492472847755330562778705428480000) + q*((6641301814260380527053912013074648268800000) + q*0)))))))) + ((b.choose 4:ℚ)*q^5*((1948609855870536287086017431240316026880000) + q*((-28503107757610642685181760950242000240640000) + q*((81126649748100710844209488050945282539520000) + q*((-34140623886309209060808664753750168043520000) + q*((-25165312487826870254138291107505677271040000) + q*((7935669239023075420454504745169248583680000) + q*0))))))) + ((b.choose 5:ℚ)*q^6*((-12121856740532201059837734145867508613120000) + q*((77178575228944718859686649694284247203840000) + q*((-30896129678012490035273434233024188252160000) + q*((-134681998051499031337682023478879091425280000) + q*((-49212028656345040736321963585281248460800000) + q*0)))))) + ((b.choose 6:ℚ)*q^7*((24050014908675724760451839793036137594880000) + q*((-2292301003602423957330385349695556812800000) + q*((-244823180403821909218856254454973459333120000) + q*((-118832263087425883025039050915933323264000000) + q*0))))) + ((b.choose 7:ℚ)*q^8*((4607369782409928423492043149816983715840000) + q*((-186570533918032229617862095014792454471680000) + q*((-94437109404618596914804058294850473164800000) + q*0)))) + ((b.choose 8:ℚ)*q^9*((-51320635109997383315581855300858989772800000) + q*((-25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_1] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_2 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 8, (b.choose l:ℚ)*q^(2+l)*auxCoeff 0 2 l q) = coordRow0_2 b q := by
  rw [expandRange8]
  change ((b.choose 0:ℚ)*q^2*((-7657892320004272785720441777552359424000) + q*((109402132114615430255019289057488273408000) + q*((-402635466004699874571037369301320335360000) + q*((931540786399305096593235102235424194560000) + q*((-1490279205734826075144622873718663675904000) + q*((1357842180543828646998754280438878961664000) + q*((-221059122016665838302277129668359356416000) + q*((-460955225887737971730734245589079293952000) + q*((123946337017024853829732988796471869440000) + q*0)))))))))) + ((b.choose 1:ℚ)*q^3*((-89820598015497537680947943630847344640000) + q*((574683040221094629160778726374417367040000) + q*((-1139422119098898887276946642927416770560000) + q*((468470896614114729297936829493469511680000) + q*((-662617001164223121791747131093712633856000) + q*((-316500103861761690805331619807429132288000) + q*((1518516459128621657901399694320756326400000) + q*((680988612198549922525769152881481482240000) + q*0))))))))) + ((b.choose 2:ℚ)*q^4*((838961099734287662067931061857497907200000) + q*((-6023648910418333763328051853273375703040000) + q*((15788449546440154613445158225506813870080000) + q*((-24398495543751213647042613103863162470400000) + q*((18718302156767799391225488646526415667200000) + q*((-383138967122995437676256704822845112320000) + q*((-9109082858008780110688962584376414044160000) + q*0)))))))) + ((b.choose 3:ℚ)*q^5*((-2996346402943294204850666635307872419840000) + q*((13932600202198921240890663623440025518080000) + q*((-12660995932557052578620687645251322511360000) + q*((-7335492573886876439075592621585019699200000) + q*((-4772824239724121439373846923082255564800000) + q*((-3099586805689383703702861070619660779520000) + q*0))))))) + ((b.choose 4:ℚ)*q^6*((1654458331569183641739131397613226557440000) + q*((32224508623027092601667712846318419312640000) + q*((-142961447759882910463926906275223054581760000) + q*((75475304167201006551286532664318587043840000) + q*((77402673955726543489224761294404032921600000) + q*0)))))) + ((b.choose 5:ℚ)*q^7*((22178917746367290216499994776219177451520000) + q*((-176176527087476498233912783385145806684160000) + q*((180656604308512567448939076016672698531840000) + q*((137144798644421319560010233201650198118400000) + q*0))))) + ((b.choose 6:ℚ)*q^8*((-60886205392750071639556912541146137231360000) + q*((135735783828888723524838531326431010488320000) + q*((83089443262631879672308493798502039552000000) + q*0)))) + ((b.choose 7:ℚ)*q^9*((32816643261504678865438609227470025523200000) + q*((16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_2] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_3 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 7, (b.choose l:ℚ)*q^(3+l)*auxCoeff 0 3 l q) = coordRow0_3 b q := by
  rw [expandRange7]
  change ((b.choose 0:ℚ)*q^3*((158141377282366335488353481761688125440000) + q*((-1289054841212970457391059033739231232000000) + q*((3674191047806808152080234306347875696640000) + q*((-5074881754869933070031664301609435791360000) + q*((2936409125895698738704184542396975939584000) + q*((1575622035202500829341553660179001638912000) + q*((-2454927199338956640794126903317490565120000) + q*((-800942426405836463372204399001474170880000) + q*0))))))))) + ((b.choose 1:ℚ)*q^4*((-219367760505444264066678363667656867840000) + q*((2436225868291682888156643339887664168960000) + q*((-11310279906858407169045150957115350712320000) + q*((24539098054518951991352907996581509201920000) + q*((-21518673825813142089662820297628817817600000) + q*((2512001410174176215844273862801253990400000) + q*((10489508592175905734203214394004026163200000) + q*0)))))))) + ((b.choose 2:ℚ)*q^5*((-1948609855870536287086017431240316026880000) + q*((14726792685509257983604895406761265070080000) + q*((-38043680304491519130142396219796414791680000) + q*((37815291059465555275928694451461905448960000) + q*((2318755606042418071284903623059707002880000) + q*((-14031223600746902557554265336459013652480000) + q*0))))))) + ((b.choose 3:ℚ)*q^6*((12121856740532201059837734145867508613120000) + q*((-75307478066636284315734804677467287060480000) + q*((139286780586726564248806876577511317176320000) + q*((-52628747285416554368433145179872616775680000) + q*((-71307119594002716352125000703114267852800000) + q*0)))))) + ((b.choose 4:ℚ)*q^7*((-24050014908675724760451839793036137594880000) + q*((67785876178762424020379341040658677760000000) + q*((6654141028403018257176092642079009669120000) + q*((-16625650394073562471563268913254681804800000) + q*0))))) + ((b.choose 5:ℚ)*q^8*((-4607369782409928423492043149816983715840000) + q*((102433255546530167436841630486463439175680000) + q*((52368470218867565824293826030685965516800000) + q*0)))) + ((b.choose 6:ℚ)*q^9*((51320635109997383315581855300858989772800000) + q*((25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_3] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_4 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 6, (b.choose l:ℚ)*q^(4+l)*auxCoeff 0 4 l q) = coordRow0_4 b q := by
  rw [expandRange6]
  change ((b.choose 0:ℚ)*q^4*((-838961099734287662067931061857497907200000) + q*((4975912363345575845563402649205819310080000) + q*((-6115243620787473938060787260573771366400000) + q*((-11521874118934681741886361276122136576000000) + q*((30695574900590464568276752098685700014080000) + q*((-12616549182002816339079335224273167974400000) + q*((-14871593826178744918322183836908210094080000) + q*0)))))))) + ((b.choose 1:ℚ)*q^5*((2996346402943294204850666635307872419840000) + q*((-24399998611161938658989266371694307573760000) + q*((73964049967177414519071370599781713838080000) + q*((-87229168116823819235430935196674021130240000) + q*((10680932543083393705470688306036306083840000) + q*((38011900284934427586565411757743637790720000) + q*0))))))) + ((b.choose 2:ℚ)*q^6*((-1654458331569183641739131397613226557440000) + q*((14004424032015922375284121722936895733760000) + q*((-44722119896015868574300348759252276346880000) + q*((46720638982057282102336303796918566256640000) + q*((36394806114757672469262450015990290841600000) + q*0)))))) + ((b.choose 3:ℚ)*q^7*((-22178917746367290216499994776219177451520000) + q*((119897691477136355017847913993816653168640000) + q*((-128850084177661306910798929103316162969600000) + q*((-97171829676410653486923942397139641958400000) + q*0))))) + ((b.choose 4:ℚ)*q^8*((60886205392750071639556912541146137231360000) + q*((-154239775677381427974981777399819974737920000) + q*((-92341439186878231897380116835196521676800000) + q*0)))) + ((b.choose 5:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_4] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_5 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 5, (b.choose l:ℚ)*q^(5+l)*auxCoeff 0 5 l q) = coordRow0_5 b q := by
  rw [expandRange5]
  change ((b.choose 0:ℚ)*q^5*((1948609855870536287086017431240316026880000) + q*((-950477613407873282028029863280529899520000) + q*((-49397124631852253016924685163790807859200000) + q*((132811849546490808481598148147496542535680000) + q*((-64636614227171046479226430987291664056320000) + q*((-71575611170355810648030148264812525649920000) + q*0))))))) + ((b.choose 1:ℚ)*q^6*((-12121856740532201059837734145867508613120000) + q*((73436380904327849771782959660650326917120000) + q*((-125905020709940495183226493839706171637760000) + q*((15597219639071346305605223567313390796800000) + q*((49212028656345040736321963585281248460800000) + q*0)))))) + ((b.choose 2:ℚ)*q^7*((24050014908675724760451839793036137594880000) + q*((-133279451353922424083428296731621798707200000) + q*((165881611824006514973626850715875388948480000) + q*((119266920614068329102726979514972661350400000) + q*0))))) + ((b.choose 3:ℚ)*q^8*((4607369782409928423492043149816983715840000) + q*((-18295977175028105255821165958134423879680000) + q*((-10299831033116534733783593766521457868800000) + q*0)))) + ((b.choose 4:ℚ)*q^9*((-51320635109997383315581855300858989772800000) + q*((-25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_5] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_6 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 4, (b.choose l:ℚ)*q^(6+l)*auxCoeff 0 6 l q) = coordRow0_6 b q := by
  rw [expandRange4]
  change ((b.choose 0:ℚ)*q^6*((1654458331569183641739131397613226557440000) + q*((-60233356687058937352235956292192210780160000) + q*((241620427116734504459511690093361574707200000) + q*((-187004544632879076817458226101035603066880000) + q*((-161539952327228605670245225822733048217600000) + q*0)))))) + ((b.choose 1:ℚ)*q^7*((22178917746367290216499994776219177451520000) + q*((-63618855866796211801783044602487499653120000) + q*((-25597706173184720258504928411758352138240000) + q*((5878225598402604098255796291770096025600000) + q*0))))) + ((b.choose 2:ℚ)*q^8*((-60886205392750071639556912541146137231360000) + q*((172743767525874132425125023473208938987520000) + q*((101593435111124584122451739871891003801600000) + q*0)))) + ((b.choose 3:ℚ)*q^9*((32816643261504678865438609227470025523200000) + q*((16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_6] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_7 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 3, (b.choose l:ℚ)*q^(7+l)*auxCoeff 0 7 l q) = coordRow0_7 b q := by
  rw [expandRange3]
  change ((b.choose 0:ℚ)*q^7*((-24050014908675724760451839793036137594880000) + q*((198773026529082424146477252422584919654400000) + q*((-272784078153406690473552575618889736519680000) + q*((-189091547572558416868452080889220615372800000) + q*0))))) + ((b.choose 1:ℚ)*q^8*((-4607369782409928423492043149816983715840000) + q*((-65841301196473956925199298570194591416320000) + q*((-31768808152634496356726638497643049779200000) + q*0)))) + ((b.choose 2:ℚ)*q^9*((51320635109997383315581855300858989772800000) + q*((25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_7] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_8 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 2, (b.choose l:ℚ)*q^(8+l)*auxCoeff 0 8 l q) = coordRow0_8 b q := by
  rw [expandRange2]
  change ((b.choose 0:ℚ)*q^8*((60886205392750071639556912541146137231360000) + q*((-191247759374366836875268269546597903237120000) + q*((-110845431035370936347523362908585485926400000) + q*0)))) + ((b.choose 1:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_8] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec0_9 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 1, (b.choose l:ℚ)*q^(9+l)*auxCoeff 0 9 l q) = coordRow0_9 b q := by
  rw [expandRange1]
  change ((b.choose 0:ℚ)*q^9*((-51320635109997383315581855300858989772800000) + q*((-25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow0_9] <;> ring_nf <;> simp
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_0 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 10, (b.choose l:ℚ)*q^(0+l)*auxCoeff 1 0 l q) = coordRow1_0 b q := by
  rw [expandRange10]
  change ((b.choose 0:ℚ)*q^0*((479487744189787366383703831175233536000) + q*((-612695895665670070751975993612697600000) + q*((-6518049088781308068024470351822979072000) + q*((11556537584409137490417017666251259904000) + q*((14985461449395062968171514867384057856000) + q*((-36665266702574247265221119794552504320000) + q*((149711541607020705886872768941905674240000) + q*((-139134932448655450701270938155436998656000) + q*((-2182587691701859759944720990030790656000) + q*((14454596657155391171348074735400386560000) + q*((-20241748416909966995641355627529240576000) + q*0)))))))))))) + ((b.choose 1:ℚ)*q^1*((-849530825822685201679130100328562688000) + q*((-38328629647643740435272169384864382976000) + q*((243980142849747263865576447163659976704000) + q*((-420305619913553590409395334453888286720000) + q*((95448549371990127736813681938914082816000) + q*((-1304243299753215742330725703201308278784000) + q*((1008374704027337625543666147939223339008000) + q*((90329483184683062416689005318738280448000) + q*((-158094847044927651645731249310073356288000) + q*((117536449234063135931503546973345021952000) + q*0))))))))))) + ((b.choose 2:ℚ)*q^2*((-25269242823154931889621736223133401088000) + q*((483289329184150280393791982673504239616000) + q*((-1883767230033096218255575423228984688640000) + q*((806031320876249620708324790848161054720000) + q*((-1557991348791174859860834080297978953728000) + q*((6716203458650465645666775584241830854656000) + q*((-2016483154310243543597692896431126347776000) + q*((-2024630339219910570870077464654462844928000) + q*((487202258209041286989682420303118991360000) + q*0)))))))))) + ((b.choose 3:ℚ)*q^3*((247961975297863873169301425392535470080000) + q*((-2521841162950397878751872851116619202560000) + q*((2232378254153094719953742835841908080640000) + q*((17844593403357089142526064057953623736320000) + q*((-24193032183480365582971512066860258426880000) + q*((-1704302367217806075135371953146251182080000) + q*((-1345576695308456387340591609279582044160000) + q*((-4275026074949241705802583184028226027520000) + q*0))))))))) + ((b.choose 4:ℚ)*q^4*((-1058328860239731926134609425525154775040000) + q*((2614045211098407790226642899440091791360000) + q*((44634278747431981571478108124623100968960000) + q*((-151359386202422775180165851221242308198400000) + q*((65859562849503031916657715014807008051200000) + q*((55544520958993330233082016405695160647680000) + q*((-10303970628608367553571097848417070612480000) + q*0)))))))) + ((b.choose 5:ℚ)*q^5*((1047736547072757917764649204067556392960000) + q*((37159762704906939922227434220923765391360000) + q*((-255047312896460188586629812640580873748480000) + q*((246229823576103976034358032116606618828800000) + q*((223826828663348047817589652324027528642560000) + q*((16185300923629846266667522201608876195840000) + q*0))))))) + ((b.choose 6:ℚ)*q^6*((10467398408963017418098602748254282055680000) + q*((-179682031415690551198758036902894119157760000) + q*((354618706532576746647773894592784163143680000) + q*((368196450383429275775168923707834724515840000) + q*((72329082231048943737165070921093663948800000) + q*0)))))) + ((b.choose 7:ℚ)*q^7*((-46228932655043014976951834569255315046400000) + q*((230140293919009136983815994976353533296640000) + q*((301571860102485077480802837141454659256320000) + q*((87472239989609877622328440505482031923200000) + q*0))))) + ((b.choose 8:ℚ)*q^8*((56278835610340143216064869391329153515520000) + q*((120659377047633593858748665062609398005760000) + q*((46259979621231761125358115183472410624000000) + q*0)))) + ((b.choose 9:ℚ)*q^9*((18503991848492704450143246073388964249600000) + q*((9251995924246352225071623036694482124800000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_0] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_1 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 9, (b.choose l:ℚ)*q^(1+l)*auxCoeff 1 1 l q) = coordRow1_1 b q := by
  rw [expandRange9]
  change ((b.choose 0:ℚ)*q^1*((-7866480568373328974583184660767965184000) + q*((49286408590554278918581895559420837888000) + q*((-161471752183495043012399385693734830080000) + q*((317904019130962954098468467323825029120000) + q*((-648106672601822610357304228337751687168000) + q*((1163976737556456042824035587433426845696000) + q*((-1232857992933349799691170798391854628864000) + q*((269470306979516698806089049480269660160000) + q*((425166123941141162411898150833142890496000) + q*((-108330281123334585698639651417358336000000) + q*0))))))))))) + ((b.choose 1:ℚ)*q^2*((40585027463163477461062619778238119936000) + q*((-206169642817653394565227710003409846272000) + q*((200749077632052590296480037984010240000000) + q*((-216732644116747485523250123539847577600000) + q*((2408183736456226300290892102312422014976000) + q*((-1952630544082802530051831012701518168064000) + q*((642102338381414863621354413535902302208000) + q*((-742621639837408526723472923487054594048000) + q*((-938105541117612519416591882406749798400000) + q*0)))))))))) + ((b.choose 2:ℚ)*q^3*((-68320779266868797807405538130840780800000) + q*((-744182637971255231838903452682525081600000) + q*((7076303023837075373696172703238628311040000) + q*((-15660208327766083717111438021782310748160000) + q*((21984100908251999685819880799841552433152000) + q*((-17177052419063195831324379035795586023424000) + q*((-809312735717850357599033244158829527040000) + q*((7848610938048941028021146020868794613760000) + q*0))))))))) + ((b.choose 3:ℚ)*q^4*((-619593339228843398001252698189841039360000) + q*((11528725703883775571958759215241772400640000) + q*((-47070162729488847909786229922032779264000000) + q*((63225069658837885943073476617580713082880000) + q*((-20343934242646459699340177557189463900160000) + q*((5098030430354644029294773065126395248640000) + q*((18849971477958544341445735668070723092480000) + q*0)))))))) + ((b.choose 4:ℚ)*q^5*((4944956258813830491936684066548188446720000) + q*((-44090166291378747567811555971295252316160000) + q*((61563137057630670821162462849878185738240000) + q*((116156316447460577842193834143057906237440000) + q*((-95867792415303755366050976848742008750080000) + q*((-66367417911014084365067395478615123558400000) + q*0))))))) + ((b.choose 5:ℚ)*q^6*((-13776315072101384701576865543480735170560000) + q*((22775148859550336041518942071746650439680000) + q*((288241845169346918662566255427344673013760000) + q*((-390813906527212605337907632159870377000960000) + q*((-263759501256492903785556958081335479500800000) + q*0)))))) + ((b.choose 6:ℚ)*q^7*((1871097162308434543951845016816960143360000) + q*((234770431476624145916139310576596387102720000) + q*((-561215568541223200192633861798077168353280000) + q*((-339066504994479082257357777916085560934400000) + q*0))))) + ((b.choose 7:ℚ)*q^8*((65493575175160000063048955690963120947200000) + q*((-355122961008425632008139235568693490483200000) + q*((-193934874298002816019831856707087525478400000) + q*0)))) + ((b.choose 8:ℚ)*q^9*((-84137278371502062181020464528329015296000000) + q*((-42068639185751031090510232264164507648000000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_1] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_2 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 8, (b.choose l:ℚ)*q^(2+l)*auxCoeff 1 2 l q) = coordRow1_2 b q := by
  rw [expandRange8]
  change ((b.choose 0:ℚ)*q^2*((25269242823154931889621736223133401088000) + q*((-167006574619417609417085019150127988736000) + q*((544844226064842099475962752130204303360000) + q*((-632495309515935066890673204923832729600000) + q*((364567118214803608597520013862033686528000) + q*((-562180185323591479637816714011185512448000) + q*((-433016113375440194593863085415674675200000) + q*((1372500826644358845617857973976299470848000) + q*((671764357313537033294412400949156904960000) + q*0)))))))))) + ((b.choose 1:ℚ)*q^3*((-247961975297863873169301425392535470080000) + q*((2083105641939509350618516123781305466880000) + q*((-7249839035197389927513824289162956636160000) + q*((16853632558342454968374752088218256015360000) + q*((-28138124181578873851848839670072197775360000) + q*((19626551686748879569515935017642387046400000) + q*((1461442248293402082851252734836992901120000) + q*((-9007577553571519348305240842121070510080000) + q*0))))))))) + ((b.choose 2:ℚ)*q^4*((1058328860239731926134609425525154775040000) + q*((-6511264922839480364398677761920723845120000) + q*((12371936767789303798885413775860899512320000) + q*((-10893913293778646508253124880648256880640000) + q*((2421684923115386204959614492693328035840000) + q*((-5213895983339589724805434190683806105600000) + q*((-5567367849437783287337911641921426554880000) + q*0)))))))) + ((b.choose 3:ℚ)*q^5*((-1047736547072757917764649204067556392960000) + q*((-12916049223842537802551965929188748165120000) + q*((100690162438570750867256513252012379340800000) + q*((-184437564220078995963811163650558242324480000) + q*((45537167439650014857774394633730654208000000) + q*((82238756389060235205976404968953620725760000) + q*0))))))) + ((b.choose 4:ℚ)*q^6*((-10467398408963017418098602748254282055680000) + q*((131582001598339101677854357316821843968000000) + q*((-350034104525371898733113123893393049518080000) + q*((121449910424214542662543585202112194150400000) + q*((165335443943802822312913030910772982579200000) + q*0)))))) + ((b.choose 5:ℚ)*q^7*((46228932655043014976951834569255315046400000) + q*((-239355033483828993830800081275987500728320000) + q*((71569207733579381754921352888130249687040000) + q*((101401978819627316207279676084218914406400000) + q*0))))) + ((b.choose 6:ℚ)*q^8*((-56278835610340143216064869391329153515520000) + q*((-18018106827638827227584954460891418460160000) + q*((5060655488765622190223740117386579148800000) + q*0)))) + ((b.choose 7:ℚ)*q^9*((-18503991848492704450143246073388964249600000) + q*((-9251995924246352225071623036694482124800000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_2] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_3 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 7, (b.choose l:ℚ)*q^(3+l)*auxCoeff 1 3 l q) = coordRow1_3 b q := by
  rw [expandRange7]
  change ((b.choose 0:ℚ)*q^3*((68320779266868797807405538130840780800000) + q*((-933739561497320092296958671032470732800000) + q*((4970994796999592152959931003308123095040000) + q*((-15916690765114225509778878429231316992000000) + q*((26812890179250427608265345407884772507648000) + q*((-20259551894472402951126598257257245310976000) + q*((1575590669963841232951546653804519751680000) + q*((10369554777968619193356779147884033474560000) + q*0))))))))) + ((b.choose 1:ℚ)*q^4*((619593339228843398001252698189841039360000) + q*((-5536032897997187162257425944626027560960000) + q*((19204962325091005428004902675152728227840000) + q*((-37903077793723780785832101327078068060160000) + q*((35014919390420212577491362800359503298560000) + q*((4447618049093598849452920781038115880960000) + q*((-12650797866579776934040013526831401533440000) + q*0)))))))) + ((b.choose 2:ℚ)*q^5*((-4944956258813830491936684066548188446720000) + q*((40781249628240380284333293176068799201280000) + q*((-126012154303684856024497888542515024363520000) + q*((169766579072305243085659978407388202926080000) + q*((-55082815919098257736522088479895165337600000) + q*((-88437930000439002613382127110192942284800000) + q*0))))))) + ((b.choose 3:ℚ)*q^6*((13776315072101384701576865543480735170560000) + q*((-67132984352284916474518931624185005342720000) + q*((64111209005606077805259311342946940354560000) + q*((29500697910187470440029480126524979937280000) + q*((-10530096032349735334463508321964916736000000) + q*0)))))) + ((b.choose 4:ℚ)*q^7*((-1871097162308434543951845016816960143360000) + q*((-112998020691124002637025485494304112640000000) + q*((289744000883445753142956799145215147376640000) + q*((172887618469215322912740790319081481830400000) + q*0))))) + ((b.choose 5:ℚ)*q^8*((-65493575175160000063048955690963120947200000) + q*((289489674485416274277262017113753439436800000) + q*((161118231036498137154393247479617499955200000) + q*0)))) + ((b.choose 6:ℚ)*q^9*((84137278371502062181020464528329015296000000) + q*((42068639185751031090510232264164507648000000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_3] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_4 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 6, (b.choose l:ℚ)*q^(4+l)*auxCoeff 1 4 l q) = coordRow1_4 b q := by
  rw [expandRange6]
  change ((b.choose 0:ℚ)*q^4*((-1058328860239731926134609425525154775040000) + q*((10408484634580552938570712624401355898880000) + q*((-41825522138807819766095204589383429652480000) + q*((86981273902761684768537917320241086464000000) + q*((-78052267042046496756817003395617138933760000) + q*((576384771254753582235626944564392099840000) + q*((33629815050931588402446442314839453859840000) + q*0)))))))) + ((b.choose 1:ℚ)*q^5*((1047736547072757917764649204067556392960000) + q*((-11327664257221864317123502362546269061120000) + q*((49924793694701817764213096102922194780160000) + q*((-94135996953374132533802589504464392028160000) + q*((59720327131183093879091895726014579343360000) + q*((60375482798945197498273596437274914979840000) + q*0))))))) + ((b.choose 2:ℚ)*q^6*((10467398408963017418098602748254282055680000) + q*((-83481971780987652156950677730749568778240000) + q*((214462352167847050692354441812075693998080000) + q*((-134758192481020579176895770486270213488640000) + q*((-132084143155655697369786493084263618969600000) + q*0)))))) + ((b.choose 3:ℚ)*q^7*((-46228932655043014976951834569255315046400000) + q*((248569773048648850677784167575621468160000000) + q*((-276435718826639716628604613861057128038400000) + q*((-206138919257362447855867328145590845440000000) + q*0))))) + ((b.choose 4:ℚ)*q^8*((56278835610340143216064869391329153515520000) + q*((-84623163392355939403578756140826561085440000) + q*((-56381290598763005505805595418245568921600000) + q*0)))) + ((b.choose 5:ℚ)*q^9*((18503991848492704450143246073388964249600000) + q*((9251995924246352225071623036694482124800000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_4] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_5 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 5, (b.choose l:ℚ)*q^(5+l)*auxCoeff 1 5 l q) = coordRow1_5 b q := by
  rw [expandRange5]
  change ((b.choose 0:ℚ)*q^5*((4944956258813830491936684066548188446720000) + q*((-37472332965102013000855030380842346086400000) + q*((98003306239653011273929645096641232896000000) + q*((-80322339280273505937059280888883650232320000) + q*((-38358462045016306468150519113941967175680000) + q*((15648317770923657674857227078212360601600000) + q*0))))))) + ((b.choose 1:ℚ)*q^6*((-13776315072101384701576865543480735170560000) + q*((111490819845019496907518921176623360245760000) + q*((-303906591959878787840955139330580246691840000) + q*((228199470445135143381568378080107346001920000) + q*((204873755385171042308311393116244200652800000) + q*0)))))) + ((b.choose 2:ℚ)*q^7*((1871097162308434543951845016816960143360000) + q*((-8774390094376140642088339587988161822720000) + q*((18735550471317102807006755654424802099200000) + q*((11795259904541140882019443351311561523200000) + q*0))))) + ((b.choose 3:ℚ)*q^8*((65493575175160000063048955690963120947200000) + q*((-223856387962406916546384798658813388390400000) + q*((-128301587774993458288954638252147474432000000) + q*0)))) + ((b.choose 4:ℚ)*q^9*((-84137278371502062181020464528329015296000000) + q*((-42068639185751031090510232264164507648000000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_5] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_6 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 4, (b.choose l:ℚ)*q^(6+l)*auxCoeff 1 6 l q) = coordRow1_6 b q := by
  rw [expandRange4]
  change ((b.choose 0:ℚ)*q^6*((-10467398408963017418098602748254282055680000) + q*((35381941963636202636046998144677293588480000) + q*((52096550539997797474502151651167903416320000) + q*((-197005031166992450770357930945480564408320000) + q*((-106449698072480960835667465945681703731200000) + q*0)))))) + ((b.choose 1:ℚ)*q^7*((46228932655043014976951834569255315046400000) + q*((-257784512613468707524768253875255435591680000) + q*((313027673176695927140246945777325975797760000) + q*((226738581323595517323434515678633761177600000) + q*0))))) + ((b.choose 2:ℚ)*q^8*((-56278835610340143216064869391329153515520000) + q*((187264433612350706034742466742544540631040000) + q*((107701925708760388821387450719104558694400000) + q*0)))) + ((b.choose 3:ℚ)*q^9*((-18503991848492704450143246073388964249600000) + q*((-9251995924246352225071623036694482124800000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_6] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_7 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 3, (b.choose l:ℚ)*q^(7+l)*auxCoeff 1 7 l q) = coordRow1_7 b q := by
  rw [expandRange3]
  change ((b.choose 0:ℚ)*q^7*((-1871097162308434543951845016816960143360000) + q*((130546800879876283921202164670280436285440000) + q*((-364223085523065367657256802600842680074240000) + q*((-214982130126790309126922923095093569126400000) + q*0))))) + ((b.choose 1:ℚ)*q^8*((-65493575175160000063048955690963120947200000) + q*((158223101439397558815507580203873337344000000) + q*((95484944513488779423516029024677448908800000) + q*0)))) + ((b.choose 2:ℚ)*q^9*((84137278371502062181020464528329015296000000) + q*((42068639185751031090510232264164507648000000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_7] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_8 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 2, (b.choose l:ℚ)*q^(8+l)*auxCoeff 1 8 l q) = coordRow1_8 b q := by
  rw [expandRange2]
  change ((b.choose 0:ℚ)*q^8*((56278835610340143216064869391329153515520000) + q*((-289905703832345472665906177344262520176640000) + q*((-159022560818757772136969306019963548467200000) + q*0)))) + ((b.choose 1:ℚ)*q^9*((18503991848492704450143246073388964249600000) + q*((9251995924246352225071623036694482124800000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_8] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec1_9 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 1, (b.choose l:ℚ)*q^(9+l)*auxCoeff 1 9 l q) = coordRow1_9 b q := by
  rw [expandRange1]
  change ((b.choose 0:ℚ)*q^9*((-84137278371502062181020464528329015296000000) + q*((-42068639185751031090510232264164507648000000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow1_9] <;> ring_nf <;> simp
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_0 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 10, (b.choose l:ℚ)*q^(0+l)*auxCoeff 2 0 l q) = coordRow2_0 b q := by
  rw [expandRange10]
  change ((b.choose 0:ℚ)*q^0*((-324655031690410424224185457198497792000) + q*((5525150203979120218405513241894584320000) + q*((-11960919014476375236048810570424516608000) + q*((-26114953523756255992517961700928913408000) + q*((51193305587949489885510859210409115648000) + q*((226740255676352113890135107917446119424000) + q*((222074355586552826036269597454933950464000) + q*((-25199864557936528418108693481542123520000) + q*((-164664854970146419854648395524479123456000) + q*((-110241922262802013304482658994874220544000) + q*((-24844832472274242112073303405522583552000) + q*0)))))))))))) + ((b.choose 1:ℚ)*q^1*((3508474871275321886452027280219701248000) + q*((-51465411439103282462647474249694969856000) + q*((64166104333372710524705780093650206720000) + q*((472404256678263541725615791733630566400000) + q*((77128272607155301454521621484176146432000) + q*((-1659206212487361612792409656324589092864000) + q*((-1261170108803487845190053812604617359360000) + q*((597619996066997521793469219366846332928000) + q*((1091995504035625141767960493999150596096000) + q*((338385006632984477028526330247167082496000) + q*0))))))))))) + ((b.choose 2:ℚ)*q^2*((-32927135143159204675342178000685760512000) + q*((254908887985404299798561902707609698304000) + q*((590753746628252151019360421293074677760000) + q*((-4142958656498586493709170312346263879680000) + q*((-3075280080419203292783176109390856978432000) + q*((5438882638980817036435118931981027508224000) + q*((8111384646794671749620351839487404277760000) + q*((436440365821902350396510156135501660160000) + q*((-1074138531886522757906144267065349898240000) + q*0)))))))))) + ((b.choose 3:ℚ)*q^3*((158141377282366335488353481761688125440000) + q*((-49868162755283661388553637359549153280000) + q*((-9493347842333082007963915991039292211200000) + q*((17970342856590019598972811938572806389760000) + q*((20978591725926261984150490868479892127744000) + q*((-15021439277505591230564265187484104654848000) + q*((-30589407674469290146059173917971154206720000) + q*((-10334818931174179760849183512275336560640000) + q*0))))))))) + ((b.choose 4:ℚ)*q^4*((-219367760505444264066678363667656867840000) + q*((-7453686649335978095716724793208712724480000) + q*((49317422531696318563424229898513683578880000) + q*((-10550140011215571678885989024060166635520000) + q*((-138091321465707531130276986843834026557440000) + q*((-38756272859702803123875716067358377246720000) + q*((10514087440408663101691519880259226828800000) + q*0)))))))) + ((b.choose 5:ℚ)*q^5*((-1948609855870536287086017431240316026880000) + q*((42279422829712027386758626493722735411200000) + q*((-79851783698975322125276590329655795384320000) + q*((-256393522286640133559087976023290061783040000) + q*((171156038611217566373189668812402594938880000) + q*((136991568930043945340063402420232907653120000) + q*0))))))) + ((b.choose 6:ℚ)*q^6*((12121856740532201059837734145867508613120000) + q*((-79049672391253153403638494711101207347200000) + q*((-199266932016201727457373833193755215134720000) + q*((509327032674690001912453790262163805306880000) + q*((293841424246205526078875683206516336230400000) + q*0)))))) + ((b.choose 7:ℚ)*q^7*((-24050014908675724760451839793036137594880000) + q*((-63201274171557576105718570341267564134400000) + q*((548625506302250157911413634722807960043520000) + q*((287106819830430007387079979972591353856000000) + q*0))))) + ((b.choose 8:ℚ)*q^8*((-4607369782409928423492043149816983715840000) + q*((270707812289534291798882559543121469767680000) + q*((136505748590369628005314290559014980812800000) + q*0)))) + ((b.choose 9:ℚ)*q^9*((51320635109997383315581855300858989772800000) + q*((25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_0] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_1 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 9, (b.choose l:ℚ)*q^(1+l)*auxCoeff 2 1 l q) = coordRow2_1 b q := by
  rw [expandRange9]
  change ((b.choose 0:ℚ)*q^1*((-4358005697098007088131157380548263936000) + q*((5478889471455269241654863087278227456000) + q*((41254195333126110426588530734962573312000) + q*((-51200800391295318155463433565031628800000) + q*((-276329061614916241310245273199418802176000) + q*((-70133281098379849753345057883940716544000) + q*((-112241644453006087073752325226315644928000) + q*((179899895082099880611389027399503970304000) + q*((133535638448106755383083450761534767104000) + q*((4603084055364275116431947777993342976000) + q*0))))))))))) + ((b.choose 1:ℚ)*q^2*((7657892320004272785720441777552359424000) + q*((138559843183248442914282136335047196672000) + q*((-841509076200521813979547692622487224320000) + q*((294649338379751067592537333654156738560000) + q*((425096193832525720215029011007221530624000) + q*((2381786457283831557807472285770156343296000) + q*((-687190407964414339988169241447612022784000) + q*((-1383625989528659548796775194070758719488000) + q*((-225451641454285616213454731051815403520000) + q*0)))))))))) + ((b.choose 2:ℚ)*q^3*((89820598015497537680947943630847344640000) + q*((-1633011900460826555295388151899572142080000) + q*((4654340638995085046824957769540268195840000) + q*((1092192537795502712707313018085656494080000) + q*((-1104465637614182948575815633509352996864000) + q*((-9440677393140500953229875494470918602752000) + q*((-1077444715513153372469812426719205785600000) + q*((1786792431549849661109281418420284293120000) + q*0))))))))) + ((b.choose 3:ℚ)*q^4*((-838961099734287662067931061857497907200000) + q*((7071385457491091681092701057340932096000000) + q*((-1217941991028433169154060898704839147520000) + q*((-44067158271792444618546187301830797557760000) + q*((22757814303428286108658768728808772075520000) + q*((30321275694673987131188394735410777948160000) + q*((4273000424675088393937318909826826240000000) + q*0)))))))) + ((b.choose 4:ℚ)*q^5*((2996346402943294204850666635307872419840000) + q*((-3465201793235903822792060875185743462400000) + q*((-96742087919414758882733674895351344005120000) + q*((181193070011782276938275933129832262533120000) + q*((63979518124022146225769337737642759946240000) + q*((-25091058493692119049199936638503123681280000) + q*0))))))) + ((b.choose 5:ℚ)*q^6*((-1654458331569183641739131397613226557440000) + q*((-78453441278070107578619547415573734359040000) + q*((321430275850961832655170075010064418078720000) + q*((-11308728071891664781369354226017826242560000) + q*((-95715209512721980024195943580120907776000000) + q*0)))))) + ((b.choose 6:ℚ)*q^7*((-22178917746367290216499994776219177451520000) + q*((232455362697816641449977652776474960199680000) + q*((-129821854219369061355915512328311254548480000) + q*((-125797132502434602317514668705301764505600000) + q*0))))) + ((b.choose 7:ℚ)*q^8*((60886205392750071639556912541146137231360000) + q*((-117231791980396019074695285253042046238720000) + q*((-73837447338385527447236870761807557427200000) + q*0)))) + ((b.choose 8:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_1] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_2 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 8, (b.choose l:ℚ)*q^(2+l)*auxCoeff 2 2 l q) = coordRow2_2 b q := by
  rw [expandRange8]
  change ((b.choose 0:ℚ)*q^2*((32927135143159204675342178000685760512000) + q*((-186588108718535501991156364576768917504000) + q*((372796651848447344886221395057107271680000) + q*((-424613976816341276206961664231840153600000) + q*((1386375427335514954444206058087227850752000) + q*((-1257405364703197004844823863356351840256000) + q*((104543112502987334513745664060113813504000) + q*((314939593403475159447192525244622438400000) + q*((-133170591902037743061089740728796446720000) + q*0)))))))))) + ((b.choose 1:ℚ)*q^3*((-158141377282366335488353481761688125440000) + q*((669461501984127059389806335549390192640000) + q*((-86768005680157276908825792962164162560000) + q*((596712115288185625631657033217972633600000) + q*((-3077011636663437083014479435115322671104000) + q*((1224749633842841869095777990923400511488000) + q*((326064756287775862626109745339081687040000) + q*((-579483307761289160142047410626137948160000) + q*0))))))))) + ((b.choose 2:ℚ)*q^4*((219367760505444264066678363667656867840000) + q*((2508730390522147603780040726660524277760000) + q*((-17349112980849772055450408073085939875840000) + q*((26165578182529619717410175868466228101120000) + q*((-8961124659765536747190281532248067932160000) + q*((-57932776492472847755330562778705428480000) + q*((6641301814260380527053912013074648268800000) + q*0)))))))) + ((b.choose 3:ℚ)*q^5*((1948609855870536287086017431240316026880000) + q*((-28503107757610642685181760950242000240640000) + q*((81126649748100710844209488050945282539520000) + q*((-34140623886309209060808664753750168043520000) + q*((-25165312487826870254138291107505677271040000) + q*((7935669239023075420454504745169248583680000) + q*0))))))) + ((b.choose 4:ℚ)*q^6*((-12121856740532201059837734145867508613120000) + q*((77178575228944718859686649694284247203840000) + q*((-30896129678012490035273434233024188252160000) + q*((-134681998051499031337682023478879091425280000) + q*((-49212028656345040736321963585281248460800000) + q*0)))))) + ((b.choose 5:ℚ)*q^7*((24050014908675724760451839793036137594880000) + q*((-2292301003602423957330385349695556812800000) + q*((-244823180403821909218856254454973459333120000) + q*((-118832263087425883025039050915933323264000000) + q*0))))) + ((b.choose 6:ℚ)*q^8*((4607369782409928423492043149816983715840000) + q*((-186570533918032229617862095014792454471680000) + q*((-94437109404618596914804058294850473164800000) + q*0)))) + ((b.choose 7:ℚ)*q^9*((-51320635109997383315581855300858989772800000) + q*((-25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_2] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_3 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 7, (b.choose l:ℚ)*q^(3+l)*auxCoeff 2 3 l q) = coordRow2_3 b q := by
  rw [expandRange7]
  change ((b.choose 0:ℚ)*q^3*((-89820598015497537680947943630847344640000) + q*((574683040221094629160778726374417367040000) + q*((-1139422119098898887276946642927416770560000) + q*((468470896614114729297936829493469511680000) + q*((-662617001164223121791747131093712633856000) + q*((-316500103861761690805331619807429132288000) + q*((1518516459128621657901399694320756326400000) + q*((680988612198549922525769152881481482240000) + q*0))))))))) + ((b.choose 1:ℚ)*q^4*((838961099734287662067931061857497907200000) + q*((-6023648910418333763328051853273375703040000) + q*((15788449546440154613445158225506813870080000) + q*((-24398495543751213647042613103863162470400000) + q*((18718302156767799391225488646526415667200000) + q*((-383138967122995437676256704822845112320000) + q*((-9109082858008780110688962584376414044160000) + q*0)))))))) + ((b.choose 2:ℚ)*q^5*((-2996346402943294204850666635307872419840000) + q*((13932600202198921240890663623440025518080000) + q*((-12660995932557052578620687645251322511360000) + q*((-7335492573886876439075592621585019699200000) + q*((-4772824239724121439373846923082255564800000) + q*((-3099586805689383703702861070619660779520000) + q*0))))))) + ((b.choose 3:ℚ)*q^6*((1654458331569183641739131397613226557440000) + q*((32224508623027092601667712846318419312640000) + q*((-142961447759882910463926906275223054581760000) + q*((75475304167201006551286532664318587043840000) + q*((77402673955726543489224761294404032921600000) + q*0)))))) + ((b.choose 4:ℚ)*q^7*((22178917746367290216499994776219177451520000) + q*((-176176527087476498233912783385145806684160000) + q*((180656604308512567448939076016672698531840000) + q*((137144798644421319560010233201650198118400000) + q*0))))) + ((b.choose 5:ℚ)*q^8*((-60886205392750071639556912541146137231360000) + q*((135735783828888723524838531326431010488320000) + q*((83089443262631879672308493798502039552000000) + q*0)))) + ((b.choose 6:ℚ)*q^9*((32816643261504678865438609227470025523200000) + q*((16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_3] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_4 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 6, (b.choose l:ℚ)*q^(4+l)*auxCoeff 2 4 l q) = coordRow2_4 b q := by
  rw [expandRange6]
  change ((b.choose 0:ℚ)*q^4*((-219367760505444264066678363667656867840000) + q*((2436225868291682888156643339887664168960000) + q*((-11310279906858407169045150957115350712320000) + q*((24539098054518951991352907996581509201920000) + q*((-21518673825813142089662820297628817817600000) + q*((2512001410174176215844273862801253990400000) + q*((10489508592175905734203214394004026163200000) + q*0)))))))) + ((b.choose 1:ℚ)*q^5*((-1948609855870536287086017431240316026880000) + q*((14726792685509257983604895406761265070080000) + q*((-38043680304491519130142396219796414791680000) + q*((37815291059465555275928694451461905448960000) + q*((2318755606042418071284903623059707002880000) + q*((-14031223600746902557554265336459013652480000) + q*0))))))) + ((b.choose 2:ℚ)*q^6*((12121856740532201059837734145867508613120000) + q*((-75307478066636284315734804677467287060480000) + q*((139286780586726564248806876577511317176320000) + q*((-52628747285416554368433145179872616775680000) + q*((-71307119594002716352125000703114267852800000) + q*0)))))) + ((b.choose 3:ℚ)*q^7*((-24050014908675724760451839793036137594880000) + q*((67785876178762424020379341040658677760000000) + q*((6654141028403018257176092642079009669120000) + q*((-16625650394073562471563268913254681804800000) + q*0))))) + ((b.choose 4:ℚ)*q^8*((-4607369782409928423492043149816983715840000) + q*((102433255546530167436841630486463439175680000) + q*((52368470218867565824293826030685965516800000) + q*0)))) + ((b.choose 5:ℚ)*q^9*((51320635109997383315581855300858989772800000) + q*((25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_4] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_5 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 5, (b.choose l:ℚ)*q^(5+l)*auxCoeff 2 5 l q) = coordRow2_5 b q := by
  rw [expandRange5]
  change ((b.choose 0:ℚ)*q^5*((2996346402943294204850666635307872419840000) + q*((-24399998611161938658989266371694307573760000) + q*((73964049967177414519071370599781713838080000) + q*((-87229168116823819235430935196674021130240000) + q*((10680932543083393705470688306036306083840000) + q*((38011900284934427586565411757743637790720000) + q*0))))))) + ((b.choose 1:ℚ)*q^6*((-1654458331569183641739131397613226557440000) + q*((14004424032015922375284121722936895733760000) + q*((-44722119896015868574300348759252276346880000) + q*((46720638982057282102336303796918566256640000) + q*((36394806114757672469262450015990290841600000) + q*0)))))) + ((b.choose 2:ℚ)*q^7*((-22178917746367290216499994776219177451520000) + q*((119897691477136355017847913993816653168640000) + q*((-128850084177661306910798929103316162969600000) + q*((-97171829676410653486923942397139641958400000) + q*0))))) + ((b.choose 3:ℚ)*q^8*((60886205392750071639556912541146137231360000) + q*((-154239775677381427974981777399819974737920000) + q*((-92341439186878231897380116835196521676800000) + q*0)))) + ((b.choose 4:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_5] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_6 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 4, (b.choose l:ℚ)*q^(6+l)*auxCoeff 2 6 l q) = coordRow2_6 b q := by
  rw [expandRange4]
  change ((b.choose 0:ℚ)*q^6*((-12121856740532201059837734145867508613120000) + q*((73436380904327849771782959660650326917120000) + q*((-125905020709940495183226493839706171637760000) + q*((15597219639071346305605223567313390796800000) + q*((49212028656345040736321963585281248460800000) + q*0)))))) + ((b.choose 1:ℚ)*q^7*((24050014908675724760451839793036137594880000) + q*((-133279451353922424083428296731621798707200000) + q*((165881611824006514973626850715875388948480000) + q*((119266920614068329102726979514972661350400000) + q*0))))) + ((b.choose 2:ℚ)*q^8*((4607369782409928423492043149816983715840000) + q*((-18295977175028105255821165958134423879680000) + q*((-10299831033116534733783593766521457868800000) + q*0)))) + ((b.choose 3:ℚ)*q^9*((-51320635109997383315581855300858989772800000) + q*((-25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_6] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_7 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 3, (b.choose l:ℚ)*q^(7+l)*auxCoeff 2 7 l q) = coordRow2_7 b q := by
  rw [expandRange3]
  change ((b.choose 0:ℚ)*q^7*((22178917746367290216499994776219177451520000) + q*((-63618855866796211801783044602487499653120000) + q*((-25597706173184720258504928411758352138240000) + q*((5878225598402604098255796291770096025600000) + q*0))))) + ((b.choose 1:ℚ)*q^8*((-60886205392750071639556912541146137231360000) + q*((172743767525874132425125023473208938987520000) + q*((101593435111124584122451739871891003801600000) + q*0)))) + ((b.choose 2:ℚ)*q^9*((32816643261504678865438609227470025523200000) + q*((16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_7] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_8 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 2, (b.choose l:ℚ)*q^(8+l)*auxCoeff 2 8 l q) = coordRow2_8 b q := by
  rw [expandRange2]
  change ((b.choose 0:ℚ)*q^8*((-4607369782409928423492043149816983715840000) + q*((-65841301196473956925199298570194591416320000) + q*((-31768808152634496356726638497643049779200000) + q*0)))) + ((b.choose 1:ℚ)*q^9*((51320635109997383315581855300858989772800000) + q*((25660317554998691657790927650429494886400000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_8] <;> ring_nf <;> simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coordRowSpec2_9 (b : ℕ) (q : ℚ) :
    (∑ l ∈ range 1, (b.choose l:ℚ)*q^(9+l)*auxCoeff 2 9 l q) = coordRow2_9 b q := by
  rw [expandRange1]
  change ((b.choose 0:ℚ)*q^9*((-32816643261504678865438609227470025523200000) + q*((-16408321630752339432719304613735012761600000) + q*0))) = _
  simp only [evalNumericChoose]
  norm_num [numericChoose,coordRow2_9] <;> ring_nf <;> simp
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem coordinateBasis0 (q : ℚ) (a b : ℕ) :
    (∑ h ∈ range 10, ∑ l ∈ range (10-h), (a.choose h : ℚ) * (b.choose l : ℚ) *
      q^(h+l) * auxCoeff 0 h l q) * 3 =
    (coefficientScale : ℚ)*(2+q)*normalGain0 (q*a-1) (q*(b+1)) q := by
  have grouping (h : ℕ) :
      (∑ l ∈ range (10-h), (a.choose h : ℚ)*(b.choose l : ℚ)*q^(h+l)*auxCoeff 0 h l q) =
      (a.choose h : ℚ)*(∑ l ∈ range (10-h), (b.choose l : ℚ)*q^(h+l)*auxCoeff 0 h l q) := by
    simp only [mul_sum,mul_assoc]
  simp_rw [grouping]
  rw [expandRange10]
  simp only [Nat.reduceSub,coordRowSpec0_0,coordRowSpec0_1,coordRowSpec0_2,coordRowSpec0_3,coordRowSpec0_4,coordRowSpec0_5,coordRowSpec0_6,coordRowSpec0_7,coordRowSpec0_8,coordRowSpec0_9]
  simp only [evalNumericChoose]
  have lastValue : auxCoeff 0 9 0 q = ((-51320635109997383315581855300858989772800000)+q*((-25660317554998691657790927650429494886400000)+q*0)) := rfl
  norm_num [lastValue,coordRow0_0,coordRow0_1,coordRow0_2,coordRow0_3,coordRow0_4,coordRow0_5,coordRow0_6,coordRow0_7,coordRow0_8,coordRow0_9,numericChoose,coefficientScale,normalGain0]
  ring
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem coordinateBasis1 (q : ℚ) (a b : ℕ) :
    (∑ h ∈ range 10, ∑ l ∈ range (10-h), (a.choose h : ℚ) * (b.choose l : ℚ) *
      q^(h+l) * auxCoeff 1 h l q) * 3 =
    (coefficientScale : ℚ)*(2+q)*normalGain1 (q*a-1) (q*(b+1)) q := by
  have grouping (h : ℕ) :
      (∑ l ∈ range (10-h), (a.choose h : ℚ)*(b.choose l : ℚ)*q^(h+l)*auxCoeff 1 h l q) =
      (a.choose h : ℚ)*(∑ l ∈ range (10-h), (b.choose l : ℚ)*q^(h+l)*auxCoeff 1 h l q) := by
    simp only [mul_sum,mul_assoc]
  simp_rw [grouping]
  rw [expandRange10]
  simp only [Nat.reduceSub,coordRowSpec1_0,coordRowSpec1_1,coordRowSpec1_2,coordRowSpec1_3,coordRowSpec1_4,coordRowSpec1_5,coordRowSpec1_6,coordRowSpec1_7,coordRowSpec1_8,coordRowSpec1_9]
  simp only [evalNumericChoose]
  have lastValue : auxCoeff 1 9 0 q = ((-84137278371502062181020464528329015296000000)+q*((-42068639185751031090510232264164507648000000)+q*0)) := rfl
  norm_num [lastValue,coordRow1_0,coordRow1_1,coordRow1_2,coordRow1_3,coordRow1_4,coordRow1_5,coordRow1_6,coordRow1_7,coordRow1_8,coordRow1_9,numericChoose,coefficientScale,normalGain1]
  ring
end A402155Cert

namespace A402155Cert
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem coordinateBasis2 (q : ℚ) (a b : ℕ) :
    (∑ h ∈ range 10, ∑ l ∈ range (10-h), (a.choose h : ℚ) * (b.choose l : ℚ) *
      q^(h+l) * auxCoeff 2 h l q) * 3 =
    (coefficientScale : ℚ)*(2+q)*normalGain2 (q*a-1) (q*(b+1)) q := by
  have grouping (h : ℕ) :
      (∑ l ∈ range (10-h), (a.choose h : ℚ)*(b.choose l : ℚ)*q^(h+l)*auxCoeff 2 h l q) =
      (a.choose h : ℚ)*(∑ l ∈ range (10-h), (b.choose l : ℚ)*q^(h+l)*auxCoeff 2 h l q) := by
    simp only [mul_sum,mul_assoc]
  simp_rw [grouping]
  rw [expandRange10]
  simp only [Nat.reduceSub,coordRowSpec2_0,coordRowSpec2_1,coordRowSpec2_2,coordRowSpec2_3,coordRowSpec2_4,coordRowSpec2_5,coordRowSpec2_6,coordRowSpec2_7,coordRowSpec2_8,coordRowSpec2_9]
  simp only [evalNumericChoose]
  have lastValue : auxCoeff 2 9 0 q = ((-32816643261504678865438609227470025523200000)+q*((-16408321630752339432719304613735012761600000)+q*0)) := rfl
  norm_num [lastValue,coordRow2_0,coordRow2_1,coordRow2_2,coordRow2_3,coordRow2_4,coordRow2_5,coordRow2_6,coordRow2_7,coordRow2_8,coordRow2_9,numericChoose,coefficientScale,normalGain2]
  ring
end A402155Cert

namespace A402155Cert
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem normalizedGain0 (m : ℕ) (x y : ℤ) (hm : 0 < m) :
    normalGain0 ((x:ℚ)/m) ((y:ℚ)/m) (1/(m:ℚ)) * (m:ℚ)^9 =
      (signedGain 0 (potential m) x y : ℚ) := by
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold normalGain0 signedGain potential
  push_cast
  field_simp [nz]
  ring
end A402155Cert

namespace A402155Cert
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem normalizedGain1 (m : ℕ) (x y : ℤ) (hm : 0 < m) :
    normalGain1 ((x:ℚ)/m) ((y:ℚ)/m) (1/(m:ℚ)) * (m:ℚ)^9 =
      (signedGain 1 (potential m) x y : ℚ) := by
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold normalGain1 signedGain potential
  push_cast
  field_simp [nz]
  ring
end A402155Cert

namespace A402155Cert
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem normalizedGain2 (m : ℕ) (x y : ℤ) (hm : 0 < m) :
    normalGain2 ((x:ℚ)/m) ((y:ℚ)/m) (1/(m:ℚ)) * (m:ℚ)^9 =
      (signedGain 2 (potential m) x y : ℚ) := by
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold normalGain2 signedGain potential
  push_cast
  field_simp [nz]
  ring
end A402155Cert

namespace A402155Cert
open Finset

theorem physicalBasis (g m a b : ℕ) (hg : g<3) (hm : 0 < m) :
    (∑ h ∈ range 10, ∑ l ∈ range (10-h), (a.choose h : ℚ)*(b.choose l : ℚ)*
       (1/(m:ℚ))^(h+l)*auxCoeff g h l (1/(m:ℚ))) =
    (coefficientScale : ℚ)*(2+1/(m:ℚ))*
      (signedGain g (potential m) ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1) : ℚ)/(3*(m:ℚ)^9) := by
  let q : ℚ := 1/m
  let x : ℤ := (a:ℤ)-(m:ℤ)
  let y : ℤ := (b:ℤ)+1
  let f := normalGain g ((x:ℚ)/m) ((y:ℚ)/m) q
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hX : ((x:ℚ)/m) = q*a-1 := by dsimp [x,q]; push_cast; field_simp
  have hY : ((y:ℚ)/m) = q*(b+1) := by dsimp [y,q]; push_cast; ring
  have coord : (∑ h ∈ range 10, ∑ l ∈ range (10-h), (a.choose h : ℚ)*(b.choose l : ℚ)*
        q^(h+l)*auxCoeff g h l q)*3 = (coefficientScale : ℚ)*(2+q)*f := by
    dsimp only [f]
    rw [hX,hY]
    interval_cases g
    · exact coordinateBasis0 q a b
    · exact coordinateBasis1 q a b
    · exact coordinateBasis2 q a b
  have phys : f*(m:ℚ)^9 = (signedGain g (potential m) x y : ℚ) := by
    dsimp only [f,q]
    interval_cases g
    · exact normalizedGain0 m x y hm
    · exact normalizedGain1 m x y hm
    · exact normalizedGain2 m x y hm
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))).2
  change _ * (3 * (m:ℚ)^9) = (coefficientScale:ℚ)*(2+q)*(signedGain g (potential m) x y:ℚ)
  rw [← mul_assoc,coord,mul_assoc,phys]
end A402155Cert

namespace A402155Cert
open Finset A402155Bernstein

private theorem peakScale (c : ℚ) (hc : 0 ≤ c) (x y z : ℤ) :
    peak (c*(x:ℚ)) (c*(y:ℚ)) (c*(z:ℚ)) =
    c * ((max 0 (max x (max y z)) : ℤ) : ℚ) := by
  simp [peak,mul_max_of_nonneg _ _ hc]

/-- Convert the rational Bernstein envelope back to the unnormalized
integer rotor discrepancy. The two external inputs are the physical basis
identities and the eleven finite column comparisons. -/
theorem scoreOfPhysicalColumns (m : ℕ) (hm : 56 ≤ m) (F : ℕ → ℤ → ℤ → ℤ)
    (peakGain : ∀ x y, max 0 (max (F 0 x y) (max (F 1 x y) (F 2 x y))) =
      gain (potential m) x y)
    (physical : ∀ g a b : ℕ, g < 3 →
      (∑ h ∈ range 10, ∑ l ∈ range (10-h),
        (a.choose h : ℚ)*(b.choose l : ℚ)*(1/(m:ℚ))^(h+l)*auxCoeff g h l (1/(m:ℚ))) =
      (coefficientScale : ℚ)*(2+1/(m:ℚ))*
        (F g ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1) : ℚ)/(3*(m:ℚ)^9))
    (columns : ∀ t ∈ range 11,
      triangle 110 (fun i j => peak (coefValue 0 t i j : ℚ) (coefValue 1 t i j : ℚ)
        (coefValue 2 t i j : ℚ)) < (((110+2:ℕ).choose 2 : ℚ) * (floorCoeff t : ℚ))) :
    A402155Cert.interior m (gain (potential m)) < bottom m (potential m) := by
  let N := 2*m-1
  let q : ℚ := 1 / (m:ℚ)
  let Q := simpleBinomial 10 (56*q)
  let H := fun g t i j => (coefValue g t i j : ℚ)
  let c := (coefficientScale : ℚ)*(2+q)/(3*(m:ℚ)^9)
  have mpos : 0 < m := by omega
  have mp : (0:ℚ) < m := by exact_mod_cast mpos
  have w : 110 ≤ N := by dsimp [N]; omega
  have width : N+1 = 2*m := by dsimp [N]; omega
  have area : (N+2).choose 2 = (2*m+1)*m := by
    rw [show N+2=2*m+1 by omega,Nat.choose_two_right,Nat.add_sub_cancel]
    rw [show (2*m+1)*(2*m)=(2*m+1)*m*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have widthQ : (N:ℚ)+1 = 2*(m:ℚ) := by exact_mod_cast width
  have scaled : q*((N:ℚ)+1)=2 := by rw [widthQ]; dsimp [q]; field_simp
  have ulower : 0 ≤ 56*q := by dsimp [q]; positivity
  have u₁ : 56*q ≤ 1 := by
    dsimp [q]
    rw [mul_one_div,div_le_iff₀ mp,one_mul]
    exact_mod_cast hm
  have cp : 0 < c := by
    have L : (0:ℚ)<coefficientScale := by norm_num [coefficientScale]
    dsimp [c,q]
    positivity
  have bound := envelopeStrict N 110 10 w
    (Q:=Q) (fun t _ => simpleBinomial_nonneg 10 ulower u₁ t) (simpleBinomial_sum 10 (56*q))
    (H 0) (H 1) (H 2) (fun t => (floorCoeff t : ℚ)) columns
  have point (g a b : ℕ) (h : g < 3) (ab : a+b ≤ N) :
      mix N 110 10 Q (H g) a b = c * (F g ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1) : ℚ) := by
    rw [contractAux N g a b q h ab w scaled,physical g a b h]
    dsimp [c,q]
    ring
  have total :
      triangle N (fun a b => peak (mix N 110 10 Q (H 0) a b) (mix N 110 10 Q (H 1) a b)
        (mix N 110 10 Q (H 2) a b)) =
      c*(A402155Cert.interior m (gain (potential m)) : ℚ) := by
    unfold triangle A402155Cert.interior
    simp only [Int.cast_sum,mul_sum,width]
    apply sum_congr rfl
    intro a ha
    have inA := mem_range.mp ha
    have height : N-a+1 = 2*m-a := by omega
    rw [height]
    apply sum_congr rfl
    intro b hb
    have inB := mem_range.mp hb
    have ab : a+b≤N := by omega
    simp only [point 0 a b (by decide) ab, point 1 a b (by decide) ab,
      point 2 a b (by decide) ab, peakScale c cp.le,peakGain]
  have floor : (∑ t ∈ range (10+1), Q t*(floorCoeff t : ℚ)) =
      (coefficientScale : ℚ)*(bottom m (potential m) : ℚ)/(3*(m:ℚ)^11) := by
    simpa only [Q,q,simpleBinomial,mul_one_div] using normalizedBottom m mpos
  have factor : (((2*m+1)*m : ℕ) : ℚ)*((coefficientScale : ℚ)*(bottom m (potential m) : ℚ) /
      (3*(m:ℚ)^11)) = c*(bottom m (potential m) : ℚ) := by
    dsimp [c,q]
    push_cast
    field_simp [mp.ne']
  rw [total,area,floor,factor] at bound
  exact_mod_cast lt_of_mul_lt_mul_left bound cp.le

theorem scoreOfSignedColumns (m : ℕ) (hm : 56 ≤ m)
    (physical : ∀ g a b : ℕ, g < 3 →
      (∑ h ∈ range 10, ∑ l ∈ range (10-h),
        (a.choose h : ℚ)*(b.choose l : ℚ)*(1/(m:ℚ))^(h+l)*auxCoeff g h l (1/(m:ℚ))) =
      (coefficientScale : ℚ)*(2+1/(m:ℚ))*
        (signedGain g (potential m) ((a:ℤ)-(m:ℤ)) ((b:ℤ)+1) : ℚ)/(3*(m:ℚ)^9))
    (columns : ∀ t ∈ range 11,
      triangle 110 (fun i j => peak (coefValue 0 t i j : ℚ) (coefValue 1 t i j : ℚ)
        (coefValue 2 t i j : ℚ)) < (((110+2:ℕ).choose 2 : ℚ) * (floorCoeff t : ℚ))) :
    A402155Cert.interior m (gain (potential m)) < bottom m (potential m) :=
  scoreOfPhysicalColumns m hm _ (fun _ _ => rfl) physical columns

end A402155Cert

namespace A402155Small

open OMA.S_oeis_a402155

private def signed : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def localCell (p : ℤ × ℤ) : Prop :=
  -24 ≤ p.1 ∧ p.1 < 56 ∧ 0 ≤ p.2 ∧ p.2 < 33

private instance (p : ℤ × ℤ) : Decidable (localCell p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def address (p : ℤ × ℤ) : ℕ :=
  if localCell p then (p.1+24+80*p.2).toNat else 2640+Nat.pair (signed p.1) (signed p.2)

private structure Replay where
  lo : ℕ := 0
  hi : ℕ := 0
  pos : ℤ × ℤ := (0,1)
  far : ℤ := 0
  good : Bool := true
  deriving DecidableEq

private def readArrow (s : Replay) (p : ℤ × ℤ) : ℕ :=
  (if s.lo.testBit (address p) then 1 else 0) +
  (if s.hi.testBit (address p) then 2 else 0)

private def advance (s : Replay) : Replay :=
  let p := s.pos
  let q := if p.2 = 0 then (0,1) else p + dir (readArrow s p)
  let bit := (1 : ℕ) <<< address p
  let lo := if p.2 = 0 then s.lo else s.lo ^^^ bit
  let hi := if p.2 ≠ 0 ∧ s.lo.testBit (address p) then s.hi ^^^ bit else s.hi
  ⟨lo,hi,q,max s.far q.1,s.good && (q.2 != 0 || decide (-q.1 ≤ max s.far q.1))⟩

private def run : ℕ → Replay → Replay
  | 0,s => s
  | n+1,s => run n (advance s)
private theorem addr_inj {p q : ℤ × ℤ} (h : address p = address q) : p=q := by
  have inh {i j : ℤ} (h : signed i = signed j) : i=j := by
    cases i <;> cases j <;> simp [signed] at h ⊢ <;> omega
  by_cases hp : localCell p <;> by_cases hq : localCell q
  · simp only [address, if_pos hp, if_pos hq] at h
    unfold localCell at hp hq
    have py : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with u | u | u <;> omega
    exact Prod.ext (by omega) py
  · simp only [address, if_pos hp, if_neg hq] at h
    unfold localCell at hp
    omega
  · simp only [address, if_neg hp, if_pos hq] at h
    unfold localCell at hq
    omega
  · simp only [address, if_neg hp, if_neg hq, Nat.add_right_inj] at h
    have he := Nat.pair_eq_pair.mp h
    exact Prod.ext (inh he.1) (inh he.2)

private theorem evolve (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

private structure Represents (t : ℕ) (s : Replay) : Prop where
  position : s.pos = (st t).pos
  rotor : ∀ v, readArrow s v = (st t).rot v
  peak : ∃ i ≤ t, s.far = (st i).pos.1
  earlier : s.good = true → ∀ k ≤ t, (st k).pos.2=0 →
    ∃ i ≤ k, -(st k).pos.1 ≤ (st i).pos.1

private theorem start : Represents 0 {} := by
  refine ⟨rfl,fun v => ?_,⟨0,le_rfl,rfl⟩,?_⟩
  · change readArrow {} v = 0
    simp [readArrow]
  intro _ k hk ha
  have : k=0 := by omega
  subst k
  contradiction

private theorem go {t s} (a : Represents t s) : Represents (t+1) (advance s) := by
  have pp : (advance s).pos = (st (t+1)).pos := by
    rw [evolve]
    simp [advance,step,a.rotor,a.position]
    split <;> rfl
  have ar : ∀ v, readArrow (advance s) v = (st (t+1)).rot v := by
    intro v
    rw [evolve]
    by_cases z : s.pos.2=0
    · have z' : (st t).pos.2=0 := a.position ▸ z
      simpa [readArrow,advance,step,z,z'] using a.rotor v
    · have z' : (st t).pos.2≠0 := a.position ▸ z
      by_cases same : v=s.pos
      · subst v
        simp only [step,←a.position]
        rw [←a.rotor]
        cases lo : s.lo.testBit (address s.pos) <;> cases hi : s.hi.testBit (address s.pos) <;>
          simp [advance,readArrow,z,Nat.testBit_xor,Nat.one_shiftLeft,lo,hi]
      · have keys : address s.pos ≠ address v := fun he => same (addr_inj he).symm
        have vp : v ≠ (st t).pos := a.position ▸ same
        simp only [step,if_neg z',Function.update_of_ne vp]
        rw [←a.rotor]
        by_cases lo : s.lo.testBit (address s.pos) <;>
          simp [advance,readArrow,z,lo,Nat.testBit_xor,Nat.one_shiftLeft,keys]
  have hfar : (advance s).far = max s.far (st (t+1)).pos.1 := by
    change max s.far (advance s).pos.1 = _
    rw [pp]
  have pk : ∃ i ≤ t+1, (advance s).far = (st i).pos.1 := by
    rw [hfar]
    rcases le_total s.far (st (t+1)).pos.1 with le | le
    · exact ⟨t+1,le_rfl,max_eq_right le⟩
    · obtain ⟨i,hi,eq⟩ := a.peak
      exact ⟨i,by omega,(max_eq_left le).trans eq⟩
  refine ⟨pp,ar,pk,?_⟩
  intro good k hk ha
  change (s.good && ((advance s).pos.2 != 0 || decide (-(advance s).pos.1 ≤ (advance s).far))) = true at good
  obtain ⟨old,endGood⟩ := Bool.and_eq_true_iff.mp good
  rcases eq_or_lt_of_le hk with eq | lt
  · subst k
    rw [pp,ha] at endGood
    have lower : -(st (t+1)).pos.1 ≤ (advance s).far := by simpa using endGood
    obtain ⟨i,hi,eq⟩ := pk
    exact ⟨i,hi,eq ▸ lower⟩
  · exact a.earlier old k (by omega) ha

private theorem running (n : ℕ) {t s} (a : Represents t s) : Represents (t+n) (run n s) := by
  induction n generalizing t s with
  | zero => simpa [run] using a
  | succ n ih =>
    rw [run]
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 n] using ih (go a)



private def snap0 : Replay := ⟨0x0, 0x0, (0,1), 0, true⟩
private def snap4 : Replay := ⟨0x7c0000000000000000083c000000000000000017dc000000000000000027ec000000000000000047f400000000000000008068200000000000000101764000000000000002038d800000000000000405028000000000000008019be000000000000000000000000, 0x78200000000000000000f4300000000000000001e6380000000000000003c73c00000000000000078500000000000000000f8cc2000000000000001fa706000000000000003fec26000000000000007fc9d4000000000000000000000000, (-2,2), 15, true⟩
private def snap8 : Replay := ⟨0x203e00000000000000005fde00000000000000009fee00000000000000011ff600000000000000021ffa00000000000000041fde000000000000000800e2080000000000001007ae1800000000000020096ca800000000000040121d48000000000000800370c80000000000010002ecb800000000000000000000000, 0x1fc000000000000000003f6100000000000000007e718000000000000000fc79c000000000000001f87de000000000000003f045f000000000000007e020000000000000000fe619100000000000001fecd8300000000000003ffe3b700000000000007ff0fc30000000000000fff9aa6000000000000000000000000, (1,3), 20, true⟩
private def snap12 : Replay := ⟨0xfe000000000000000040be0000000000000000bfde00000000000000013fee00000000000000023ff600000000000000043ffa00000000000000083fde0000000000000010046904000000000000200b9708000000000000401020500000000000008021a5a0000000000001000733a0000000000002000a7edc000000000004000b3b5c00000000000000000000000, 0x3f4100000000000000007e618000000000000000fc71c000000000000001f879e000000000000003f07df000000000000007e045f80000000000000fc3a6000000000000001fc682840000000000003fcc380c0000000000007fdc785c000000000000ffc2125c000000000001ffe61e78000000000003fff29c3000000000000000000000000, (1,5), 22, true⟩
private def snap16 : Replay := ⟨0xfe0000000000000000807e00000000000000017fbe00000000000000027fde00000000000000047fee00000000000000087ff600000000000000107ffa00000000000000207fc2000000000000004000ec020000000000008008b3040000000000010017770800000000000200264d50000000000004004593200000000000080008b4500000000000100010de3e000000000020001437de00000000000000000000000, 0x7f010000000000000000fe818000000000000001fcc1c000000000000003f8e1e000000000000007f0f1f00000000000000fe0f9f80000000000001fc0c1fc0000000000003f80b0000000000000007f87ba02000000000000ff8e6686000000000001ff9db20e000000000003ffbefcde000000000007ff87d60e00000000000fffcc93ac00000000001fffe7f82800000000000000000000000, (3,5), 25, true⟩
private def snap20 : Replay := ⟨0x1007e0000000000000002ffbe0000000000000004ffde0000000000000008ffee0000000000000010fff60000000000000020fffa0000000000000040fffc0000000000000080ffc2000000000000010001ea0000000000000200087202000000000004001fab0400000000000800287908000000000010004b0c500000000000200085efa0000000000040000c74d000000000008000111e6e0000000001000017402e00000000000000000000000, 0xff800000000000000001fec10000000000000003fce18000000000000007f8f1c00000000000000ff0f9e00000000000001fe0fdf00000000000003fc0fff80000000000007f80c3fc000000000000ff00b3fe000000000001ff063f02000000000003ff152d86000000000007ff3051ce00000000000fff71c75e00000000001ffff467fe00000000003fff82772e00000000007fffc89c3c0000000000ffffe6861800000000000000000000000, (-1,1), 28, true⟩
private def snap24 : Replay := ⟨0x1ff0000000000000002017f0000000000000005ffbf0000000000000009ffdf0000000000000011ffef0000000000000021fff70000000000000041fffb0000000000000081fffd0000000000000101ffc3000000000000020001ee00800000000004001e7181800000000008002fa78280000000001000443a248000000000200089414880000000004001073b308000000000800013fce8800000000100000e8d5f800000000200003c812f80000000000000000000000, 0x1fe808000000000000003fcc0c000000000000007f8e0e00000000000000ff0f0f00000000000001fe0f8f80000000000003fc0fcfc0000000000007f80fefe000000000000ff00c2ff000000000001fe00b200000000000003fe1c3901000000000007fe39154300000000000ffe73d80700000000001ffef5f12f00000000003ffff31c1f00000000007fff0e86470000000000ffff87c6960000000001ffffe25c9400000000000000000000000, (1,1), 29, true⟩
private def snap28 : Replay := ⟨0x1ff0000000000000002017f0000000000000005ffbf0000000000000009ffdf0000000000000011ffef0000000000000021fff70000000000000041fffb0000000000000081fffd0000000000000101ffc2000000000000020003ef030000000000040012f180800000000008002fad810000000000100040de020000000000200084bb14000000000040010993380000000000800014ccc8000000000100002a6d37800000000200002a5de7800000000400002f449f80000000000000000000000, 0x1fe808000000000000003fcc0c000000000000007f8e0e00000000000000ff0f0f00000000000001fe0f8f80000000000003fc0fcfc0000000000007f80fefe000000000000ff00c203000000000001fe00b3ff000000000003fe0d3900000000000007fe196f4080000000000ffe3073e180000000001ffe72570380000000003ffef403a780000000007ffe0047e78000000000ffff19762f0000000001ffff81e4de0000000003ffffd0667400000000000000000000000, (-10,11), 30, true⟩
private def snap32 : Replay := ⟨0x1ff000000000000000400ff000000000000000bff7f0000000000000013ffbf0000000000000023ffdf0000000000000043ffef0000000000000083fff70000000000000103fffb0000000000000203fffd0000000000000403ffdd000000000000080003ec804000000000100010f280800000000020003ea28100000000004000525c1200000000008000943ba4000000000100011a29880000000002000208e8d40000000004000008bafbc00000000800002e8e73c000000010000064b29fc0000000000000000000000, 0x3fe008000000000000007fd00c00000000000000ff980e00000000000001ff1c0f00000000000003fe1e0f80000000000007fc1f0fc000000000000ff81f8fe000000000001ff01fcff000000000003fe01a0ff800000000007fc01320000000000000ffc0c384040000000001ffc2a5160c0000000003ffc633801c0000000007ffce21f13c000000000fffde5d877c000000001ffffe7d803c000000003fffe069d278000000007ffff31490f000000000fffffc0108a00000000000000000000000, (-8,1), 32, true⟩
private def snap36 : Replay := ⟨0x1ff000000000000000800ff0000000000000017ff7f0000000000000027ffbf0000000000000047ffdf0000000000000087ffef0000000000000107fff70000000000000207fffb0000000000000407fffd0000000000000807ff81000000000000100403dd000000000000200420ec80400000000040045f7280800000000080049cc6810000000001000502b412000000000200060862240000000004000415f918000000000800001be8e4000000001000002a0aebc0000000200000177f13c000000040000076a26fc0000000000000000000000, 0x7fe00800000000000000ffd00c00000000000001ff980e00000000000003ff1c0f00000000000007fe1e0f8000000000000ffc1f0fc000000000001ff81f8fe000000000003ff01fcff000000000007fe0180ff80000000000ffc0160ffc0000000001ffc1c720040000000003ffc3a7840c0000000007ffc70f161c000000000fffce1f203c000000001fffde87f97c000000003fffffd950fc000000007fffc061793c00000000ffffe167697800000001fffff0836ef000000003fffffc13d1a00000000000000000000000, (2,3), 34, true⟩
private def snap40 : Replay := ⟨0x800ff8000000000000017ff7f8000000000000027ffbf8000000000000047ffdf8000000000000087ffef8000000000000107fff78000000000000207fffb8000000000000407fffd8000000000000807fffe8000000000001007ffbd800000000000200003dd002000000000400020e8c0400000000080005f74c0800000000100009cc6c10000000002000048b312000000000400017218ac000000000800020d3498000000001000041269a7e00000002000002a64abe0000000400000498b33e0000000800000d5678fe0000000000000000000000, 0x7ff00000000000000000ffd80400000000000001ff9c0600000000000003ff1e0700000000000007fe1f078000000000000ffc1f87c000000000001ff81fc7e000000000003ff01fe7f000000000007fe01ff7f80000000000ffc01817fc0000000001ff801430000000000003ff81c608020000000007ff83a6ea06000000000fff870e3b0e000000001fff827e209e000000003fff9cbe09be000000007fffbc52a0fe00000000fffffebfd57c00000001ffffc245f5f800000003ffffe77ef9f000000007fffff9ee4fa00000000000000000000000, (10,7), 35, true⟩
private def snap44 : Replay := ⟨0x3ff800000000000001002ff800000000000002fff7f800000000000004fffbf800000000000008fffdf800000000000010fffef800000000000020ffff7800000000000040ffffb800000000000080ffffd800000000000100ffffe800000000000200fffbd800000000000400003dd00100000000080007ce8c030000000010000bf64c05000000002000120c6c0900000000400022bb3091000000008000432aa9a100000001000082414a410000000200000227d17f000000040000052c92bf00000008000001b7933f0000001000000cd54aff0000000000000000000000, 0xffd00400000000000001ff980600000000000003ff1c0700000000000007fe1e078000000000000ffc1f07c000000000001ff81f87e000000000003ff01fc7f000000000007fe01fe7f80000000000ffc01ff7fc0000000001ff801817fe0000000003ff001430000000000007ff07860802000000000fff0f25ea06000000001fff1e0b3b0e000000003fff3e66a01e000000007fff7e97493e00000000ffffff81b37e00000001ffff80379d7c00000003ffffc386cff800000007ffffe0d18bf00000000ffffff8d1c3a00000000000000000000000, (1,7), 36, true⟩
private def snap48 : Replay := ⟨0x2000ff800000000000005fff7f800000000000009fffbf800000000000011fffdf800000000000021fffef800000000000041ffff7800000000000081ffffb800000000000101ffffd800000000000201ffffe800000000000401fffbd800000000000801fffdd800000000001001040ec4010000000020010be62c0300000000400113fa6c05000000008001221f5089000000010001431be11100000002000182bfa821000000040001019434c100000008000006a2d321000000100000091fcb5f0000002000001ac8769f0000000000001aa89d7f0000000000000000000000, 0x1fff00000000000000003ffd80400000000000007ff9c060000000000000fff1e070000000000001ffe1f078000000000003ffc1f87c000000000007ff81fc7e00000000000fff01fe7f00000000001ffe01ff7f80000000003ffc01817fc0000000007ff801437fe000000000fff03e63800000000001fff07b58a02000000003fff0f291b06000000007fff1e05200e00000000ffff3ec59c9e00000001ffff7f845fbe00000003fffffeefce7e00000007ffff07be8a9e0000000fffff8edab8bc0000001fffffd16f91780000003ffffff46ef0d00000000000000000000000, (38,1), 38, true⟩
private def snap52 : Replay := ⟨0x3ff800000000000002002ff800000000000005fff7f800000000000009fffbf800000000000011fffdf800000000000021fffef800000000000041ffff7800000000000081ffffb800000000000101ffffd800000000000201ffffe800000000000401fffdd800000000000801041ed800000000001001ebe7440100000000200023faac0200000000400013cd2c04000000008000202a508800000001000041fbe1100000000200008259682000000004000101b2b4c00000000800000697d3bf000000100000091d7b5f0000002000001adea69f0000004000001abaed7f0000000000000000000000, 0x1ffd00400000000000003ff980600000000000007ff1c070000000000000ffe1e078000000000001ffc1f07c000000000003ff81f87e000000000007ff01fc7f00000000000ffe01fe7f80000000001ffc01ff7fc0000000003ff801a17fe0000000007ff03f337ff000000000fff07bbb801000000001ffe3f2e8a03000000003ffe1e0fdb07000000007ffe3c1e600f00000000fffe7d82dc9f00000001fffeff205fbf00000003fffffe8ace7f00000007ffff078d8b3e0000000fffff8ecd8a7c0000001fffffd167d5780000003ffffff46698d00000000000000000000000, (13,10), 38, true⟩
private def snap56 : Replay := ⟨0x3ff800000000000002001ff800000000000005ffeff800000000000009fff7f800000000000011fffbf800000000000021fffdf800000000000041fffef800000000000081ffff7800000000000101ffffb800000000000201ffffd800000000000401fffc0800000000000801fffdd800000000001000007ed400800000002000044704010000000040000fb8d402000000008000179a740400000001000024473048000000020000451318d00000000400008268236000000008000101b30290000000100000069dd33f8000002000000992fd5f8000004000001ae6729f8000008000001aa3157f8000000000000000000000, 0x1ffc00400000000000003ffa00600000000000007ff30070000000000000ffe38078000000000001ffc3c07c000000000003ff83e07e000000000007ff03f07f00000000000ffe03f87f80000000001ffc03fc7fc0000000003ff803bf7fe0000000007ff003217ff000000000ffe00233000000000001ffe03bb8200800000003ffe0b2ce301800000007ffe1a0b2b8380000000fffe3827000780000001fffe791ac48f80000003fffefb3f199f80000007fffffc83e10f8000000fffff068ef9af0000001fffff8e82fb6e0000003fffffd15e4f6c0000007ffffff4410cc80000000000000000000000, (6,10), 39, true⟩
private def snap60 : Replay := ⟨0x4001ff80000000000000bffeff800000000000013fff7f800000000000023fffbf800000000000043fffdf800000000000083fffef800000000000103ffff7800000000000203ffffb800000000000403ffffd800000000000803ffffe800000000001003fff81800000000002002007dd800000000004002083ed40080000000800217ef340100000001000227f69402000000020002441d300400000004000285535c48000000080003065728900000001000020490922000000020000005e69a900000004000000abe076f80000080000011e89b4f80000100000012fdf5ff800002000000175f5e7f8000000000000000000000, 0x3ffe00000000000000007ffb0040000000000000fff38060000000000001ffe3c070000000000003ffc3e078000000000007ff83f07c00000000000fff03f87e00000000001ffe03fc7f00000000003ffc03fe7f80000000007ff803ff7fc000000000fff003817fe000000001ffe003617ff000000003ffe07a73000000000007ffe0f67820080000000fffe1e556b0180000001fffe3c1bef8380000003fffe7cde680780000007fffefd78f64f8000000fffffff4f19df8000001ffffe0065414f8000003fffff0639f1df0000007fffff8e6ef57e000000ffffffc23f7aec000001ffffffec93bbc80000000000000000000000, (2,5), 41, true⟩
private def snap64 : Replay := ⟨0x3ff800000000000004002ff80000000000000bfff7f800000000000013fffbf800000000000023fffdf800000000000043fffef800000000000083ffff7800000000000103e7ffb800000000000203ffffd800000000000403ffffe800000000000803fffff000000000001003fffbc800000000002000103dc8000000000040000fdec80080000000800017ee340100000001000027f59402000000020000401a640400000004000081573c48000000080001035818d000000010000204bf932000000020000005f39e900000004000000ab9356f80000080000011f1494f80000100000012ef3dff8000020000001775227f8000000000000000000000, 0x3ffd00400000000000007ff98060000000000000fff1c070000000000001ffe1e078000000000003ffc1f07c000000000007ff81f87e00000000000ffe81fc7f00000000001ffd01fe7f80000000003ff901ff7fc0000000007ff101ffffe000000000ffe10180fff000000001ffc1fd42fff800000003ffc0f663c00800000007ffc1e65860180000000fffc3c506f0380000001fffc7812278780000003fffcf8d6180f80000007fffdfa7fd69f8000000ffffffebd1bbf8000001ffffe005d454f8000003fffff061fc3df0000007fffff8e5d777e000000ffffffc21d26ec000001ffffffec819fc80000000000000000000000, (12,18), 41, true⟩
private def snap68 : Replay := ⟨0x3ff800000000000004001ff80000000000000bffeff800000000000013fff7f800000000000023fffbf800000000000043fffdf800000000000083fffef800000000000103ffff7800000000000203ffffb800000000000403ffffd800000000000803ffffe800000000001003fffbc800000000002003fffdc80000000000400000fec400400000008000089f0200c0000001000017cdd60140000002000027f63602400000040000401aa4044000000800008157fc484000001000010359489040000020000204beb32040000040000005f69ed04000008000000ab8b56fc0000100000011f2494fc0000200000032e5fdffc000040000003104227fc000000000000000000000, 0x3ffc00400000000000007ffa0060000000000000fff30070000000000001ffe38078000000000003ffc3c07c000000000007ff83e07e00000000000fff03f07f00000000001ffe03f87f80000000003ffc03fc7fc0000000007ff803fe7fe000000000fff003807ff000000001ffe003427ff800000003ffc00263000000000007ffc0747000080000000fffc0e64650180000001fffc1c522d8380000003fffc3812e3c780000007fffc78d5504f8000000ffffcfa7d66df8000001ffffdfebaabff8000003ffffc005ac6cf8000007ffffe0a18c7df000000ffffff1c5bff7e000001ffffffa01736ec000003ffffffe907ffc80000000000000000000000, (-7,12), 42, true⟩
private def snap72 : Replay := ⟨0x3ff800000000000008002ff800000000000017ffb7f800000000000027ffbbf800000000000047ffbdf800000000000087ffbef800000000000107ffbf7800000000000207ffbfb800000000000407ffbfd800000000000807ffffe800000000001007fffff000000000002007fffbc80000000000400400bdc800000000008004085eca0040000001000417ef060080000002000427f65601000000040004479f3602000000080004805460440000001000050148b4a8000000200006032d953000000040000404cf7a6000000080000005e755880000010000000b075a9fc0000200000012f4f72fc00004000000353b2f4fc0000800000034a312bfc000000000000000000000, 0x7ffd0040000000000000fff58060000000000001ffe5c070000000000003ffc5e078000000000007ff85f07c00000000000fff05f87e00000000001ffe05fc7f00000000003ffc05fe7f80000000007ff809ff7fc000000000fff009ffffe000000001ffe00980fff000000003ffc00d42fff800000007ffc07e63c0000000000fffc0f67050040000001fffc1e566580c0000003fffc3c1dadc1c0000007fffc783e5023c000000ffffcf88e9c67c000001ffffdfa0ef6efc000003ffffffea67a3fc000007ffffc0004fc47c00000fffffe0ac4d157800001ffffff1d3c3db7000003ffffffa2cf20b6000007ffffffe81100640000000000000000000000, (7,17), 43, true⟩
private def snap76 : Replay := ⟨0x3ff800000000000008001ff800000000000017ffeff800000000000027fff7f800000000000047fffbf800000000000087fffdf800000000000107fffef800000000000207ffff7800000000000407ffffb800000000000807ffffd800000000001007ffffe800000000002007fff80800000000004007fffdc800000000008007fffec000400000010000081f4c000000000200001fcf96008000000400002ff5e6010000000800004f9a700200000010000088569444000000200001094ab4880000004000020b2e341000000080000404cfc6600000010000000a6331880000020000001543dc9fc000040000002334f12fc00008000000256cfb4fc000100000002cb822bfc000000000000000000000, 0x7ffc0040000000000000fffa0060000000000001fff30070000000000003ffe38078000000000007ffc3c07c00000000000fff83e07e00000000001fff03f07f00000000003ffe03f87f80000000007ffc03fc7fc000000000fff803fe7fe000000001fff003807ff000000003ffe003607ff800000007ffc0027200000000000fff807c7bfffc0000001fff81767e400c0000003fff836547d01c0000007fff8741a1f83c000000ffff8f03e5407c000001ffff9f08e3e4fc000003ffffbf20f37dfc000007ffffff6a5433fc00000fffffc02013947c00001fffffe0f81d757800003ffffff1fb8bfb7000007ffffff86eb3cb600000fffffffd81ff0640000000000000000000000, (-6,14), 44, true⟩
private def snap80 : Replay := ⟨0x7ff800000000000010003ff80000000000002fffdff80000000000004fffeff80000000000008ffff7f80000000000010ffffbf80000000000020ffffdf80000000000040ffffef80000000000080fffffb80000000000100ffffe580000000000200ffffee80000000000400ffffcf00000000000800ffffdc80000000001000800fec800000000020008105f4a002000000400082fd796006000000800084ff9e600a000001000088f9a7001200000200009008e942220000040000a0343b44420000080000c058e348820000100000809732f102000020000000b9ec768200004000000142d59b7e00008000000226ed8a7e0001000000065489d7fe000200000006d12f6bfe000000000000000000000, 0xfff80040000000000001fff40060000000000003ffe60070000000000007ffc7007800000000000fff87807c00000000001fff07c07e00000000003ffe07e07f00000000007ffc07f47f8000000000fff807ee7fc000000001fff007ef7fe000000003ffe007bffff000000007ffc00720fff80000000fff800632fffc0000001fff80f43bc0000000003fff81eebe50040000007fff83ccc7d80c000000ffff8788a1fc1c000001ffff8f0e65403c000003ffff9f37e3e27c000007ffffbf74db76fc00000fffffffff103ffc00001fffff803f88067c00003fffffc17c9b0ef800007fffffe3b0bb6bf00000fffffff45aef17600001fffffffd8e2e8640000000000000000000000, (-1,18), 45, true⟩
private def snap84 : Replay := ⟨0x10001ffc0000000000002fffeffc0000000000004ffff7fc0000000000008ffffbfc0000000000010ffffdfc0000000000020ffffefc0000000000040fffff7c0000000000080fffffbc0000000000100fffffdc0000000000200fffffec0000000000400ffffff40000000000800ffffbcc0000000001000ffffdcc0000000002000800fecc00000000040008109f42002000000800082fcc36004000001000084ff6d6008000002000088f9b24010000004000090056542200000080000a030bb44400000100000c0588a18800000200000809446e300000040000000b165f64000008000000152ab3afe000100000002235b997e0002000000065ffa0ffe000400000006d1fdb3fe000000000000000000000, 0xfffe0000000000000001fffb0020000000000003fff38030000000000007ffe3c03800000000000fffc3e03c00000000001fff83f03e00000000003fff03f83f00000000007ffe03fc3f8000000000fffc03fe3fc000000001fff803ff3fe000000003fff003ffbff000000007ffe00380bff80000000fffc00342bffc0000001fff800263bffe0000003fff80f473c0020000007fff81e6405006000000ffff83c534d80e000001ffff87813c3c1e000003ffff8f0365003e000007ffff9f30aba27e00000fffffbf744586fe00001ffffffffb10a1fe00003fffff802f3b043e00007fffffc16c68ccbc0000ffffffe3a0f009b80001fffffff45855c7300003fffffffd8c544e20000000000000000000000, (1,6), 46, true⟩
private def snap88 : Replay := ⟨0x7ff800000000000010005ff80000000000002fffeff80000000000004ffff7f80000000000008ffffbf80000000000010ffffdf80000000000020ffffef80000000000040fffff780000000000080fffffb80000000000100fffffd80000000000200fffffe80000000000400ffffff00000000000800ffffbc80000000001000ffffdc80000000002000000fec8000000000400001f9f4a002000000800002fcc56004000001000004ff6e600800000200000801b300100000040000102775c22000000800002050f044400000100000409c4a188000002000008036b6e300000040000000dcc3f64000008000000123653afe000100000002423d997e000200000006b87c0ffe000400000006aa2bb3fe000000000000000000000, 0xfffa0040000000000001fff30060000000000003ffe38070000000000007ffc3c07800000000000fff83e07c00000000001fff03f07e00000000003ffe03f87f00000000007ffc03fc7f8000000000fff803fe7fc000000001fff003ff7fe000000003ffe003fffff000000007ffc00380fff80000000fff800344fffc0000001fff000266fffe0000003fff01e477c0020000007fff03c6465006000000ffff078537d80e000001ffff0f013dfc1e000003ffff1f1d65403e000007ffff3f308c627e00000fffff7f7787c6fe00001fffffff1aa2e1fe00003fffff803afb843e00007fffffc118e5ccbc0000ffffffe3bdae09b80001fffffff4682fc7300003fffffffd3dac4e20000000000000000000000, (-2,15), 46, true⟩
private def snap92 : Replay := ⟨0x7ffc00000000000020005ffc0000000000005fffeffc0000000000009ffff7fc0000000000011ffffbfc0000000000021ffffdfc0000000000041ffffefc0000000000081fffff7c0000000000101fffffbc0000000000201fffffdc0000000000401fffffec0000000000801ffffff40000000001001ffffbcc0000000002001ffffdcc00000000040010107eca001000000800102f9f32003000001000104fd6d2005000002000108ffb0200900000400011008cb00110000080001203f55c22100001000014040f04441000020000180945a18810000400001005a168b01000080000001acd15c4100010000000224ffd4ff000200000004071a9d7f00040000000cb1312a7f00080000000dabc3b3ff000000000000000000000, 0x1fffa0020000000000003fff30030000000000007ffe3803800000000000fffc3c03c00000000001fff83e03e00000000003fff03f03f00000000007ffe03f83f8000000000fffc03fc3fc000000001fff803fe3fe000000003fff003ff3ff000000007ffe003ffbff80000000fffc00380bffc0000001fff800342bffe0000003fff00fa6380000000007fff01ec701002000000ffff03ced49806000001ffff078cdfdc0e000003ffff0f0f6dfe1e000007ffff1f3535423e00000fffff3f601c667e00001fffff7fef17cefe00003fffffffae1a81fe00007fffff01f67cd23e0000ffffff83875662bc0001ffffffc7f5c569b80003ffffffe8e02011b00007fffffffb3ac29d20000000000000000000000, (-1,1), 47, true⟩
private def snap96 : Replay := ⟨0x7ffc00000000000020003ffc0000000000005fffdffc0000000000009fffeffc0000000000011ffff7fc0000000000021ffffbfc0000000000041ffffdfc0000000000081ffffefc0000000000101fffff7c0000000000201fffffbc0000000000401fffffdc0000000000801fffffec0000000001001ffffc040000000002001ffffbcc0000000004001000fdc800100000080010105ecc002000001000102fcf32004000002000104ff5d2008000004000108ff61201000000800011000aa20200000100001202e9de240000020000140687bc48000004000018094c219000000800001005a5eaa04000100000001acf97c4300020000000224fe44ff000400000004073afd7f00080000000cb1ad2a7f00100000000dabd7b3ff000000000000000000000, 0x1fff80020000000000003fff40030000000000007ffe6003800000000000fffc7003c00000000001fff87803e00000000003fff07c03f00000000007ffe07e03f8000000000fffc07f03fc000000001fff807f83fe000000003fff007fc3ff000000007ffe007fe3ff80000000fffc007bfbffc0000001fff800700bffe0000003fff00064280000000007fff00f463e001000000ffff01ee703003000001ffff03cd44b807000003ffff078920fc0f000007ffff0f00ac3e1f00000fffff1f1cf3423f00001fffff3f4f56367f00003fffff7fd7ffdeff00007fffffffaa5aa0030000ffffff01f47cf23e0001ffffff83862e72bc0003ffffffc7f52f69b80007ffffffe8e02c11b0000ffffffffb3a569d20000000000000000000000, (-18,5), 48, true⟩
private def snap100 : Replay := ⟨0x7ffc00000000000020005ffc0000000000005fffeffc0000000000009ffff7fc0000000000011ffffbfc0000000000021ffffdfc0000000000041ffffefc0000000000081fffff7c0000000000101fffffbc0000000000201fffffdc0000000000401fffffec0000000000801ffffff40000000001001ffff80c0000000002001bfffdcc00000000040008007ecc00000000080000109f4a001000001000003fcf92002000002000005ff5e2004000004000009ff61200800000800001100ab00100000100000212e9be2200000200000416879944000004000008094c468800000800001005a568b00000100000001a4653c7f00020000000225b2a4bf00040000000405cc5d3f00080000000cb8f303ff00100000000daaa937ff000000000000000000000, 0x1fffa0020000000000003fff30030000000000007ffe3803800000000000fffc3c03c00000000001fff83e03e00000000003fff03f03f00000000007ffe03f83f8000000000fffc03fc3fc000000001fff803fe3fe000000003fff003ff3ff000000007ffe003ffbff80000000fffc00380bffc0000001fff400360bffe0000003ffefffa72bfff0000007ffe00fc7b8001000000fffe02ee7e1003000001fffe06cd479807000003fffe0e8921dc0f000007fffe1e00adfe1f00000ffffe3e1cf1423f00001ffffe7e4f56067f00003ffffefed7fe5eff00007fffffff4a5761ff0000ffffff01e7e4f27e0001ffffff8381cd92fc0003ffffffc7f0f629f80007ffffffe8e7bae3b0000ffffffffb342cdd20000000000000000000000, (19,15), 48, true⟩
private def snap104 : Replay := ⟨0x7ffc00000000000020003ffc0000000000005fffdffc0000000000009fffeffc0000000000011ffff7fc0000000000021ffffbfc0000000000041ffffdfc0000000000081ffffefc0000000000101fffff7c0000000000201fffffbc0000000000401fffffdc0000000000801fffffec0000000001001ffffff40000000002001ffff8040000000004001ffffde40000000008000000fee000080000100000105f65001000002000003fcf83002000004000005ff5eb004000008000009ff67b00800001000001100a881100000200000212fbba32000004000004168b3a510000080000080950c594f8001000001005b542a80800200000001ac8cbc7f8004000000020547a4bf800800000004514a5d3f80100000000c8a0303ff80200000000dabfd37ff800000000000000000000, 0x1fff80020000000000003fff40030000000000007ffe6003800000000000fffc7003c00000000001fff87803e00000000003fff07c03f00000000007ffe07e03f8000000000fffc07f03fc000000001fff807f83fe000000003fff007fc3ff000000007ffe007fe3ff80000000fffc007ff3ffc0000001fff8007803ffe0000003fff0007603fff0000007ffe0006710000000000fffe00f479e000800001fffe02ee7c2801800003fffe06cd472c03800007fffe0e89216e0780000ffffe1e0094000f80001ffffe3e1cd2621f80003ffffe7e4e10360f80007ffffefed70c5e7f0000ffffffff29ab20ff0001ffffff0173f2f27e0003ffffff83017b92fc0007ffffffc7e06f29f8000fffffffe8ce03e3b0001ffffffffb34fedd20000000000000000000000, (-16,7), 49, true⟩
private def snap108 : Replay := ⟨0x7ffc00000000000020003ffc0000000000005fffdffc0000000000009fffeffc0000000000011ffff7fc0000000000021ffffbfc0000000000041ffffdfc0000000000081ffffefc0000000000101fffff7c0000000000201fffffbc0000000000401fffffdc0000000000801fffffec0000000001001ffffc040000000002001ffffbcc0000000004001ffffdcc0000000008000001fe8800080000100000211f4d001000002000005f8c53002000004000009ff6e3004000008000011ffb33008000010000020086581100000200000407fab222000004000008090b9244000008000010125135080000100000001594c6a20000200000002a4ba847f80040000000400778cbf800800000000cbcf393f80100000000c639943ff80200000000dd9a565ff800000000000000000000, 0x1fff80020000000000003fff40030000000000007ffe6003800000000000fffc7003c00000000001fff87803e00000000003fff07c03f00000000007ffe07e03f8000000000fffc07f03fc000000001fff807f83fe000000003fff007fc3ff000000007ffe007fe3ff80000000fffc007bfbffc0000001fff800700bffe0000003fff000642bfff0000007ffe0004608000000000fffe01e877e000800001fffe03ce462801800003fffe078d37ac03800007fffe0f093dee0780000ffffe1e07e5000f80001ffffe3e64eae11f80003ffffe7ece2eb33f80007ffffeffd702af7f8000fffffe00098ba21f8001ffffff0166f0fe5f0003ffffff83007d8ade0007ffffffc06ef035dc000fffffffe83ef67b98001ffffffffb08782310000000000000000000000, (-4,15), 49, true⟩
private def snap112 : Replay := ⟨0x7ffc00000000000040003ffc000000000000bfffdffc0000000000013fffeffc0000000000023ffff7fc0000000000043ffffbfc0000000000083ffffdfc0000000000103ffffefc0000000000203fffff7c0000000000403fffffbc0000000000803fffffdc0000000001003fffffec0000000002003ffffc040000000004003ffffbcc0000000008003ffffdcc00000000100020207ecb000800002000205f8f41001000004000209ff61b002000008000211ffaeb004000010000221f3d380080000200002400a65a1100000400002807bbf22a0000080000300937124c0000100000201278e4980000200000002ae86f22000040000000550d88c5f8008000000087dfdca9f801000000008a8ee371f8020000000084ad50cff804000000009dc626bff800000000000000000000, 0x3fff80020000000000007fff4003000000000000fffe6003800000000001fffc7003c00000000003fff87803e00000000007fff07c03f0000000000fffe07e03f8000000001fffc07f03fc000000003fff807f83fe000000007fff007fc3ff00000000fffe007fe3ff80000001fffc007bfbffc0000003fff800700bffe0000007fff000642bfff000000fffe01fc638000000001fffe03ef73e800800003fffe07cdde2c01800007fffe0f89d76e0380000ffffe1f017d7f0780001ffffe3e05e4208f80003ffffe7e60e8f19f80007ffffefecc8ebbbf8000ffffffffd471a8ff8001fffffe0159413d1f8003ffffff03fc740f3f0007ffffff873d33097e000fffffffc00c33b4fc001fffffffe4071acbd8003ffffffff706396690000000000000000000000, (3,3), 50, true⟩
private def snap116 : Replay := ⟨0x7ffc00000000000040003ffc000000000000bfffdffc0000000000013fffeffc0000000000023ffff7fc0000000000043ffffbf9c000000000083ffffdfc0000000000103ffffefc0000000000203fffff7c0000000000403fffffbc0000000000803fffffdc0000000001003fffffec0000000002003ffffff40000000004003ffff8040000000008003ffffde40000000010003ffffee40000000020000001ff65000800004000007f3f8300100000800000bfadeb002000010000013ff61b004000020000022038b80080000400000424a25a110000080000082a97622a000010000010331b024c000020000020225ce4980000400000002e6c0f22000080000000552548c5f8010000000087d5fca9f802000000008ab2a371f80400000000849a90cff808000000009dda66bff800000000000000000000, 0x3fff80020000000000007fff4003000000000000fffe6003800000000001fffc7003c00000000003fff87801c00000000007fff07c07e0000000000fffe07e07f0000000001fffc07f07f8000000003fff807f87fc000000007fff007fc7fe00000000fffe007fe7ff00000001fffc007ff7ff80000003fff8007807ffc0000007fff0007607ffe000000fffe0006717fff000001fffc000479e000000003fffc07c87c2800800007fffc0f8d472c0180000ffffc1f09a16e0380001ffffc3e014d7f0780003ffffc7e39b2208f80007ffffcfe6c69f19f8000fffffdfee8cfbbbf8001fffffffff073a8ff8003fffffe00d27f3d1f8007ffffff03fb560f3f000fffffff87391f097e001fffffffc00b2fb4fc003fffffffe404eecbd8007ffffffff706796690000000000000000000000, (-8,26), 51, true⟩
private def snap120 : Replay := ⟨0x7ffc00000000000040003ffc000000000000bfffdffc0000000000013fffeffc0000000000023ffdf7fc0000000000043ffdfbfc0000000000083ffdfdfc0000000000103ffdfefc0000000000203ffdff7c0000000000403ff9ffbc0000000000803fffffdc0000000001003fffffec0000000002003ffffff40000000004003ffff8040000000008003ffffde40000000010000004fee400000000200000217f63000400004000007f8fa1000c0000800000bff5db001400010000013ffe8b00240002000002211a320044000400000424ac5e088400080000082ab36819040010000010330b14aa040020000020064cd5440400400000002d742a5204008000000052a560a5fc010000000087c93ca9fc02000000008aac4b71fc0400000000851d82cffc08000000009ecae5bffc00000000000000000000, 0x3fff80020000000000007fff4003000000000000fffe6003800000000001fffa7003c00000000003fff27803e00000000007ffe27c03f0000000000fffc27e03f8000000001fff827f03fc000000003fff027f83fe000000007ffe047fc3ff00000000fffc047fe3ff80000001fff8047ff3ffc0000003fff0047803ffe0000007ffe0047603fff000000fffc0076713fff800001fffc01fc798000000003fffc05df7de800800007fffc0d9dc42c0180000ffffc1d19a76e0380001ffffc3c1edd1f0780003ffffc7c3ab2800f80007ffffcfc6fe9711f8000fffffdfce8cfc33f8001fffffffc3071ef7f8003fffffe00837f611f8007ffffff03a357cb3f000fffffff8730cdc97e001fffffffc002f6f4fc003fffffffe4086c0bd8007ffffffff7142f4690000000000000000000000, (10,22), 51, true⟩
private def snap124 : Replay := ⟨0x40003ffe000000000000bfffdffe0000000000013fffeffe0000000000023ffff7fe0000000000043ffffbfe0000000000083ffffdfe0000000000103ffffefe0000000000203fffff7e0000000000403fffffbe0000000000803fffffde0000000001003fffffee0000000002003ffffff60000000004003ffffffa0000000008003ffff8060000000010003ffffde60000000020000001fee40004000040000020ff66000800008000007f1f9900100001000000bfede9002000020000013ffe69004000040000022119a10080000800000424b35e110000100000082aa5522a000020000010330a3ccc000040000020064dcd180000800000002d763a63fc010000000052ab30a5fc020000000087e682c9fc04000000008aab2911fc0800000000855c74cffc10000000009ed26d3ffc00000000000000000000, 0x3fffc0000000000000007fff6001000000000000fffe7001800000000001fffc7801c00000000003fff87c01e00000000007fff07e01f0000000000fffe07f01f8000000001fffc07f81fc000000003fff807fc1fe000000007fff007fe1ff00000000fffe007ff1ff80000001fffc007ff9ffc0000003fff8007ffdffe0000007fff0007805fff000000fffe0007605fff800001fffc0006714000000003fffc01e479f000400007fffc05d07c1800c0000ffffc0d9c465c01c0001ffffc1d19207e03c0003ffffc3c1e451f07c0007ffffc7c3aa2a08fc000fffffcfc6e28319fc001fffffdfce883c3bfc003fffffffc3050e8ffc007fffffe00837f613f800fffffff03a369c97f001fffffff8731f00afe003fffffffc000becefc007fffffffe40bc437d800fffffffff712bc3e90000000000000000000000, (-4,8), 52, true⟩
private def snap128 : Replay := ⟨0xffe000000000000080007fee0000000000017fffbfee0000000000027fffdfee0000000000047fffefce0000000000087ffff7fe0000000000107ffffbfe0000000000207ffffdfe0000000000407ffffefe0000000000807fffff7e0000000001007fffffbe0000000002007fffffee0000000004007ffffff60000000008007ffffffa0000000010007ffff8060000000020007ffffde60000000040000001fee4000400008000007eff6600080001000000bf8f99001000020000013ff5e9002000040000023ffe6900400008000004011aa10080001000000807ad5e1100002000001008b3522a000040000020110964cc000080000040233eca180001000000002efba963fc020000000055a9b3a5fc04000000008796cfc9fc080000000001514611fc100000000196b79acffc2000000001b4eb753ffc00000000000000000000, 0x7fff0010000000000000fffe8011000000000001fffcc011800000000003fff8e011c00000000007fff0f021e0000000000fffe0f821f0000000001fffc0fc21f8000000003fff80fe21fc000000007fff00ff21fe00000000fffe00ffa1ff00000001fffc00fff1ff80000003fff800fff9ffc0000007fff000fffdffe000000fffe000f805fff000001fffc000f605fff800003fff8000e714000000007fff807cc79f00040000ffff80f9f7c1800c0001ffff81f1dc65c01c0003ffff83e19a07e03c0007ffff87c1ed51f07c000fffff8fc6ab2a08fc001fffff9fccfd8319fc003fffffbfdc8da23bfc007ffffffffe3aa58ffc00ffffffc00c9ff613f801ffffffe03f999e97f003fffffff073fa8eafe007fffffff801af3befc00ffffffffd1de75f7d801fffffffff67379be90000000000000000000000, (-3,28), 53, true⟩
private def snap132 : Replay := ⟨0xfffe0000000000008000bffe0000000000017fffdffe0000000000027fffeffe0000000000047ffff7fe0000000000087ffffbfe0000000000107ffffdfe0000000000207ffffefe0000000000407fffff7e0000000000807fffffbe0000000001007fffffde0000000002007fffffee0000000004007ffffff60000000008007ffffffa0000000010007ffff8060000000020007ffffde60000000040000001fee4000200008000007eff6600060001000000bf1f99000a00020000013fede9001200040000023ffe69002200080000040119a10042001000000807b35e0882002000001008a752190200400000201108e4aa000080000040233eaa440001000000002efb5353fc020000000055a9aba5fc04000000008796cfa9fc080000000001514451fc100000000196b79acffc2000000001b4eb753ffc00000000000000000000, 0x7fff4001000000000000fffe6001800000000001fffc7001c00000000003fff87801e00000000007fff07c01f0000000000fffe07e01f8000000001fffc07f01fc000000003fff807f81fe000000007fff007fc1ff00000000fffe007fe1ff80000001fffc007ff1ffc0000003fff8007ff9ffe0000007fff0007ffdfff000000fffe0007805fff800001fffc0007605fffc00003fff80006714000000007fff807c479f00040000ffff80f907c1800c0001ffff81f1c465c01c0003ffff83e19207e03c0007ffff87c1e451f07c000fffff8fc6aa2a00fc001fffff9fcce48311fc003fffffbfdc8c2233fc007ffffffffe3a05f7fc00ffffffc00c9f4013f801ffffffe03f998cb7f003fffffff073fa8cafe007fffffff801af386fc00ffffffffd1de75f7d801fffffffff67379be90000000000000000000000, (-23,8), 53, true⟩
private def snap136 : Replay := ⟨0x80003ffe0000000000017fffdffe0000000000027fffeffe0000000000047ffff7fe0000000000087ffffbfe0000000000107ffffdfe0000000000207ffffefe0000000000407fffff7e0000000000807fffffbe0000000001007fffffde0000000002007fffffee0000000004007ffffff60000000008007ffffffa0000000010007ffff8060000000020007ffffdc60000000040007ffffec60000000080000001ff44000200010000007f3f8600060002000000bfac59000a00040000013ff6e9001200080000023f373900220010000004040a61004200200000080bb89b0882004000001010afde11020080000020212564620201000000400696588c0202000000002e63af590204000000005230d3aafe080000000088ec7dacfe100000000016461be4fe20000000018aade51ffe4000000001b96278b3fe00000000000000000000, 0x7fffc000000000000000ffff6001000000000001fffe7001800000000003fffc7801c00000000007fff87c01e0000000000ffff07e01f0000000001fffe07f01f8000000003fffc07f81fc000000007fff807fc1fe00000000ffff007fe1ff00000001fffe007ff1ff80000003fffc007ff9ffc0000007fff8007ffdffe000000ffff0007805fff000001fffe0007605fff800003fffc0006725fffc00007fff800047b400000000ffff807c87ff00040001ffff80f8d461800c0003ffff81f09b75c01c0007ffff83e013d7e03c000fffff87c3ca59f07c001fffff8fc6aeee00fc003fffff9fcce54989fc007fffffbfdc9d621bfc00ffffffffc2766487fc01ffffffc009000210fc03ffffffe0391812b1f807fffffff077ce3e93f00ffffffff80b861043e01ffffffffd05fdfc1ac03fffffffff605bc6e48000000000000000000000, (-14,1), 54, true⟩
private def snap140 : Replay := ⟨0x80003ffe0000000000017fffdffe0000000000027fffeffe0000000000047ffff7fe0000000000087ffffbfe0000000000107ffffdfe0000000000207ffffefe0000000000407fffff7e0000000000807fffffbe0000000001007fffffde0000000002007fffffee0000000004007ffffff60000000008007ffffffa0000000010007ffff8060000000020007ffffde60000000040007ffffee60000000080000040ff6500020001000000bf3f99000600020000013fac69000a00040000023ff689001200080000043f375800220010000008011e73084200200000100fd13b10820040000020160f9e210200800000402486a4c20201000000004b7d994c020200000000b5eaaf190204000000012370326afe08000000020cec0aacfe100000000916b720c8fe20000000030a65ae9ffe40000000033977972ffe00000000000000000000, 0x7fffc000000000000000ffff6001000000000001fffe7001800000000003fffc7801c00000000007fff87c01e0000000000ffff07e01f0000000001fffe07f01f8000000003fffc07f81fc000000007fff807fc1fe00000000ffff007fe1ff00000001fffe007ff1ff80000003fffc007ff9ffc0000007fff8007ffdffe000000ffff0007805fff000001fffe0007605fff800003fffc0006715fffc00007fff803f479c00000000ffff807d87c080040001ffff80f9d464c00c0003ffff81f19b06e01c0007ffff83e113e7f03c000fffff87c1c92a007c001fffff8fce8f0e88fc003fffff9fdde589d9fc007fffffbffefc52fbfc00ffffff8025707507fc01ffffffc06eb652d0fc03ffffffe0fc3f99b1f807fffffff1eeafe9d3f00ffffffffe0b411ea7e01ffffffffa8503c156c03ffffffffee01b10148000000000000000000000, (19,4), 54, true⟩
private def snap141 : Replay := ⟨0x100003ffe000000000002ffffdffe000000000004ffffeffe000000000008fffff7fe000000000010fffffbfe000000000020fffffdfe000000000040fffffefe000000000080ffffff7e000000000100ffffffbe000000000200ffffffde000000000400ffffffee000000000800fffffff6000000001000fffffffa000000002000fffff806000000004000fffffde6000000008000fffffee60000000100008040ff6500020002000080bf3f99000600040000813fac69000a00080000823ff689001200100000843f375800220020000088011e73084200400000900fd13b108200800000a0160f9e210201000000c02486a4c20202000000800b7d994c02040000000075eaaf19020800000000a370326afe10000000010cec0aacfe200000000316b720c8fe40000000030a65ae9ffe00000000033977972ffe00000000000000000000, 0xffffc000000000000001ffff6001000000000003fffe7001800000000007fffc7801c0000000000ffff87c01e0000000001ffff07e01f0000000003fffe07f01f8000000007fffc07f81fc00000000ffff807fc1fe00000001ffff007fe1ff00000003fffe007ff1ff80000007fffc007ff9ffc000000ffff8007ffdffe000001ffff0007805fff000003fffe0007605fff800007fffc0006715fffc0000ffff803f479c00000001ffff807d87c080040003ffff80f9d464c00c0007ffff81f19b06e01c000fffff83e113e7f03c001fffff87c1c92a007c003fffff8fce8f0e88fc007fffff9fdde589d9fc00ffffffbffefc52fbfc01ffffffffe5707507fc03ffffff806eb652d0fc07ffffffc0fc3f99b1f80fffffffe1eeafe9d3f01ffffffff20b411ea7e03ffffffffa8503c156c07ffffffffee01b10148000000000000000000000, (55,1), 55, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem finalValid : Represents 70175 snap141 := by
  have v0 : Represents 0 snap0 := start
  have h4 : run 2000 snap0 = snap4 := by decide +kernel
  have v4 : Represents 2000 snap4 := h4 ▸ running 2000 v0
  have h8 : run 2000 snap4 = snap8 := by decide +kernel
  have v8 : Represents 4000 snap8 := h8 ▸ running 2000 v4
  have h12 : run 2000 snap8 = snap12 := by decide +kernel
  have v12 : Represents 6000 snap12 := h12 ▸ running 2000 v8
  have h16 : run 2000 snap12 = snap16 := by decide +kernel
  have v16 : Represents 8000 snap16 := h16 ▸ running 2000 v12
  have h20 : run 2000 snap16 = snap20 := by decide +kernel
  have v20 : Represents 10000 snap20 := h20 ▸ running 2000 v16
  have h24 : run 2000 snap20 = snap24 := by decide +kernel
  have v24 : Represents 12000 snap24 := h24 ▸ running 2000 v20
  have h28 : run 2000 snap24 = snap28 := by decide +kernel
  have v28 : Represents 14000 snap28 := h28 ▸ running 2000 v24
  have h32 : run 2000 snap28 = snap32 := by decide +kernel
  have v32 : Represents 16000 snap32 := h32 ▸ running 2000 v28
  have h36 : run 2000 snap32 = snap36 := by decide +kernel
  have v36 : Represents 18000 snap36 := h36 ▸ running 2000 v32
  have h40 : run 2000 snap36 = snap40 := by decide +kernel
  have v40 : Represents 20000 snap40 := h40 ▸ running 2000 v36
  have h44 : run 2000 snap40 = snap44 := by decide +kernel
  have v44 : Represents 22000 snap44 := h44 ▸ running 2000 v40
  have h48 : run 2000 snap44 = snap48 := by decide +kernel
  have v48 : Represents 24000 snap48 := h48 ▸ running 2000 v44
  have h52 : run 2000 snap48 = snap52 := by decide +kernel
  have v52 : Represents 26000 snap52 := h52 ▸ running 2000 v48
  have h56 : run 2000 snap52 = snap56 := by decide +kernel
  have v56 : Represents 28000 snap56 := h56 ▸ running 2000 v52
  have h60 : run 2000 snap56 = snap60 := by decide +kernel
  have v60 : Represents 30000 snap60 := h60 ▸ running 2000 v56
  have h64 : run 2000 snap60 = snap64 := by decide +kernel
  have v64 : Represents 32000 snap64 := h64 ▸ running 2000 v60
  have h68 : run 2000 snap64 = snap68 := by decide +kernel
  have v68 : Represents 34000 snap68 := h68 ▸ running 2000 v64
  have h72 : run 2000 snap68 = snap72 := by decide +kernel
  have v72 : Represents 36000 snap72 := h72 ▸ running 2000 v68
  have h76 : run 2000 snap72 = snap76 := by decide +kernel
  have v76 : Represents 38000 snap76 := h76 ▸ running 2000 v72
  have h80 : run 2000 snap76 = snap80 := by decide +kernel
  have v80 : Represents 40000 snap80 := h80 ▸ running 2000 v76
  have h84 : run 2000 snap80 = snap84 := by decide +kernel
  have v84 : Represents 42000 snap84 := h84 ▸ running 2000 v80
  have h88 : run 2000 snap84 = snap88 := by decide +kernel
  have v88 : Represents 44000 snap88 := h88 ▸ running 2000 v84
  have h92 : run 2000 snap88 = snap92 := by decide +kernel
  have v92 : Represents 46000 snap92 := h92 ▸ running 2000 v88
  have h96 : run 2000 snap92 = snap96 := by decide +kernel
  have v96 : Represents 48000 snap96 := h96 ▸ running 2000 v92
  have h100 : run 2000 snap96 = snap100 := by decide +kernel
  have v100 : Represents 50000 snap100 := h100 ▸ running 2000 v96
  have h104 : run 2000 snap100 = snap104 := by decide +kernel
  have v104 : Represents 52000 snap104 := h104 ▸ running 2000 v100
  have h108 : run 2000 snap104 = snap108 := by decide +kernel
  have v108 : Represents 54000 snap108 := h108 ▸ running 2000 v104
  have h112 : run 2000 snap108 = snap112 := by decide +kernel
  have v112 : Represents 56000 snap112 := h112 ▸ running 2000 v108
  have h116 : run 2000 snap112 = snap116 := by decide +kernel
  have v116 : Represents 58000 snap116 := h116 ▸ running 2000 v112
  have h120 : run 2000 snap116 = snap120 := by decide +kernel
  have v120 : Represents 60000 snap120 := h120 ▸ running 2000 v116
  have h124 : run 2000 snap120 = snap124 := by decide +kernel
  have v124 : Represents 62000 snap124 := h124 ▸ running 2000 v120
  have h128 : run 2000 snap124 = snap128 := by decide +kernel
  have v128 : Represents 64000 snap128 := h128 ▸ running 2000 v124
  have h132 : run 2000 snap128 = snap132 := by decide +kernel
  have v132 : Represents 66000 snap132 := h132 ▸ running 2000 v128
  have h136 : run 2000 snap132 = snap136 := by decide +kernel
  have v136 : Represents 68000 snap136 := h136 ▸ running 2000 v132
  have h140 : run 2000 snap136 = snap140 := by decide +kernel
  have v140 : Represents 70000 snap140 := h140 ▸ running 2000 v136
  have h141 : run 175 snap140 = snap141 := by decide +kernel
  have v141 : Represents 70175 snap141 := h141 ▸ running 175 v140
  exact v141

theorem smallRight (m : ℤ) (hm : m ≤ 55) (T : ℕ) (axis : (st T).pos.2=0)
    (negative : (st T).pos.1 = -m) : ∃ i ≤ T, m ≤ (st i).pos.1 := by
  by_cases old : T ≤ 70175
  · obtain ⟨i,hi,good⟩ := finalValid.earlier rfl T old axis
    exact ⟨i,hi,by omega⟩
  · obtain ⟨i,hi,good⟩ := finalValid.peak
    change (55:ℤ) = (st i).pos.1 at good
    exact ⟨i,by omega,by omega⟩

end A402155Small

namespace A402155Cert
open Finset A402155Bernstein

private def addRange (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addRange f n + f n

private theorem addRange_sum (f : ℕ → ℤ) (n : ℕ) : addRange f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addRange]
  | succ n ih => rw [addRange,ih,sum_range_succ]

private def ch (n k : ℕ) : ℤ := ↑(n.descFactorial k / k.factorial)

private theorem ch_eq (n k : ℕ) : ch n k = (n.choose k : ℤ) := by
  simp [ch,Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_pos]

private def vectorEntry (g t i l : ℕ) : ℤ := addRange
  (fun h => indexedCoef g h l t * ch i h) (10-l)

private def seed (g t i : ℕ) : List ℤ :=
  [vectorEntry g t i 0,vectorEntry g t i 1,vectorEntry g t i 2,vectorEntry g t i 3,
   vectorEntry g t i 4,vectorEntry g t i 5,vectorEntry g t i 6,vectorEntry g t i 7,
   vectorEntry g t i 8,vectorEntry g t i 9]

private def atPoint (n : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x::xs, k => x * ch n k + atPoint n xs (k+1)

private def pk (x y z : ℤ) := max 0 (max x (max y z))

private def sweep (v w z : List ℤ) (n : ℕ) : ℤ :=
  addRange (fun j => pk (atPoint j v 0) (atPoint j w 0) (atPoint j z 0)) n

private def lineSum (t i : ℕ) : ℤ := sweep (seed 0 t i) (seed 1 t i) (seed 2 t i) (111-i)


private def scaleJet : List ℤ → ℕ → List ℤ
  | [], _ => []
  | x::xs, k => ((362880 / k.factorial : ℕ) : ℤ)*x :: scaleJet xs (k+1)

private def stagger (j : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x::xs, k => x + ((j-k : ℕ):ℤ) * stagger j xs (k+1)

private def fastSweep (v w z : List ℤ) (n : ℕ) : ℤ :=
  addRange (fun j => pk (stagger j v 0) (stagger j w 0) (stagger j z 0)) n

private def scaledLine (t i : ℕ) : ℤ := fastSweep (scaleJet (seed 0 t i) 0)
    (scaleJet (seed 1 t i) 0) (scaleJet (seed 2 t i) 0) (111-i)

private theorem stagger_spec (j : ℕ) (xs : List ℤ) (k : ℕ) (len : xs.length + k ≤ 10) :
    (j.descFactorial k : ℤ) * stagger j (scaleJet xs k) k = 362880 * atPoint j xs k := by
  induction xs generalizing k with
  | nil => simp [stagger,scaleJet,atPoint]
  | cons x xs ih =>
    have small : k≤9 := by simp at len; omega
    have divi : k.factorial ∣ 362880 := by
      change k.factorial ∣ Nat.factorial 9
      exact Nat.factorial_dvd_factorial small
    have fac0 := Nat.div_mul_cancel divi
    have fac : ((362880 / k.factorial : ℕ) : ℤ) * (k.factorial : ℤ) = 362880 := by exact_mod_cast fac0
    have dec : (j.descFactorial k : ℤ) = (k.factorial : ℤ) * (j.choose k : ℤ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
    have next : (j.descFactorial (k+1) : ℤ) = ((j-k : ℕ):ℤ) * (j.descFactorial k : ℤ) := by
      simp [Nat.descFactorial_succ]
    have follow := ih (k+1) (by simp at len; omega)
    simp only [scaleJet,stagger,atPoint,ch_eq]
    rw [next] at follow
    linear_combination (norm := ring) follow + (362880 / k.factorial : ℕ) * x * dec + x * (j.choose k : ℤ) * fac

private theorem scaledLine_spec (t i : ℕ) : scaledLine t i = 362880 * lineSum t i := by
  unfold scaledLine lineSum fastSweep sweep
  simp only [addRange_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have val (g : ℕ) : stagger j (scaleJet (seed g t i) 0) 0 = 362880 * atPoint j (seed g t i) 0 := by
    simpa using stagger_spec j (seed g t i) 0 (by simp [seed])
  simp only [val,pk]
  simp [mul_max_of_nonneg,show (0:ℤ)≤362880 by decide]

private theorem atSeed (g t i j : ℕ) : atPoint j (seed g t i) 0 = coefValue g t i j := by
  simp only [seed,atPoint,vectorEntry,addRange_sum,coefValue,ch_eq]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.reduceAdd, add_zero, zero_add, add_mul]
  abel

private theorem lineSum_spec (t i : ℕ) :
    lineSum t i = ∑ j ∈ range (111-i), pk (coefValue 0 t i j) (coefValue 1 t i j) (coefValue 2 t i j) := by
  simp only [lineSum,sweep,addRange_sum,atSeed]

private def columnSum (t : ℕ) : ℤ := addRange (lineSum t) 111

private theorem columnSum_spec (t : ℕ) :
    (columnSum t : ℚ) = triangle 110 (fun i j =>
      peak (coefValue 0 t i j : ℚ) (coefValue 1 t i j : ℚ) (coefValue 2 t i j : ℚ)) := by
  simp only [columnSum,addRange_sum,lineSum_spec,triangle,peak,pk,Int.cast_sum,Int.cast_max,Int.cast_zero]
  apply sum_congr rfl
  intro i hi
  have hi0 := mem_range.mp hi
  have rangeEq : 111-i = 110-i+1 := by omega
  rw [rangeEq]


private theorem rowCheck {t i : ℕ} {z : ℤ} (check : scaledLine t i = 362880*z) : lineSum t i = z := by
  rw [scaledLine_spec] at check
  omega

set_option maxRecDepth 20000 in
theorem row0_0 : lineSum 0 0 = 7769474246086030892633009574783850905600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_1 : lineSum 0 1 = 6355294514089450061649962476087384473600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_2 : lineSum 0 2 = 5393750284640492157925709315481953894400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_3 : lineSum 0 3 = 4931486936874632175247504308599311564800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_4 : lineSum 0 4 = 4548362506531521566419985976821337292800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_5 : lineSum 0 5 = 4156467074986285315990458713912220057600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_6 : lineSum 0 6 = 3738413305271427136659167575759493529600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_7 : lineSum 0 7 = 3300649199190325416014707467501541785600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_8 : lineSum 0 8 = 2848979267840213874543178887193637683200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_9 : lineSum 0 9 = 2391758510909428358513454850000080076800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_10 : lineSum 0 10 = 1937028167664495184792674513652285440000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_11 : lineSum 0 11 = 1500236970006014828001961671595445452800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_12 : lineSum 0 12 = 1071883673071724807315409890982651494400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_13 : lineSum 0 13 = 652823229647224830558995843836280832000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_14 : lineSum 0 14 = 331016700440263624852873626299400192000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_15 : lineSum 0 15 = 113349583752722146355858744392286208000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_16 : lineSum 0 16 = 19034248336703205055730450807390208000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_17 : lineSum 0 17 = 3224265962427690726895517234626560000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_18 : lineSum 0 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_19 : lineSum 0 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_20 : lineSum 0 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_21 : lineSum 0 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_22 : lineSum 0 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_23 : lineSum 0 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_24 : lineSum 0 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_25 : lineSum 0 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_26 : lineSum 0 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_27 : lineSum 0 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_28 : lineSum 0 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_29 : lineSum 0 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_30 : lineSum 0 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_31 : lineSum 0 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_32 : lineSum 0 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_33 : lineSum 0 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_34 : lineSum 0 34 = 30290373125607711833047757247794380800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_35 : lineSum 0 35 = 71818285700061288494730239337824256000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_36 : lineSum 0 36 = 103684788138923131699637903618054553600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_37 : lineSum 0 37 = 124747405153988940135337476022389964800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_38 : lineSum 0 38 = 134858770469475976589529404510149017600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_39 : lineSum 0 39 = 134994261540336095937348196725738700800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_40 : lineSum 0 40 = 126136335219469962699046029468106752000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_41 : lineSum 0 41 = 109938104600153736296352574653176217600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_42 : lineSum 0 42 = 88719724352648051153698660790619340800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_43 : lineSum 0 43 = 76360879654675049822763298437306777600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_44 : lineSum 0 44 = 75308448598780578953519313954275328000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_45 : lineSum 0 45 = 87314968318998769342945089515893555200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_46 : lineSum 0 46 = 115642427525730304130957027054085734400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_47 : lineSum 0 47 = 165709713542975372673477066208208486400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_48 : lineSum 0 48 = 233836963227750499409762931307865702400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_49 : lineSum 0 49 = 316368728018040289064903425679110963200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_50 : lineSum 0 50 = 414149706356979548112652243377428889600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_51 : lineSum 0 51 = 529405601927074381675784523899260108800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_52 : lineSum 0 52 = 664638968626516256710486542340482662400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_53 : lineSum 0 53 = 824002588636709039510308016089359974400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_54 : lineSum 0 54 = 1014546226312321539162282942718279680000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_55 : lineSum 0 55 = 1266069493020227746043156654727364608000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_56 : lineSum 0 56 = 1533309197017505866928466822369902592000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_57 : lineSum 0 57 = 1806053329532148524837199597092732928000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_58 : lineSum 0 58 = 2084989852709299561723973802890625024000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_59 : lineSum 0 59 = 2370623484486249675231470392411422720000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_60 : lineSum 0 60 = 2663875385772212910557319144224587776000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_61 : lineSum 0 61 = 2967044300421128892354717207033701990400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_62 : lineSum 0 62 = 3280719804168377661004629730891137024000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_63 : lineSum 0 63 = 3605833945912578924799958032477008691200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_64 : lineSum 0 64 = 3943715128665214439581411257839989555200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_65 : lineSum 0 65 = 4282390429314378664152901495994449920000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_66 : lineSum 0 66 = 4611991096281076540190481880144517529600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_67 : lineSum 0 67 = 4928910361947656917232364087993276825600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_68 : lineSum 0 68 = 5229169104010365515510401821581928038400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_69 : lineSum 0 69 = 5509103788405461667539449059483425177600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_70 : lineSum 0 70 = 5765612299625119737678261644649981542400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_71 : lineSum 0 71 = 5995584777564556179292001626342450790400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_72 : lineSum 0 72 = 6194862732896305843367796057338963558400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_73 : lineSum 0 73 = 6360722676321985690157206477387019059200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_74 : lineSum 0 74 = 6491184727363574597226751260680729395200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_75 : lineSum 0 75 = 6582703630771965886314581706711603609600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_76 : lineSum 0 76 = 6634414153927702752385383946728662630400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_77 : lineSum 0 77 = 6644213077842410810571642737544029798400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_78 : lineSum 0 78 = 6612182152795161579906168988627265126400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_79 : lineSum 0 79 = 6538073569222667657580569081008462233600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_80 : lineSum 0 80 = 6424367674508932930137858376668178022400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_81 : lineSum 0 81 = 6278295086544878774445619618856828928000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_82 : lineSum 0 82 = 6117492061052876813597092710093894451200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_83 : lineSum 0 83 = 5956668875191372786329645622724709580800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_84 : lineSum 0 84 = 5805147321699011388379049095400207155200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_85 : lineSum 0 85 = 5669012824601617105676281386392931532800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_86 : lineSum 0 86 = 5548667357237478749111410795814584320000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_87 : lineSum 0 87 = 5378042814359299832170088907435461836800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_88 : lineSum 0 88 = 5149182994251371871392660682275448422400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_89 : lineSum 0 89 = 4869536672295327688734485909513384755200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_90 : lineSum 0 90 = 4543573710241386310160493317034344448000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_91 : lineSum 0 91 = 4178759242219860384194519727749254348800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_92 : lineSum 0 92 = 3783862706514738819467950764779057971200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_93 : lineSum 0 93 = 3366764483601617235186308752286416896000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_94 : lineSum 0 94 = 2937121189154073477764389453780588953600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_95 : lineSum 0 95 = 2505045061708223537147496893381187993600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_96 : lineSum 0 96 = 2080865248597330071745614266892917145600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_97 : lineSum 0 97 = 1674848758130108777160079768144576512000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_98 : lineSum 0 98 = 1296879586855960251157886623161935462400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_99 : lineSum 0 99 = 956094746013771654223754449605623808000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_100 : lineSum 0 100 = 660476151864320968797773503851292262400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_101 : lineSum 0 101 = 423016886912937713811080563956645888000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_102 : lineSum 0 102 = 250204869946940672145870126463529779200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_103 : lineSum 0 103 = 125317657515117214009312351666097356800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_104 : lineSum 0 104 = 50454044010438526053557042556174336000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_105 : lineSum 0 105 = 43369611654804825579993706888219852800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_106 : lineSum 0 106 = 71540974953608524993407808506219724800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_107 : lineSum 0 107 = 116965592418363668568161501450128588800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_108 : lineSum 0 108 = 155836740595292200268466645226645094400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_109 : lineSum 0 109 = 172873285941173163645817785114899251200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row0_110 : lineSum 0 110 = 140202445694164223416479394062925824000 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_0 : columnSum 0 = 257139545130630334198306982133806137344000 := by
  simp only [columnSum, addRange, row0_0, row0_1, row0_2, row0_3, row0_4, row0_5, row0_6, row0_7, row0_8, row0_9, row0_10, row0_11, row0_12, row0_13, row0_14, row0_15, row0_16, row0_17, row0_18, row0_19, row0_20, row0_21, row0_22, row0_23, row0_24, row0_25, row0_26, row0_27, row0_28, row0_29, row0_30, row0_31, row0_32, row0_33, row0_34, row0_35, row0_36, row0_37, row0_38, row0_39, row0_40, row0_41, row0_42, row0_43, row0_44, row0_45, row0_46, row0_47, row0_48, row0_49, row0_50, row0_51, row0_52, row0_53, row0_54, row0_55, row0_56, row0_57, row0_58, row0_59, row0_60, row0_61, row0_62, row0_63, row0_64, row0_65, row0_66, row0_67, row0_68, row0_69, row0_70, row0_71, row0_72, row0_73, row0_74, row0_75, row0_76, row0_77, row0_78, row0_79, row0_80, row0_81, row0_82, row0_83, row0_84, row0_85, row0_86, row0_87, row0_88, row0_89, row0_90, row0_91, row0_92, row0_93, row0_94, row0_95, row0_96, row0_97, row0_98, row0_99, row0_100, row0_101, row0_102, row0_103, row0_104, row0_105, row0_106, row0_107, row0_108, row0_109, row0_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row1_0 : lineSum 1 0 = 7697756972068434156824669290373610209280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_1 : lineSum 1 1 = 6308368724458636507813530123429803458560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_2 : lineSum 1 2 = 5362806335730678369730732182404553768960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_3 : lineSum 1 3 = 4909932202099238309738040709609087303680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_4 : lineSum 1 4 = 4533693231606995502384681801124298096640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_5 : lineSum 1 5 = 4143683418625821315948400601540497244160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_6 : lineSum 1 6 = 3727673056384460677830888625304827330560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_7 : lineSum 1 7 = 3292221603436688106120994588674930769920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_8 : lineSum 1 8 = 2843293804675980551541500961977574359040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_9 : lineSum 1 9 = 2388731859686870714307501524240459366400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_10 : lineSum 1 10 = 1936691275526291130613710862361296896000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_11 : lineSum 1 11 = 1490545205398628837735370685271223828480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_12 : lineSum 1 12 = 1067016099735398680624005795152752803840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_13 : lineSum 1 13 = 646166061397598921698369056254334074880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_14 : lineSum 1 14 = 319849103032605238714713134708167802880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_15 : lineSum 1 15 = 106045856804278818190929042974472929280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_16 : lineSum 1 16 = 16589233860852390829036923786488709120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_17 : lineSum 1 17 = 2161110576524767049218076594625576960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_18 : lineSum 1 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_19 : lineSum 1 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_20 : lineSum 1 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_21 : lineSum 1 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_22 : lineSum 1 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_23 : lineSum 1 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_24 : lineSum 1 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_25 : lineSum 1 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_26 : lineSum 1 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_27 : lineSum 1 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_28 : lineSum 1 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_29 : lineSum 1 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_30 : lineSum 1 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_31 : lineSum 1 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_32 : lineSum 1 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_33 : lineSum 1 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_34 : lineSum 1 34 = 19742892246811566395922746868120944640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_35 : lineSum 1 35 = 59195171284466192031480901909925068800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_36 : lineSum 1 36 = 89985003313980365219060163359161712640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_37 : lineSum 1 37 = 110619779440759503536296810193533009920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_38 : lineSum 1 38 = 121303226245663292267992104109269319680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_39 : lineSum 1 39 = 121927900938683638670774509911240867840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_40 : lineSum 1 40 = 114329867100741826134672849649344184320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_41 : lineSum 1 41 = 99708622058303204911970350476117934080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_42 : lineSum 1 42 = 80527942498753261963122660831689441280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_43 : lineSum 1 43 = 70994869885110442488035969066021683200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_44 : lineSum 1 44 = 72724471200283775681296261379228958720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_45 : lineSum 1 45 = 86886716865166795391553598053804933120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_46 : lineSum 1 46 = 117868377785654980154451503700907130880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_47 : lineSum 1 47 = 169222090339397499001211923127221616640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_48 : lineSum 1 48 = 237238298822373280559055482750867865600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_49 : lineSum 1 49 = 319331374227816991039063464455574650880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_50 : lineSum 1 50 = 417615927941194218715973756445461053440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_51 : lineSum 1 51 = 533185046903345339465668497685484666880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_52 : lineSum 1 52 = 669056325872478326553133728227477422080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_53 : lineSum 1 53 = 828335317534958868906835597714092195840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_54 : lineSum 1 54 = 1017310834280330790003153079923627786240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_55 : lineSum 1 55 = 1263571338455184338356258090455662592000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_56 : lineSum 1 56 = 1531153766175052112531641051812011704320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_57 : lineSum 1 57 = 1804029581854999968394431276882749030400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_58 : lineSum 1 58 = 2082715238573718902063606846901159198720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_59 : lineSum 1 59 = 2368249891213445699582717619952806789120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_60 : lineSum 1 60 = 2662368695370280671304480892353605795840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_61 : lineSum 1 61 = 2965318261348741248641530922523804303360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_62 : lineSum 1 62 = 3278220828002128041877754157417029959680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_63 : lineSum 1 63 = 3602277739839243358615512174833203937280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_64 : lineSum 1 64 = 3938761554084870170263113860469793751040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_65 : lineSum 1 65 = 4273179664424170778410916345367704371200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_66 : lineSum 1 66 = 4598145564597560662595763613423758213120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_67 : lineSum 1 67 = 4910670659092885924150785132592355082240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_68 : lineSum 1 68 = 5206602808371004025173063917472642498560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_69 : lineSum 1 69 = 5482368064967968260483341617410531655680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_70 : lineSum 1 70 = 5734524361153135803665995344617888808960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_71 : lineSum 1 71 = 5960873199966458581980562207668216791040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_72 : lineSum 1 72 = 6156940408905335383211897034805755248640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_73 : lineSum 1 73 = 6319732755444790481650021199048500838400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_74 : lineSum 1 74 = 6447873133473975978449181819954203197440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_75 : lineSum 1 75 = 6537831626287573170695680882523252981760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_76 : lineSum 1 76 = 6588165687899363746386858492151254220800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_77 : lineSum 1 77 = 6597777909044238269503630406586130759680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_78 : lineSum 1 78 = 6565843361095225019346937138698812129280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_79 : lineSum 1 79 = 6492604639474114076551641227496385413120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_80 : lineSum 1 80 = 6380092217127819005273045999543836999680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_81 : lineSum 1 81 = 6235272268117676619891117291919386869760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_82 : lineSum 1 82 = 6074197961765076310253636841758816993280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_83 : lineSum 1 83 = 5913277053203891836797844682775409459200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_84 : lineSum 1 84 = 5760473733977075502622032666361583370240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_85 : lineSum 1 85 = 5623527990283110752383765511315726008320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_86 : lineSum 1 86 = 5503826269981630821714983232592674816000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_87 : lineSum 1 87 = 5339653502646174283823437388469554380800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_88 : lineSum 1 88 = 5117864009382314932198055783140939530240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_89 : lineSum 1 89 = 4845313481799676326310197124346759086080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_90 : lineSum 1 90 = 4526995900603213855179938851916768870400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_91 : lineSum 1 91 = 4169375041491710197652793413020082503680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_92 : lineSum 1 92 = 3781888333532608776003130852312570920960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_93 : lineSum 1 93 = 3371941873185642957322083857028675010560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_94 : lineSum 1 94 = 2948911538107175559271274214511576350720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_95 : lineSum 1 95 = 2522702322634195422560985643520297533440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_96 : lineSum 1 96 = 2103448480523292456989897915160393154560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_97 : lineSum 1 97 = 1701242920111142318721560481117209886720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_98 : lineSum 1 98 = 1325825616681351947609333111612107653120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_99 : lineSum 1 99 = 986229731858741090098229885287331266560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_100 : lineSum 1 100 = 690384356748916302171079397459330334720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_101 : lineSum 1 101 = 448250200870957730449902436273398743040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_102 : lineSum 1 102 = 271390014826701217820879468137870786560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_103 : lineSum 1 103 = 144352563273794856493069955113785753600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_104 : lineSum 1 104 = 66344470863741540124468326500967383040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_105 : lineSum 1 105 = 47617088096983434368812547674975764480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_106 : lineSum 1 106 = 72238641976615003449766544340544389120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_107 : lineSum 1 107 = 114010744709865502770994737053360455680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_108 : lineSum 1 108 = 149965338535343529304123597243023360000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_109 : lineSum 1 109 = 165144419993523288754000017511730380800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row1_110 : lineSum 1 110 = 133901920377815982304531590756591206400 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_1 : columnSum 1 = 256055795958295501191363316584817675468800 := by
  simp only [columnSum, addRange, row1_0, row1_1, row1_2, row1_3, row1_4, row1_5, row1_6, row1_7, row1_8, row1_9, row1_10, row1_11, row1_12, row1_13, row1_14, row1_15, row1_16, row1_17, row1_18, row1_19, row1_20, row1_21, row1_22, row1_23, row1_24, row1_25, row1_26, row1_27, row1_28, row1_29, row1_30, row1_31, row1_32, row1_33, row1_34, row1_35, row1_36, row1_37, row1_38, row1_39, row1_40, row1_41, row1_42, row1_43, row1_44, row1_45, row1_46, row1_47, row1_48, row1_49, row1_50, row1_51, row1_52, row1_53, row1_54, row1_55, row1_56, row1_57, row1_58, row1_59, row1_60, row1_61, row1_62, row1_63, row1_64, row1_65, row1_66, row1_67, row1_68, row1_69, row1_70, row1_71, row1_72, row1_73, row1_74, row1_75, row1_76, row1_77, row1_78, row1_79, row1_80, row1_81, row1_82, row1_83, row1_84, row1_85, row1_86, row1_87, row1_88, row1_89, row1_90, row1_91, row1_92, row1_93, row1_94, row1_95, row1_96, row1_97, row1_98, row1_99, row1_100, row1_101, row1_102, row1_103, row1_104, row1_105, row1_106, row1_107, row1_108, row1_109, row1_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row2_0 : lineSum 2 0 = 7600237452614620032581945406760754872320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_1 : lineSum 2 1 = 6239957762937183241453150205987153510400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_2 : lineSum 2 2 = 5323768674164131265856802003586383872000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_3 : lineSum 2 3 = 4886695101676468705302619488255580569600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_4 : lineSum 2 4 = 4517382570774525345124131370527086346240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_5 : lineSum 2 5 = 4129530591426611960254602938318585856000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_6 : lineSum 2 6 = 3715850292122614468936308285133333463040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_7 : lineSum 2 7 = 3282908744654768759199177442010899415040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_8 : lineSum 2 8 = 2836709671669469651477113093989272125440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_9 : lineSum 2 9 = 2385494111786857179067358376084740505600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_10 : lineSum 2 10 = 1936013283730324812459532002514698240000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_11 : lineSum 2 11 = 1486690374060446083617242037010563072000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_12 : lineSum 2 12 = 1062908304293795654057947554483410042880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_13 : lineSum 2 13 = 643479654523856473372682032724500807680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_14 : lineSum 2 14 = 314235580645303168888925162383249244160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_15 : lineSum 2 15 = 101359932192572564084038828073775267840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_16 : lineSum 2 16 = 15113668155138934679161231776185057280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_17 : lineSum 2 17 = 2033999630719853891657292544254935040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_18 : lineSum 2 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_19 : lineSum 2 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_20 : lineSum 2 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_21 : lineSum 2 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_22 : lineSum 2 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_23 : lineSum 2 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_24 : lineSum 2 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_25 : lineSum 2 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_26 : lineSum 2 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_27 : lineSum 2 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_28 : lineSum 2 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_29 : lineSum 2 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_30 : lineSum 2 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_31 : lineSum 2 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_32 : lineSum 2 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_33 : lineSum 2 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_34 : lineSum 2 34 = 13996369125148844291569589734185369600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_35 : lineSum 2 35 = 51375158953482279786884778244335206400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_36 : lineSum 2 36 = 80756307881305149282704077654012723200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_37 : lineSum 2 37 = 100819197046317883741731781967043624960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_38 : lineSum 2 38 = 111222302597771148269323991658623139840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_39 : lineSum 2 39 = 112324634415965001209942475666358272000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_40 : lineSum 2 40 = 105228091892893183816130911472273326080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_41 : lineSum 2 41 = 91728031733118611193117426265589022720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_42 : lineSum 2 42 = 74376622187504485995144001267276185600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_43 : lineSum 2 43 = 67512404788451694723849269951940526080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_44 : lineSum 2 44 = 71452961298781624933571958490886307840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_45 : lineSum 2 45 = 87584019004867208693584073543940833280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_46 : lineSum 2 46 = 120565491726523998493419773516442501120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_47 : lineSum 2 47 = 173415181506865730375024509734648545280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_48 : lineSum 2 48 = 241909359087510031174036068741131796480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_49 : lineSum 2 49 = 324154975307206301502123886511086632960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_50 : lineSum 2 50 = 422054937764197102555268350298365624320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_51 : lineSum 2 51 = 537933233753624791300265957652179189760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_52 : lineSum 2 52 = 673771357811416293843921580703644385280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_53 : lineSum 2 53 = 832645586153653697596394100753810063360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_54 : lineSum 2 54 = 1020407302014158193952707827257363660800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_55 : lineSum 2 55 = 1261748889803741035307856689778130944000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_56 : lineSum 2 56 = 1529267927466065486115742525918040555520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_57 : lineSum 2 57 = 1801878062988526009348399447351429693440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_58 : lineSum 2 58 = 2081054532198004712804160012244463124480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_59 : lineSum 2 59 = 2367077624236331448639740484739431137280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_60 : lineSum 2 60 = 2660762151203979487834532377738755440640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_61 : lineSum 2 61 = 2963100633343352151071151189388374835200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_62 : lineSum 2 62 = 3275168715218742685396682980456314961920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_63 : lineSum 2 63 = 3598117703717103308028478507410857656320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_64 : lineSum 2 64 = 3933166699573273899789820051321069240320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_65 : lineSum 2 65 = 4263431578365352513187808691348517683200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_66 : lineSum 2 66 = 4583929329550120227803277398520732057600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_67 : lineSum 2 67 = 4892116458646199342459392560106265640960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_68 : lineSum 2 68 = 5183853232126589574636895901430149283840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_69 : lineSum 2 69 = 5455581259132349713441596136571503902720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_70 : lineSum 2 70 = 5703869698526711683504663273190876774400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_71 : lineSum 2 71 = 5926363967990683739499020150023252869120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_72 : lineSum 2 72 = 6119339425949612775465935289813471068160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_73 : lineSum 2 73 = 6279517753916734656467157507036288122880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_74 : lineSum 2 74 = 6405089739555566715275340240063540756480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_75 : lineSum 2 75 = 6493567837185006516537686548894502092800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_76 : lineSum 2 76 = 6542594211337636963280915875157791211520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_77 : lineSum 2 77 = 6552064273828007316538801054621284433920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_78 : lineSum 2 78 = 6520256941033657086288904516274560696320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_79 : lineSum 2 79 = 6447897899392517023915098872985912606720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_80 : lineSum 2 80 = 6336663227367020391352259917518030766080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_81 : lineSum 2 81 = 6192994978191228225980123881072345743360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_82 : lineSum 2 82 = 6032358678267094178078831643741860659200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_83 : lineSum 2 83 = 5870529758606051629533557706868968652800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_84 : lineSum 2 84 = 5716439822794081916224593014571317329920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_85 : lineSum 2 85 = 5578691679932864352076386075026317639680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_86 : lineSum 2 86 = 5459628057767487345680996184304386048000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_87 : lineSum 2 87 = 5301783954670393979214799319879500431360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_88 : lineSum 2 88 = 5086927322002725911423757671873736867840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_89 : lineSum 2 89 = 4821324865334377474393774368220281569280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_90 : lineSum 2 90 = 4510505606533302337093926631846497484800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_91 : lineSum 2 91 = 4160467952671324401262771809572062494720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_92 : lineSum 2 92 = 3779723203698057837903622200148057128960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_93 : lineSum 2 93 = 3376799949469094116031921433773447577600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_94 : lineSum 2 94 = 2960268301450138007609983965602827468800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_95 : lineSum 2 95 = 2539830412514722310237639883853135872000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_96 : lineSum 2 96 = 2125429525746709875082128632356672634880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_97 : lineSum 2 97 = 1726987611577061383215656563502795980800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_98 : lineSum 2 98 = 1354102857983485080102344915000292802560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_99 : lineSum 2 99 = 1015705673118946853251204762785766440960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_100 : lineSum 2 100 = 719672073564311167578702049047226613760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_101 : lineSum 2 101 = 472927076198909221569431775723713986560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_102 : lineSum 2 102 = 292045769997801384732834596480719257600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_103 : lineSum 2 103 = 163095154642674739396704622734213120000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_104 : lineSum 2 104 = 81818435417995450939889663338264657920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_105 : lineSum 2 105 = 51852942574958926655683326490139688960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_106 : lineSum 2 106 = 72985237319835764921723041070878556160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_107 : lineSum 2 107 = 111172203123024615410348128362792222720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_108 : lineSum 2 108 = 144260990079091030326029795907694755840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_109 : lineSum 2 109 = 157613889747813988389122612259717120000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row2_110 : lineSum 2 110 = 127748720268008685983357522780199321600 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_2 : columnSum 2 = 254978775776026630065328277141348941824000 := by
  simp only [columnSum, addRange, row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9, row2_10, row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18, row2_19, row2_20, row2_21, row2_22, row2_23, row2_24, row2_25, row2_26, row2_27, row2_28, row2_29, row2_30, row2_31, row2_32, row2_33, row2_34, row2_35, row2_36, row2_37, row2_38, row2_39, row2_40, row2_41, row2_42, row2_43, row2_44, row2_45, row2_46, row2_47, row2_48, row2_49, row2_50, row2_51, row2_52, row2_53, row2_54, row2_55, row2_56, row2_57, row2_58, row2_59, row2_60, row2_61, row2_62, row2_63, row2_64, row2_65, row2_66, row2_67, row2_68, row2_69, row2_70, row2_71, row2_72, row2_73, row2_74, row2_75, row2_76, row2_77, row2_78, row2_79, row2_80, row2_81, row2_82, row2_83, row2_84, row2_85, row2_86, row2_87, row2_88, row2_89, row2_90, row2_91, row2_92, row2_93, row2_94, row2_95, row2_96, row2_97, row2_98, row2_99, row2_100, row2_101, row2_102, row2_103, row2_104, row2_105, row2_106, row2_107, row2_108, row2_109, row2_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row3_0 : lineSum 3 0 = 7477374590037437902797936325455479439360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_1 : lineSum 3 1 = 6150377175209013212763260941022000578560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_2 : lineSum 3 2 = 5275379464280753614650302088309795717120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_3 : lineSum 3 3 = 4861824255240039286658701770113807155200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_4 : lineSum 3 4 = 4500484916253599961210772210898168709120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_5 : lineSum 3 5 = 4114496670858907775808756644065119436800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_6 : lineSum 3 6 = 3703120583633066422823319743761188126720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_7 : lineSum 3 7 = 3272475450700953343064538253558734520320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_8 : lineSum 3 8 = 2829406126190389185919411403893006663680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_9 : lineSum 3 9 = 2382169251856905776467191550598450380800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_10 : lineSum 3 10 = 1934986934508438144476904053841690624000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_11 : lineSum 3 11 = 1488204335619425971431231006054334464000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_12 : lineSum 3 12 = 1059540172725248464991026069634065367040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_13 : lineSum 3 13 = 643090344115356420436423454575733637120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_14 : lineSum 3 14 = 311289053582004854429246533889658716160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_15 : lineSum 3 15 = 97598342126388175645400655633686200320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_16 : lineSum 3 16 = 14596565042509761568305126191231139840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_17 : lineSum 3 17 = 2832615129216615788141769228502302720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_18 : lineSum 3 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_19 : lineSum 3 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_20 : lineSum 3 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_21 : lineSum 3 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_22 : lineSum 3 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_23 : lineSum 3 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_24 : lineSum 3 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_25 : lineSum 3 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_26 : lineSum 3 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_27 : lineSum 3 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_28 : lineSum 3 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_29 : lineSum 3 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_30 : lineSum 3 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_31 : lineSum 3 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_32 : lineSum 3 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_33 : lineSum 3 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_34 : lineSum 3 34 = 12480717691227616876795892764291891200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_35 : lineSum 3 35 = 47865763895641866608026816071991296000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_36 : lineSum 3 36 = 75786247236793190492155155697690214400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_37 : lineSum 3 37 = 94824815949330310795524307305147924480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_38 : lineSum 3 38 = 104652618296873913461539699229420421120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_39 : lineSum 3 39 = 105735410379881486972498203819366809600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_40 : lineSum 3 40 = 98970982562600416008865404734936186880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_41 : lineSum 3 41 = 86040587689445555780818463936647004160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_42 : lineSum 3 42 = 70420630852326305944490228945312808960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_43 : lineSum 3 43 = 65714884277043891078033646928182640640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_44 : lineSum 3 44 = 71406975890073935738137403286462136320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_45 : lineSum 3 45 = 89313652039583979392894823178091888640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_46 : lineSum 3 46 = 123860714777179708101916883431859159040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_47 : lineSum 3 47 = 177951176966117182252804110369989591040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_48 : lineSum 3 48 = 246850782816287755560088720305936138240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_49 : lineSum 3 49 = 329654864153888628097002067309333708800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_50 : lineSum 3 50 = 428226137469194694620117051249810472960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_51 : lineSum 3 51 = 544191398652838649495304666847781191680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_52 : lineSum 3 52 = 679805782990444910630261192900475617280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_53 : lineSum 3 53 = 838107369395060071834939213420403097600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_54 : lineSum 3 54 = 1024601844442648064262729960475872460800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_55 : lineSum 3 55 = 1260162574800051043635001449493561344000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_56 : lineSum 3 56 = 1527914736129899520078622099390342103040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_57 : lineSum 3 57 = 1800992273803062557355609398053674024960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_58 : lineSum 3 58 = 2079966659039500711525693799346434211840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_59 : lineSum 3 59 = 2365608826736965263906188542860682199040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_60 : lineSum 3 60 = 2658783126588214395335615995517207838720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_61 : lineSum 3 61 = 2960440749688873741653036996608606208000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_62 : lineSum 3 62 = 3271612709448311524344321422865593794560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_63 : lineSum 3 63 = 3594156358436627530632432139071400181760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_64 : lineSum 3 64 = 3926977776672356588896711578734930165760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_65 : lineSum 3 65 = 4253184645490744864203297397626961920000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_66 : lineSum 3 66 = 4569550710137620450120239557364449280000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_67 : lineSum 3 67 = 4873270075297052512818598948742304890880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_68 : lineSum 3 68 = 5160934627327529844213250042823410974720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_69 : lineSum 3 69 = 5428750030583151970533828409108565852160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_70 : lineSum 3 70 = 5673367332610046808964869208628212531200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_71 : lineSum 3 71 = 5892050373673896686401855041395760168960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_72 : lineSum 3 72 = 6082047216086589427021946968536064327680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_73 : lineSum 3 73 = 6239713954760087702697859105947044413440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_74 : lineSum 3 74 = 6362812413642369534760151824998812221440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_75 : lineSum 3 75 = 6449886547123674460566901305721857638400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_76 : lineSum 3 76 = 6498009122531791868425673130371365601280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_77 : lineSum 3 77 = 6507041579234609649721171375243399004160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_78 : lineSum 3 78 = 6475391000124640820859268578101746728960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_79 : lineSum 3 79 = 6403920977353541702055805891139561717760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_80 : lineSum 3 80 = 6294292565487368332245684067439764439040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_81 : lineSum 3 81 = 6151786209221633608950837794064560947200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_82 : lineSum 3 82 = 5991167585347639892172645251993852313600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_83 : lineSum 3 83 = 5829272062661454369802578536804051189760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_84 : lineSum 3 84 = 5674844718145117982058398916151742300160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_85 : lineSum 3 85 = 5534478159476288228704278328585161277440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_86 : lineSum 3 86 = 5416046843632685463872812575813599232000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_87 : lineSum 3 87 = 5264411829140498037534368584022116270080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_88 : lineSum 3 88 = 5056354554493471188897093264800040222720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_89 : lineSum 3 89 = 4797557378976982946240954198364002058240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_90 : lineSum 3 90 = 4494093554327734039607014321592834457600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_91 : lineSum 3 91 = 4151495807157826747692606430658537717760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_92 : lineSum 3 92 = 3777402938430567698036556719311656714240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_93 : lineSum 3 93 = 3381341242441506139382632198997527756800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_94 : lineSum 3 94 = 2971197068889691392849852349463897702400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_95 : lineSum 3 95 = 2556437450945211954069049475363900620800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_96 : lineSum 3 96 = 2146818426314454112916722280727592304640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_97 : lineSum 3 97 = 1752094137958666215191009717320345190400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_98 : lineSum 3 98 = 1381723198404042038925560384771419668480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_99 : lineSum 3 99 = 1044534368745034694429851625054092001280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_100 : lineSum 3 100 = 748350386242817440410217764201757409280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_101 : lineSum 3 101 = 499568998766774924406820829885371514880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_102 : lineSum 3 102 = 312426420136369424311326284431156838400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_103 : lineSum 3 103 = 181366836292906371374835031257533644800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_104 : lineSum 3 104 = 96888450284212078302228825294445608960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_105 : lineSum 3 105 = 57811826151997880721914754261478932480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_106 : lineSum 3 106 = 73781362492509820128888434478712750080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_107 : lineSum 3 107 = 108449705860708060776879818813584834560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_108 : lineSum 3 108 = 138722922266237848154210052369401118720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_109 : lineSum 3 109 = 150280683168251387815203683909379686400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row3_110 : lineSum 3 110 = 121741986334585397168657379072304742400 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_3 : columnSum 3 = 253908996281050593922815453599901426647040 := by
  simp only [columnSum, addRange, row3_0, row3_1, row3_2, row3_3, row3_4, row3_5, row3_6, row3_7, row3_8, row3_9, row3_10, row3_11, row3_12, row3_13, row3_14, row3_15, row3_16, row3_17, row3_18, row3_19, row3_20, row3_21, row3_22, row3_23, row3_24, row3_25, row3_26, row3_27, row3_28, row3_29, row3_30, row3_31, row3_32, row3_33, row3_34, row3_35, row3_36, row3_37, row3_38, row3_39, row3_40, row3_41, row3_42, row3_43, row3_44, row3_45, row3_46, row3_47, row3_48, row3_49, row3_50, row3_51, row3_52, row3_53, row3_54, row3_55, row3_56, row3_57, row3_58, row3_59, row3_60, row3_61, row3_62, row3_63, row3_64, row3_65, row3_66, row3_67, row3_68, row3_69, row3_70, row3_71, row3_72, row3_73, row3_74, row3_75, row3_76, row3_77, row3_78, row3_79, row3_80, row3_81, row3_82, row3_83, row3_84, row3_85, row3_86, row3_87, row3_88, row3_89, row3_90, row3_91, row3_92, row3_93, row3_94, row3_95, row3_96, row3_97, row3_98, row3_99, row3_100, row3_101, row3_102, row3_103, row3_104, row3_105, row3_106, row3_107, row3_108, row3_109, row3_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row4_0 : lineSum 4 0 = 7326584048152270900126388075289895895040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_1 : lineSum 4 1 = 6051246328871811210577419552191313346560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_2 : lineSum 4 2 = 5222487799426225968020214288538824867840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_3 : lineSum 4 3 = 4837349609860362464515549580623671459840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_4 : lineSum 4 4 = 4482199042297586413887119429318102876160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_5 : lineSum 4 5 = 4098231898827983829922627265783528816640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_6 : lineSum 4 6 = 3689099398522917753596367457391369256960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_7 : lineSum 4 7 = 3261285176288926162326989925378981888000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_8 : lineSum 4 8 = 2821438248827671748804566430034648760320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_9 : lineSum 4 9 = 2378497646225986523989854603203218636800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_10 : lineSum 4 10 = 1933604856344515422563635785231089664000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_11 : lineSum 4 11 = 1489350529162134681059224141053493248000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_12 : lineSum 4 12 = 1056891325953532199780847629440253952000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_13 : lineSum 4 13 = 645209679833522205844347382190806794240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_14 : lineSum 4 14 = 309632175380398682505039091982401536000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_15 : lineSum 4 15 = 94745189755771815328302421430882795520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_16 : lineSum 4 16 = 15026749356888176179334191087895838720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_17 : lineSum 4 17 = 4546443953495099346647792005422120960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_18 : lineSum 4 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_19 : lineSum 4 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_20 : lineSum 4 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_21 : lineSum 4 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_22 : lineSum 4 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_23 : lineSum 4 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_24 : lineSum 4 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_25 : lineSum 4 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_26 : lineSum 4 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_27 : lineSum 4 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_28 : lineSum 4 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_29 : lineSum 4 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_30 : lineSum 4 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_31 : lineSum 4 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_32 : lineSum 4 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_33 : lineSum 4 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_34 : lineSum 4 34 = 15202434647110210451810607850784686080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_35 : lineSum 4 35 = 48681897725818870899319442667523276800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_36 : lineSum 4 36 = 74891031295271118576290291501649100800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_37 : lineSum 4 37 = 92644761581593790443455057953056358400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_38 : lineSum 4 38 = 101628159100885327911639217407295488000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_39 : lineSum 4 39 = 102196207090918397404149278667073781760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_40 : lineSum 4 40 = 95323031806829553718940552646544588800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_41 : lineSum 4 41 = 82688307165921273085256530933988720640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_42 : lineSum 4 42 = 68450360574825156782740267974863093760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_43 : lineSum 4 43 = 65491288616794173507123226469428101120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_44 : lineSum 4 44 = 72672115453765247319977650584081530880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_45 : lineSum 4 45 = 92029617606799590246217880800926105600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_46 : lineSum 4 46 = 128052277213025378524950562781687316480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_47 : lineSum 4 47 = 182813409236591065242615869837410959360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_48 : lineSum 4 48 = 252340201861649862207845045766635520000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_49 : lineSum 4 49 = 335841944788134911841680493075329187840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_50 : lineSum 4 50 = 434628965042137592094907778907441070080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_51 : lineSum 4 51 = 550634597326631404881187962249037086720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_52 : lineSum 4 52 = 686059016014002839653084633581545717760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_53 : lineSum 4 53 = 843702159446321527793274794127041495040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_54 : lineSum 4 54 = 1029363559948316258230791996196792565760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_55 : lineSum 4 55 = 1259781841240622259707786944136504279040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_56 : lineSum 4 56 = 1527344179324732177358288083418388234240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_57 : lineSum 4 57 = 1800106308801746355973494089037112934400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_58 : lineSum 4 58 = 2078709634917852303295389557776717578240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_59 : lineSum 4 59 = 2363891870012669914233874706746219560960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_60 : lineSum 4 60 = 2656480949685295687880403676633397329920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_61 : lineSum 4 61 = 2957388476771575787719261483276181176320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_62 : lineSum 4 62 = 3268593704267387720179836227960879185920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_63 : lineSum 4 63 = 3591260573890119829848959810080383959040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_64 : lineSum 4 64 = 3920243010190827743910324697142386360320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_65 : lineSum 4 65 = 4242478543057031612203343259311682355200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_66 : lineSum 4 66 = 4554811139195808059085475821380380262400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_67 : lineSum 4 67 = 4854155324072914644887141214087799111680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_68 : lineSum 4 68 = 5137862880170070022063460578406799114240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_69 : lineSum 4 69 = 5401882783723576667781066067934541250560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_70 : lineSum 4 70 = 5642944745397137721111256949426444697600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_71 : lineSum 4 71 = 5857927594231366725870358767327020974080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_72 : lineSum 4 72 = 6045053137616344874823269528928212090880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_73 : lineSum 4 73 = 6200305629590843854795040239105340866560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_74 : lineSum 4 74 = 6321191171472703830134776993588032307200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_75 : lineSum 4 75 = 6406763940242565650071523236188985098240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_76 : lineSum 4 76 = 6454171570221447284138643332078050344960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_77 : lineSum 4 77 = 6462681004676833761670288304517837619200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_78 : lineSum 4 78 = 6431429380711821147957778501166129479680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_79 : lineSum 4 79 = 6360963189860399498581108322822968442880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_80 : lineSum 4 80 = 6252610179860543985940819495069522329600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_81 : lineSum 4 81 = 6111412898419079012379180826559781273600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_82 : lineSum 4 82 = 5951402638818936570512951262627965829120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_83 : lineSum 4 83 = 5789083943524258699905434897613310525440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_84 : lineSum 4 84 = 5633853137103803931042756718832383426560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_85 : lineSum 4 85 = 5492545888310561975703554171774901288960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_86 : lineSum 4 86 = 5373057690262767951671580240306978816000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_87 : lineSum 4 87 = 5227515537174284812711249729148167127040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_88 : lineSum 4 88 = 5026127898515273682571652749521447813120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_89 : lineSum 4 89 = 4773997932233926431801636919510914170880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_90 : lineSum 4 90 = 4477750666771665187674907273067633049600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_91 : lineSum 4 91 = 4142453527349331386907685811537685381120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_92 : lineSum 4 92 = 3775554020377247275823560947503594864640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_93 : lineSum 4 93 = 3385568096804880364200838315696521216000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_94 : lineSum 4 94 = 2981703175450139981105620333947294842880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_95 : lineSum 4 95 = 2572531258495057744586505488848573562880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_96 : lineSum 4 96 = 2167624905649315412965280117071290040320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_97 : lineSum 4 97 = 1776573489872531537128386721310352998400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_98 : lineSum 4 98 = 1408698235597354927131752113086598348800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_99 : lineSum 4 99 = 1072727370120798437579378872846056161280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_100 : lineSum 4 100 = 776430186780557105443491041197847347200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_101 : lineSum 4 101 = 526209030029063424404620398953240985600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_102 : lineSum 4 102 = 333773254796321416100244677802114416640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_103 : lineSum 4 103 = 199179857074968556439122015650183905280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_104 : lineSum 4 104 = 111566792938506454629398117753216040960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_105 : lineSum 4 105 = 65281109441873739637195729184729333760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_106 : lineSum 4 106 = 74627661775310589466200268231279902720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_107 : lineSum 4 107 = 105843045732659085624626523460339630080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_108 : lineSum 4 108 = 133350416664526498272558517188500520960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_109 : lineSum 4 109 = 143143836610629564184882976279184015360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row4_110 : lineSum 4 110 = 115880877169220052036432806281592832000 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_4 : columnSum 4 = 252849262633654435740057390654497534115840 := by
  simp only [columnSum, addRange, row4_0, row4_1, row4_2, row4_3, row4_4, row4_5, row4_6, row4_7, row4_8, row4_9, row4_10, row4_11, row4_12, row4_13, row4_14, row4_15, row4_16, row4_17, row4_18, row4_19, row4_20, row4_21, row4_22, row4_23, row4_24, row4_25, row4_26, row4_27, row4_28, row4_29, row4_30, row4_31, row4_32, row4_33, row4_34, row4_35, row4_36, row4_37, row4_38, row4_39, row4_40, row4_41, row4_42, row4_43, row4_44, row4_45, row4_46, row4_47, row4_48, row4_49, row4_50, row4_51, row4_52, row4_53, row4_54, row4_55, row4_56, row4_57, row4_58, row4_59, row4_60, row4_61, row4_62, row4_63, row4_64, row4_65, row4_66, row4_67, row4_68, row4_69, row4_70, row4_71, row4_72, row4_73, row4_74, row4_75, row4_76, row4_77, row4_78, row4_79, row4_80, row4_81, row4_82, row4_83, row4_84, row4_85, row4_86, row4_87, row4_88, row4_89, row4_90, row4_91, row4_92, row4_93, row4_94, row4_95, row4_96, row4_97, row4_98, row4_99, row4_100, row4_101, row4_102, row4_103, row4_104, row4_105, row4_106, row4_107, row4_108, row4_109, row4_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row5_0 : lineSum 5 0 = 7147981358222178676194085300839791308800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_1 : lineSum 5 1 = 5937689347569861582573307432838524723200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_2 : lineSum 5 2 = 5176076812132493588669319946601152512000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_3 : lineSum 5 3 = 4814266518105434402017348232293791744000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_4 : lineSum 5 4 = 4462344655219015510510635590576557670400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_5 : lineSum 5 5 = 4080891405663532782010569218634519552000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_6 : lineSum 5 6 = 3674488584679546058280860235336316108800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_7 : lineSum 5 7 = 3249580228037660759045042883990540902400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_8 : lineSum 5 8 = 2813323010746517255520880340123566080000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_9 : lineSum 5 9 = 2374520574958624076335878656433759436800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_10 : lineSum 5 10 = 1931859562818369840231781568142259200000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_11 : lineSum 5 11 = 1490122052373130374436920466537858560000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_12 : lineSum 5 12 = 1054962298103619665482365599259796684800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_13 : lineSum 5 13 = 648042562118708680035360723309628416000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_14 : lineSum 5 14 = 308788157565880082981166565633849344000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_15 : lineSum 5 15 = 92863381639860308685035316353505177600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_16 : lineSum 5 16 = 16392860082754653369915115423639142400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_17 : lineSum 5 17 = 7164780989148230123346896220491059200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_18 : lineSum 5 18 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_19 : lineSum 5 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_20 : lineSum 5 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_21 : lineSum 5 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_22 : lineSum 5 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_23 : lineSum 5 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_24 : lineSum 5 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_25 : lineSum 5 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_26 : lineSum 5 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_27 : lineSum 5 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_28 : lineSum 5 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_29 : lineSum 5 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_30 : lineSum 5 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_31 : lineSum 5 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_32 : lineSum 5 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_33 : lineSum 5 33 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_34 : lineSum 5 34 = 22165720395424414416179321427462758400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_35 : lineSum 5 35 = 53835923654282129655413048098516992000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_36 : lineSum 5 36 = 78315556207516115276621618752361472000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_37 : lineSum 5 37 = 94357948747612984494238785965995929600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_38 : lineSum 5 38 = 102180290308566544895447812957664256000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_39 : lineSum 5 39 = 101740576141706072947981904717603942400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_40 : lineSum 5 40 = 94579274097307362063484834231549132800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_41 : lineSum 5 41 = 81710980228985620274856540896292864000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_42 : lineSum 5 42 = 68832463974990174366059074329914572800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_43 : lineSum 5 43 = 67160243215018825598190412970974310400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_44 : lineSum 5 44 = 75604951644550955870464328202779443200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_45 : lineSum 5 45 = 96013409935431218601850343765029785600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_46 : lineSum 5 46 = 132827347723777163501250308766612480000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_47 : lineSum 5 47 = 188255844485672407129304544064082227200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_48 : lineSum 5 48 = 258531928790533467517480286080834560000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_49 : lineSum 5 49 = 342334269677566896560667945345929932800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_50 : lineSum 5 50 = 441293564645235171536794159666972262400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_51 : lineSum 5 51 = 557327162166066258011444742980861952000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_52 : lineSum 5 52 = 692976657473225032498178419903918694400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_53 : lineSum 5 53 = 850440031215006205751939630277625958400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_54 : lineSum 5 54 = 1034843079666315615869042459496293990400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_55 : lineSum 5 55 = 1259619265415135108699543346547305369600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_56 : lineSum 5 56 = 1526811906833969619095483030821665792000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_57 : lineSum 5 57 = 1799178157084056460492850174424395059200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_58 : lineSum 5 58 = 2077330680819770414045138069991749222400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_59 : lineSum 5 59 = 2361975374349948557941872233648000716800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_60 : lineSum 5 60 = 2653960904458594996004465390284367462400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_61 : lineSum 5 61 = 2955377089728596359555023863109014323200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_62 : lineSum 5 62 = 3266294412793476298639451476938581606400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_63 : lineSum 5 63 = 3587804600446720401351167445860966400000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_64 : lineSum 5 64 = 3913011557266090461609484423636636262400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_65 : lineSum 5 65 = 4231354071492226032215328875698827264000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_66 : lineSum 5 66 = 4539743210369277055838654014020903936000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_67 : lineSum 5 67 = 4834993594725647953681103582851926835200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_68 : lineSum 5 68 = 5114655438044495634677628128797747200000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_69 : lineSum 5 69 = 5374989597567728936627628198707246284800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_70 : lineSum 5 70 = 5612605155738213801709639422121814016000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_71 : lineSum 5 71 = 5824418610891712581158105219905570406400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_72 : lineSum 5 72 = 6008348416456140100322687591309014118400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_73 : lineSum 5 73 = 6161278937591782085212713966656264294400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_74 : lineSum 5 74 = 6280348697571593668947600136785589555200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_75 : lineSum 5 75 = 6364178057125410907184132162040226713600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_76 : lineSum 5 76 = 6410924505181167434515456269179637657600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_77 : lineSum 5 77 = 6418955469033201291862217701814636544000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_78 : lineSum 5 78 = 6388336704774909220989108504900745420800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_79 : lineSum 5 79 = 6318759625283362210160395738732200345600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_80 : lineSum 5 80 = 6211586861353259456292757864318348800000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_81 : lineSum 5 81 = 6071810842291782069605269901553013555200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_82 : lineSum 5 82 = 5912288354078594009646535512660780748800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_83 : lineSum 5 83 = 5749489192063059695648132707612929638400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_84 : lineSum 5 84 = 5593401339215154027789977514335390515200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_85 : lineSum 5 85 = 5451750606086182703430199947756835123200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_86 : lineSum 5 86 = 5330636613971646958815409018179348480000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_87 : lineSum 5 87 = 5191074262094137686298552293516843417600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_88 : lineSum 5 88 = 4996230139806632523954829890739293696000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_89 : lineSum 5 89 = 4750633817636627748857123055487873536000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_90 : lineSum 5 90 = 4461468095743813328260696379892993024000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_91 : lineSum 5 91 = 4133336126768763101450684973204181401600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_92 : lineSum 5 92 = 3773498689677640056131508906066338304000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_93 : lineSum 5 93 = 3389998756486773215367764042164860211200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_94 : lineSum 5 94 = 2991791735957810423450679388330546483200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_95 : lineSum 5 95 = 2588119389037553662905944369274605260800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_96 : lineSum 5 96 = 2187858397889618912221011666950586163200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_97 : lineSum 5 97 = 1800436368774060080052845016889663488000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_98 : lineSum 5 98 = 1435039298671756969848028801187953152000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_99 : lineSum 5 99 = 1100295997967080240153701379737702912000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_100 : lineSum 5 100 = 803922187500476386145596879514820403200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_101 : lineSum 5 101 = 553023248761720824717433647780957081600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_102 : lineSum 5 102 = 355587141961553263184589345604299571200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_103 : lineSum 5 103 = 216546233750925831938897143414082150400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_104 : lineSum 5 104 = 125865513567917157309760840681557504000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_105 : lineSum 5 105 = 74555351038411146820506507672867840000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_106 : lineSum 5 106 = 75524819079617635349106296924049100800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_107 : lineSum 5 107 = 103352067073605427192384432861249843200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_108 : lineSum 5 108 = 128142806816441534893786535320876953600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_109 : lineSum 5 109 = 136202433006765745064230485333484032000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row5_110 : lineSum 5 110 = 110164568534646326279273412778604544000 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_5 : columnSum 5 = 251805570673128382904954807737980794880000 := by
  simp only [columnSum, addRange, row5_0, row5_1, row5_2, row5_3, row5_4, row5_5, row5_6, row5_7, row5_8, row5_9, row5_10, row5_11, row5_12, row5_13, row5_14, row5_15, row5_16, row5_17, row5_18, row5_19, row5_20, row5_21, row5_22, row5_23, row5_24, row5_25, row5_26, row5_27, row5_28, row5_29, row5_30, row5_31, row5_32, row5_33, row5_34, row5_35, row5_36, row5_37, row5_38, row5_39, row5_40, row5_41, row5_42, row5_43, row5_44, row5_45, row5_46, row5_47, row5_48, row5_49, row5_50, row5_51, row5_52, row5_53, row5_54, row5_55, row5_56, row5_57, row5_58, row5_59, row5_60, row5_61, row5_62, row5_63, row5_64, row5_65, row5_66, row5_67, row5_68, row5_69, row5_70, row5_71, row5_72, row5_73, row5_74, row5_75, row5_76, row5_77, row5_78, row5_79, row5_80, row5_81, row5_82, row5_83, row5_84, row5_85, row5_86, row5_87, row5_88, row5_89, row5_90, row5_91, row5_92, row5_93, row5_94, row5_95, row5_96, row5_97, row5_98, row5_99, row5_100, row5_101, row5_102, row5_103, row5_104, row5_105, row5_106, row5_107, row5_108, row5_109, row5_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row6_0 : lineSum 6 0 = 6963505713442869914093936686540864911360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_1 : lineSum 6 1 = 5806063426630464665497628443998277908480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_2 : lineSum 6 2 = 5136743820637567964059718716980783544320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_3 : lineSum 6 3 = 4791262464229702409840584545473477928960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_4 : lineSum 6 4 = 4441753155800474702159840639837111808000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_5 : lineSum 6 5 = 4062344047025683880376437271220570337280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_6 : lineSum 6 6 = 3658886453561062356910771381280168294400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_7 : lineSum 6 7 = 3237383313373202781214803431146746439680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_8 : lineSum 6 8 = 2805882398389592355639299840682358579200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_9 : lineSum 6 9 = 2370192631376035636066393211871113717760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_10 : lineSum 6 10 = 1929743451379106433922648479680051712000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_11 : lineSum 6 11 = 1490511887589989093460242327749474560000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_12 : lineSum 6 12 = 1057537376865227050584087165958591856640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_13 : lineSum 6 13 = 651656584773086423102785047738486804480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_14 : lineSum 6 14 = 308739113261834876047583611648642068480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_15 : lineSum 6 15 = 92087060989750449044653240790393733120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_16 : lineSum 6 16 = 18683353497222441225524201984316149760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_17 : lineSum 6 17 = 10676732258366290585653338054058762240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_18 : lineSum 6 18 = 1036969415974817451027357475797872640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_19 : lineSum 6 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_20 : lineSum 6 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_21 : lineSum 6 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_22 : lineSum 6 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_23 : lineSum 6 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_24 : lineSum 6 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_25 : lineSum 6 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_26 : lineSum 6 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_27 : lineSum 6 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_28 : lineSum 6 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_29 : lineSum 6 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_30 : lineSum 6 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_31 : lineSum 6 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_32 : lineSum 6 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_33 : lineSum 6 33 = 3363590043590413802635413468607703040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_34 : lineSum 6 34 = 34211099909574669620657030684544460800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_35 : lineSum 6 35 = 64004566396429987753489311133913241600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_36 : lineSum 6 36 = 86295088792291868019863071507340052480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_37 : lineSum 6 37 = 100502906258677994004732681118497085440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_38 : lineSum 6 38 = 106383272401632165207686414767103477760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_39 : lineSum 6 39 = 104933257240014540996912445069130803200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_40 : lineSum 6 40 = 96712430523568232906096681260885217280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_41 : lineSum 6 41 = 83146179950605561670374682934683320320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_42 : lineSum 6 42 = 71660261066790548118765853004475893760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_43 : lineSum 6 43 = 70660937195069131914404816049746872320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_44 : lineSum 6 44 = 79920770432432009215400885524883005440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_45 : lineSum 6 45 = 101329442972597616624872250408928972800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_46 : lineSum 6 46 = 138402909983491346315080400347055646720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_47 : lineSum 6 47 = 194463418681368576166893417566236661760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_48 : lineSum 6 48 = 265094702658903829818536812027857254400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_49 : lineSum 6 49 = 349159611664911482273287466696128665600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_50 : lineSum 6 50 = 448696223130642944168197167688367585280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_51 : lineSum 6 51 = 565130694763171423705999088775583825920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_52 : lineSum 6 52 = 700567691413938537618672630245569751040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_53 : lineSum 6 53 = 857369018107431965772456557856996648960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_54 : lineSum 6 54 = 1040461035040133082706134138552904089600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_55 : lineSum 6 55 = 1259645425058544568620509674168752199680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_56 : lineSum 6 56 = 1526361504749151935772157983964707194880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_57 : lineSum 6 57 = 1798253387112289848299211504567173713920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_58 : lineSum 6 58 = 2075877123053102081919206306590325852160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_59 : lineSum 6 59 = 2360675953340871620981663015677354475520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_60 : lineSum 6 60 = 2652981997914657102853323768036304650240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_61 : lineSum 6 61 = 2953616890810406838015873706759901675520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_62 : lineSum 6 62 = 3263556017925746556244923077479014727680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_63 : lineSum 6 63 = 3583846644684213510172576389207111598080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_64 : lineSum 6 64 = 3905333426951112068688096511130800097280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_65 : lineSum 6 65 = 4219853075103047466967590867351642777600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_66 : lineSum 6 66 = 4524380734939667728223206603295273472000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_67 : lineSum 6 67 = 4815798986743058530550658880335630090240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_68 : lineSum 6 68 = 5091331236741072644110771696350191861760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_69 : lineSum 6 69 = 5348082155692413836911243209797244487680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_70 : lineSum 6 70 = 5582353479809885741278840066649671219200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_71 : lineSum 6 71 = 5791132072204651075572719296731993231360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_72 : lineSum 6 72 = 5971926087261770382297390813348581498880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_73 : lineSum 6 73 = 6122621870938521936330256358815814922240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_74 : lineSum 6 74 = 6239952216157472411797916355603767961600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_75 : lineSum 6 75 = 6322108750197099710754588000173465610240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_76 : lineSum 6 76 = 6368244905378355066640254062246446909440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_77 : lineSum 6 77 = 6375959630059407637969380608563924869120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_78 : lineSum 6 78 = 6345873063089066645190381257355953111040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_79 : lineSum 6 79 = 6277193599229766298589180738429731184640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_80 : lineSum 6 80 = 6171439594896089243908077802075646054400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_81 : lineSum 6 81 = 6033171442255989879031984581615187200000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_82 : lineSum 6 82 = 5874278765764012218319898751539917178880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_83 : lineSum 6 83 = 5711607698127994138854447160118669537280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_84 : lineSum 6 84 = 5555038448557817798379609157144216565760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_85 : lineSum 6 85 = 5411467687986079952440092698205227888640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_86 : lineSum 6 86 = 5288760596935129756469119480451347200000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_87 : lineSum 6 87 = 5155067977456254387612765577719190732800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_88 : lineSum 6 88 = 4966644681221714260023793453378601195520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_89 : lineSum 6 89 = 4727786659183395666270148785240409620480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_90 : lineSum 6 90 = 4445237253139943712104862807702915686400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_91 : lineSum 6 91 = 4124138743047880872626775364966426583040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_92 : lineSum 6 92 = 3771235694259765599430553745628245299200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_93 : lineSum 6 93 = 3394380912156394127878931656676617973760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_94 : lineSum 6 94 = 3002069447707318158925827216910783180800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_95 : lineSum 6 95 = 2603274465389220913094108036944952832000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_96 : lineSum 6 96 = 2207528076376293116392765193210873856000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_97 : lineSum 6 97 = 1823693211946935622539306842710962862080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_98 : lineSum 6 98 = 1460757469156798648844777629978459238400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_99 : lineSum 6 99 = 1127356878394062051708753841636434862080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_100 : lineSum 6 100 = 831575170086670133737189293694015180800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_101 : lineSum 6 101 = 579520680619195591207679543609848688640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_102 : lineSum 6 102 = 376925211898896031669784941928074506240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_103 : lineSum 6 103 = 233482093565739829928611578715130357760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_104 : lineSum 6 104 = 139796442890969917152845772935614586880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_105 : lineSum 6 105 = 84416097117147222609671970345138892800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_106 : lineSum 6 106 = 76837095270681096205639704994235965440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_107 : lineSum 6 107 = 100976662853768256583407817937034332160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_108 : lineSum 6 108 = 123099475840987666885331733584959979520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_109 : lineSum 6 109 = 129455600163309290562627695884439777280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row6_110 : lineSum 6 110 = 104592252951590617528102356911345203200 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_6 : columnSum 6 = 250809731785487881493364181103826429634560 := by
  simp only [columnSum, addRange, row6_0, row6_1, row6_2, row6_3, row6_4, row6_5, row6_6, row6_7, row6_8, row6_9, row6_10, row6_11, row6_12, row6_13, row6_14, row6_15, row6_16, row6_17, row6_18, row6_19, row6_20, row6_21, row6_22, row6_23, row6_24, row6_25, row6_26, row6_27, row6_28, row6_29, row6_30, row6_31, row6_32, row6_33, row6_34, row6_35, row6_36, row6_37, row6_38, row6_39, row6_40, row6_41, row6_42, row6_43, row6_44, row6_45, row6_46, row6_47, row6_48, row6_49, row6_50, row6_51, row6_52, row6_53, row6_54, row6_55, row6_56, row6_57, row6_58, row6_59, row6_60, row6_61, row6_62, row6_63, row6_64, row6_65, row6_66, row6_67, row6_68, row6_69, row6_70, row6_71, row6_72, row6_73, row6_74, row6_75, row6_76, row6_77, row6_78, row6_79, row6_80, row6_81, row6_82, row6_83, row6_84, row6_85, row6_86, row6_87, row6_88, row6_89, row6_90, row6_91, row6_92, row6_93, row6_94, row6_95, row6_96, row6_97, row6_98, row6_99, row6_100, row6_101, row6_102, row6_103, row6_104, row6_105, row6_106, row6_107, row6_108, row6_109, row6_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row7_0 : lineSum 7 0 = 6759258227092905912547183692069106579200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_1 : lineSum 7 1 = 5669900292814700296732837763607526184640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_2 : lineSum 7 2 = 5097402011659858467985408820727377975040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_3 : lineSum 7 3 = 4767247952885813241390937467709196943360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_4 : lineSum 7 4 = 4419856060146580502597622518548849968000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_5 : lineSum 7 5 = 4043064380772344967527519617879546854720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_6 : lineSum 7 6 = 3642686619719486662063678389829757533440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_7 : lineSum 7 7 = 3225133523388084782006221019425685949120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_8 : lineSum 7 8 = 2799183216998754720665131926794683132800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_9 : lineSum 7 9 = 2365451158092939925115935824267163401600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_10 : lineSum 7 10 = 1927248802050910841399038619223651744000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_11 : lineSum 7 11 = 1490512900173016523006779211651816808000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_12 : lineSum 7 12 = 1060318739817078138549989798877597185280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_13 : lineSum 7 13 = 655926692736065287113701847486549072000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_14 : lineSum 7 14 = 309466908130020748016572211228707144320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_15 : lineSum 7 15 = 92180891741872015680539814786323148480 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_16 : lineSum 7 16 = 21886506313991604777984340568503754880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_17 : lineSum 7 17 = 15071218057363866735029989582455099840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_18 : lineSum 7 18 = 6419860267839891515918797816375361280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_19 : lineSum 7 19 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_20 : lineSum 7 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_21 : lineSum 7 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_22 : lineSum 7 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_23 : lineSum 7 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_24 : lineSum 7 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_25 : lineSum 7 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_26 : lineSum 7 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_27 : lineSum 7 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_28 : lineSum 7 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_29 : lineSum 7 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_30 : lineSum 7 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_31 : lineSum 7 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_32 : lineSum 7 32 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_33 : lineSum 7 33 = 18669660516000164660272199156035857600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_34 : lineSum 7 34 = 52154675363721139522753398527660595840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_35 : lineSum 7 35 = 79501272070561589130834334032958815360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_36 : lineSum 7 36 = 99290953501030895803160069806407480960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_37 : lineSum 7 37 = 111041655756782207562936231636561943680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_38 : lineSum 7 38 = 115001598966180853312774802463374223360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_39 : lineSum 7 39 = 111527641693986454031150864123734204800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_40 : lineSum 7 40 = 101746208148894933628167651785563163520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_41 : lineSum 7 41 = 87029273101151865728015834758580908800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_42 : lineSum 7 42 = 76990204165029337481242085248782816000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_43 : lineSum 7 43 = 76896703027297531916530236751652187840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_44 : lineSum 7 44 = 86118060838566257567189349777072869760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_45 : lineSum 7 45 = 107927809124296788703965271751808854400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_46 : lineSum 7 46 = 145059211872030245320488483947904860160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_47 : lineSum 7 47 = 201097720184448017540216501193908306880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_48 : lineSum 7 48 = 272379943553888828663644782014593263360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_49 : lineSum 7 49 = 357151213749779662885130724747336650880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_50 : lineSum 7 50 = 456834258301221382699049563427339934720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_51 : lineSum 7 51 = 573234383968091857912095229200094172160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_52 : lineSum 7 52 = 708411629646428937784744102172991809280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_53 : lineSum 7 53 = 864671203792635484094105025899282106240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_54 : lineSum 7 54 = 1046532341545818330818508040892904606720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_55 : lineSum 7 55 = 1262026371382333887700627278335785215360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_56 : lineSum 7 56 = 1526253892530185618924381334497486707200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_57 : lineSum 7 57 = 1798148112877515779221250090722916574720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_58 : lineSum 7 58 = 2075890638121284166861890212348051013120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_59 : lineSum 7 59 = 2360172039816006269226604714108254773760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_60 : lineSum 7 60 = 2651770756630314265088468499746415413760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_61 : lineSum 7 61 = 2951547147500079468197620885336714483200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_62 : lineSum 7 62 = 3260437136590980724041205648434449640960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_63 : lineSum 7 63 = 3579445476258859242738366908839085191680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_64 : lineSum 7 64 = 3897259400358228822966209568224058071040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_65 : lineSum 7 65 = 4208018363254908908552260185335230867200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_66 : lineSum 7 66 = 4508758664465095840162371853463412393600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_67 : lineSum 7 67 = 4796427849041033116960853588008849303680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_68 : lineSum 7 68 = 5067930856341933509870944711993660502400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_69 : lineSum 7 69 = 5321173676283822994359744731316467253120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_70 : lineSum 7 70 = 5552196264247004356621919213799978364800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_71 : lineSum 7 71 = 5758032771826981609350765108208425816960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_72 : lineSum 7 72 = 5935898557569481483534923482274191091840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_73 : lineSum 7 73 = 6084324199905464648931729846415561558080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_74 : lineSum 7 74 = 6199987186854903653460244886623795984320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_75 : lineSum 7 75 = 6280762378343647470151665788169052271040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_76 : lineSum 7 76 = 6326111476943158409723681644166536559040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_77 : lineSum 7 77 = 6333863502896278230795344223709448629440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_78 : lineSum 7 78 = 6304013304853488605060470279792826140800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_79 : lineSum 7 79 = 6236239014114647117457301505411954158080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_80 : lineSum 7 80 = 6132046085954874436024624192295793566400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_81 : lineSum 7 81 = 5995110830911381490725721878132042091520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_82 : lineSum 7 82 = 5837043313428727520818149346368668638080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_83 : lineSum 7 83 = 5674225978004555489097386682607761469440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_84 : lineSum 7 84 = 5517262191981813618302192813751381116160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_85 : lineSum 7 85 = 5372371653621562167975899545314726907200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_86 : lineSum 7 86 = 5247407597718861666064510695445205520000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_87 : lineSum 7 87 = 5119477463352164834801926222722270789120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_88 : lineSum 7 88 = 4937355564043311477684931632698938011840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_89 : lineSum 7 89 = 4705202914669765893882898647322175816640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_90 : lineSum 7 90 = 4429049840142912122562319141042043385600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_91 : lineSum 7 91 = 4114856669340366096637776120602153043840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_92 : lineSum 7 92 = 3768763820821837025012216727639435593280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_93 : lineSum 7 93 = 3398438302203003438493092966254905659840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_94 : lineSum 7 94 = 3012186502005245597040127399671433136640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_95 : lineSum 7 95 = 2618795799236637569252554702657515964800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_96 : lineSum 7 96 = 2227343085580369801255227332389058207040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_97 : lineSum 7 97 = 1846968476592135318215387769749286498240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_98 : lineSum 7 98 = 1486612608105014598715146379378859592960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_99 : lineSum 7 99 = 1154716051853625055861370789766147672960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_100 : lineSum 7 100 = 858879540779833813817754720869568782400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_101 : lineSum 7 101 = 605483870191239948876256302747757679040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_102 : lineSum 7 102 = 399268536531987434729843050997195980800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_103 : lineSum 7 103 = 250615405029487670123526390388332594240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_104 : lineSum 7 104 = 153371199941676392787786969507661156800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_105 : lineSum 7 105 = 94086938862392092210098985898026627200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_106 : lineSum 7 106 = 78324376524039405381087816196778043840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_107 : lineSum 7 107 = 98716771975027220042541022168605535680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_108 : lineSum 7 108 = 118219854185398888657683556924766923200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_109 : lineSum 7 109 = 122902509171284449398507727332704859840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row7_110 : lineSum 7 110 = 99163139322208428060283209269359209600 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_7 : columnSum 7 = 249868439516837850324664683382790591525760 := by
  simp only [columnSum, addRange, row7_0, row7_1, row7_2, row7_3, row7_4, row7_5, row7_6, row7_7, row7_8, row7_9, row7_10, row7_11, row7_12, row7_13, row7_14, row7_15, row7_16, row7_17, row7_18, row7_19, row7_20, row7_21, row7_22, row7_23, row7_24, row7_25, row7_26, row7_27, row7_28, row7_29, row7_30, row7_31, row7_32, row7_33, row7_34, row7_35, row7_36, row7_37, row7_38, row7_39, row7_40, row7_41, row7_42, row7_43, row7_44, row7_45, row7_46, row7_47, row7_48, row7_49, row7_50, row7_51, row7_52, row7_53, row7_54, row7_55, row7_56, row7_57, row7_58, row7_59, row7_60, row7_61, row7_62, row7_63, row7_64, row7_65, row7_66, row7_67, row7_68, row7_69, row7_70, row7_71, row7_72, row7_73, row7_74, row7_75, row7_76, row7_77, row7_78, row7_79, row7_80, row7_81, row7_82, row7_83, row7_84, row7_85, row7_86, row7_87, row7_88, row7_89, row7_90, row7_91, row7_92, row7_93, row7_94, row7_95, row7_96, row7_97, row7_98, row7_99, row7_100, row7_101, row7_102, row7_103, row7_104, row7_105, row7_106, row7_107, row7_108, row7_109, row7_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row8_0 : lineSum 8 0 = 6532059620352340692282437944745946664320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_1 : lineSum 8 1 = 5530039556644877504017929646649776914240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_2 : lineSum 8 2 = 5059142292452441275908852680152357387200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_3 : lineSum 8 3 = 4742515096448572694390127071021098816320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_4 : lineSum 8 4 = 4397557108131916808730386540020264440000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_5 : lineSum 8 5 = 4023648511916806716856381844875503178560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_6 : lineSum 8 6 = 3626673052653597778236820049099113897920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_7 : lineSum 8 7 = 3214057758172597918108357913755065355200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_8 : lineSum 8 8 = 2792107044598161137570860594246546276800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_9 : lineSum 8 9 = 2360287208835056099284448709180149697600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_10 : lineSum 8 10 = 1924367776074306401316833220441543576000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_11 : lineSum 8 11 = 1490117836818471076177718845236869448000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_12 : lineSum 8 12 = 1062722898141712544132162370710988940800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_13 : lineSum 8 13 = 660833882461947534882735742863584235840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_14 : lineSum 8 14 = 311650610584706837111753630410898854080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_15 : lineSum 8 15 = 93128589357999213477067279435637449920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_16 : lineSum 8 16 = 27026804101195742618896397144117645760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_17 : lineSum 8 17 = 20336976098052592643921003288525449920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_18 : lineSum 8 18 = 12647491562064719099329717452284756160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_19 : lineSum 8 19 = 4151919073505498786004623614810992960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_20 : lineSum 8 20 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_21 : lineSum 8 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_22 : lineSum 8 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_23 : lineSum 8 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_24 : lineSum 8 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_25 : lineSum 8 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_26 : lineSum 8 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_27 : lineSum 8 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_28 : lineSum 8 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_29 : lineSum 8 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_30 : lineSum 8 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_31 : lineSum 8 31 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_32 : lineSum 8 32 = 11834059664919002701788973646607107520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_33 : lineSum 8 33 = 45762045183029723440377169707365528640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_34 : lineSum 8 34 = 76840084348116648463323328170672815040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_35 : lineSum 8 35 = 101119759466064166780599348361105467840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_36 : lineSum 8 36 = 117898352263229018645737641394104891840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_37 : lineSum 8 37 = 126759493261291101637033962506641769280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_38 : lineSum 8 38 = 128123320955739894206614295786541519360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_39 : lineSum 8 39 = 122402774028954621793233943471471312320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_40 : lineSum 8 40 = 110657900183650595387098793001997963200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_41 : lineSum 8 41 = 94358849705687687211494466750276992640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_42 : lineSum 8 42 = 85615412130918837901663598410122669120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_43 : lineSum 8 43 = 85425780580899144344246060049391128000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_44 : lineSum 8 44 = 94731526936296040578042003436527235200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_45 : lineSum 8 45 = 116270919700890526394261560050520731840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_46 : lineSum 8 46 = 152773039375105589071006108484586124800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_47 : lineSum 8 47 = 208807689176073155914894471053283096320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_48 : lineSum 8 48 = 280564569446522726371169765905254544320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_49 : lineSum 8 49 = 365570055970964352550115247876573916800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_50 : lineSum 8 50 = 465351989936056148955607854956715309120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_51 : lineSum 8 51 = 581673035371701215028293642285325296640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_52 : lineSum 8 52 = 716649156685501352953543520434270313280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_53 : lineSum 8 53 = 872595748431750463850897509804717409280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_54 : lineSum 8 54 = 1053586582065699170627095184706907760640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_55 : lineSum 8 55 = 1266281448250721859236215854667096205760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_56 : lineSum 8 56 = 1527467783052652249462228075194824094720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_57 : lineSum 8 57 = 1798818721763810339377080635513481861120 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_58 : lineSum 8 58 = 2075966498057581803986626448794746562560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_59 : lineSum 8 59 = 2359572762464736032995823577258115983360 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_60 : lineSum 8 60 = 2650384082704445896815886687006703293440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_61 : lineSum 8 61 = 2949226006878166362058089133527636910080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_62 : lineSum 8 62 = 3256996723940296575696831857503127377920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_63 : lineSum 8 63 = 3574660348086591792281778257337698365440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_64 : lineSum 8 64 = 3888840951391378806565052211684398240640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_65 : lineSum 8 65 = 4195893632056758684973425256410407112000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_66 : lineSum 8 66 = 4492913013836581119085855104866013297600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_67 : lineSum 8 67 = 4776908705051792699964063471556493318400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_68 : lineSum 8 68 = 5044850117217196827423135446349474514560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_69 : lineSum 8 69 = 5294278842314118715427189327861726473920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_70 : lineSum 8 70 = 5522141619304368511005134849891248934400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_71 : lineSum 8 71 = 5725122759800570047011071459779775335680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_72 : lineSum 8 72 = 5900499017623595114251651601890201546560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_73 : lineSum 8 73 = 6046377417688312183567020645249331603200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_74 : lineSum 8 74 = 6160440800889837519459046415023888514880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_75 : lineSum 8 75 = 6240136129477650270595151447218053649920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_76 : lineSum 8 76 = 6284504613496559726209883014713065322240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_77 : lineSum 8 77 = 6292324612692408713244111316313643121920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_78 : lineSum 8 78 = 6262733843406955811117305296307252160640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_79 : lineSum 8 79 = 6195871250019861397235068486005927437760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_80 : lineSum 8 80 = 6093229142497394553707919405011439168000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_81 : lineSum 8 81 = 5957907623534072319746172346946543302080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_82 : lineSum 8 82 = 5800646184720192713039051900201665570560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_83 : lineSum 8 83 = 5637862004944040666688856246944754268160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_84 : lineSum 8 84 = 5479941275853676415907796664743316302080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_85 : lineSum 8 85 = 5335097202082159929030541205689039137600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_86 : lineSum 8 86 = 5208501939846901261198354174637268383040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_87 : lineSum 8 87 = 5084284321021499156147515830796434007680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_88 : lineSum 8 88 = 4908347487606586502114221883536331104320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_89 : lineSum 8 89 = 4682775503764761352746904391054635085760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_90 : lineSum 8 90 = 4412897874867516398417091225554191440000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_91 : lineSum 8 91 = 4105485384188122546534085912433241502400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_92 : lineSum 8 92 = 3766081925937629711183367449460250843200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_93 : lineSum 8 93 = 3402172957300389569553832044565494128640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_94 : lineSum 8 94 = 3021880380238472288426566750821780895680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_95 : lineSum 8 95 = 2633809737575359670500611239407880601600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_96 : lineSum 8 96 = 2246865117681425294664244318348120504320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_97 : lineSum 8 97 = 1870030050475581942892001896045852532160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_98 : lineSum 8 98 = 1512112789131041994006660869935800334080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_99 : lineSum 8 99 = 1181454500777711255387563670496367744320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_100 : lineSum 8 100 = 885599036225625216391239036167209713600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_101 : lineSum 8 101 = 630923113889343260336624162189131117440 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_102 : lineSum 8 102 = 422225937268645283954639782802082515520 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_103 : lineSum 8 103 = 268585810214473454666400738711191275200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_104 : lineSum 8 104 = 166601199806216751802693083638986298880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_105 : lineSum 8 105 = 103575194976514101383664804242198620800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_106 : lineSum 8 106 = 79863131030480381855561444949163824000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_107 : lineSum 8 107 = 96572376746102860434995860639701158400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_108 : lineSum 8 108 = 113503417521711570840478919622626393280 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_109 : lineSum 8 109 = 116542372922780559068112155032849729920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row8_110 : lineSum 8 110 = 93876452588844166371517538578742515200 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_8 : columnSum 8 = 249002907328051614178485177105724686137280 := by
  simp only [columnSum, addRange, row8_0, row8_1, row8_2, row8_3, row8_4, row8_5, row8_6, row8_7, row8_8, row8_9, row8_10, row8_11, row8_12, row8_13, row8_14, row8_15, row8_16, row8_17, row8_18, row8_19, row8_20, row8_21, row8_22, row8_23, row8_24, row8_25, row8_26, row8_27, row8_28, row8_29, row8_30, row8_31, row8_32, row8_33, row8_34, row8_35, row8_36, row8_37, row8_38, row8_39, row8_40, row8_41, row8_42, row8_43, row8_44, row8_45, row8_46, row8_47, row8_48, row8_49, row8_50, row8_51, row8_52, row8_53, row8_54, row8_55, row8_56, row8_57, row8_58, row8_59, row8_60, row8_61, row8_62, row8_63, row8_64, row8_65, row8_66, row8_67, row8_68, row8_69, row8_70, row8_71, row8_72, row8_73, row8_74, row8_75, row8_76, row8_77, row8_78, row8_79, row8_80, row8_81, row8_82, row8_83, row8_84, row8_85, row8_86, row8_87, row8_88, row8_89, row8_90, row8_91, row8_92, row8_93, row8_94, row8_95, row8_96, row8_97, row8_98, row8_99, row8_100, row8_101, row8_102, row8_103, row8_104, row8_105, row8_106, row8_107, row8_108, row8_109, row8_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row9_0 : lineSum 9 0 = 6301798794799861271951730131015964294780 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_1 : lineSum 9 1 = 5398974105173565402288976767022667070420 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_2 : lineSum 9 2 = 5025936106111112586107255815934690216880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_3 : lineSum 9 3 = 4717398844706844765352338045290636381970 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_4 : lineSum 9 4 = 4374832549327854466773135580860320300160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_5 : lineSum 9 5 = 4004072188351804541225837341020914688870 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_6 : lineSum 9 6 = 3611395767133150143479076833932854534300 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_7 : lineSum 9 7 = 3205085021480674562850515892904474716450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_8 : lineSum 9 8 = 2784644839510650388771366335237706998600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_9 : lineSum 9 9 = 2354691703185105446950381155927728497680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_10 : lineSum 9 10 = 1921092414486008742767182628054990074500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_11 : lineSum 9 11 = 1489319323818266407306005007357620179250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_12 : lineSum 9 12 = 1064743623229338908507573064735860419200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_13 : lineSum 9 13 = 666358899326100423896087937335602303980 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_14 : lineSum 9 14 = 316214067635945252425160778972940326180 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_15 : lineSum 9 15 = 98494345809209539517016341347627222080 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_16 : lineSum 9 16 = 36969814437615970104450647486834788140 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_17 : lineSum 9 17 = 31618627632026954904106860990201473760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_18 : lineSum 9 18 = 21688200860863343822770293416645831700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_19 : lineSum 9 19 = 11949660447704182061545347843920198370 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_20 : lineSum 9 20 = 4124412183506258990510354756618917200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_21 : lineSum 9 21 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_22 : lineSum 9 22 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_23 : lineSum 9 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_24 : lineSum 9 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_25 : lineSum 9 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_26 : lineSum 9 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_27 : lineSum 9 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_28 : lineSum 9 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_29 : lineSum 9 29 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_30 : lineSum 9 30 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_31 : lineSum 9 31 = 13299629596685315855313843577183737840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_32 : lineSum 9 32 = 48213569059329023281385583528030116940 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_33 : lineSum 9 33 = 81627277905385023770826561705723321330 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_34 : lineSum 9 34 = 109243258975051452909727477173978806160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_35 : lineSum 9 35 = 129834614486753078733106884819688746150 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_36 : lineSum 9 36 = 142839865346439563368918859681636312700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_37 : lineSum 9 37 = 148391813954255805339652533131536711320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_38 : lineSum 9 38 = 146499584151786857675382632517725990940 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_39 : lineSum 9 39 = 137884616358192192849365012075770154040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_40 : lineSum 9 40 = 123549106614278235180271431000807356100 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_41 : lineSum 9 41 = 106478535404540024220287175064983904680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_42 : lineSum 9 42 = 97943256684584432790756416921158651980 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_43 : lineSum 9 43 = 97330780448517908697503883971856083190 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_44 : lineSum 9 44 = 105987222149353046917259299520185472940 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_45 : lineSum 9 45 = 126729398936183421595168678811472972990 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_46 : lineSum 9 46 = 162654262657769125392042231560449039680 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_47 : lineSum 9 47 = 217176157649922041941939805579052645600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_48 : lineSum 9 48 = 289372986828623784173955983738359790760 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_49 : lineSum 9 49 = 374835238498099052350747835221641975210 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_50 : lineSum 9 50 = 474933609586648885950135680063943326220 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_51 : lineSum 9 51 = 591399863222467931469524108740566769290 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_52 : lineSum 9 52 = 726212477175837719364689113801485761040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_53 : lineSum 9 53 = 881594049625521614598805833314014695450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_54 : lineSum 9 54 = 1061422524778376756036339460238929592320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_55 : lineSum 9 55 = 1271651105036245183789584817504083387960 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_56 : lineSum 9 56 = 1528884509367645829118007844647860401920 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_57 : lineSum 9 57 = 1799611200032764720790285706671427990240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_58 : lineSum 9 58 = 2076082815527957953521264022055428320000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_59 : lineSum 9 59 = 2358933356880735493604650085857146135840 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_60 : lineSum 9 60 = 2648878916891179103299449510848405136000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_61 : lineSum 9 61 = 2946711759016681598128060978305965196000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_62 : lineSum 9 62 = 3254513806633213229107717581938770815900 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_63 : lineSum 9 63 = 3569550917222042755070467597626462158880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_64 : lineSum 9 64 = 3880130168097747496729000440981135098820 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_65 : lineSum 9 65 = 4183523386582535319331884719225830192200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_66 : lineSum 9 66 = 4476880784783980620736270190604465970500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_67 : lineSum 9 67 = 4757271224353138295975914588983377879640 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_68 : lineSum 9 68 = 5021725751901537837716677517739436668300 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_69 : lineSum 9 69 = 5267413731882559067312142778096884757560 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_70 : lineSum 9 70 = 5492199152083459067306036844838364442600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_71 : lineSum 9 71 = 5692405661842658786903022186559764305880 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_72 : lineSum 9 72 = 5865368869164469798323586006194480329160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_73 : lineSum 9 73 = 6008774684979643948612169761347695311110 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_74 : lineSum 9 74 = 6121301930013932526708670129853618842830 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_75 : lineSum 9 75 = 6199970176764035631979450650554498452170 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_76 : lineSum 9 76 = 6243406354921595754932790131821740567570 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_77 : lineSum 9 77 = 6251322752272738770473000717759566064250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_78 : lineSum 9 78 = 6222012625645804270234282937822618269140 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_79 : lineSum 9 79 = 6156339999998465806878849535055738685240 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_80 : lineSum 9 80 = 6054965184877226082409401167967831062250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_81 : lineSum 9 81 = 5921374741907385846399829042293477444600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_82 : lineSum 9 82 = 5765108521453345230033872792971011488940 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_83 : lineSum 9 83 = 5602506386180294231850326898879295497720 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_84 : lineSum 9 84 = 5444570478848353592620373999212816465650 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_85 : lineSum 9 85 = 5298242584790007120145284638456193640350 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_86 : lineSum 9 86 = 5170586332929629612591226466158648668460 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_87 : lineSum 9 87 = 5049470985815494518657112280254630793040 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_88 : lineSum 9 88 = 4879605827269892612988861957880238441970 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_89 : lineSum 9 89 = 4660493064983364158852985509279599674990 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_90 : lineSum 9 90 = 4396984437959459553016941332591859386400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_91 : lineSum 9 91 = 4096020579865617965532846018522161557320 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_92 : lineSum 9 92 = 3763188965738362870042037042538468611070 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_93 : lineSum 9 93 = 3405586911036270784541378501346851509710 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_94 : lineSum 9 94 = 3031155896423406818024994628855334845500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_95 : lineSum 9 95 = 2648323479597537032396369831952109179000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_96 : lineSum 9 96 = 2265824418107424270029773588788023873070 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_97 : lineSum 9 97 = 1892488574312011640569011468877494454230 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_98 : lineSum 9 98 = 1536993997145165112680151372176727583140 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_99 : lineSum 9 99 = 1207583695787812936116847445345750687160 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_100 : lineSum 9 100 = 911744757837653855876436083427117557550 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_101 : lineSum 9 101 = 655848619677581376681864705102807693870 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_102 : lineSum 9 102 = 444751470050060795778490340445207840540 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_103 : lineSum 9 103 = 286166043614256993366736378016863424610 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_104 : lineSum 9 104 = 179497661302115068576020698095052399010 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_105 : lineSum 9 105 = 112888116690381447878499995376705514500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_106 : lineSum 9 106 = 82579286703354384923751861382549551750 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_107 : lineSum 9 107 = 94543500530229335076344159029021225290 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_108 : lineSum 9 108 = 108949684783216182488840850000963797970 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_109 : lineSum 9 109 = 110374444731259990777883195493726981030 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row9_110 : lineSum 9 110 = 88731433426955932796134746292730832600 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_9 : columnSum 9 = 248298872736013708074819995767113038432340 := by
  simp only [columnSum, addRange, row9_0, row9_1, row9_2, row9_3, row9_4, row9_5, row9_6, row9_7, row9_8, row9_9, row9_10, row9_11, row9_12, row9_13, row9_14, row9_15, row9_16, row9_17, row9_18, row9_19, row9_20, row9_21, row9_22, row9_23, row9_24, row9_25, row9_26, row9_27, row9_28, row9_29, row9_30, row9_31, row9_32, row9_33, row9_34, row9_35, row9_36, row9_37, row9_38, row9_39, row9_40, row9_41, row9_42, row9_43, row9_44, row9_45, row9_46, row9_47, row9_48, row9_49, row9_50, row9_51, row9_52, row9_53, row9_54, row9_55, row9_56, row9_57, row9_58, row9_59, row9_60, row9_61, row9_62, row9_63, row9_64, row9_65, row9_66, row9_67, row9_68, row9_69, row9_70, row9_71, row9_72, row9_73, row9_74, row9_75, row9_76, row9_77, row9_78, row9_79, row9_80, row9_81, row9_82, row9_83, row9_84, row9_85, row9_86, row9_87, row9_88, row9_89, row9_90, row9_91, row9_92, row9_93, row9_94, row9_95, row9_96, row9_97, row9_98, row9_99, row9_100, row9_101, row9_102, row9_103, row9_104, row9_105, row9_106, row9_107, row9_108, row9_109, row9_110, Int.reduceAdd]

set_option maxRecDepth 20000 in
theorem row10_0 : lineSum 10 0 = 6064368835712331599711150895291661150950 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_1 : lineSum 10 1 = 5291696019922606719786640002465617548650 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_2 : lineSum 10 2 = 4998479571443125151561100215558717097300 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_3 : lineSum 10 3 = 4692104000578375945192501686911177054100 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_4 : lineSum 10 4 = 4352935604911233047365753425045353516775 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_5 : lineSum 10 5 = 3985727617107567467827098572147001755175 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_6 : lineSum 10 6 = 3599140091787913718917026505549162827000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_7 : lineSum 10 7 = 3195713362751721974862613149003583318125 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_8 : lineSum 10 8 = 2776787435825680394076222239397959580000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_9 : lineSum 10 9 = 2348727826737820088337664245648934370625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_10 : lineSum 10 10 = 1917414636640586532138036432556526208750 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_11 : lineSum 10 11 = 1488109865269203910968020034905612863125 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_12 : lineSum 10 12 = 1066374574452908368993453100183996569200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_13 : lineSum 10 13 = 672482238614698417077059383652240855850 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_14 : lineSum 10 14 = 321475760825410564694778345446125078875 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_15 : lineSum 10 15 = 106807256307565040901787274366712040725 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_16 : lineSum 10 16 = 48631415803650284328199244423544870825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_17 : lineSum 10 17 = 45330269776480534614067475939340071325 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_18 : lineSum 10 18 = 37083049566211544461582803225227652825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_19 : lineSum 10 19 = 26251940810481932596770153667518794325 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_20 : lineSum 10 20 = 14657120566984671031994530739270862825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_21 : lineSum 10 21 = 6377168245341126810469019159596315500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_22 : lineSum 10 22 = 444153767046701660542229229699410250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_23 : lineSum 10 23 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_24 : lineSum 10 24 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_25 : lineSum 10 25 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_26 : lineSum 10 26 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_27 : lineSum 10 27 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_28 : lineSum 10 28 = 0 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_29 : lineSum 10 29 = 50422245390560452154914709800943625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_30 : lineSum 10 30 = 25559717196251789753859810309562230825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_31 : lineSum 10 31 = 63132543978164141661301275821802276000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_32 : lineSum 10 32 = 97568117666962911062725780988486977950 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_33 : lineSum 10 33 = 127081108457486562156098009787494228700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_34 : lineSum 10 34 = 150274321100090817769953494941560372450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_35 : lineSum 10 35 = 166397034844867434607907168078201888700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_36 : lineSum 10 36 = 175258595856505637540229296333445288000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_37 : lineSum 10 37 = 176576788524759740252619588873329920875 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_38 : lineSum 10 38 = 170943053047709156517865323771429913125 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_39 : lineSum 10 39 = 158828483628637763269241836423325969325 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_40 : lineSum 10 40 = 141223466367337482812517254383353581700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_41 : lineSum 10 41 = 124203957669023090458373017330407337575 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_42 : lineSum 10 42 = 115053409068706400130581567587675452225 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_43 : lineSum 10 43 = 113360049465972775125577048442363259825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_44 : lineSum 10 44 = 120790160915754674718433546571858881950 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_45 : lineSum 10 45 = 140001617765993038382007737140878834975 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_46 : lineSum 10 46 = 174215844642235741673642122896725972625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_47 : lineSum 10 47 = 227045180625959690548210177990663194000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_48 : lineSum 10 48 = 299521468809504499525037005559881336200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_49 : lineSum 10 49 = 385185203137581499891970332405680994650 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_50 : lineSum 10 50 = 485344823498111294857779147246486263850 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_51 : lineSum 10 51 = 601693136743550387154027448997829088800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_52 : lineSum 10 52 = 736164071138214405026614263549290755500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_53 : lineSum 10 53 = 890933068499739362627643067778524912950 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_54 : lineSum 10 54 = 1069559136346490328344002932005360829000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_55 : lineSum 10 55 = 1277303188444597465248166225511973443100 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_56 : lineSum 10 56 = 1530552306587316865158188670874033600800 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_57 : lineSum 10 57 = 1800576282218951964858286540349198257200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_58 : lineSum 10 58 = 2076292636159829039963124622289075775600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_59 : lineSum 10 59 = 2358496028479183096705552344988807852725 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_60 : lineSum 10 60 = 2648219457399679260812840547263988201300 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_61 : lineSum 10 61 = 2945966622164507549728220497343171276625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_62 : lineSum 10 62 = 3252625304703139427518953643618375605450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_63 : lineSum 10 63 = 3564177166465020046891086453314995701600 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_64 : lineSum 10 64 = 3871179674669275818141695783385030996825 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_65 : lineSum 10 65 = 4170952863660484902218489744223890485125 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_66 : lineSum 10 66 = 4460699889863449620056531838663738014250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_67 : lineSum 10 67 = 4737546148277652706575957225966503942700 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_68 : lineSum 10 68 = 4998581570260093823653795393238646025725 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_69 : lineSum 10 69 = 5240905529628588513811218985988811122325 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_70 : lineSum 10 70 = 5462379899859017041545023846950154371875 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_71 : lineSum 10 71 = 5659886615878947643391875250174387729850 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_72 : lineSum 10 72 = 5830507881206525946552555560781341066400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_73 : lineSum 10 73 = 5971836433995528695089811579118023412525 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_74 : lineSum 10 74 = 6082561075115099349085995038481987881025 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_75 : lineSum 10 75 = 6160251416638298626226068893377942717025 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_76 : lineSum 10 76 = 6203041859251169738768248344660189932100 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_77 : lineSum 10 77 = 6210839273897319729477032206324730223000 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_78 : lineSum 10 78 = 6182022285799022824632571623432737794200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_79 : lineSum 10 79 = 6117450050050665592764627502913927772450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_80 : lineSum 10 80 = 6017432568524440382381263521329547983250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_81 : lineSum 10 81 = 5885348646856296056709200455510618973625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_82 : lineSum 10 82 = 5730171884290894738946786097701213867400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_83 : lineSum 10 83 = 5567586692084726364712441342034968160475 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_84 : lineSum 10 84 = 5409599565901454862772232955077430002325 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_85 : lineSum 10 85 = 5261929135999996175373666990476213643375 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_86 : lineSum 10 86 = 5133087627324085231016017562221402520550 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_87 : lineSum 10 87 = 5015020738551205980244389885073938699900 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_88 : lineSum 10 88 = 4851116650769492258928794256887748286575 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_89 : lineSum 10 89 = 4638344779619219978189133056058481191900 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_90 : lineSum 10 90 = 4381414376598424242396324203109343124625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_91 : lineSum 10 91 = 4086458189227742844822074778279993746400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_92 : lineSum 10 92 = 3760084024192312867914642534803528502450 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_93 : lineSum 10 93 = 3408682228686742573979931411735038022150 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_94 : lineSum 10 94 = 3040017818557509231419264358672777647250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_95 : lineSum 10 95 = 2662344120355350250231318615876007655750 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_96 : lineSum 10 96 = 2284229951755684824173589385046559126900 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_97 : lineSum 10 97 = 1914354363327587580717317796419910994200 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_98 : lineSum 10 98 = 1561267338545245308212908752095728094400 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_99 : lineSum 10 99 = 1233114961331072373557167418610001090500 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_100 : lineSum 10 100 = 937327689119535504820986391561123656750 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_101 : lineSum 10 101 = 680270514984790108975545508857027463650 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_102 : lineSum 10 102 = 466853965333004142265769594056458490950 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_103 : lineSum 10 103 = 303367015326123626814520852412324171250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_104 : lineSum 10 104 = 192475091467459280412354158812648553175 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_105 : lineSum 10 105 = 122032890049213386807917092685962643250 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_106 : lineSum 10 106 = 86218020192869694797020104299278129425 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_107 : lineSum 10 107 = 92630205558907039464976773226145678625 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_108 : lineSum 10 108 = 104558216335887813988125209088309452100 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_109 : lineSum 10 109 = 104932213298578137528996842826665811225 := rowCheck rfl
set_option maxRecDepth 20000 in
theorem row10_110 : lineSum 10 110 = 83727337971069049076163903005882881875 := rowCheck rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem total_10 : columnSum 10 = 247823934881476234124761664305527941986575 := by
  simp only [columnSum, addRange, row10_0, row10_1, row10_2, row10_3, row10_4, row10_5, row10_6, row10_7, row10_8, row10_9, row10_10, row10_11, row10_12, row10_13, row10_14, row10_15, row10_16, row10_17, row10_18, row10_19, row10_20, row10_21, row10_22, row10_23, row10_24, row10_25, row10_26, row10_27, row10_28, row10_29, row10_30, row10_31, row10_32, row10_33, row10_34, row10_35, row10_36, row10_37, row10_38, row10_39, row10_40, row10_41, row10_42, row10_43, row10_44, row10_45, row10_46, row10_47, row10_48, row10_49, row10_50, row10_51, row10_52, row10_53, row10_54, row10_55, row10_56, row10_57, row10_58, row10_59, row10_60, row10_61, row10_62, row10_63, row10_64, row10_65, row10_66, row10_67, row10_68, row10_69, row10_70, row10_71, row10_72, row10_73, row10_74, row10_75, row10_76, row10_77, row10_78, row10_79, row10_80, row10_81, row10_82, row10_83, row10_84, row10_85, row10_86, row10_87, row10_88, row10_89, row10_90, row10_91, row10_92, row10_93, row10_94, row10_95, row10_96, row10_97, row10_98, row10_99, row10_100, row10_101, row10_102, row10_103, row10_104, row10_105, row10_106, row10_107, row10_108, row10_109, row10_110, Int.reduceAdd]

theorem certificateColumns (t : ℕ) (ht : t < 11) :
    triangle 110 (fun i j => peak (coefValue 0 t i j : ℚ) (coefValue 1 t i j : ℚ)
      (coefValue 2 t i j : ℚ)) < ((112 : ℕ).choose 2 : ℚ) * (floorCoeff t : ℚ) := by
  rw [←columnSum_spec]
  interval_cases t <;> first
    | rw [total_0]; exact_mod_cast (show (257139545130630334198306982133806137344000 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 0 by decide)
    | rw [total_1]; exact_mod_cast (show (256055795958295501191363316584817675468800 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 1 by decide)
    | rw [total_2]; exact_mod_cast (show (254978775776026630065328277141348941824000 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 2 by decide)
    | rw [total_3]; exact_mod_cast (show (253908996281050593922815453599901426647040 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 3 by decide)
    | rw [total_4]; exact_mod_cast (show (252849262633654435740057390654497534115840 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 4 by decide)
    | rw [total_5]; exact_mod_cast (show (251805570673128382904954807737980794880000 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 5 by decide)
    | rw [total_6]; exact_mod_cast (show (250809731785487881493364181103826429634560 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 6 by decide)
    | rw [total_7]; exact_mod_cast (show (249868439516837850324664683382790591525760 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 7 by decide)
    | rw [total_8]; exact_mod_cast (show (249002907328051614178485177105724686137280 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 8 by decide)
    | rw [total_9]; exact_mod_cast (show (248298872736013708074819995767113038432340 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 9 by decide)
    | rw [total_10]; exact_mod_cast (show (247823934881476234124761664305527941986575 : ℤ) < ((112 : ℕ).choose 2 : ℤ) * floorCoeff 10 by decide)

end A402155Cert

theorem OMA.solution : OMA.R_oeis_a402155_R1.H3 := by
  apply A402155Work.Energy.h3OfScoreAbove 56
  · intro m _ hsmall T h
    obtain ⟨i,hi,hx⟩ := A402155Small.smallRight (m:ℤ) (by omega) T
      (congrArg Prod.snd h.finish) (congrArg Prod.fst h.finish)
    have upper := (h.horizontal i hi).2
    omega
  · intro m hm
    apply A402155Cert.scoreOfSignedColumns m hm
    · intro g a b hg
      exact A402155Cert.physicalBasis g m a b hg (by omega)
    · intro t ht
      exact A402155Cert.certificateColumns t (Finset.mem_range.mp ht)
