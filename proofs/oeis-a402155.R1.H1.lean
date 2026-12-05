import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
Alper Ferudun conjectured the pointwise landing-count bound and verified all
prefixes through 100,000,000, with four additional larger checkpoints. The
source notes are linked from OEIS A402155. Sudharsan Rajendiran formalized
the sequence. The proof uses the last-exit forest and stream-function lemmas
from our sign-balance argument, compares both rotor orders on a translated
copy of the entire visited region, and evaluates the stream along the floor.
-/

noncomputable section
namespace A402155Work
open OMA.S_oeis_a402155

def atAxis (t : ℕ) : Prop := (st t).pos.2 = 0

instance : DecidablePred atAxis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

theorem landingIndex (t : ℕ) (ht : atAxis t) :
    a (Nat.count atAxis t + 1) = (st t).pos.1 := by
  change (st (Nat.nth atAxis ((Nat.count atAxis t + 1) - 1))).pos.1 = _
  rw [Nat.add_sub_cancel, Nat.nth_count ht]

theorem evolution (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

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
end A402155Work

namespace A402155Flux
open OMA.S_oeis_a402155 A402155Work

abbrev Site := ℤ × ℤ

def marker (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

def phase (t : ℕ) : ℕ := (st t).rot (st t).pos % 4

def leaves (v : Site) (k t : ℕ) : Prop := atSite v t ∧ phase t=k

instance (v : Site) (k : ℕ) : DecidablePred (leaves v k) := fun t => by unfold leaves; infer_instance

def flux (v : Site) (k T : ℕ) : ℕ := Nat.count (leaves v k) T

def odo (v : Site) (T : ℕ) : ℕ := Nat.count (atSite v) T

/-- Directional emissions up to T from the first departures prescribed by the native stack. -/
theorem fluxFormula (v : Site) (interior : v.2 ≠ 0) (k : ℕ) (small : k<4) (T : ℕ) :
    flux v k T=(odo v T+(3-k))/4 := by
  induction T with
  | zero => simp [flux,odo]; omega
  | succ t ih =>
    change Nat.count (leaves v k) (t+1) = (Nat.count (atSite v) (t+1)+(3-k))/4
    rw [Nat.count_succ,Nat.count_succ (p:=atSite v)]
    change flux v k t + _ = (odo v t+_+(3-k))/4
    rw [ih]
    by_cases here : atSite v t
    · have equal : (st t).pos=v := here
      have rot : phase t=odo v t%4 := by simp [phase,equal,rotCount v interior,odo]
      by_cases isK : odo v t%4=k <;> simp [leaves,here,rot,isK] <;> omega
    · simp [leaves,here]

def incoming (x y : ℤ) (T : ℕ) : ℕ :=
  flux (x,y+1) 0 T + flux (x-1,y) 1 T + (if 1<y then flux (x,y-1) 2 T else 0) + flux (x+1,y) 3 T

end A402155Flux

namespace A402155Reflection.Sinks
open OMA.S_oeis_a402155 A402155Work A402155Flux

private theorem sinkIff (x : ℤ) (t : ℕ) : leaves (x,1) 0 t ↔ atSite (x,0) (t+1) := by
  have height := altitude t
  have act : (st (t+1)).pos = if (st t).pos.2=0 then (0,1) else (st t).pos+dir (phase t) := by
    rw [evolution]; simp only [step,phase,dir,Nat.mod_mod]; split <;> rfl
  obtain ⟨X,Y,xy⟩ : ∃ X Y : ℤ, (st t).pos=(X,Y) := ⟨_,_,rfl⟩
  have cap : phase t<4 := Nat.mod_lt _ (by decide)
  simp only [leaves,atSite,act,xy,Prod.ext_iff] at *
  generalize phase t=k at *
  interval_cases k <;> by_cases hY : Y=0 <;> simp [dir,hY] <;> omega

private theorem sumAt (X : Finset ℤ) (t : ℕ) :
    ∑ x ∈ X, marker (atSite (x,0) t) = marker (atAxis t ∧ (st t).pos.1∈X) := by
  by_cases hz : (st t).pos.2=0
  · simp [marker,atSite,atAxis,Prod.ext_iff,hz,Finset.sum_ite_eq]
  · simp [marker,atSite,atAxis,Prod.ext_iff,hz]

/-- A positive or negative floor column counts each completed arrival via its
south emissions. The finite set may cover an arbitrary collection of columns. -/
theorem floorFlux (X : Finset ℤ) (T : ℕ) :
    Nat.count (fun t => atAxis t ∧ (st t).pos.1∈X) (T+1) = ∑ x ∈ X, flux (x,1) 0 T := by
  induction T with
  | zero =>
    have h : ¬atAxis 0 := by decide
    simp [flux,Nat.count_succ,h]
  | succ t ih =>
    rw [Nat.count_succ,ih]
    simp only [flux,Nat.count_succ,Finset.sum_add_distrib]
    apply congrArg (fun a => _+a)
    change marker (atAxis (t+1) ∧ (st (t+1)).pos.1∈X) = ∑ x ∈ X, marker (leaves (x,1) 0 t)
    rw [←sumAt]
    exact Finset.sum_congr rfl (fun x _ => by simp [marker,sinkIff])

/-- No horizontal or vertical coordinate in a finite native history exceeds
this enclosing square. -/
theorem coordinateBound (t : ℕ) : -(t:ℤ) ≤ (st t).pos.1 ∧ (st t).pos.1≤t ∧ (st t).pos.2≤(t:ℤ)+1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have act : (st (t+1)).pos = if (st t).pos.2=0 then (0,1) else (st t).pos+dir (phase t) := by
      rw [evolution]; simp only [step,phase,dir,Nat.mod_mod]; split <;> rfl
    have cap : phase t<4 := Nat.mod_lt _ (by decide)
    rw [act]; split
    · simp; omega
    · generalize phase t=k at *
      interval_cases k <;> simp [dir] <;> omega

end A402155Reflection.Sinks

namespace A402155Reflection.LeastAction

variable {Q : Type*} [DecidableEq Q]

def fire (clock : Q → ℕ) (site : Q) : Q → ℕ :=
  fun w => clock w + if w=site then 1 else 0

/-- A legal finite schedule with all input chips initially available. -/
inductive Legal (input : Q → ℕ) (arrival : (Q → ℕ) → Q → ℕ) : (Q → ℕ) → Prop where
  | empty : Legal input arrival (fun _ => 0)
  | step {clock : Q → ℕ} (earlier : Legal input arrival clock) (v : Q)
      (chip : clock v < input v + arrival clock v) : Legal input arrival (fire clock v)

def Stable (input : Q → ℕ) (arrival : (Q → ℕ) → Q → ℕ) (clock : Q → ℕ) : Prop :=
  ∀ v, input v + arrival clock v ≤ clock v


end A402155Reflection.LeastAction

namespace A402155Reflection.Board
open OMA.S_oeis_a402155 A402155Work A402155Flux A402155Reflection.Sinks

def square (R : ℕ) : Finset Site := Finset.Icc 1 (R:ℤ) ×ˢ Finset.Icc 1 (R:ℤ)
abbrev Cell (R : ℕ) := ↥(square R)


def extend {R : ℕ} (u : Cell R → ℕ) (v : Site) : ℕ := if h : v∈square R then u ⟨v,h⟩ else 0

def emitted (k c : ℕ) : ℕ := (c+(3-k))/4

def forward (side : Bool) : ℕ := if side then 1 else 3

def backward (side : Bool) : ℕ := if side then 3 else 1

def arrivals {R : ℕ} (side : Bool) (u : Cell R → ℕ) (v : Cell R) : ℕ :=
  let x := v.val.1
  let y := v.val.2
  emitted 0 (extend u (x,y+1)) + emitted (forward side) (extend u (x-1,y)) +
    emitted 2 (extend u (x,y-1)) + emitted (backward side) (extend u (x+1,y))

theorem monotoneArrivals {R : ℕ} (side : Bool) : Monotone (@arrivals R side) := by
  intro u w le v
  have order (r : Site) : extend u r≤extend w r := by
    unfold extend; split
    · exact le _
    · exact le_rfl
  unfold arrivals emitted
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add_right (order _) _))
    (Nat.div_le_div_right (Nat.add_le_add_right (order _) _))) (Nat.div_le_div_right (Nat.add_le_add_right (order _) _)))
    (Nat.div_le_div_right (Nat.add_le_add_right (order _) _))

def outerEmpty {R : ℕ} (u : Cell R → ℕ) : Prop := ∀ v : Cell R, v.val.1=(R:ℤ) ∨ v.val.2=(R:ℤ) → u v=0

end A402155Reflection.Board

namespace A402155Reflection.QuarterMass
open A402155Reflection.Board A402155Reflection.LeastAction
abbrev Site := ℤ × ℤ

theorem legalSpent {R : ℕ} {side : Bool} {input u : Cell R → ℕ}
    (h : Legal input (arrivals side) u) : ∀ v, u v ≤ input v + arrivals side u v := by
  induction h with
  | empty => simp
  | @step u earlier q chip ih =>
    have large : u ≤ fire u q := fun v => by simp [fire]
    intro v
    have inc : arrivals side u v ≤ arrivals side (fire u q) v := monotoneArrivals side large v
    by_cases e : v=q
    · subst v
      simpa [fire,Nat.succ_eq_add_one] using (Nat.succ_le_of_lt (chip.trans_le (Nat.add_le_add_left inc _)))
    · simpa only [fire,if_neg e,Nat.add_zero] using (ih v).trans (Nat.add_le_add_left inc _)


theorem countDirs (side : Bool) (n : ℕ) :
    emitted 0 n + emitted (forward side) n + emitted 2 n + emitted (backward side) n = n := by
  cases side <;> simp [emitted,forward,backward] <;> omega

end A402155Reflection.QuarterMass

namespace A402155Stream

abbrev Pt := ℤ × ℤ
/-- A dual edge, coded by its base face and whether its dual direction is horizontal. -/
abbrev Edge := Bool × Pt

def inStrip (R : ℕ) (p : Pt) : Prop := 0 ≤ p.1 ∧ p.1 ≤ R ∧ 0 ≤ p.2
def inside (R : ℕ) (p : Pt) : Prop := 1 ≤ p.1 ∧ p.1 ≤ R ∧ 1 ≤ p.2

instance (R : ℕ) (p : Pt) : Decidable (inStrip R p) := by unfold inStrip; infer_instance
instance (R : ℕ) (p : Pt) : Decidable (inside R p) := by unfold inside; infer_instance

def edgeTip : Edge → Pt
  | (true,(x,y)) => (x+1,y)
  | (false,(x,y)) => (x,y+1)

/-- The physical edges bordering the square indexed by f. Collapsed external
sides are omitted. The left and bottom sides of an interior face have bases
one unit below/left of the positive sides' bases. -/
def rim (R : ℕ) (f : Pt) : Finset Edge :=
  ({(true,f),(true,(f.1-1,f.2)),(false,f),(false,(f.1,f.2-1))} : Finset Edge).filter
    (fun e => inStrip R e.2 ∧ inStrip R (edgeTip e))

def sw (v : Pt) : Pt := (v.1-1,v.2-1)
def se (v : Pt) : Pt := (v.1,v.2-1)
def ne (v : Pt) : Pt := v
def nw (v : Pt) : Pt := (v.1-1,v.2)

inductive Compass | south | east | north | west deriving DecidableEq
open Compass

def incident (v : Pt) : Compass → Edge
  | south => (true, sw v)
  | east  => (false,se v)
  | north => (true, nw v)
  | west  => (false,sw v)

def neighbor (v : Pt) : Compass → Pt
  | south => (v.1,v.2-1)
  | east  => (v.1+1,v.2)
  | north => (v.1,v.2+1)
  | west  => (v.1-1,v.2)

def opposite : Compass → Compass
  | south => north
  | east => west
  | north => south
  | west => east

def lastDir (side : Bool) (u : ℕ) : Compass :=
  if u%4=0 then (if side then west else east)
  else if u%4=1 then south
  else if u%4=2 then (if side then east else west) else north

def faceMark (side : Bool) (u : ℕ) (p : Pt) : Pt :=
  if u%4=0 then (if side then sw p else se p)
  else if u%4=1 then (if side then se p else sw p)
  else if u%4=2 then (if side then ne p else nw p)
  else if side then nw p else ne p

def touching (s : Finset Pt) (e : Edge) : Prop := e.2 ∈ s ∨ edgeTip e ∈ s

def boundary (s : Finset Pt) (e : Edge) : Prop := ¬ (e.2 ∈ s ↔ edgeTip e ∈ s)

theorem incident_ends (p : Pt) (d : Compass) :
    incident (neighbor p d) (opposite d) = incident p d := by
  cases d <;> simp [incident,neighbor,opposite,sw,se,nw]

theorem incident_classify {p q : Pt} {d e : Compass} (h : incident p d = incident q e) :
    (p=q ∧ d=e) ∨ (q=neighbor p d ∧ e=opposite d) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases d <;> cases e <;> simp_all [incident,neighbor,opposite,sw,se,nw] <;> omega

theorem marker_adjacent (side : Bool) (u : ℕ) (v : Pt) :
    faceMark side u v = (incident v (lastDir side u)).2 ∨
    faceMark side u v = edgeTip (incident v (lastDir side u)) := by
  rcases v with ⟨x,y⟩; have h := Nat.mod_lt u (by decide : 0<4)
  interval_cases z : u%4 <;> cases side <;>
    simp [faceMark,lastDir,z,incident,edgeTip,sw,se,nw,ne]

theorem rim_iff (R : ℕ) (f : Pt) (e : Edge) :
    e∈rim R f ↔ inStrip R e.2 ∧ inStrip R (edgeTip e) ∧ (f=e.2 ∨ f=edgeTip e) := by
  rcases f with ⟨a,b⟩; rcases e with ⟨d,x,y⟩
  unfold rim
  rw [Finset.mem_filter]
  have cardChoice : ((d,x,y) ∈ ({(true,(a,b)),(true,(a-1,b)),(false,(a,b)),(false,(a,b-1))} : Finset Edge)) ↔
      (a,b) = (x,y) ∨ (a,b) = edgeTip (d,(x,y)) := by
    cases d <;> simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,edgeTip] <;>
      simp <;> omega
  rw [cardChoice]; tauto

theorem incident_valid {R : ℕ} {v : Pt} (hv : inside R v) (d : Compass) :
    inStrip R (incident v d).2 ∧ inStrip R (edgeTip (incident v d)) := by
  rcases v with ⟨x,y⟩; cases d <;> simp_all [inside,inStrip,incident,edgeTip,sw,se,nw] <;> omega

/-- A binary labeling around a vertex cannot change on only one side. -/
theorem boundary_another (s : Finset Pt) (v : Pt) (d : Compass)
    (h : boundary s (incident v d)) :
    ∃ e : Compass, e ≠ d ∧ boundary s (incident v e) := by
  classical
  rcases v with ⟨x,y⟩
  by_contra bad
  have stay (e : Compass) (ne : e≠d) : ¬ boundary s (incident (x,y) e) :=
    fun cut => bad ⟨e,ne,cut⟩
  have a := stay south; have b := stay east; have c := stay north; have f := stay west
  cases d <;> simp [boundary,incident,edgeTip,sw,se,nw] at h a b c f <;> tauto

end A402155Stream

namespace A402155Stream

open A402155Reflection.LeastAction

variable {Q : Type*} [DecidableEq Q]

/-- Record the time of each last firing. Its successor has either fired
later or still holds a chip. This statement also handles a simultaneous
initial input at arbitrarily many sites. -/
theorem lastFireRanks (input : Q → ℕ) (arrival : (Q → ℕ) → Q → ℕ)
    (dest : Q → ℕ → Q → Prop)
    (increase : ∀ u x y, arrival u y ≤ arrival (fire u x) y)
    (delivered : ∀ u x y, dest x (u x) y → arrival u y < arrival (fire u x) y)
    {u : Q → ℕ} (legal : Legal input arrival u) :
    ∃ n : ℕ, ∃ rank : Q → ℕ, (∀ v, rank v ≤ n) ∧
      (∀ v, u v ≤ input v + arrival u v) ∧
      (∀ v, 0 < u v → 0 < rank v) ∧
      (∀ v, u v = 0 → rank v = 0) ∧
      ∀ v w, 0 < u v → dest v (u v - 1) w →
        rank v < rank w ∨ u w < input w + arrival u w := by
  induction legal with
  | empty => exact ⟨0,fun _ => 0,by simp,by simp,by simp,by simp,by simp⟩
  | @step u legal x chip ih =>
    obtain ⟨n,r,le,spent,pos,zero,order⟩ := ih
    refine ⟨n+1,fun v => if v=x then n+1 else r v,?_,?_,?_,?_,?_⟩
    · intro v; by_cases h : v=x <;> simp [h] <;> have := le v <;> omega
    · intro v
      have inc := increase u x v
      by_cases h : v=x
      · subst v; simp [fire]; omega
      · simpa [fire,h] using (spent v).trans (Nat.add_le_add_left inc _)
    · intro v hv
      by_cases h : v=x
      · simp [h]
      · simpa [h] using pos v (by simpa [fire,h] using hv)
    · intro v hv
      by_cases h : v=x
      · simp [fire,h] at hv
      · simpa [h] using zero v (by simpa [fire,h] using hv)
    · intro v w hv step
      have inc := increase u x w
      by_cases e : v=x
      · subst v
        simp [fire] at step
        have arrived := delivered u x w step
        right
        by_cases h : w=x
        · subst w; simp [fire]; omega
        · simp only [fire,if_neg h,Nat.add_zero]
          have := spent w; omega
      · simp only [fire,if_neg e,Nat.add_zero] at hv step
        by_cases h : w=x
        · left; simp [e,h]; exact le v
        · rcases order v w hv step with yes|yes
          · left; simpa [e,h] using yes
          · right; simp only [fire,if_neg h,Nat.add_zero]; omega

theorem stableExitRanks (input : Q → ℕ) (arrival : (Q → ℕ) → Q → ℕ)
    (dest : Q → ℕ → Q → Prop)
    (increase : ∀ u x y, arrival u y ≤ arrival (fire u x) y)
    (delivered : ∀ u x y, dest x (u x) y → arrival u y < arrival (fire u x) y)
    {u : Q → ℕ} (legal : Legal input arrival u) (stable : Stable input arrival u) :
    ∃ rank : Q → ℕ, (∀ v, u v = 0 → rank v = 0) ∧
      ∀ v w, 0 < u v → dest v (u v - 1) w → rank v < rank w := by
  obtain ⟨_,r,_,_,_,zero,order⟩ := lastFireRanks input arrival dest increase delivered legal
  exact ⟨r,zero,fun v w hv step => (order v w hv step).resolve_right (Nat.not_lt_of_ge (stable w))⟩


end A402155Stream

namespace A402155Stream

def edgeSet (R : ℕ) (s : Finset Pt) : Finset Edge := s.biUnion (rim R)

theorem edgeSet_iff {R : ℕ} {s : Finset Pt} {e : Edge} :
    e ∈ edgeSet R s ↔ inStrip R e.2 ∧ inStrip R (edgeTip e) ∧ touching s e := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,b,c|c⟩ := (rim_iff R f e).mp he
    · exact ⟨a,b,Or.inl (c ▸ hf)⟩
    · exact ⟨a,b,Or.inr (c ▸ hf)⟩
  · rintro ⟨a,b,c|c⟩
    · exact Finset.mem_biUnion.mpr ⟨e.2,c,(rim_iff ..).mpr ⟨a,b,Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨edgeTip e,c,(rim_iff ..).mpr ⟨a,b,Or.inr rfl⟩⟩

theorem edgeSet_mono {R : ℕ} {s t : Finset Pt} (le : s⊆t) : edgeSet R s ⊆ edgeSet R t := by
  intro e he; obtain ⟨f,hf,inc⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨f,le hf,inc⟩

theorem outside_edge {R : ℕ} {s : Finset Pt} (hs : s.Nonempty)
    (valid : ∀ p∈s, inStrip R p) : ∃ e ∈ edgeSet R s, boundary s e := by
  obtain ⟨f,hf,maximal⟩ := s.exists_max_image Prod.snd hs
  have vf := valid f hf
  let e : Edge := (false,f)
  have tip : edgeTip e = (f.1,f.2+1) := by cases f; rfl
  have miss : edgeTip e ∉ s := by
    intro h; have z := maximal _ h; rw [tip] at z; change f.2+1≤f.2 at z; omega
  have vt : inStrip R (edgeTip e) := by rw [tip]; exact ⟨vf.1,vf.2.1,by dsimp; have := vf.2.2; omega⟩
  exact ⟨e,edgeSet_iff.mpr ⟨vf,vt,Or.inl hf⟩,fun eq => miss (eq.mp hf)⟩

def increasing (R : ℕ) (dir : Pt → Compass) (rank : Pt → ℕ) : Prop :=
  ∀ v, inside R v → inside R (neighbor v (dir v)) → rank v < rank (neighbor v (dir v))

private theorem choose_injective {R : ℕ} {B : Finset Pt} {dir : Pt → Compass} {rank : Pt → ℕ}
    (good : ∀ v∈B,inside R v) (grow : increasing R dir rank) :
    Set.InjOn (fun v => incident v (dir v)) (B : Set Pt) := by
  intro p hp q hq eq
  rcases incident_classify eq with ⟨r,_⟩|⟨r,_⟩
  · exact r
  rcases incident_classify eq.symm with ⟨r,_⟩|⟨t,_⟩
  · exact r.symm
  have l := grow p (good _ hp) (r ▸ good _ hq)
  have h := grow q (good _ hq) (t ▸ good _ hp)
  rw [←r] at l; rw [←t] at h; omega

private theorem missing_boundary {R : ℕ} {s B : Finset Pt} {dir : Pt → Compass} {rank : Pt → ℕ}
    (valid : ∀ p∈s, inStrip R p) (good : ∀ v∈B, inside R v)
    (grow : increasing R dir rank) (hs : s.Nonempty) :
    ∃ e ∈ edgeSet R s, boundary s e ∧ e∉ B.image (fun v => incident v (dir v)) := by
  classical
  let chosen (v : Pt) := incident v (dir v)
  by_contra bad
  have claimed (e : Edge) (he : e∈edgeSet R s) (h : boundary s e) : ∃ v∈B,chosen v=e := by
    by_contra missing
    exact bad ⟨e,he,h,fun mem => missing (Finset.mem_image.mp mem)⟩
  let cut := B.filter fun v => boundary s (chosen v)
  obtain ⟨e,he,be⟩ := outside_edge hs valid
  obtain ⟨v,hv,ve⟩ := claimed e he be
  have nc : cut.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,ve ▸ be⟩⟩
  obtain ⟨p,pc,least⟩ := cut.exists_min_image rank nc
  obtain ⟨hp,cp⟩ := Finset.mem_filter.mp pc
  obtain ⟨d,other,bd⟩ := boundary_another s p (dir p) cp
  let f := incident p d
  obtain ⟨vi,vt⟩ := incident_valid (good _ hp) d
  have touch : touching s f := by
    by_contra miss
    simp only [touching,not_or] at miss
    exact bd (iff_of_false miss.1 miss.2)
  obtain ⟨w,hw,we⟩ := claimed f (edgeSet_iff.mpr ⟨vi,vt,touch⟩) bd
  have wc : w∈cut := Finset.mem_filter.mpr ⟨hw,we ▸ bd⟩
  have lo := least w wc
  rcases incident_classify we with ⟨eq,dd⟩|⟨eq,_⟩
  · subst w; exact other dd.symm
  · have hi := grow w (good _ hw) (eq ▸ good _ hp)
    rw [←eq] at hi; omega

private theorem erase_witness {R : ℕ} {s : Finset Pt} {e : Edge} (bd : boundary s e) :
    ∃ f ∈ s, e ∉ edgeSet R (s.erase f) := by
  classical
  by_cases h : e.2∈s
  · refine ⟨e.2,h,?_⟩
    have miss : edgeTip e ∉ s := fun p => bd (iff_of_true h p)
    intro mem; rcases (edgeSet_iff.mp mem).2.2 with t|t
    · exact (Finset.mem_erase.mp t).1 rfl
    · exact miss (Finset.mem_erase.mp t).2
  · have yes : edgeTip e ∈ s := by by_contra m; exact bd (iff_of_false h m)
    refine ⟨edgeTip e,yes,?_⟩
    intro mem; rcases (edgeSet_iff.mp mem).2.2 with t|t
    · exact h (Finset.mem_erase.mp t).2
    · exact (Finset.mem_erase.mp t).1 rfl

theorem unclaimed_card {R : ℕ} {s B : Finset Pt} {dir : Pt → Compass} {rank : Pt → ℕ}
    (valid : ∀ p∈s,inStrip R p) (good : ∀ v∈B,inside R v) (grow : increasing R dir rank) :
    s.card ≤ ((edgeSet R s) \ B.image (fun v => incident v (dir v))).card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨e,he,bd,notUsed⟩ := missing_boundary valid good grow nonempty
      obtain ⟨f,hf,absent⟩ := erase_witness (R:=R) bd
      have sub := Finset.erase_subset f s
      have old := ih (s.erase f) (Finset.erase_ssubset hf) (fun p hp => valid p (sub hp))
      have edgeSub := Finset.sdiff_subset_sdiff_left (u:=B.image (fun v => incident v (dir v))) (edgeSet_mono (R:=R) sub)
      have strict := Finset.card_lt_card (Finset.ssubset_iff_of_subset edgeSub |>.mpr
        ⟨e,Finset.mem_sdiff.mpr ⟨he,notUsed⟩,fun mem => absent (Finset.mem_sdiff.mp mem).1⟩)
      have card := Finset.card_erase_of_mem hf
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- A single ranked last-exit forest leaves one distinct incident edge for
each face, in addition to every edge selected by markers on those faces. -/
theorem markerRoom {R : ℕ} {s B : Finset Pt} {side : Bool} {u rank : Pt → ℕ}
    (valid : ∀ p∈s,inStrip R p) (good : ∀ v∈B,inside R v)
    (grow : increasing R (fun v => lastDir side (u v)) rank) :
    (B.filter (fun v => faceMark side (u v) v ∈ s)).card + s.card ≤ (edgeSet R s).card := by
  classical
  let marked := B.filter (fun v => faceMark side (u v) v∈s)
  let select (v : Pt) := incident v (lastDir side (u v))
  have gm : ∀ v∈marked, inside R v := fun v h => good v (Finset.mem_filter.mp h).1
  have free := unclaimed_card (B:=marked) valid gm grow
  have sub : marked.image select ⊆ edgeSet R s := by
    intro e he; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,b⟩ := incident_valid (gm p hp) (lastDir side (u p))
    apply edgeSet_iff.mpr ⟨a,b,?_⟩
    have yes := (Finset.mem_filter.mp hp).2
    rcases marker_adjacent side (u p) p with h|h
    · exact Or.inl (h ▸ yes)
    · exact Or.inr (h ▸ yes)
  have card : (marked.image select).card=marked.card := Finset.card_image_of_injOn (choose_injective gm grow)
  change s.card ≤ ((edgeSet R s) \ marked.image select).card at free
  rw [Finset.card_sdiff_of_subset sub,card] at free
  have le := Finset.card_le_card sub; rw [card] at le
  change marked.card+s.card≤_; omega

end A402155Stream

namespace A402155Stream

def other (e : Edge) (f : Pt) : Pt := if f=e.2 then edgeTip e else e.2

def charge (R : ℕ) (K : Pt → ℤ) (f : Pt) : ℤ :=
  ∑ e ∈ rim R f, (K f - K (other e f) + 1)

private theorem ends_ne (e : Edge) : e.2 ≠ edgeTip e := by
  rcases e with ⟨d,x,y⟩; cases d <;> simp [edgeTip]

private def cost (s : Finset Pt) (K : Pt → ℤ) (e : Edge) : ℤ :=
  (if e.2∈s then K e.2 - K (edgeTip e)+1 else 0) +
  (if edgeTip e∈s then K (edgeTip e)-K e.2+1 else 0)

private theorem charges (R : ℕ) (s : Finset Pt) (K : Pt → ℤ) :
    ∑ f∈s, charge R K f = ∑ e ∈ edgeSet R s, cost s K e := by
  classical
  let E := edgeSet R s
  have extend (f : Pt) (hf : f∈s) : charge R K f =
      ∑ e∈E, if e∈rim R f then K f - K (other e f)+1 else 0 := by
    rw [← Finset.sum_filter]; unfold charge
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_biUnion.mpr ⟨f,hf,h⟩,h⟩,And.right⟩
  calc
    _ = ∑ f∈s, ∑ e∈E, if e∈rim R f then K f - K (other e f)+1 else 0 :=
      Finset.sum_congr rfl extend
    _ = ∑ e∈E, ∑ f∈s, if e∈rim R f then K f - K (other e f)+1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨va,vb,_⟩ := edgeSet_iff.mp he
      have each (f : Pt) :
          (if e∈rim R f then K f - K (other e f)+1 else 0) =
          (if e.2=f then K e.2-K (edgeTip e)+1 else 0) +
          (if edgeTip e=f then K (edgeTip e)-K e.2+1 else 0) := by
        by_cases a : e.2=f
        · subst f; simp [rim_iff,va,vb,other,ends_ne e,(ends_ne e).symm]
        by_cases b : edgeTip e=f
        · subst f; simp [rim_iff,va,vb,other,ends_ne e,(ends_ne e).symm]
        · simp [rim_iff,va,vb,other,a,b,Ne.symm a,Ne.symm b]
      simp_rw [each,Finset.sum_add_distrib]
      simp [cost]

def boundedCharges (R : ℕ) (K : Pt → ℤ) : Prop :=
  ∀ s : Finset Pt, (∀ f∈s, inStrip R f) →
   ∑ f∈s, charge R K f ≤ 2*(edgeSet R s).card

def finiteLevels (R : ℕ) (K : Pt → ℤ) : Prop :=
  ∀ z : ℤ, ∃ s : Finset Pt, ∀ f, f∈s ↔ inStrip R f ∧ z≤K f

theorem gradient {R : ℕ} {K : Pt → ℤ} (budget : boundedCharges R K) (finite : finiteLevels R K)
    {e : Edge} (va : inStrip R e.2) (vb : inStrip R (edgeTip e)) :
    |K (edgeTip e)-K e.2|≤1 := by
  classical
  by_contra! large
  let z := max (K e.2) (K (edgeTip e))
  obtain ⟨s,hs⟩ := finite z
  have valid : ∀ f∈s, inStrip R f := fun f hf => ((hs f).mp hf).1
  have up := budget s valid
  rw [charges] at up
  have lower (t : Edge) (ht : t∈edgeSet R s) : 2≤cost s K t := by
    obtain ⟨vt,wt,h|h⟩ := edgeSet_iff.mp ht
    · by_cases b : edgeTip t∈s
      · simp [cost,h,b]; omega
      · have l := ((hs _).mp h).2
        have r : ¬z≤K (edgeTip t) := fun he => b ((hs _).mpr ⟨wt,he⟩)
        simp only [cost,if_pos h,if_neg b,add_zero]; omega
    · by_cases a : t.2∈s
      · simp [cost,h,a]; omega
      · have l := ((hs _).mp h).2
        have r : ¬z≤K t.2 := fun he => a ((hs _).mpr ⟨vt,he⟩)
        simp only [cost,if_pos h,if_neg a,zero_add]; omega
  have target : e∈edgeSet R s ∧ 2 < cost s K e := by
    by_cases h : K e.2 ≤ K (edgeTip e)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at large
      have bz : z=K (edgeTip e) := max_eq_right h
      have b := (hs (edgeTip e)).mpr ⟨vb,bz.le⟩
      have a : e.2∉s := by intro ha; have := ((hs _).mp ha).2; rw [bz] at this; omega
      exact ⟨edgeSet_iff.mpr ⟨va,vb,Or.inr b⟩,by simp only [cost,if_pos b,if_neg a,zero_add]; omega⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (by omega : K (edgeTip e) ≤ K e.2))] at large
      have az : z=K e.2 := max_eq_left (by omega)
      have a := (hs e.2).mpr ⟨va,az.le⟩
      have b : edgeTip e∉s := by intro hb; have := ((hs _).mp hb).2; rw [az] at this; omega
      exact ⟨edgeSet_iff.mpr ⟨va,vb,Or.inl a⟩,by simp only [cost,if_pos a,if_neg b,add_zero]; omega⟩
  have strict := Finset.sum_lt_sum lower ⟨e,target⟩
  simp only [Finset.sum_const,nsmul_eq_mul,Int.cast_ofNat_Int] at strict
  linarith

end A402155Stream

namespace A402155Stream

open A402155Reflection.Board A402155Reflection.LeastAction

private theorem extra {R : ℕ} (u : Cell R → ℕ) (v : Cell R) (p : Pt) :
    extend (fire u v) p = extend u p + (if p=v.val then 1 else 0) := by
  classical
  by_cases h : p∈square R
  · have test : (⟨p,h⟩ : Cell R) = v ↔ p=v.val := Subtype.ext_iff
    simp [extend,h,fire,test]
  · have ne : p ≠ v.val := fun he => h (he ▸ v.property)
    simp [extend,h,ne]

private theorem plus {R : ℕ} (side : Bool) (u : Cell R → ℕ) (v w : Cell R)
    (reaches : neighbor v (lastDir side (u v+1))= w.val) :
    arrivals side u w < arrivals side (fire u v) w := by
  classical
  have atV : extend u v.val = u v := by simp [extend,v.property]
  obtain ⟨⟨x,y⟩,hv⟩ := v
  obtain ⟨⟨a,b⟩,hw⟩ := w
  change neighbor (x,y) (lastDir side (u ⟨(x,y),hv⟩+1))=(a,b) at reaches
  unfold arrivals
  simp only [extra]
  change extend u (x,y)= u ⟨(x,y),hv⟩ at atV
  have h := Nat.mod_lt (u ⟨(x,y),hv⟩) (by decide : 0<4)
  interval_cases z : u ⟨(x,y),hv⟩%4 <;> cases side <;>
    simp [lastDir,Nat.add_mod,z,neighbor] at reaches <;>
    rcases reaches with ⟨rfl,rfl⟩ <;>
    simp [forward,backward,emitted,atV] <;> omega

private theorem onBoard_inside {R : ℕ} {v : Pt} (hv : v∈square R) : inside R v := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hv
  exact ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,(Finset.mem_Icc.mp hy).1⟩

/-- Extend the acyclic last-exit ordering above the finite board through all
unused horizontal arrows of the semi-infinite strip. -/
theorem boardForest {R : ℕ} {side : Bool} {input u : Cell R → ℕ}
    (legal : Legal input (arrivals side) u) (stable : Stable input (arrivals side) u) (outer : outerEmpty u) :
    ∃ rank : Pt → ℕ, ∀ v, inside R v →
      inside R (neighbor v (lastDir side (extend u v))) →
      rank v < rank (neighbor v (lastDir side (extend u v))) := by
  classical
  let dest (v : Cell R) (k : ℕ) (w : Cell R) := neighbor v (lastDir side (k+1))=w.val
  have inc (c : Cell R → ℕ) (v w : Cell R) : arrivals side c w ≤ arrivals side (fire c v) w :=
    monotoneArrivals side (fun p => by simp [fire]) w
  obtain ⟨r,rz,order⟩ := stableExitRanks input (arrivals side) dest inc (plus side) legal stable
  let idle (p : Pt) : ℕ := if side then (R+1)-p.1.toNat else p.1.toNat
  let rank (v : Pt) : ℕ := if h : v∈square R then
    (if u ⟨v,h⟩=0 then idle v else R+2+r ⟨v,h⟩) else idle v
  refine ⟨rank,?_⟩
  intro v hv
  let d := lastDir side (extend u v)
  let w := neighbor v d
  change inside R w → rank v < rank w
  intro hw
  by_cases live : 0 < extend u v
  · have on : v∈square R := by by_contra miss; simp [extend,miss] at live
    have uz : 0 < u ⟨v,on⟩ := by simpa [extend,on] using live
    have wo : w∈square R := by
      by_contra miss
      obtain ⟨x,y⟩ := v
      have a := (Finset.mem_Icc.mp (Finset.mem_product.mp on).2).2
      by_cases ba : w.2 ≤ R
      · exact miss (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hw.1,hw.2.1⟩,
          Finset.mem_Icc.mpr ⟨hw.2.2,ba⟩⟩)
      · exact False.elim (by
          have one : w.2 ≤ y+1 := by
            change (neighbor (x,y) d).2 ≤ y+1
            cases d <;> simp [neighbor] <;> omega
          have yy : y=(R:ℤ) := by
            change y ≤ (R:ℤ) at a
            omega
          have zero := outer ⟨(x,y),on⟩ (Or.inr yy)
          exact (Nat.ne_of_gt uz) zero)
    have step : dest ⟨v,on⟩ (u ⟨v,on⟩-1) ⟨w,wo⟩ := by
      unfold dest; rw [Nat.sub_add_cancel uz]
      change neighbor v (lastDir side (u ⟨v,on⟩))=w
      simp [w,d,extend,on]
    have lt := order _ _ uz step
    have wu : u ⟨w,wo⟩ ≠ 0 := fun z => by have := rz _ z; omega
    simpa [rank,on,wo,Nat.ne_of_gt uz,wu] using Nat.add_lt_add_left lt (R+2)
  · have empty : extend u v=0 := by omega
    have atIdle : rank v=idle v := by
      by_cases on : v∈square R
      · have z : u ⟨v,on⟩=0 := by simpa [extend,on] using empty
        simp [rank,on,z]
      · simp [rank,on]
    have toward : d=if side then Compass.west else Compass.east := by simp [d,empty,lastDir]
    have x1 := hv.1; have xR := hv.2.1
    have y1 := hw.1; have yR := hw.2.1
    have rising : idle v < idle w ∧ idle v < R+2 := by
      cases side <;> simp [idle,w,toward,neighbor] at * <;> omega
    rw [atIdle]
    by_cases on : w∈square R
    · by_cases z : u ⟨w,on⟩=0
      · simpa [rank,on,z] using rising.1
      · simp [rank,on,z]; omega
    · simpa [rank,on] using rising.1

end A402155Stream

namespace A402155Stream

def corners (f : Pt) : Finset Pt :=
  {f,(f.1+1,f.2),(f.1,f.2+1),(f.1+1,f.2+1)}

def sourceCorners (R : ℕ) (f : Pt) : Finset Pt := (corners f).filter (inside R)

def markers (R : ℕ) (side : Bool) (u : Pt → ℕ) (f : Pt) : ℤ :=
  ∑ v ∈ sourceCorners R f, if faceMark side (u v) v=f then 1 else 0

private theorem atCorner (side : Bool) (c : ℕ) (v : Pt) :
    v∈corners (faceMark side c v) := by
  rcases v with ⟨x,y⟩
  have small := Nat.mod_lt c (by decide : 0<4)
  interval_cases z : c%4 <;> cases side <;>
    simp [corners,faceMark,z,ne,nw,sw,se]

private theorem total_markers {R : ℕ} (s : Finset Pt) (side : Bool) (u : Pt → ℕ) :
    ∑ f ∈ s, markers R side u f =
    (((s.biUnion (sourceCorners R)).filter (fun v => faceMark side (u v) v∈s)).card : ℤ) := by
  classical
  let B := s.biUnion (sourceCorners R)
  have each (f : Pt) (hf : f∈s) :
      markers R side u f = ∑ v ∈ B, if faceMark side (u v) v=f then (1:ℤ) else 0 := by
    apply Finset.sum_subset (fun v hv => Finset.mem_biUnion.mpr ⟨f,hf,hv⟩)
    intro v hB outside
    have miss : faceMark side (u v) v≠f := by
      intro eq
      obtain ⟨h,_,hv⟩ := Finset.mem_biUnion.mp hB
      apply outside
      exact Finset.mem_filter.mpr ⟨eq ▸ atCorner side (u v) v,(Finset.mem_filter.mp hv).2⟩
    simp [miss]
  calc
    _ = ∑ f∈s, ∑ v∈B, if faceMark side (u v) v=f then (1:ℤ) else 0 := Finset.sum_congr rfl each
    _ = ∑ v∈B, ∑ f∈s, if faceMark side (u v) v=f then (1:ℤ) else 0 := Finset.sum_comm
    _ = _ := by simp [B]

theorem budget_of_markers {R : ℕ} {K : Pt → ℤ} {u v ru rv : Pt → ℕ}
    (east : increasing R (fun p => lastDir true (u p)) ru)
    (west : increasing R (fun p => lastDir false (v p)) rv)
    (equation : ∀ f, inStrip R f →
      charge R K f = markers R true u f + markers R false v f + 2) : boundedCharges R K := by
  classical
  intro s valid
  let B := s.biUnion (sourceCorners R)
  have good (p : Pt) (hp : p∈B) : inside R p := by
    obtain ⟨f,_,h⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp h).2
  have e := markerRoom valid good east
  have w := markerRoom valid good west
  have sumEq := Finset.sum_congr rfl (fun f hf => equation f (valid f hf))
  rw [sumEq,Finset.sum_add_distrib,Finset.sum_add_distrib,total_markers,total_markers]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change ((B.filter _).card : ℤ)+((B.filter _).card : ℤ) + (s.card : ℤ)*2 ≤ _
  omega

open A402155Reflection.Board A402155Reflection.LeastAction

/-- The parity-independent geometric step, directly specialized to the
legal native board clocks. Its two remaining inputs concern only the stream. -/
theorem boardGradient {R : ℕ} {east west input : Cell R → ℕ} {K : Pt → ℤ}
    (el : Legal input (arrivals true) east) (es : Stable input (arrivals true) east) (eo : outerEmpty east)
    (wl : Legal input (arrivals false) west) (ws : Stable input (arrivals false) west) (wo : outerEmpty west)
    (equation : ∀ f, inStrip R f → charge R K f =
      markers R true (extend east) f + markers R false (extend west) f + 2)
    (finite : finiteLevels R K)
    {e : Edge} (a : inStrip R e.2) (b : inStrip R (edgeTip e)) :
    |K (edgeTip e)-K e.2|≤1 := by
  obtain ⟨ru,hu⟩ := boardForest el es eo
  obtain ⟨rv,hv⟩ := boardForest wl ws wo
  exact gradient (budget_of_markers hu hv equation) finite a b

end A402155Stream

namespace A402155Stream

open A402155Reflection.Board A402155Reflection.LeastAction A402155Reflection.QuarterMass
open Compass

def turns (side : Bool) (k : ℕ) : Compass → ℤ
  | south => emitted 0 k
  | east => emitted (forward side) k
  | north => emitted 2 k
  | west => emitted (backward side) k

def tval (u v : Pt → ℕ) (dir : Compass) (x y : ℤ) : ℤ :=
  turns true (u (x,y)) dir - turns false (v (x,y)) dir

def jx (u v : Pt → ℕ) (x y : ℤ) : ℤ :=
  tval u v east x y - tval u v west (x+1) y
def jy (u v : Pt → ℕ) (x y : ℤ) : ℤ :=
  tval u v north x y - tval u v south x (y+1)

/-- Number of terms in the partial sum is the distance down from the top. -/
def integrated (X : ℤ → ℤ → ℤ) (R : ℕ) (x : ℤ) (m : ℕ) : ℤ :=
  -(∑ n∈Finset.range m, X x ((R:ℤ) - n))

def stream (X : ℤ → ℤ → ℤ) (R : ℕ) (x y : ℤ) : ℤ :=
  integrated X R x (R-y.toNat)

def centered (X : ℤ → ℤ → ℤ) (R : ℕ) (p : Pt) : ℤ := stream X R p.1 p.2 - p.2

theorem integrated_step (X : ℤ → ℤ → ℤ) (R : ℕ) (x : ℤ) (m : ℕ) :
    integrated X R x (m+1) = integrated X R x m - X x ((R:ℤ)-m) := by
  simp [integrated,Finset.sum_range_succ]; ring

theorem stream_high (X : ℤ → ℤ → ℤ) (R : ℕ) (x y : ℤ) (hi : (R:ℤ) ≤ y) :
    stream X R x y = 0 := by
  have eq : R-y.toNat=0 := by omega
  simp [stream,integrated,eq]

theorem stream_vertical (X : ℤ → ℤ → ℤ) (R : ℕ)
    (above : ∀ x y, (R:ℤ)<y → X x y=0) (x y : ℤ) (hy : 0≤y) :
    stream X R x (y+1)-stream X R x y = X x (y+1) := by
  by_cases cap : y<(R:ℤ)
  · have m : R-y.toNat = (R-(y+1).toNat)+1 := by omega
    have coord : (R:ℤ)-(R-(y+1).toNat:ℕ) = y+1 := by omega
    simp only [stream,m,integrated_step,coord]; ring
  · rw [stream_high X R x (y+1) (by omega),stream_high X R x y (by omega),above x (y+1) (by omega)]
    rfl

theorem stream_horizontal (X Y : ℤ → ℤ → ℤ) (R : ℕ)
    (above : ∀ x y, (R:ℤ)≤y → Y x y=0)
    (balance : ∀ x y : ℤ, 1≤x → x≤R → 1≤y → y≤R →
      X x y - X (x-1) y = Y x (y-1)-Y x y)
    (x y : ℤ) (xl : 1≤x) (xh : x≤R) (yl : 0≤y) :
    stream X R (x-1) y - stream X R x y = Y x y := by
  have sums (m : ℕ) (le : m≤R) :
      integrated X R (x-1) m - integrated X R x m = Y x ((R:ℤ)-m) := by
    induction m with
    | zero => simp [integrated,above]
    | succ m ih =>
      have prev := ih (by omega)
      have flux := balance x ((R:ℤ)-m) xl xh (by omega) (by omega)
      rw [integrated_step,integrated_step]
      have eq : (R:ℤ)-(m+1:ℕ)=((R:ℤ)-m)-1 := by omega
      rw [eq]; linarith
  by_cases yh : y≤(R:ℤ)
  · have sub : (R:ℤ)-(R-y.toNat:ℕ)=y := by omega
    simpa only [stream,sub] using sums (R-y.toNat) (by omega)
  · rw [stream_high _ _ _ _ (by omega),stream_high _ _ _ _ (by omega),above x y (by omega)]
    rfl

theorem finite_centered (X : ℤ → ℤ → ℤ) (R : ℕ) : finiteLevels R (centered X R) := by
  classical
  intro z
  let B : Finset Pt := Finset.Icc 0 (R:ℤ) ×ˢ Finset.Icc 0 (max (R:ℤ) (-z))
  refine ⟨B.filter (fun p => z≤centered X R p),?_⟩
  intro ⟨x,y⟩
  simp only [Finset.mem_filter,B,Finset.mem_product,Finset.mem_Icc,inStrip]
  constructor
  · rintro ⟨⟨h,k⟩,val⟩; exact ⟨⟨h.1,h.2,k.1⟩,val⟩
  · rintro ⟨⟨xl,xh,yl⟩,val⟩
    refine ⟨⟨⟨xl,xh⟩,yl,?_⟩,val⟩
    by_cases h : y≤R
    · exact h.trans (le_max_left _ _)
    · change z ≤ stream X R x y-y at val
      rw [stream_high _ _ _ _ (by omega)] at val
      exact (show y≤ -z by omega).trans (le_max_right _ _)

private theorem noClock {R : ℕ} (u : Cell R → ℕ) {x y : ℤ} (h : ¬inside R (x,y)) :
    extend u (x,y)=0 := by
  have miss : (x,y)∉square R := by
    intro mem
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
    exact h ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,(Finset.mem_Icc.mp hy).1⟩
  simp [extend,miss]

theorem tval_out {R : ℕ} (u v : Cell R → ℕ) (d : Compass) (x y : ℤ) (h : ¬inside R (x,y)) :
    tval (extend u) (extend v) d x y = 0 := by
  rw [tval,noClock u h,noClock v h]
  cases d <;> rfl

private theorem topZero {R : ℕ} (u : Cell R → ℕ) (out : outerEmpty u)
    (x y : ℤ) (h : (R:ℤ)≤y) : extend u (x,y)=0 := by
  by_cases a : (x,y)∈square R
  · have ht := (Finset.mem_Icc.mp (Finset.mem_product.mp a).2).2
    simpa [extend,a] using out ⟨(x,y),a⟩ (Or.inr (show y=(R:ℤ) by omega))
  · simp [extend,a]

theorem currents_high {R : ℕ} {u v : Cell R → ℕ} (uo : outerEmpty u) (vo : outerEmpty v) :
    (∀ x y, (R:ℤ) < y → jx (extend u) (extend v) x y=0) ∧
    (∀ x y, (R:ℤ) ≤ y → jy (extend u) (extend v) x y=0) := by
  have zero (d : Compass) (x y : ℤ) (h : (R:ℤ)≤y) : tval (extend u) (extend v) d x y=0 := by
    rw [tval,topZero u uo _ _ h,topZero v vo _ _ h]
    cases d <;> rfl
  constructor <;> intro x y h
  · rw [jx,zero _ _ _ (by omega),zero _ _ _ (by omega)]; rfl
  · rw [jy,zero _ _ _ h,zero _ _ _ (by omega)]; rfl

theorem currents_balance {R : ℕ} {input u v : Cell R → ℕ}
    (ul : Legal input (arrivals true) u) (us : Stable input (arrivals true) u)
    (vl : Legal input (arrivals false) v) (vs : Stable input (arrivals false) v)
    (x y : ℤ) (xl : 1≤x) (xh : x≤R) (yl : 1≤y) (yh : y≤R) :
    jx (extend u) (extend v) x y - jx (extend u) (extend v) (x-1) y =
    jy (extend u) (extend v) x (y-1) - jy (extend u) (extend v) x y := by
  have p : (x,y)∈square R := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨xl,xh⟩,Finset.mem_Icc.mpr ⟨yl,yh⟩⟩
  have a := Nat.le_antisymm (legalSpent ul ⟨(x,y),p⟩) (us _)
  have b := Nat.le_antisymm (legalSpent vl ⟨(x,y),p⟩) (vs _)
  have c := countDirs true (u ⟨(x,y),p⟩)
  have d := countDirs false (v ⟨(x,y),p⟩)
  simp only [arrivals,forward,backward,if_true,if_false,Bool.false_eq_true] at a b c d
  have eu : extend u (x,y)=u ⟨(x,y),p⟩ := by simp [extend,p]
  have ev : extend v (x,y)=v ⟨(x,y),p⟩ := by simp [extend,p]
  simp [jx,jy,tval,turns,forward,backward,eu,ev]
  omega

end A402155Stream

namespace A402155Stream

open A402155Reflection.Board Compass

private def one (R : ℕ) (side : Bool) (u : Pt → ℕ) (f p : Pt) : ℤ :=
  if inside R p then (if faceMark side (u p) p=f then 1 else 0) else 0

private theorem four_markers (R : ℕ) (side : Bool) (u : Pt → ℕ) (x y : ℤ) :
    markers R side u (x,y) = one R side u (x,y) (x,y) + one R side u (x,y) (x+1,y) +
      one R side u (x,y) (x+1,y+1) + one R side u (x,y) (x,y+1) := by
  classical
  rw [markers,sourceCorners,Finset.sum_filter]
  simp [corners,one]; ring

private def both (R : ℕ) (u v : Pt → ℕ) (f p : Pt) : ℤ :=
  one R true u f p + one R false v f p

private theorem rotorAlgebra (a b : ℕ) (x y : ℤ) :
    let t (d : Compass) := turns true a d-turns false b d
    let marker (f : Pt) := (if faceMark true a (x,y)=f then (1:ℤ) else 0) +
      (if faceMark false b (x,y)=f then 1 else 0)
    t east - t north = marker (ne (x,y)) ∧
    t north - t west = marker (nw (x,y)) ∧
    t west - t south = marker (sw (x,y))-1 ∧
    t south - t east = marker (se (x,y))-1 := by
  have aa := Nat.mod_lt a (by decide : 0<4)
  have bb := Nat.mod_lt b (by decide : 0<4)
  interval_cases i : a%4 <;> interval_cases j : b%4 <;>
    simp [turns,emitted,forward,backward,faceMark,ne,nw,sw,se,i,j] <;> omega

private theorem faceContrib {R : ℕ} (u v : Cell R → ℕ) (x y : ℤ) :
    let t (d : Compass) := tval (extend u) (extend v) d x y
    let mark (f : Pt) := both R (extend u) (extend v) f (x,y)
    let bias : ℤ := if inside R (x,y) then 1 else 0
    t east - t north = mark (ne (x,y)) ∧
    t north - t west = mark (nw (x,y)) ∧
    t west - t south = mark (sw (x,y))-bias ∧
    t south - t east = mark (se (x,y))-bias := by
  by_cases h : inside R (x,y)
  · simpa [tval,both,one,h] using rotorAlgebra (extend u (x,y)) (extend v (x,y)) x y
  · simp [tval_out u v _ _ _ h,both,one,h]

theorem curl_marker {R : ℕ} (u v : Cell R → ℕ) (x y : ℤ) (valid : inStrip R (x,y)) :
    jx (extend u) (extend v) x y - jx (extend u) (extend v) x (y+1) +
    jy (extend u) (extend v) (x+1) y - jy (extend u) (extend v) x y +
    (if x < R then 1 else 0) + (if 0<x then 1 else 0) =
    markers R true (extend u) (x,y) + markers R false (extend v) (x,y) := by
  have bl := (faceContrib u v x y).1
  have br := (faceContrib u v (x+1) y).2.1
  have tr := (faceContrib u v (x+1) (y+1)).2.2.1
  have tl := (faceContrib u v x (y+1)).2.2.2
  have left : inside R (x,y+1) ↔ 0<x := by
    obtain ⟨xl,xh,yl⟩ := valid
    simp_all [inside] <;> omega
  have right : inside R (x+1,y+1) ↔ x < R := by
    obtain ⟨xl,xh,yl⟩ := valid
    simp_all [inside] <;> omega
  simp only [ne,nw,se,sw,Int.add_sub_cancel,both,left,right] at bl br tr tl
  rw [four_markers,four_markers]
  unfold jx jy
  linarith

end A402155Stream

namespace A402155Stream
open Compass A402155Reflection.Board A402155Reflection.LeastAction

private theorem charge_four {R : ℕ} (K : Pt → ℤ) (x y : ℤ) (h : inStrip R (x,y)) :
  charge R K (x,y) =
   (if x<R then K (x,y)-K (x+1,y)+1 else 0) +
   (if 0<x then K (x,y)-K (x-1,y)+1 else 0) +
   (K (x,y)-K (x,y+1)+1) +
   (if 0<y then K (x,y)-K (x,y-1)+1 else 0) := by
  have ⟨xl,xh,yl⟩ := h
  have r : inStrip R (x+1,y) ↔ x<R := by simp only [inStrip]; omega
  have l : inStrip R (x-1,y) ↔ 0<x := by simp only [inStrip]; omega
  have t : inStrip R (x,y+1) := by simp only [inStrip]; omega
  have b : inStrip R (x,y-1) ↔ 0<y := by simp only [inStrip]; omega
  have nx : ¬ x=x-1 := by omega
  have ny : ¬ y=y-1 := by omega
  unfold charge rim
  rw [Finset.sum_filter]
  simp only [Finset.sum_insert (by simp [nx,ny] : ((true,(x,y)) : Edge) ∉
      {(true,(x-1,y)),(false,(x,y)),(false,(x,y-1))}),
    Finset.sum_insert (by simp [nx,ny] : ((true,(x-1,y)) : Edge) ∉ {(false,(x,y)),(false,(x,y-1))}),
    Finset.sum_insert (by simp [nx,ny] : ((false,(x,y)) : Edge) ∉ {(false,(x,y-1))}),Finset.sum_singleton]
  simp [edgeTip,other,h,r,l,t,b,nx,ny]; ring

private theorem charge_curl {R : ℕ} (X Y : ℤ → ℤ → ℤ)
    (hori : ∀ x y : ℤ, 1≤x → x≤R → 0≤y → stream X R (x-1) y - stream X R x y = Y x y)
    (vert : ∀ x y : ℤ, 0≤y → stream X R x (y+1)-stream X R x y = X x (y+1))
    (floor : ∀ x, X x 0=0) (left : ∀ y, Y 0 y=0) (right : ∀ y, Y ((R:ℤ)+1) y=0)
    (x y : ℤ) (valid : inStrip R (x,y)) :
    charge R (centered X R) (x,y) =
    X x y - X x (y+1) + Y (x+1) y - Y x y +
      (if x < R then 1 else 0) + (if 0<x then 1 else 0) + 2 := by
  obtain ⟨xl,xh,yl⟩ := valid
  rw [charge_four _ _ _ ⟨xl,xh,yl⟩]
  simp only [centered]
  have rightTerm :
     (if x<R then stream X R x y - y - (stream X R (x+1) y - y) + 1 else 0) =
       Y (x+1) y + (if x<R then 1 else 0) := by
    by_cases h : x<R
    · have eq := hori (x+1) y (by omega) (by omega) yl
      simp only [Int.add_sub_cancel] at eq
      simp [h]; omega
    · have eq : x=(R:ℤ) := by omega
      simp [h,eq,right]
  have leftTerm :
     (if 0<x then stream X R x y-y - (stream X R (x-1) y-y) + 1 else 0) =
       -Y x y + (if 0<x then 1 else 0) := by
    by_cases h : 0<x
    · have eq := hori x y (by omega) xh yl
      simp [h]; omega
    · have eq : x=0 := by omega
      simp [h,eq,left]
  have bottomTerm :
     (if 0<y then stream X R x y-y - (stream X R x (y-1)-(y-1)) + 1 else 0) =
       X x y := by
    by_cases h : 0<y
    · have eq := vert x (y-1) (by omega)
      simp only [Int.sub_add_cancel] at eq
      simp [h]; omega
    · have eq : y=0 := by omega
      simp [h,eq,floor]
  rw [rightTerm,leftTerm,bottomTerm]
  have topTerm := vert x y yl
  omega

theorem native_charge {R : ℕ} {input u v : Cell R → ℕ}
    (ul : Legal input (arrivals true) u) (us : Stable input (arrivals true) u) (uo : outerEmpty u)
    (vl : Legal input (arrivals false) v) (vs : Stable input (arrivals false) v) (vo : outerEmpty v)
    (x y : ℤ) (valid : inStrip R (x,y)) :
    charge R (centered (jx (extend u) (extend v)) R) (x,y) =
    jx (extend u) (extend v) x y - jx (extend u) (extend v) x (y+1) +
    jy (extend u) (extend v) (x+1) y - jy (extend u) (extend v) x y +
      (if x < R then 1 else 0) + (if 0<x then 1 else 0) + 2 := by
  obtain ⟨xa,ya⟩ := currents_high uo vo
  apply charge_curl _ _ (stream_horizontal _ _ R ya (currents_balance ul us vl vs))
    (stream_vertical _ R xa) _ _ _ x y valid
  · intro i; unfold jx
    rw [tval_out u v _ _ _ (by simp [inside]), tval_out u v _ _ _ (by simp [inside])]; rfl
  · intro j; unfold jy
    rw [tval_out u v _ _ _ (by simp [inside]), tval_out u v _ _ _ (by simp [inside])]; rfl
  · intro j; unfold jy
    rw [tval_out u v _ _ _ (by simp [inside]), tval_out u v _ _ _ (by simp [inside])]; rfl

end A402155Stream

namespace A402155Full
open OMA.S_oeis_a402155 A402155Work A402155Flux A402155Reflection.Sinks
open A402155Reflection.Board A402155Reflection.LeastAction

/-- Each floor landing resets the walk to the source at the next tick. -/
private theorem fullStep (t : ℕ) {x y : ℤ} (high : 0<y) :
    marker (atSite (x,y) (t+1)) =
      marker ((x,y)=((0,1):Site) ∧ atAxis t) +
      marker (leaves (x,y+1) 0 t) + marker (leaves (x-1,y) 1 t) +
      (if 1<y then marker (leaves (x,y-1) 2 t) else 0) + marker (leaves (x+1,y) 3 t) := by
  have height := altitude t
  have act : (st (t+1)).pos = if (st t).pos.2=0 then (0,1) else (st t).pos+dir (phase t) := by
    rw [evolution]; simp only [step,phase,dir,Nat.mod_mod]; split <;> rfl
  obtain ⟨X,Y,xy⟩ : ∃ X Y : ℤ, (st t).pos=(X,Y) := ⟨_,_,rfl⟩
  have cap : phase t<4 := Nat.mod_lt _ (by decide)
  simp only [leaves,atAxis,atSite,act,xy,Prod.ext_iff] at *
  generalize phase t=k at *
  interval_cases k <;> by_cases hY : Y=0 <;> by_cases highY : 1<y <;>
    simp [dir,marker,hY,highY,eq_comm] <;> (try split_ifs) <;> omega

/-- Native conservation at every positive-height site, including the source.
At time zero one chip is present before any departures. -/
theorem nativeBalance {x y : ℤ} (high : 0<y) (T : ℕ) :
    (if (x,y)=((0,1):Site) then 1+Nat.count atAxis T else 0) + incoming x y T =
    odo (x,y) T + marker (atSite (x,y) T) := by
  induction T with
  | zero =>
    have base : atSite (x,y) 0 ↔ (x,y)=((0,1):Site) := by change ((0,1):Site)=(x,y) ↔ _; exact eq_comm
    simp [incoming,flux,odo,marker,base]
  | succ t ih =>
    have step := fullStep t (x:=x) high
    simp only [incoming,flux,odo,Nat.count_succ] at ih ⊢
    unfold marker at step ih ⊢
    by_cases isSource : (x,y)=((0,1):Site) <;> by_cases atFloor : atAxis t <;>
      by_cases above : 1<y <;> simp only [isSource,atFloor,above,
        and_true,and_false,if_true,if_false] at ih step ⊢ <;> omega

/-- The square-coordinate source is (B,1); the sign selects the rotor order. -/
def physical (side : Bool) (B : ℕ) (v : Site) : Site :=
  ((if side then v.1-(B:ℤ) else (B:ℤ)-v.1),v.2)

def clock (side : Bool) (B T : ℕ) (v : Cell (2*B)) : ℕ := odo (physical side B v) T

def input (B T : ℕ) (v : Cell (2*B)) : ℕ :=
  if v.val=((B:ℤ),1) then 1+Nat.count atAxis T else 0

private theorem extendsFull {B t : ℕ} (side : Bool) (pad : t+2≤B) (v : Site)
    (positive : 0<v.2) : extend (clock side B t) v = odo (physical side B v) t := by
  unfold extend
  split
  · rfl
  · rename_i outside
    change 0=Nat.count (atSite (physical side B v)) t
    rw [Nat.count_eq_card_filter_range,eq_comm,Finset.card_eq_zero]
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false,not_and]
    intro il here
    apply outside
    have ⟨lo,hi,top⟩ := coordinateBound i
    have eq : (st i).pos=physical side B v := here
    rw [eq] at lo hi top
    cases side <;> simp only [physical,Bool.false_eq_true,if_false,if_true] at lo hi top <;>
      apply Finset.mem_product.mpr <;>
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by push_cast; omega⟩,
        Finset.mem_Icc.mpr ⟨by omega,by push_cast; omega⟩⟩

private theorem transferFull {B t : ℕ} (side : Bool) (pad : t+2≤B) (v : Site)
    (positive : 0<v.2) (k : ℕ) (small : k<4) :
    emitted k (extend (clock side B t) v) = flux (physical side B v) k t := by
  rw [extendsFull side pad v positive,fluxFormula (physical side B v) positive.ne' k small]; rfl

theorem floorClock (side : Bool) {B T : ℕ} (pad : T+2≤B) (m : ℤ) :
    emitted 0 (extend (clock side B T) ((B:ℤ)+m,1)) =
      flux ((if side then m else -m),1) 0 T := by
  rw [transferFull side pad ((B:ℤ)+m,1) (show (0:ℤ)<1 by decide) 0 (by decide)]
  cases side <;> simp [physical]

private theorem arrivalsFull (side : Bool) {B t : ℕ} (pad : t+2≤B) (v : Cell (2*B)) :
    arrivals side (clock side B t) v = incoming (physical side B v).1 v.val.2 t := by
  let x := v.val.1
  let y := v.val.2
  have yp : 0<y := (Finset.mem_Icc.mp (Finset.mem_product.mp v.property).2).1
  have fsmall : forward side<4 := by cases side <;> decide
  have bsmall : backward side<4 := by cases side <;> decide
  have lower : emitted 2 (extend (clock side B t) (x,y-1)) =
      if 1<y then flux (physical side B (x,y-1)) 2 t else 0 := by
    split
    · exact transferFull side pad _ (by change 0<y-1; omega) _ (by decide)
    · rename_i low
      have outside : (x,y-1)∉square (2*B) := by
        intro h; have := (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).1
        change 1≤y-1 at this; omega
      simp [extend,outside,emitted]
  change emitted 0 (extend _ (x,y+1)) + emitted (forward side) (extend _ (x-1,y)) +
    emitted 2 (extend _ (x,y-1)) + emitted (backward side) (extend _ (x+1,y)) = _
  rw [transferFull side pad _ (show 0<y+1 by omega) _ (by decide),
    transferFull side pad (x-1,y) yp _ fsmall,lower,transferFull side pad (x+1,y) yp _ bsmall]
  change _ = incoming (if side then x-(B:ℤ) else (B:ℤ)-x) y t
  cases side <;> simp only [physical,forward,backward,incoming,if_true,if_false,Bool.false_eq_true] <;>
    simp only [show x-1-(B:ℤ)=x-B-1 by omega,show x+1-(B:ℤ)=x-B+1 by omega,
      show (B:ℤ)-(x-1)=B-x+1 by omega,show (B:ℤ)-(x+1)=B-x-1 by omega] <;> omega

theorem onBoard (side : Bool) {B t : ℕ} (pad : t+2≤B) (v : Cell (2*B)) :
    input B t v + arrivals side (clock side B t) v =
      clock side B t v + marker (atSite (physical side B v) t) := by
  rw [arrivalsFull side pad]
  have base := nativeBalance (x:=(physical side B v).1)
    (y:=v.val.2) (Finset.mem_Icc.mp (Finset.mem_product.mp v.property).2).1 t
  have center : (physical side B v).1=0 ↔ v.val.1=(B:ℤ) := by cases side <;> simp [physical] <;> omega
  have source : ((physical side B v).1,v.val.2)=((0,1):Site) ↔ v.val=((B:ℤ),1) := by
    simp only [Prod.ext_iff,center]
  unfold input
  by_cases hit : v.val=((B:ℤ),1)
  · rw [if_pos hit]
    rw [if_pos (source.mpr hit)] at base
    exact base
  · rw [if_neg hit]
    rw [if_neg (fun h => hit (source.mp h))] at base
    exact base

private theorem physicalInjective (side : Bool) (B : ℕ) : Function.Injective (physical side B) := by
  rintro ⟨x,y⟩ ⟨w,z⟩ h; cases side <;> simpa [physical] using h

private theorem inputTime {B t T : ℕ} (ht : t≤T) (v : Cell (2*B)) : input B t v ≤ input B T v := by
  unfold input; split
  · exact Nat.add_le_add_left (Nat.count_monotone _ ht) _
  · rfl

private theorem legalFull (side : Bool) {B T : ℕ} (pad : T+2≤B) (t : ℕ) (ht : t≤T) :
    Legal (input B T) (arrivals side) (clock side B t) := by
  induction t with
  | zero => exact .empty
  | succ t ih =>
    have old := ih (by omega)
    by_cases inside : ∃ v : Cell (2*B), atSite (physical side B v) t
    · obtain ⟨v,here⟩ := inside
      have step : clock side B (t+1)=fire (clock side B t) v := by
        funext w
        have iff : atSite (physical side B w) t ↔ w=v := by
          constructor
          · intro h; exact Subtype.ext (physicalInjective side B (h.symm.trans here))
          · rintro rfl; exact here
        simp [clock,odo,Nat.count_succ,fire,iff]
      rw [step]
      apply Legal.step old
      have balance := onBoard side (t:=t) (by omega) v
      have bound := inputTime (B:=B) (t:=t) (T:=T) (by omega) v
      simp [marker,here] at balance
      omega
    · have same : clock side B (t+1)=clock side B t := by
        funext v
        have miss : ¬atSite (physical side B v) t := fun h => inside ⟨v,h⟩
        simp [clock,odo,Nat.count_succ,miss]
      rwa [same]

/-- At a completed native landing the physical full-board clock is a legal,
stable odometer with an unused outer rim. -/
theorem completedClocks (side : Bool) {B T : ℕ} (pad : T+2≤B) (done : atAxis T) :
    Legal (input B T) (arrivals side) (clock side B T) ∧
    Stable (input B T) (arrivals side) (clock side B T) ∧ outerEmpty (clock side B T) := by
  refine ⟨legalFull side pad _ le_rfl,?_,?_⟩
  · intro v
    have miss : ¬atSite (physical side B v) T := by
      intro here
      have same := congrArg Prod.snd here
      have high := (Finset.mem_Icc.mp (Finset.mem_product.mp v.property).2).1
      change (st T).pos.2 = v.val.2 at same
      change (st T).pos.2=0 at done
      omega
    simpa [marker,miss] using (onBoard side pad v).le
  · intro v edge
    change Nat.count (atSite (physical side B v)) T=0
    rw [Nat.count_eq_card_filter_range,Finset.card_eq_zero]
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false,not_and]
    intro il here
    have ⟨lo,hi,top⟩ := coordinateBound i
    change (st i).pos=physical side B v at here
    rw [here] at lo hi top
    push_cast at edge
    cases side <;> simp [physical] at lo hi top <;> omega

end A402155Full

namespace A402155Landing
open OMA.S_oeis_a402155 A402155Work A402155Flux A402155Reflection.Sinks

private theorem countNext (N : ℕ) (m : ℤ) :
    c (N+1) m = c N m + if a (N+1)=m then 1 else 0 := by
  have extend : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold c
  rw [extend]
  by_cases hit : a (N+1)=m <;> simp [Finset.filter_insert, hit]

/-- Counting native landings by clock or by their one-based walker indices gives the same count. -/
private theorem clockCount (t : ℕ) (m : ℤ) :
    Nat.count (fun i => atAxis i ∧ (st i).pos.1=m) t = c (Nat.count atAxis t) m := by
  induction t with
  | zero => simp [c]
  | succ t ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases landed : atAxis t
    · simp only [landed, true_and, if_true, countNext, landingIndex t landed]
    · simp [landed]

/-- A completed clock records every southward departure into the singleton column. -/
theorem columnFlux (T : ℕ) (m : ℤ) :
    c (Nat.count atAxis (T+1)) m = flux (m,1) 0 T := by
  rw [←clockCount]
  simpa only [Finset.mem_singleton, Finset.sum_singleton] using floorFlux {m} T

/-- A missing walker has landing coordinate zero. Its contribution cancels in the reflected pair. -/
theorem officialOfFlux (bound : ∀ T, atAxis T → ∀ m : ℤ,
    |(flux (m,1) 0 T : ℤ) - (flux (-m,1) 0 T : ℤ)| ≤ 1) : OMA.R_oeis_a402155_R1.H1 := by
  intro N m
  induction N with
  | zero => simp [c]
  | succ N ih =>
    let T := Nat.nth atAxis N
    by_cases missing : T=0
    · have value : a (N+1)=0 := by
        change (st (Nat.nth atAxis (N+1-1))).pos.1=0
        rw [Nat.add_sub_cancel, show Nat.nth atAxis N=0 from missing]
        rfl
      by_cases origin : m=0
      · simp [origin]
      · simpa [countNext, value, Ne.symm origin, origin] using ih
    · have hit : atAxis T := Nat.nth_mem_of_ne_zero missing
      have number : Nat.count atAxis T=N :=
        Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero missing)
      have doneCount : Nat.count atAxis (T+1)=N+1 := by rw [Nat.count_succ, if_pos hit, number]
      have cmp := bound T hit m
      rwa [←columnFlux, ←columnFlux, doneCount] at cmp

end A402155Landing

namespace A402155Stream
open A402155Reflection.Board A402155Reflection.LeastAction A402155Reflection.QuarterMass
open Compass

/-- For opposite cyclic rotor orders and the same input, the bottom losses
differ by at most one at each individual column of the board. -/
theorem floorGradient {R : ℕ} {input u v : Cell R → ℕ}
    (ul : Legal input (arrivals true) u) (us : Stable input (arrivals true) u) (uo : outerEmpty u)
    (vl : Legal input (arrivals false) v) (vs : Stable input (arrivals false) v) (vo : outerEmpty v)
    (x : ℤ) (left : 1≤x) (right : x≤R) :
    |(emitted 0 (extend u (x,1)) : ℤ) - (emitted 0 (extend v (x,1)) : ℤ)|≤1 := by
  let X:=jx (extend u) (extend v)
  let Y:=jy (extend u) (extend v)
  let K:=centered X R
  have equation (f : Pt) (inside : inStrip R f) :
      charge R K f=markers R true (extend u) f+markers R false (extend v) f+2 := by
    obtain ⟨i,j⟩:=f
    rw [native_charge ul us uo vl vs vo _ _ inside,curl_marker u v i j inside]
  let edge : Edge:=(true,(x-1,0))
  have first : inStrip R edge.2 := by dsimp [inStrip,edge];omega
  have second : inStrip R (edgeTip edge) := by dsimp [edge,edgeTip,inStrip];omega
  have bound:=boardGradient ul us uo vl vs vo equation (finite_centered X R) first second
  change |centered X R (x-1+1,0)-centered X R (x-1,0)|≤1 at bound
  simp only [sub_add_cancel,centered,sub_zero] at bound
  have horizontal:=stream_horizontal X Y R (currents_high uo vo).2 (currents_balance ul us vl vs)
    x 0 left right (by decide)
  have unused : tval (extend u) (extend v) north x 0=0 := tval_out u v _ _ _ (by simp [inside])
  have floor : Y x 0=0-((emitted 0 (extend u (x,1)) : ℤ)-(emitted 0 (extend v (x,1)) : ℤ)) := by
    change tval _ _ north x 0 - tval _ _ south x (0+1)=_
    rw [unused]; rfl
  rw [floor] at horizontal
  rw [abs_le] at bound ⊢
  omega

end A402155Stream

namespace A402155Symmetry
open OMA.S_oeis_a402155 A402155Work A402155Flux A402155Full

theorem landingDiscrepancy : OMA.R_oeis_a402155_R1.H1 := by
  apply A402155Landing.officialOfFlux
  intro T done m
  let B:=T+m.natAbs+3
  have pad : T+2≤B := by dsimp [B];omega
  obtain ⟨el,es,eo⟩:=completedClocks true pad done
  obtain ⟨wl,ws,wo⟩:=completedClocks false pad done
  have radius : -|m| ≤ m ∧ m ≤ |m| := abs_le.mp le_rfl
  have left : 1≤(B:ℤ)+m := by dsimp [B];push_cast;omega
  have right : (B:ℤ)+m≤((2*B:ℕ):ℤ) := by dsimp [B];push_cast;omega
  have grad:=A402155Stream.floorGradient el es eo wl ws wo ((B:ℤ)+m) left right
  rwa [floorClock true pad m,floorClock false pad m] at grad

end A402155Symmetry

theorem OMA.solution : OMA.R_oeis_a402155_R1.H1 := by
  exact A402155Symmetry.landingDiscrepancy
