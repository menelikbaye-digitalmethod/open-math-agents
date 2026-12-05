import OMAStatements.S_oeis_a322041
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! # The quotient of the triangular grid by n times its lattice

In the Eisenstein basis 1,ω the six unit displacements are
±(1,0), ±(0,1), ±(1,1). Sort the two coordinate residues as a≤b.
The gaps around the cyclically ordered residues 0,a,b have lengths
a, b−a, n−b. The graph distance from the origin is n minus the
largest gap.
-/

namespace Conjectures.Eisenstein
abbrev Vertex (m : ℕ) := Fin (m+1) × Fin (m+1)
def up (a : Fin (m+1)) : Fin (m+1) := ⟨if a.val=m then 0 else a.val+1,by split <;> omega⟩
def down (a : Fin (m+1)) : Fin (m+1) := ⟨if a.val=0 then m else a.val-1,by split <;> omega⟩
@[simp] theorem up_down (a : Fin (m+1)) : up (down a)=a := by
  apply Fin.ext
  simp only [up,down]
  split_ifs <;> omega

def forward (p q : Vertex m) : Prop :=
  q=(up p.1,p.2) ∨ q=(p.1,up p.2) ∨ q=(up p.1,up p.2)
def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj p q := p≠q ∧ (forward p q ∨ forward q p)
  symm := by constructor; rintro p q ⟨h,s⟩; exact ⟨h.symm,s.symm⟩
  loopless := by constructor; simp

def sortedRad (n a b : ℕ) := n-max a (max (b-a) (n-b))
def rad (m : ℕ) (p : Vertex m) := sortedRad (m+1) (min p.1.val p.2.val) (max p.1.val p.2.val)
theorem rad_swap (p : Vertex m) : rad m p.swap=rad m p := by simp [rad,min_comm,max_comm]
theorem rad_sorted {a b : Fin (m+1)} (h : a.val≤b.val) :
    rad m (a,b)=sortedRad (m+1) a.val b.val := by simp [rad,h]
theorem rad_reversed {a b : Fin (m+1)} (h : b.val≤a.val) :
    rad m (a,b)=sortedRad (m+1) b.val a.val := by simp [rad,min_eq_right h,max_eq_left h]

def gaps (n a b c : ℕ) := n-max a (max b c)

private theorem close_max {a b c x y z : ℕ} (h₁ : a≤x+1) (h₂ : b≤y+1) (h₃ : c≤z+1) :
    max a (max b c)≤max x (max y z)+1 := by
  rw [←max_add_add_right,←max_add_add_right]
  exact max_le_max h₁ (max_le_max h₂ h₃)

private theorem close_gaps {n a b c x y z : ℕ} (h₁ : a≤x+1 ∧ x≤a+1)
    (h₂ : b≤y+1 ∧ y≤b+1) (h₃ : c≤z+1 ∧ z≤c+1) :
    gaps n a b c≤gaps n x y z+1 ∧ gaps n x y z≤gaps n a b c+1 := by
  have u := close_max h₁.1 h₂.1 h₃.1
  have v := close_max h₁.2 h₂.2 h₃.2
  unfold gaps
  omega

private theorem rotate (n a b c : ℕ) : gaps n a b c=gaps n b c a := by simp [gaps,max_left_comm,max_comm]

private theorem change_one (a b : Fin (m+1)) :
    rad m (a,b)≤rad m (up a,b)+1 ∧ rad m (up a,b)≤rad m (a,b)+1 := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases w : a.val=m
  · have z : (up a).val=0 := by simp [up,w]
    rw [rad_reversed (show b.val≤a.val by omega),rad_sorted (show (up a).val≤b.val by omega)]
    change gaps _ _ _ _≤gaps _ _ _ _+1 ∧ gaps _ _ _ _≤gaps _ _ _ _+1
    rw [rotate (m+1) (up a).val]
    apply close_gaps <;> omega
  · have z : (up a).val=a.val+1 := by simp [up,w]
    rcases Nat.lt_or_ge a.val b.val with h|h
    · rw [rad_sorted h.le,rad_sorted (show (up a).val≤b.val by omega)]
      apply close_gaps <;> omega
    · rw [rad_reversed h,rad_reversed (show b.val≤(up a).val by omega)]
      apply close_gaps <;> omega

private theorem change_pair_sorted (a b : Fin (m+1)) (h : a.val≤b.val) :
    rad m (a,b)≤rad m (up a,up b)+1 ∧ rad m (up a,up b)≤rad m (a,b)+1 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [rad_sorted h]
  by_cases w : b.val=m
  · have v : (up b).val=0 := by simp [up,w]
    rw [rad_reversed (show (up b).val≤(up a).val by omega)]
    by_cases u : a.val=m
    · have z : (up a).val=0 := by simp [up,u]
      simp only [sortedRad,u,w,z,Nat.sub_zero,Nat.sub_self,Nat.zero_max]
      omega
    · have z : (up a).val=a.val+1 := by simp [up,u]
      change gaps _ _ _ _≤gaps _ _ _ _+1 ∧ gaps _ _ _ _≤gaps _ _ _ _+1
      rw [rotate (m+1) (up b).val]
      apply close_gaps <;> omega
  · have v : (up b).val=b.val+1 := by simp [up,w]
    have z : (up a).val=a.val+1 := by simp [up,show a.val≠m by omega]
    rw [rad_sorted (show (up a).val≤(up b).val by omega)]
    apply close_gaps <;> omega

private theorem change_both (a b : Fin (m+1)) :
    rad m (a,b)≤rad m (up a,up b)+1 ∧ rad m (up a,up b)≤rad m (a,b)+1 := by
  rcases le_total a.val b.val with h|h
  · exact change_pair_sorted a b h
  · rw [←rad_swap (a,b),←rad_swap (up a,up b)]
    exact change_pair_sorted b a h

private theorem changed {p q : Vertex m} (h : forward p q) :
    rad m p≤rad m q+1 ∧ rad m q≤rad m p+1 := by
  rcases p with ⟨a,b⟩
  rcases h with rfl|rfl|rfl
  · exact change_one a b
  · rw [←rad_swap (a,b),←rad_swap (a,up b)]
    exact change_one b a
  · exact change_both a b

theorem lipschitz {p q : Vertex m} (h : (graph m).Adj p q) : rad m p≤rad m q+1 := by
  rcases h.2 with h|h
  · exact (changed h).1
  · exact (changed h).2

end Conjectures.Eisenstein

/-! # Shortest walks on the Eisenstein torus -/

namespace Conjectures.Eisenstein
private theorem smaller_sorted (a b : Fin (m+1)) (h : a.val≤b.val) (hp : 0<rad m (a,b)) :
    ∃ q : Vertex m, (forward (a,b) q ∨ forward q (a,b)) ∧ rad m q<rad m (a,b) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [rad_sorted h] at hp ⊢
  by_cases x : max a.val (max (b.val-a.val) (m+1-b.val))=m+1-b.val
  · by_cases e : a=b
    · subst b
      refine ⟨(down a,down a),Or.inr (Or.inr (Or.inr (by simp))),?_⟩
      rw [rad_sorted le_rfl]
      simp only [sortedRad,down] at *
      split_ifs <;> omega
    · refine ⟨(a,down b),Or.inr (Or.inr (Or.inl (by simp))),?_⟩
      have lt : a.val<b.val := lt_of_le_of_ne h (fun t => e (Fin.ext t))
      rw [rad_sorted (show a.val≤(down b).val by simp only [down]; split <;> omega)]
      simp only [sortedRad,down] at *
      split_ifs <;> omega
  by_cases y : max a.val (max (b.val-a.val) (m+1-b.val))=a.val
  · by_cases e : a=b
    · subst b
      refine ⟨(up a,up a),Or.inl (Or.inr (Or.inr rfl)),?_⟩
      rw [rad_sorted le_rfl]
      simp only [up,sortedRad] at *
      split_ifs <;> omega
    · refine ⟨(up a,b),Or.inl (Or.inl rfl),?_⟩
      have lt : a.val<b.val := lt_of_le_of_ne h (fun t => e (Fin.ext t))
      rw [rad_sorted (show (up a).val≤b.val by simp only [up]; split <;> omega)]
      simp only [up,sortedRad] at *
      split_ifs <;> omega
  · by_cases z : a.val=0
    · refine ⟨(a,up b),Or.inl (Or.inr (Or.inl rfl)),?_⟩
      rw [rad_sorted (show a.val≤(up b).val by omega)]
      simp only [up,sortedRad] at *
      split_ifs <;> omega
    · refine ⟨(down a,b),Or.inr (Or.inl (by simp)),?_⟩
      rw [rad_sorted (show (down a).val≤b.val by simp only [down,if_neg z]; omega)]
      simp only [down,if_neg z,sortedRad] at *
      omega


private theorem forward_swap {p q : Vertex m} (h : forward p q) : forward p.swap q.swap := by
  rcases p with ⟨a,b⟩
  rcases h with rfl|rfl|rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

private theorem smaller (p : Vertex m) (h : 0<rad m p) :
    ∃ q, (graph m).Adj p q ∧ rad m q<rad m p := by
  have step (p : Vertex m) (hp : p.1.val≤p.2.val) (hh : 0<rad m p) :
      ∃ q, (forward p q ∨ forward q p) ∧ rad m q<rad m p := smaller_sorted p.1 p.2 hp hh
  rcases le_total p.1.val p.2.val with hs|hs
  · obtain ⟨q,hq,lt⟩ := step p hs h
    exact ⟨q,⟨fun eq => by subst q; omega,hq⟩,lt⟩
  · obtain ⟨q,hq,lt⟩ := step p.swap hs (by simpa only [rad_swap] using h)
    rw [rad_swap] at lt
    refine ⟨q.swap,⟨?_,?_⟩,by simpa only [rad_swap] using lt⟩
    · intro e
      rw [e,rad_swap] at lt
      omega
    · simpa only [Prod.swap_swap] using hq.imp forward_swap forward_swap

def origin (m : ℕ) : Vertex m := (0,0)
theorem origin_rad (m : ℕ) : rad m (origin m)=0 := by simp [origin,rad,sortedRad]
theorem eq_origin {p : Vertex m} (h : rad m p=0) : p=origin m := by
  rcases p with ⟨a,b⟩
  have ha := a.isLt
  have hb := b.isLt
  simp only [rad,sortedRad] at h
  apply Prod.ext
  · apply Fin.ext; change a.val=0; omega
  · apply Fin.ext; change b.val=0; omega

theorem walking (p : Vertex m) : ∃ w : (graph m).Walk p (origin m), w.length=rad m p := by
  generalize he : rad m p=n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases z : rad m p=0
    · obtain rfl := eq_origin z
      exact ⟨.nil,by simpa only [origin_rad,SimpleGraph.Walk.length_nil] using he⟩
    obtain ⟨q,hq,lt⟩ := smaller p (by omega)
    obtain ⟨w,hw⟩ := ih _ (show rad m q<n by omega) q rfl
    have hl := lipschitz hq
    exact ⟨.cons hq w,by simp only [SimpleGraph.Walk.length_cons,hw]; omega⟩

private theorem walk_bound {p q : Vertex m} (w : (graph m).Walk p q) :
    rad m p≤w.length+rad m q := by
  induction w with
  | nil => simp
  | cons ha w ih =>
    have := lipschitz ha
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem distance (p : Vertex m) : (graph m).dist (origin m) p=rad m p := by
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := walking p
  apply le_antisymm (hw ▸ (graph m).dist_le w)
  obtain ⟨v,hv⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
    (show (graph m).Reachable p (origin m) from ⟨w⟩)
  simpa only [hv,origin_rad,add_zero] using walk_bound v

end Conjectures.Eisenstein

/-! # Counting points with three positive cyclic gaps

For a strict interior point 0<a<b<n, the gaps are a,b−a,n−b.
Give ties for the largest gap to the first of the three positions.
Each resulting class is parametrized by one integer in an interval.
-/

namespace Conjectures.Eisenstein
open Finset

def inside (n h : ℕ) : Finset (ℕ×ℕ) :=
  ((range n) ×ˢ (range n)).filter fun (a,b) => 0<a ∧ a<b ∧ max a (max (b-a) (n-b))=h

def window (k a b : ℕ) := Icc (max 1 (k-b)) (min a (k-1))

private theorem in_window {k a b t : ℕ} (hk : 0<k) :
    t∈window k a b ↔ 0<t ∧ t<k ∧ t≤a ∧ k-t≤b := by
  simp only [window,mem_Icc]
  omega

def gapIndex (h : ℕ) (p : ℕ×ℕ) := if p.1=h then 0 else if p.2-p.1=h then 1 else 2
def piece (k h j : ℕ) := (inside (k+h) h).filter fun p => gapIndex h p=j

private theorem max_gaps (a b c h : ℕ) :
    max a (max b c)=h ↔ a≤h ∧ b≤h ∧ c≤h ∧ (a=h ∨ b=h ∨ c=h) := by
  rcases le_total b c with e|e
  · rw [max_eq_right e]
    rcases le_total a c with f|f
    · rw [max_eq_right f]; omega
    · rw [max_eq_left f]; omega
  · rw [max_eq_left e]
    rcases le_total a b with f|f
    · rw [max_eq_right f]; omega
    · rw [max_eq_left f]; omega

private theorem mem_zero (k h a b : ℕ) :
    (a,b)∈piece k h 0 ↔ 0<a ∧ a<b ∧ b<k+h ∧ a=h ∧ b-a≤h ∧ k+h-b≤h := by
  simp only [piece,inside,mem_filter,mem_product,mem_range,gapIndex,max_gaps]
  split_ifs <;> simp_all <;> omega

private theorem mem_one (k h a b : ℕ) :
    (a,b)∈piece k h 1 ↔ 0<a ∧ a<b ∧ b<k+h ∧ a<h ∧ b-a=h ∧ k+h-b≤h := by
  simp only [piece,inside,mem_filter,mem_product,mem_range,gapIndex,max_gaps]
  split_ifs <;> simp_all <;> omega

private theorem mem_two (k h a b : ℕ) :
    (a,b)∈piece k h 2 ↔ 0<a ∧ a<b ∧ b<k+h ∧ a<h ∧ b-a<h ∧ k+h-b=h := by
  simp only [piece,inside,mem_filter,mem_product,mem_range,gapIndex,max_gaps]
  split_ifs <;> simp_all <;> omega

theorem inside_card {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    (inside (k+h) h).card=(window k h h).card+(window k (h-1) h).card+
      (window k (h-1) (h-1)).card := by
  have c₀ : (piece k h 0).card=(window k h h).card := by
    apply card_nbij' (fun p => p.2-p.1) (fun t => (h,h+t))
    · rintro ⟨a,b⟩ hp
      apply (in_window hk).mpr
      obtain ⟨_,_,_,_,_,_⟩ := (mem_zero ..).mp hp
      dsimp; omega
    · intro t ht
      obtain ⟨_,_,_,_⟩ := (in_window hk).mp ht
      apply (mem_zero ..).mpr
      omega
    · rintro ⟨a,b⟩ hp
      obtain ⟨_,_,_,_,_,_⟩ := (mem_zero ..).mp hp
      apply Prod.ext <;> dsimp <;> omega
    · intro t _; dsimp; omega
  have c₁ : (piece k h 1).card=(window k (h-1) h).card := by
    apply card_nbij' Prod.fst (fun t => (t,t+h))
    · rintro ⟨a,b⟩ hp
      apply (in_window hk).mpr
      obtain ⟨_,_,_,_,_,_⟩ := (mem_one ..).mp hp
      dsimp; omega
    · intro t ht
      obtain ⟨_,_,_,_⟩ := (in_window hk).mp ht
      apply (mem_one ..).mpr
      omega
    · rintro ⟨a,b⟩ hp
      obtain ⟨_,_,_,_,_,_⟩ := (mem_one ..).mp hp
      apply Prod.ext <;> dsimp <;> omega
    · intro t _; rfl
  have c₂ : (piece k h 2).card=(window k (h-1) (h-1)).card := by
    apply card_nbij' Prod.fst (fun t => (t,k))
    · rintro ⟨a,b⟩ hp
      apply (in_window hk).mpr
      obtain ⟨_,_,_,_,_,_⟩ := (mem_two ..).mp hp
      dsimp; omega
    · intro t ht
      obtain ⟨_,_,_,_⟩ := (in_window hk).mp ht
      apply (mem_two ..).mpr
      omega
    · rintro ⟨a,b⟩ hp
      obtain ⟨_,_,_,_,_,_⟩ := (mem_two ..).mp hp
      apply Prod.ext <;> dsimp <;> omega
    · intro t _; rfl
  have eq := card_eq_sum_card_fiberwise (s:=inside (k+h) h) (t:=range 3) (f:=gapIndex h)
    (fun p _ => by simp only [mem_range,gapIndex]; split_ifs <;> decide)
  simp only [sum_range_succ,sum_range_zero,zero_add] at eq
  exact eq.trans (congrArg₂ (·+·) (congrArg₂ (·+·) c₀ c₁) c₂)

end Conjectures.Eisenstein

/-! # Axis and interior contributions to a coordination shell -/

namespace Conjectures.Eisenstein
open Finset

def raw (n : ℕ) (p : ℕ×ℕ) := sortedRad n (min p.1 p.2) (max p.1 p.2)
def shell (n k : ℕ) := ((range n) ×ˢ (range n)).filter fun p => raw n p=k
def axis (n k : ℕ) := (Ico 1 n).filter fun t => min t (n-t)=k
def which (p : ℕ×ℕ) := if p.1=0 then 0 else if p.2=0 then 1 else if p.1=p.2 then 2
    else if p.1<p.2 then 3 else 4
def sector (n k i : ℕ) := (shell n k).filter fun p => which p=i

private theorem raw_left {n t : ℕ} (h : t≤n) : raw n (0,t)=min t (n-t) := by
  simp only [raw,sortedRad,Nat.zero_min,Nat.zero_max,Nat.sub_zero]
  omega
private theorem raw_swap (n a b : ℕ) : raw n (a,b)=raw n (b,a) := by simp [raw,min_comm,max_comm]
private theorem raw_diag {n t : ℕ} (h : t≤n) : raw n (t,t)=min t (n-t) := by
  simp only [raw,sortedRad,min_self,max_self,Nat.sub_self,Nat.zero_max]
  omega

private theorem member (n k a b i : ℕ) :
    (a,b)∈sector n k i ↔ a<n ∧ b<n ∧ raw n (a,b)=k ∧ which (a,b)=i := by
  simp only [sector,shell,mem_filter,mem_product,mem_range]; tauto

private theorem left_axis {n k a b : ℕ} (hk : 0<k) :
    (a,b)∈sector n k 0 ↔ a=0 ∧ b∈axis n k := by
  rw [member]
  simp only [axis,mem_filter,mem_Ico,which]
  by_cases ha : a=0
  · subst a
    simp only [if_true,true_and]
    by_cases h : b<n
    · rw [raw_left h.le]; simp_all <;> omega
    · omega
  · split_ifs <;> simp_all <;> omega

private theorem right_axis {n k a b : ℕ} (hk : 0<k) :
    (a,b)∈sector n k 1 ↔ b=0 ∧ a∈axis n k := by
  rw [member]
  simp only [axis,mem_filter,mem_Ico,which]
  by_cases hb : b=0
  · subst b
    rw [raw_swap]
    by_cases h : a<n
    · rw [raw_left h.le]; split_ifs <;> simp_all <;> omega
    · omega
  · split_ifs <;> simp_all <;> omega

private theorem diag_axis {n k a b : ℕ} (hk : 0<k) :
    (a,b)∈sector n k 2 ↔ a=b ∧ a∈axis n k := by
  rw [member]
  simp only [axis,mem_filter,mem_Ico,which]
  by_cases e : a=b
  · subst b
    by_cases h : a<n
    · rw [raw_diag h.le]; split_ifs <;> simp_all <;> omega
    · omega
  · split_ifs <;> simp_all <;> omega

private theorem incl_inside {k h a b : ℕ} (hh : 0<h) :
    (a,b)∈sector (k+h) k 3 ↔ (a,b)∈inside (k+h) h := by
  rw [member]
  simp only [inside,mem_filter,mem_product,mem_range,which]
  by_cases ab : a<b
  · simp only [raw,sortedRad,min_eq_left ab.le,max_eq_right ab.le]
    split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega

private theorem rev_inside {k h a b : ℕ} (hh : 0<h) :
    (a,b)∈sector (k+h) k 4 ↔ (b,a)∈inside (k+h) h := by
  rw [member,raw_swap]
  simp only [inside,mem_filter,mem_product,mem_range,which]
  by_cases ab : b<a
  · simp only [raw,sortedRad,min_eq_left ab.le,max_eq_right ab.le]
    split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega

theorem regions {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    (shell (k+h) k).card=3*(axis (k+h) k).card+2*(inside (k+h) h).card := by
  let n := k+h
  have c₀ : (sector n k 0).card=(axis n k).card := by
    apply card_nbij' Prod.snd (fun t => (0,t))
    · rintro ⟨a,b⟩ hp; exact ((left_axis hk).mp hp).2
    · intro t ht; exact (left_axis hk).mpr ⟨rfl,ht⟩
    · rintro ⟨a,b⟩ hp; obtain ⟨rfl,_⟩ := (left_axis hk).mp hp; rfl
    · intro t _; rfl
  have c₁ : (sector n k 1).card=(axis n k).card := by
    apply card_nbij' Prod.fst (fun t => (t,0))
    · rintro ⟨a,b⟩ hp; exact ((right_axis hk).mp hp).2
    · intro t ht; exact (right_axis hk).mpr ⟨rfl,ht⟩
    · rintro ⟨a,b⟩ hp; obtain ⟨rfl,_⟩ := (right_axis hk).mp hp; rfl
    · intro t _; rfl
  have c₂ : (sector n k 2).card=(axis n k).card := by
    apply card_nbij' Prod.fst (fun t => (t,t))
    · rintro ⟨a,b⟩ hp; exact ((diag_axis hk).mp hp).2
    · intro t ht; exact (diag_axis hk).mpr ⟨rfl,ht⟩
    · rintro ⟨a,b⟩ hp; obtain ⟨rfl,_⟩ := (diag_axis hk).mp hp; rfl
    · intro t _; rfl
  have c₃ : (sector n k 3).card=(inside n h).card := by
    congr 1
    ext ⟨a,b⟩
    exact incl_inside hh
  have c₄ : (sector n k 4).card=(inside n h).card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨a,b⟩ hp; exact (rev_inside hh).mp hp
    · rintro ⟨a,b⟩ hp; exact (rev_inside hh).mpr hp
    · intro p _; rfl
    · intro p _; rfl
  have eq := card_eq_sum_card_fiberwise (s:=shell n k) (t:=range 5) (f:=which)
    (fun p _ => by apply mem_range.mpr; unfold which; split_ifs <;> decide)
  simp only [sum_range_succ,sum_range_zero,zero_add] at eq
  change (shell n k).card= (sector n k 0).card+(sector n k 1).card+(sector n k 2).card+
    (sector n k 3).card+(sector n k 4).card at eq
  rw [c₀,c₁,c₂,c₃,c₄] at eq
  change (shell n k).card=3*(axis n k).card+2*(inside n h).card
  omega

end Conjectures.Eisenstein

/-! # Coordination numbers of every quotient of the triangular grid -/

namespace Conjectures.Eisenstein
open Finset

def formula (n k : ℕ) :=
  if k=0 then 1 else if 2*k<n then 6*k else if 2*k=n then 6*k-3
  else if 3*k<2*n then 6*(2*n-3*k) else if 3*k=2*n then 2 else 0

private theorem axis_card {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    (axis (k+h) k).card=if k<h then 2 else if k=h then 1 else 0 := by
  rcases lt_trichotomy k h with lt|e|gt
  · have eq : axis (k+h) k={k,h} := by
      ext t
      simp only [axis,mem_filter,mem_Ico,mem_insert,mem_singleton]
      omega
    simp [eq,lt,lt.ne]
  · subst h
    have eq : axis (k+k) k={k} := by
      ext t
      simp only [axis,mem_filter,mem_Ico,mem_singleton]
      omega
    simp [eq]
  · have eq : axis (k+h) k=∅ := by
      ext t
      simp only [axis,mem_filter,mem_Ico,notMem_empty,iff_false]
      omega
    simp [eq,gt.ne',gt.not_gt]

private theorem core {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    (shell (k+h) k).card=formula (k+h) k := by
  rw [regions hk hh,axis_card hk hh,inside_card hk hh]
  simp only [window,Nat.card_Icc,formula,if_neg hk.ne']
  rcases lt_trichotomy k h with lt|e|gt
  · simp only [if_pos lt,if_pos (show 2*k<k+h by omega)]
    omega
  · subst h
    simp only [lt_irrefl,if_false,if_pos rfl,if_neg (show ¬2*k<k+k by omega),
      if_pos (show 2*k=k+k by omega),ite_true]
    omega
  · simp only [if_neg gt.not_gt,if_neg gt.ne',if_neg (show ¬2*k<k+h by omega),
      if_neg (show 2*k≠k+h by omega)]
    split_ifs <;> omega

noncomputable def count (m k : ℕ) : ℕ := by
  classical exact ((univ : Finset (Vertex m)).filter fun p =>
    (graph m).dist (origin m) p=k).card

private theorem count_shell (m k : ℕ) : count m k=(shell (m+1) k).card := by
  classical
  unfold count
  refine card_bij' (fun p _ => (p.1.val,p.2.val)) (fun p hp =>
    (⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1 |> mem_range.mp⟩,
     ⟨p.2,(mem_product.mp (mem_filter.mp hp).1).2 |> mem_range.mp⟩)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr p.1.isLt,mem_range.mpr p.2.isLt⟩,
      (distance p).symm.trans (mem_filter.mp hp).2⟩
  · intro p hp
    apply mem_filter.mpr
    exact ⟨mem_univ _,(distance _).trans (mem_filter.mp hp).2⟩
  · intro p _; rfl
  · intro p _; rfl

theorem coordination (m k : ℕ) : count m k=formula (m+1) k := by
  classical
  by_cases z : k=0
  · subst k
    have eq : (univ.filter fun p : Vertex m => (graph m).dist (origin m) p=0)={origin m} := by
      ext p
      simp only [mem_filter,mem_univ,true_and,mem_singleton,distance]
      constructor
      · apply eq_origin
      · rintro rfl; exact origin_rad m
    unfold count
    rw [eq,card_singleton]
    simp [formula]
  rw [count_shell]
  by_cases h : k<m+1
  · have eq := core (k:=k) (h:=m+1-k) (by omega) (by omega)
    simpa only [show k+(m+1-k)=m+1 by omega] using eq
  · have empty : shell (m+1) k=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hp
      obtain ⟨hab,he⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have ha := mem_range.mp ha
      have hb := mem_range.mp hb
      change m+1-max (min a b) (max (max a b-min a b) (m+1-max a b))=k at he
      have z : 0<m+1-max a b := by omega
      have v := le_max_right (max a b-min a b) (m+1-max a b)
      have u := le_max_right (min a b) (max (max a b-min a b) (m+1-max a b))
      omega
    rw [empty,card_empty]
    simp only [formula,if_neg z]
    split_ifs <;> omega

theorem full {m k : ℕ} (hk : 0<k) : count m k=6*k ↔ 2*k<m+1 := by
  rw [coordination]
  unfold formula
  split_ifs <;> omega

theorem support (m k : ℕ) : 0<count m k ↔ k≤2*(m+1)/3 := by
  rw [coordination]
  unfold formula
  split_ifs <;> omega

theorem trailing (m : ℕ) : m-(2*(m+1)/3)=m/3 := by omega

end Conjectures.Eisenstein

open Conjectures.Eisenstein
private theorem same_G (m : ℕ) : OMA.S_oeis_a322041.G m=graph m := by ext p q; rfl
private theorem same_T (m k : ℕ) : OMA.S_oeis_a322041.T m k=count m k := by
  classical unfold OMA.S_oeis_a322041.T count
  rw [same_G]
  rfl
private theorem same_prediction (n k : ℕ) : OMA.S_oeis_a322041.predicted n k=formula n k := rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a322041.main := by
  refine ⟨?_,?_,?_,trailing⟩
  · intro m k
    rw [same_T,same_prediction,coordination]
  · intro m k hk
    rw [same_T]
    exact full hk
  · intro m k
    rw [same_T]
    exact support m k
