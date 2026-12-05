import OMAStatements.S_oeis_a076874
import Mathlib

/-!
# Maximally two-constrained self-trapping walks

Hugo Pfoertner posed this problem in 2002 and tabulated short walks, including
extremal examples at https://www.randomwalk.de/stw2d.html. Frank Harary and
Heiko Harborth established the minimum polyomino perimeter in "Extremal
animals", J. Combinatorics Information Syst. Sci. 1 (1976), 1–8.

For n steps and E edges joining occupied sites, charging each edge to the
later endpoint gives E=n+3+c₂+2c₁. The row and column extremities bound E.
For attainment, traverse the walk backwards starting at its trap. Choose a
rectangle of width w and height h, optionally with a contiguous row of r
additional cells. The rectangular walk starts at (1,1), takes the bottom-left
corner, visits the perimeter, and snakes through the interior rows. With
4≤r<w, start at (r−2,h−1), visit the two cells above and to the right, and
turn around the outside of the shape before sweeping its interior. The
straight portions have two explicit free sides at each nonterminal site.

Changing (w,h,r) to (w+2,h−2,r+2(w−h)+4) preserves both area and the
occupied row-plus-column count when 1≤r≤3. The short exceptional paths
are listed in reverse order and verified by the kernel.
-/

namespace TrapUpper
open OMA.S_oeis_a076874 Finset

def small : List Pt → Prop
  | [] => True
  | a::p => touch a p.toFinset ≤ 2 ∧ small p

def edges (s : Finset Pt) : ℕ :=
  (s.filter fun a => (a.1+1,a.2) ∈ s).card + (s.filter fun a => (a.1,a.2+1) ∈ s).card

private lemma axis_insert (s : Finset Pt) (a : Pt) (ha : a ∉ s)
    (f g : Pt → Pt) (hinv : ∀ x y, f x = y ↔ x = g y) (hne : f a ≠ a) :
    ((insert a s).filter fun x => f x ∈ insert a s).card =
    (s.filter fun x => f x ∈ s).card + (if f a ∈ s then 1 else 0) +
    (if g a ∈ s then 1 else 0) := by
  classical
  have hh (x : Pt) : (if f x ∈ insert a s then 1 else 0 : ℕ) =
      (if f x ∈ s then 1 else 0) + (if x = g a then 1 else 0) := by
    by_cases h : f x = a
    · rw [if_pos ((hinv x a).mp h)]
      simp [h,ha]
    · simp [h,mt (hinv x a).mpr h]
  simp only [Finset.card_filter, Finset.sum_insert ha, Finset.mem_insert, hne, false_or]
  simp_rw [show ∀ x : Pt, (if f x = a ∨ f x ∈ s then 1 else 0 : ℕ) =
      (if f x ∈ s then 1 else 0) + (if x = g a then 1 else 0) from
        fun x => by simpa only [Finset.mem_insert] using hh x]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Nat.add_comm, Nat.add_left_comm]

private lemma edges_insert (s : Finset Pt) (a : Pt) (ha : a ∉ s) :
    edges (insert a s) = edges s + touch a s := by
  classical
  obtain ⟨x,y⟩ := a
  have h := axis_insert s (x,y) ha (fun q => (q.1+1,q.2)) (fun q => (q.1-1,q.2))
    (by rintro ⟨i,j⟩ ⟨k,l⟩; simp only [Prod.mk.injEq]; omega)
    (by simp)
  have v := axis_insert s (x,y) ha (fun q => (q.1,q.2+1)) (fun q => (q.1,q.2-1))
    (by rintro ⟨i,j⟩ ⟨k,l⟩; simp only [Prod.mk.injEq]; omega)
    (by simp)
  unfold edges
  rw [h,v]
  have t : touch (x,y) s =
      (if (x+1,y) ∈ s then 1 else 0) + (if (x-1,y) ∈ s then 1 else 0) +
      (if (x,y+1) ∈ s then 1 else 0) + (if (x,y-1) ∈ s then 1 else 0) := by
    unfold touch nbr
    change (({(x+1,y),(x-1,y),(x,y+1),(x,y-1)} : Finset Pt) ∩ s).card = _
    by_cases h₁ : (x+1,y) ∈ s <;> by_cases h₂ : (x-1,y) ∈ s <;>
      by_cases h₃ : (x,y+1) ∈ s <;> by_cases h₄ : (x,y-1) ∈ s <;>
      simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, Finset.singleton_inter_of_mem,
        Finset.singleton_inter_of_notMem,h₁,h₂,h₃,h₄,Prod.mk.injEq,
        show x+1 ≠ x-1 by omega, show y+1 ≠ y-1 by omega]
  rw [t]
  dsimp only
  omega

private lemma tailWalk {a : Pt} {p : List Pt} (h : Walk (a::p)) : Walk p :=
  ⟨h.1.tail,h.2.tail⟩

private lemma touch_pos {a b : Pt} {p : List Pt} (h : Walk (a::b::p)) :
    0 < touch a (b::p).toFinset :=
  Finset.card_pos.mpr ⟨b,Finset.mem_inter.mpr ⟨(List.isChain_cons_cons.mp h.2).1, by simp⟩⟩

private lemma walk_charge {p : List Pt} (w : Walk p) (hp : p ≠ []) :
    p.length + two p ≤ edges p.toFinset + 1 ∧
    (small p → p.length + two p = edges p.toFinset + 1) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => obtain ⟨x,y⟩ := a; simp [edges,two,touch]
    | cons b t =>
      have ht := ih (tailWalk w) (by simp)
      have hpos := touch_pos w
      have fresh : a ∉ (b::t).toFinset := by simpa using (List.nodup_cons.mp w.1).1
      rw [List.toFinset_cons, edges_insert _ _ fresh]
      change ((b::t).length+1 + ((if touch a (b::t).toFinset=2 then 1 else 0)+two (b::t)) ≤ _) ∧ _
      constructor
      · split <;> omega
      · rintro ⟨hsmall,hrest⟩
        have := ht.2 hrest
        simp only [List.length_cons, two] at *; split <;> omega

private lemma trap_charge {a : Pt} {p : List Pt} (hw : Walk (a::p)) (ht : Trapped (a::p)) :
    p.length + 3 + two (a::p) ≤ edges (a::p).toFinset ∧
    (small p → edges (a::p).toFinset = p.length + 3 + two (a::p)) := by
  change touch a p.toFinset = 4 at ht
  have hp : p ≠ [] := by rintro rfl; simp [touch] at ht
  have h := walk_charge (tailWalk hw) hp
  have fresh : a ∉ p.toFinset := by simpa using (List.nodup_cons.mp hw.1).1
  rw [List.toFinset_cons, edges_insert _ _ fresh, two, ht]
  simp only [show ¬ (4:ℕ)=2 by decide, if_false, zero_add]
  exact ⟨by omega, fun hs => by have := h.2 hs; omega⟩

theorem edge_exact {a : Pt} {p : List Pt} (hw : Walk (a::p)) (ht : Trapped (a::p))
    (hs : small p) : edges (a::p).toFinset = p.length+3+two (a::p) :=
  (trap_charge hw ht).2 hs

def eastEnds (s : Finset Pt) := s.filter fun a => (a.1+1,a.2) ∉ s
def northEnds (s : Finset Pt) := s.filter fun a => (a.1,a.2+1) ∉ s

theorem perimeter (s : Finset Pt) :
    edges s + (eastEnds s).card + (northEnds s).card = 2*s.card := by
  have he := s.card_filter_add_card_filter_not (fun a => (a.1+1,a.2) ∈ s)
  have hn := s.card_filter_add_card_filter_not (fun a => (a.1,a.2+1) ∈ s)
  unfold edges eastEnds northEnds
  omega

private lemma endpoint_bound (s : Finset Pt) (rank label : Pt → ℤ) (step : Pt → Pt)
    (same : ∀ a, label (step a) = label a) (inc : ∀ a, rank a < rank (step a)) :
    (s.image label).card ≤ (s.filter fun a => step a ∉ s).card := by
  classical
  have sub : s.image label ⊆ (s.filter fun a => step a ∉ s).image label := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    let t := s.filter fun a' => label a' = label a
    obtain ⟨m,hm,hmax⟩ := t.exists_max_image rank ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨hms,heq⟩ := Finset.mem_filter.mp hm
    have hend : step m ∉ s := by
      intro hh
      exact (not_lt_of_ge (hmax (step m) (Finset.mem_filter.mpr ⟨hh,(same m).trans heq⟩))) (inc m)
    exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hms,hend⟩,heq⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem grid_bound (s : Finset Pt) :
    edges s + (s.image Prod.fst).card + (s.image Prod.snd).card ≤ 2*s.card := by
  have v := endpoint_bound s Prod.snd Prod.fst (fun a => (a.1,a.2+1)) (fun _ => rfl) (by intro a; dsimp; omega)
  have h := endpoint_bound s Prod.fst Prod.snd (fun a => (a.1+1,a.2)) (fun _ => rfl) (by intro a; dsimp; omega)
  change _ ≤ (northEnds s).card at v
  change _ ≤ (eastEnds s).card at h
  have hp := perimeter s
  omega

private lemma area_bound (s : Finset Pt) :
    4*s.card ≤ ((s.image Prod.fst).card + (s.image Prod.snd).card)^2 := by
  have sub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := by
    intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_product] at h
  generalize (s.image Prod.fst).card = w at *
  generalize (s.image Prod.snd).card = k at *
  exact_mod_cast (show 4*(s.card:ℤ) ≤ ((w:ℤ)+(k:ℤ))^2 by
    have hh : (s.card:ℤ) ≤ (w:ℤ)*(k:ℤ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((w:ℤ)-(k:ℤ))])

theorem upper {n : ℕ} {p : List Pt} (hl : p.length = n+1) (hw : Walk p) (ht : Trapped p) :
    two p ≤ score n := by
  cases p with
  | nil => simp [Trapped] at ht
  | cons a p =>
    let s := (a::p).toFinset
    have hc : s.card = n+1 := (List.toFinset_card_of_nodup hw.1).trans hl
    have he := (trap_charge hw ht).1
    change p.length + 3 + two (a::p) ≤ edges s at he
    have hg := grid_bound s
    have ha := area_bound s
    rw [hc] at ha hg
    have hs : Nat.sqrt (4*n+1) < (s.image Prod.fst).card + (s.image Prod.snd).card :=
      Nat.sqrt_lt'.mpr (by omega)
    simp only [List.length_cons] at hl
    unfold score
    omega

end TrapUpper

namespace TrapGeom
open OMA.S_oeis_a076874

private def Thin (S : Pt → Prop) (a : Pt) : Prop :=
  let e := S (a.1+1,a.2)
  let w := S (a.1-1,a.2)
  let n := S (a.1,a.2+1)
  let s := S (a.1,a.2-1)
  ¬(e ∧ w ∧ n) ∧ ¬(e ∧ w ∧ s) ∧ ¬(e ∧ n ∧ s) ∧ ¬(w ∧ n ∧ s)

private lemma thin_card (a : Pt) (t : Finset Pt) (h : Thin (· ∈ t) a) :
    touch a t ≤ 2 := by
  rcases a with ⟨x,y⟩
  change ¬(_ ∧ _ ∧ _) ∧ ¬(_ ∧ _ ∧ _) ∧ ¬(_ ∧ _ ∧ _) ∧ ¬(_ ∧ _ ∧ _) at h
  by_cases he : (x+1,y) ∈ t <;> by_cases hw : (x-1,y) ∈ t <;>
    by_cases hn : (x,y+1) ∈ t <;> by_cases hs : (x,y-1) ∈ t <;>
    simp_all [touch, nbr] <;> exact Finset.card_le_two

private def Ready (S : Pt → Prop) (a : Pt) : Prop :=
  ∃ p : List Pt, Walk (a::p) ∧ TrapUpper.small (a::p) ∧
    ∀ z, z ∈ a::p ↔ S z

private theorem exchange {S T : Pt → Prop} {a b : Pt}
    (h : Ready S a) (hab : a=b) (hst : ∀z, S z ↔ T z) : Ready T b := by
  obtain ⟨p,hp,hs,hm⟩ := h
  subst b
  exact ⟨p,hp,hs,fun z => (hm z).trans (hst z)⟩

private theorem prepend {S T : Pt → Prop} {a b : Pt} (h : Ready S a)
    (hf : ¬S b) (hn : a ∈ nbr b) (ht : Thin S b)
    (hu : ∀z, T z ↔ z=b ∨ S z) : Ready T b := by
  obtain ⟨p,⟨hd,hc⟩,hs,hm⟩ := h
  have hthin : Thin (· ∈ (a::p).toFinset) b := by
    unfold Thin at ht ⊢
    simpa only [List.mem_toFinset, hm] using ht
  exact ⟨a::p, ⟨List.nodup_cons.mpr ⟨fun hb => hf ((hm _).mp hb), hd⟩,
    List.isChain_cons_cons.mpr ⟨hn,hc⟩⟩, ⟨thin_card _ _ hthin,hs⟩,
    fun z => by rw [List.mem_cons,hm,hu]⟩

private theorem stripe {S : ℤ → Pt → Prop} {a : ℤ → Pt} {k : ℤ} (hk : 0≤k)
    (base : Ready (S 0) (a 0))
    (step : ∀ i : ℤ, 0 ≤ i → i < k →
      ¬ S i (a (i+1)) ∧ a i ∈ nbr (a (i+1)) ∧
      Thin (S i) (a (i+1)) ∧ (∀z, S (i+1) z ↔ z=a (i+1) ∨ S i z)) :
    Ready (S k) (a k) := by
  have h : ∀ j : ℕ, (j:ℤ) ≤ k → Ready (S j) (a j) := by
    intro j
    induction j with
    | zero => intro _; exact base
    | succ j ih =>
      intro hj
      obtain ⟨hf,hn,ht,hu⟩ := step j (by omega) (by omega)
      exact prepend (ih (by omega)) hf hn ht hu
  simpa [Int.toNat_of_nonneg hk] using h k.toNat (by omega)

private theorem single (a : Pt) : Ready (·=a) a := by
  refine ⟨[], ⟨by simp, by simp⟩, ?_, by simp⟩
  simp [TrapUpper.small,touch]

private def box (l r b t : ℤ) (z : Pt) : Prop :=
  l ≤ z.1 ∧ z.1 ≤ r ∧ b ≤ z.2 ∧ z.2 ≤ t


private theorem east {S : Pt → Prop} {x y b : ℤ} (h : Ready S (x,y))
    (hd : x ≤ b) (ok : ∀ t : ℤ, x < t → t ≤ b →
      ¬ S (t,y) ∧ Thin (fun z => S z ∨ (z.2=y ∧ x < z.1 ∧ z.1 < t)) (t,y)) :
    Ready (fun z => S z ∨ (z.2=y ∧ x < z.1 ∧ z.1 ≤ b)) (b,y) := by
  let A := fun (i : ℤ) (z : Pt) => S z ∨ (z.2=y ∧ x < z.1 ∧ z.1 ≤ (x+i))
  let P := fun (i : ℤ) => (x+i,y)
  have hs : Ready (A (b-x)) (P (b-x)) := by
    apply stripe (by omega : 0 ≤ b-x)
    · exact exchange h (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])
    · intro i hi hk
      obtain ⟨hf,ht⟩ := ok (x+(i+1)) (by omega) (by omega)
      refine ⟨?_,?_,?_,?_⟩
      · dsimp [A,P]; exact fun hh => hh.elim hf (by omega)
      · simp [P,nbr,Prod.ext_iff]; omega
      · have heq : A i = (fun z => S z ∨ (z.2=y ∧ x < z.1 ∧ z.1 < (x+(i+1)))) := by
          funext z
          apply propext
          by_cases hz : S z <;> simp [A,hz]; omega
        rw [heq]
        exact ht
      · rintro ⟨zx,zy⟩; by_cases hz : S (zx,zy) <;> simp [A,P,Prod.ext_iff,hz]; omega
  exact exchange hs (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])

private theorem west {S : Pt → Prop} {x y b : ℤ} (h : Ready S (x,y))
    (hd : x ≥ b) (ok : ∀ t : ℤ, x > t → t ≥ b →
      ¬ S (t,y) ∧ Thin (fun z => S z ∨ (z.2=y ∧ x > z.1 ∧ z.1 > t)) (t,y)) :
    Ready (fun z => S z ∨ (z.2=y ∧ x > z.1 ∧ z.1 ≥ b)) (b,y) := by
  let A := fun (i : ℤ) (z : Pt) => S z ∨ (z.2=y ∧ x > z.1 ∧ z.1 ≥ (x-i))
  let P := fun (i : ℤ) => (x-i,y)
  have hs : Ready (A (x-b)) (P (x-b)) := by
    apply stripe (by omega : 0 ≤ x-b)
    · exact exchange h (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])
    · intro i hi hk
      obtain ⟨hf,ht⟩ := ok (x-(i+1)) (by omega) (by omega)
      refine ⟨?_,?_,?_,?_⟩
      · dsimp [A,P]; exact fun hh => hh.elim hf (by omega)
      · simp [P,nbr,Prod.ext_iff]; omega
      · have heq : A i = (fun z => S z ∨ (z.2=y ∧ x > z.1 ∧ z.1 > (x-(i+1)))) := by
          funext z
          apply propext
          by_cases hz : S z <;> simp [A,hz]; omega
        rw [heq]
        exact ht
      · rintro ⟨zx,zy⟩; by_cases hz : S (zx,zy) <;> simp [A,P,Prod.ext_iff,hz]; omega
  exact exchange hs (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz]; omega)

private theorem north {S : Pt → Prop} {x y b : ℤ} (h : Ready S (y,x))
    (hd : x ≤ b) (ok : ∀ t : ℤ, x < t → t ≤ b →
      ¬ S (y,t) ∧ Thin (fun z => S z ∨ (z.1=y ∧ x < z.2 ∧ z.2 < t)) (y,t)) :
    Ready (fun z => S z ∨ (z.1=y ∧ x < z.2 ∧ z.2 ≤ b)) (y,b) := by
  let A := fun (i : ℤ) (z : Pt) => S z ∨ (z.1=y ∧ x < z.2 ∧ z.2 ≤ (x+i))
  let P := fun (i : ℤ) => (y,x+i)
  have hs : Ready (A (b-x)) (P (b-x)) := by
    apply stripe (by omega : 0 ≤ b-x)
    · exact exchange h (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])
    · intro i hi hk
      obtain ⟨hf,ht⟩ := ok (x+(i+1)) (by omega) (by omega)
      refine ⟨?_,?_,?_,?_⟩
      · dsimp [A,P]; exact fun hh => hh.elim hf (by omega)
      · simp [P,nbr,Prod.ext_iff]; omega
      · have heq : A i = (fun z => S z ∨ (z.1=y ∧ x < z.2 ∧ z.2 < (x+(i+1)))) := by
          funext z
          apply propext
          by_cases hz : S z <;> simp [A,hz]; omega
        rw [heq]
        exact ht
      · rintro ⟨zx,zy⟩; by_cases hz : S (zx,zy) <;> simp [A,P,Prod.ext_iff,hz]; omega
  exact exchange hs (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])

private theorem south {S : Pt → Prop} {x y b : ℤ} (h : Ready S (y,x))
    (hd : x ≥ b) (ok : ∀ t : ℤ, x > t → t ≥ b →
      ¬ S (y,t) ∧ Thin (fun z => S z ∨ (z.1=y ∧ x > z.2 ∧ z.2 > t)) (y,t)) :
    Ready (fun z => S z ∨ (z.1=y ∧ x > z.2 ∧ z.2 ≥ b)) (y,b) := by
  let A := fun (i : ℤ) (z : Pt) => S z ∨ (z.1=y ∧ x > z.2 ∧ z.2 ≥ (x-i))
  let P := fun (i : ℤ) => (y,x-i)
  have hs : Ready (A (x-b)) (P (x-b)) := by
    apply stripe (by omega : 0 ≤ x-b)
    · exact exchange h (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz])
    · intro i hi hk
      obtain ⟨hf,ht⟩ := ok (x-(i+1)) (by omega) (by omega)
      refine ⟨?_,?_,?_,?_⟩
      · dsimp [A,P]; exact fun hh => hh.elim hf (by omega)
      · simp [P,nbr,Prod.ext_iff]; omega
      · have heq : A i = (fun z => S z ∨ (z.1=y ∧ x > z.2 ∧ z.2 > (x-(i+1)))) := by
          funext z
          apply propext
          by_cases hz : S z <;> simp [A,hz]; omega
        rw [heq]
        exact ht
      · rintro ⟨zx,zy⟩; by_cases hz : S (zx,zy) <;> simp [A,P,Prod.ext_iff,hz]; omega
  exact exchange hs (by simp [P]) (by intro z; by_cases hz : S z <;> simp [A,hz]; omega)


/-- A horizontal scan attaches a full row to either side of a rectangle. -/
private theorem firstRow (l r y : ℤ) (hl : l ≤ r) :
    Ready (box l r y y) (l,y) ∧ Ready (box l r y y) (r,y) := by
  constructor
  · have h := west (single (r,y)) hl (by
      intro v hv he
      simp only [Thin, Prod.mk.injEq]
      omega)
    apply exchange h rfl
    rintro ⟨zx,zy⟩
    simp only [box, Prod.mk.injEq]
    omega
  · have h := east (single (l,y)) hl (by
      intro v hv he
      simp only [Thin, Prod.mk.injEq]
      omega)
    apply exchange h rfl
    rintro ⟨zx,zy⟩
    simp only [box, Prod.mk.injEq]
    omega

private theorem topRows (l r y : ℤ) (hl : l ≤ r) (m : ℕ) :
    Ready (box l r y (y+(m:ℤ))) (l,y+(m:ℤ)) ∧
    Ready (box l r y (y+(m:ℤ))) (r,y+(m:ℤ)) := by
  induction m with
  | zero => simpa using firstRow l r y hl
  | succ m ih =>
    let a := y+(m:ℤ)
    let b := a+1
    have hab : b = a+1 := rfl
    have hay : y ≤ a := by dsimp [a]; omega
    constructor
    · have h0 : Ready (fun z => z=(r,b) ∨ box l r y a z) (r,b) := by
        apply prepend (ih.2)
        · simp only [box]; omega
        · simp [nbr, Prod.ext_iff, a, b]
        · simp only [Thin, box]; omega
        · intro z; rfl
      have h1 := west h0 hl (by
        intro v hv he
        simp only [Thin, box, Prod.mk.injEq]
        omega)
      have hh : Ready (box l r y b) (l,b) := by
        apply exchange h1 rfl
        rintro ⟨zx,zy⟩
        simp only [box, Prod.mk.injEq]
        omega
      simpa [a,b, Nat.cast_succ, add_assoc] using hh
    · have h0 : Ready (fun z => z=(l,b) ∨ box l r y a z) (l,b) := by
        apply prepend (ih.1)
        · simp only [box]; omega
        · simp [nbr, Prod.ext_iff, a, b]
        · simp only [Thin, box]; omega
        · intro z; rfl
      have h1 := east h0 hl (by
        intro v hv he
        simp only [Thin, box, Prod.mk.injEq]
        omega)
      have hh : Ready (box l r y b) (r,b) := by
        apply exchange h1 rfl
        rintro ⟨zx,zy⟩
        simp only [box, Prod.mk.injEq]
        omega
      simpa [a,b, Nat.cast_succ, add_assoc] using hh

private theorem bottomRows (l r y : ℤ) (hl : l ≤ r) (m : ℕ) :
    Ready (box l r (y-(m:ℤ)) y) (l,y-(m:ℤ)) ∧
    Ready (box l r (y-(m:ℤ)) y) (r,y-(m:ℤ)) := by
  induction m with
  | zero => simpa using firstRow l r y hl
  | succ m ih =>
    let a := y-(m:ℤ)
    let b := a-1
    have hab : b = a-1 := rfl
    have hay : a ≤ y := by dsimp [a]; omega
    constructor
    · have h0 : Ready (fun z => z=(r,b) ∨ box l r a y z) (r,b) := by
        apply prepend (ih.2)
        · simp only [box]; omega
        · simp [nbr, Prod.ext_iff, a, b]
        · simp only [Thin, box]; omega
        · intro z; rfl
      have h1 := west h0 hl (by
        intro v hv he
        simp only [Thin, box, Prod.mk.injEq]
        omega)
      have hh : Ready (box l r b y) (l,b) := by
        apply exchange h1 rfl
        rintro ⟨zx,zy⟩
        simp only [box, Prod.mk.injEq]
        omega
      simpa [a,b, Nat.cast_succ, sub_add_eq_sub_sub] using hh
    · have h0 : Ready (fun z => z=(l,b) ∨ box l r a y z) (l,b) := by
        apply prepend (ih.1)
        · simp only [box]; omega
        · simp [nbr, Prod.ext_iff, a, b]
        · simp only [Thin, box]; omega
        · intro z; rfl
      have h1 := east h0 hl (by
        intro v hv he
        simp only [Thin, box, Prod.mk.injEq]
        omega)
      have hh : Ready (box l r b y) (r,b) := by
        apply exchange h1 rfl
        rintro ⟨zx,zy⟩
        simp only [box, Prod.mk.injEq]
        omega
      simpa [a,b, Nat.cast_succ, sub_add_eq_sub_sub] using hh


private theorem rectTopLeft (l r b t : ℤ) (hw : l ≤ r) (hh : b ≤ t) :
    Ready (box l r b t) (l,t) := by
  have p := (topRows l r b hw (t-b).toNat).1
  have he : b + ((t-b).toNat:ℤ) = t := by omega
  rwa [he] at p

private theorem rectBottomRight (l r b t : ℤ) (hw : l ≤ r) (hh : b ≤ t) :
    Ready (box l r b t) (r,b) := by
  have p := (bottomRows l r t hw (t-b).toNat).2
  have he : t - ((t-b).toNat:ℤ) = b := by omega
  rwa [he] at p

private def cap (w h r : ℤ) (z : Pt) : Prop :=
  box 0 (w-1) 0 (h-1) z ∨ (z.2=h ∧ 0 ≤ z.1 ∧ z.1 < r)

private def Finish (S : Pt → Prop) (a : Pt) : Prop :=
  ∃ p : List Pt, Walk (a::p) ∧ Trapped (a::p) ∧ TrapUpper.small p ∧
    ∀ z, z ∈ a::p ↔ S z

private theorem finish {S T : Pt → Prop} {a b : Pt} (h : Ready S a)
    (hf : ¬ S b) (hn : a ∈ nbr b) (ht : ∀z ∈ nbr b, S z)
    (hu : ∀z, T z ↔ z=b ∨ S z) : Finish T b := by
  obtain ⟨p,⟨hd,hc⟩,hs,hm⟩ := h
  refine ⟨a::p, ⟨List.nodup_cons.mpr ⟨fun hb => hf ((hm _).mp hb),hd⟩,
    List.isChain_cons_cons.mpr ⟨hn,hc⟩⟩, ?_, hs, fun z => by rw [List.mem_cons,hm,hu]⟩
  have hsub : nbr b ⊆ (a::p).toFinset :=
    fun z hz => List.mem_toFinset.mpr ((hm z).mpr (ht z hz))
  change ((nbr b) ∩ (a::p).toFinset).card=4
  rw [Finset.inter_eq_left.mpr hsub]
  rcases b with ⟨x,y⟩
  simp [nbr,Prod.ext_iff,show x+1≠x-1 by omega,show y+1≠y-1 by omega]

private theorem thinEN {S : Pt → Prop} {a : Pt} (h₁ : ¬ S (a.1+1,a.2)) (h₂ : ¬ S (a.1,a.2+1)) : Thin S a := by
  unfold Thin; tauto

private theorem thinES {S : Pt → Prop} {a : Pt} (h₁ : ¬ S (a.1+1,a.2)) (h₂ : ¬ S (a.1,a.2-1)) : Thin S a := by
  unfold Thin; tauto

private theorem thinNS {S : Pt → Prop} {a : Pt} (h₁ : ¬ S (a.1,a.2+1)) (h₂ : ¬ S (a.1,a.2-1)) : Thin S a := by
  unfold Thin; tauto

private theorem thinWN {S : Pt → Prop} {a : Pt} (h₁ : ¬ S (a.1-1,a.2)) (h₂ : ¬ S (a.1,a.2+1)) : Thin S a := by
  unfold Thin; tauto

private theorem thinWS {S : Pt → Prop} {a : Pt} (h₁ : ¬ S (a.1-1,a.2)) (h₂ : ¬ S (a.1,a.2-1)) : Thin S a := by
  unfold Thin; tauto

set_option maxHeartbeats 1200000 in
private theorem rectangle (w h : ℤ) (hw : 4 ≤ w) (hh : 4 ≤ h) : Finish (cap w h 0) (1,1) := by
  have p0 := rectBottomRight 1 (w-2) 2 (h-2) (by omega) (by omega)
  have p1 := south (b := 1) p0 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWS <;> simp only [box] <;> grind only)
  have p2 := west (b := 2) p1 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWS <;> simp only [box] <;> grind only)
  have p3 := south (b := 0) p2 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWS <;> simp only [box] <;> grind only)
  have p4 := east (b := w-1) p3 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinES <;> simp only [box] <;> grind only)
  have p5 := north (b := h-1) p4 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p6 := west (b := 0) p5 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWN <;> simp only [box] <;> grind only)
  have p7 := south (b := 0) p6 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWS <;> simp only [box] <;> grind only)
  have p8 := east (b := 1) p7 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinNS <;> simp only [box] <;> grind only)
  apply finish p8
  · simp only [box, Prod.mk.injEq]; grind only
  · simp [nbr,Prod.ext_iff]
  · rintro ⟨zx,zy⟩ hz
    simp [nbr,Prod.ext_iff] at hz
    simp only [box]; grind (splits := 25) only
  · rintro ⟨zx,zy⟩
    simp only [box,cap,Prod.mk.injEq]
    grind (splits := 28) only
set_option maxHeartbeats 1200000 in
private theorem capped (w h r : ℤ) (hh : 4 ≤ h) (hr : 4 ≤ r) (hw : r < w) : Finish (cap w h r) (r-2,h-1) := by
  have p0 := rectTopLeft 1 (w-2) 1 (h-2) (by omega) (by omega)
  have p1 := north (b := h-1) p0 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p2 := east (b := r-3) p1 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p3 := north (b := h) p2 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p4 := west (b := 0) p3 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWN <;> simp only [box] <;> grind only)
  have p5 := south (b := 0) p4 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWS <;> simp only [box] <;> grind only)
  have p6 := east (b := w-1) p5 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinES <;> simp only [box] <;> grind only)
  have p7 := north (b := h-1) p6 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p8 := west (b := r-1) p7 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinWN <;> simp only [box] <;> grind only)
  have p9 := north (b := h) p8 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinEN <;> simp only [box] <;> grind only)
  have p10 := west (b := r-2) p9 (by omega) (by
    intro v hv he
    constructor
    · simp only [box]; grind only
    · apply thinNS <;> simp only [box] <;> grind only)
  apply finish p10
  · simp only [box, Prod.mk.injEq]; grind only
  · simp [nbr,Prod.ext_iff]
  · rintro ⟨zx,zy⟩ hz
    simp [nbr,Prod.ext_iff] at hz
    simp only [box]; grind (splits := 25) only
  · rintro ⟨zx,zy⟩
    simp only [box,cap,Prod.mk.injEq]
    grind (splits := 28) only

private noncomputable def flat (w h r : ℕ) : Finset Pt :=
  (Finset.Ico (0:ℤ) (w:ℤ) ×ˢ Finset.Ico (0:ℤ) (h:ℤ)) ∪
  (Finset.Ico (0:ℤ) (r:ℤ) ×ˢ {(h:ℤ)})

private theorem mem_flat (w h r : ℕ) (a : Pt) :
    a ∈ flat w h r ↔ cap (w:ℤ) h r a := by
  simp only [flat, Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, cap, box]; omega

private theorem flat_card (w h r : ℕ) : (flat w h r).card = w*h+r := by
  have hd : Disjoint (Finset.Ico (0:ℤ) (w:ℤ) ×ˢ Finset.Ico (0:ℤ) (h:ℤ))
      (Finset.Ico (0:ℤ) (r:ℤ) ×ˢ {(h:ℤ)}) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    simp at hx hy
    omega
  rw [flat, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product]
  simp

private theorem flat_edges (w h r : ℕ) (hw : 0 < w) (hh : 0 < h) (hr : r ≤ w) :
    TrapUpper.edges (flat w h r) + (w+h+(if r=0 then 0 else 1)) = 2*(w*h+r) := by
  have eastEq : ((flat w h r).filter (fun a => (a.1+1,a.2) ∈ flat w h r)) =
      flat (w-1) h (r-1) := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, mem_flat, cap, box]; omega
  have northEq : ((flat w h r).filter (fun a => (a.1,a.2+1) ∈ flat w h r)) =
      flat w (h-1) r := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, mem_flat, cap, box]; omega
  rw [TrapUpper.edges, eastEq, northEq, flat_card, flat_card]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  cases r <;> simp <;> ring

private theorem from_shape (n w h r : ℕ) (hw : 4 ≤ w) (hh : 4 ≤ h)
    (hr : r=0 ∨ (4 ≤ r ∧ r < w)) (ha : n+1=w*h+r)
    (hp : Nat.sqrt (4*n+1)+1 = w+h+(if r=0 then 0 else 1)) :
    ∃ p : List Pt, p.length=n+1 ∧ Walk p ∧ Trapped p ∧ two p=score n := by
  have hcert : ∃ a, Finish (cap (w:ℤ) h r) a := by
    rcases hr with rfl|⟨hrw,hrl⟩
    · exact ⟨_, rectangle _ _ (by exact_mod_cast hw) (by exact_mod_cast hh)⟩
    · exact ⟨_, capped _ _ _ (by exact_mod_cast hh) (by exact_mod_cast hrw) (by exact_mod_cast hrl)⟩
  obtain ⟨a,p,hwalk,htrap,hsmall,hmem⟩ := hcert
  have hset : (a::p).toFinset = flat w h r := by
    ext z; rw [List.mem_toFinset,hmem,mem_flat]
  have hl := List.toFinset_card_of_nodup hwalk.1
  rw [hset,flat_card] at hl
  have he := TrapUpper.edge_exact hwalk htrap hsmall
  rw [hset] at he
  have hb := flat_edges w h r (by omega) (by omega) (by omega)
  exact ⟨a::p, by omega, hwalk, htrap, by simp only [List.length_cons] at hl; unfold score; omega⟩

private def Realizes (n : ℕ) : Prop :=
  ∃ p : List Pt, p.length=n+1 ∧ Walk p ∧ Trapped p ∧ two p=score n

private theorem balanced (n h d r : ℕ) (hh : 7 ≤ h) (hd : d ≤ 1)
    (hr : r < h+d) (hn : n+1=(h+d)*h+r) : Realizes n := by
  by_cases hz : r=0
  · subst r
    have hsq : Nat.sqrt (4*n+1) + 1 = h+d+h := by
      obtain ⟨j, rfl⟩ : ∃ j, h = j+1 := ⟨h-1, by omega⟩
      have ht : (j+j+d+1) = Nat.sqrt (4*n+1) := by
        apply Nat.eq_sqrt.mpr
        interval_cases d <;> constructor <;> nlinarith
      omega
    exact from_shape n (h+d) h 0 (by omega) (by omega) (Or.inl rfl) hn (by simpa using hsq)
  · have hs : Nat.sqrt (4*n+1) = h+d+h := by
      have hr1 : 1 ≤ r := by omega
      symm
      apply Nat.eq_sqrt.mpr
      interval_cases d <;> constructor <;> nlinarith
    by_cases hbig : 4 ≤ r
    · exact from_shape n (h+d) h r (by omega) (by omega) (Or.inr ⟨hbig,hr⟩) hn (by simp [hz,hs])
    · obtain ⟨j,hj⟩ : ∃ j, h=j+2 := ⟨h-2,by omega⟩
      subst h
      let r' := r+2*d+4
      have hpos : 4 ≤ r' := by dsimp [r']; omega
      have hle : r' < j+2+d+2 := by dsimp [r']; omega
      apply from_shape n (j+2+d+2) j r' (by omega) (by omega) (Or.inr ⟨hpos,hle⟩)
      · dsimp [r']; nlinarith
      · simp [hs, show r' ≠ 0 by omega]; omega

private theorem large (n : ℕ) (hn : 49 ≤ n+1) : Realizes n := by
  let h := Nat.sqrt (n+1)
  have hh : 7 ≤ h := Nat.le_sqrt.mpr hn
  have hlo : h*h ≤ n+1 := Nat.sqrt_le _
  have hhi : n+1 < (h+1)*(h+1) := Nat.lt_succ_sqrt _
  by_cases hs : n+1 < (h+1)*h
  · apply balanced n h 0 (n+1-h*h) hh (by decide)
    · simp; nlinarith [Nat.sub_add_cancel hlo]
    · simp; omega
  · have hle : (h+1)*h ≤ n+1 := by omega
    apply balanced n h 1 (n+1-(h+1)*h) hh (by decide)
    · nlinarith [Nat.sub_add_cancel hle]
    · omega


private theorem finite_shape (n w h r k : ℕ)
    (hc : 4 ≤ w ∧ 4 ≤ h ∧ (r=0 ∨ (4 ≤ r ∧ r<w)) ∧ n+1=w*h+r ∧
      (k*k ≤ 4*n+1 ∧ 4*n+1 < (k+1)*(k+1)) ∧ k+1=w+h+(if r=0 then 0 else 1)) :
    Realizes n := by
  obtain ⟨hw,hh,hr,ha,hk,hp⟩ := hc
  apply from_shape n w h r hw hh hr ha
  rwa [← Nat.eq_sqrt.mpr hk]
private theorem small7 : Realizes 7 := by
  refine ⟨[(1,1),(2,1),(2,0),(1,0),(0,0),(0,1),(0,2),(1,2)], ?_⟩
  have hs : Nat.sqrt (4*7+1)=5 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small8 : Realizes 8 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(1,2),(2,2),(2,1),(2,0)], ?_⟩
  have hs : Nat.sqrt (4*8+1)=5 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small9 : Realizes 9 := by
  refine ⟨[(1,1),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,3)], ?_⟩
  have hs : Nat.sqrt (4*9+1)=6 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small10 : Realizes 10 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(1,3),(1,2),(2,2),(2,1),(2,0)], ?_⟩
  have hs : Nat.sqrt (4*10+1)=6 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small11 : Realizes 11 := by
  refine ⟨[(1,1),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,3),(1,3),(2,3)], ?_⟩
  have hs : Nat.sqrt (4*11+1)=6 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small12 : Realizes 12 := by
  refine ⟨[(1,1),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2),(2,3),(1,3),(1,2),(0,2),(0,3),(0,4)], ?_⟩
  have hs : Nat.sqrt (4*12+1)=7 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small13 : Realizes 13 := by
  refine ⟨[(1,1),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,3),(0,4),(1,4),(1,3),(2,3)], ?_⟩
  have hs : Nat.sqrt (4*13+1)=7 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small14 : Realizes 14 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,3),(1,3),(1,2),(2,2),(2,1),(2,0)], ?_⟩
  have hs : Nat.sqrt (4*14+1)=7 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small16 : Realizes 16 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,4),(2,4),(2,3),(1,3),(1,2),(2,2),(2,1),(2,0)], ?_⟩
  have hs : Nat.sqrt (4*16+1)=8 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small17 : Realizes 17 := by
  refine ⟨[(1,1),(0,1),(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,3),(1,3),(2,3),(2,4),(1,4),(0,4),(0,5),(1,5),(2,5)], ?_⟩
  have hs : Nat.sqrt (4*17+1)=8 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small18 : Realizes 18 := by
  refine ⟨[(2,2),(3,2),(3,3),(2,3),(2,4),(1,4),(0,4),(0,3),(0,2),(0,1),(0,0),(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(1,3)], ?_⟩
  have hs : Nat.sqrt (4*18+1)=8 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small20 : Realizes 20 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(2,6),(2,5),(1,5),(1,4),(2,4),(2,3),(1,3),(1,2),(2,2),(2,1),(2,0)], ?_⟩
  have hs : Nat.sqrt (4*20+1)=9 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small21 : Realizes 21 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,4),(2,4),(3,4),(3,3),(3,2),(3,1),(3,0),(2,0),(2,1),(2,2),(1,2),(1,3),(2,3)], ?_⟩
  have hs : Nat.sqrt (4*21+1)=9 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small22 : Realizes 22 := by
  refine ⟨[(2,3),(3,3),(3,4),(2,4),(2,5),(1,5),(0,5),(0,4),(0,3),(0,2),(0,1),(0,0),(1,0),(2,0),(3,0),(3,1),(3,2),(2,2),(2,1),(1,1),(1,2),(1,3),(1,4)], ?_⟩
  have hs : Nat.sqrt (4*22+1)=9 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small25 : Realizes 25 := by
  refine ⟨[(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,6),(1,5),(2,5),(3,5),(3,4),(3,3),(3,2),(3,1),(3,0),(2,0),(2,1),(2,2),(1,2),(1,3),(2,3),(2,4),(1,4)], ?_⟩
  have hs : Nat.sqrt (4*25+1)=10 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small26 : Realizes 26 := by
  refine ⟨[(2,4),(3,4),(3,5),(2,5),(2,6),(1,6),(0,6),(0,5),(0,4),(0,3),(0,2),(0,1),(0,0),(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),(3,2),(3,3),(2,3),(1,3),(1,4),(1,5)], ?_⟩
  have hs : Nat.sqrt (4*26+1)=10 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem small30 : Realizes 30 := by
  refine ⟨[(2,5),(3,5),(3,6),(2,6),(2,7),(1,7),(0,7),(0,6),(0,5),(0,4),(0,3),(0,2),(0,1),(0,0),(1,0),(2,0),(3,0),(3,1),(2,1),(1,1),(1,2),(2,2),(3,2),(3,3),(3,4),(2,4),(2,3),(1,3),(1,4),(1,5),(1,6)], ?_⟩
  have hs : Nat.sqrt (4*30+1)=11 := Eq.symm (Nat.eq_sqrt.mpr (by decide))
  unfold Walk Trapped score
  rw [hs]
  decide

private theorem smallLengths (n : ℕ) (hn : 7 ≤ n) (hlt : n < 48) : Realizes n := by
  interval_cases n
  · exact small7
  · exact small8
  · exact small9
  · exact small10
  · exact small11
  · exact small12
  · exact small13
  · exact small14
  · exact finite_shape 15 4 4 0 7 (by decide)
  · exact small16
  · exact small17
  · exact small18
  · exact finite_shape 19 4 5 0 8 (by decide)
  · exact small20
  · exact small21
  · exact small22
  · exact finite_shape 23 4 6 0 9 (by decide)
  · exact finite_shape 24 5 5 0 9 (by decide)
  · exact small25
  · exact small26
  · exact finite_shape 27 4 7 0 10 (by decide)
  · exact finite_shape 28 5 5 4 10 (by decide)
  · exact finite_shape 29 5 6 0 10 (by decide)
  · exact small30
  · exact finite_shape 31 4 8 0 11 (by decide)
  · exact finite_shape 32 7 4 5 11 (by decide)
  · exact finite_shape 33 5 6 4 11 (by decide)
  · exact finite_shape 34 5 7 0 11 (by decide)
  · exact finite_shape 35 6 6 0 11 (by decide)
  · exact finite_shape 36 8 4 5 12 (by decide)
  · exact finite_shape 37 8 4 6 12 (by decide)
  · exact finite_shape 38 5 7 4 12 (by decide)
  · exact finite_shape 39 5 8 0 12 (by decide)
  · exact finite_shape 40 6 6 5 12 (by decide)
  · exact finite_shape 41 6 7 0 12 (by decide)
  · exact finite_shape 42 9 4 7 13 (by decide)
  · exact finite_shape 43 5 8 4 13 (by decide)
  · exact finite_shape 44 5 9 0 13 (by decide)
  · exact finite_shape 45 6 7 4 13 (by decide)
  · exact finite_shape 46 6 7 5 13 (by decide)
  · exact finite_shape 47 6 8 0 13 (by decide)

theorem lower (n : ℕ) (hn : 7 ≤ n) :
    ∃ p : List Pt, p.length=n+1 ∧ Walk p ∧ Trapped p ∧ two p=score n := by
  by_cases h : n<48
  · exact smallLengths n hn h
  · exact large n (by omega)

end TrapGeom

theorem OMA.solution : type_of% @OMA.S_oeis_a076874.main := by
  intro n hn
  refine ⟨TrapGeom.lower n hn, ?_⟩
  rintro k ⟨p,hl,hw,ht,rfl⟩
  exact TrapUpper.upper hl hw ht
