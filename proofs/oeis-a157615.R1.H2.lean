import OMAReductions.R_oeis_a157615_R1

-- Step `oeis-a157615.R1.H2`: every walk length is at most `wf n`. The reduction `oeis-a157615.R1`
-- splits the merged problem `oeis-a157615` into its two halves. This file reuses the merged proof
-- of the whole problem (`proofs/oeis-a157615.lean`, by @Mapika, which builds on Daniel Zagaynov's
-- PR 77397) verbatim, renaming its final theorem, and takes the upper-bound half.
/-!
Wilson’s unrestricted alternating rook path conjecture, posed by Quet and recorded by Resta.
Sheskey proposed the diagonal projection and the 2009 IMO shortlist C6 gives the four colors.
Cullen, quasi, and Velleman–Wagon describe related lower constructions.
Daniel Zagaynov's earlier PR 77397 already proves the even-board bound from any start and
attains it from a corner. The proof here uses a covering of the diagonal edges and constructs
the additional step attainable on odd boards when arbitrary starts are allowed.
-/

namespace Wilson
open OMA.S_oeis_a157615 Finset
private def mark (m : ℕ) (p : Cell) : Prop :=
  if p.1 % 2 = 0 then m-1 < p.1/2+p.2/2 else p.1/2+p.2/2 < m-1

private def compress (m : ℕ) (p : Cell) : Cell :=
  (p.1/2, if p.1/2 + p.2/2 < m-1 then p.2/2 else p.2/2-1)

private theorem compress_bound {m : ℕ} {p : Cell} (hp : p.1 < 2*m ∧ p.2 < 2*m)
    (h : mark m p) : (compress m p).1 < m ∧ (compress m p).2 < m-1 := by
  rcases p with ⟨a,b⟩
  simp only [mark, compress] at *
  split at h <;> split <;> omega

private theorem compress_inj {m : ℕ} {p q : Cell}
    (hb : p.1 < 2*m) (p₀ : p.1%2 = p.2%2) (q₀ : q.1%2 = q.2%2)
    (h : mark m p) (h' : mark m q) (hc : compress m p = compress m q) : p = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [mark,compress,Prod.mk.injEq] at *
  by_cases e : a%2=0 <;> by_cases f : c%2=0 <;> by_cases k : a/2+b/2 < m-1 <;> by_cases l : c/2+d/2 < m-1 <;> simp only [e,f,k,l,if_true,if_false] at h h' hc <;> constructor <;> omega

private theorem free_edge {m : ℕ} {p q : Cell}
    (p₀ : p.1%2 = p.2%2) (h : Step p.1 q.1 ∧ Step p.2 q.2)
    (hp : ¬mark m p) (hq : ¬mark m q) :
    ∃ a b, a+b=m-1 ∧
      ((p=(2*a,2*b) ∧ q=(2*a+1,2*b+1)) ∨
       (q=(2*a,2*b) ∧ p=(2*a+1,2*b+1))) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases h with ⟨hx,hy⟩
  simp only [mark, Step, Prod.mk.injEq] at *
  refine ⟨a/2,b/2,?_⟩
  by_cases e : a%2=0
  · have f : c%2≠0 := by omega
    rw [if_pos e] at hp
    rw [if_neg f] at hq
    exact ⟨by omega, Or.inl ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩⟩
  · have f : c%2=0 := by omega
    rw [if_neg e] at hp
    rw [if_pos f] at hq
    exact ⟨by omega, Or.inr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩⟩

private theorem marked_count {m L : ℕ} {p : ℕ → Cell}
    (bd : ∀ i < L, (p i).1 < 2*m ∧ (p i).2 < 2*m)
    (par : ∀ i < L, (p i).1%2=(p i).2%2)
    (inj : ∀ i < L, ∀ j < L, p i=p j → i=j)
    (s : Finset ℕ) (f : ℕ → ℕ) (hb : ∀ i∈s, f i < L ∧ mark m (p (f i)))
    (hf : Function.Injective f) : s.card ≤ m*(m-1) := by
  have H := card_le_card_of_injOn (s:=s) (t:=range m ×ˢ range (m-1)) (fun i => compress m (p (f i))) (by
    intro i hi
    obtain ⟨hl,hm⟩ := hb i hi
    simpa using compress_bound (bd _ hl) hm) (by
    intro i hi j hj he
    obtain ⟨li,mi⟩ := hb i hi
    obtain ⟨lj,mj⟩ := hb j hj
    exact hf (inj _ li _ lj (compress_inj (bd _ li).1 (par _ li) (par _ lj) mi mj he)))
  simpa using H

private theorem unordered_inj {α : Type} {p : ℕ → α} {L i j : ℕ}
    (inj : ∀ i < L, ∀ j < L, p i=p j → i=j) (hi : i+1 < L) (hj : j+1 < L)
    (h : (p i=p j ∧ p (i+1)=p (j+1)) ∨ (p i=p (j+1) ∧ p (i+1)=p j)) : i=j := by
  rcases h with h|h
  · exact inj _ (by omega) _ (by omega) h.1
  · have := inj _ (by omega) _ hj h.1
    have := inj _ hi _ (by omega) h.2
    omega

private theorem diag_bound {m L : ℕ} (hm : 0 < m) {p : ℕ → Cell}
    (bd : ∀ i < L, (p i).1 < 2*m ∧ (p i).2 < 2*m)
    (par : ∀ i < L, (p i).1%2=(p i).2%2)
    (inj : ∀ i < L, ∀ j < L, p i=p j → i=j)
    (adj : ∀ i, i+1 < L → Step (p i).1 (p (i+1)).1 ∧ Step (p i).2 (p (i+1)).2) :
    L ≤ 2*(m*(m-1))+m+1 := by
  classical
  let E := range (L-1)
  let F := E.filter (fun i => ¬mark m (p i))
  let G := F.filter (fun i => ¬mark m (p (i+1)))
  have h1 : (E.filter (fun i => mark m (p i))).card ≤ m*(m-1) := by
    apply marked_count bd par inj _ id _ Function.injective_id
    intro i hi
    simpa [E] using (show i < L ∧ mark m (p i) from by
      simp [E] at hi
      exact ⟨by omega, hi.2⟩)
  have h2 : (F.filter (fun i => mark m (p (i+1)))).card ≤ m*(m-1) := by
    apply marked_count bd par inj _ (fun i=>i+1) _ (by intro a b e; exact Nat.add_right_cancel e)
    intro i hi
    simp [E,F] at hi
    exact ⟨by omega, hi.2⟩
  have hg (i) (hi : i∈G) := by
    have hi' : (i < L-1 ∧ ¬mark m (p i)) ∧ ¬mark m (p (i+1)) := by simpa [E,F,G] using hi
    exact free_edge (par i (by omega)) (adj i (by omega)) hi'.1.2 hi'.2
  have h3 : G.card ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => (p i).1/2)
    · intro i hi
      have hi' : (i < L-1 ∧ ¬mark m (p i)) ∧ ¬mark m (p (i+1)) := by simpa [G,F,E] using hi
      have := (bd i (by omega)).1
      simp
      omega
    · intro i hi j hj eqij
      have hi' : (i < L-1 ∧ ¬mark m (p i)) ∧ ¬mark m (p (i+1)) := by simpa [G,F,E] using hi
      have hj' : (j < L-1 ∧ ¬mark m (p j)) ∧ ¬mark m (p (j+1)) := by simpa [G,F,E] using hj
      obtain ⟨a,b,hab,eab⟩ := hg i hi
      obtain ⟨c,d,hcd,ecd⟩ := hg j hj
      apply unordered_inj inj (by omega) (by omega)
      change (p i).1/2=(p j).1/2 at eqij
      rcases eab with ⟨ai,bi⟩|⟨bi,ai⟩ <;> rcases ecd with ⟨cj,dj⟩|⟨dj,cj⟩ <;>
        simp [ai,cj] at eqij
      all_goals
        have hac : a=c := by omega
        have hbd : b=d := by omega
        rw [←hac,←hbd] at cj dj
        simp [ai,bi,cj,dj]
  have hE := card_filter_add_card_filter_not (s:=E) (fun i => mark m (p i))
  have hF := card_filter_add_card_filter_not (s:=F) (fun i => mark m (p (i+1)))
  change _ + F.card = _ at hE
  change _ + G.card = _ at hF
  have eLen : E.card=L-1 := card_range _
  omega

/-- For either checkerboard color on an even board, a simple diagonal path has this many
vertices at most. Robert Sheskey introduced the diagonal-path projection in 2009. -/
theorem diagonal_upper {m L : ℕ} (hm : 0 < m) {p : ℕ → Cell}
    (bd : ∀ i < L, (p i).1 < 2*m ∧ (p i).2 < 2*m)
    (inj : ∀ i < L, ∀ j < L, p i=p j → i=j)
    (adj : ∀ i, i+1 < L → Step (p i).1 (p (i+1)).1 ∧ Step (p i).2 (p (i+1)).2) :
    L ≤ 2*(m*(m-1))+m+1 := by
  have phase (i : ℕ) (hi : i < L) :
      ((p i).1%2=(p i).2%2 ↔ (p 0).1%2=(p 0).2%2) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (by omega)
      have h := adj i hi
      simp only [Step] at h
      omega
  by_cases h0 : (p 0).1%2=(p 0).2%2
  · exact diag_bound hm bd (fun i hi => (phase i hi).mpr h0) inj adj
  · let r (i : ℕ) : Cell := (2*m-1-(p i).1,(p i).2)
    apply diag_bound hm (p:=r)
    · intro i hi
      have h := bd i hi
      dsimp [r]
      omega
    · intro i hi
      have h := bd i hi
      have e := (phase i hi).not.mpr h0
      dsimp [r]
      omega
    · intro i hi j hj e
      have h := bd i hi
      have h' := bd j hj
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      apply inj i hi j hj
      apply Prod.ext
      · dsimp [r] at ex
        omega
      · exact ey
    · intro i hi
      have h := bd i (by omega)
      have h' := bd (i+1) hi
      have e := adj i hi
      simp only [Step, r] at e ⊢
      omega

/-- Alternative antidiagonal edge bound for the unrestricted even case of A157615.
Daniel Zagaynov's preceding proof on A157616 also allows arbitrary starts for this bound. -/
theorem even_upper (m L : ℕ) (hm : 0 < m) (h : Covers (2*m) L) :
    L ≤ (2*m)^2-2*m+2 := by
  rcases h with ⟨p,bd,inj,_,turn⟩
  have proj (s len : ℕ) (hl : ∀ i < len, 2*i+s < L) :
      len ≤ 2*(m*(m-1))+m+1 := by
    apply diagonal_upper hm (p:=fun i => p (2*i+s))
    · exact fun i hi => bd _ (hl i hi)
    · intro i hi j hj e
      have := inj _ (hl i hi) _ (hl j hj) e
      omega
    · intro i hi
      have hlast := hl (i+1) hi
      have e := turn (2*i+s) (by omega)
      rw [show 2*(i+1)+s=2*i+s+2 by omega]
      simp only [VStep, HStep, Step] at e ⊢
      omega
  have b0 := proj 0 ((L+1)/2) (by intro i hi; omega)
  have b1 := proj 1 (L/2) (by intro i hi; omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  simp only [Nat.succ_sub_one] at b0 b1
  simp only [Nat.succ_eq_add_one] at *
  rw [show (2*(k+1))^2 = 4*((k+1)*k)+4*k+4 by ring]
  omega

end Wilson

namespace Wilson
open OMA.S_oeis_a157615

private def oo (p : Cell) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 1

private theorem vbits {a b : Cell} (h : VStep a b) :
    a.1 % 2 + b.1 % 2 = 1 ∧ a.2 % 2 = b.2 % 2 := by
  obtain ⟨h, h'⟩ := h
  unfold Step at h
  constructor <;> omega

private theorem hbits {a b : Cell} (h : HStep a b) :
    a.2 % 2 + b.2 % 2 = 1 ∧ a.1 % 2 = b.1 % 2 := by
  obtain ⟨h, h'⟩ := h
  unfold Step at h
  constructor <;> omega

private theorem four {a b c d : Cell}
    (h : (VStep a b ∧ HStep b c) ∨ (HStep a b ∧ VStep b c))
    (k : (VStep b c ∧ HStep c d) ∨ (HStep b c ∧ VStep c d)) :
    oo a ∨ oo b ∨ oo c ∨ oo d := by
  unfold oo
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases k with ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩
  all_goals
    first | replace h₁ := vbits h₁ | replace h₁ := hbits h₁
    first | replace h₂ := vbits h₂ | replace h₂ := hbits h₂
    first | replace k₁ := vbits k₁ | replace k₁ := hbits k₁
    first | replace k₂ := vbits k₂ | replace k₂ := hbits k₂
    omega

theorem odd_upper (m L : ℕ) (hc : Covers (2*m+1) L) : L ≤ 4*m^2+3 := by
  classical
  obtain ⟨p, hb, hi, _, ha⟩ := hc
  have pick (i : Fin (L/4)) : ∃ t : ℕ, 4*i.val ≤ t ∧ t < 4*i.val+4 ∧ oo (p t) := by
    have hi' := i.isLt
    have h := four (ha (4*i.val) (by omega)) (ha (4*i.val+1) (by omega))
    rcases h with h | h | h | h
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
  choose t ht₁ ht₂ ht₃ using pick
  have ht (i) : t i < L := by have := ht₂ i; have := i.isLt; omega
  let f (i : Fin (L/4)) : Fin m × Fin m :=
    (⟨(p (t i)).1/2, by have := (hb _ (ht i)).1; have := (ht₃ i).1; omega⟩,
     ⟨(p (t i)).2/2, by have := (hb _ (ht i)).2; have := (ht₃ i).2; omega⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have hx := congrArg (fun x : Fin m × Fin m => x.1.val) eq
    have hy := congrArg (fun x : Fin m × Fin m => x.2.val) eq
    change (p (t i)).1/2 = (p (t j)).1/2 at hx
    change (p (t i)).2/2 = (p (t j)).2/2 at hy
    have oi := ht₃ i
    have oj := ht₃ j
    unfold oo at oi oj
    have e : p (t i) = p (t j) := Prod.ext (by omega) (by omega)
    have := hi _ (ht i) _ (ht j) e
    have := ht₁ i; have := ht₁ j; have := ht₂ i; have := ht₂ j
    apply Fin.ext
    omega
  have k := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_prod] at k
  rw [pow_two]
  omega

theorem one_upper (L : ℕ) (hc : Covers 1 L) : L ≤ 1 := by
  by_contra! h
  obtain ⟨p,hb,hi,-⟩ := hc
  have a := hb 0 (by omega)
  have b := hb 1 (by omega)
  have e : p 0 = p 1 := Prod.ext (by omega) (by omega)
  have := hi 0 (by omega) 1 (by omega) e
  omega

end Wilson
namespace Wilson
open OMA.S_oeis_a157615

def Axis (b : ℕ) (p q : Cell) : Prop := if b%2=0 then VStep p q else HStep p q

structure Route (p : ℕ → Cell) (n L d : ℕ) : Prop where
  bound : ∀ i < L, (p i).1 < n ∧ (p i).2 < n
  inj : ∀ i < L, ∀ j < L, p i = p j → i=j
  move : ∀ i, i+1<L → Axis (i+d) (p i) (p (i+1))

theorem Route.covers {p : ℕ → Cell} {n L d : ℕ} (h : Route p n L d) : Covers n L := by
  refine ⟨p,h.bound,h.inj,fun i hi => ?_,fun i hi => ?_⟩
  · have a := h.move i hi
    by_cases e : (i+d)%2=0
    · exact Or.inl (by simpa [Axis,e] using a)
    · exact Or.inr (by simpa [Axis,e] using a)
  · have a := h.move i (by omega)
    have b := h.move (i+1) hi
    by_cases e : (i+d)%2=0
    · exact Or.inl ⟨by simpa [Axis,e] using a,by simpa [Axis,show (i+1+d)%2≠0 by omega] using b⟩
    · exact Or.inr ⟨by simpa [Axis,e] using a,by simpa [Axis,show (i+1+d)%2=0 by omega] using b⟩

end Wilson
namespace Wilson
open OMA.S_oeis_a157615

private def zig (i : ℕ) := (i/2+i%2)%2
private def edgeA (i : ℕ) : Cell := (zig i,i/2)
private def edgeB (n i : ℕ) : Cell := (2+i/2,n-1-zig i)
private def reflect (n : ℕ) (s : Cell) : Cell := (n-1-s.1,n-3-s.2)
private def surround (n : ℕ) (p : ℕ → Cell) (i : ℕ) : Cell :=
  if i < 2*n-1 then edgeA i else if i < 4*n-6 then edgeB n (i-(2*n-1))
  else reflect n (p (i-(4*n-6)))

private theorem zig_inj {i j : ℕ} (h₁ : i/2=j/2) (h₂ : zig i=zig j) : i=j := by
  unfold zig at h₂
  omega

private theorem edgeA_move (i : ℕ) : Axis i (edgeA i) (edgeA (i+1)) := by
  simp only [Axis,edgeA,zig,VStep,HStep,Step]
  split <;> omega

private theorem edgeB_move (n i : ℕ) (hn : 4 ≤ n) :
    Axis (i+1) (edgeB n i) (edgeB n (i+1)) := by
  simp only [Axis,edgeB,zig,VStep,HStep,Step]
  split <;> omega

private theorem reflect_move {n a : ℕ} {v w : Cell} (hv : v.1 ≤ n-1 ∧ v.2 ≤ n-3)
    (hw : w.1 ≤ n-1 ∧ w.2 ≤ n-3) (move : Axis a v w) :
    Axis a (reflect n v) (reflect n w) := by
  unfold Axis at *
  split at move
  · next e => simp only [e,if_true,VStep,Step,reflect] at *; omega
  · next e => simp only [e,if_false,HStep,Step,reflect] at *; omega

private theorem even_extend {k L : ℕ} {p : ℕ → Cell} (_hL : 0 < L)
    (h : Route p (2*k+2) L 0) (start : p 0=(0,0)) :
    let n:=2*k+4
    Route (surround n p) n (4*n-6+L) 0 := by
  let n := 2*k+4
  change Route (surround n p) n (4*n-6+L) 0
  have hn : 4 ≤ n := by dsimp [n]; omega
  have ev : n%2=0 := by dsimp [n]; omega
  constructor
  · intro i hi
    unfold surround
    split
    · simp [edgeA,zig]; omega
    split
    · simp [edgeB,zig]; omega
    · have q := h.bound (i-(4*n-6)) (by omega)
      simp [reflect]; omega
  · intro i hi j hj eq
    have deep (i : ℕ) (hi : i < 4*n-6+L) (d : 4*n-6 ≤ i) :
        (p (i-(4*n-6))).1 < n-2 ∧ (p (i-(4*n-6))).2 < n-2 := by
      simpa [n] using h.bound (i-(4*n-6)) (by omega)
    simp only [surround] at eq
    split at eq <;> split at eq
    · have e := Prod.mk.inj eq
      exact zig_inj e.2 e.1
    · split at eq
      · have e:=congrArg Prod.fst eq
        simp [edgeA,edgeB,zig] at e; omega
      · have e:=congrArg Prod.fst eq
        have q:=deep j hj (by omega)
        simp [edgeA,reflect,zig] at e; omega
    · split at eq
      · have e:=congrArg Prod.fst eq
        simp [edgeA,edgeB,zig] at e; omega
      · split at eq
        · have e:=Prod.mk.inj eq
          simp only [Nat.add_left_cancel_iff] at e
          have ez : zig (i-(2*n-1))=zig (j-(2*n-1)) := by
            have a : zig (i-(2*n-1)) < 2 := Nat.mod_lt _ (by decide)
            have b : zig (j-(2*n-1)) < 2 := Nat.mod_lt _ (by decide)
            omega
          have zz:=zig_inj e.1 ez
          omega
        · have e:=congrArg Prod.snd eq
          simp [edgeB,reflect,zig] at e; omega
    · split at eq
      · have e:=congrArg Prod.fst eq
        have q:=deep i hi (by omega)
        simp [edgeA,reflect,zig] at e; omega
      · split at eq
        · have e:=congrArg Prod.snd eq
          simp [edgeB,reflect,zig] at e; omega
        · have q:=deep i hi (by omega)
          have s:=deep j hj (by omega)
          have e:=Prod.mk.inj eq
          have hp : p (i-(4*n-6))=p (j-(4*n-6)) := Prod.ext (by omega) (by omega)
          have zz:=h.inj _ (by omega) _ (by omega) hp
          omega
  · intro i hi
    simp only [Nat.add_zero,surround]
    split
    · split
      · exact edgeA_move _
      · split
        · have le : i=2*n-2 := by omega
          simp only [Axis,edgeA,edgeB,zig,VStep,HStep,Step]
          split <;> omega
        · omega
    · split
      · split
        · omega
        split
        · have a := edgeB_move n (i-(2*n-1)) hn
          have m : (i-(2*n-1)+1)%2=i%2 := by omega
          have st : i+1-(2*n-1)=i-(2*n-1)+1 := by omega
          simpa only [Axis,m,st] using a
        · have endi : i=4*n-7 := by omega
          have ed : i+1-(4*n-6)=0 := by omega
          rw [ed,start]
          simp only [Axis,edgeB,reflect,zig,VStep,HStep,Step]
          split <;> omega
      · split
        · omega
        split
        · omega
        · have a := h.move (i-(4*n-6)) (by omega)
          have q:=h.bound (i-(4*n-6)) (by omega)
          have s:=h.bound ((i-(4*n-6))+1) (by omega)
          have st : i+1-(4*n-6) = i-(4*n-6)+1 := by omega
          have m : (i-(4*n-6))%2=i%2 := by omega
          simp only [Axis,Nat.add_zero,m] at a
          rw [st]
          apply reflect_move
          · have en : n=2*k+4 := rfl; omega
          · have en : n=2*k+4 := rfl; omega
          · simpa only [Axis] using a

private def evenLen (k : ℕ) := 4*k^2 + 6*k + 4

theorem even_path (k : ℕ) :
    ∃ p : ℕ → Cell, Route p (2*k+2) (evenLen k) 0 ∧ p 0=(0,0) := by
  induction k with
  | zero =>
    let p (i : ℕ) : Cell := ((if i=1 ∨ i=2 then 1 else 0), (if 2 ≤ i then 1 else 0))
    refine ⟨p,⟨?_,?_,?_⟩,by decide⟩
    · intro i hi; change i < 4 at hi; interval_cases i <;> decide
    · intro i hi j hj eq; change i < 4 at hi; change j < 4 at hj
      interval_cases i <;> interval_cases j <;> simp_all [p]
    · intro i hi; change i+1 < 4 at hi; have iup : i ≤ 2 := by omega
      interval_cases i <;> simp [Axis,VStep,HStep,Step,p]
  | succ k ih =>
    obtain ⟨p,h,start⟩:=ih
    have route := even_extend (show 0 < evenLen k by simp [evenLen]) h start
    have el : 4*(2*k+4)-6+evenLen k=evenLen (k+1) := by
      rw [show 4*(2*k+4)-6=8*k+10 by omega]; unfold evenLen; ring
    dsimp only at route
    rw [el] at route
    refine ⟨surround (2*k+4) p,?_,?_⟩
    · simpa only [show 2*(k+1)+2=2*k+4 by omega] using route
    · rw [surround,if_pos (by omega)]; rfl

theorem even_lower (k : ℕ) : Covers (2*k+2) (4*k^2+6*k+4) := by
  obtain ⟨p,h,_⟩ := even_path k
  exact h.covers

end Wilson
namespace Wilson
open OMA.S_oeis_a157615

private def entry (m r c h : ℕ) : Cell :=
  let u := if h=0 then 2*c+1 else if h=3 then (if c+1=m then 2*c+1 else 2*c+3) else 2*c+2
  let v := if h < 2 then 2*r+1 else if c+1=m then 2*r+2 else 2*r
  (if r%2=0 then u else 2*m-u,v)

private theorem bound_entry {m r c h : ℕ} (hr : r < m) (hc : c < m) :
    (entry m r c h).1 < 2*m+1 ∧ (entry m r c h).2 < 2*m+1 := by
  simp only [entry]
  split_ifs <;> omega

private theorem parity_entry {m r c h : ℕ} (hc : c < m) (hh : h < 4) :
    (entry m r c h).1%2 = (if h=0 ∨ h=3 then 1 else 0) ∧
    (entry m r c h).2%2 = (if h < 2 then 1 else 0) := by
  interval_cases h <;> simp [entry] <;> split_ifs <;> omega

private theorem entry_inj {m r c h s d k : ℕ}
    (hc : c < m) (hd : d < m) (hh : h < 4) (hk : k < 4)
    (eq : entry m r c h = entry m s d k) : r=s ∧ c=d ∧ h=k := by
  have pp:=parity_entry (r:=r) hc hh
  have qq:=parity_entry (r:=s) hd hk
  rw [eq] at pp
  have e : h=k := by split_ifs at pp qq <;> omega
  subst k
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  interval_cases h <;> simp [entry] at ex ey <;> split_ifs at ex ey <;> omega

private theorem within_move {m r c h : ℕ} (hc : c < m) (hh : h < 3) :
    Axis h (entry m r c h) (entry m r c (h+1)) := by
  interval_cases h <;> simp [entry,Axis,VStep,HStep,Step] <;> (try split_ifs) <;> omega

private theorem next_col {m r c : ℕ} (hc : c+1 < m) :
    HStep (entry m r c 3) (entry m r (c+1) 0) := by
  simp [entry,HStep,Step,show c+1 ≠ m by omega]; (try split_ifs) <;> omega

private theorem next_row {m r c : ℕ} (hc : c+1=m) :
    HStep (entry m r c 3) (entry m (r+1) 0 0) := by
  simp [entry,HStep,Step,hc]
  split_ifs <;> omega

private def lead (i : ℕ) : Cell :=
  ((if i=2 then 1 else 0),(if i=0 then 1 else 0))

private theorem lead_disjoint {m r c h i : ℕ} (hc : c < m) (hh : h < 4) (hi : i < 3) :
    lead i ≠ entry m r c h := by
  intro eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  interval_cases i <;> interval_cases h <;> simp [lead,entry] at ex ey <;> split_ifs at ex ey <;> omega

private def tail (m a : ℕ) : Cell := entry m (a/4/m) (a/4%m) (a%4)

private theorem tail_route (m : ℕ) (hm : 0 < m) :
    Route (tail m) (2*m+1) (4*(m*m)) 0 := by
  have index {a : ℕ} (ha : a < 4*(m*m)) : a/4/m < m :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  constructor
  · intro i hi
    exact bound_entry (index hi) (Nat.mod_lt _ hm)
  · intro i hi j hj eq
    obtain ⟨er,ec,eh⟩ := entry_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (Nat.mod_lt _ (by decide : 0 < 4)) (Nat.mod_lt _ (by decide : 0 < 4)) eq
    change i/4/m=j/4/m at er
    change i/4%m=j/4%m at ec
    change i%4=j%4 at eh
    have e₁ := Nat.div_add_mod (i/4) m
    have e₂ := Nat.div_add_mod (j/4) m
    rw [er,ec] at e₁
    omega
  · intro i hi
    simp only [Nat.add_zero,tail]
    by_cases h : i%4 < 3
    · have idiv : (i+1)/4=i/4 := by omega
      have imod : (i+1)%4=i%4+1 := by omega
      have mv := within_move (r:=i/4/m) (Nat.mod_lt (i/4) hm) h
      rw [idiv,imod]
      simpa only [Axis,show i%4%2=i%2 by omega] using mv
    · have idiv : (i+1)/4=i/4+1 := by omega
      have eq : i%4=3 := by omega
      simp only [Axis,show i%2 ≠ 0 by omega,if_false,eq,show (i+1)%4=0 by omega,idiv]
      let j:=i/4
      have e:=Nat.div_add_mod j m
      have remL := Nat.mod_lt j hm
      change HStep (entry m (j/m) (j%m) 3) (entry m ((j+1)/m) ((j+1)%m) 0)
      by_cases c : j%m+1 < m
      · have rep : j+1=(j%m+1)+m*(j/m) := by omega
        rw [rep,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt c,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c]
        exact next_col c
      · have endc : j%m+1=m := by omega
        have rep : j+1=m*(j/m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        rw [rep,Nat.mul_div_cancel_left _ hm,Nat.mul_mod_right]
        exact next_row endc

private def odd (m i : ℕ) : Cell := if i < 3 then lead i else tail m (i-3)

theorem odd_lower (m : ℕ) (hm : 0 < m) : Covers (2*m+1) (4*(m*m)+3) := by
  have route := tail_route m hm
  apply Route.covers (p:=odd m) (d:=1)
  constructor
  · intro i hi
    unfold odd; split
    · simp [lead]; split_ifs <;> omega
    · exact route.bound _ (by omega)
  · intro i hi j hj eq
    simp only [odd] at eq
    split at eq <;> split at eq
    · have ex:=congrArg Prod.fst eq
      have ey:=congrArg Prod.snd eq
      simp [lead] at ex ey
      split_ifs at ex ey <;> omega
    · exact False.elim (lead_disjoint (Nat.mod_lt _ hm) (Nat.mod_lt _ (by decide)) (by omega) eq)
    · exact False.elim (lead_disjoint (Nat.mod_lt _ hm) (Nat.mod_lt _ (by decide)) (by omega) eq.symm)
    · have q:=route.inj _ (by omega) _ (by omega) eq; omega
  · intro i hi
    simp only [odd]
    split
    · next le =>
      interval_cases i <;> simp [lead,tail,entry,Axis,VStep,HStep,Step]
    · next ge =>
      rw [if_neg (show ¬i+1 < 3 by omega)]
      have mv:=route.move (i-3) (by omega)
      have eq : i+1-3=i-3+1 := by omega
      simp only [Nat.add_zero,Axis,show (i-3)%2=(i+1)%2 by omega] at mv
      simpa only [eq,Axis] using mv

end Wilson
private theorem wilson_one : OMA.S_oeis_a157615.Covers 1 1 := by
  refine ⟨fun _ => (0,0), ?_, ?_, ?_, ?_⟩
  · simp
  · intro i hi j hj _
    omega
  · intro i hi
    omega
  · intro i hi
    omega

theorem a157615_root_main : type_of% @OMA.S_oeis_a157615.main := by
  intro n hn
  by_cases h1 : n = 1
  · subst n
    exact ⟨wilson_one, fun _ h => Wilson.one_upper _ h⟩
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+2 := ⟨n/2-1, by omega⟩
    have sz : OMA.S_oeis_a157615.wf (2*k+2) = 4*k^2+6*k+4 := by
      simp only [OMA.S_oeis_a157615.wf, if_neg (show 2*k+2 ≠ 1 by omega),
        if_pos (show 2 ∣ 2*k+2 by omega)]
      ring_nf
      omega
    rw [sz]
    refine ⟨Wilson.even_lower k, ?_⟩
    intro L h
    change OMA.S_oeis_a157615.Covers (2*k+2) L at h
    rw [show 2*k+2 = 2*(k+1) by ring] at h
    have u := Wilson.even_upper (k+1) L (by omega) h
    ring_nf at u ⊢
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
    have hk : 0 < k := by omega
    have sz : OMA.S_oeis_a157615.wf (2*k+1) = 4*(k*k)+3 := by
      simp only [OMA.S_oeis_a157615.wf, if_neg (show 2*k+1 ≠ 1 by omega),
        if_neg (show ¬2 ∣ 2*k+1 by omega)]
      ring_nf
      have : 1 ≤ k^2 := by nlinarith [Nat.one_le_pow 2 k hk]
      omega
    rw [sz]
    exact ⟨Wilson.odd_lower k hk, fun L h => by simpa only [pow_two] using Wilson.odd_upper k L h⟩

theorem OMA.solution : OMA.R_oeis_a157615_R1.H2 :=
  fun n hn _ hm => (a157615_root_main n hn).2 hm
