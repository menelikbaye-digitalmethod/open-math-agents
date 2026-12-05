import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
RepWL special0 nonhalting for the write-1 a=1 state-0 residual split.
Donor: @marcusbuffett `BusyBeaver.BB_4.R2.H3` (BB4Sweeps, special false).
-/
-- Credit: @pageman (adaptation); sweep invariant from @marcusbuffett
namespace OMA.BB4Sp0
open Turing Turing.BusyBeaver
abbrev TM := Machine (Fin 2) (Fin 4)
abbrev Conf := Cfg (Fin 2) (Fin 4)
abbrev Side := ListBlank (Fin 2)
def special (second : Bool) : Machine (Fin 2) (Fin 4) := fun q a =>
    let entries : List ℕ := if second then [6,4,11,6,16,13,2,15] else [6,3,3,8,15,10,16,1]
    let v := entries[2*q.val+a.val]?.getD 16
    if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩, Stmt.write ⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩
      (if v % 2 = 0 then Dir.right else Dir.left))

def run (M : TM) (a b : Conf) := ∃ n, M.multiStep a n = some b
lemma joinSteps (M : TM) {a b c : Conf} {n k : ℕ} (h : M.multiStep a n = some b)
    (g : M.multiStep b k = some c) : M.multiStep a (n+k) = some c := by
  unfold Machine.multiStep at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, g]
lemma cat {M : TM} {a b c : Conf} (h : run M a b) (g : run M b c) : run M a c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := g
  exact ⟨_,joinSteps M hn hk⟩
lemma stay (M : TM) (a : Conf) : run M a a := ⟨0,rfl⟩
def config (q : Fin 4) (l : Side) (a : Fin 2) (r : Side) : Conf := ⟨q,⟨a,l,r⟩⟩
def rc (q : Fin 4) (l r : Side) := config q l r.head r.tail
def lc (q : Fin 4) (l r : Side) := config q l.tail l.head r
def w : ℕ → Side → Side
  | 0, t => t
  | n+1, t => (w n t).cons 1
lemma w_cons (n : ℕ) (l : Side) : w n (l.cons 1) = (w n l).cons 1 := by
  induction n <;> simp [w, *]
lemma w_add (m n : ℕ) (t : Side) : w m (w n t) = w (n+m) t := by
  induction m <;> simp [w, *]
def z : Side := ListBlank.mk []
@[simp] lemma hz : z.head = 0 := rfl
@[simp] lemma tz : z.tail = z := rfl
@[simp] lemma cz : z.cons 0 = z := by
  simpa only [hz,tz] using ListBlank.cons_head_tail z
lemma right {M : TM} {q q' : Fin 4} {a b : Fin 2} (l r : Side)
    (h : M q a = some (some q',Stmt.write b Dir.right)) :
    M.step (config q l a r) = some (rc q' (l.cons b) r) := by
  simp [Machine.step,config,h,rc,Tape.move]
lemma left {M : TM} {q q' : Fin 4} {a b : Fin 2} (l r : Side)
    (h : M q a = some (some q',Stmt.write b Dir.left)) :
    M.step (config q l a r) = some (lc q' l (r.cons b)) := by
  simp [Machine.step,config,h,lc,Tape.move]
lemma rscan {M : TM} {q : Fin 4} (h : M q 1 = some (some q,Stmt.write 1 Dir.right))
    (n : ℕ) (l r : Side) : run M (rc q l (w n r)) (rc q (w n l) r) := by
  induction n generalizing l with
  | zero => exact stay _ _
  | succ n ih =>
    apply cat _ (show run M (rc q (l.cons 1) (w n r)) _ from by
      simpa only [w_cons,w] using ih (l.cons 1))
    refine ⟨1,?_⟩
    simpa only [Machine.multiStep_one,rc,w,ListBlank.head_cons,ListBlank.tail_cons] using right l (w n r) h
lemma lscan {M : TM} {q : Fin 4} (h : M q 1 = some (some q,Stmt.write 1 Dir.left))
    (n : ℕ) (l r : Side) : run M (lc q (w n l) r) (lc q l (w n r)) := by
  induction n generalizing r with
  | zero => exact stay _ _
  | succ n ih =>
    apply cat _ (show run M (lc q (w n l) (r.cons 1)) _ from by
      simpa only [w_cons,w] using ih (r.cons 1))
    refine ⟨1,?_⟩
    simpa only [Machine.multiStep_one,lc,w,ListBlank.head_cons,ListBlank.tail_cons] using left (w n l) r h
def first (j k : ℕ) := config 0 (w j z) 0 (w (2*k) ((w j z).cons 0))
def second (j k : ℕ) := rc 0 (w j z) (w (2*k) ((w j z).cons 0))
def advances (M : TM) (a b : Conf) := ∃ n, 0 < n ∧ M.multiStep a n = some b
lemma starts {M : TM} {a b c : Conf} (h : M.step a = some b) (g : run M b c) : advances M a c := by
  obtain ⟨n,hn⟩ := g
  exact ⟨1+n,by omega,joinSteps M (n := 1) h hn⟩
lemma endless (M : TM) (f : ℕ → ℕ → Conf) (init : f 0 0 = Machine.init [])
    (adv : ∀ j k, ∃ x y, advances M (f j k) (f x y)) : ¬ M.IsHalting := by
  have reach (n : ℕ) : ∃ j k m, n ≤ m ∧ M.multiStep (Machine.init []) m = some (f j k) := by
    induction n with
    | zero => exact ⟨0,0,0,by omega,by simp [init]⟩
    | succ n ih =>
      obtain ⟨j,k,m,hm,h⟩ := ih
      obtain ⟨x,y,d,hd,g⟩ := adv j k
      exact ⟨x,y,m+d,by omega,joinSteps M h g⟩
  rintro h
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp h
  obtain ⟨j,k,m,hm,g⟩ := reach (n+1)
  have := Machine.multiStep_eq_none_mono hn hm
  simp_all

/- A single transition gives a one-step run. -/
lemma one {M : TM} {a b : Conf} (h : M.step a = some b) : run M a b := ⟨1, h⟩

lemma first_restart (j : ℕ) : advances (special false) (first j 0) (first 0 (j+1)) := by
  let a := w j z
  have h0 : (special false).step (first j 0) = some (rc 1 (a.cons 1) (a.cons 0)) :=
    right a (a.cons 0) rfl
  have h1 : run (special false) (rc 1 (a.cons 1) (a.cons 0)) (lc 0 (a.cons 1) (a.cons 1)) :=
    one (by simpa only [rc, ListBlank.head_cons, ListBlank.tail_cons] using
      (left (M := special false) (q := 1) (q' := 0) (a := 0) (b := 1) (a.cons 1) a rfl))
  have h2 : run (special false) (lc 0 (a.cons 1) (a.cons 1)) (first 0 (j+1)) := by
    have h : 2 * (j + 1) = j + 1 + (j + 1) := by omega
    have scan := lscan (M := special false) (q := 0) rfl (j + 1) z (w (j + 1) z)
    rw [w_add, ← h] at scan
    simpa only [a, first, lc, hz, tz, cz, w, Nat.mul_zero] using scan
  exact starts h0 (cat h1 h2)

lemma first_sweep (j k : ℕ) : advances (special false) (first j (k+1)) (first (j+1) k) := by
  let a := w j z
  let b := w (2*k) (a.cons 0)
  let u := (a.cons 1).cons 0
  let v := w (2*k) u
  have h0 : (special false).step (first j (k+1)) = some (rc 1 (a.cons 1) ((b.cons 1).cons 1)) := by
    simpa only [first, a, b, Nat.mul_succ, w] using
      right (M := special false) (q := 0) (q' := 1) (a := 0) (b := 1) a ((b.cons 1).cons 1) rfl
  have h1 : run (special false) (rc 1 (a.cons 1) ((b.cons 1).cons 1)) (rc 2 u (b.cons 1)) :=
    one (by simpa only [rc, u, ListBlank.head_cons, ListBlank.tail_cons] using
      (right (M := special false) (q := 1) (q' := 2) (a := 1) (b := 0) (a.cons 1) (b.cons 1) rfl))
  have h2 : run (special false) (rc 2 u (b.cons 1)) (rc 2 (v.cons 1) (a.cons 0)) :=
    rscan rfl (2*k+1) u (a.cons 0)
  have h3 : run (special false) (rc 2 (v.cons 1) (a.cons 0)) (lc 3 (v.cons 1) (a.cons 1)) :=
    one (by simpa only [rc, ListBlank.head_cons, ListBlank.tail_cons] using
      (left (M := special false) (q := 2) (q' := 3) (a := 0) (b := 1) (v.cons 1) a rfl))
  have h4 : run (special false) (lc 3 (v.cons 1) (a.cons 1)) (lc 0 v u) :=
    one (by simpa only [lc, u, ListBlank.head_cons, ListBlank.tail_cons] using
      (left (M := special false) (q := 3) (q' := 0) (a := 1) (b := 0) v (a.cons 1) rfl))
  have h5 : run (special false) (lc 0 v u) (first (j+1) k) := by
    simpa only [a, u, v, lc, first, w, ListBlank.head_cons, ListBlank.tail_cons] using
      lscan (M := special false) (q := 0) rfl (2*k) u u
  exact starts h0 (cat h1 (cat h2 (cat h3 (cat h4 h5))))

end OMA.BB4Sp0
open OMA.BB4Sp0 in
theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  change ¬ (special false).IsHalting
  apply endless _ first
  · simp only [first, w, cz]
    rfl
  · intro j k
    cases k with
    | zero => exact ⟨_,_,first_restart j⟩
    | succ k => exact ⟨_,_,first_sweep j k⟩

