import OMAReductions.R_BusyBeaver_BB_4_R2

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Turing BusyBeaver Machine Tape
abbrev M := Machine (Fin 2) (Fin 4)
abbrev C := Cfg (Fin 2) (Fin 4)
abbrev S := ListBlank (Fin 2)
def R (m : M) a b := ∃ n, m.multiStep a n = some b
@[simp] def T (m : M) a c := ∃ b, m.step a = some b ∧ R m b c
lemma J {m : M} {a b c n k} (h : m.multiStep a n = some b) (g : m.multiStep b k = some c) :
    m.multiStep a (n+k) = some c := by
  unfold multiStep at *; rw [n.add_comm, Function.iterate_add_apply, h, g]
lemma st {m : M} {a c} : T m a c → R m a c := fun ⟨_, h, n, g⟩ => ⟨1+n, J (n:=1) h g⟩
@[simp] def w : ℕ → S → S | 0, t => t | n+1, t => (w n t).cons 1
@[simp] lemma wc n l : w n (l.cons 1) = (w n l).cons 1 := by induction n <;> simp [*]
def z : S := .mk []
@[simp] lemma hz : z.head = 0 ∧ z.tail = z ∧ z.cons 0 = z := ⟨rfl, rfl, z.cons_head_tail⟩
@[simp] def U (d : Bool) (p c : S) : Tape (Fin 2) := cond d ⟨c.head, p, c.tail⟩ ⟨c.head, c.tail, p⟩
lemma sc {m : M} {q n p c x} d (h : m q 1 = some (some q, ⟨1, cond d .right .left⟩))
    (g : R m ⟨some q, U d (w n p) c⟩ x) : R m ⟨q, U d p (w n c)⟩ x := by
  induction n generalizing p with
  | zero => exact g
  | succ n ih => exact st (by cases d <;> simp [step, h, move, write] <;> exact ih (by simpa using g))
@[simp] def f (b : Bool) (j k : ℕ) : C := let g := w k (w k ((w j z).cons 0))
  ⟨some 0, cond b ⟨g.head, w j z, g.tail⟩ ⟨0, w j z, g⟩⟩
lemma E (m : M) (f : ℕ → ℕ → C) (i : f 0 0 = init []) (h : ∀ j k, ∃ x y, T m (f j k) (f x y)) :
    ¬ m.IsHalting := fun H => by
  have r n : ∃ j k t, n ≤ t ∧ m.multiStep (init []) t = some (f j k) := by
    induction n with
    | zero => exact ⟨0,0,0,le_rfl,by simp [i]⟩
    | succ n ih => let ⟨j,k,t,l,e⟩ := ih; let ⟨x,y,_,s,d,g⟩ := h j k; exact ⟨x,y,t+(1+d),by omega,J e (J (n:=1) s g)⟩
  let ⟨n,hn⟩ := (isHalting_iff_exists_haltsAt m).1 H
  let ⟨j,k,t,l,e⟩ := r (n+1)
  simp [multiStep_eq_none_mono hn l] at e
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R2.H3 := by
  intro b
  refine E _ (f b) (by cases b <;> simp <;> rfl) fun j k => ?_
  rcases k with _|k
  refine ⟨cond b 1 0, cond b j (j+1), ?_⟩
  on_goal 2 => refine ⟨j+1, k, ?_⟩
  all_goals cases b <;> repeat (first | exact ⟨0, rfl⟩ | (first | refine sc true (by rfl) ?_ | refine sc false (by rfl) ?_ | refine st ?_ | skip) <;> simp [step, move, write])
