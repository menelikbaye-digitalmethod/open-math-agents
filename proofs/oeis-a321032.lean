import OMAStatements.S_oeis_a321032

/-!
A stack cancels triples of equal letters. Its first return to an empty stack
determines the first excursion uniquely. If that excursion starts with a letter
`c`, its three copies of `c` enclose two sequences of excursions that start
with the other letter.

Counting by triples of letters gives the equation `U (1 - U)^2 = X` for the
series of excursions of one color. By symmetry, removing the empty and
constant words from all returns leaves twice the series of mixed words that
start with zero. The two equations give the cubic and a differential identity
whose coefficients give the recurrence.
-/

namespace OMA.TripleWords

open OMA.S_oeis_a321032

abbrev Letter := Fin 2

-- The unreduced suffix is stored in reverse order.
def push (s : List Letter) (a : Letter) : List Letter :=
  match s with
  | x :: y :: t => if a = x ∧ a = y then t else a :: s
  | _ => a :: s

def reduced (s : List Letter) : Prop :=
  ∀ (p q : List Letter) (c : Letter), s ≠ p ++ c :: c :: c :: q

lemma reduced_tail {a : Letter} {s : List Letter} (h : reduced (a :: s)) : reduced s := by
  intro p q c h'
  exact h (a :: p) q c (by simp [h'])

lemma push_reduced {s : List Letter} (hs : reduced s) (c : Letter) : reduced (push s c) := by
  have check : reduced (c :: s) ∨ ∃ tail, s = c :: c :: tail := by
    by_cases h : reduced (c :: s)
    · exact Or.inl h
    · unfold reduced at h
      push Not at h
      obtain ⟨p,q,b,he⟩ := h
      cases p with
      | nil => simpa using Or.inr (show ∃ tail, s = c :: c :: tail from by
                    simp at he
                    obtain ⟨rfl,rfl⟩ := he
                    exact ⟨q,rfl⟩)
      | cons a p =>
        have h' : s = p ++ b :: b :: b :: q := by simpa using congrArg List.tail he
        exact (hs p q b h').elim
  cases s with
  | nil => rcases check with good | ⟨t, ht⟩
           · exact good
           · simp at ht
  | cons x s =>
    cases s with
    | nil => rcases check with good | ⟨t, ht⟩
             · exact good
             · simp at ht
    | cons y ts =>
      by_cases eq : c = x ∧ c = y
      · simp only [push, if_pos eq]
        exact reduced_tail (reduced_tail hs)
      · simp only [push, if_neg eq]
        rcases check with good | ⟨t, ht⟩
        · exact good
        · simp only [List.cons.injEq] at ht
          exact (eq ⟨ht.1.symm,ht.2.1.symm⟩).elim

lemma push_three {s : List Letter} (hs : reduced s) (c : Letter) :
    push (push (push s c) c) c = s := by
  cases s with
  | nil => simp [push]
  | cons x s =>
    cases s with
    | nil => by_cases e : c = x <;> simp [push,e]
    | cons y s =>
      by_cases e : c = x
      · subst x
        by_cases h : c = y
        · subst y
          cases s with
          | nil => simp [push]
          | cons z t =>
            have hn : c ≠ z := by
              intro h
              exact hs [] t c (by simp [h])
            cases t <;> simp [push,hn]
        · cases s <;> simp [push,h]
      · simp [push,e]

def run (s w : List Letter) : List Letter := w.foldl push s

lemma run_append (s u v : List Letter) : run s (u ++ v) = run (run s u) v := by
  simp [run, List.foldl_append]

lemma run_reduced {s : List Letter} (hs : reduced s) (w : List Letter) :
    reduced (run s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons c w ih => exact ih (push_reduced hs c)

lemma empty_reduced : reduced [] := by
  intro p q c h
  have h' := congrArg List.length h
  simp at h'

lemma insert_preserves (p q : List Letter) (c : Letter) :
    run [] (p ++ [c,c,c] ++ q) = run [] (p ++ q) := by
  simp only [run_append]
  apply congrArg (fun s => run s q)
  exact push_three (run_reduced empty_reduced p) c

lemma built_empty {w : List Letter} (hw : Built w) : run [] w = [] := by
  induction hw with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨p,q,c,rfl,rfl⟩ := h
    exact (insert_preserves p q c).trans ih

lemma reduced_reverse {w : List Letter} (hw : reduced w) : reduced w.reverse := by
  intro p q c h
  apply hw q.reverse p.reverse c
  simpa using congrArg List.reverse h

lemma reduced_append_right {u v : List Letter} (h : reduced (u ++ v)) : reduced u := by
  intro p q c eq
  exact h p (q ++ v) c (by simp [eq,List.append_assoc])

lemma run_reduced_word {w : List Letter} (hw : reduced w) : run [] w = w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    rw [run_append, ih (reduced_append_right hw), List.reverse_append]
    change push w.reverse c = c :: w.reverse
    unfold push
    split
    · rename_i x y t e
      by_cases h : c = x ∧ c = y
      · have hr := reduced_reverse hw
        rw [List.reverse_append] at hr
        exact (hr [] t c (by simp [e, ← h.1, ← h.2])).elim
      · exact if_neg h
    · rfl

lemma empty_built {w : List Letter} (hw : run [] w = []) : Built w := by
  induction w using ((measure (fun w : List Letter => w.length)).wf).induction with
  | h w ih =>
    by_cases hr : reduced w
    · have he := (run_reduced_word hr).symm.trans hw
      have : w = [] := by simpa using he
      subst w
      exact Relation.ReflTransGen.refl
    · unfold reduced at hr
      push Not at hr
      obtain ⟨p,q,c,rfl⟩ := hr
      have hstep : Step (p ++ q) (p ++ c :: c :: c :: q) := by
        exact ⟨p,q,c,rfl,by simp⟩
      have hshort : (p ++ q).length < (p ++ c :: c :: c :: q).length := by simp; omega
      apply Relation.ReflTransGen.tail (ih _ hshort ?_) hstep
      exact (insert_preserves p q c).symm.trans (by simpa [List.append_assoc] using hw)

theorem built_iff_run (w : List Letter) : Built w ↔ run [] w = [] :=
  ⟨built_empty, empty_built⟩


-- When the stack is empty, a restricted word can start only with the other letter.
def Allowed (a : Letter) (w : List Letter) : Prop :=
  ∀ p c q, w = p ++ c :: q → run [] p = [] → c ≠ a

def Closed (w : List Letter) : Prop := run [] w = []

def Away (a : Letter) (w : List Letter) : Prop := Closed w ∧ Allowed a w

def Excursion (a : Letter) (w : List Letter) : Prop :=
  w.head? = some a ∧ Closed w ∧
    ∀ p q : List Letter, w = p ++ q → p ≠ [] → q ≠ [] → ¬ Closed p

lemma push_frame (u s : List Letter) (a c : Letter) (h : u.getLast? ≠ some a)
    (hc : u = [] → c ≠ a) :
    push (u ++ a :: s) c = push u c ++ a :: s := by
  cases u with
  | nil => cases s <;> simp [push,hc rfl]
  | cons x xs =>
    cases xs with
    | nil =>
      have hx : x ≠ a := by simpa using h
      by_cases he : c = x
      · subst c
        simp [push,hx]
      · simp [push,he]
    | cons y ys =>
      simp only [List.cons_append, push]
      split <;> rfl

lemma push_last {u : List Letter} {c a : Letter} (h : u.getLast? ≠ some a)
    (hc : u = [] → c ≠ a) :
    (push u c).getLast? ≠ some a := by
  cases u with
  | nil => simpa [push] using hc rfl
  | cons x xs =>
    cases xs with
    | nil => simpa [push] using h
    | cons y ys =>
      cases ys with
      | nil =>
        by_cases eq : c = x ∧ c = y
        · simp [show push [x,y] c = [] from if_pos eq]
        · simpa only [push,if_neg eq,List.getLast?_cons_cons] using h
      | cons z zs =>
        by_cases eq : c = x ∧ c = y
        · simpa only [push,if_pos eq,List.getLast?_cons_cons] using h
        · simpa only [push,if_neg eq,List.getLast?_cons_cons] using h

lemma run_cons (s : List Letter) (c : Letter) (w : List Letter) :
    run s (c :: w) = run (push s c) w := rfl

lemma run_singleton (s : List Letter) (c : Letter) :
    run s [c] = push s c := rfl

lemma allowed_prefix {a : Letter} {u v : List Letter} (h : Allowed a (u ++ v)) :
    Allowed a u := by
  intro p c q eq hp
  exact h p c (q ++ v) (by simp [eq,List.append_assoc]) hp

lemma lift_run {a : Letter} (s : List Letter) {w : List Letter} (h : Allowed a w) :
    run (a :: s) w = run [] w ++ a :: s ∧ (run [] w).getLast? ≠ some a := by
  induction w using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton w c ih =>
    obtain ⟨eq, last⟩ := ih (allowed_prefix h)
    have hc (he : run [] w = []) : c ≠ a := h w c [] rfl he
    simp only [run_append, run_singleton, eq]
    exact ⟨push_frame _ _ _ _ last hc, push_last last hc⟩

lemma first_cut {a : Letter} {w : List Letter} (h : ¬ Allowed a w) :
    ∃ p q : List Letter, w = p ++ a :: q ∧ Away a p := by
  classical
  unfold Allowed at h
  push Not at h
  obtain ⟨p,c,q,eq,hp,hc⟩ := h
  subst c
  let P (n : ℕ) := ∃ p q : List Letter, w = p ++ a :: q ∧ Closed p ∧ p.length = n
  have hex : ∃ n, P n := ⟨p.length,p,q,eq,hp,rfl⟩
  obtain ⟨u,v,he,hu,hul⟩ := Nat.find_spec hex
  refine ⟨u,v,he,hu,?_⟩
  intro p c q eq hp hc
  subst c
  have hlt : p.length < Nat.find hex := by rw [←hul,eq]; simp
  apply Nat.find_min hex hlt
  exact ⟨p,q ++ a :: v,by simp [he,eq,List.append_assoc],hp,rfl⟩

lemma returning_cut {a : Letter} {s w : List Letter}
    (h : run (a :: s) w = []) :
    ∃ p q : List Letter, w = p ++ a :: q ∧ Away a p := by
  apply first_cut
  intro allowed
  rw [(lift_run s allowed).1] at h
  simp at h

lemma away_frame {a : Letter} {p : List Letter} (h : Away a p) (s : List Letter) :
    run (a :: s) p = a :: s := by
  have hp : run [] p = [] := h.1
  simp [(lift_run s h.2).1,hp]

lemma first_excursion {a : Letter} {w : List Letter} (h : Closed (a :: w)) :
    ∃ u v r, w = u ++ a :: (v ++ a :: r) ∧ Away a u ∧ Away a v ∧ Closed r := by
  change run [a] w = [] at h
  obtain ⟨u,w',rfl,hu⟩ := returning_cut h
  have h' : run [a,a] w' = [] := by
    simpa only [run_append,away_frame hu [], run_cons,show push [a] a = [a,a] from rfl] using h
  obtain ⟨v,r,rfl,hv⟩ := returning_cut h'
  have h'' : Closed r := by
    unfold Closed
    simpa only [run_append,away_frame hv [a],run_cons,show push [a,a] a = [] from by simp [push]]
      using h'
  exact ⟨u,v,r,rfl,hu,hv,h''⟩


private lemma cut_unique {a : Letter} {u v r s : List Letter} (hu : Away a u) (hv : Away a v)
    (h : u ++ a :: r = v ++ a :: s) : u = v ∧ r = s := by
  have common {u v r s : List Letter} (hv : Away a v) (hu : Away a u)
      (h : u ++ a :: r = v ++ a :: s) (hpre : u <+: v) : u = v ∧ r = s := by
    obtain ⟨t,rfl⟩ := hpre
    simp only [List.append_assoc,List.append_cancel_left_eq] at h
    cases t with
    | nil => exact ⟨by simp, by simpa using h⟩
    | cons b t =>
      have eq : a = b := (List.cons.inj h).1
      subst b
      exact (hv.2 u a t rfl hu.1 rfl).elim
  by_cases hle : u.length ≤ v.length
  · apply common hv hu h
    exact (List.isPrefix_append_of_length hle).mp ⟨a :: r, h⟩
  · have hvu : v.length ≤ u.length := by omega
    have ⟨e₁,e₂⟩ := common hu hv h.symm
      ((List.isPrefix_append_of_length hvu).mp ⟨a :: s,h.symm⟩)
    exact ⟨e₁.symm,e₂.symm⟩

-- A branch goes around one 3-cycle, with excursions into the other direction
-- allowed at each of its two intermediate vertices.
def branch (a : Letter) (u v : List Letter) : List Letter :=
  a :: (u ++ a :: (v ++ [a]))

private lemma branch_append (a : Letter) (u v r : List Letter) :
    branch a u v ++ r = a :: (u ++ a :: (v ++ a :: r)) := by
  simp [branch,List.append_assoc]

private lemma branch_unique {a : Letter} {u v u' v' r r' : List Letter}
    (hu : Away a u) (hv : Away a v) (hu' : Away a u') (hv' : Away a v')
    (h : branch a u v ++ r = branch a u' v' ++ r') : u = u' ∧ v = v' ∧ r = r' := by
  simp only [branch_append,List.cons.injEq,true_and] at h
  obtain ⟨e₁,e⟩ := cut_unique hu hu' h
  have ⟨e₂,e₃⟩ := cut_unique hv hv' e
  exact ⟨e₁,e₂,e₃⟩

lemma branch_closed {a : Letter} {u v : List Letter} (hu : Away a u) (hv : Away a v) :
    Closed (branch a u v) := by
  unfold Closed branch
  rw [run_cons,run_append,run_cons,run_append]
  change run (run (push (run [a] u) a) v) [a] = []
  simp only [away_frame hu [],show push [a] a = [a,a] from rfl,away_frame hv [a],run_singleton]
  simp [push]

lemma branch_excursion {a : Letter} {u v : List Letter} (hu : Away a u) (hv : Away a v) :
    Excursion a (branch a u v) := by
  refine ⟨rfl, branch_closed hu hv, ?_⟩
  intro p q h hp hq hc
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil hp
  have eq : a = b := by simpa [branch] using congrArg List.head? h
  subst b
  obtain ⟨u',v',r,he,hu',hv',hr⟩ := first_excursion hc
  have ep : a :: t = branch a u' v' ++ r := by rw [he,branch_append]
  have hh : branch a u v ++ [] = branch a u' v' ++ (r ++ q) := by
    simpa only [List.append_nil,←List.append_assoc,←ep] using h
  have eq' := (branch_unique hu hv hu' hv' hh).2.2
  exact hq (List.append_eq_nil_iff.mp eq'.symm).2

lemma excursion_branch {a : Letter} {w : List Letter} (h : Excursion a w) :
    ∃ u v, Away a u ∧ Away a v ∧ w = branch a u v := by
  cases w with
  | nil => simp [Excursion] at h
  | cons b t =>
    have eq : b = a := by simpa using h.1
    subst b
    obtain ⟨u,v,r,he,hu,hv,hr⟩ := first_excursion h.2.1
    have es : a :: t = branch a u v ++ r := by rw [he,branch_append]
    have er : r = [] := by
      by_contra hn
      exact h.2.2 _ _ es (by simp [branch]) hn (branch_closed hu hv)
    exact ⟨u,v,hu,hv,by simpa [er] using es⟩

lemma excursion_prefix {a b : Letter} {u v : List Letter} (hu : Excursion a u)
    (hv : Excursion b v) (h : u <+: v) : u = v := by
  obtain ⟨r,rfl⟩ := h
  by_cases hr : r = []
  · simp [hr]
  · have hn : u ≠ [] := by intro h; simpa [h] using hu.1
    exact (hv.2.2 u r rfl hn hr hu.2.1).elim

lemma take_first {w : List Letter} (h : Closed w) (hn : w ≠ []) :
    ∃ a u v, Excursion a u ∧ Closed v ∧ w = u ++ v := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨u,v,r,he,hu,hv,hr⟩ := first_excursion h
  exact ⟨a,branch a u v,r,branch_excursion hu hv,hr,by rw [he,branch_append]⟩

lemma allowed_excursion {a b : Letter} {u v : List Letter} (he : Excursion b u) :
    Allowed a (u ++ v) ↔ b ≠ a ∧ Allowed a v := by
  have hn : u ≠ [] := by intro h; simpa [h] using he.1
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil hn
      have hc : c = b := by simpa using he.1
      subst c
      exact h [] b (t ++ v) rfl rfl
    · intro p c q eq hp
      exact h (u ++ p) c q (by simp [eq,List.append_assoc])
        (by rw [run_append,show run [] u = [] from he.2.1,hp])
  · rintro ⟨hba,hv⟩ p c q h hp
    by_cases hlen : u.length ≤ p.length
    · have pref : u <+: p := (List.isPrefix_append_of_length hlen).mp ⟨v,h⟩
      obtain ⟨t,rfl⟩ := pref
      simp only [List.append_assoc,List.append_cancel_left_eq] at h
      rw [run_append,show run [] u = [] from he.2.1] at hp
      exact hv t c q h hp
    · have small : (p ++ [c]).length ≤ u.length := by simp; omega
      have pref : p ++ [c] <+: u := (List.isPrefix_append_of_length small).mp
        ⟨q,by simpa [List.append_assoc] using h.symm⟩
      obtain ⟨t,ht⟩ := pref
      have e : u = p ++ c :: t := by simpa [List.append_assoc] using ht.symm
      have ep : p = [] := by
        by_contra hn'
        exact he.2.2 p (c :: t) e hn' (by simp) hp
      have eq : c = b := by simpa [ep,e] using he.1
      exact eq.symm ▸ hba

lemma closed_append {u v : List Letter} (hu : Closed u) (hv : Closed v) : Closed (u ++ v) := by
  unfold Closed at *
  rwa [run_append,hu]

lemma closed_triples {w : List Letter} (h : Closed w) : 3 ∣ w.length := by
  have h' := empty_built h
  clear h
  induction h' with
  | refl => simp
  | tail _ step ih =>
    obtain ⟨p,q,c,rfl,rfl⟩ := step
    have hlen : (p ++ [c,c,c] ++ q).length = (p ++ q).length + 3 := by simp; omega
    rw [hlen]
    exact dvd_add ih (dvd_refl 3)


open PowerSeries

noncomputable def allWords (l : ℕ) : Finset (List Letter) :=
  Finset.univ.image (fun u : Fin l → Letter => List.ofFn u)

lemma mem_allWords {l : ℕ} {w : List Letter} : w ∈ allWords l ↔ w.length = l := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst l
    exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

abbrev Lang := List Letter → Prop

noncomputable def words (P : Lang) (n : ℕ) : Finset (List Letter) :=
  open Classical in (allWords (3*n)).filter P

lemma mem_words {P : Lang} {n : ℕ} {w : List Letter} :
    w ∈ words P n ↔ w.length = 3*n ∧ P w := by
  classical
  simp [words,mem_allWords]

noncomputable def series (P : Lang) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((words P n).card : ℚ)

def Graded (P : Lang) := ∀ w, P w → 3 ∣ w.length

lemma graded_closed : Graded Closed := fun _ => closed_triples
lemma graded_away (a : Letter) : Graded (Away a) := fun _ h => closed_triples h.1
lemma graded_excursion (a : Letter) : Graded (Excursion a) := fun _ h => closed_triples h.2.1

lemma series_congr {P Q : Lang} (h : ∀ w, P w ↔ Q w) : series P = series Q := by
  ext n
  apply congrArg (Nat.cast (R := ℚ))
  congr 1
  ext w
  simp [mem_words,h]

lemma series_empty : series (· = []) = 1 := by
  ext n
  cases n with
  | zero =>
    have h : words (· = []) 0 = {[]} := by
      ext w
      simp [mem_words]
    simp [series,h,PowerSeries.coeff_one]
  | succ n =>
    have h : words (· = []) (n+1) = ∅ := by
      ext w
      simp only [mem_words,Finset.notMem_empty,iff_false]
      rintro ⟨hlen,rfl⟩
      simp at hlen
    simp [series,h,PowerSeries.coeff_one]

lemma series_union {P Q : Lang} (hd : ∀ w, P w → ¬ Q w) :
    series (fun w => P w ∨ Q w) = series P + series Q := by
  classical
  ext n
  have h : words (fun w => P w ∨ Q w) n = words P n ∪ words Q n := by
    ext w
    simp [mem_words,and_or_left]
  have dis : Disjoint (words P n) (words Q n) :=
    Finset.disjoint_left.mpr fun w h₁ h₂ => hd w (mem_words.mp h₁).2 (mem_words.mp h₂).2
  simp [series,h,Finset.card_union_of_disjoint dis]

-- A binary construction with a fixed length overhead and unique constituent words
-- translates directly to multiplication of their ordinary generating functions.
private noncomputable def pairs (P Q : Lang) (n : ℕ) :
    Finset ((ℕ × ℕ) × (List Letter × List Letter)) :=
  open Classical in
  (Finset.HasAntidiagonal.antidiagonal n).biUnion fun ij => 
    (((words P ij.1).product (words Q ij.2)).image (fun uv => (ij,uv)))

private lemma mem_pairs {P Q : Lang} {n : ℕ} {i j : ℕ} {u v : List Letter} :
    ((i,j),u,v) ∈ pairs P Q n ↔
      i+j=n ∧ (u.length=3*i ∧ P u) ∧ (v.length=3*j ∧ Q v) := by
  classical
  simp [pairs,mem_words,Prod.ext_iff]

private lemma card_pairs (P Q : Lang) (n : ℕ) :
    (pairs P Q n).card = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (words P ij.1).card * (words Q ij.2).card := by
  classical
  unfold pairs
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro ij _
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    exact Finset.card_product _ _
  · intro ij _ kl _ hne
    apply Finset.disjoint_left.mpr
    rintro x h₁ h₂
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp h₂
    exact hne (Prod.mk.inj e).1.symm

lemma series_build {P Q W : Lang} (pGrade : Graded P) (qGrade : Graded Q)
    (k : ℕ) (build : List Letter → List Letter → List Letter)
    (size : ∀ u v, (build u v).length = u.length + v.length + 3*k)
    (unique : ∀ u v u' v', P u → Q v → P u' → Q v' →
      build u v = build u' v' → u=u' ∧ v=v')
    (language : ∀ w, W w ↔ ∃ u v, P u ∧ Q v ∧ w=build u v) :
    series W = X^k * (series P * series Q) := by
  classical
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  split
  · rename_i h
    have count : (words W n).card = (pairs P Q (n-k)).card := by
      symm
      apply Finset.card_bij (fun x _ => build x.2.1 x.2.2)
      · rintro ⟨⟨i,j⟩,u,v⟩ hp
        obtain ⟨hn,⟨hu,hp⟩,hv,hq⟩ := mem_pairs.mp hp
        exact mem_words.mpr ⟨by rw [size,hu,hv]; omega, (language _).mpr ⟨u,v,hp,hq,rfl⟩⟩
      · rintro ⟨⟨i,j⟩,u,v⟩ ah ⟨⟨i',j'⟩,u',v'⟩ bh he
        obtain ⟨_,⟨hu,hp⟩,hv,hq⟩ := mem_pairs.mp ah
        obtain ⟨_,⟨hu',hp'⟩,hv',hq'⟩ := mem_pairs.mp bh
        obtain ⟨rfl,rfl⟩ := unique u v u' v' hp hq hp' hq' he
        have iEq : i=i' := by omega
        have jEq : j=j' := by omega
        simp [iEq,jEq]
      · intro w hw
        obtain ⟨hlen,hw⟩ := mem_words.mp hw
        obtain ⟨u,v,hp,hq,rfl⟩ := (language w).mp hw
        obtain ⟨i,hi⟩ := pGrade u hp
        obtain ⟨j,hj⟩ := qGrade v hq
        have ij : i+j=n-k := by rw [size,hi,hj] at hlen; omega
        exact ⟨⟨(i,j),u,v⟩,mem_pairs.mpr ⟨ij,⟨hi,hp⟩,hj,hq⟩,rfl⟩
    rw [series,PowerSeries.coeff_mk,count,card_pairs,PowerSeries.coeff_mul]
    push_cast
    simp only [series,PowerSeries.coeff_mk]
  · rename_i h
    have empty : words W n = ∅ := by
      ext w
      simp only [mem_words,Finset.notMem_empty,iff_false]
      rintro ⟨hl,hw⟩
      obtain ⟨u,v,_,_,rfl⟩ := (language _).mp hw
      rw [size] at hl
      omega
    simp [series,empty]

lemma series_branch (a : Letter) :
    series (Excursion a) = X * (series (Away a))^2 := by
  have h := series_build (graded_away a) (graded_away a) 1 (branch a)
    (by intro u v; simp [branch]; omega)
    (by
      intro u v u' v' hu hv hu' hv' he
      have h' := branch_unique hu hv hu' hv' (by simpa using he : branch a u v ++ [] = branch a u' v' ++ [])
      exact ⟨h'.1,h'.2.1⟩)
    (by
      intro w
      exact ⟨excursion_branch,by rintro ⟨u,v,hu,hv,rfl⟩; exact branch_excursion hu hv⟩)
  simpa [pow_two] using h

def Join (P Q : Lang) (w : List Letter) : Prop :=
  ∃ u v, P u ∧ Q v ∧ w = u ++ v

lemma series_join {P Q : Lang} (hp : Graded P) (hq : Graded Q)
    (unique : ∀ u v, P u → P v → u <+: v → u=v) :
    series (Join P Q) = series P * series Q := by
  have joinUnique u v u' v' (hu : P u) (_ : Q v) (hu' : P u') (_ : Q v')
      (h : u ++ v = u' ++ v') : u=u' ∧ v=v' := by
    rcases List.append_eq_append_iff.mp h with ⟨r,h₁,h₂⟩ | ⟨r,h₁,h₂⟩
    · have eq := unique u u' hu hu' ⟨r,h₁.symm⟩
      exact ⟨eq,by simpa [eq] using h⟩
    · have eq := (unique u' u hu' hu ⟨r,h₁.symm⟩).symm
      exact ⟨eq,by simpa [eq] using h⟩
  simpa using series_build hp hq 0 List.append (by simp) joinUnique (by intro; rfl)

def Primitive (w : List Letter) : Prop := ∃ a, Excursion a w

lemma primitive_prefix {u v : List Letter} : Primitive u → Primitive v → u <+: v → u = v := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  exact excursion_prefix ha hb h

lemma graded_primitive : Graded Primitive := by
  rintro w ⟨c,hc⟩
  exact graded_excursion c w hc

lemma closed_decomp (w : List Letter) : Closed w ↔ w=[] ∨ Join Primitive Closed w := by
  constructor
  · intro h
    by_cases hn : w = []
    · exact Or.inl hn
    · obtain ⟨a,u,v,hu,hv,e⟩ := take_first h hn
      exact Or.inr ⟨u,v,⟨a,hu⟩,hv,e⟩
  · rintro (rfl | ⟨u,v,⟨a,hu⟩,hv,rfl⟩)
    · rfl
    · exact closed_append hu.2.1 hv

lemma closed_series :
    series Closed = 1 + series Primitive * series Closed := by
  conv_lhs => rw [series_congr closed_decomp]
  rw [series_union,series_empty,
    series_join graded_primitive graded_closed (fun _ _ => primitive_prefix)]
  rintro w rfl ⟨u,v,⟨c,hc⟩,_,e⟩
  have hu : u=[] := (List.append_eq_nil_iff.mp e.symm).1
  simp [hu,Excursion] at hc

lemma away_decomp {a b : Letter} (hne : a ≠ b) (w : List Letter) :
    Away a w ↔ w=[] ∨ Join (Excursion b) (Away a) w := by
  constructor
  · intro h
    by_cases hn : w = []
    · exact Or.inl hn
    · obtain ⟨c,u,v,hu,hv,rfl⟩ := take_first h.1 hn
      obtain ⟨hc,ha⟩ := (allowed_excursion hu).mp h.2
      have eq : c = b := by
        have hab : a.val ≠ b.val := fun eq => hne (Fin.val_injective eq)
        have hca : c.val ≠ a.val := fun eq => hc (Fin.val_injective eq)
        apply Fin.val_injective
        have ap := a.isLt
        have bp := b.isLt
        have cp := c.isLt
        omega
      subst c
      exact Or.inr ⟨u,v,hu,⟨hv,ha⟩,rfl⟩
  · rintro (rfl | ⟨u,v,hu,hv,rfl⟩)
    · exact ⟨rfl,by intro p c q eq; have := congrArg List.length eq; simp at this⟩
    · exact ⟨closed_append hu.2.1 hv.1,(allowed_excursion hu).mpr ⟨hne.symm,hv.2⟩⟩

lemma away_series {a b : Letter} (hne : a ≠ b) :
    series (Away a) = 1 + series (Excursion b) * series (Away a) := by
  conv_lhs => rw [series_congr (away_decomp hne)]
  rw [series_union,series_empty,
    series_join (graded_excursion b) (graded_away a) (fun _ _ => excursion_prefix)]
  rintro w rfl ⟨u,v,hu,_,e⟩
  have he := (List.append_eq_nil_iff.mp e.symm).1
  simp [Excursion,he] at hu

lemma primitive_series : series Primitive = series (Excursion 0) + series (Excursion 1) := by
  rw [series_congr (Q := fun w => Excursion 0 w ∨ Excursion 1 w),series_union]
  · intro w h₀ h₁
    have h : (0 : Letter) = 1 := Option.some.inj (h₀.1.symm.trans h₁.1)
    exact (by decide : (0 : Letter) ≠ 1) h
  · intro w
    constructor
    · rintro ⟨a,h⟩
      fin_cases a
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩



private def flip (c : Letter) : Letter := if c = 0 then 1 else 0

private lemma flip_involutive (c : Letter) : flip (flip c) = c := by fin_cases c <;> decide
private lemma flip_injective : Function.Injective flip :=
  Function.Involutive.injective flip_involutive

private lemma flip_eq_iff (a b : Letter) : flip a = flip b ↔ a = b :=
  flip_injective.eq_iff

private lemma map_flip_twice (w : List Letter) : (w.map flip).map flip = w := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [flip_involutive,ih]

private lemma flip_push (s : List Letter) (c : Letter) :
    (push s c).map flip = push (s.map flip) (flip c) := by
  cases s with
  | nil => rfl
  | cons b s =>
    cases s with
    | nil => rfl
    | cons a t =>
      by_cases h : c = b ∧ c = a
      · simp only [push, List.map_cons,flip_eq_iff, if_pos h]
      · simp only [push, List.map_cons,flip_eq_iff, if_neg h]

private lemma flip_run (s w : List Letter) :
    (run s w).map flip = run (s.map flip) (w.map flip) := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih => simp only [List.map_cons,run_cons,ih,flip_push]

private lemma flip_closed (w : List Letter) : Closed (w.map flip) ↔ Closed w := by
  unfold Closed
  rw [show run ([] : List Letter) (w.map flip) = (run [] w).map flip from (flip_run [] w).symm]
  exact List.map_eq_nil_iff

private lemma flip_allowed {a : Letter} {w : List Letter} (h : Allowed a w) :
    Allowed (flip a) (w.map flip) := by
  intro p c q eq hp hc
  have eq' := congrArg (List.map flip) eq
  rw [map_flip_twice,List.map_append,List.map_cons] at eq'
  have hp' : Closed (p.map flip) := (flip_closed p).mpr hp
  exact h (p.map flip) (flip c) (q.map flip) eq' hp' (by simp [hc,flip_involutive])

private lemma series_flip {P Q : Lang} (h : ∀ w, P w ↔ Q (w.map flip)) : series P = series Q := by
  classical
  ext n
  apply congrArg (Nat.cast (R := ℚ))
  apply Finset.card_bij (fun w _ => w.map flip)
  · intro w hw
    have ⟨hl,hp⟩ := mem_words.mp hw
    exact mem_words.mpr ⟨by simpa using hl,(h w).mp hp⟩
  · intro u _ v _ he
    simpa only [map_flip_twice] using congrArg (List.map flip) he
  · intro w hw
    have ⟨hl,hq⟩ := mem_words.mp hw
    refine ⟨w.map flip,mem_words.mpr ⟨by simpa using hl, (h _).mpr ?_⟩,map_flip_twice w⟩
    rwa [map_flip_twice]

private lemma away_equal : series (Away 0) = series (Away 1) := by
  apply series_flip
  intro w
  constructor
  · intro ⟨hc,ha⟩
    exact ⟨(flip_closed _).mpr hc,flip_allowed ha⟩
  · intro ⟨hc,ha⟩
    refine ⟨(flip_closed _).mp hc, ?_⟩
    simpa only [map_flip_twice,show flip 1 = 0 from rfl] using flip_allowed ha

private lemma excursion_equal : series (Excursion 0) = series (Excursion 1) := by
  rw [series_branch 0,series_branch 1,away_equal]

private def Mixed (c : Letter) (w : List Letter) : Prop :=
  Closed w ∧ w.head? = some c ∧ 0 ∈ w ∧ 1 ∈ w

private def Mono (c : Letter) (w : List Letter) : Prop :=
  w ≠ [] ∧ w = List.replicate w.length c

private def Geometric : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n=0 then 0 else 1

private lemma replicate_closed (c : Letter) (n : ℕ) :
    Closed (List.replicate (3*n) c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : 3*(n+1) = 3*n+3 := by omega
    rw [hlen,List.replicate_add]
    apply closed_append ih
    simp [Closed,run,push]

private lemma mono_closed {w : List Letter} {c : Letter} (h : Mono c w)
    (hlen : 3 ∣ w.length) : Closed w := by
  obtain ⟨n,hn⟩ := hlen
  rw [h.2,hn]
  exact replicate_closed c n

private lemma series_mono (c : Letter) : series (Mono c) = Geometric := by
  ext n
  by_cases h : n=0
  · subst n
    have hn : words (Mono c) 0 = ∅ := by
      ext w
      simp only [mem_words,Finset.notMem_empty,iff_false]
      rintro ⟨hlen,hw,-⟩
      exact hw (by simpa using hlen)
    simp [series,Geometric,hn]
  · have hn : words (Mono c) n = {List.replicate (3*n) c} := by
      ext w
      simp only [Finset.mem_singleton,mem_words,Mono]
      constructor
      · rintro ⟨hl,_,hw⟩
        rwa [hl] at hw
      · rintro rfl
        simp [h]
    simp [series,Geometric,h,hn]

private lemma series_mixed_equal : series (Mixed 0) = series (Mixed 1) := by
  apply series_flip
  intro w
  have zero (c : Letter) : flip c = 0 ↔ c = 1 := by fin_cases c <;> decide
  have one (c : Letter) : flip c = 1 ↔ c = 0 := by fin_cases c <;> decide
  have head : (w.map flip).head? = some 1 ↔ w.head? = some 0 := by
    cases w <;> simp [one]
  have memZero : 0 ∈ w.map flip ↔ 1 ∈ w := by simp [List.mem_map,zero]
  have memOne : 1 ∈ w.map flip ↔ 0 ∈ w := by simp [List.mem_map,one]
  simp only [Mixed,flip_closed,head,memZero,memOne]
  tauto

private lemma is_const {c : Letter} {w : List Letter} (h : ∀ x ∈ w, x=c) :
    w = List.replicate w.length c := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    have hw := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.length_cons,List.replicate_succ,hx,List.cons.injEq,true_and] using hw

private lemma binary (c : Letter) : c=0 ∨ c=1 := by fin_cases c <;> decide

private lemma classify {w : List Letter} (hw : Closed w) :
    w=[] ∨ (Mono 0 w ∨ Mono 1 w) ∨ (Mixed 0 w ∨ Mixed 1 w) := by
  by_cases hn : w=[]
  · exact Or.inl hn
  · by_cases h0 : (0 : Letter) ∈ w
    · by_cases h1 : (1 : Letter) ∈ w
      · obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil hn
        rcases binary c with h|h
        · exact Or.inr (Or.inr (Or.inl ⟨hw,by simp [h],h0,h1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hw,by simp [h],h0,h1⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨hn, is_const (fun x hx =>
          (binary x).resolve_right (fun e => h1 (e ▸ hx)))⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hn, is_const (fun x hx =>
        (binary x).resolve_left (fun e => h0 (e ▸ hx)))⟩))

private lemma class_disjoint₁ (w : List Letter) (h : w=[]) :
    ¬ ((Mono 0 w ∨ Mono 1 w) ∨ (Mixed 0 w ∨ Mixed 1 w)) := by
  subst w
  simp [Mono,Mixed]

private lemma class_disjoint₂ (w : List Letter) (h : Mono 0 w ∨ Mono 1 w) :
    ¬ (Mixed 0 w ∨ Mixed 1 w) := by
  have h' (c b : Letter) (he : Mono c w) (hm : Mixed b w) : False := by
    rcases binary c with h0|h1
    · have hm1 := hm.2.2.2
      rw [he.2,h0] at hm1
      simp at hm1
    · have hm0 := hm.2.2.1
      rw [he.2,h1] at hm0
      simp at hm0
  rintro (m|m)
  all_goals rcases h with h|h
  all_goals exact h' _ _ h m

private lemma mono_disjoint (w : List Letter) (h : Mono 0 w) : ¬ Mono 1 w := by
  intro h'
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil h.1
  have eq : (0 : Letter) = 1 := by
    have eq := congrArg List.head? (h.2.symm.trans h'.2)
    simp [List.head?_replicate] at eq
  exact (by decide : (0 : Letter) ≠ 1) eq

private lemma mixed_disjoint (w : List Letter) (h : Mixed 0 w) : ¬ Mixed 1 w := by
  intro h'
  exact (by decide : (0 : Letter) ≠ 1) (Option.some.inj (h.2.1.symm.trans h'.2.1))

private lemma closed_series_count :
    series Closed = 1 + 2*Geometric + 2*series (Mixed 0) := by
  have he (n : ℕ) : words Closed n = words
      (fun w => w=[] ∨ (Mono 0 w ∨ Mono 1 w) ∨ (Mixed 0 w ∨ Mixed 1 w)) n := by
    ext w
    simp only [mem_words,and_congr_right_iff]
    intro hlen
    refine ⟨classify,?_⟩
    rintro (rfl | (m|m) | (m|m))
    · rfl
    · exact mono_closed m ⟨n,hlen⟩
    · exact mono_closed m ⟨n,hlen⟩
    · exact m.1
    · exact m.1
  calc
    _ = series (fun w => w=[] ∨ (Mono 0 w ∨ Mono 1 w) ∨ (Mixed 0 w ∨ Mixed 1 w)) := by
      ext n
      simp only [series,PowerSeries.coeff_mk,he n]
    _ = _ := by
      rw [series_union class_disjoint₁,series_empty,series_union class_disjoint₂,
        series_union mono_disjoint,series_union mixed_disjoint,series_mono,series_mono,
        ← series_mixed_equal]
      ring

private lemma ascending_iff {n : ℕ} (w : Fin n → Letter) :
    Ascending w ↔ (List.ofFn w).head? = some 0 ∧ 0 ∈ List.ofFn w ∧ 1 ∈ List.ofFn w := by
  classical
  cases n with
  | zero => simp [Ascending]
  | succ n =>
    have hhead : (List.ofFn w).head? = some (w 0) := by simp [List.ofFn_succ]
    rw [hhead]
    simp only [Ascending,Option.some.injEq,List.mem_ofFn]
    constructor
    · rintro ⟨h0,h1,h⟩
      have hz : w 0 = 0 := (binary (w 0)).resolve_right (fun e => by
        obtain ⟨j,hj,_⟩ := h 0 e
        exact (not_lt_of_ge (Fin.zero_le j)) hj)
      exact ⟨hz,h0,h1⟩
    · rintro ⟨hz,h0,h1⟩
      refine ⟨h0,h1,fun i hi => ⟨0,?_,hz⟩⟩
      have hn : i ≠ 0 := by rintro rfl; rw [hz] at hi; exact (by decide : (0 : Letter) ≠ 1) hi
      exact lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hn)

private lemma series_a : series (Mixed 0) = OMA.S_oeis_a321032.A := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [series, A, PowerSeries.coeff_mk]
  apply congrArg (Nat.cast (R := ℚ))
  symm
  unfold a
  apply Finset.card_bij (fun w _ => List.ofFn w)
  · intro w hw
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hw
    obtain ⟨hh,hz,ho⟩ := (ascending_iff _).mp ha
    exact mem_words.mpr ⟨by simp, built_empty hb,hh,hz,ho⟩
  · intro w _ v _ eq
    exact List.ofFn_injective eq
  · intro w hw
    obtain ⟨hlen,hc,hh,hz,ho⟩ := mem_words.mp hw
    have hi := (mem_allWords.mpr hlen : w ∈ allWords (3*n))
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ascending_iff _).mpr ⟨hh,hz,ho⟩,
      empty_built hc⟩,rfl⟩


abbrev Series := PowerSeries ℚ

private lemma geometric_eq : (1-X)*Geometric = X := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul, map_sub, ← pow_one (X : Series), PowerSeries.coeff_X_pow_mul']
  rw [pow_one]
  rcases n with _|n
  · simp [Geometric,PowerSeries.coeff_X]
  · cases n <;> simp [Geometric,PowerSeries.coeff_X]

private lemma excursion_zero (a : Letter) : PowerSeries.constantCoeff (series (Excursion a)) = 0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h : words (Excursion a) 0 = ∅ := by
    ext w
    simp only [mem_words,Finset.notMem_empty,iff_false]
    rintro ⟨hl,hw⟩
    have he : w = [] := by simpa using hl
    simp [he,Excursion] at hw
  simp [series,h]

private lemma series_equations :
    ∃ U : Series, PowerSeries.constantCoeff U = 0 ∧
      U*(1-U)^2 = X ∧ (1-2*U)*(OMA.S_oeis_a321032.A + Geometric) = U := by
  let U := series (Excursion 0)
  let B := series (Away 0)
  let T := series Closed
  refine ⟨U,excursion_zero 0, ?_, ?_⟩
  · have b : B = 1 + U*B := by
      simpa only [← excursion_equal] using away_series (show (0 : Letter) ≠ 1 by decide)
    have u : U = X * B^2 := series_branch 0
    have h : B*(1-U) = 1 := by linear_combination b
    calc U*(1-U)^2 = X*(B*(1-U))^2 := by rw [u]; ring
      _ = X := by rw [h]; ring
  · have t : T = 1 + (U+U)*T := by
      have th := closed_series
      rw [primitive_series,←excursion_equal] at th
      exact th
    have t' : T = 1+2*Geometric+2*OMA.S_oeis_a321032.A := by
      simpa only [series_a] using closed_series_count
    have h' : (2 : Series) * ((1-2*U)*(OMA.S_oeis_a321032.A + Geometric)) = 2*U := by
      rw [t'] at t
      linear_combination t
    have two : (2 : Series) ≠ 0 := by
      intro hh
      have e := congrArg PowerSeries.constantCoeff hh
      rw [show (2 : Series) = 1+1 from by ring, map_add, map_one, map_zero] at e
      norm_num at e
    exact mul_left_cancel₀ two h'

private lemma cubic_of_equations (u A G : Series) (hu0 : PowerSeries.constantCoeff u = 0)
    (hu : u*(1-u)^2 = X) (hf : (1-2*u)*(A+G) = u) (hg : (1-X)*G = X) :
    (1-X)^3*(1-8*X)*A^3 + (1-X)^2*(2-11*X-12*X^2)*A^2 +
      (1-X)*(1-4*X-12*X^2-6*X^3)*A = X^2*(3+3*X+X^2) := by
  let t : Series := 1-2*u
  let b : Series := (1-X)*A
  have ht : t ≠ 0 := by
    intro ht
    have eq := congrArg PowerSeries.constantCoeff ht
    simp [t,hu0] at eq
  have hb : t*b = (1-X)*u - t*X := by
    change t*(A+G) = u at hf
    dsimp [b]
    linear_combination (1-X)*hf - t*hg
  have hc : (1-8*X)*b^3+(2-11*X-12*X^2)*b^2+(1-4*X-12*X^2-6*X^3)*b =
      X^2*(3+3*X+X^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    calc
      _ = (1-8*X)*(t*b)^3+(2-11*X-12*X^2)*t*(t*b)^2+
          (1-4*X-12*X^2-6*X^3)*t^2*(t*b) := by ring
      _ = _ := by rw [hb,←hu]; dsimp [t]; ring
  dsimp [b] at hc
  linear_combination hc

private lemma generating_function :
    let A := OMA.S_oeis_a321032.A
    (1-X)^3*(1-8*X)*A^3 + (1-X)^2*(2-11*X-12*X^2)*A^2 +
      (1-X)*(1-4*X-12*X^2-6*X^3)*A = X^2*(3+3*X+X^2) := by
  obtain ⟨u,hu0,hu,hf⟩ := series_equations
  exact cubic_of_equations u _ _ hu0 hu hf geometric_eq



private noncomputable def D (f : Series) : Series := PowerSeries.derivative ℚ f

private lemma d_sub (f g : Series) : D (f-g) = D f-D g := map_sub _ _ _
private lemma d_mul (f g : Series) : D (f*g) = f*D g+g*D f := by
  simp [D,Derivation.leibniz,smul_eq_mul]
private lemma d_one : D 1 = 0 := PowerSeries.derivative_one
private lemma d_two : D 2 = 0 := by
  rw [show (2 : Series) = 1+1 from by ring]
  simp [D]
private lemma d_three : D 3 = 0 := by
  rw [show (3 : Series) = 1+1+1 from by ring]
  simp [D]
private lemma d_X : D X = 1 := PowerSeries.derivative_X

private noncomputable def E (f : Series) : Series := X * D f

private noncomputable def op (f : Series) : Series :=
  (4*E (E f)-2*E f) -
  X*(71*E (E f)+30*E f+7*f) +
  X^2*(393*E (E f)+399*E f+114*f) -
  X^3*(648*E (E f)+648*E f+144*f)

private lemma op_expand (f : Series) :
    op f = X^2*(4-71*X+393*X^2-648*X^3)*D (D f) +
      X*(2-101*X+792*X^2-1296*X^3)*D f +
      (-7*X+114*X^2-144*X^3)*f := by
  unfold op E
  rw [d_mul,d_X]
  ring

private lemma op_of_equations (u f : Series) (hu0 : PowerSeries.constantCoeff u = 0)
    (hu : u*(1-u)^2 = X) (hf : (1-2*u)*f = u) :
    op f = 2*X*(1-30*X+36*X^2) := by
  let t : Series := 1-2*u
  let v : Series := (1-u)*(1-3*u)
  let k : Series := 12*u^2-15*u+4
  let y : Series := t^2*v
  let z : Series := t^3*v^3
  have ht0 : PowerSeries.constantCoeff t = 1 := by simp [t,hu0]
  have hv0 : PowerSeries.constantCoeff v = 1 := by simp [v,hu0]
  have ht : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht0
    exact zero_ne_one ht0
  have hz : z ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    simp [z,ht0,hv0] at hh
  have hdU : v*D u = 1 := by
    have h := congrArg D hu
    rw [pow_two,d_mul,d_mul,d_sub,d_one,d_X] at h
    dsimp [v]
    linear_combination h
  have htD : D t = -2*D u := by
    dsimp [t]
    rw [d_sub,d_mul,d_one,d_two]
    ring
  have hvD : D v = (6*u-4)*D u := by
    dsimp [v]
    rw [d_mul,d_sub,d_sub,d_mul,d_one,d_three]
    ring
  have hyD : D y = -2*t*k*D u := by
    dsimp [y]
    rw [pow_two,d_mul (t*t) v,d_mul t t,htD,hvD]
    dsimp [k,t,v]
    ring
  change t*f = u at hf
  have hdf : t*D f = (1+2*f)*D u := by
    have h := congrArg D hf
    rw [d_mul,htD] at h
    linear_combination h
  have htf : t*(1+2*f) = 1 := by
    have ht_def : t = 1-2*u := rfl
    linear_combination 2*hf + ht_def
  have hyf : y*D f = 1 := by
    calc
      _ = (v*t)*(t*D f) := by dsimp [y]; ring
      _ = (t*(1+2*f))*(v*D u) := by rw [hdf]; ring
      _ = _ := by rw [htf,hdU]; ring
  have hyff : y^2*D (D f) = -D y := by
    have h := congrArg D hyf
    rw [d_mul,d_one] at h
    linear_combination y*h - (D y)*hyf
  have hzff : z*D (D f) = 2*k := by
    apply mul_left_cancel₀ ht
    calc
      _ = v*(y^2*D (D f)) := by dsimp [z,y]; ring
      _ = 2*t*k*(v*D u) := by rw [hyff,hyD]; ring
      _ = _ := by rw [hdU]; ring
  have hzf : z*D f = t*v^2 := by
    calc
      _ = t*v^2*(y*D f) := by dsimp [z,y]; ring
      _ = _ := by rw [hyf,mul_one]
  have hzF : z*f = t^2*v^3*u := by
    calc
      _ = t^2*v^3*(t*f) := by dsimp [z]; ring
      _ = _ := by rw [hf]
  apply mul_left_cancel₀ hz
  rw [op_expand]
  calc
    _ = X^2*(4-71*X+393*X^2-648*X^3)*(z*D (D f)) +
        X*(2-101*X+792*X^2-1296*X^3)*(z*D f) +
        (-7*X+114*X^2-144*X^3)*(z*f) := by ring
    _ = _ := by
      rw [hzff,hzf,hzF,←hu]
      dsimp [z,t,v,k]
      ring

private lemma coeff_E (f : Series) (n : ℕ) :
    PowerSeries.coeff n (E f) = (n:ℚ)*PowerSeries.coeff n f := by
  unfold E
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (X : Series), PowerSeries.coeff_X_pow_mul']
    rw [if_pos (by omega : 1 ≤ n+1)]
    simp [D,PowerSeries.coeff_derivative,mul_comm]

private lemma coeff_op (f : Series) (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff n (op f) =
      2*(n:ℚ)*(2*(n:ℚ)-1)*PowerSeries.coeff n f -
      (71*(n:ℚ)^2-112*(n:ℚ)+48)*PowerSeries.coeff (n-1) f +
      3*(131*(n:ℚ)^2-391*(n:ℚ)+296)*PowerSeries.coeff (n-2) f -
      72*(3*(n:ℚ)-8)*(3*(n:ℚ)-7)*PowerSeries.coeff (n-3) f := by
  have h₁ : 1 ≤ n := by omega
  have h₂ : 2 ≤ n := by omega
  have oneX (g : Series) : PowerSeries.coeff n (X*g) = PowerSeries.coeff (n-1) g := by
    rw [←pow_one (X : Series),PowerSeries.coeff_X_pow_mul',if_pos h₁]
  have c (k : ℚ) (m : ℕ) (g : Series) :
      PowerSeries.coeff m (PowerSeries.C k*g) = k*PowerSeries.coeff m g := PowerSeries.coeff_C_mul _ _ _
  change PowerSeries.coeff n
    ((PowerSeries.C 4*E (E f)-PowerSeries.C 2*E f) -
     X*(PowerSeries.C 71*E (E f)+PowerSeries.C 30*E f+PowerSeries.C 7*f) +
     X^2*(PowerSeries.C 393*E (E f)+PowerSeries.C 399*E f+PowerSeries.C 114*f) -
     X^3*(PowerSeries.C 648*E (E f)+PowerSeries.C 648*E f+PowerSeries.C 144*f)) = _
  simp only [map_sub,map_add,oneX,PowerSeries.coeff_X_pow_mul',if_pos h₂,if_pos hn,c,coeff_E,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub hn,Nat.cast_ofNat]
  ring

private lemma recurrence (n : ℕ) (hn : 5 ≤ n) :
    2*(n:ℤ)*(2*n-1)*a n - (71*(n:ℤ)^2-112*n+48)*a (n-1) +
      3*(131*(n:ℤ)^2-391*n+296)*a (n-2) -
      72*(3*(n:ℤ)-8)*(3*n-7)*a (n-3) = 7*(46*(n:ℤ)^2-311*n+456) := by
  obtain ⟨u,hu0,hu,hf⟩ := series_equations
  have h := congrArg (PowerSeries.coeff n) (op_of_equations u (A+Geometric) hu0 hu hf)
  rw [coeff_op _ _ (by omega)] at h
  have he (m : ℕ) (hm : m ≠ 0) :
      PowerSeries.coeff m (A+Geometric) = (a m : ℚ)+1 := by
    simp [A,Geometric,hm]
  have zeroPoly : PowerSeries.coeff n (2*X*(1-30*X+36*X^2) : Series) = 0 := by
    rw [show (2*X*(1-30*X+36*X^2) : Series) =
      PowerSeries.C 2 * X - PowerSeries.C 60 * X^2 + PowerSeries.C 72 * X^3 from by
        simp only [map_ofNat]; ring]
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X,PowerSeries.coeff_X_pow,
      show n ≠ 1 by omega,show n ≠ 2 by omega,show n ≠ 3 by omega]
  rw [zeroPoly,he n (by omega),he (n-1) (by omega),he (n-2) (by omega),he (n-3) (by omega)] at h
  have rat :
      2*(n:ℚ)*(2*(n:ℚ)-1)*(a n:ℚ) - (71*(n:ℚ)^2-112*(n:ℚ)+48)*(a (n-1):ℚ) +
      3*(131*(n:ℚ)^2-391*(n:ℚ)+296)*(a (n-2):ℚ) -
      72*(3*(n:ℚ)-8)*(3*(n:ℚ)-7)*(a (n-3):ℚ) = 7*(46*(n:ℚ)^2-311*(n:ℚ)+456) := by
    linear_combination h
  exact_mod_cast rat


end OMA.TripleWords

open OMA.TripleWords in
theorem OMA.solution : type_of% @OMA.S_oeis_a321032.main :=
  ⟨generating_function,recurrence⟩
