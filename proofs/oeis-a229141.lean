import OMAStatements.S_oeis_a229141

/-!
For the large primes, use the quadratic character autocorrelation and a
second-moment bound over consecutive residues, followed by directed path
rotation. For the finite range, check permutations and modular square
witnesses in the kernel.
-/


namespace DirRotate

structure DPath {V : Type*} (R : V → V → Prop) (m : ℕ) where
  emb : Fin m ↪ V
  step : ∀ k : ℕ, ∀ hk : k+1 < m, R (emb ⟨k, by omega⟩) (emb ⟨k+1,hk⟩)

namespace DPath

variable {V : Type*} {R : V → V → Prop} {m n : ℕ}

def get (p : DPath R m) (k : ℕ) (h : k < m) : V := p.emb ⟨k,h⟩

theorem get_inj (p : DPath R m) {i j : ℕ} {hi : i < m} {hj : j < m}
    (h : p.get i hi = p.get j hj) : i = j := congrArg Fin.val (p.emb.injective h)

theorem get_congr (p : DPath R m) {i j : ℕ} {hi : i < m} {hj : j < m}
    (h : i = j) : p.get i hi = p.get j hj := by subst j; rfl

def span (p : DPath R m) : Finset V := Finset.univ.map p.emb

@[simp] theorem card_span (p : DPath R m) : p.span.card = m := by simp [span]

theorem mem_span (p : DPath R m) (x : V) :
    x ∈ p.span ↔ ∃ i : Fin m, p.emb i = x := by simp [span]

theorem get_mem_span (p : DPath R m) {i : ℕ} (hi : i < m) : p.get i hi ∈ p.span :=
  (p.mem_span _).2 ⟨⟨i,hi⟩,rfl⟩

def reindex (p : DPath R m) (f : Fin n ↪ Fin m)
    (hs : ∀ (k : ℕ) (hk : k+1 < n),
      R (p.emb (f ⟨k,by omega⟩)) (p.emb (f ⟨k+1,hk⟩))) : DPath R n :=
  ⟨f.trans p.emb, hs⟩

theorem span_reindex_eq (p : DPath R m) (f : Fin m ↪ Fin m) (hs) :
    (p.reindex f hs).span = p.span := by
  ext x
  simp only [mem_span,reindex,Function.Embedding.trans_apply]
  constructor
  · rintro ⟨i,h⟩; exact ⟨f i,h⟩
  · rintro ⟨i,h⟩
    obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp f.injective) i
    exact ⟨j,h⟩

def seg (p : DPath R m) (a d : ℕ) (h : a+d ≤ m) : DPath R d :=
  p.reindex ⟨fun k => ⟨a+k.val,by have := k.isLt; omega⟩,
    fun i j hj => Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega)⟩
    (fun k hk => by
      change R (p.get (a+k) (by omega)) (p.get (a+(k+1)) (by omega))
      have hstep : R (p.get (a+k) (by omega)) (p.get ((a+k)+1) (by omega)) := p.step _ _
      convert hstep using 2
      omega)

theorem seg_get (p : DPath R m) (a d : ℕ) (h : a+d ≤ m) (k : ℕ) (hk : k < d) :
    (p.seg a d h).get k hk = p.get (a+k) (by omega) := rfl

theorem mem_span_seg (p : DPath R m) (a d : ℕ) (h : a+d ≤ m) (x : V) :
    x ∈ (p.seg a d h).span ↔ ∃ i : ℕ, ∃ hi : i < m, a ≤ i ∧ i < a+d ∧ p.get i hi = x := by
  rw [mem_span]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨a+i.val,by have := i.isLt; omega,by omega,by have := i.isLt; omega,hi⟩
  · rintro ⟨i,hi,hai,hi',rfl⟩
    refine ⟨⟨i-a,by omega⟩,?_⟩
    change p.get (a+(i-a)) (by omega) = p.get i hi
    exact p.get_congr (by omega)

def rev (p : DPath R m) : DPath (fun a b => R b a) m where
  emb := ⟨fun k => p.get (m-1-k.val) (by have := k.isLt; omega), by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hh := p.get_inj h
    omega⟩
  step := by
    intro k hk
    change R (p.get (m-1-(k+1)) (by omega)) (p.get (m-1-k) (by omega))
    have h : m-1-(k+1)+1 = m-1-k := by omega
    have hstep : R (p.get (m-1-(k+1)) (by omega)) (p.get ((m-1-(k+1))+1) (by omega)) := p.step _ _
    rw [p.get_congr (hi := by omega) (hj := by omega) h] at hstep
    exact hstep

theorem rev_get (p : DPath R m) (k : ℕ) (h : k < m) :
    p.rev.get k h = p.get (m-1-k) (by omega) := rfl

@[simp] theorem span_rev (p : DPath R m) : p.rev.span = p.span := by
  ext x
  simp only [mem_span]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨⟨m-1-i.val,by have := i.isLt; omega⟩,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨m-1-i.val,by have := i.isLt; omega⟩,?_⟩
    change p.get (m-1-(m-1-i.val)) _ = x
    have h : m-1-(m-1-i.val) = i.val := by have := i.isLt; omega
    exact (p.get_congr h).trans hi

def joinAt (p : DPath R m) (q : DPath R n) (k : ℕ) (hk : k < m+n) : V :=
  if h : k < m then p.get k h else q.get (k-m) (by omega)

theorem joinAt_left (p : DPath R m) (q : DPath R n) {k : ℕ} (h : k < m) :
    p.joinAt q k (by omega) = p.get k h := by simp [joinAt,h]

theorem joinAt_right (p : DPath R m) (q : DPath R n) {k : ℕ} (h : k < n) :
    p.joinAt q (m+k) (by omega) = q.get k h := by simp [joinAt, show ¬ m+k < m by omega]

def join [DecidableEq V] (p : DPath R m) (q : DPath R n) (hm : 0 < m) (hn : 0 < n)
    (hd : Disjoint p.span q.span)
    (edge : R (p.get (m-1) (by omega)) (q.get 0 hn)) : DPath R (m+n) where
  emb := ⟨fun k => p.joinAt q k.val k.isLt, by
    intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [joinAt] at he
    split at he <;> split at he
    · exact p.get_inj he
    · exact False.elim ((Finset.disjoint_left.mp hd) (p.get_mem_span _) (he.symm ▸ q.get_mem_span _))
    · exact False.elim ((Finset.disjoint_left.mp hd) (he.symm ▸ p.get_mem_span _) (q.get_mem_span _))
    · have := q.get_inj he
      omega⟩
  step := by
    intro k hk
    change R (p.joinAt q k (by omega)) (p.joinAt q (k+1) hk)
    simp only [joinAt]
    split
    · split
      · exact p.step _ _
      · have h1 : k = m-1 := by omega
        have h2 : k+1-m = 0 := by omega
        rw [p.get_congr (hi := by omega) (hj := by omega) h1,
          q.get_congr (hi := by omega) (hj := by omega) h2]
        exact edge
    · split
      · omega
      · have h : (k-m)+1 = k+1-m := by omega
        have hstep : R (q.get (k-m) (by omega)) (q.get ((k-m)+1) (by omega)) := q.step _ _
        rw [q.get_congr (hi := by omega) (hj := by omega) h] at hstep
        exact hstep

theorem join_get_left [DecidableEq V] (p : DPath R m) (q : DPath R n) (hm hn hd edge)
    {i : ℕ} (hi : i < m) : (p.join q hm hn hd edge).get i (by omega) = p.get i hi :=
  p.joinAt_left q hi

theorem join_get_right [DecidableEq V] (p : DPath R m) (q : DPath R n) (hm hn hd edge)
    {i : ℕ} (hi : i < n) : (p.join q hm hn hd edge).get (m+i) (by omega) = q.get i hi :=
  p.joinAt_right q hi

theorem span_join [DecidableEq V] (p : DPath R m) (q : DPath R n) (hm hn hd edge) :
    (p.join q hm hn hd edge).span = p.span∪q.span := by
  ext x
  simp only [Finset.mem_union,mem_span]
  constructor
  · rintro ⟨i,hi⟩
    change p.joinAt q i.val i.isLt = x at hi
    unfold joinAt at hi
    split at hi
    · exact Or.inl ⟨⟨i.val,by assumption⟩,hi⟩
    · exact Or.inr ⟨⟨i.val-m,by have := i.isLt; omega⟩,hi⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨⟨i.val, by have := i.isLt; omega⟩,p.joinAt_left q i.isLt⟩
    · exact ⟨⟨m+i.val, by have := i.isLt; omega⟩,p.joinAt_right q i.isLt⟩

def one (R : V → V → Prop) (x : V) : DPath R 1 where
  emb := ⟨fun _ => x,by intro i j _; exact Subsingleton.elim i j⟩
  step := by omega

@[simp] theorem one_get (x : V) (k : ℕ) (h : k < 1) : (one R x).get k h = x := rfl

@[simp] theorem span_one [DecidableEq V] (x : V) : (one R x).span = {x} := by
  ext y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (mem_span _ _).1 h
    exact Finset.mem_singleton.mpr hi.symm
  · intro h
    exact (mem_span _ _).2 ⟨0,(Finset.mem_singleton.mp h).symm⟩

end DPath
end DirRotate


namespace DirRotate.DPath

variable {V : Type*} {R : V → V → Prop} {m : ℕ}

/-- Three consecutive blocks: [0,i], [j+1,m-1], [i+1,j]. -/
def rotIdx (m i j k : ℕ) : ℕ :=
  if k ≤ i then k else if k < i+(m-j) then k+(j-i) else k-(m-j-1)

private theorem rotIdx_lt {m i j k : ℕ} (hij : i < j) (hj : j+1 < m) (hk : k < m) :
    rotIdx m i j k < m := by unfold rotIdx; split <;> (try split) <;> omega

private theorem rotIdx_inj {m i j a b : ℕ} (hij : i < j) (hj : j+1 < m)
    (ha : a < m) (hb : b < m) (h : rotIdx m i j a = rotIdx m i j b) : a = b := by
  unfold rotIdx at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega

private theorem rotIdx_step {m i j k : ℕ} (hij : i < j) (hj : j+1 < m) (hk : k+1 < m) :
    rotIdx m i j (k+1) = rotIdx m i j k+1 ∨ 
    (rotIdx m i j k = i ∧ rotIdx m i j (k+1) = j+1) ∨ 
    (rotIdx m i j k = m-1 ∧ rotIdx m i j (k+1) = i+1) := by
  unfold rotIdx
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

def rotEmb {i j : ℕ} (hij : i < j) (hj : j+1 < m) : Fin m ↪ Fin m :=
  ⟨fun k => ⟨rotIdx m i j k.val,rotIdx_lt hij hj k.isLt⟩,
    fun a b h => Fin.ext (rotIdx_inj hij hj a.isLt b.isLt (congrArg Fin.val h))⟩

def rotate (p : DPath R m) {i j : ℕ} (hij : i < j) (hj : j+1 < m)
    (ei : R (p.get i (by omega)) (p.get (j+1) hj))
    (ej : R (p.get (m-1) (by omega)) (p.get (i+1) (by omega))) : DPath R m :=
  p.reindex (rotEmb hij hj) (fun k hk => by
    change R (p.get (rotIdx m i j k) _) (p.get (rotIdx m i j (k+1)) _)
    rcases rotIdx_step hij hj hk with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hh := rotIdx_lt hij hj hk
      rw [h] at hh
      rw [p.get_congr (hi := rotIdx_lt hij hj hk) (hj := hh) h]
      exact p.step _ hh
    · rw [p.get_congr (hi := rotIdx_lt hij hj (by omega)) (hj := by omega) h1,
        p.get_congr (hi := rotIdx_lt hij hj hk) (hj := hj) h2]
      exact ei
    · rw [p.get_congr (hi := rotIdx_lt hij hj (by omega)) (hj := by omega) h1,
        p.get_congr (hi := rotIdx_lt hij hj hk) (hj := by omega) h2]
      exact ej)

theorem rotate_get (p : DPath R m) {i j : ℕ} (hij : i < j) (hj : j+1 < m)
    (ei : R (p.get i (by omega)) (p.get (j+1) hj))
    (ej : R (p.get (m-1) (by omega)) (p.get (i+1) (by omega))) {k : ℕ} (hk : k < m) :
    (p.rotate hij hj ei ej).get k hk = p.get (rotIdx m i j k) (rotIdx_lt hij hj hk) := rfl

@[simp] theorem rotate_first (p : DPath R m) {i j : ℕ} (hij : i < j) (hj : j+1 < m)
    (ei : R (p.get i (by omega)) (p.get (j+1) hj))
    (ej : R (p.get (m-1) (by omega)) (p.get (i+1) (by omega))) :
    (p.rotate hij hj ei ej).get 0 (by omega) = p.get 0 (by omega) := by
  rw [rotate_get]
  exact p.get_congr (by simp [rotIdx])

@[simp] theorem rotate_last (p : DPath R m) {i j : ℕ} (hij : i < j) (hj : j+1 < m)
    (ei : R (p.get i (by omega)) (p.get (j+1) hj))
    (ej : R (p.get (m-1) (by omega)) (p.get (i+1) (by omega))) :
    (p.rotate hij hj ei ej).get (m-1) (by omega) = p.get j (by omega) := by
  rw [rotate_get]
  apply p.get_congr
  unfold rotIdx
  split <;> (try split) <;> omega

@[simp] theorem rotate_span (p : DPath R m) {i j : ℕ} (hij : i < j) (hj : j+1 < m)
    (ei : R (p.get i (by omega)) (p.get (j+1) hj))
    (ej : R (p.get (m-1) (by omega)) (p.get (i+1) (by omega))) :
    (p.rotate hij hj ei ej).span = p.span := p.span_reindex_eq _ _

def rollIdx (m a k : ℕ) : ℕ := if a+1+k < m then a+1+k else a+1+k-m

private theorem rollIdx_lt {m a k : ℕ} (ha : a < m) (hk : k < m) : rollIdx m a k < m := by
  unfold rollIdx
  split <;> omega

private theorem rollIdx_inj {m a i j : ℕ} (_ha : a < m) (hi : i < m) (hj : j < m)
    (h : rollIdx m a i = rollIdx m a j) : i = j := by
  unfold rollIdx at h
  split at h <;> split at h <;> omega

private theorem rollIdx_step {m a k : ℕ} (ha : a < m) (hk : k+1 < m) :
    rollIdx m a (k+1) = rollIdx m a k+1 ∨ 
    (rollIdx m a k = m-1 ∧ rollIdx m a (k+1) = 0) := by
  unfold rollIdx
  split <;> split <;> omega

def rollEmb {a : ℕ} (ha : a < m) : Fin m ↪ Fin m :=
  ⟨fun k => ⟨rollIdx m a k.val,rollIdx_lt ha k.isLt⟩,
    fun i j h => Fin.ext (rollIdx_inj ha i.isLt j.isLt (congrArg Fin.val h))⟩

def roll (p : DPath R m) {a : ℕ} (ha : a < m)
    (e : R (p.get (m-1) (by omega)) (p.get 0 (by omega))) : DPath R m :=
  p.reindex (rollEmb ha) (fun k hk => by
    change R (p.get (rollIdx m a k) _) (p.get (rollIdx m a (k+1)) _)
    rcases rollIdx_step ha hk with h|⟨h1,h2⟩
    · have hh := rollIdx_lt ha hk
      rw [h] at hh
      rw [p.get_congr (hi := rollIdx_lt ha hk) (hj := hh) h]
      exact p.step _ hh
    · rw [p.get_congr (hi := rollIdx_lt ha (by omega)) (hj := by omega) h1,
        p.get_congr (hi := rollIdx_lt ha hk) (hj := by omega) h2]
      exact e)

theorem roll_get (p : DPath R m) {a : ℕ} (ha : a < m)
    (e : R (p.get (m-1) (by omega)) (p.get 0 (by omega))) {k : ℕ} (hk : k < m) :
    (p.roll ha e).get k hk = p.get (rollIdx m a k) (rollIdx_lt ha hk) := rfl

@[simp] theorem roll_last (p : DPath R m) {a : ℕ} (ha : a < m)
    (e : R (p.get (m-1) (by omega)) (p.get 0 (by omega))) :
    (p.roll ha e).get (m-1) (by omega) = p.get a ha := by
  rw [roll_get]
  apply p.get_congr
  unfold rollIdx
  split <;> omega

@[simp] theorem roll_span (p : DPath R m) {a : ℕ} (ha : a < m)
    (e : R (p.get (m-1) (by omega)) (p.get 0 (by omega))) :
    (p.roll ha e).span = p.span := p.span_reindex_eq _ _

end DirRotate.DPath


namespace DirRotate

variable {V : Type*} {R : V → V → Prop} {m : ℕ}
open DPath

def Mixing (R : V → V → Prop) (t : ℕ) : Prop :=
  ∀ S T : Finset V, t ≤ S.card → t ≤ T.card → ∃ x ∈ S, ∃ y ∈ T, R x y

theorem mix_maps {α β : Type*} {t : ℕ} (mix : Mixing R t)
    (S : Finset α) (T : Finset β) (f : α ↪ V) (g : β ↪ V)
    (hS : t ≤ S.card) (hT : t ≤ T.card) :
    ∃ x ∈ S, ∃ y ∈ T, R (f x) (g y) := by
  obtain ⟨fx,hx,gy,hy,hxy⟩ := mix (S.map f) (T.map g) (by simpa using hS) (by simpa using hT)
  obtain ⟨x,hxs,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y,hyt,rfl⟩ := Finset.mem_map.mp hy
  exact ⟨x,hxs,y,hyt,hxy⟩

theorem mix_rev {t : ℕ} (mix : Mixing R t) : Mixing (fun a b => R b a) t := by
  intro S T hs ht
  obtain ⟨y,hy,x,hx,h⟩ := mix T S ht hs
  exact ⟨x,hx,y,hy,h⟩

def next (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

theorem next_of_lt (i : Fin m) (h : i.val+1 < m) : next i = ⟨i.val+1,h⟩ := by
  simp [next,h]

theorem next_of_ge (i : Fin m) (h : m ≤ i.val+1) : next i = ⟨0,by have := i.isLt; omega⟩ := by
  simp [next,not_lt.mpr h]

theorem next_eq_mod (i : Fin m) : next i = ⟨(i.val+1)%m, Nat.mod_lt _ (by have := i.isLt; omega)⟩ := by
  have hi := i.isLt
  by_cases h : i.val+1 < m
  · rw [next_of_lt i h]
    apply Fin.ext
    exact (Nat.mod_eq_of_lt h).symm
  · rw [next_of_ge i (by omega)]
    apply Fin.ext
    change 0 = (i.val+1)%m
    rw [show i.val+1 = m by omega,Nat.mod_self]

def nextEmb : Fin m ↪ Fin m :=
  ⟨next, by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val h
    unfold next at he
    split at he <;> split at he <;> dsimp at he <;> omega⟩

noncomputable def outSlots (p : DPath R m) (hm : 0 < m) : Finset (Fin m) :=
  open Classical in
  Finset.univ.filter (fun i => i.val+2 < m ∧ R (p.get (m-1) (by omega)) (p.emb (next i)))

theorem mem_outSlots (p : DPath R m) (hm : 0 < m) (i : Fin m) :
    i ∈ outSlots p hm ↔ i.val+2 < m ∧ R (p.get (m-1) (by omega)) (p.emb (next i)) := by
  simp [outSlots]

noncomputable def inSlots (p : DPath R m) (hm : 0 < m) : Finset (Fin m) :=
  open Classical in
  Finset.univ.filter (fun j => 0 < j.val ∧ j.val+1 < m ∧ R (p.emb j) (p.get 0 hm))

theorem mem_inSlots (p : DPath R m) (hm : 0 < m) (j : Fin m) :
    j ∈ inSlots p hm ↔ 0 < j.val ∧ j.val+1 < m ∧ R (p.emb j) (p.get 0 hm) := by
  simp [inSlots]

theorem card_attach_map_le {α β : Type*} {S : Finset α} {T : Finset β}
    (f : {x // x ∈ S} ↪ β) (h : ∀ x, f x ∈ T) : S.card ≤ T.card := by
  have hsub : S.attach.map f ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact h i
  simpa only [Finset.card_map,Finset.card_attach] using Finset.card_le_card hsub

theorem cut_smallest {α : Type*} [LinearOrder α] (S : Finset α) (t : ℕ)
    (ht : 0 < t) (hS : t ≤ S.card) :
    ∃ a ∈ S, (S.filter (· ≤ a)).card = t ∧ (S.filter (a < ·)).card + t = S.card := by
  let f : Fin S.card ↪o α := S.orderEmbOfFin rfl
  let u : Fin S.card := ⟨t-1,by omega⟩
  let a := f u
  have hfilter : S.filter (· ≤ a) = Finset.univ.map ((Fin.castLEEmb hS).trans f.toEmbedding) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS,hxa⟩ := Finset.mem_filter.mp hx
      have hx' : x ∈ Set.range f := by
        rw [show Set.range f = (S:Set α) from S.range_orderEmbOfFin rfl]
        exact hxS
      obtain ⟨i,rfl⟩ := hx'
      have hiu : i ≤ u := (f.le_iff_le).1 hxa
      have hit : i.val < t := by
        change i.val ≤ t-1 at hiu
        omega
      exact Finset.mem_map.mpr ⟨⟨i.val,hit⟩,Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      change f (Fin.castLEEmb hS i) ∈ S.filter (· ≤ a)
      refine Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl _, ?_⟩
      apply f.monotone
      change i.val ≤ t-1
      have := i.isLt
      omega
  have h := congrArg Finset.card hfilter
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
  refine ⟨a,S.orderEmbOfFin_mem rfl u,h,?_⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ a))
  simpa only [not_le, h, Nat.add_comm] using hc

noncomputable def ends [Fintype V] (p : DPath R m) (hm : 0 < m) : Finset V :=
  open Classical in
  Finset.univ.filter (fun x => ∃ q : DPath R m, q.span = p.span ∧ q.get 0 hm = p.get 0 hm ∧ 
    q.get (m-1) (by omega) = x)

theorem mem_ends [Fintype V] (p : DPath R m) (hm : 0 < m) (x : V) :
    x ∈ ends p hm ↔ ∃ q : DPath R m, q.span = p.span ∧ q.get 0 hm = p.get 0 hm ∧ 
      q.get (m-1) (by omega) = x := by
  simp [ends]

theorem many_ends [Fintype V] {t : ℕ} (ht : 0 < t) (mix : Mixing R t)
    (p : DPath R m) (hm : 0 < m) (hout : 3*t-1 ≤ (outSlots p hm).card) :
    t ≤ (ends p hm).card := by
  classical
  let A := outSlots p hm
  obtain ⟨a,_,ha1,ha2⟩ := cut_smallest A t ht (by dsimp [A]; omega)
  let S := A.filter (· ≤ a)
  let T := A.filter (a < ·)
  let E (j : Fin m) := ∃ i ∈ S, R (p.emb i) (p.emb (next j))
  let good := T.filter E
  let bad := T.filter (fun j => ¬E j)
  have hbad : bad.card < t := by
    by_contra! hbad
    obtain ⟨i,hi,j,hj,e⟩ := mix_maps mix S bad p.emb (nextEmb.trans p.emb) ha1.ge hbad
    exact (Finset.mem_filter.mp hj).2 ⟨i,hi,e⟩
  have hgood : t ≤ good.card := by
    have hcb : good.card + bad.card = T.card := Finset.card_filter_add_card_filter_not _
    change S.card = t at ha1
    change T.card+t = A.card at ha2
    change 3*t-1 ≤ A.card at hout
    omega
  refine hgood.trans ?_
  have hh : good.map p.emb ⊆ ends p hm := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hj,⟨i,hi,e⟩⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjA,hja⟩ := Finset.mem_filter.mp hj
    obtain ⟨hiA,hia⟩ := Finset.mem_filter.mp hi
    have hi' := (mem_outSlots p hm i).mp hiA
    have hj' := (mem_outSlots p hm j).mp hjA
    have hij : i.val < j.val := lt_of_le_of_lt hia hja
    have hjlt : j.val+1 < m := by omega
    rw [next_of_lt j hjlt] at e
    have htail := hi'.2
    rw [next_of_lt i (by omega)] at htail
    let q := p.rotate hij hjlt e htail
    exact (mem_ends p hm _).mpr ⟨q, p.rotate_span hij hjlt e htail,
      p.rotate_first hij hjlt e htail, p.rotate_last hij hjlt e htail⟩
  simpa only [Finset.card_map] using Finset.card_le_card hh

end DirRotate


namespace DirRotate

open DPath
variable {V : Type*} {R : V → V → Prop} {m : ℕ}

def IsLongest (_p : DPath R m) : Prop := ∀ n : ℕ, DPath R n → n ≤ m

noncomputable def outN [Fintype V] (R : V → V → Prop) (x : V) : Finset V :=
  open Classical in Finset.univ.filter (R x)

noncomputable def inN [Fintype V] (R : V → V → Prop) (x : V) : Finset V :=
  open Classical in Finset.univ.filter (fun y => R y x)

@[simp] theorem mem_outN [Fintype V] (x y : V) : y ∈ outN R x ↔ R x y := by simp [outN]
@[simp] theorem mem_inN [Fintype V] (x y : V) : y ∈ inN R x ↔ R y x := by simp [inN]

theorem longest [Fintype V] [Nonempty V] (R : V → V → Prop) :
    ∃ m, 0 < m ∧ ∃ p : DPath R m, IsLongest p := by
  classical
  let N := Finset.range (Fintype.card V+1)
  let S := N.filter (fun n => Nonempty (DPath R n))
  have hbound (n : ℕ) (q : DPath R n) : n ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective q.emb q.emb.injective
  have hone : 1 ∈ S := by
    let p : DPath R 1 := DPath.one R (Classical.choice inferInstance)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 p; omega), ⟨p⟩⟩
  let m := S.max' ⟨1,hone⟩
  obtain ⟨_,⟨p⟩⟩ := Finset.mem_filter.mp (S.max'_mem ⟨1,hone⟩)
  have hpos : 0 < m := by
    have he : 1 ≤ m := S.le_max' 1 hone
    omega
  refine ⟨m,hpos,p,?_⟩
  intro n q
  have hi : n ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hbound n q; omega),⟨q⟩⟩
  exact S.le_max' n hi

theorem out_in_span (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p) {y : V}
    (hy : R (p.get (m-1) (by omega)) y) : y ∈ p.span := by
  classical
  by_contra hnot
  let q := DPath.one R y
  have hd : Disjoint p.span q.span := by simpa [q] using hnot
  have e : R (p.get (m-1) (by omega)) (q.get 0 (by omega)) := hy
  have := hmax _ (p.join q hm (by omega) hd e)
  omega

theorem in_in_span (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p) {y : V}
    (hy : R y (p.get 0 hm)) : y ∈ p.span := by
  classical
  by_contra hnot
  let q := DPath.one R y
  have hd : Disjoint q.span p.span := by simpa [q] using hnot
  have e : R (q.get (1-1) (by omega)) (p.get 0 hm) := hy
  have := hmax _ (q.join p (by omega) hm hd e)
  omega

theorem card_erase_bound [DecidableEq V] (S : Finset V) (x : V) : S.card ≤ (S.erase x).card+1 := by
  by_cases hx : x ∈ S
  · rw [Finset.card_erase_add_one hx]
  · rw [Finset.erase_eq_of_notMem hx]
    omega

theorem outSlots_bound [Fintype V] (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p)
    (hnoc : ¬ R (p.get (m-1) (by omega)) (p.get 0 hm)) :
    (outN R (p.get (m-1) (by omega))).card ≤ (outSlots p hm).card+1 := by
  classical
  let z := p.get (m-1) (by omega)
  have hsub : (outN R z).erase z ⊆ (outSlots p hm).map (nextEmb.trans p.emb) := by
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    have hE : R z y := (mem_outN z y).mp hy
    obtain ⟨i,rfl⟩ := (p.mem_span y).mp (out_in_span p hm hmax hE)
    have hi := i.isLt
    have hi0 : 0 < i.val := by
      by_contra! h'
      have H : i = ⟨0,hm⟩ := by
        apply Fin.ext
        change i.val = 0
        omega
      rw [H] at hE
      exact hnoc hE
    have hi1 : i.val+1 < m := by
      by_contra! h'
      have H : i = ⟨m-1,by omega⟩ := by
        apply Fin.ext
        change i.val = m-1
        omega
      exact hne (congrArg p.emb H)
    let j : Fin m := ⟨i.val-1,by omega⟩
    have hval : j.val+1 = i.val := by change i.val-1+1 = i.val; omega
    have hn : next j = i := by
      rw [next_of_lt j (by omega)]
      exact Fin.ext hval
    refine Finset.mem_map.mpr ⟨j, ?_, ?_⟩
    · exact (mem_outSlots p hm j).mpr ⟨by omega, by rwa [hn]⟩
    · exact congrArg p.emb hn
  calc
    _ ≤ ((outN R z).erase z).card+1 := card_erase_bound _ _
    _ ≤ _ := by simpa only [Finset.card_map] using Nat.add_le_add_right (Finset.card_le_card hsub) 1

theorem inSlots_bound [Fintype V] (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p)
    (hnoc : ¬ R (p.get (m-1) (by omega)) (p.get 0 hm)) :
    (inN R (p.get 0 hm)).card ≤ (inSlots p hm).card+1 := by
  classical
  let z := p.get 0 hm
  have hsub : (inN R z).erase z ⊆ (inSlots p hm).map p.emb := by
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    have hE : R y z := (mem_inN z y).mp hy
    obtain ⟨i,rfl⟩ := (p.mem_span y).mp (in_in_span p hm hmax hE)
    have hi := i.isLt
    have hi0 : 0 < i.val := by
      by_contra! h'
      have H : i = ⟨0,hm⟩ := by
        apply Fin.ext
        change i.val = 0
        omega
      exact hne (congrArg p.emb H)
    have hi1 : i.val+1 < m := by
      by_contra! h'
      have H : i = ⟨m-1,by omega⟩ := by
        apply Fin.ext
        change i.val = m-1
        omega
      rw [H] at hE
      exact hnoc hE
    exact Finset.mem_map.mpr ⟨i,(mem_inSlots p hm i).mpr ⟨hi0,hi1,hE⟩,rfl⟩
  calc
    _ ≤ ((inN R z).erase z).card+1 := card_erase_bound _ _
    _ ≤ _ := by simpa only [Finset.card_map] using Nat.add_le_add_right (Finset.card_le_card hsub) 1

end DirRotate


namespace DirRotate

variable {V : Type*} {R : V → V → Prop} {m : ℕ}
open DPath

theorem outSlots_on_suffix (p : DPath R m) (hm : 0 < m) (a : Fin m) (ha : a.val+1 < m) :
    let d := m-(a.val+1)
    let q := p.seg (a.val+1) d (by omega)
    ((outSlots p hm).filter (a < ·)).card ≤ (outSlots q (by dsimp [d]; omega)).card := by
  classical
  dsimp only
  let d := m-(a.val+1)
  let q := p.seg (a.val+1) d (by omega)
  have hd : 0 < d := by dsimp [d]; omega
  let S := (outSlots p hm).filter (a < ·)
  change S.card ≤ (outSlots q hd).card
  have slot (i : {i // i ∈ S}) : i.val.val+2 < m ∧ a.val < i.val.val ∧ 
      R (p.get (m-1) (by omega)) (p.emb (next i.val)) := by
    have ⟨hA,hai⟩ := Finset.mem_filter.mp i.prop
    have h := (mem_outSlots p hm i.val).mp hA
    exact ⟨h.1,hai,h.2⟩
  let f : {i // i ∈ S} ↪ Fin d :=
    ⟨fun i => ⟨i.val.val-(a.val+1),by have := (slot i).1; dsimp [d]; omega⟩, by
      intro i j h
      apply Subtype.ext
      apply Fin.ext
      have hi := (slot i).2.1
      have hj := (slot j).2.1
      have he := congrArg Fin.val h
      dsimp only at he
      omega⟩
  apply card_attach_map_le f
  intro i
  obtain ⟨hi,hai,he⟩ := slot i
  have hf : (f i).val = i.val.val-(a.val+1) := rfl
  have hf2 : (f i).val+2 < d := by dsimp [d]; omega
  refine (mem_outSlots q hd (f i)).mpr ⟨hf2,?_⟩
  have hqi : q.get (d-1) (by omega) = p.get (m-1) (by omega) := by
    rw [seg_get]
    apply p.get_congr
    dsimp [d]
    omega
  have hpt : i.val.val+1 < m := by omega
  have hqt : (f i).val+1 < d := by omega
  rw [hqi,next_of_lt (f i) hqt]
  rw [next_of_lt i.val hpt] at he
  change R (p.get (m-1) (by omega)) (q.get ((f i).val+1) hqt)
  rw [seg_get]
  have hf3 : a.val+1+((f i).val+1) = i.val.val+1 := by omega
  rw [p.get_congr (hi := by dsimp [d] at hqt; omega) (hj := hpt) hf3]
  exact he

theorem outSlots_on_revPrefix (p : DPath R m) (hm : 0 < m) (a : Fin m) :
    let q := p.seg 0 (a.val+1) (by have := a.isLt; omega)
    ((inSlots p hm).filter (· < a)).card ≤ (outSlots q.rev (by omega)).card := by
  classical
  dsimp only
  have ha := a.isLt
  let d := a.val+1
  let q := p.seg 0 d (by dsimp [d]; omega)
  have hd : 0 < d := by dsimp [d]; omega
  let S := (inSlots p hm).filter (· < a)
  change S.card ≤ (outSlots q.rev hd).card
  have slot (i : {i // i ∈ S}) :
      0 < i.val.val ∧ i.val.val < a.val ∧ R (p.emb i.val) (p.get 0 hm) := by
    have ⟨hB,hia⟩ := Finset.mem_filter.mp i.prop
    have h := (mem_inSlots p hm i.val).mp hB
    exact ⟨h.1,hia,h.2.2⟩
  let f : {i // i ∈ S} ↪ Fin d :=
    ⟨fun i => ⟨a.val-i.val.val-1,by dsimp [d]; omega⟩, by
      intro i j h
      apply Subtype.ext
      apply Fin.ext
      have hi := (slot i).2.1
      have hj := (slot j).2.1
      have he := congrArg Fin.val h
      dsimp only at he
      omega⟩
  apply card_attach_map_le f
  intro i
  obtain ⟨hi,hia,he⟩ := slot i
  have hf : (f i).val = a.val-i.val.val-1 := rfl
  have hf2 : (f i).val+2 < d := by dsimp [d]; omega
  refine (mem_outSlots q.rev hd (f i)).mpr ⟨hf2,?_⟩
  have htail : q.rev.get (d-1) (by omega) = p.get 0 hm := by
    rw [rev_get,seg_get]
    apply p.get_congr
    omega
  have hft : (f i).val+1 < d := by omega
  rw [htail,next_of_lt (f i) hft]
  change R (q.rev.get ((f i).val+1) hft) (p.get 0 hm)
  rw [rev_get,seg_get]
  have hidx : 0+(d-1-((f i).val+1)) = i.val.val := by dsimp [d]; omega
  rw [p.get_congr (hi := by dsimp [d] at hft ⊢; omega) (hj := i.val.isLt) hidx]
  exact he

theorem left_cut_lower {α : Type*} [LinearOrder α] (S : Finset α) (a : α) (t : ℕ)
    (hR : (S.filter (a < ·)).card < t) (hB : 4*t-1 ≤ S.card) :
    3*t-1 ≤ (S.filter (· < a)).card := by
  classical
  have hadd : (S.filter (· ≤ a)).card+(S.filter (a < ·)).card = S.card := by
    simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ a))
  have herase : (S.filter (· ≤ a)).erase a = S.filter (· < a) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter, lt_iff_le_and_ne]
    constructor
    · rintro ⟨hne,hS,hle⟩; exact ⟨hS,hle,hne⟩
    · rintro ⟨hS,hle,hne⟩; exact ⟨hne,hS,hle⟩
  have hl := card_erase_bound (S.filter (· ≤ a)) a
  rw [herase] at hl
  omega

end DirRotate


namespace DirRotate

variable {V : Type*} {R : V → V → Prop} {m n : ℕ}
open DPath

def Closed (p : DPath R m) (hm : 0 < m) : Prop :=
  R (p.get (m-1) (by omega)) (p.get 0 hm)

theorem closed_transfer (p : DPath R n) (hn : 0 < n) (h : n = m) (cl : Closed p hn) :
    ∃ q : DPath R m, ∃ hm : 0 < m, Closed q hm := by
  subst m
  exact ⟨p,hn,cl⟩

theorem longest_closed [Fintype V] {t : ℕ} (ht : 0 < t) (mix : Mixing R t)
    (hout : ∀ v, 4*t ≤ (outN R v).card) (hin : ∀ v, 4*t ≤ (inN R v).card)
    (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p) :
    ∃ q : DPath R m, ∃ hm : 0 < m, Closed q hm := by
  classical
  by_cases hcl : Closed p hm
  · exact ⟨p,hm,hcl⟩
  let A := outSlots p hm
  let B := inSlots p hm
  have hA : 4*t-1 ≤ A.card := by
    have h1 := hout (p.get (m-1) (by omega))
    have h2 := outSlots_bound p hm hmax hcl
    dsimp [A]
    omega
  have hB : 4*t-1 ≤ B.card := by
    have h1 := hin (p.get 0 hm)
    have h2 := inSlots_bound p hm hmax hcl
    dsimp [B]
    omega
  obtain ⟨a,ha,ha1,ha2⟩ := cut_smallest A t ht (by omega)
  let S := A.filter (· ≤ a)
  let T := B.filter (a < ·)
  by_cases hT : t ≤ T.card
  · obtain ⟨i,hi,j,hj,e⟩ := mix_maps mix S T p.emb (nextEmb.trans p.emb) ha1.ge hT
    obtain ⟨hiA,hia⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjB,hja⟩ := Finset.mem_filter.mp hj
    have hi0 := (mem_outSlots p hm i).mp hiA
    have hj0 := (mem_inSlots p hm j).mp hjB
    have hij : i.val < j.val := lt_of_le_of_lt hia hja
    change R (p.emb i) (p.emb (next j)) at e
    rw [next_of_lt j hj0.2.1] at e
    have ej := hi0.2
    rw [next_of_lt i (by omega)] at ej
    change R (p.get i.val i.isLt) (p.get (j.val+1) hj0.2.1) at e
    change R (p.get (m-1) (by omega)) (p.get (i.val+1) (by omega)) at ej
    refine ⟨p.rotate hij hj0.2.1 e ej, hm, ?_⟩
    unfold Closed
    rw [rotate_first p hij hj0.2.1 e ej, rotate_last p hij hj0.2.1 e ej]
    exact hj0.2.2
  · have hcut : a.val+1 < m := by have := ((mem_outSlots p hm a).mp ha).1; omega
    let l := a.val+1
    let d := m-l
    let P := p.seg 0 l (by dsimp [l]; omega)
    let Q := p.seg l d (by dsimp [d]; omega)
    have hl : 0 < l := by dsimp [l]; omega
    have hd : 0 < d := by dsimp [d,l]; omega
    have hs : 3*t-1 ≤ (outSlots Q hd).card := by
      have he := outSlots_on_suffix p hm a hcut
      change (A.filter (a < ·)).card ≤ (outSlots Q hd).card at he
      omega
    have hp : 3*t-1 ≤ (outSlots P.rev hl).card := by
      have hL := left_cut_lower B a t (by omega : T.card < t) hB
      have he := outSlots_on_revPrefix p hm a
      change (B.filter (· < a)).card ≤ (outSlots P.rev hl).card at he
      omega
    obtain ⟨x,hx,y,hy,exy⟩ := mix (ends Q hd) (ends P.rev hl)
      (many_ends ht mix Q hd hs) (many_ends ht (mix_rev mix) P.rev hl hp)
    obtain ⟨q,hqS,hq0,hqL⟩ := (mem_ends Q hd x).mp hx
    obtain ⟨pr,hpS,hp0,hpL⟩ := (mem_ends P.rev hl y).mp hy
    let p' := pr.rev
    have hpSpan : p'.span = P.span := by simp [p',hpS]
    have hpFirst : p'.get 0 hl = y := by
      change pr.rev.get 0 hl = y
      simpa only [rev_get,Nat.sub_zero] using hpL
    have hpLast : p'.get (l-1) (by omega) = p.get a.val a.isLt := by
      change pr.rev.get (l-1) (by omega) = _
      rw [rev_get]
      have he : l-1-(l-1) = 0 := Nat.sub_self _
      rw [pr.get_congr (hi := by omega) (hj := hl) he,hp0,rev_get,seg_get]
      apply p.get_congr
      dsimp [l]
      omega
    have hqFirst : q.get 0 hd = p.get (a.val+1) hcut := by
      rw [hq0,seg_get]
    have hdis : Disjoint p'.span q.span := by
      rw [hpSpan,hqS]
      apply Finset.disjoint_left.mpr
      intro z hzP hzQ
      obtain ⟨i,hi,_,hiL,hei⟩ := (p.mem_span_seg 0 l _ z).mp hzP
      obtain ⟨j,hj,hjl,_,hej⟩ := (p.mem_span_seg l d _ z).mp hzQ
      have h := p.get_inj (hei.trans hej.symm)
      omega
    have hcross : R (p'.get (l-1) (by omega)) (q.get 0 hd) := by
      rw [hpLast,hqFirst]
      exact p.step a.val hcut
    let z := p'.join q hl hd hdis hcross
    have hlen : l+d = m := by dsimp [d]; omega
    have hfirst : z.get 0 (by omega) = y := by
      rw [show z.get 0 (by omega) = p'.get 0 hl from p'.join_get_left q hl hd hdis hcross hl]
      exact hpFirst
    have hlast : z.get (l+d-1) (by omega) = x := by
      have hidx : l+d-1 = l+(d-1) := by omega
      rw [z.get_congr (hi := by omega) (hj := by omega) hidx]
      exact (p'.join_get_right q hl hd hdis hcross (by omega : d-1 < d)).trans hqL
    apply closed_transfer z (by omega) hlen
    unfold Closed
    rw [hfirst,hlast]
    exact exy

theorem span_closed_longest [Fintype V] {t : ℕ} (ht : 0 < t) (mix : Mixing R t)
    (hout : ∀ v, 4*t ≤ (outN R v).card) (hin : ∀ v, 4*t ≤ (inN R v).card)
    (p : DPath R m) (hm : 0 < m) (hmax : IsLongest p) (cl : Closed p hm) :
    p.span = Finset.univ := by
  classical
  let C := p.span
  let U := Finset.univ.filter (fun x : V => x ∉ C)
  have hC : 4*t ≤ C.card := by
    have hs : outN R (p.get (m-1) (by omega)) ⊆ C := by
      intro y hy
      exact out_in_span p hm hmax ((mem_outN _ _).mp hy)
    exact (hout _).trans (Finset.card_le_card hs)
  by_contra! hn
  have hU : U.Nonempty := by
    have hs : ¬ (Finset.univ : Finset V) ⊆ C := fun h => hn (Finset.Subset.antisymm (Finset.subset_univ _) h)
    obtain ⟨y,_,hy⟩ := Finset.not_subset.mp hs
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
  have hc : ∃ x ∈ C, ∃ y ∈ U, R x y := by
    by_cases hUbig : t ≤ U.card
    · exact mix C U (by omega) hUbig
    · obtain ⟨y,hy⟩ := hU
      suffices ∃ x ∈ C, R x y by obtain ⟨x,hx,he⟩ := this; exact ⟨x,hx,y,hy,he⟩
      by_contra! hf
      have hs : inN R y ⊆ U := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        exact fun hxc => hf x hxc ((mem_inN _ _).mp hx)
      have hb := Finset.card_le_card hs
      have hh := hin y
      omega
  obtain ⟨x,hx,y,hy,e⟩ := hc
  obtain ⟨i,rfl⟩ := (p.mem_span x).mp hx
  let q := p.roll i.isLt cl
  have hxy : R (q.get (m-1) (by omega)) y := by
    rw [show q.get (m-1) (by omega) = p.get i.val i.isLt from p.roll_last i.isLt cl]
    exact e
  have hd : Disjoint q.span (DPath.one R y).span := by
    rw [span_one]
    apply Finset.disjoint_singleton_right.mpr
    rw [show q.span = p.span from p.roll_span i.isLt cl]
    exact (Finset.mem_filter.mp hy).2
  have := hmax _ (q.join (DPath.one R y) hm (by omega) hd hxy)
  omega

theorem directedHamilton [Fintype V] [Nonempty V] (R : V → V → Prop) {t : ℕ}
    (ht : 0 < t) (hout : ∀ v, 4*t ≤ (outN R v).card) (hin : ∀ v, 4*t ≤ (inN R v).card)
    (mix : Mixing R t) :
    ∃ f : Fin (Fintype.card V) ≃ V, ∀ k, R (f k) (f (next k)) := by
  classical
  obtain ⟨m,hm,p,hmax⟩ := longest R
  obtain ⟨q,hq,qclose⟩ := longest_closed ht mix hout hin p hm hmax
  have hmax' : IsLongest q := hmax
  have hs := span_closed_longest ht mix hout hin q hq hmax' qclose
  have hEq : m = Fintype.card V := by
    have he := congrArg Finset.card hs
    simpa only [card_span,Finset.card_univ] using he
  have hsurj : Function.Surjective q.emb := by
    intro v
    exact (q.mem_span v).mp (hs.symm ▸ Finset.mem_univ v)
  let e := Equiv.ofBijective q.emb ⟨q.emb.injective,hsurj⟩
  have hc : ∃ f : Fin m ≃ V, ∀ k, R (f k) (f (next k)) := by
    refine ⟨e,?_⟩
    intro k
    change R (q.emb k) (q.emb (next k))
    by_cases h : k.val+1 < m
    · rw [next_of_lt k h]
      exact q.step _ h
    · have hval : k = ⟨m-1,by omega⟩ := by
        apply Fin.ext
        change k.val = m-1
        have := k.isLt
        omega
      have htarget : q.emb k = q.get (m-1) (by omega) := congrArg q.emb hval
      rw [next_of_ge k (by omega),htarget]
      exact qclose
  rw [hEq] at hc
  exact hc

theorem finHamilton (R : Fin n → Fin n → Prop) (hn : 0 < n) {t : ℕ}
    (ht : 0 < t) (hout : ∀ v, 4*t ≤ (outN R v).card) (hin : ∀ v, 4*t ≤ (inN R v).card)
    (mix : Mixing R t) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, R (σ k) (σ ⟨(k.val+1)%n,Nat.mod_lt _ hn⟩) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,hf⟩ := directedHamilton R ht hout hin mix
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  let g : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr hcard.symm
  refine ⟨g.trans f,?_⟩
  intro k
  let j : Fin n := ⟨(k.val+1)%n,Nat.mod_lt _ hn⟩
  change R (f (g k)) (f (g j))
  have hnext : next (g k) = g j := by
    rw [next_eq_mod]
    apply Fin.ext
    change (k.val+1)%(Fintype.card (Fin n)) = (k.val+1)%n
    rw [hcard]
  rw [← hnext]
  exact hf (g k)

end DirRotate

namespace A229141Mix

open scoped BigOperators
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem correlation (hF : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    (∑ x : F, quadraticChar F (x+a) * quadraticChar F (x+b)) = -1 := by
  have hsum :
      (∑ x ∈ (univ : Finset F).erase (-b), quadraticChar F (x+a) * quadraticChar F (x+b))
 = ∑ y ∈ (univ : Finset F).erase 1, quadraticChar F y := by
    refine sum_bij (fun x _ => (x+a)/(x+b)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_erase] at hx ⊢
      have hx' : x+b ≠ 0 := by
        intro h
        apply hx.1
        linear_combination h
      refine ⟨?_,mem_univ _⟩
      intro h
      have h' := (div_eq_iff hx').mp h
      apply hab
      linear_combination h'
    · intro x hx z hz heq
      rw [mem_erase] at hx hz
      have hx' : x+b ≠ 0 := by
        intro h
        apply hx.1
        linear_combination h
      have hz' : z+b ≠ 0 := by
        intro h
        apply hz.1
        linear_combination h
      have h' := (div_eq_div_iff hx' hz').mp heq
      have hm : (x-z)*(b-a) = 0 := by linear_combination h'
      simpa [sub_eq_zero, hab.symm] using hm
    · intro y hy
      rw [mem_erase] at hy
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy.1
      let x := (a-y*b)/(y-1)
      have hx : x*(y-1) = a-y*b := by
        dsimp [x]
        exact div_mul_cancel₀ _ hy1
      have hx' : x+b ≠ 0 := by
        intro h
        apply hab
        linear_combination -hx + (y-1)*h
      refine ⟨x,mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
      · intro he
        exact hx' (by rw [he]; simp)
      · apply (div_eq_iff hx').mpr
        linear_combination -hx
    · intro x hx
      rw [mem_erase] at hx
      have hx' : x+b ≠ 0 := by
        intro h
        apply hx.1
        linear_combination h
      have he : (x+a)/(x+b) * (x+b) = x+a := div_mul_cancel₀ _ hx'
      have hQ : quadraticChar F (x+a) = 
          quadraticChar F ((x+a)/(x+b)) * quadraticChar F (x+b) := by
        rw [← map_mul,he]
      rw [hQ, mul_assoc, ← pow_two, quadraticChar_sq_one hx',mul_one]
  have hleft := sum_erase_add (univ : Finset F)
    (fun x => quadraticChar F (x+a) * quadraticChar F (x+b)) (mem_univ (-b))
  simp only [neg_add_cancel,quadraticChar_zero,mul_zero,add_zero] at hleft
  have hright := sum_erase_add (univ : Finset F) (quadraticChar F) (mem_univ 1)
  rw [quadraticChar_sum_zero hF] at hright
  have h1 : quadraticChar F (1:F) = 1 := map_one _
  rw [h1] at hright
  rw [← hleft,hsum]
  omega

theorem autocorrelation (hF : ringChar F ≠ 2) (a b : F) :
    (∑ x : F, quadraticChar F (x+a) * quadraticChar F (x+b)) = 
      if a = b then (Fintype.card F : ℤ)-1 else -1 := by
  split
  · rename_i hab
    subst b
    have h (x : F) : quadraticChar F (x+a) * quadraticChar F (x+a) = 
        if x = -a then 0 else 1 := by
      by_cases hx : x = -a
      · simp [hx]
      · have hz : x+a ≠ 0 := by
          intro hz
          exact hx (by linear_combination hz)
        rw [if_neg hx, ← pow_two, quadraticChar_sq_one hz]
    simp_rw [h]
    rw [sum_ite, sum_const_zero]
    simp [filter_ne', card_erase_of_mem]
    have hFnonempty : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  · exact correlation hF a b (by assumption)

def chiShiftSum (X : Finset F) (x : F) : ℤ := ∑ a ∈ X, quadraticChar F (x+a)

theorem secondMoment (hF : ringChar F ≠ 2) (X : Finset F) :
    (∑ x : F, chiShiftSum X x ^ 2) = 
      (X.card : ℤ)*((Fintype.card F:ℤ)-(X.card:ℤ)) := by
  have he (x : F) : chiShiftSum X x ^ 2 = 
      ∑ a ∈ X, ∑ b ∈ X, quadraticChar F (x+a)*quadraticChar F (x+b) := by
    rw [chiShiftSum,pow_two,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset F))]
  simp_rw [autocorrelation hF]
  have h (a : F) : ∀ b : F,
      (if a = b then (Fintype.card F : ℤ)-1 else -1) = 
      (if a = b then (Fintype.card F : ℤ) else 0)-1 := by
    intro b
    split <;> simp_all
  simp_rw [h]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have hdiag :
      (∑ a ∈ X, ∑ x ∈ X, if a = x then (Fintype.card F : ℤ) else 0) = 
        ∑ _a ∈ X, (Fintype.card F : ℤ) := by
    apply sum_congr rfl
    intro a ha
    simp [ha]
  rw [hdiag,sum_const,nsmul_eq_mul]
  ring


theorem mixing (hF : ringChar F ≠ 2) (X Y : Finset F) (t : ℕ)
    (hX : X.card = t) (hY : Y.card = t) (hpos : 1 ≤ t)
    (ht : (Fintype.card F : ℤ) < ((t:ℤ)-1)^2) :
    ∃ x ∈ X, ∃ y ∈ Y, quadraticChar F (y+x) = 1 := by
  by_contra! hnone
  have hneg (y : F) (hy : y ∈ Y) : chiShiftSum X y ≤ - ((t:ℤ)-1) := by
    classical
    have hterm (x : F) (hx : x ∈ X.erase (-y)) : quadraticChar F (y+x) = -1 := by
      have hne : y+x ≠ 0 := by
        intro H
        exact (mem_erase.mp hx).1 (by linear_combination H)
      exact (quadraticChar_eq_neg_one_iff_not_one hne).2 (hnone x (mem_of_mem_erase hx) y hy)
    have hpart : (∑ x ∈ X.erase (-y), quadraticChar F (y+x)) = - ((X.erase (-y)).card : ℤ) := by
      rw [show (∑ x ∈ X.erase (-y), quadraticChar F (y+x)) = 
          ∑ _x ∈ X.erase (-y), (-1:ℤ) from sum_congr rfl hterm,
         sum_const,nsmul_eq_mul]
      ring
    have hwhole : chiShiftSum X y = ∑ x ∈ X.erase (-y), quadraticChar F (y+x) := by
      by_cases hy' : -y ∈ X
      · have h := sum_erase_add X (fun x => quadraticChar F (y+x)) hy'
        simpa [chiShiftSum] using h.symm
      · simp [chiShiftSum,erase_eq_of_notMem hy']
    rw [hwhole, hpart]
    by_cases hmem : -y ∈ X
    · have hs := card_erase_add_one hmem
      omega
    · rw [erase_eq_of_notMem hmem,hX]
      omega
  have hbound : (∑ y ∈ Y, ((t:ℤ)-1)^2) ≤ 
      ∑ y ∈ Y, chiShiftSum X y^2 := by
    apply sum_le_sum
    intro y hy
    have h := hneg y hy
    have ht' : (0:ℤ) ≤ (t:ℤ)-1 := by omega
    have hh : (t:ℤ)-1 ≤ -chiShiftSum X y := by linarith
    nlinarith [mul_le_mul hh hh ht' (ht'.trans hh)]
  have hu : (∑ y ∈ Y, chiShiftSum X y^2) ≤ ∑ y : F, chiShiftSum X y^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro _ _ _; positivity)
  rw [secondMoment hF,hX] at hu
  have hC : (∑ _y ∈ Y, ((t:ℤ)-1)^2) = (t:ℤ)*((t:ℤ)-1)^2 := by
    rw [sum_const,nsmul_eq_mul,hY]
  rw [hC] at hbound
  have hcontr : (t:ℤ)*((t:ℤ)-1)^2 ≤ (t:ℤ)*(Fintype.card F-(t:ℤ)) := hbound.trans hu
  have ht0 : (0:ℤ) < (t:ℤ) := by omega
  have hlow := Int.le_of_mul_le_mul_left hcontr ht0
  linarith

end A229141Mix

namespace A229141Mix

open Finset
open scoped BigOperators

private theorem bounded_shift (p : ℕ) (S : ZMod p → ℤ)
    (hS : ∀ a, |S (a+1)-S a| ≤ 2) (a : ZMod p) (k : ℕ) :
    |S (a+(k:ZMod p))-S a| ≤ 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      have h := hS (a+(k:ZMod p))
      rw [abs_le] at h ih ⊢
      push_cast
      constructor <;> linarith only [h.1,h.2,ih.1,ih.2]

theorem window_lower (p : ℕ) [NeZero p] (hp : 676 ≤ p) (S : ZMod p → ℤ)
    (hS : ∀ a, |S (a+1)-S a| ≤ 2)
    (hMoment : 4*(∑ a : ZMod p, S a ^ 2) ≤ (p:ℤ)^2)
    (a : ZMod p) : -(p:ℤ) < 7*S a := by
  let r := p/42
  have hr : 42*r ≤ p := by dsimp [r]; omega
  have hr16 : 16 ≤ r := by dsimp [r]; omega
  have hwidth : 2*r+1 ≤ p := by omega
  let f (i : ℕ) : ZMod p := a-(r:ZMod p)+(i:ZMod p)
  have hf : Set.InjOn f (↑(range (2*r+1)) : Set ℕ) := by
    intro i hi j hj he
    have hcast : (i:ZMod p) = (j:ZMod p) := add_left_cancel he
    have hi' : i < p := (mem_range.mp hi).trans_le hwidth
    have hj' : j < p := (mem_range.mp hj).trans_le hwidth
    have h := (ZMod.natCast_eq_natCast_iff' i j p).mp hcast
    simpa only [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using h
  by_contra! hn
  have hhi (i : ℕ) (hi : i ∈ range (2*r+1)) : S (f i) ≤ S a+2*(r:ℤ) := by
    have hi' := mem_range.mp hi
    by_cases hir : i ≤ r
    · have hStep : f i + ((r-i:ℕ):ZMod p) = a := by
        dsimp [f]
        rw [Nat.cast_sub hir]
        ring
      have h := bounded_shift p S hS (f i) (r-i)
      rw [hStep, abs_le] at h
      rw [Nat.cast_sub hir] at h
      have hh : (0:ℤ) ≤ (i:ℤ) := by positivity
      linarith only [h.1,hh]
    · have hir' : r ≤ i := by omega
      have hf' : f i = a + ((i-r:ℕ):ZMod p) := by
        dsimp [f]
        rw [Nat.cast_sub hir']
        ring
      rw [hf']
      have h := bounded_shift p S hS a (i-r)
      rw [abs_le,Nat.cast_sub hir'] at h
      have hri : (i:ℤ) ≤ 2*(r:ℤ) := by omega
      linarith only [h.2,hri]
  have hLin : 2*(p:ℤ) ≤ 3*((p:ℤ)-14*(r:ℤ)) := by omega
  have hh (i : ℕ) (hi : i ∈ range (2*r+1)) : 4*(p:ℤ)^2 ≤ 441*S (f i)^2 := by
    have hle := hhi i hi
    have hx : 2*(p:ℤ) ≤ -21*S (f i) := by linarith only [hle,hLin,hn]
    have hx' : 0 ≤ 2*(p:ℤ) := by positivity
    have hm := mul_le_mul hx hx hx' (hx'.trans hx)
    nlinarith only [hm]
  have hu :
      (∑ i ∈ range (2*r+1), S (f i)^2) ≤ (∑ z : ZMod p, S z^2) := by
    have hm :
        (∑ z ∈ (range (2*r+1)).image f, S z^2) = 
          ∑ i ∈ range (2*r+1), S (f i)^2 := sum_image hf
    rw [← hm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro _ _ _; positivity)
  have hsum : (↑(2*r+1:ℕ):ℤ)*(4*(p:ℤ)^2) ≤ 
      441*(∑ i ∈ range (2*r+1), S (f i)^2) := calc
    _ = ∑ _i ∈ range (2*r+1), 4*(p:ℤ)^2 := by
      rw [sum_const,nsmul_eq_mul,card_range]
    _ ≤ ∑ i ∈ range (2*r+1), 441*S (f i)^2 := sum_le_sum hh
    _ = _ := (mul_sum _ _ _).symm
  have hc : (33:ℤ) ≤ (↑(2*r+1:ℕ):ℤ) := by omega
  have hb := mul_le_mul_of_nonneg_right hc (show (0:ℤ) ≤ 4*(p:ℤ)^2 by positivity)
  have hp2 : (0:ℤ) < (p:ℤ)^2 := by positivity
  nlinarith only [hMoment,hu,hsum,hb,hp2]

end A229141Mix

namespace A229141Mix

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem chi_bounds (x : F) : (-1:ℤ) ≤ quadraticChar F x ∧ quadraticChar F x ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · rcases quadraticChar_dichotomy h with h'|h' <;> simp [h']

theorem double_positiveCount (X : Finset F) (a : F) :
    2* ((X.filter (fun x => quadraticChar F (a+x) = 1)).card : ℤ) = 
      chiShiftSum X a + (X.card : ℤ) - (if -a ∈ X then 1 else 0) := by
  have hf (x : F) :
      (if quadraticChar F (a+x) = 1 then (2:ℤ) else 0) = 
        quadraticChar F (a+x) + 1 - (if x = -a then 1 else 0) := by
    by_cases hx : x = -a
    · simp [hx]
    · have hne : a+x ≠ 0 := by
        intro h
        exact hx (by linear_combination h)
      rcases quadraticChar_dichotomy hne with H|H <;> simp [hx,H]
  have hs := sum_congr (s₁ := X) rfl (fun x _ => hf x)
  rw [sum_sub_distrib,sum_add_distrib, sum_const,nsmul_eq_mul,mul_one] at hs
  rw [← sum_filter] at hs
  rw [sum_const,nsmul_eq_mul] at hs
  simp only [sum_ite_eq'] at hs
  simpa only [chiShiftSum,mul_comm (2:ℤ)] using hs

theorem allSquareSum (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) :
    2*chiShiftSum (univ.filter (fun x : F => quadraticChar F x = 1)) a = 
      -1-quadraticChar F a := by
  have hf (x : F) :
      (if quadraticChar F x = 1 then (2:ℤ)*quadraticChar F (a+x) else 0) = 
        quadraticChar F x * quadraticChar F (a+x)
        + quadraticChar F (a+x) - (if x = 0 then quadraticChar F (a+x) else 0) := by
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with H|H <;> simp [hx,H,two_mul]
  have hs := sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => hf x)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,←mul_sum] at hs
  have hc := correlation hF (0:F) a (Ne.symm ha)
  simp only [add_zero,add_comm _ a] at hc
  have hz : (∑ x : F, quadraticChar F (a+x)) = 0 := by
    calc
      _ = ∑ x : F, quadraticChar F x := by
        exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
      _ = 0 := quadraticChar_sum_zero hF
  simpa only [hc,hz,sum_ite_eq',mem_univ,if_true,add_zero,chiShiftSum] using hs

def half (p n : ℕ) : Finset (ZMod p) :=
  (range n).image (fun i : ℕ => (i:ZMod p)+1)

private theorem half_inj (p n : ℕ) (hn : n ≤ p) :
    Set.InjOn (fun i : ℕ => (i:ZMod p)+1) (↑(range n) : Set ℕ) := by
  intro i hi j hj h
  have hc : (i:ZMod p) = (j:ZMod p) := add_right_cancel h
  have hi' := (mem_range.mp hi).trans_le hn
  have hj' := (mem_range.mp hj).trans_le hn
  have he := (ZMod.natCast_eq_natCast_iff' i j p).mp hc
  simpa only [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using he

theorem half_card (p n : ℕ) (hn : n ≤ p) : (half p n).card = n := by
  rw [half,card_image_of_injOn (half_inj p n hn),card_range]

theorem halfShift (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (a : ZMod p) :
    |chiShiftSum (half p n) (a+1) - chiShiftSum (half p n) a| ≤ 2 := by
  simp only [chiShiftSum,half,sum_image (half_inj p n hn)]
  let f (i : ℕ) : ℤ := quadraticChar (ZMod p) (a+1+(i:ZMod p))
  have h1 :
      (∑ i ∈ range n, quadraticChar (ZMod p) (a+1+((i:ZMod p)+1))) = 
        ∑ i ∈ range n, f (i+1) := by
    apply sum_congr rfl
    intro i _
    simp [f,Nat.cast_add,add_assoc]
  have h2 :
      (∑ i ∈ range n, quadraticChar (ZMod p) (a+((i:ZMod p)+1))) = 
        ∑ i ∈ range n, f i := by
    apply sum_congr rfl
    intro i _
    dsimp [f]
    congr 1
    ring
  rw [h1,h2]
  have heq : (∑ i ∈ range n, f (i+1)) - ∑ i ∈ range n, f i = f n - f 0 := by
    have hl := sum_range_succ f n
    have hr := sum_range_succ' f n
    omega
  rw [heq,abs_le]
  have hf (i : ℕ) : -1 ≤ f i ∧ f i ≤ 1 := chi_bounds _
  have hf0 := hf 0
  have hfn := hf n
  omega

theorem half_lower (p n : ℕ) [Fact p.Prime] (hp : 676 ≤ p) (hn : 2*n+1 = p) (a : ZMod p) :
    -(p:ℤ) < 7*chiShiftSum (half p n) a := by
  apply window_lower p hp _ (halfShift p n (by omega))
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rw [secondMoment hchar,half_card p n (by omega),ZMod.card]
  nlinarith [sq_nonneg ((p:ℤ)-2*(n:ℤ))]

theorem enough_degree (p : ℕ) (hp : 676 ≤ p) :
    let q := Nat.sqrt p
    112*(q:ℤ)+357 ≤ 5*(p:ℤ) ∧ 16*(q:ℤ)+53 ≤ (p:ℤ) := by
  dsimp
  have hroot : 26 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsq : (p.sqrt:ℤ)^2 ≤ (p:ℤ) := by exact_mod_cast Nat.sqrt_le' p
  have hnon : 0 ≤ (p.sqrt:ℤ)-26 := by omega
  constructor <;> nlinarith [sq_nonneg ((p.sqrt:ℤ)-26)]

end A229141Mix

namespace A229141Mix

open Finset

noncomputable section

variable (p n : ℕ) [Fact p.Prime]

def label (x : Fin n) : ZMod p := ((x.val+1:ℕ) : ZMod p)
def labelSq (x : Fin n) : ZMod p := label p n x ^ 2

theorem label_inj (hpn : n < p) : Function.Injective (label p n) := by
  intro x y h
  apply Fin.ext
  have hn1 : x.val+1 < p := by have h := x.isLt; omega
  have hn2 : y.val+1 < p := by have h := y.isLt; omega
  have hn := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h
  rw [Nat.mod_eq_of_lt hn1,Nat.mod_eq_of_lt hn2] at hn
  omega

theorem label_nonzero (hpn : n < p) (x : Fin n) : label p n x ≠ 0 := by
  intro h
  have hn1 : x.val+1 < p := by have h := x.isLt; omega
  have h' : ((x.val+1:ℕ):ZMod p) = ((0:ℕ):ZMod p) := by
    simpa only [Nat.cast_zero,label] using h
  have hn := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h' 
  rw [Nat.mod_eq_of_lt hn1,Nat.zero_mod] at hn
  omega

theorem labelSq_inj (hpn : 2*n < p) : Function.Injective (labelSq p n) := by
  intro x y h
  change (label p n x)^2 = (label p n y)^2 at h
  have hprod : (label p n x-label p n y)*(label p n x+label p n y) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hprod with hr|hr
  · exact label_inj p n (by omega) (sub_eq_zero.mp hr)
  · have hnx := x.isLt
    have hny := y.isLt
    have hsum : (x.val+1)+(y.val+1) < p := by omega
    rw [label,label,← Nat.cast_add] at hr
    have hr' : (((x.val+1)+(y.val+1):ℕ):ZMod p) = ((0:ℕ):ZMod p) := by
      simpa only [Nat.cast_zero] using hr
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hr' 
    rw [Nat.mod_eq_of_lt hsum,Nat.zero_mod] at hh
    omega

theorem half_image :
    (univ : Finset (Fin n)).image (label p n) = half p n := by
  ext z
  simp only [mem_image,mem_univ,true_and,half,mem_range,label,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

def qs : Finset (ZMod p) := univ.filter (fun x => quadraticChar (ZMod p) x = 1)

theorem qs_image (hp : 676 ≤ p) (hpn : 2*n+1 = p) :
    (univ : Finset (Fin n)).image (labelSq p n) = qs p := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hq : quadraticChar (ZMod p) (labelSq p n x) = 1 :=
      quadraticChar_sq_one' (label_nonzero p n (by omega) x)
    exact mem_filter.mpr ⟨mem_univ _, hq⟩
  · rw [card_image_of_injective _ (labelSq_inj p n (by omega)),card_univ,Fintype.card_fin]
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have h := double_positiveCount (univ : Finset (ZMod p)) (0 : ZMod p)
    have hsum := quadraticChar_sum_zero hchar
    simp only [zero_add,neg_zero,mem_univ,if_true,card_univ,ZMod.card,chiShiftSum] at h
    change 2*(↑(qs p).card:ℤ) = (∑ y : ZMod p, quadraticChar (ZMod p) y) + (p:ℤ)-1 at h
    omega

def arc (x y : Fin n) : Prop := quadraticChar (ZMod p) (labelSq p n x+label p n y) = 1

noncomputable def outN (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (arc p n v)
noncomputable def inN (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun w => arc p n w v)

theorem out_degree (hp : 676 ≤ p) (hpn : 2*n+1 = p) (x : Fin n) :
    4*(p.sqrt+3) ≤ (outN p n x).card := by
  classical
  let a := labelSq p n x
  have hs : (outN p n x).image (label p n) = 
      (half p n).filter (fun w => quadraticChar (ZMod p) (a+w) = 1) := by
    rw [←half_image]
    ext w
    simp only [outN,mem_filter,mem_univ,true_and,mem_image,arc,a]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,hv⟩
    · rintro ⟨⟨v,rfl⟩,hv⟩
      exact ⟨v,hv,rfl⟩
  have hdeg : ((half p n).filter (fun w => quadraticChar (ZMod p) (a+w) = 1)).card = 
      (outN p n x).card := by
    rw [←hs,card_image_of_injective _ (label_inj p n (by omega))]
  have hlower := half_lower p n hp hpn a
  have hsizes := double_positiveCount (half p n) a
  rw [half_card p n (by omega),hdeg] at hsizes
  have hq := (enough_degree p hp).1
  split at hsizes <;> omega

theorem in_degree (hp : 676 ≤ p) (hpn : 2*n+1 = p) (x : Fin n) :
    4*(p.sqrt+3) ≤ (inN p n x).card := by
  classical
  let a := label p n x
  have hs : (inN p n x).image (labelSq p n) = 
      (qs p).filter (fun w => quadraticChar (ZMod p) (a+w) = 1) := by
    rw [←qs_image p n hp hpn]
    ext w
    simp only [inN,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,by simpa only [arc,a,add_comm] using hv⟩
    · rintro ⟨⟨v,rfl⟩,hv⟩
      exact ⟨v,by simpa only [arc,a,add_comm] using hv,rfl⟩
  have hdeg : ((qs p).filter (fun w => quadraticChar (ZMod p) (a+w) = 1)).card = 
      (inN p n x).card := by
    rw [←hs,card_image_of_injective _ (labelSq_inj p n (by omega))]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hqrs := allSquareSum hchar a (label_nonzero p n (by omega) x)
  change 2*chiShiftSum (qs p) a = _ at hqrs
  have hsum : -1 ≤ chiShiftSum (qs p) a := by
    have hχ := (chi_bounds a).2
    omega
  have hsizes := double_positiveCount (qs p) a
  have hcard : (qs p).card = n := by
    rw [←qs_image p n hp hpn,card_image_of_injective _ (labelSq_inj p n (by omega)),
      card_univ,Fintype.card_fin]
  rw [hcard,hdeg] at hsizes
  have hn2 := (enough_degree p hp).2
  split at hsizes <;> omega

theorem arc_mix (hp : 676 ≤ p) (hpn : 2*n+1 = p) (X Y : Finset (Fin n))
    (hX : p.sqrt+3 ≤ X.card) (hY : p.sqrt+3 ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, arc p n x y := by
  classical
  obtain ⟨X',hX',hXc⟩ := exists_subset_card_eq hX
  obtain ⟨Y',hY',hYc⟩ := exists_subset_card_eq hY
  let A := X'.image (labelSq p n)
  let B := Y'.image (label p n)
  have hA : A.card = p.sqrt+3 := by
    rw [show A = X'.image (labelSq p n) by rfl,card_image_of_injective _ (labelSq_inj p n (by omega)),hXc]
  have hB : B.card = p.sqrt+3 := by
    rw [show B = Y'.image (label p n) by rfl,card_image_of_injective _ (label_inj p n (by omega)),hYc]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ht : (Fintype.card (ZMod p):ℤ) < ((p.sqrt+3:ℕ):ℤ)^2-2*((p.sqrt+3:ℕ):ℤ)+1 := by
    rw [ZMod.card]
    have hs := Nat.lt_succ_sqrt' p
    have hz : (p:ℤ) < ((p.sqrt:ℤ)+1)^2 := by exact_mod_cast hs
    push_cast
    nlinarith [show (0:ℤ) ≤ (p.sqrt:ℤ) by positivity]
  have ht' : (Fintype.card (ZMod p):ℤ) < (((p.sqrt+3:ℕ):ℤ)-1)^2 := by
    nlinarith only [ht]
  obtain ⟨a,ha,b,hb,hab⟩ := mixing hchar A B (p.sqrt+3) hA hB (by omega) ht'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact ⟨x,hX' hx,y,hY' hy,by simpa only [arc,add_comm] using hab⟩

theorem arc_jacobi (x y : Fin n) :
    arc p n x y ↔ jacobiSym (((x.val+1:ℕ):ℤ)^2 + ((y.val+1:ℕ):ℤ)) p = 1 := by
  rw [←jacobiSym.legendreSym.to_jacobiSym p]
  simp only [arc,legendreSym,Int.cast_add,Int.cast_pow,Int.cast_natCast,labelSq,label]

end
end A229141Mix

namespace QuadraticCircleFast

private theorem jacobi_one {p a w : ℕ} (hp : Nat.Prime p)
    (h1 : a % p ≠ 0) (h2 : a % p = (w * w) % p) : jacobiSym (a : ℤ) p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (a : ZMod p) ≠ 0 := by
    intro hz
    exact h1 ((ZMod.natCast_eq_natCast_iff' a 0 p).mp (by simpa only [Nat.cast_zero] using hz))
  rw [← jacobiSym.legendreSym.to_jacobiSym p]
  apply (legendreSym.eq_one_iff' p hn).mpr
  refine ⟨(w : ZMod p), ?_⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  exact h2

def goal (n : ℕ) : Prop :=
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
      jacobiSym (((↑(σ k) + 1 : ℕ) : ℤ)^2 + (↑(σ ⟨(k+1)%n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩) + 1 : ℕ)) (2*n+1) = 1

def read (bits packed k : ℕ) : ℕ :=
  (packed >>> (bits * k)) % (2 ^ bits)

def finRead {n : ℕ} (bits packed : ℕ) (k : Fin n) : Fin n :=
  ⟨(read bits packed k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

def predicate (n bits xs ys ws k : ℕ) : Bool :=
  let v := read bits xs k % n
  let w := read bits xs ((k+1)%n) % n
  let a := (v+1)*(v+1)+(w+1)
  let z := read bits ws k
  (read bits ys v % n == k) && (a % (2*n+1) != 0) &&
    (a % (2*n+1) == (z*z) % (2*n+1))

def allCheck (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allCheck f k

theorem allCheckSound {f : ℕ → Bool} {m k : ℕ}
    (h : allCheck f m = true) (hk : k < m) : f k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h' := Bool.and_eq_true_iff.mp h
    by_cases hkm : k = m
    · simpa only [hkm] using h'.1
    · exact ih h'.2 (by omega)

theorem goodOfCheck (n bits xs ys ws : ℕ) (hp : (2*n+1).Prime)
    (hcheck : allCheck (predicate n bits xs ys ws) n = true) : goal n := by
  let f : Fin n → Fin n := finRead bits xs
  let g : Fin n → Fin n := finRead bits ys
  have hg (k : Fin n) : g (f k) = k := by
    have h := allCheckSound hcheck k.isLt
    simp only [predicate, Bool.and_eq_true, beq_iff_eq] at h
    exact Fin.ext h.1.1
  have hi : Function.Injective f := by
    intro a b hab
    simpa only [hg] using congrArg g hab
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩, ?_⟩
  intro k
  have h := allCheckSound hcheck k.isLt
  simp only [predicate, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  have hJ := jacobi_one hp h.1.2 h.2
  change jacobiSym (((read bits xs k.val % n + 1 : ℕ) : ℤ)^2 +
    ((read bits xs ((k.val+1)%n) % n + 1 : ℕ) : ℤ)) (2*n+1) = 1
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_two] using hJ

private theorem case6 (hp : Nat.Prime 13) : goal 6 :=
  goodOfCheck 6 3 0x1d310 0x22a58 0x11c4a hp (by decide +kernel)

private theorem case8 (hp : Nat.Prime 17) : goal 8 :=
  goodOfCheck 8 4 0x65741320 0x57642130 0x43643182 hp (by decide +kernel)

private theorem case9 (hp : Nat.Prime 19) : goal 9 :=
  goodOfCheck 9 4 0x418375620 0x642385170 0x838575642 hp (by decide +kernel)

private theorem case11 (hp : Nat.Prime 23) : goal 11 :=
  goodOfCheck 11 4 0x82649a57310 0x56a38472910 0x68b364111a7 hp (by decide +kernel)

private theorem case14 (hp : Nat.Prime 29) : goal 14 :=
  goodOfCheck 14 4 0xacdb8967415320 0xbcad8967352140 0x888a8e1a233ea2 hp (by decide +kernel)

private theorem case15 (hp : Nat.Prime 31) : goal 15 :=
  goodOfCheck 15 4 0x9edcb7a58316420 0xdcba8e693725140 0xf75b8d6455fc1d2 hp (by decide +kernel)

private theorem case18 (hp : Nat.Prime 37) : goal 18 :=
  goodOfCheck 18 5 0x1af832287296929c8330820 0x1af82e2e4a90c30ce520820 0xee18445395211b18d2112f hp (by decide +kernel)

private theorem case20 (hp : Nat.Prime 41) : goal 20 :=
  goodOfCheck 20 5 0x9c65069dee5a9894148309840 0x9c6506b1e95a907708c520460 0x7120c3c9463409418a8c3c082 hp (by decide +kernel)

private theorem case21 (hp : Nat.Prime 43) : goal 21 :=
  goodOfCheck 21 5 0x13a3a306c98f5a9093986520440 0x13a3a30649ed5a9093988328440 0xa8c52784495888f28aa4d88ea2 hp (by decide +kernel)

private theorem case23 (hp : Nat.Prime 47) : goal 23 :=
  goodOfCheck 23 5 0x18f158a754524e78dacb152a80480 0x1e0e8b6835b128990afad8c154840 0x328c841691ad4334ef22deefac16a hp (by decide +kernel)

private theorem case26 (hp : Nat.Prime 53) : goal 26 :=
  goodOfCheck 26 5 0x2e8cb070c054e99a2f28887a4969ab6c0 0x2f3c8467799b4640562c49843969aaa40 0x15739a89952b1811e3bad242a052ac9f1 hp (by decide +kernel)

private theorem case29 (hp : Nat.Prime 59) : goal 29 :=
  goodOfCheck 29 5 0x14cb70a0bc4e58f9b64ae82c6d54934684ce0 0x11817796a51c13943b534f9e0ec09166956e0 0x127e0f5ea4ad555d484114c64991659c088a3 hp (by decide +kernel)

private theorem case30 (hp : Nat.Prime 61) : goal 30 :=
  goodOfCheck 30 5 0x2ddb8d64ab253eb8c7a094c2e72846b7e8c40 0x71dcaab260ac4a0c77eb9055aee9e68d107a0 0x359d0d1d08c811eab929a92337d941aa71f9c2 hp (by decide +kernel)

private theorem case33 (hp : Nat.Prime 67) : goal 33 :=
  goodOfCheck 33 6 0x40cf39008845c25528535e74c6d264b6868184d71d405f580 0x90924583cb3481815841ce65c79d4d03155da14a5207db0c0 0x1345b6064e15103850dc05d5d45cb1460833d07d745c15114f hp (by decide +kernel)

private theorem case35 (hp : Nat.Prime 71) : goal 35 :=
  goodOfCheck 35 6 0x148044616d670a3191a25da2c738875f41805514f0924de24d0c0 0x167a13843db75460c55c2a21467cd2110994da0d04972600472c0 0x451651f69d3d87cb08541029188565d69c29d587143216748811 hp (by decide +kernel)

private theorem case36 (hp : Nat.Prime 73) : goal 36 :=
  goodOfCheck 36 6 0x6d881d4e23c41c305029e31484b70e3424454896885957c65e3640 0x9e4e11568118c90620c71947cb3587503d54972886c431c68e640 0x9136a36026d94de25b60d7040d239460d51c8160d42937896cf90a hp (by decide +kernel)

private theorem case39 (hp : Nat.Prime 79) : goal 39 :=
  goodOfCheck 39 6 0x129021d795824314164d7088a03a175598a2cf7c668450c4e341b456780 0x118651975163414d910b6e08824891e60c53956883d07d88cc74a7a4700 0x154d53de55e5658d654831e1db28c3232c981e7c91517646d10cd19c1a4 hp (by decide +kernel)

private theorem case41 (hp : Nat.Prime 83) : goal 41 :=
  goodOfCheck 41 6 0x1b0a521134f5d82e27d675c68e0c59c46551d00524e89941a030a7a1263900 0xc54b98109e1087456daa194e085c48a34e9108988c77c60e54495945e73c0 0xb7061817e97543528e386574d5d14db29a35fa570a551b78a1a43c590c88b hp (by decide +kernel)

private theorem case44 (hp : Nat.Prime 89) : goal 44 :=
  goodOfCheck 44 6 0x9c254f0c810c5eb7061d8a49291a9d88b7cd8de3a44854e865686041a9546c1980 0x89974cac11504d72485526210c62de8caa4434f687a1152459b7267e03a59ea080 0x88760a2d59553195d07de0da623a1a0c14a420e40760c91e4e144c3253e508b79d hp (by decide +kernel)

private theorem case48 (hp : Nat.Prime 97) : goal 48 :=
  goodOfCheck 48 6 0x9dca211dbb8c169582ae091044e6634c8b0d2e5aa689d28fbc36815ed19f549118494780 0x3e92998d59adbd45a1713b222014aea8d7442e51c26c37e041e6285d119aac99c53a4300 0x1dc8d2044ae11cb9a95a75e46c7523a0268c8c15d429083088880fb2b4633c592844d529 hp (by decide +kernel)

private theorem case50 (hp : Nat.Prime 101) : goal 50 :=
  goodOfCheck 50 6 0x54d92e9df75820b4417a9c54b454b0a1b94c1c45ef183b0e08a8e2ae040faa685669925c4c0 0x8de5ae85334991db486ef3ce1ccb25ac270512a5c6c6205f9cb292c1aa100e9655818511980 0x244697ad03c7b5f75b431b111302148ec4ed71dcad50f0cd5cf3877db658a8791389414c152 hp (by decide +kernel)

private theorem case51 (hp : Nat.Prime 103) : goal 51 :=
  goodOfCheck 51 6 0x2226d0811637e16649ca5aa62810ba5c76b0d1b9e51a1f194d4dbbc83d254e5f0990806c8cb00 0x35083d9c017247e29c74e8b32a85ad875e416a632652d744c68634a482826c4e544b616efb80 0xec4da19c0d9688ee8da14b41a36f16198390f2099155064f299137386d50c7ae14f7aca5726f hp (by decide +kernel)

private theorem case53 (hp : Nat.Prime 107) : goal 53 :=
  goodOfCheck 53 6 0x9c0164219b7e75a446d86a155bcda108ce10a60cc4f4b24f3ac7d0321d9a251ea60ba52d76ac700 0x115166738c7a024e6261b0d1aa7cc9c8b4a381b83c5b12b90b557a6061e89a15cd0f4af95d430c80 0x17c2619ca903b56814d714850d52b643d314e15dba9d5aa9c734172f96699b8e1ba0a0a4660a1aeb hp (by decide +kernel)

private theorem case54 (hp : Nat.Prime 109) : goal 54 :=
  goodOfCheck 54 6 0x2f2652bc63491e2a2c79f5746e9053d56ae7320c24090b9c5219443f1ab3b457664435c861a3a3280 0x8663b441bc5736a7cf92b78a4da0ac51ca292d6944cc51e09d58b2258443bddd41b86b703122198c0 0x19250d4e4cd5a13267168652a16a5bc9048328b181a68a444ce96d803a5a9364c519332b7ca4f158b hp (by decide +kernel)

private theorem case56 (hp : Nat.Prime 113) : goal 56 :=
  goodOfCheck 56 6 0x4cb05dd2da993454953ec39b91f8a31f041812fc6070caee0d1d482737a69c2a57dca5a58761b26a8500 0x2c6573484762798caa6713423d02279251dc991d1ba03c20309b01ded5a1ae9bdad8a4d48c5b9f5ced40 0xbdb11ac93deb79dc5b9e0c0baf0ca62863d7747bc33b8c5c4557937b378e7c786478899a20bb43565413 hp (by decide +kernel)

private theorem case63 (hp : Nat.Prime 127) : goal 63 :=
  goodOfCheck 63 6 0x2bc1739c43149b0bb4d9b94e8b461db980136d14374cf7812ac87a3554ade98a325ecfe698925b2798623c5b47cfbc0 0x10846d2faa05eb68445de3d07198bf9e59b28930d515b290d28fad8fc8ef05670cf7b790bb9e2b984c770895f935a00 0x3ffd9d9b237a5ad26773a138688ec7990b4acf8dcd5f9838e8df1f46a4494d9f30e362ea4c9eeb0bd38e268fdcfef87 hp (by decide +kernel)

private theorem case65 (hp : Nat.Prime 131) : goal 65 :=
  goodOfCheck 65 7 0x1f427113e3cedd205049e8b5c5601b54d160f0e30bb130199a6229da8864255991a4029a04fd8372ca40b9480d19408f16b64a2871d5e4dc00 0x312cf1a8a74e480128210ae4a7d41506cc4ad3abc937449038f1af5fb880ec23e6060e27524d90c04d919a5814daa6818f205698c8b1c5c880 0x2206e9d9b403c10a640c43b2050ebc62657bf4e8c7405c6cb01328cd8216b998e2c85ea70c3502154d119648f45b446d44b56aa1c9c4074835 hp (by decide +kernel)

private theorem case68 (hp : Nat.Prime 137) : goal 68 :=
  goodOfCheck 68 7 0x1a14b9a5e64aa86439e380689d9b02b963a681134062455892ce4c1248dd49d7ab60a10ea9f0846785a704d85330c94a203e3dfb06b089c31840e00 0x818eac1264fb96ac133844483af20ed5887ec8f3152690bc28b47232ed8e0c16590016901f25829de8d0a9150214ea1832a45418363e12e6e4d980 0x444992b3ed8e0e6c7d4bd2cfcb3d1a757b43478eaf382830c34719b058f5b2a790161472e9b0c62f1e430e9db3068255a7729cfa51ef5dc01460315 hp (by decide +kernel)

private theorem case69 (hp : Nat.Prime 139) : goal 69 :=
  goodOfCheck 69 7 0xb06fce374e7cf1182c56ab50c0d1b850222c4821e0c1ca8c0242599902880a892ee9ea670b94b60abda921e1c51d0805d9946e498d7c1a1a26895900 0x310acddb2841cead1a7851b8060a834a05d362c69cb070a8cb77e7012f16113a27cf484168d46293e990a31251e2426ac42c884502e2418b8f86a0700 0x3b746543d3ef8c3f80204861cb49a132505032a950be6638b9b84747b486c85141a348a67cac1037c3d2326cc163f820cfc350221bf7c5d12b10f5939 hp (by decide +kernel)

private theorem case74 (hp : Nat.Prime 149) : goal 74 :=
  goodOfCheck 74 7 0xc13329032c84fe40a1ed06892a49b1f862e21772a94b77611e204c418c15ae810192c979d06384334a462ab8c58a3e60e239c3c150a8370139a6ab86227a8c380 0x11c1225ccb56f0d40a84501ad5e9999260e43be388949342193c430c988c12acdc604106ac703d01016223c96859d9590e8d2a7e79e856d01e1d031472e3e95200 0x173514edd3f1044cb790545491cd84062c4e20750fa18734d809010b8db63a299b89315cbb4268ea73c200b086098b234349433a7df0f342493c9494fa188c4503 hp (by decide +kernel)

private theorem case75 (hp : Nat.Prime 151) : goal 75 :=
  goodOfCheck 75 7 0x956b74229e9292b1a31862500d2f2831e3afc0b05c20ca76ce59a428acd35822d41c2c609af800993a2230dc878e22a6061151f1e5428e21114bb851913e0f1d180 0xea1980418a8a7e1d39f6c12297107171690bd4415a7603440ce4c254444a5605252c02163bd20e1ba432a58a2768c72b4310d8b1e31e1a4d19f3206e46922679a80 0x76527040a28b26c58b4188dd3968b562d0a1e31119084b81cf64ad0a7868f2c4d0bc2124c131c3d5931219d1a8054d893e71d2568da3c55cf4c8d806d239791c1ab hp (by decide +kernel)

private theorem case78 (hp : Nat.Prime 157) : goal 78 :=
  goodOfCheck 78 7 0x58f30fce13911d6bc1a404c14c457819819a163e79d442e495041501eb86ac9bcd528811972cd6071cc42a78680ac23aad0cb8a5018c8cb921a46ed4086c94dc960fa500 0x143b28042478c3c9b4366202e94096c414d51ac521d5b944a8f037a3a2a12cc538938fc30d1698a9a6ed8bc90a3124b66e0c9290c9f42987e1909abe08840e8eb02295e00 0x19292c3a69e5ef909c14f21158e1e62c568d0a93114bbd8f1168f46656c043049c73cbdfc5870c3397d20a06525d89e0a80d817291504508244a741602b8a515039b0c33e hp (by decide +kernel)

private theorem case81 (hp : Nat.Prime 163) : goal 81 :=
  goodOfCheck 81 7 0x4067318ca0679501528c31870583c18f3cbc35a752141ce5821131a71a5e29db26e895930aa06ae7c65e9588f0e4b209cd8c74447848a961356cd24c841405889a4961f0499f80 0xa7cc43ce393068c7ec899f7846050028d09e5a5db43563c80e9eb26b55e91d8553263a634089398ca9a0b0929d1d32c11447b090385018b1b2add29812b99888315394960e400 0x472524e286f04c4f3314f2c7928c118a541234b21f3996c5e08544a1330e342ce5e9914256fca3a74605bf5744c0a71041c598fd0d1453c8876c4209a80507901f261b7a2fe225 hp (by decide +kernel)

private theorem case83 (hp : Nat.Prime 167) : goal 83 :=
  goodOfCheck 83 7 0x1182019e55d876c8611244428cd39204385b41b8248d0cb106bc63e0c754c198a05c7882671e645d8354a6cf8d1c9a5ae7b0198f14461ac28169204ef252b7525f98724d1aa8a58d00 0x462be9ea622f3a3454259481ab2b2581a12d0d8e9a2c3c07b2d23a329dc256c71f9418118ae1e791bb0b1e51042a19434405c884c0a7130d20b46307d0355a5d54198cc9516ef2800 0xd198346c6219274e12a3048da29b091451aaa91e0d20dad28d60bb5d38ca32d013b7243672f487d09f648a09b9c95acb82b943b6a05810931a8be7084d484ee992d0e661d11532697 hp (by decide +kernel)

private theorem case86 (hp : Nat.Prime 173) : goal 86 :=
  goodOfCheck 86 7 0x17b27b1500c8c542168846727350069456e5518706e9cd50857010d0cf3c8ec534b26b6482749418839564333242792a1529299829f23690521f13456300f0858e6e147bf44da51776d4e80 0x131e7a7491f4325e1b60156a5673e94b6c38b4610669b406ae13f16181174951910aae57118704e3b90c5515301dd5128d40a77d1d1c009327445e8252212322d01a689a81edc54d52b1c00 0x231496885ce361a693953612d7429eb4282c11da2761ca9c8242142be1ab6149199ac990108eaca244a807830d4c21566b8a4096140b674dd08eab461479541f0836725af64ac655867a5c2 hp (by decide +kernel)

private theorem case89 (hp : Nat.Prime 179) : goal 89 :=
  goodOfCheck 89 7 0x4b4296c07108d59974e63a0169d9b29a51649a4786d36014b89a86d53c866abb618bc54a5011f01245614e98b64443b54335a341c4522d1bcf769879c309071facfdeb104ba09352888402d18180 0x556a3d13b810cf9e30a23a7b0c22259a08e246ea44841cb46b82f3e71d32d101a932063f6429345a2e43af945ab12a41abcc210919474da8137a0d54610acd852a460b396c5e53a885f2e022d600 0x7803caaa4ed89829536bd39c055ae0edc8236f1262780facb5a8aa99e7e258a9b2346d3247c3463c48324a564f01634e82b9ef20b50ce962615112bda2f4a8c2a7e22d56222c1650c91dacda99e hp (by decide +kernel)

private theorem case90 (hp : Nat.Prime 181) : goal 90 :=
  goodOfCheck 90 7 0x18cba44d94e17506b5b05e4a57114d412421003361510750b5236034472714b0ca3550df40950a79d42466d97b547af2a50816a6d1d9e66995bc8ca57568941fc7ae6184838e413a3e2434c08dc600 0x144f1e513523f5dd125b51484b0be68c205e51364ba43022c53983a2054b04f281e3756c8d4855f3632ccb3f706a63d69055c50e7160b8725a8e9c811a2ad1d5214ae6881a6dc34680161038825d80 0x2bad9e2e7d9775052da659122488882ba02a10710221c43956bd570916177946a4521622ae2aad8101499b9834bde5768f5ba16d50c486cba6435a14acbb10259330d13b706a99d1a8c1c0c4a207cb hp (by decide +kernel)

private theorem case95 (hp : Nat.Prime 191) : goal 95 :=
  goodOfCheck 95 7 0x15a5d736b5dd969460c915287218454ca06310c50110c78b5f78853731d32e6ca01057574d1d38446d82d1a42918fd24f0cc9aa378c0f837d71152ab15b8124512abb6126177ae2d270e4c49e9d359c0a8a9600 0x109b1e2636c30b978d838072b48501c311bb4aa2d7cb8d4a8d3ea84547c7a3b2ddf8e32ed2d70a9a5a286f2d01280963a18f4aa9487684c4221a33b6d66c920be716145d9418b458ab894c4c7169dc1240e4c00 0x2c9545eed9561ef551805418855636337bc185bd781c9377d0dc9f450081708caf520ec4ace4cf20d85444cb338461a19f18b53944d9df52ea4df687125c936a508b0ea9b8be2234eb0b2b846ed97c74afaacc hp (by decide +kernel)

private theorem case96 (hp : Nat.Prime 193) : goal 96 :=
  goodOfCheck 96 7 0x1922cd2204a1217cd011f38e03c481287b7aa8d5969afe79992a5d8d26500d31056e203a116b2636ada5b12d14e5e46ec598245470b44324a0f4b8b3779327311965454b9cd63d0dd411c681d76b7d9b050f1b00 0xc694b962caeaf1042594797111f8ab23a75d3a1de48594501d6464f8d5cf0282348d298043d60ad19845649a95924e103306582094b6c38a83dbd3362a2173b21d3e7f6955b9a2e05f389533ba2851b61355e80 0x4e491d09910ecf2e9eb569c605a970992089342bda422d6be2d3899097182c2b8d66587255124ae3c8443318b8a473068d08f893ea84c9050d3d013b16e52d5ee24450515b8a751e30d2d7204b7eb0b295cb5128 hp (by decide +kernel)

private theorem case98 (hp : Nat.Prime 197) : goal 98 :=
  goodOfCheck 98 7 0x2bc5637c08f35397230c61fa9b2888467a485c8a772e8808b151c88465c25f84194189d3166f01a85996df5e68c8dc31381c99b4d87498f415b3947e91e51510a06135dcfaa1dc2d79589a51a29d518360e824854b80 0x1f2abcc24ca649e986c23899a96744222968b33827d24c474304359003b6aac678f2a254916e99aaf40baf977f648464316a1b74e4603b148c983c702c45b6d45602e013c1b3a151b8945bb9a295c8255da477a12e80 0x244c076c558c1505d43565c2d4d549558cfd642629843d33445d09038499b639235b8c4c4eb6329160adc5d25d10a8bbd7cf348b52bc664ecaa5a892910653881b6f49dc04b85494503221a625da1a4358120b84ad85 hp (by decide +kernel)

private theorem case99 (hp : Nat.Prime 199) : goal 99 :=
  goodOfCheck 99 7 0x6c6e168a80d28238215641cb484465cde6375b82a901783883d5d659166ca177238a98f67bb4c5ed91874031cc564f242924d339621aa7af394bfb09461274c16d1467705a8c7d45f70250556c15e13854d7217c60800 0xbf015214273e6a5171f471064b0d70c32728a0bb4f015547a4e147661edca400dd09706e88f9a2d2df515e79a9214cc38b7909148dcf2c2f4c20d24b4b30c4a69026d56c2b1071a018d6b09d7ef0726acc45599132e80 0xfc2c7170e212ab75bd40cc1e983d3aba750da0b9105dd087eb9126b6362975e7a5511b690bb7ef1b3c7381b6234df0d7bd1ab8c2149ee06b6714d0b69425693d2828b68b2fa4285ca4548f475d5163e2f34f036b5183c hp (by decide +kernel)

private theorem case105 (hp : Nat.Prime 211) : goal 105 :=
  goodOfCheck 105 7 0x5bbf8e9bfacc470ca8a08da9a5c7857a81c18049ddaf36500d158dc83a73159124799aa20e799d2335522e2b39b4315230bcca5a3dc987ebc19e9550956189e4106b146ce2da21a1293405af9842bda300db362484520e59c8876e80 0xe37097a0cc7588dce3c0acd17058a538dd5fcaf26174edadab0a584b25a723036841414c84abb0a3223d594d60997b17111a0e09cb46943dea4553398700c5654f81049e79dd4b4b9bce4312ec9b38466034cd21f7e8ac080d4e680 0x5b8ca23f59a04571044c503d359dbb66cf8742b749a75182de3a11ecf8cee5ca0f8f33c5f84c945ab0a42c4309ac2999c4d5b77050b2f903c8519d608d5075470ee7aa5ab0898920e2a76ebb0172b60ada36a662f130f265b184163 hp (by decide +kernel)

private theorem case111 (hp : Nat.Prime 223) : goal 111 :=
  goodOfCheck 111 7 0x6c48f504e15c349eec168e46a5b2e019ea87ec55af0e606d11080a22aa3654129bce0f7d23b29454d0ac985d28f918927f2602bb414617d98d1964205798d5174acdd9823364226de7bae9bc748971d3867136c008aad60d70cbcf22dbe1db6780 0x8c12f349d2d30e8a63a5c4448f8c732e80acefd9aefec5b32f21400320ed51129b067735352ada72356e10d98885f15e9240563407dc8b5254624693a0ebccfb0455a595cbb570a13dd9c92860b06c3d4e27d1d80f0b17b4369e8f51921ba39500 0x1673e176543ba7a44cdca7692a9471b06053199b70b0e9b7be9e393d05dfc6d65eabea825c9f91236bbd8c93c127899e425936c660e6ed4d4c3742105b582244a84a24133909282d276661a384235c485e1b10fd29914d8c44febc8267325783089 hp (by decide +kernel)

private theorem case113 (hp : Nat.Prime 227) : goal 113 :=
  goodOfCheck 113 7 0x18867a9354236699b2f764ee19892452a2858674d89f81072b80710a845a1e48fd75ea6f98723e92c32d8abea963e0a6f1b0c579de7bb681362efd1b4aac85ed223b7267370d618b09381752e5209e4de14ad19bab45a881d4a1b02f1191768a320480 0x639095465963a204698aa8672dd0097ed99a282cb3dc944d5c9b5b41dd2f934c734666828a48fd2de7ab575cf33156a6d1d422c362cb6aacb810167bd20fafde3a905e05a3f598b1b864674874705f0e8942d8538d989b54253000879c29dd0a6c4e00 0x5fb62df9b2ec872e425e0c5c07e0587c4ea71dce762f33265145c3f5c7aefc31c384c38c8300f3842dabe5d1a42dad76f1827b437b4d96456d96c078b7121e096812bc21e269120552bd0ae76c10db62d9bd64c843264c6839fb2db1d26b1c3a920a28 hp (by decide +kernel)

private theorem case114 (hp : Nat.Prime 229) : goal 114 :=
  goodOfCheck 114 7 0x23a1c672dc876393a0db3489f3b892a6215521eaf59423b16614fbac4a03b93b2e86628dab6f1443f9525c98cd91d02dd4c6c1546af6fbfaea2ed34b5045f8164468f6613b59f8220bc54ad6a659617d425b01607607a3006068625c151ed8b967918900 0xf2168ef39164b57cc44fe6bedf88c2a66d69cfda8eb57b76af3174b8796a93b3252b0e16ce20a3281755c0e885d303d6f60898e18da7966691456c0e2990dced9d3830ddb083868c9731ee92d8d400a1045148072df0fa9c8d27285452030faca0f0900 0x13d2b01709d0782b9e1e890d508786b4cd684b33429e6e29c75aed99f4db7c938596a85013809d2155aba38f15ad3d6b15a653a5685c46c261029395993a759aa89c0add37a303ad2fc1d9cd8e505be2549d85a126a18cd214998db4520e210924622061 hp (by decide +kernel)

private theorem case116 (hp : Nat.Prime 233) : goal 116 :=
  goodOfCheck 116 7 0xa98daabb95c4e500a53618d745a76050946eb0f4c20c67e193b77eae48e9c12d7e4525b359e0a2a722b127cd06744ab182eca5918b1f488b0ff622c50c6f084f758ecf42dbe14b81d95f7079daf56219e6c334681c4abc4b8da1c737938ba81102427b8380 0x2f4c92caa0ab315351ae54e577451cbec489c2b79e4b9103336f4d07a3323a6b3b255c73a6bcd6c51b995cae8136491510c6fc5edbfa330d92ead163e8a5de89c236b13c8784a4c30858574e0ce304c3c773c8e006f9c5b3aa16e7108e1b4030398643ab100 0xa3833b50ad70c6c0a433144a89ed1c21e8327bb4c055c4ca4bd2160cc4d5d35c19aa6f74b1db4117915618ea1dc7bc69b5810ea940a4f3f17e8a18d525e09ee93ee0aaed108a989cbe51171f6e39778a63dc6b1674d69e370babf048dc44cd8621024a3fa03 hp (by decide +kernel)

private theorem case119 (hp : Nat.Prime 239) : goal 119 :=
  goodOfCheck 119 7 0x11f8b43e6d05b63b1d5f8a4464ea792ada5f9e5150a7b4a9519a78382519971ac87d6809572d4d5e81da29248bc0061846d71388792ddbdd7d49aadb12922e8e1858bdbf96572fd0ee141c806c3a8c4c5764cf084ddf02585b4764774e0e9b53148e625a92351b180 0x41b2f0ea7a9854919ee6e7ae91c5694660224fc3d8ac73ee190d2c954328acec63c9b3a059c7586288ec0b5b2825ebcf4c55c3b73b53ae2cfc2f4ab4b7adc73661336d2e5b7b2e7461ec12f1e77a40de40cc9da84b0566a13521a2329e9888c33c4482fc0b052100 0xa20d51770a6f2b14fcdd76e1cc5ca70e33f3af095ec6cd323808d85ee2c6e8a3d02b4cd2c1b42ec705ec4024a14909678229f0b7e9157379b660e9aaa7ad48f9044a4cf66a8ca82a8bcd17f52ed1e4a48e83cbd163274e1621488ae253c3a853ed7fad7abd21e024 hp (by decide +kernel)

private theorem case120 (hp : Nat.Prime 241) : goal 120 :=
  goodOfCheck 120 7 0xe160a3e044e91eb7dcad99925cf3da29fe8a2ac4c4aa1f11130d0b6b8b393634b2b78d16b60e4e80c70f792efac0d68930dcd60504f859053441c47ba6640ccb091f57a763046f9f517674cfb1af827ae36eb8a8d8054afcc7114d49734f61152b2043ca1bb6caaf00 0xdc3164bd018cf7a2ff397b0946e44c4d7cca975d1e8a0598edf0b6763e26f8a45c71bc3b5886b8d4b53168a6be00aba6bdcbd15c7086b4b54e0df5a46e50402872744c408a98775698f5a4438843c151236dd95b49676f5e506e3691268309f9b08bbd0dc2895ccb00 0x3e248d0daaf1c6416358d5384442aceb0b812c862253a86c5c7dc5645d11435ae4edd46a5444d68ddf6fd6d287530639e1cac22e452088dbe09dbe9625da01a3c1af27a9b0ec5925e74559066b975dd13bec335f7eff29e691c3980384b112a0bbe81e0af34eb4a1ec hp (by decide +kernel)

private theorem case125 (hp : Nat.Prime 251) : goal 125 :=
  goodOfCheck 125 7 0x2a6a96df818f69133960744ddc1f74a811df13168b42871efeb839f19b473fd45d80852d4fa0fb44249637ee2eccb06d97491176e281b2a6d19c439314ce429ea0fca15db19e22f7bebb89157afcd21b540c2a5d76486b15e5664be6c8c08e00e757f9135a9811e819cccbcd900 0x24576467896712ec04e746e55bd7d7c0851d2bc50193ba64f90c262141f39a4f2522936b13d5e33b4ede8490fa227c4bac70c792fa065b7b2dd275b28991bdd00a05c121b16a4d2ff0f40a6dfd1bb6b2786a2d0773b868b672b95831e9388ba0fc5ff795545c31e89aea8f58400 0x78a5178a9aeacd695c37eaa66fb152fa4d98273a3670e7a40d8ab08446f794a4cd7b1c76b31e840943030d28de07856b48016d3a0ad735ba856b58af7f965458c59664c3118b9c15b3d18ba5655cc4db2fc8ddc1c82cdeb9dd0ec5336f170d9cadbd19861ee9d54e8d9f2a09eee hp (by decide +kernel)

private theorem case128 (hp : Nat.Prime 257) : goal 128 :=
  goodOfCheck 128 8 0x212050410c706f48245238593c69555f12176e53605606713e5a2b35075162395e1c782e64032d5d57546b6a3701444774114a7d32302c5c73297f4966141a401f2f67723b7a2a2608791b056375761d1822193d4d237b254f1e156c7c13581045047e3f430a0e4e27345b0b65336d614c4b77283602313a09680d1642460f00 0x451d4c23293a365d0d31324f473c687a796d1124555472063d43135b3361106b705f584815667421576a71566c76627d27182b0f0e4d447850021f511b037c401c672c733b086075530b6416124b094a3e5c59496539460c173828772a2e7f7e3f26305e35412d2f6e042542226f4e200119057b141a07376369341e5a0a5200 0x1e620d757a4908486142301f7c3e072b5609034b407c512f4b434b5a732b544c31396e460f54080c22541579262e2c413b153e4661294d7c6a097a53725f273b213a1d2a54774e68434245085c720c306b2a23177a3679771c1c01095b24690b58625619184927312c68062751274f7d577e253c35081f1f26404855140f1d46 hp (by decide +kernel)

private theorem case131 (hp : Nat.Prime 263) : goal 131 :=
  goodOfCheck 131 8 0x4c80484e7f35684d7b1f1d6b41337d2b635f5e0f6756753c72190a27016e556d50123a57812c38513930225d601b0825175969587421760c79641c0d6110454304314f28075a2d364a620e0342462f7a731409376c4753021a77543b153f052e7844131e713e65062066294b6a40325b6f7e263449820b707c112a16183d5c52242300 0xd5e817e11740a7a334a22294c6c4e326a1e0b1265632e7716507c6e191c497239465671705704133d514f5f6d64282c035b62407f7b82173a0e802d35442143367615251d056b27605a5c2f3b7d0f7514415934233c5d7308183f6710530201584d1a791f7848552a690652072631206109456f38474b0c6830543e1b2442372b6600 0xc52786e5e40686b307e4d7c106b4216181e3550076d815e626e6668470f4d507e3509797a537b27456c774f4e6c727b503341144b1610050d83440f1a55706f397b7b702f6229155e711259281e2b2a46590b4c4b684539270f241743230a1e6f42274f6b7b5a40477c11564a5506192e786354646b2e5e162a116d7c48560c144321 hp (by decide +kernel)

private theorem case134 (hp : Nat.Prime 269) : goal 134 :=
  goodOfCheck 134 8 0x115223460b412842607c61482f3b3d0d17307349516c086869382d655a6370017b0e5c0a4b296f45574e26168078354d7e3f227674827d2c37841f0779147f7519365f1d04836e21151a594a6d67587132254c1856200f0243623c5d7209272b061b406a668147313e0c7a101c5b5339552a85333a5013032e4405346b4f121e24645e547700 0x134c4050205947554f7c651b495801524651732936675f3f397009226d6e38216a04682c7b7d43032a6318693b375d31150217847110085c5633613a727a1f825e0c2d7e8023541d772b7811166c4d44570a12351e74790d6b4e2614607f275b340583533e304b064219243c4532755a3d480f07851a2f64761c8162286f4a250b410e2e6600 0x68661d2b1608563640596d640f6b1a7f42021258484c417e7c4c395e731a36636d2268831a365870212d285a28803e24294550847a543a528217094a6c05690810135c621250321b31502f37604e3d77052a0753540a11054f434f111a16691e1e3b496f0f683f6b3b813e78441f1f241b424b5f06535806402b515c2a4215771204312f5e0b hp (by decide +kernel)

private theorem case135 (hp : Nat.Prime 271) : goal 135 :=
  goodOfCheck 135 8 0x666b795f07810c381a181d5c6a76554a7801194d407d2374500e163448245e63276e06770d051e701546220a5b217a0365144449295d4b4213311011853b0f17523a614e7154802e436c3f2562642d73333c45080b8241302c475612357f72592636693d2f584c4f685a1c09861b043751572a6032201f0284837c2875537e676d7b2b396f3e00 0x1a4a0e0d3181402908710c0558847663790a6f3728425f0265063d857a241e07865639673a44138368517b5a1d2721152c78410946166e1f4373205077536a2d5d34543e4f30723c0123354945037f17252a6b36124d2f223f382e0414520b66263b69705c591110607c1c197e747d476c5e554e2b4b4c486d6280325b1b3382646118570f7500 0x2f531e8041661d5464813a79416e3d425f6a301f4d2b6b3f6548604e311e628785274137633e455c29692458855e177581013f6a2436553b0e0987868320633e2a2f7d666b46611508057f431960072b817a195b430a5b1d748412740f7d854c101949583d814a643410621470661241214d674d724a642f3c162c490c2d7b76032c4758300408 hp (by decide +kernel)

private theorem case138 (hp : Nat.Prime 277) : goal 138 :=
  goodOfCheck 138 8 0x23802e6620852b728801304219790d597f7c3770443f847441762734293b28384f0a0371431f08823e6256816a54051b550b5d7e0f2a636c587b57875f36313d75675a5e4d48156e452c516412114e0c32403c771e7386396b4b685213894c2d4a18146106171621537a65833349691c35106d2f5b6022503a787d0e1d4726020407465c091a25246f00 0x2c814e3384731e625e8879560f7850207c10367049723482667601421752315d1b2f48861f3e536026144d46570615477a514f5f595c212e3f12693b452b30291c440c074175657e713874614a376c11326a774c196e1d394b7f16872a4083546d6b6f0b03028913228564350d1a5a047d28242343272d3d3c18550e7b3a5868056308255b09670a8000 0x6e431a1f13255484227c2b636e65800954538867591d055e800a43706680703e2d42712150257d78690d6e57691f0b4c691c253b637a19412c1c4d0534765d04275460174b0c8266056a0b773149595b0b0b31438446261b305a811e7386847254366e164f503c195937016049581c751b4973483967880f85298a7613868a22641e7f6f20312d18757d hp (by decide +kernel)

private theorem case140 (hp : Nat.Prime 281) : goal 140 :=
  goodOfCheck 140 8 0x7481400b1d2806498b2e3a68331a1c162f5a5e78012b6056535b027737658646543c3f4d7a2c085c1e61203e5889416f470744625118210445760d1f35226610054b7c0e4352137d7f0926591b71886b3975190f11727b300a6c830c2d2a8473644a366a233b63327087822585486d801455346e7e1531176724035f574c50794e4f128a3d695d2742293800 0x83085e3d226d1f2d31218a1c4317444935670c7870523a8b2c363e235c181d323c280680134d6e2b2558627510790564727a405f0f741a6b7346570d0a0b680e4a2a841e5b6c535947035d896960076a26813b016f294f197f2415347b822f66762e028604412012274e55615063877d3f7e3956147c161b4509374c38485130883342655a854b5411717700 0x7c587e6b7805560c02234c5e355d056a6d7071715e32706d1f1f23336419811f493189635f20483c8c09193d27051d216f613a3f6d531e4f44205c2868766377594021786c8b7c15673c4849545130350a8b5a014f06066a7d567783406b7923753603471d470f2434194c7d417156241177654189074308403d593c862734332004155a072d88115f53552d hp (by decide +kernel)

private theorem case141 (hp : Nat.Prime 283) : goal 141 :=
  goodOfCheck 141 8 0x5153584f082d03336e235f7e1b22823e093171878c7b1a4c4939785a0b1d1866413517621c690173760f05304575890c0e046f68860280287c852f27655c143b3d3f595e7a6744796a7f380d57488463242c341e722a6d7411211329074e12523619473710433c64268a467d5677835b4a32065460162b881f1542254d0a6c20616b50402e7055818b5d3a4b00 0x7804235e157958533e1e7e055643812154774845721f645f3565387a075a84360e0b446759476d50253d690c188249034f1d714a8a402006198b2d8c0a892f1075011c743f2a22604627126c094b7d4c264d027342292c6b3a851b7b615208873b163731555124113c837f330d14396f6880762b6e6a17134e322e3428635c415d700f7c88301a625b86576600 0x665e0941840c68843c1d0e7c680b66671b177e52734902655a3d2937495e461b6e6f0882892f1a3486705185678616222c30530a1c0c471f885f504510723a0f0f0e21190f2833253a8b54801430662f3309223e2c295c52153d2b362738344c6d3e4c6468871a5b734c364a33337f27766b0a34747d722e26452944636a112a4f5d606c18092b11828263208b hp (by decide +kernel)

private theorem case146 (hp : Nat.Prime 293) : goal 146 :=
  goodOfCheck 146 8 0x61792486426e6b28852a7e312d3f5a321e60076d597c04735b7a68086244542319707438341c3c3a810d4812696557400c7b4e135c3e168a7d5e4509355d1b8f1f1d2187208366510b3b8c01363914582b753d2729116352174a728e268d376f0643788b4d02767f804741305356500a671003332e905f2246882f91712c6c1889551505774b490e844f4c820f646a1a2500 0x161c523634472e5a11184e8e89094c0669292a87597c6078902f0d2b406f7a371570328c7e138b036577214b64043b7591801b58545d79837d4263241073253a4a23085f2d070c380b6728195774308d2762845c3f6b486a446e3345556d1e828626171d851441883d8a3e35018f721a4f4d5181506c53027112395b0f435e663c20050a6861492256767f310e7b1f2c4600 0x4419397d441f4912240f311851733a4960086d372a7b538b86527f7b3a358c4c580e121b446f7a393b614d3a0b1d62757a76467b35302a2a55137f71110a8a4211237f562371554f907d8920770e38122d2576255e45278d451f517e823649016d17871a566e0a3713196141453e4a4a360a615621805266374f77688d4f3815544c224b0706522a246e6657431d418d2a19 hp (by decide +kernel)

private theorem case153 (hp : Nat.Prime 307) : goal 153 :=
  goodOfCheck 153 8 0x653431032846694720982a93081b23141322481e425080585a098d758b4f3271361a7b44218f705d184c960512670251262b174d1c2c5455061d66878c816e767e823a62277710190e533c783b25492f377c791572566a865e33890a598a38836c1f7a5f68843d886d24922d292e5c0f0b359707573e608e6f7f7d406445439473521195740c3f30394b4191908516634a5b6b0d4e04016100 0x8f266e15198d2e0d0c73217e5c7c3b3e315d410b3339575b821f581e477636464d53597d1418447972205a3038064292346b5e981c095501223540712a07803c81244361624f1769837b04656f0f084a8691931b751a840e1d1223324e4c56103a487827973f7a9611492b2d63678e2c9454684b2f8a87749037855f648b775170660a4589886c165229500513283d7f8c25606d03956a0200 0x2e7a9538861c74685e493e862a394d1c5112338017750c2409437e4e65140f36581c5d6923574435400b3e8f2f6b80692492607d6c798e80532757391a456786634d2206551972984e8a0b663d83462a5173665b3503167e4a061a8c476519111f795a475846273b704e45517d720a893e7f9226993837630a0f1f5d5396967f954e0a94731e5a030601156146460761614c6b231b3b03964b hp (by decide +kernel)

private theorem case155 (hp : Nat.Prime 311) : goal 155 :=
  goodOfCheck 155 8 0x2936063f6f0342514b3d7037915d7625726577996175536a8586798f2b31191128571b2c1e0c5a5c5250150b934a4d888b6297553b494727261a0d21074f691d41145f804e4559604401894c0854743048562a38431f16132d589422820440462433965e8e2f7a126605096c633a6b2e7167230a39351c929a17837d028732737b7e95819098347c6d187f3c5b100e3e8c8d6478846e208a0f6800 0x228715683818406e238e167f36090a6a03506b1d818206203e175710191f131a348007888c854c1b8a2a909605122f2c835c01293289082e69865358378d730e7454417949674d847293715d566c4f926d654a643b555246945a3c970b910f662d26478f992514391c7d4b352b42777e489a7a63628b3a283f5f0445765b2478617c112144705943337b0d020c60756f27304e5e98313d951e5100 0x907f703b925e398e8e919a3931628e847b100e26364b4f380535204f5483708b0c352e878a26482f69333a77594e2e870c3d4a9918656e365f59223f9791958a2f0e173a9319990d528a7d8181099851204c2c41042d2e3e446f2a15202187150e6b936c714465161a39828a6c6334692328216c184e853c0f892f88439365946b0946108c86735e45333f365e2c685d6a989a25745a7a55992182 hp (by decide +kernel)

private theorem case156 (hp : Nat.Prime 313) : goal 156 :=
  goodOfCheck 156 8 0x5535317c6542749538668c77649948727e781e905a6c20250d733c407b24498a815b3e2f0146592852267663505e6d1687112b86454f691a2d0f299882104a5d022c224132676f756070896a432796139b0b8497145808129a7f1b5662308d5c6121711c57063407333d540537536e853f1923887a39173b6b2a3a0c924b1f479180184e8f04364d935f2e684c1d0a03830e8b44797d94098e155100 0x4b438e60484d9405131f1b8817033d91097c51286b682c490b5f7b1a428b06987f27078a90715495828c3952552d6d86235065105692978f703f3b53126e5c3c7a87754637409b312e73016f6618140f1e5d7d8d1c7667084f9658802b793281242126932f159a353357993e7811635a692261744e72847e29593a851d890e3841642a19256c02474c446a5e620a83204a0d0445343630160c5b7700 0x5d651a05348464092770975b35888d766a575b207d90830f3a1209228f9a26894e5b35488128476e247c861b3e88515c812d77864031138497891d113643492d1b212f03720f158a4e470838061b352e986d7a66672554571018232065326b40947856045f4e192537503e0b937e5d7e856f69054424496b5b73098b051185378f5d15383c0d3f265e426f25143b52403f24846e44288f716f017a6c hp (by decide +kernel)

private theorem case158 (hp : Nat.Prime 317) : goal 158 :=
  goodOfCheck 158 8 0x2278370906897f1423722b2e160a705d8496151399800711597c6c36477a55508f344208286365616d9b046744771f8a94499a510c33937e2719311a6b0173971c1b0e2f3035835e328d95534f74483e4e688120640f2d6e9c5c69983c868b6f870b217b403f75828e7d2556264171901d8c3d46917924924c5f58295b5a600d57183b12392c051e024d3866626a437617454a9d2a548552884b03103a00 0xa45746b89425e8c536d6726292e7d35542c3f6e98053d40078d57364b88976634843a80289c700e37505f942f8f3e4675836110434c721277497811761f24568e44212085231d327f0852066a7e514d1425040b6c4f812a0c710f7b3039384e2b411b0119139b82587c685563595a9247189309227965313327959d3b4a6f162d5d5c62641c0d918b968a1a8602485b1e693c909a7a8799177303156000 0x6f624a877994686c072b5f2c180c0a2094880156573b8e288e315e32167a732f170a4167562e830e6d6b708388868e041c4b125c5570148874542f467f480c391a2a270a7b4883327c9c78530c21659e320386995d3e7b022c693d654c8009025c98803a733e3e8f400d7a72602333806249709467904d5d930a7d992b902f761c392141777009043e088122925876324e0d8459569711075f1d7d769550 hp (by decide +kernel)

private theorem case165 (hp : Nat.Prime 331) : goal 165 :=
  goodOfCheck 165 8 0x642f9876900ba48c6e490d613646a37022815191974425484a5334092e4277744b659d1f0a80797b2a4d4c35a17519576c633a1c3817606789a0788f9e9f4f1502413973878a233d26306d5f721e7f697e548d330f1a55053b521806a2293e9311455a685085169988105e2b5c863212285b6f0c8343472d148e13370e5958070896247a6a5d03273c7d62719b848256952c6b3f4e9a66401d94011b929c2120317c048b00 0x9e9648786b67688207180f3da29023140b450891a0692b529d015f6c3c60373f173016937f56541b037d217e6a86a1778561581995329c5a74122055416d0e83a4731a996e593a1f383342272675154e538b4b924066107b7a848c9b8d2e97438f2f87630d11465d1c4c7262702998798a5136045ba3882d13397c47341d5c8e225e94060581570c71094f764a6f3e652c2a35443b50289a319f80892425494d021e640a00 0x515f57098811a2439a8839820c585a951a3a7b903d605c8c8c4a181689897b1e46487f5c16697551300d071a4c6e9238421d651e1f4d80442c7f1e02535165892034265547775099778b899409a50e150464941759a5611c6d4b376f21512d0b6133479b3722011e34a2542572a05f09255e942c0f1c57635a60848a2c3b1b16a34d0e65305b158326073f43574d86726c5c402304519105243a16401c4d7a2e74757c4761 hp (by decide +kernel)

private theorem case168 (hp : Nat.Prime 337) : goal 168 :=
  goodOfCheck 168 8 0x3a9642855f095b3504642197837c8c2f774376a0144d449a1ba745953ca20792893ea1066f8a914b6c400c7ba41e7215510b190d8f7a1718829e1f3d30052c0228805e59661029555622255d20491d4657506723711a3962790f166d549958084f363f3ba34e38349368130a9d94539f2b65312d6b2e267888706a63a67401814aa51c338e32759b6011734103247d7e9c127f86840e5c6e905a874c478b522769612a8d98374800 0x8e2b267b438a8594386e3b1720904a039ca68c3a3f88810f732304990a82872f0d14a4139b6f28661518199a7c724f309795212a1d79532e83104c7f332d073e5563369e2c50061fa3655c11a10e6449575f604b390977564742920c80275a010b588d9196a51c7e45866c8b44a751410246a0402422356b983234693705616708315d1a545e9d5b6d7a59258f527570714d78933d161e624e12747d763ca24889846a9f1b682900 0x8b8ea6672c0e07422a26789740a77d6d669e7065a55c0b1da58e206b2b7764075614257c735d5d5b677f895d406a353f9f1e3d975b430542943e8a0d1592038c940d1b76281b2613697b918b8a607104087835401e0d256d5793806b967c12599f9c7666291aa259404062327e60819c5e01440c28a2366f4e0a15504e5c0b409e50297e8e9d5172484a3a6573055e2a4f41645771251830330140946c9a118d57493f128810585e hp (by decide +kernel)

private theorem case173 (hp : Nat.Prime 347) : goal 173 :=
  goodOfCheck 173 8 0x34736f1a1b6271152835a5057d85017e5350023d6b5a0a205743250b2278602c9aa611a003546d1249558d310d484789a32f95aa369c8416947f334c990829767017274eab568a937740656e7a0c833f91748751454a8b9d6682a22d7c324d1e75381f3e8e9e583a3924a898905c194b1361a97968a13b0e8107ac806a8897a72a6404302e5f18216c67422b7b1d1c8c5d0f86411492961037725206268f633c5b5e4423469f69099ba4594f00 0x3268793a422d8ba2037c52378907475577048c70412e167a7465175c400f48821d56667d2f5a1a9f765e533431739da0502060398f646d4c5bab13a66caa618624983006382354622b0ea73b8e270b1c3f0c970246946783879c12599b01694e713d57847f7e08580a932219635d49990d3645444b1478a3ac724f81297b28518d212c6ea46a109243099025954a4d1f1ea8a93e266b75a5183c858a151b35805f9196056f3311a12a889a9e00 0x2e8f8c1da844103d5187a3981f8e650da1701c4d34412868a62c49170e8d5e612f640c7ea41161492d47496c97657089517395a14b799251044c269ba3628e8f074f8b1b8ca98f175d8768193196ad086c6e301f49a6a19a7d7e25a3269f8b6b8082612373abaa0a5b730c1a3b5a8045a724a32794129655866093832f6585a0578739126f3a3e36a88c9b693f20a4526e5fa39e99549cab4d93086a366e0902a3936b12a295961e2651648209 hp (by decide +kernel)

private theorem case174 (hp : Nat.Prime 349) : goal 174 :=
  goodOfCheck 174 8 0x841825323f1c2d78900bab1362705d604e578261637f73850d170f2fac771a389b228c017408ad165610535027888f2c8003436f457d76215c369c755b3a0796395e191d2389a547a83115688794099154516a0a586c6b24052a831f716798a78b9f724d6d927ca1487b9a2699650c79061b309e81697a42116e44204037932e4b8ea97e3ea48d3d5fa09d4fa646345929418649022b1e3ca2aa5a045233148a0e64a34a66122895353b4c975500 0x8791a3142b654e2167280b1546244c3a23738d43414f026e06602f485ea57f2c278b4d0e6880611b96ad539b397d982a784744373ea690777289974b51a07a344958575b38625009400c99a19a9e256c9f7571131e599c85015d83115c82229d4a032d0a1a45662079337b361c31a929261604706d8e3074051f10aa643b922ea77e18541d078142ab56698c763252176aa83c8f6bac9486630fa2083584930d953fa45a5f886f3d55127c198a00 0x57835a0e4f8f146369112d3a07a845658c9082732009255d804a2d7a73ad4e1673a6a490658a8e3e1f9252462973aa7f669078268b4a1a643120ab0b6972a03605035a64516ea02f6d7a9e642b012441212346645b2b10095a3c35222f5e3f39451fa0947309567410526a2da45c8e857e52611e318a647f2136615e9883251f856654554058446c282c681907255c8b22301d92727431ae6f5c54971f380c6c6da13671952fa871ab968c6c9d44 hp (by decide +kernel)

private theorem case176 (hp : Nat.Prime 353) : goal 176 :=
  goodOfCheck 176 8 0x7ca46f993c59ab189ca30a2635a16634af64520802a23396368e1a681f4e322b923a4546311c9d2a404a9f0510694c547d550c88a712816216942eae09a9892267580e1d511e2d206d7e83901b854d3972237f7949845a95a57513937a916328a83f0d8c387377a65b27114f0f6a068f6c9b785f431961822c534429486b865076035765873d8a1715608dad98715e254b3b242f8b701456306e3e74ac0780a09a41013742477b97045caa0b5d9e2100 0x9f742413a905724f7b4857aea69aa210850289a73e0fac2308985876548f52644096254c1b29717c2b31625a653879115d667faf09535c3d492f56144a5f221aad16673f324282946fa12c9e517839263c2103064759aa6e2d187e80369d6b30449261811f865b330a8c8d353b0b0e874e152aab1e8e604b0c97a3a099918b171c7569379088345046a4201d5e700168936a6c8a63953aa828772719557a4583436d4d7d04a5739c124184072e9b0d00 0xa30d015d5c74a62f650fac4216174a152088317394228e962a2123273c199787426e520d0a8c314826748b0eab25494893271f620b178f1475354f3e7565a13b968b3e9714a8329316019e4b185a83b0872a53307b8dab2a451a55606e8b900403322d8440478ea298785e08560d57291b15129816604795607710a493154b41a21d8a1f4822a90359438889ac153e84238052183437375d526c7c3577247a4d53753c3e828229315d5344951b381044 hp (by decide +kernel)

private theorem case179 (hp : Nat.Prime 359) : goal 179 :=
  goodOfCheck 179 8 0x953bac45a76c3f403911877f8613a48999682f500c0532061e949c74b28b61596b79436667b17a644d232e2b03a1542d80608f8522107c279eaa75650d51738481a8981814218ca0a590921a554f413a49197b4e1c33ae937197482a783109356d77447d3e722c9aab0229568d476e625c38699b4aa6361f6f085726b05b464c150e07a3343c0f12963daf5d1b17768a379101a97e9d8e9f5a306a820b20a270ad24285e424b528388045f166325531d0a5800 0x968d36285c12b04a791f71ae3d6aa42f14856b1b7a1d983f4ba270592ab2995b682169801c466c9523a30aa8a67f730b177282a71e4f7c608c915651247897744d5a133a4452ad921840a18e8f778b06439481080f2742351a930138476684040c759f655f8a330d3e62584534af50900e64abac4e292db163aa41223c532e5d9c5519a088834c875748107b370511897e6d153b9a035e2667616f2507326ea52ba97d2c31769e16025439309b9d0986492000 0x1f778475255a104e67595886366c6b1e775f69403b07450a3b7f82715c6d7ba519902219650e80a615504a7d8e145c7574711b3076125811342e45a07c41698c77a41f8e6a0a178c993c8c481f5b9844304c12525a5eabaa5e96b1811263302b64308c65ac948f8a73439b7240a58824ada02857a22e6b131b9e8c7492056a105a31227089971a39916828a27729972b3634301e0c6b0c3e97703c06875b0626466a764a41510c8746aba719a46390199f6db3 hp (by decide +kernel)

private theorem case183 (hp : Nat.Prime 367) : goal 183 :=
  goodOfCheck 183 8 0x461e039c96751a7b796397a65a38221f7fb258b6785c21b46213a5164f5e117277ad738e1217acab9f3e4044335107819023a7099b5d1b5b364a26b02f0268873c8aaf1c249e6a157006a82da4301d143a56b3b169420b544e01600883aa350e0594a931528d840d982504272e6647882a104b59647e459a4393418b20a20ca10fa3346c2b4c5f9d32ae188f6f2c4928760a39556e1986296753653f7a3b3d4d95503771859199b5826d807d6b48578c747c928961a000 0xa30f9f64a5637b742d95908f59546c84ab9c6a353937018e712fb3823f104eacb216553d0411862b9351073b750347772012505a0e870ca6410b05af1aaea29626b1069497136e2a220d330a7062781e491c42ad9e025c309981a17faa43a40865235f1d5289159a5e1731447d280948b6408b3e613c8c1b8d1876196624a9147e58348a2e53697a4a6b2932461f274b7c4d7285a8a03aa7b5687380b0212c919b6f679d92984536574f386025835b886d564cb4795d00 0x4c3297087a46966e7929548c2f58959f25355a950c7cb02885283d79903c89a6ada93d736d9a6a927bb794227a9b885a8086012523900c3d95846668834d8294a2326c533c1ba1ac39171a5496a777b4319949a958497d8f7854803b907372833da2562c6762777ca9468d6d97738c2372a89930697b10359e420a77663ba8383d0b582d6f2c52b42d7770186fa9046c10356b9c2a27250877a24e50882761aa49a42e5b78af2fabb64b80ac483f75729479091d387c17 hp (by decide +kernel)

private theorem case186 (hp : Nat.Prime 373) : goal 186 :=
  goodOfCheck 186 8 0x15b9b4592602633f7e40a71f77861468184fb39d9188b0068d1e84933d6d097cb58ea9574929a03c1373a142282d87830aaa113b0733122e5394013056618b649f201b526a0d622b5b4a5d753ea3ae891a3467967a2f5a2c47748299432aa50f5e464b764d9524ab6b08270e440b21925f9a60a4903948057b8c98718f66b6859c2345a2ac325c519e3541b8b2b15004696c16371d708065ada638a88122794c25af780c55197d8a4e6e1731b77f9754106f36039b1c3a725800 0xb82e0d3b99b7a72d2ca3186b21355288971eaf205b466c368f937931a63905485e3f0b6654809e4aa5453d98a1407b126aa48bac3a9f8a5f1d230cb1139a41651b17ad566e6090023e2408109c28517529aa673c227ab3737c4749596f337163b601967d150a8176322ba811551a577095436158374d5d8e2fb0b26d9d928603441f2607306884340e7e64828c62725c948d4fb51953381c4b78aea02504776914a90f27b9ab918387095a4e74164c899b5085a2422a06b47f00 0x8d64765b899736341ea8725f5c1518812b61279ba939a278272b294b32787e54864eb409549e78385997255310b73927428541753b6ca43304209b67854064947a652c18541aac7364417d9a2b63180e0b0f86387729762e3a6696936486b107ada719ae7035141e4f29ac39b6a907031ca83f3464386757ada0467948568e70674d711719310b63689c8f9344850523464639537eac54ad6759509458a0687c2792949fb404a046af9c72b8b317239f01199b2c1d2e9b81187f hp (by decide +kernel)

private theorem case189 (hp : Nat.Prime 379) : goal 189 :=
  goodOfCheck 189 8 0x593135b04b26a58e282d7b5fb8207599b5569b250954450cba294692b21b8a7e7742841fbbae91320f519c392e5a023097150786b14d18a4a2580e49a3145301b381ad64828f19337c67b9a89d3e360895413a68222a62384a709f5c838b161d52103769500d4087908d5b941a3f5e126166a788b74f783b34ac89474c063d572ba0636caa2413036e717a27656fa18555602c6bb6b4a6a948ab1c0a4304217daf6a171e732f11767298446d9e7f4e935d0596bc0b3c799a23748c8000 0x998a472b04828ac277ca088b91c977a43233825714a26b68580842e3b62107092aa05ad138c0a6c510da1965477b553025f9e424955892d9a60787b010f9d1d74b23206469c15ae03181433632f341139291b5969734b30793a664c2bb14e0c61528fbc833dab2ca77e5c9358470e8740b864812441a2a612209b6b564f6f3e07456a91655a6eba447595bb8d1790b32a3c67a3b431b7a93704681eaf99195d229f5076861a5e8b7f364d165b948257a50821a86d8a3f0b1f358e7d00 0x1ea561afa60926a15f71714d7fb76150af66b5287769ab794741358e46b34e1bb8975b4e62479f8a261aaa7237840a2d69487d2c8f89125968b82fb49732852342057d1ea0ac158e779e7f5b5e7e41a99b7ea9a26f5784a5677e43921d559929bc370b9482b03b84a5a7a65d602b378e9bbd52a4715a4b3d7c2c9f04a55c9732626f2625b555ab06182e1da07f96b3af9e4eb2736a1b55366fbd851780a2558b558588b2a76437356b1ca42c7819af019f2d53192b5b58902f0999832d hp (by decide +kernel)

private theorem case191 (hp : Nat.Prime 383) : goal 191 :=
  goodOfCheck 191 8 0x894b93b974482312b45f7ea87d99198d3f31163065801c8810b78375ad79ba4d2e2834033e4220a7a946149e38b50d2178bcaa0136724a2b6a52760cb241b3815c055340bb85395b98b1130232b83c829550940b609b2cbd2d8f1d17737c4c9d7f68af439f7b1b9c8b58350a29671a6609228a7707ac54a2611e56632570922f977abe4955b0908444085e6d3a5da11524a56cab5a335751182aa3a4474f45960f71376e8c2686a6116b8e0e64273b694ea09a911fae04b68759066f3d6200 0x3c678d7aa0bb71a50791b6808275395c09a2492b8c96b397172d232447300d5a935f57690cb1763e1f6e6cbc400b386514af1a564cbea706187937a46f7fa95eb4b261593da18e4b84a3ba62891d41031b332c15860f5d514faa124301466ab534317e772a055528443a487c85276d210e9f60bd883bb9229520365b99817bae9a0270103278921c8a549c2972adab3f9e66688725529d1119422eb84d8f980a4564a85850b02663ac2f9474b716a61e1390836b534e354a047d089b738b00 0xb20d293d7958253e0f483f1b6bbf083d05400eba883d974c7f0d77679d0b5b42270e0d9e424e2280912a6a603765532c0b5da0aa1b2053bf9fbd9470a8a02fb49a6ab7bf7e4274bfb9821f62b18423953ba2281a784640426d0ab25d1d5c831794991597225fa345871c12aa651e8c2673a4b5af4d660b6e7b1a216a41b73d3c8137a97d18039d5f808f0fa00ca42f4b19146c325e4a7669126b6a0e9537013d6077b60b23714b6fbc7b20af200d1884a94e5a342c14a27e26183f26ba700a hp (by decide +kernel)

private theorem case194 (hp : Nat.Prime 389) : goal 194 :=
  goodOfCheck 194 8 0x1f28345dbdb4808153bc875f753727979357a5614232770db6087f7c43901a4e396c166f046b6665aca11884994baa40b301477d4f58a38fb77eb95a556e2f798a921cbf4648174472450f2c2da49f5494aba2711b2a9d0c308c60bb7010865b6d1e4a8256783f6aa7a61d063ab0c185670a91590383ad5033215c89494c35ae8b739b26a9b1983819023b9c31695eaf29a014c05136158d889a20b225134d9e7b3c3e766412741162680b24637aa896052e3d0e23be52b82b0941ba8e95b5072200 0x532e7e0cbdb86606870a89a903bc91263c5432424b9970933d135958af748b6f983073226b363f28953bb2120471b1804fa48a052a6841814629b76352964c5ebabba7888ea62114825cab1eb51b40796e659e8461a09c5a3418519b9a1d1519ae67b633be4762864e8cb05d8572b90b2d4a8da22344945f457c8f7d787aa5ad07925b1f0f203755a13ab42c43bf49ac356983107576096c31c0b33e25160d014827c160577f6da339977b9f2b2f241c1a64770eaa6a175008a80256119d4d389000 0xa17748874f641637854fb804049d0a36495b058384bc237e072fa4360965702887604e90397393025f2703b194169da357852473378f0caf77ba7ac070bb098cb9584396503e8ba39e7ba670a86e5d6cb40d11bd947152962d5d938d94b8bb6e692b439476419646ae07113f9a622d10230f714267beab1e866e29636b6ba7518e34bc0b9844a1666ab77a25ae56851ba51188a0bfa58c7b9728425031076075ba6a173d406145154d464e93be231a9118a7011a0c1b5f63500c65059109b120ab06 hp (by decide +kernel)

private theorem case198 (hp : Nat.Prime 397) : goal 198 :=
  goodOfCheck 198 8 0x1eb60f1053b70a73297b984cb1757c2bc0973d5e91ad26346f308b01ba766b0d22434fa68435319da5680b2a066147928d48025c9eaf50ae491f70b53b867736ab40657f391c37551671bdbba91d17453cb99c4a831b8a99a272bc2f54899409bf3f809f276c57635882156a147e785a2c2508280ec1058c2387a36e6469a181321a3abec5a03eb46d8e419a2495934d4e526611acb8330ca8a4047a5d38c3c45b5642b2b34b677479519b034488908f207d1207215fc2182e46a760592d856213b09619aa00 0x4126270f50b565427b6b7aa97430c0c48a3e2122b904908eb0318501792d0ba29d2c4b6d474062919e731b3a6ebbb40338673796b117163c954eab6f68184c8807a1715c4663825814b7bc2a1d5787a8b81ebe6c7c8bad4a3d60a75a489c1f3383495e06980a10b229922556095d5f247e69c1341c8fa33536ba20728d94970c7619a4233b84643fb375894381287f86a0ae2f459fac6a0d0855b69abd5261af54394da511158cc578807044020e777d5b59051332c2c351a62e9bbf665312994f2b1a93aa00 0x4997a23b127a3b95721b895c01b5ab62523e5784be5680947c2e0e0c9daf9fc45072a118bd9f9714b2647f6390b90bb408c3664ab10d8a3629c4684f5148b4952b358c51aa2442694c4a16588065515a4c32852f8d439a9d73671eb85c39807f9ec28db297bcc3a609184c746c9f55712ec69c5e776b20a8379f06251c853dbd79991b04908e5a9f4d5d173e6b3b33478133be35971089851c016e500f1f13a71232512c0501b6215d68589701180b70a27683b9be9c03577f127807448536b05e9979bb4f97 hp (by decide +kernel)

private theorem case200 (hp : Nat.Prime 401) : goal 200 :=
  goodOfCheck 200 8 0x54776127c080ab38552319323a0f515e59224cb130887f2e829e426628a099403ca487632048be075d7da7bd35c16592240c05674f57c256781eb62ba3899a26b044b79c3eac4e4b8331bf90a9c474a2976d06936b0bbc433f8460795c3d144d1ab4af76046c641f101b6213708b98127c0873c5c6589fba492547090e6f11864a91b92c2ac7161d948a68b895ae01370d36b2506e338e7e29815a41398f8c1c5f9b0317aaa1347585a6bbb55b53ad71466a02a8a518c32db30a217b9d3b7a1572459669528d2f00 0x4253547a11919ac37da19c711d50453c858d1c660f35b487653a1982c1237b149d1e13a68b7822aa51ae0b842689a95977053b3f7498467c2a3102295a3e8ab2a5481f6e7faf2ec2b1309e570c096c8fc66420795507185b4a3376627316043d94ac9961a45dc56d27b89f6b1b2db7529290bfc71a03b934938168b580474fa24d17068670ad2ca86f836aa70abb2bc038369b2132bc7eb301b010448c432fabc4884e97beb60da3608e40285e67bd12244108695c58495fba4b3796720e4c56a075956325153900 0x6a070a3228731d443ea2ac6b124d1290183d45bb91485a2c9baf7e94873437ab639f412e7daf92ad23c3b5563028b89ac5b7073146799f517bb57e8e8b13a353a977264849278f26a14f237891bb6da703201fa1676d9601a836830c451b9ea9b2c6b5590ca19089c414791ea5086f70b2b78d230a0a05b6074d03b83e176c69957c10b776801b0b6520a02b4730a2c36d8d0412486a888d210abf0620c264872348b8a2734572c2a42274a40fc39071c27b4924bc6842c69bc878b84faf8cb75e5f5e1f568a1507 hp (by decide +kernel)

private theorem case204 (hp : Nat.Prime 409) : goal 204 :=
  goodOfCheck 204 8 0xc7029573aa7b3c7eb78d0987cab8320ec105c518ae5657a72ea4085c12103d4f037797484c867ca6111b5f16212247cb34206a891a076049743a7fad258b37997ab4c40d31909ea1bd26bac6af468a5267b0b31db975158c1c76a555136f718f912aa29b2c6eb5aba05b285424421f58c20c43a8b29c643e5953c3795db67865c940725a2b93a3391735940a0f812fa91e6dbf29853b6b6c884470384d19068e456104b183013f92984b66364a41629f23809a7d9668c882ac302d6384c014be9dbb500b27bc694e515e3300 0x9cbf4b15cb80b989515bbb0e390c83060a8177bec34e658a7957287a7fb7901364c73c58b4a471b2456984631c850b5668198c23a917c94146246b866c2cc2748e7d9833c0a6370f27143e1a91c418a5c68b504daa727693c8496d316e663a34359905167b214c55101d2a95a1024fb06248535cb5b67060527c0309ac042fa7221f94a89d7e2b32595e1e4a2554adc5369244308d20429b01bd87123db31167476a386107828f5f1b9e9f9a5d3b7873a2972eb843a0750d6fafa3ae3fbc885a0840c1b1962dba29abca2600 0x3c3bc29db8962f6e06cca05b06ad9f481d8a359667585d889fb98424294b52c899b41b2f489760ab1ea384191315a4c45912c1c70788ae1042797dbd6940024c592f41a35d19a294aa167c9588cb0d1650c64245aabb6a212f5c5598a7276d1475af5f74ac994fb8790673ca945f3868a789bd8f4b3f472d836ac03186290a2c40c7ab1969214c100fa70daa1a332db8caaa2f1b6136552a08434a7140531640411a8e0e9eacc27b7c4d6f50c5936f9387721dbf1d479e644d17178aab3e0f5b203c9c0f657f586c309d5336 hp (by decide +kernel)

private theorem case209 (hp : Nat.Prime 419) : goal 209 :=
  goodOfCheck 209 8 0x5943af8c3c012764a2c5bd172aae51915f6507220820547e23d0756f14522e108b09a812883a6a4e84612cc07638bf8eb6b55b97bb737c707b964fad4a453f4bc36c2b1c9b425aa421679eca99b1951a867a9f9071940d532d44b79c1fa982a6b22f293d35c9b96037682834471e06c7935013cda55db4bc320e6ba736056278a04826313e491bceac63988d85cc19890a835e0ccb1d4d24694cc65c166602ba6d04037d810fc1557f253bc430808f46cfb39da36e9287187279a157743915aa8aab4056be587711c89ab0c241b8330b00 0xb720495d433c856b086136c72590052aa5a20cc6599c316a0376a09f5a1f708306cec395480f1173ae55715c891dc816507e861e758c0784469d97827b601bc17d22a145cdb01041ac1a8044a83f722c2328b92d9a987f17510aa4b6149b187c99b51c308f56aa38678733bfc94752a769c03e5b359e8ad00b150d29ba79b3c25f96a93a3791944b4f64219377cf8b040e924c6dcc26ab13a368546c6502584d246fb278a68ec46e66ca4e2739b8bd88bb74633b8d4a814219c53412b45ead09b12b577a3d0140afbcbe62532f2e32cb00 0x82d1af998516c2535614279db309c84a0c054279942ccc7c429f31376719b3b82893b5cf54a2c84d6f0abf1dae0407172519a2a88173ba123243a28d5492797064c23d8b4d062309084f843106958ea0a7ad63a745aec292d13f3225282e459299b76b507bc72ec1812617b830c8a45839291eb4ae382bc4515192b22c856f9108808f053c37525a23ce7b9009b280c7b2108627bca23c34590d7c07381825c86bcc2ec1a26213743bc3b9a65c2d77184bc202ba776c7f6ac577b7993d3b1f544e707f3750a89e05c828983e13544f0e47 hp (by decide +kernel)

private theorem case210 (hp : Nat.Prime 421) : goal 210 :=
  goodOfCheck 210 8 0x402e09467fb4314d9711605508ce6833b8bc15b3b198a0567c3b32c80a5c5e4ab5185f692010c47d1b49c0427284ab5daf2f78d162bd3ea93a7b1e0e8973072153c359641751261a92140129991f795437665b2dbe6ba3c6a523802cc99667cf63cd9b7428860b03815094b03f2a35ca5a8388438faebf8b6a9dac0c75191d61a6cbd08db2c257bb6c2b9c0222a29e3641878e901239a706ccb93c7ea127451677476eb66d440470ad304e0d8c488593c1c76f9a7113651c34aa58c50fb7a4764ba82452ba4c9f9591384f3d8205258a7a00 0x9e4f72c47039506275b6207a16ab904c21a75b7d9cc04a0d38c1142eb1ccbe4dbd66a15c2957a3189a103b5179137b4435bb0b4358476f1e85bcc9740a672289093e5d3f4e255a02955f406c23a460056977cd36aab99801839f3112556e94a51d2a1f2f2d497c59aec373801b8e719d52c7afb3a2b47f618f174bbac682910e8c680727ca0c11b2a82430ce332c5ea641d1659b0637b8993c0881426319c2b7cb28a0d07e764864866d348b030f784592ad8497531aa98a54b08d32bf881c3dc8ac159626566bb5cfc5933a042b6a468700 0x40d611d06c618a1c73e2bcec228b635b80b2cc8112e884bc3bdc306d0a14921138014803dd08d335576bfc68f8721c228606004cf4498703543b010ac873fd0a9386c961094a04f2bc2056b20ce264e869a61a7839782a63630270794469fc82f41b9a4ac84439b088b3612165d94c808998e45b10657c8813c0e625ca467cbc12f5a2b96221355a513bf5880095fc0c1ad8e63504133753d4363ab46379534b22c5f2dbaa18d0cc50791bf17294f42be30ac9a0a6d545a6e896d9a24ab5c940103bf4eb2813a4f5ec7a2c323c296446fb9 hp (by decide +kernel)

private theorem case215 (hp : Nat.Prime 431) : goal 215 :=
  goodOfCheck 215 8 0x31cec9b5b6611b11bb45621a351f33d296758a71b7d5c5bad693902a485b689f49414dab81593e555c378b29be7f382c6ba00d64d3bd14cbae0e302d912f5ec3259d924f135316501d70bf7ab282405a9c9e66125f877e4c99a736c1288010c6881e4a6f6d4603ac4b185442bccaa827b0780952aacd9704cf0f850b3a9bd1b3071920a5a434563c269432742e087bc0600a89675d8d21c8658f83177244476306027d05d4228ca615cc43d0a1b82423b9a2a369b1862b6c9884573dc46a7601586e4e73c70c39ad3b7c3fa99a9579af8ec25177b41c00 0xbec132a2c7582b5ed5612d9f69d43f1277c01a97057b478caaa16acebf2629c2d2d302578a2266079e0f6fb3620b687d2f535224252aa5b7859586590a7e1e60c6094dbd949abc3d064130acc4447681215c1d3c89b279a980340d488b08650318c54b133ac38d7315721fa61923b843843ea337ccd146829842aeb987b1161c50af6c9163048f9314b47f6e74b6ba3871cd392c6bb5880cb01b4f0e5a10a8ad7cca51c84cd69c994a9ba720bbab7a674e962827314054c9758e01d0cb556d3b902ea09283cf785d9da4115b4564495636335f70351700 0x417a72c216a74583453a979e8b5ed1cf0d9f7b8c8322921073d22f719cc85aac3bd4ba948168cf76a92c98cf63927e61a50d8bb7b2d79c98271498156b734b3c3a02409d07cf7f3838475a89710a42494c03533b8493c94b9623b919264a799e028916d40c1d6419417194cb334bc97091d0b224047706780d3b2da3705222866d6f6fb5b829737e1152d0bda0d34728d4cd82439b01b58398d175bf6399094630042320d4183f3395cc96cd208e982a3c3b9119be2d3a656da0381609037087605ac9a43b777ed04d0d5a64936bc772b6ccaa522b546a hp (by decide +kernel)

private theorem case216 (hp : Nat.Prime 433) : goal 216 :=
  goodOfCheck 216 8 0x85610fc0a3623b3698b7cc0c3765ab6958077bac168439a53f900329a2512a3e349768bf18ba8c9c27c773c148286d15339bcd74d6325e502c4a6a6c548f5a57d0d12e8b7c6b6f945d010aa813311b14b5ae1c66638e526735bcb1af721a4095c5d4ad41d3194d24bd02999638c9592f82890d87914f3cb85bbb2b103a4c6e1dd5459a9308b026c642a00630cf1204c853a92564b30b5c81d760c38db9204ea4ce7fa1474471561722b2be9e9fcb461fa73d88839d92a6b61e2d0e554b097aca8a798680c421755f114370b47ec277760578aa7dd2234900 0x3fa35776730396974b37a5cd2a186a48ae5077133d0aacd4b42d6f7e5eb23b60ce20870c432e7d527c8675c4c905468c2721c038d3bb354e2b2c23b0a6556dcfb66c7890542263be9a823cb1941766256415d7c224674014360b0493c5191606090811a4ad7b320d9159a99c929dc8b58084ca4483d2d63e10a18f415f9969c798311c9b4781baa06239715a1b9e01ab342956330e4f7479bfb82661d15bc16bcbd07fb7a7a28a4c68951e9f5db9bcaaaf514570022f123a281f5885897a72b330c3a8888b4a0f5cd51d65cc428d1a53c64d0749bd6e8e00 0x2c71c3991a72735bb87357a195766589b0b1525e8b9374325f77be06c793408c835779c82ec389bf052cb009d74e3bbe54ac2087c139a9bea16475556c7dc7640618947aa78f1fabd88f60373cd39d065c08898e0cc784cb5d8ba26a6a6ad3072eca4f696a4eccb7c740d5728543b252aa609a127316d5a85d80933a1e238326131c4a6e527aae5cb4159b1a823c2f46bb6caf4a421201344e926e038f6e71054c46938925b2aaab581e7eb471570752788c7191cf2b12af47cfbca4b05e966f8728beaa9d5bca9170c44aae11cc5a8a98b41c42cc5761b2 hp (by decide +kernel)

private theorem case219 (hp : Nat.Prime 439) : goal 219 :=
  goodOfCheck 219 8 0xb55689b72e4bc07d59cd8b65cc48b9536762b258666b3e77c23d2d329b3b9f97d2aec55710da8cb3a69c800d3cc6cf17040f4d854e92b1ac5a72c125476d2013d32a5424c816bd6a735c95c93fcaa33606270763b6493781a46143834439bb4aa75b982250087114526cd48e2c197829c70ad734ada87bd67c4f31303a5103766f46262312ab0e74110b84d0cebe5e8a7a93c4159dbc90d1415fc3b46082a11cd9352186bf1e2bb02f881fa92896698f0940189e331a70a068ba6475cbaf9491a57f381b9a1d87d8b80ca2057e99458daa015d026e55d54c427900 0xb53a13686304709aba434fac4ed1ce1e8d8f966aadb84840c2a0d4364d94457c21cc12d786da3fb3c8a4331db966a3550a2f657ab21a828c103c23bc2746b1be160d78bb2d901c49a51b442b6f0bb4d04bd8311437a7507f3d83b0190ed362644a016cc35b1f5392a174245a069d71c5932c22cac6cf2087c9813e414c089179a2d2c7b7d90598cb725d7661a6a803d57b85cd9e590c7e800242298ec4c1aebd5e7d18848b396726bf605f32d6c06e34996b2e89589f975777389c3035153b17256d28ab9547739b5652b6a954af1151692a75888a0faa5c070900 0xd2bb509c5ad99a7212cbc82ab9cfc082296e2b5abdb48d51373cb9c9d0925a60af575d834e261c7397a7d97fc4d5151c076a946ba3c5c48f772060c2949bc2b319329218693ab70f94ae272623a5cdd9651b65cc0f37184118963e45082e36577b3a44497cbd41d97f966a6f97362c852bc2c63771d22c50065b62103f5a93a44512b53f7a617a4f15bd80b40695600a64ad7fd01dcd991c39389b5445186bb780493e7d5cb52127745b287a4f2f973d928c9528a3649dc621943aca6f7cc0941666531d23c53c70d2bad0b689180f838e35889054bf876039055c hp (by decide +kernel)

private theorem case221 (hp : Nat.Prime 443) : goal 221 :=
  goodOfCheck 221 8 0x9cca3c16094797508ca871c0a0d9a4497c838e2e601b900699cf1a87ae02d5c24628a19d63d3cd664505612476dbc3b90e72cc5c39b2153e73b35723ad67884a93d069a5927f3f6f8d21841d2b7a4220541289683b3207585179c90db7ce41da04b030d4c8597e65d1c1cbb80f6a334f854494270813a21456035a9e7b6e808b9bc7c5d7c653b11f4ebc4d2faf525e3129dc756477552caa2aa73d1c0c3a5d4c259a480bd6701e8f11105f38bf01a3b68a5b3591d217ac372d7d220a369643ba6c4ba998826dc44081bdb495b52618ab6278869f34bbd8a6746b19be00 0x4baf7dcf065938be79b728749bc37fb6aa72db82785b585a16aebd73d130011353071dad71802d1012a3a7567b50c0a0260d451ad3430599ce2e66bad00961b9dc5c3bc419d61f116a9c9829c635ca94d45d2c8a9ec10a6c92cb18145e977623cc608f830b48b04a04a4abd237955f171c036f9a899fb57549b80cb2c8324e3ea92b627785a264478c574f84d56d54523d1b9dcd3ad7bcb46b1e8e7e1596a542da883fa83125202a086e874d7a51c9244690444cbb690f3cb1a122938d55369141c7c2020e27d9a665678b343370ac81403921d86886c5b37c63bf2f00 0x32d63b84dacf70984696c435679d674e448b2155d78a5d445302956f44684dd86da739c485627dd5c8615b20795dc0415469632f6021c6028e3d6963b890d1ab8bbbc30e98709a911c85ab8444dd19224dab1ec96aab261d47bc4d1da58718d553126d5d628328b6937647c41559d781a4797d670bb0036a439b480b9f16139add1b672359d6a8a48f6f8fd61e67ad3bbad785c84e7723caad90054c506938b727d847be5f55b88d055b9953ae0ec47765319661372e8b9714cc799e733a9325a25a7f0ac122732ad9bc0dc9076bd37ea10bd5164814b194da3a1c7f27 hp (by decide +kernel)

private theorem case224 (hp : Nat.Prime 449) : goal 224 :=
  goodOfCheck 224 8 0xb89b5004aa80769217727079d6c045973d1e3b5438db153f370d076b49900943dfd905ccd24a3c5133143e01cf6f5c0225bb10d8d40fd055a71a13c7a324948b4f0c475ac6caaca82f2aa9b1b4227d6986b6411923dd896d872ebf3a64b75e9c9fb0747a11dcad44afcba5c4c3d5a00e6c40322b56c59e61da9308884e1caea2ce58297e657ba6c1ab6abd4b1d660bba8e8dbe2775032806346e26d1a49652b2303531c299d38416c9a17c78c81b59630a2d2c85128c68624c5d6721205fde775b8a7fd7b5394257b391b948738f83bc984d9553811f7136829d9a18cd604600 0xbf218a7aca67beac1cd372ab3abb44a9b35f03bc769a3733a49b6a74733c58d2854d5510ae5015df828e1b931740947e7761799957db9598a7597543a36036717f690680de053b0fd0420da166d816c2124f4e2aa01e8964878f2c3911070bda1d5c91355a7cd43420d94b7d13d609d5b246886fc456902925525b8330286802228126b11f9c315e186ba8cc0c41b8dd9f630e2754bac3149d01d178c0198d6ec8b5cfb9cd841acbc7083e47b76d3d3f97862e2d6c965d494c45afa28b9224230ace536232a68c04d738c9b6a52b7badaa70c69e512fc165c548bddc4ab0b400 0x4751c139995b9119a99b7bbe0a7153514f8dc8b9217f3266933ea3d60e86480ca453b2a9514373964dd4247ab3bece470a8981464bd50c70ba43d730318a4b38b2692245be0a07d69bb96d72b3300e9f9124078c72da8e35710aaf095c672d07aa30bb61d6db7f860816911343cfafa8368c7021619b1c2904642dc24d256428dcc093a0735662880cbb823da37b4e8ec147b2b05f443b9c64c4a59fc07a5e481c45c37d506f49922a4fb424bf88c0563a375155c00c4981215c44840f9e74322b397d4a509d9385d0d90d18306f935cbd14d1259110a0865314a837328a5bb4 hp (by decide +kernel)

private theorem case228 (hp : Nat.Prime 457) : goal 228 :=
  goodOfCheck 228 8 0x349ce1a02b7226a813e36f551db3170684b973274c23252fc312751fd61ed94d39daae9a8190a47bd5c1671574b24745c7de5c863daf41777a8937615ed30cb77fbf8b59362c54cb8229447dd0cf083bb038712dd80fc9dc58510742b4852a95d25aa3014bbc04938e88dd7080525b19989e281a6a9f8f1405b1ca43b84ec016353c1c24cd99c520c2835056c46965a6600a2e7ca2abadb602be6dce6330d40d4694966eb5490b22bd9b4831c6625dcca96c1b9d92796be0a7e2baa54fc8d1977664100eaa573ebb4a3f781153033387a18c6640df213aac328d18dbd77e5f09688a9100 0xda2ae12c0fb2798c08c2c58f07c7bb45a683259796485f349c698d26b3375d57cb5bba65a24a3b7e1c29d267a44c3f87d6b66a93aec14d0c4e1f33dc2b5428bd814f13e06e7230e23ac05e73244184427c2f01be6d7b0a12a102aa7a14b086d35a9bbf77a3069850bcab2e19ac23c9b7d1de9178d94049322d6f5603b91155224736a85305a735b17582a08b1e58d89d17768a592766c4cf7f1b3e39b543b4996888ad101a1daf62940dc392a99f63e3150b3846cc51909edf859a71d0ddcd60ce3c0e5cc8c6d76131707409d564b86cdbca18218e2044a53d52049589d46b7d164b8000 0xd76b0767610495d141e0db0e1740c72646be80e3c450aa69600a78d20aa5161342530f759f86b991b643d8ca0119ac87233181b8853434c71971bda340b12fb331584b47df83dcae6d3578b9ce8411b43fa957870804650cdfdc9f1d2fb5bc275fd16b1992b2767189213da24951ba23b7c7a73fb39c5ab769485757d9c423952d184d1673d48edf8bb17c7eb3a06dae756ece7f3ed89e49d32f9a015e88219ac4ac0a865a366e858968012ee26483bdb50d75b52eb913af9c8e6285199573629fd1a422a09f3c6ea184094d1a0a5d6a5ace6c329d03333789962940a566740e35c1db65 hp (by decide +kernel)

private theorem case230 (hp : Nat.Prime 461) : goal 230 :=
  goodOfCheck 230 8 0x1db8659b980545b6407a695ae58a683b4d07dc20bf1f25127170e3bdb78da97c74505f6c034b57b9d19f0bbb4e5bb0c43fab63016ad24190c68e2f95c5a521bc42ae31a47d7e5eb460a84ad873025dc25c91194655ba6424a60ccbd58fc3e2b18c32383d2383857b9687be6118ca790e4fdaa39a1c9e6fdbb384c11b2a1711442d54a2763a47c84c6b06afc9d0358116488b285677ddd7511e93de27e0103ed4080f97826d130db50a99e433627515367fc79d092c6766b21ad35804ce2e4943aacc786e80ad39acd6d926a02934a78859dfa13c2b1422379ccf92cd5389e130728652c09400 0xd93bcb870749144b50d36e741c9a4f1d8a462cb0bd590c290a248b785a5f34ada9b688966b02d17bcaa6ba90bee4c9de3e9e6d2e86b75ba4201eb425c79c178da8a27363131abc70330de2723ce1437daa014c0b94ae89acc88554d808167c047f6c8042572135a0a1c67edc7723516238c59905cdcc6f2241c25db1dbd7302fe38fb3397a9dc39f9795b8da152bbf52916409034ec475b9d55ec09b27556092df6626a5afddb5478212d6611f830e3658183a84a306ab286531116919534a1bcf8e810fa7d2d04de5716a2d93796856371040ce674844763f8cbb3d3245d45ce02ac198b200 0xa954252b9861338437b1c2b0cf610adb45be5be0dbc94b3451dd0238b608300bc0bd5e90d74f5b78b57f8275dda095660c0cb5839f96dee60a9cbe8b0d761449175f38418463b6d7384166be82d7ac73c5b813604ec687745fb26c139ab74b20cacf9568dd9378b7b242ab6e669a6fd169707b28cdc71051795da2883da4e50d8e6d7b3d3c6ae23a9dd6317d7299e3ab3fae86220e5e73050b1bb0a9c79b293bc9d39e10a0079d50239dda216a57543f82ba5249d549926f253b336eb1b990725fa076dc3ea9ae3929106d0c09c53e0614dbd532c4ce124a2e743685d1d43571e21378905f36 hp (by decide +kernel)

private theorem case231 (hp : Nat.Prime 463) : goal 231 :=
  goodOfCheck 231 8 0xa080b50547bb8e6610981e940ab412bc1f6077e2e3df3d16836e741728cfbaa42615c343713c5c2e31447587557f9b933a565923d8dcac5b9ed51bb9d6a197a68979a5d7015027c134b633c5072f0441dacc9d96222a99354e53b2de5e495191ab462c364f63420c614c39138a8821a9404ab7924868ce32aee16be082e4248c9525b0b3857ca88f0f2d0b1109640eb87adbcac4187d5a0de61c819f1d9c8d7b52bd6730901a843b0602a2c23eaae558cdd27e38d1c02062c90819b16dddd05d65ad6ccb8b3fc7a786d4735fbf57a32bbec67029c8afd354694b789a14766a37454d036fd97200 0x4e3869d2d36d6bd18b29b1559602b2a3aaad1d10353228c970369523542e1220159b53c43b9f311a1645d7e1c8ab57749de4d9638c2b64116e25b0863977601fa7a4c7183ca9e64bae9449b80b90dda89366dbb77387425fe04867227aa679bb1e6240ce6a4ce5b93451614756a50cd409bccc1c01c21403cd2a246c080e7144df2659812f7ed51b8a27c0af50b43719b5ba0f8d4688a1828e057d0d758972e28506bdc3809776213ad0c13fb67c3307838f9e9c6fbe4399bf5d84179113caa0c66568b3927830d6dc4a4dac412c52cbcfc50a7bd85bde5e584f7f5cda5a2d9a3ee398043da200 0x447ec5667c5f3f9a4096df394686516cc0ae0c10cd1490e4a2ac4d22a2c73085adca03910a4569c482ae9ab36a3fd723d74ca22b862526cea5e6ab86547ae7735fde13c34c09292d0fdea790752bd3aa8b5468dbc472e2299691a3bf5665a20a20c9bb29812fd6492f39b2d538d7bf5f5f7e27724abe3883e61c5d1b8ecfc10398d07d68513d25bd14559158e605d9151fa54fc93cd1d3c05ce2733f7e3e9ba67a4b2f91a647e574a704ae4f2ba01155409fa0a0e060d854d16f4fdd3ba250dcc66f3d26384bc7ae585c52ab4a4e5cdc471e020519bcc174c1d990bdc229a1cbd9a0b3785b04e7 hp (by decide +kernel)

private theorem case233 (hp : Nat.Prime 467) : goal 233 :=
  goodOfCheck 233 8 0x830c4b41c8668a0454961b901cc61ab84ce0c72d8750aad69c3be16f3127720799887c1d6e353e6bc48f8cae51a90ab05a4a18d31e339fe5775c6c061fd20dbf800861845f3c2b56a7cb92ad9ddde8b3c58914175358b19424404f138203d9b24952cdda5bd56da1645742d49e43c22c680ba4254e8e629bb4107b3fc9703012bd7ee4a278465e7f115998d7e7dbd15d673d0e6532b9b57945229ac348ac473aca7439c1056020737ae3df3791233469630fa6dec06a4d297d76babbbed0012fa01671dc8b36b7cc9528b6a526cebc8d4481e209152ea8d8932a38759702a385192155e6cf86afab00 0x9a5c05b1663f16ced73e359b255b858a115dd1837db5ab5a2b041b86219f486ce4d6db98c04d7a4534a92c681a2d2e53d9221e5270998992b902bd9d4b01d2bb12a0361d760a658128b27c9cd0714ec85e0cdf2091109e3cddbf7319be24e297c7d40309a5e88c17a8616730c66e405164b02f0d4741ca266bcdc482aec133397858e355803872a643a46259af84b85f937fa106e09487bcd38e7432d8e6b7884c4a6350187b7ee58f6dc257a3cf49460e3d23c33ab354cc6a2913d579a20f311fcb1c75903b4f0742acb4c5dcdeda08b6952714968d69606f3756aae777ba15a7c9ad44e18b0b2a00 0x75927bbdc861a4790fa601ba9c70635a26339f2b50e38faccb4b3f5aa4dee16f1d5d53451a0fab9cd397bbbb136a23549cd43fe5c914b611422adc1957907a3d4b86ddad0309e6be23983c2c727a4a85d33ad4666831165ee999654e34e41306546e4131a4c44cd289c71de5c2cb33cf50de779b9b39e577dfa65916c9246f857115626fdb0537b93d6f7318670894e20d3bab848f8942c4cf135da4ae3655694c833b38466895aa92af2545daad2609dcc1cf65d4b62715b1a49f805d159ec069378572e02aab6f115ec752435630583f2d11db1f2a0b454ce651c04a5a291d602e6e1a0855114ae2 hp (by decide +kernel)

private theorem case239 (hp : Nat.Prime 479) : goal 239 :=
  goodOfCheck 239 8 0xe3701d578cdb6c66486b8209042a4b5a3016ad9c51e1a7d9b0d207174d9fd0557a87d1108546909367c9a9893476c144e7c8988653e222c3496adcb1bc205c3d7f75998e248f62bf01c7394ee426ed0219ba3e7c6477e9ccc60beca3df8a298b28b84061b93fdd415d2d7d5fa2501b159447922c3706ead7a6be0391abda60d8cbe8311a881e124a0ec5b2219bd49a9d1f4ccfe673e527a5145696b652953a54cab44372ac6e4223b35baf748125ce0d2e5e80630a13bba82bde593518cdee68388d6db7aaae9ebd6f83c433b57e4f7bd6a40c05eb450879a165713bc0c2321158d32fe00fd5971c3c698436a07800 0x30a0941a78986dbe5b59a2eeb9d90b923588b4e971d76f771e09610dd5ccd05c4031976e4ec5bda5966524b711c012a77527b2389d8a8d2b53224d4664b3d64429dc4a722ac437d876571d93821602d1285fdb6260acbc0854517ec77c73c8a9ab2dea8f91c36acdbbca0425e4423cae21849b1fce170199c1ad435a4b14ed26492ce8e5b5052fc6e7159a3ba88b70833d86b045df340eeb55cf4fba52da8120a3d25de067b6e67dc919bf4c48878c899caf061350a42e7a0333c223106cde0c3e857b36e1908e58a141aa47b863b15e69ec07806b9e32d3dd7f5639680fcb0a663f1c953ae318d4791be2749fa600 0xa608a146e1e9ed8428d705ad7a99675e18aeee48be57b5792b37bd32e0d6e464c1996c2c1b6d2ccbded81d93b6c741c99ad490e831e0cb215f5d70d6d3b04932aa8b8a319be8ac580e9a56a434448b3c2e4c12e0232177a707d55b34426d961f5759aeca33453a237b8860d7b0529c76b508ed10b432d991c7294a29d2867c29aac124a960ebdf39a96419bc642c9756a3a0ad14bdb8412f3bc63946c1b268ae0adfcbe06f5511c6d5ab2bd3e43f105fb44545b26325d403b55a84ec2e34b83c01da235a33eb7e517b73655d6e05a93bac3f51075b6f3774dc4cc913debca539bd260ba2bbb4b87ad47ba4ce466bee hp (by decide +kernel)

private theorem case243 (hp : Nat.Prime 487) : goal 243 :=
  goodOfCheck 243 8 0xd3075b8fe09e72404434ad53804316cbc4989d2451dbc7b0c111ac3da1542ce87033a757810546ce323bde0d8a687104380978478d3e306c55b102c2ef62da31a5bed16785662ad5999739502bd2e17d61c91a37b3afec065ad6e29193d9264c6486ccba130ff25d41793a454890e79fa3c0b97565777fae947b27821bf0b41df1bcdd6a8420cd6008d74a9c92c8d4e4b57a1e226d218b2e10bb738c9b87dc59d003df1549b2834bebede519173c355e3f564d0e1f120a6be6b70b2329a0e901749a287cb8d80c36a8b65869aa964ea4428ec6aba2252fc5c3885f2d766352ee4fbd6fcacfbf141ce35ca995a6ea186e7e8900 0x8c7275b613499c4a0534d3843a48630a98a4ee50c87054ddb4952d6999ab64f2a5b0520ecb6c90e30fa165dc201be21ab7da810db11171598f802e392962749e4db9db9d7be8d81f26082ad006b223821ed63583ede0675631aae1a925077a96669785ef21be575cc601195591ae6e4c77cee67c02a32f796189c07d167f3258ecc4d210035ebb3b6f27c5afad7e9215b5a26b18438b09f09a5328cf41bad5e714dea7122440934b684e86bfcc87eae5228aeb42bdd745c988a8c29f2b44e9d1cab3bc1c5b17d4a6ac363078941ddf375f5d6d3e60730b76a0470446e44f0c8e3dd95a8d3fc72c383cc16af19bcdc351b83300 0xdda06d350b22db9fbfbfb96eaa5da1c67551bcc8c434951348794e0bb6ae9b789a67468cc4336608b71b214c82605828e5857d3e3498b21b4021dc1741cb72a672f3653d7db20263ce707176506bee7988369f44482c9a95038af321b9a2e7f28a74e7a10aa01980ce9aeb18178597aba38dea1fb084a23b65e28961e261b771c76e9526576b0ae4ec141635d19e7c7fc138a190d77ec78dc51cb6469e6f7817e20fbaccdd425308e82bdf4c21c5df80b08b392a3252d41fb3168b72c0eeb754df7c92ae646ab3835ddf3df29e81637ba3be1c73bf6fe37edd490a579184470f5aef3b1ef2276f92d8a4644bbc13b7470dec28 hp (by decide +kernel)

private theorem case245 (hp : Nat.Prime 491) : goal 245 :=
  goodOfCheck 245 8 0x26c03a604c3ee21123d5eda98dc6c72a29aec81cad7ec48c189b932d70cf390555ef063076680cec72bac2cc528e921e90364a44dbd67a4894b9ac340ad21b53f2b0745787d959a6a4bdbc09f04b7388e3b242da04a23dd125f38bf18315b1b333de121354ddc19d6222e84dbbb75637e166786a03e46938a5840b197b6fcb95a7671fb42165dfaa790835407d9c1d0e915aa327179ad8772007e52fa15e4e6ec34782e04985991696be7fc9891a24ab2b7110dcd443515ba06b143c9846b602af9fbf31e9b59eee2e453f5863ced781e6803250cd3b5d280fd36db8865c01a8cae70d6c8f4feb97f48a7cc55fea64412c6175d000 0xc9bb499a8d32deacd0e07308a13245a7fa4ee84516e938f41c0a1af5e26bfeb401bb79d01d72720c9761449e2e6e709de54ca8ef3324babaa88cbbb1987362f7195a396b334e3e0ba456de91574ad7cac629f583c332e8d67db5f4e380d4c75bcdac664c410c7e8dd9a0b48a5b0184f7b985225234adf680a78be6c825dd002b2a6cc43d877551a113b817ecf73836f06288c03f108571e173d63ae29b186d490b5c83e210f5689f0a7c250bd53372bc13fa205692aef9e391ff2d67d85c36ab9942231d1592cd90444e5e41d61f49c46ec8b705c72c566e1b64779dc604d973a9192ed421c6512ce7ab8a96b5bd2d5a080351600 0x72ca8c919c44da6990da70d922c4218db0f24a6350abf81625dcb94070df2e04d8411d926454829446996b4a5d29ab36a4be97f552af5caee4c7e06224585ceec9ac4937f8e26bc25aaa011f0f462b64a3534d25aa6372c803c576246f4dc8be43866496c70ca5cc945245b43efda9ca08e689cf57b8b1e5cee9cd580a716c425543325b5280e93ae921f55c80f4aeac361d12af446bb60b66d6c37704fd9f4c81f27af9435dc4e1b67ccee6d2b9e780c4891343a3a1e74463f87e8a73d8b4e6f5a74a8e836aa12164d1bf370ddc3aa2c5162c82abd875d41e94dcb23316d181950428969781cd4627fe1071888f41728c2480ace hp (by decide +kernel)

private theorem case249 (hp : Nat.Prime 499) : goal 249 :=
  goodOfCheck 249 8 0x6b89a11d7c802179f307c8c41bbe18d0ee24b2b4bdf7bacfdfb39f4ceb04b7a9d15f2cd2cb9af1a4466491080926230fe86894bc0ca8a0a67f715367c00a3c93b87e5a725c0b25447a3ee9708ab62f691faaabf4d99842491c8f9bd79ca3da134b55bbea7b419ee1c53abfa705ed57d635ce775b4fc3741e30e7ef03128ed392c1271af09dde14012b31ac40178543209958513d7361e5605633c7624e166539f55d366e976cd50ee3f850486f028bca10c6d83837e082dcf688662a90ad75dde61122e2ae764a833b968778cdc2a20d3f6a635eb529e47d54a534c95232154d2eecf219af842d6d95064559b9dbb18d2847cc818cd4b08600 0x4fe34058a5f016d2757ee88b17dc95aec87f38622250359143e07339410b9aa4469d8952037ad5d8e9e1872c06d4491dee5e4790ed832b78bc8eebe4c596e20cb8daab24e5dfe60a0214343b6ea6a7d9c38dc11fd19b2af6c2de92749c9ed368a3542f10c6b979ce3c9f7b09044aacf73f2e016b13314205f3c0b721f494b0f12d86333a8264b5bfad4c551153f827a9c7bd3e5acf265d6361d72557b485b60d678a609720be1c664e845c19dd9832a14d07d00eb16aa2936d28af65ba308f59454456881e5f1b6f80aa1812d6703d230877cbb2e7ca36f269a881f5a0ec7615ea6c5b1a72997c3748c95129c4b3bbcccdef0f8cdb7d4b7100 0xd2b6cf08afab4c9490308fe4748ad7b9a7a638e65ed74cb016779fc39c87783892a7f9f45690ae7275bdd523cdd468bd7aa8d01592f7383357982936613555031597661ded5284303d0a782da1838689e39f35d74281a0bf80892d31bc3c652eec4a012738ade96803afdca18e9a4331f6ad4bc3329b50c8595c9410ea031a42925b4585394aba051507bb7c38042a7ba221b58296554022f2a2e3ce2bcd94a1830af91487dbdc2c285ec18d380b38e8c4f1dea1ccc68d542bbf2a99d3c91901b6b795f37a4239d4557c298938ecd78ba906f8ac1ca4e4f6ea0e5cddb37706a9cbdf6d8d08144f79f4cc80af39d9e7deb5eff28c47c3b3dd4b hp (by decide +kernel)

private theorem case251 (hp : Nat.Prime 503) : goal 251 :=
  goodOfCheck 251 8 0x5d344e69bd1abe33f5812c5feeddccc838a018992f68c716f8ce4b317426c00d41d73a179c964f97aaac5940b8659a1c641e717021db13e806cfa7245ea387286e5a908647d39814098035b1c42d524d88d2d0ec4a15b7089422e1f45b79eba2c9da0bc63f43af726a0e54e5827501e23e7eada4e356d61019b02767328a91def292c555bc1d897db54c936f8e232a63394448cb3dbaca2eb67836abd485778f9f118cc283a9b41bc3123b49256007f7957f0cd8532bdf6cf673b2b3f19de746610fbbea0205f3e0e6edf0036d3c8b30cd37fa57d166c1f929621fbfa545aea19bef047ad54276e9e47b208da86b5884b99ea60a7c51dc50d95c00 0x2823e24b42f29f347a3e3019ee31a79c3713c33c328f12868ba033447bed04c5990247d984165eb5a926a8c1e12aec67649aebe49778ae525724dc1ff4f67638650acea46272543f40af81941c88d15fd2550ec0081e87bd9b1be95a093dd61acce7b4d3d54aa270797cb85b6e0f582c7d74aabcb75d0b568ef1b14989730611179d615c148dde4193c8c76fba2e430d92f7e57f25cdca6b213a4defbefa019eb9d00c2785779046ac0503d4f8ab71e0a64f68b63b1d699515dacf968a662d50d86aea2960b0f9f37edf2be663adf0456c22bb80dd4ebf6da1c61020c975cb53f582e8d7e3a5b3c45159833991db489807b2a34cc235182f368c00 0x7c88f06fde5c30d8b48eb18b74aab2eceae17e0a4a37961bb876a0ca89e5b5313a4adbf9173e276723d10fb733178cde6aa8d7eec8f78732ef2d8d6ebd4207ee2466debb116f93280b5ac10710824d9ff1a69f818fa8d4bfc596eea6893132f7a77425e099c9133eb242f36a115f190f29aee3a42bad0601920da1b092f08fc572e38707cf213b725a9ab387158a598c4a309664571222141da4fa4399caa05b2816ef155413f169f2795de803a9c9f790267a3e39bdd17f2a19e9be4da8c94c38562221637bc4b5a1065fd37dd98e175b12f4a02c1054849d7c87d4210627c856c2bf8ef7db0c4e25278b777d8d161a519e6b80e7d9f94c3e78cf hp (by decide +kernel)

private theorem case254 (hp : Nat.Prime 509) : goal 254 :=
  goodOfCheck 254 8 0x251d5c530411a75bad597ccd3622c8886abd78fabaa66549289c8073c566af237ad2d78a1ac4bb0eae07a317775f08f1843eee126b42ea2fe66e094664ec9e600d198571a21b86c158c906cc72ddd8fc3083b0da02e243960a55e06dfb81e58ff6b57f57034b975a444d2a3d8baa1c321fce0c8ca53cfd7d3f69e8e13af2522090e947352cc3b9db91454acaeb4c9379a9b861386c63e787dcd92b41b4f410a17b15bf298d213bf316143162394f13c656345ecf74897595829f40be2768c2d5d6f8a0f067ef9a33cbd41ee4b1985dd08e997e50f7d351f94ee3702ea80b26b6ac18df6f76ab24059d920f01b2a4942dd1edf537debc489bc7c054b3b700 0x87aea1ea263c299d0b605680ce3a38cb0cc071c77c8367c59f3224a882a31b09b06576aa64afdb3d3e3428dc0d2e4a8cf2b23572b4ef054ee1d8783fb6045b42ec08d7e9776c011e9c61021131abdfd5f51d18906d21f7e88910d3b95e3b44bf15e406372c3097a6460f6f14757d9e2d598a91da48ee66b7bbcdac45a0e39b2b86f35ddd6eebd1194749e2b1ba231ac4a269c9ed844039e0e7c168526bbed04b2ffbf696f4b59a4da403fa7f272a502594709873e6077bc27495a7c8624385cc92885781516a0af17a4c368e53adc6220e7963935ae5411ffd17def0587e8d33fc8fb8d9bc1cd2555c544fcaf85f13d6bd8b20a5c3cfd4b316f999a91200 0x3b674b9e5864618bd86389954cb80f5bfcd5a62055091e8bab8c012568848df6b713b639c3d4de9c0a49b093886d4c6a198de2bd4e045c27e6698abec1b1d53fea761a97ecf7f76f372f6be00e4bb3c1581af950ab7a56e6533e5c582d7d487e2859242a96761c1172dc14125c7b27afa9c590448a125725a09b152c0c082029cef77057445945933d5a80f177a94872035084ea93f7c2b7efc784706b0c059a3055d3677db1214435324e452c7f37a44f25e74829704674f33e8ead35903276e3848ac07bdabf95545391dc7d2f6901c88999215d14461685ee5359968e2057091146446576e528f279a7174e3bc2a85f7d5e70f995a4ddf650507762b5 hp (by decide +kernel)

private theorem case260 (hp : Nat.Prime 521) : goal 260 :=
  goodOfCheck 260 9 0x1517d5c827e2718c404691dc6e87aa382ec201168b0b768b40c8a431ac8390276acdde265012572892eaf57c9961a55b2c702ab47e2f669b18ab82a8e852075e048704c74b3202734bb282818140b924314d820b81967a79680f6212ccea22a0c9f08f648b4ead710361d6a91c9ec9a43282e990846b0294e450eafc16ea41c0dc8fa782184aee2208c2293073b0781b2f368ed003c148da4678869a87c6f21d504830251ce37373ec6a7e34804fe9001bc84879250d93adb3b9947cbb311ac3e1633354202c21035b8c01a348e0857c9442a4e06089e84f7e9d008ff2ca4554dd3d3cdbeb14581918211eb4d46ac2995dc27d159a19c611dad5ece57f260e46a4b398b6e253285c0097babd029a558c0e22709b04acb665ac13e8019a214a8a209bc3c00 0x493a18a802008c86ff3724096ad0b895ee451d198f68f72a31ce8652a518ef83887848917c8705a191c9dc785130209b2a65426cac7919139deee5b8a5a6c605b09569d6c3f5a2b36dbd01c504b375bccb2e279c2d0780304cb5733a8700a0b405ac30098f548754c86c0aec18ac034e304ad8c2fe5d851b8226187db472442f47c68563d9f6351b811c0063b238989c49c002a08349b05878510ecc87f2fa05524262084224d011bcfad22d080d62a5895cbced7596c50738120dbeb90ebc87ef1170359eaf179f8949f2212142c85918dc4747d1f1308b5014c06fc6a974668513b3946c938188da4f03ab978126a2f9545415c0d9abf083911a654511868a72c8052ee9421e970c07a96092c107b2912555a21ca4474aa6830ba660d9ae4133bccd400 0x6c09840752092d3a103a14d3c782ebb89a041ab587cf675b3d0edf252e4feed11349d84d3a2a5923c372a8542d022f4386469820acc92a06474286c05566595b36de8c52e2b8125f3d1b0722f3ab28d4d51bac07e9310bed2cbc4d218a4563b824f2b76f37d64e40e2b594fb562913c896b9d5c6f327b48c81e202c9a4bf2dbe5ec677d210089c1b2317270162f06c1207308ba016f2c0e62d2a161621b30059aa8a0c8c9bc86601e5aa2e76bd59c5d742600e78021217ee917065645e542d95070793a84027470704c2781045243b110a898bf498396f0361c09e8323d9308cfb431c590cf7d19d50c5421cc086822224b2523f9715afe7504dbec747b9c9c5633270c0d51004de2a40326590676aa0cf6be0f831acad24a7d26c6412adecba12964c22e hp (by decide +kernel)

private theorem case261 (hp : Nat.Prime 523) : goal 261 :=
  goodOfCheck 261 9 0x1e31aa062b861a1d2c8829834b02a820849ea40626c7a145281cac856c16d12ea4e335a469469fd54d34d315e2a9702ad723c769a0ee245e33c98416abe5d87201bd48ae85d32c24ef5b2f8d891099a9dc17509812034033443ac43b27c38c23e3f606f81c86816615eb8c7c510230198df38165cc44049b53ab237a39323a478b092a060bea024b749004c9878150ca0840211625f0b06450eb2b9acf0c63db281cbb0a89d24556b289185a53808468a0db91b2225628ceaf2798a5b481332b876d47b2099c5c0f939269e0c25c207d56a545a7432148bc4d2eb7060fc5aadd5e48009cdbc867f11dae42102c06d00310fdee7e8110c5eff45acdb6671703cdce77a0e18e5072bed4cc970b884a373ca0dba4a1a9e8567119ad08c11190299005682517e00 0xf7568ad1a30140dd5c400d2399cac1695d941f2f981ba87622f5aecd3e3a116c8102743666530582edb500e4224212974caeb1a9bd9e58703956c0369155cca1631d830050e9e1bcb47fac11ea200b094ed33a31db3001f30c7e0a1326102321e96896636d385b90235865def4311b976905914132e77937d2a88273f49402289c580b949a59c66d139a1d2fc7f0e1d88209158b883710b098af3b83826796aaccc2481d330189f4b88534c13d2f9c8d61216d0a47818bd50ba401148654751b13cf93dbb4e0867d919481c7a94888d146041223c1b025929c150d1a08a17295e2d82ca51561e0a0c41eb80581e02411488c929206be0bc7d392242ad434991ec3329c116ab133aa8fc4f5e1fce6f05fb14104d111d5f4f3548193684772dc08a3659a87600 0x7f5128c8a2b2c18ca4985f8aca6c3433d8d8d823abd20c23a2e4b41c0d3e07e525e2e5a289493e013031197cfc1e040e0484a7e0ad70871ab7d708c09920fa63829b4fe9b8033cd2342a11442a82633df86f56af5ba900cad8110362261d02664a5cc62e1399500dd1ca657cf26282da0ff0ab6d22510682516ac4020824b4133995edb729017e5d2238d6e5b4d0314a3e7a019e8c20c93566cc5512922b419011021d3386036fc7c8e54e456727cd4170a035dc990d249369d5e9fc6e9e3c2fddebb1419d444f371e56e600e0bc2afd4eb350d033a220e255262b11ac84088578e373279dd021f9f13438112a0101b05a583c8232934567c543bd12187e2f07ed3149a0627b362ecb09f170803206563e580a263811364f7e98ce04b01109cac44e1c9ea46 hp (by decide +kernel)

private theorem case270 (hp : Nat.Prime 541) : goal 270 :=
  goodOfCheck 270 9 0x3436362753864350edec553db19d87e5db1cced76a07cd0e4410f4ca883d130eed91d369690c4004426a52128080536aab4601d2f099a6f319284361e6e22dfe9f2f88432ce5210c08036faa154b615b95e2174b89d98e83e33c6a9b669757a6630a44b82a79374c4961faf0da900581d32f92d85502450e408e4702d3bc0d011442c188364a8c4ae217b2d0c295d0809b036b36ddc9e34bf4c07506a3d88982a091724a75a3010163b37960952bb614ce3029ae1b0527921943c7f3d1c22251125f878703ecf27d7c111ea235fc10a28d7805214471f1199001290d1f5061612d64092823a12ea83a1dce025f251cc5676aa5d2f7579c43063189bd63003fc206e9a19b410a105c1605a39602dd5c8a0796470d1619b926ab07309a4a720ab16a9227304e60a59b150812171d11200 0xdaec4d144822a1f920d85646289382c6a99d0c612f125505b1a414b2666e2cd8a534f2246f013d9006ac01e8e58cf838250ca5f659d964d7453b9e0727e22dc6fb6e84430265f34176c1491a52e4d7f4080c810b848141f2b8ed72ae7fa3cfa230f3201aed039145a7519875c40e0a3246cca081c5d0cf4b18db4e66a22215095e0a1528061ac0e83a0a8316cac41108a87a6b07002f41f2444a054c3dd4aeb15c00b8bf81bccba60789dd080204a8464a0170595b0b3741d0ef97eae1eb08182c56e8569b7d74b553a7c3422398e2087f7212caa433582d1af2231f0c46a28139485a6739c1ee55793dec68833bc401914c317a4a13b6c5ee14980c424763ad1209b613792a7e2c191a48e7d361c0a36cc35a231621e14c5274811d4240d84d069955820887955274decd660f09800 0x1d2593c9fa0e9774b04fa515c1486af2592001cbf1530c62514f06cfc7d1d1c102064d430dae45826a165a7ca54526b84bc5030d3b175e6ce183e51b081faec96a95e1601af24c305970286a101c3a82a44987a8720a1abe06a28de2f5f22d6e6d4992160965b111f49024a5d480608b01822714861ba43563d19815692ec224277a68666609b90b4476488430a2523c4b6de66354aecb3c871ab055c15402e75da1c06d172029c5031d3015b051bb3dea4b4a101d8fc2c0d0b6fe2db29225f3bb29f62522a3c2e404d0a8ba49422385cca190a84ed4780ec82693b1f94e4746204dcd24bae884405c931a273188d9622b48bd9f4085206cdc2584b76160f40951867a40269c2e669a71a87526b2174954f805963225889122829960786c0735c88dd19a2ccc3158a3cf2a1040d856b0 hp (by decide +kernel)

private theorem case273 (hp : Nat.Prime 547) : goal 273 :=
  goodOfCheck 273 9 0xed711b0dc7e774143c24620aca81f04069fe2f1d2b5f828101897a378321cb0504fc2c6d027b8cd50b269b594096390f584b41e1b58c7764935448f54a1196bf6932a1c5a60024c22e7a2d8b70c4342076920c164a6143d89a206755809f42d4a1742c2237bad365c732207cb50e3155e2c40361e4711392574706e99948e320a7496ce50ba4aa342f39cd69044a99c2b90c9d21e0121980a50966b6c0c636612176052395982fe1815cc900068281e0b14a0c0842189442265763d426d5263a0d0d177842028d72bede67651ac5a0935f0a81c798205d18ea22be5e2383535c9e990da9dc8f06a1e104985e05566324b8fc46f6819f5149a1cab20e4042a3986754f096149c7c1e9024401a2cf84e6c97d8ec85bab970072337d9e7f10ac0e69525434d2fd0eb69b891060494a35702a9bc00 0xc146b541ccc790a510ca18bde14531bbc0c278809f018fd2f2f49c27778e0d4cf2eaa49a4431c2e206b5b14134664b2ccbe455043d22030b0054609430283eaa253a8d04375b5cc8590aa710e836cb59be1c0eb855d0716b94fad36c15df23f40a9520190db3960e41ebb0b41256869fc325f809b6ed232480aa12db7536e9798ad3c285a8d090401dba020bb2c32010946e0b8c051110d526b27b32c5eda391044aab0a4306c2161898a84270170588e08b9d50a45bc35c50e4a92c1a6560288d879423e9a28a0f25d74b466b518cf53d1f9330562a24dcf424881bc674e83d4c823f85c9e24459c13e301d2c5cce364bfc664c7c3c40898770f0de7b8034178ac83158e6fc53b0855081cae026fb8242416af23c091ec7292e47cc434818da623a954ee073a1d9a5030c215007111af91800 0xb64f0d483023daec344c01951ba3e21ab992db83aad970503288e6cc77361c05862aa0ccf56fb1c1a16832e04ea22226160e94b2d15102454195a4360994d87924b59ed0306415669f76318b476802c00cbc07a11e4eb04809170e588d9e30b633bcb6645f1d536c16b3d5aec672904427e49a2df2e34b2b1e4ed86281d6cb159c8c05c4d3a18a526528e030366261b613598a42093559e14a93033260cd825022024f2024884c468aea007066ae880525d1ae1a475fa3c921810019e272620c478887685cdacf4930de0cf50adde2ef213813898390dc629f50a84ad0972271f82556994e674849a4a6e4823121cac1b1e4fe747217dcefb0e3b028437f2c20c880e1ad8ee181888dcd534935d89e3aae9e02a879b0ee76623244a1b7cb2d648d3113dc85b3e3d6048359a5c1f03328b8544f hp (by decide +kernel)

private theorem case278 (hp : Nat.Prime 557) : goal 278 :=
  goodOfCheck 278 9 0x1527966199ef102eb6a04676144498a8299c1429a65898da046a961242830111947f7abb41462721f1bc843f09608310c9419e0f82a61b8dd5125e247128874c6a3762ddfcb4839a186ee43bc8a83c7390ca4c6041bd3e94818ca02e01834140075c92212e6120e406fc0a2d95cdb46291fab81f844aed24e3fda6ba3e9c8dcc72131440ac5aa050cb33a8a9e05c6235d325e0d128669d35359ecf123bacbec1169592ab28abaa00bf1ac195aaa7788c5841583e0f0be49926140279b21210b870886e64688307c834b194d22f0e1e80c8e742ac165b36035f4121e9348cd4668543e3b108e91b0842c4c3c054022628e1229851e4e603d04e772c901be551584d5ef907279c45a4543002d9529d030d81a38c12bc4112d9c381b24536e986ac42e4f879cd4ca7459d9cabb14b24d6fb441ec20bd170583600 0x10641233861510099ac2e2a361c57a486b9f9ceed63c358a815536562b804154607688a35ee3a37b4918993db51ecdb45208305b67af01af3110b480c41abc5c8e55a43850244b239fe5054ab0cec2748749f1381be4146e5233144976ac2d103b401d00820062a17eb06d2d93ed84e2102c7718ad4faa02d1f22b08080444eb26e38e0ac1648b920ab0cc112ae67118d0ac839bf4346d1e97092b3078ac840769a748ef03207d3c437c3bd4ef20317a28751c039362609299c10665296025704a3cc2d686448c4686ebd07cfb44a521e982c0b06efe56a1868d183b35beea0a0f0a5090f248e4be459447efa6728cf03657994a6d026129741c3486cfe2348b19d8c33000d0e7919a6816fc1cc09dcbb3d1a896a126915bc5f00a4dd6250a8089cb7191515c05740bcac662cbd442cb6017489005c9c05200 0x1e8992a200f83b203c620b25e0c060802a88856777631cd262481f04284179e9f651408c09a1e120f204742e108a67f06c413c3961aad40a525c4c0b1054b6004e9183e8a4f16ab0ce85816b2838397f850a0b13f284f609740c0c60e660761a0f1f8f8f6561436d3671589ec62fa03af56e3e6ea252e07741b1ca7b1031048f334408621528950c8f06d3dc1ca076a885e984c3adaf0d1041dfa417f86588ff75aa1de69293d8024d80959fc830a215463e820e15a8f2a31cdebf30955f6fa393751a80570f5ca963505d5c2431868361f373dc920b5f915364b4b8611501614194a70600c4907247804b26f7a344025c2f94c1e3c01ae9f27142a44463d1c11826b33c2008cf1879eca0942f304e441819dcaee5729f00c4f6494cc8418294c80c9623d8ac55283159c5b811c81a4f72c3dfeed240619a7d hp (by decide +kernel)

private theorem case281 (hp : Nat.Prime 563) : goal 281 :=
  goodOfCheck 281 9 0x1842be1d41a45a5c481e878c4c48a61c58a89c6213d6822510dd6d006e2e0c011870b82c4988a90122a35bcc72a086a3dfadb6c3c01a956b1140ca955adc7713810f1be0e4039caa8264a9e0659639c9e4de728f9545256bb5223d721ed64512f27d944825451661c60136085b2e225ea8e5fb18f2104f405a44721c55d8760bc2d76ac4c95950bc362c5031801814cb0c3fba4e2e039941a6e209b540e466cbecd0d044385e8cf3f0bdbaeb4b02908c284a84e89b10c208008323e5f8292f9f17ce6022b9901f431b973176292d98014d3a20cb55e8ada2fa6a14c18a565a34b042353b8823f222484a02671ddae303a86624b03088d9a1283a5068c12d0e0de2c264286aba518b416af0ea0cd2272b9b5ee336d0d8c6933d054bb05382604cef1d0a0f0f17fa99fc4e4e8c836147199c1e8c7b240411043998fa00 0x9c3242954be70105ee0487bedde98530c8f6761d97438b96ab7d5d0009845da7145160e5161281d6a857934428ea0c13994a9404552c5e6d1b19ec705a410c946eb4102ff7608d16eb22b9d1c5748ab4b2884211c7a6129b05ae6969ac8c707859f070bb599b4b6a0528c0cafe71404b9055eb153c40161a996a471b35c8a16b048a8f617c0cf4f0612bc1f083c17d461a891fdd03a101299206772d0a40889c316c870199e2e7d153613adb4ba0c026e6307d6215232a0867949b492a1b1a9984c9f7993c528905009327310c347efd37b0c3ab75c0dda85113a89b3092b3318892830417433312fdf0c056231cc4b559409a752633990de7085de2368108862391203a1c44413e85c342d3d0e0161406493111f410ee053444056bc06c50851853be43c0c478f1f8b004b71d255169f9ea7446b95346b4d920c000 0xbb55bdca861494544ea4248bdfe1d418f5bec5341b154ff8c058d213240ed42f46040030ed4199d40248405cc6091c9f184852fad15c354393cd091610c9c5106c96604bf6aa4168c62d9ccc0c2243400ec952bbc7ec317b845607061b1511711b64cc8a5f215428c2240d70ff7192e122e3b1c572a9108454e694f0722f0c623d6301d129b0def416281c88386c10e65b4cc392ee00685886fb044443adc6f0ecbea42da5904704122e168f662dc58ae0c01dd09569420744c5c28cac692b8bd606508402082374a6962d5543b9ce878511a2c242bab8c6402facd74dc220291ea8081fd821c1c105147204298e47f104410eb81bb2858021f3ee30521131526fc77324a2486b8fd12a159805465f451fc58f8381902c725c34e123072b9c87111ebada6535b12e10de419d16e5543bd5b29e51055467a4493d269c hp (by decide +kernel)

private theorem case284 (hp : Nat.Prime 569) : goal 284 :=
  goodOfCheck 284 9 0x842451cb75f80c2c084417cce545336c5cd37b39cc48d36b386b0322265f4fe23aae20114fa3180681281212f75d1f55ac11a430ea6532054a0464e22c96e983a9404b6868807084789e842554aa2836812e89c743b41391bc692b2c154f5889d01e1c573d1c2d1168146e7126b25949b6fc51ab15419b2085921909b0123fa9224bb560a9b2cb2d33012333c944723616405429e06429c4078d828b0a287a6a0a5377a5894264e97a261f478f42e3c119cd62f07cbecc6323b3f2331724af140970f2a0f8c55a114eef23d970e0d73c0fd12282624a2c48592d4262b6e0643493189385218403b01ccd75b750d066b16e16227fa1d891a0eb08a4b305901c0bd7503482d271b18602400ae601184c399db0e331a87c7e811bd7cf353bb9f0d430b410a945c2bc9ec83736952c70815ce49061819fa14729805ee835b3d4600 0x49900ea2c3a17568b642aa58efd478a1beee22a59eb1b719211ab18208d342d21c0012763d404f61d7a42d90c2101a1b67c45878524e258ddc804850a80ece19a5582395bb349457870494aad3211d6a1c860d1801a0141898a2522e57414080c8d841058f9e0f98b8847072543cc5c178c380b46b1e16cfaca0b30de2a77f324226e0fc3dc4aa00a4132717da610ee75c23a042b38229ae182a17a340c41c6610fa73358c3132112432dc59b3da84f55891e46d33b693e63349dddac63f03578651104e0eb20189998f88889dd8eb3cc24360689219a6662328d60910732db110460f53ce90a949765f72a24e65c7fba0d50357ab86a3a310950480683453add5ea720aef501e0a63102c357e9b2c298a26069221ee303f911b2de421bc7ec46a954ac5040c55d4082cab1f80f629346c971da4943144a0297cf68b3845e00 0x269955234241246ae000a3a006d72bd9490f74011e846621b210c68b2e9590516c38cc303e3dd94ed7d921c82d81bc13e10121ba24f52981024015f3edbe496340cf05f38bbda21a3d29ca075518c5091c6ca4c349f370c840cc8402d0442348f484884f081527e42b09b48f81c557a445d9cdc25d2402074a3331a0b80361a5c80ad0b96d8eda1d254c29c15889d709210196aed5aacd0e38713291a1659a08745f0e3f499045a3300a66361a0d61e7f328eeef371c12a6a498518a1b5e44cee77458adb30e7905d3ed40842530a9243a43c607a821b8b758178f88e10ad4789637badaf0d6dad050fc40a1c9a2041031564a6ba2d7c2a809b42085092300e7255b6534e43c95824f54bc104a9b098c117083595dcabb5e2e1664f112c9fd0d06235e40c74b890cc20135814c723c19be234e27dbef70123462948998c26db hp (by decide +kernel)

private theorem case285 (hp : Nat.Prime 571) : goal 285 :=
  goodOfCheck 285 9 0x926a851cc444f2add6b88144d5a1a2980c5af556009b0a050b3112b51bb3d203f76358d90c8d131b257790f8107e8b2987aa36bb2cc87c2cb26030b7b2edfec534ae855043c415fc7b309bd485b779d966751130024e0390983f1018039e2392aa15ba0512394b08e2b14560524cba5631205470eebe408b868282d41894e28713cc65417a2040477222950fc3d1718e33551ce147f57b5082384d0857e834a44522110dbb55c1312c5c903c7380526967d1401ebd16055c7095c878e8808d918fb19640654e5e7b9002eda8a0e93aee692a61e6e818d51a9b03ba1bcd0653d0cac4841812a294b861a66222bc20e6b4397d9c5d479093e9806041c28406be456b766871f04d5292544c28ab18e0361392e1a6621b6c9c6846271680b18819170036ad9f6238c3f408d1593ccd41641218f2090eb0cce71752f1b832608edbe00 0xb639bece017433cc5e67892e11ccc30aac52fc74264f05324ab9bce02fc4dd21c72b742ca00c9fc743535b9e1856093dd924a6b99114ff8a81d745a41c6584a33cab07ad0009658a05131a1f30977bfa36962698c2858811146f067715dd46f4e8b9c854050c006d248ad0f80673388ef141c06a08216a84d72bd4ba26230b8b26cc4a136bc866d9780c60f0820c5cca222e24d764027a00a28f40c711b0121b00ba230ea8a0aa6238398c3c4803d66744c3d0e2ec6e27c1adf5ab59a8754d33c102d6d18036fd24045c624048a0aaed54931b652231b0889e6c2bdd6c17c2fd8ea887af17c7e5509468fa152b46485521c89718139092a6a803d9e284011999094818b0bcb14e0103ecb53aca1a7b1cb84a0b015b390ec30c34d24a5669d8163645c40dc4e34840f51a44345183e3eb28763f102dc18f52d8798815874290400 0xf76517564b4508a94e8a3f10c22464b029f0067bb383a5271b31a80c562c4b46c893b434871f3fcfa290945418e816a48440b4cc6d7cec4b43cf82b482494836111b0e915222a08ab577981e008779987e1445035a6801999486670fc0c949041a085ae78a3613e70089f16cb55298d78c940091e2fd4b8ec02ef81035bcb50187caa470d35cbb07628add0a15c9c5f8078299590730eb70025f05035384b042d1585c4b474d602793b4b8e676bccfa6e6693c951d7f85c909041860091681a30f83858374bcfd7fa81eaef39118b88e823d962837c962282f3b37da2bf6e9856e23491a2048a6ea5192dd64b9624bf230c9568b81acc7e1b7909a06b50f4488eed3ca815edf50a55c2ff1cb95a87b5e168fcc862331208600ab56f10209008a873ca9dbad48b40d64bb8919cc2b30c976310461a4a32688534d626800b990a0f hp (by decide +kernel)

private theorem case288 (hp : Nat.Prime 577) : goal 288 :=
  goodOfCheck 288 9 0x7a3183e0d7f27066495f290067c3f431281e3a81836931fa389e1246a6214f08ab28bad9389e604075b0d82821558059ada12c38825031a853a0a64b4838df61a8db6b2428f8d69957219ec968db5918c13d25e02765eb41a6a57599558373f95a3efa19352167737240870f6615551090c131bc8f44968d31e568145ef2189618a0b8939122fd54b20dacf8b8b8ce422202228405fbb4d8686e0a04cd85d20dc073323b17708620d020c0049ed4c578b3ce341a30066262b402d4b8e183844a48b8ea4968f929b99de9a1c8b094e972a80c51c09b8a1a824f08cc222270901e206730a0d0322bd490ff6a99a002965a21a2dd58465e3057b8586ab32f3a9544b0a96c5a3d37ae01cb96ba6cfae853bf076e34aa1074597d9188e6a0b944f038880118e27589d0e04d0ea7d6eee7c03230871e410e4a2578a8bee745444a8bc010c10200 0x64ad0e6646da048c1151a0e069d3eaac0c1f603c8c31262c15788c3b954880e2a3f5aa4d2846d502e13b20e01321b74a51f412c08b0436851348e678f8d030041b8ceaa16188f091742e4909772bd2009419b689ec668ba892d25215deabf25c09d6a60ec795a8b73959b0884dc5da60446a4c68360abecf47120390364705b7d66cd7b8f54ebd17a15a11673031dc660b17ddb1a191b1c1066b3705711861c952c25c42a0ed93a01d6e4a08379c62a49180027b65c4c63144335dfc21623521e1a48035fe191bb0d4a99708916a98509399c8f77994ba7f048fe02791d2d850ae423297c05379d444f08496c30ba1e1a6305112898a69f60a81e29c85b88700f168a4d620663e8828a8cb1d5e0258a88726a3e02898960e255e65a2f171f0588ec402ee986a00fcbb1190876f931c20ec892c8d63812563b10e9e7e439641e8a80dec00 0x330a90c804e8c57500379f8bcaa7735524a16fa08a24c1642c1c158a93c9e230e30c3eec618c2021e1b079b0b73238c850c6e3b5928b572159ca2238b6344c831fe22b26902190828730118c651aec5eae60af0265d8e8ed78cc4fa3d46f72303986344932a3258090e53c0e71828f873273e9f4c85e1b472904636844588fa7c80f8554081d1376179f41a24979e0e0503152d1b0089844b117ac612ab681560ceb7b1543e3b4e82df0871987c84eb7e07d7f1f3783a26cd0b8e5c6e67a324dcd71123876c71f04d843620365e004551053c927d8388e0b4c156120d838b466a87d314d8a4490047d097f298f826423705cb5731c4c66751bb5c8243fc600e6137425e0838c8b5d6487a42e38617d2fd56840785c360936028d30652bfd2e814f25c6486680ec64707fb2cfeb91a9d55a77584444a24830b5463d108b1de8887444f2c2 hp (by decide +kernel)

private theorem case293 (hp : Nat.Prime 587) : goal 293 :=
  goodOfCheck 293 9 0x888036a209b5f2a0d65e0e32d08c207b75cabc5a28d54836f9213c967f8352e879037190ed2a3446a823915916e0228d95206681a204bf19b52223b1f4192416698b542056d8f100c689a60e6f86684202c73a8ca390856a353a1787038ba798244944c532ae182c437020b2948b99deae77bace291627a183614159907e9c2687826286c3e5dee60c005f870251ee3c0465028606f66104b0206942de42f0fc894c571b9f4c0ce6a91c74424517d642a0a98cda5587c85c71955aec187e1884a36785b9704a4334885fb243b3b922381e945fc501a0e61905561240eea47891ec8c449c5262758ab8cc02352692a4c86c684d0758045731f3e02de90a0ca1452f0713ea12617640c3a993d460348172088e89052abdbccf29ad980ba2d3c592f374290a49f6b3a63a7f5ead5f6466ca9c96e13130c89153b8251cd7363acb6031648c464e500b88000 0x70032590507242943ad93c939003661af020bd71b39e32141b4c9e654d1107ad8263b8c8cf1d3d5bb23859a4e2a90c8f95ce05f9758245122644c40569ba083b051803c23602b22a33408fc28fc878b62d0673c882eaf0607d1ef275a6e04f716241be9f8d28c4b056e39198c80946192297a47c37143f0a092ca3b8a835135f224ae4b17159ae633fc45f31e0b2545e2289335d20310435aab49014870e284c30a2c42cbb4da302f835ac5c7ea2cb724842e885198840068e50e1f12447530dda078079bdb63170bfcb4a85031d0a0b8e94ce6f66115596b64304c789145471a2760489d8a9d4a3f9090315884d4685d81166500aa9cc50e47061f6113a2313c015abbcd6e678234cc6c49bea026779b68f6a14c009d4075ba2082b02c134ea5e028c8e49c4bac8731b5c8d486ab6a3b10eb8589e894de8bb4a147d232881cc630be1d0a4041515400 0xb238b207a746886142e479bc5b02a792b5dc0c1e349ec8968098b0c5282c01ef28c98d964c8ac3520fb388c614d81d435f71d34025821b7b9964656149e6461a174458ce563c55b88422a05f8956fa5cd04b0313c4ce63090d61251bb4c93197ac0c74190338066c4483ed568955942450f579f4a8eb32bf1a85a07370564d27ac0bb126aa5c24924e4150efc7fc7c3c785e04810dc71ac068020bb7d6e3d64a50047f089a9c304382d0bcd730ae9ae528919dc6c67e174bc294c9ae2ebe8d18020687621cfa797a8ae22847cb28ece38046116a03a25562ac0ebe506f6142b99ed54217d10407ec69630e44115e67a8fc48ce5a4aaf46c7d0427206291a42554d63e45622ab10b5164dc320a0ec8f721fd4ad687179ac072f9f1e417341d060f20bbe1ac712a10c40ac6f9c4b2d654371e06a541b988f81517d7a288ba7d2afc60a59b6e867442070f hp (by decide +kernel)

private theorem case296 (hp : Nat.Prime 593) : goal 296 :=
  goodOfCheck 296 9 0x141112c0a3549916128a24840dc63478da6073840e09b2fb2622e493c6d326786c214a2207114ac264603614ec13a3de28e7f310f424219b9011c4fac89ad25340134d01f9ac2f183e961686c60aed7871180de1c1380ac12af46580d5c053b168e8c51ebb8a04171165c2f66b2c4124816c843b1f1f1ecf0ab422e0d2977b81dcc405cc0dc0eb0886a20cf8a8785d0b32ab23a9c1c1bc590c6106002824a48e0519778c510bf63b20a2a8260c95a23273e5864659c3ca84f6d9c97a2b25b8e0a4746c12245c14c59267f4514d7cd515149ba6650885489040ad544da4c37c1ed8023fdf43569c4c04d42bae9e40631a78ba1b1e0d906620e3d4f8aa7687d123368c1cf31a0c8edb2349021c18cc1d418aab60a3a1e60b323a5228572858fd2517b35d4af7e274928667095f65b3bbf5805e91109ae7584b7994390428d4e73501a1e04a30aa648f80aade2e00 0x87c8850054d05d843b604694af48710130e8009d9571f2d1e622ad4337616a054404270a210d8fa7a59265b6ee2f3ec34230e97514045bb2094d818955fa094bb388f00580945c328bad457103f32d92b131048db1c419907a600ab1ce0582dbc086ec5607c4c386b846249249c6da0fa44a7dc6194a1c502e17115966ba010d0cce543bc98cda123551aa65e1200c9006bbe126907194d60b7994844a48a3b61a635c495b29b3ac785a687f3f0f703909cc8a951d08058bb26a70cef53a0a5ce495f3e482bd0db4c28d106209c115513da32e47548d720a861b14e2f299300f1889860a2780e34994e62bc146a85391b922cd4222de28f3f82042c43e2220d267b85998b475afd9e4f1f0dc20a36f138b83c222392cdf13aa586a1401bcef277fc103cf846420d51d232a9824b282b87e9e748a806336e4815f1630c1e0439184918a0f5b151a85f6b1653a00 0x10a793b1477c39d32184900ea1d382f5588c3e36d9c1b51861e2e3049ecac826f36ce4424a8e1eea1348b9f6a04f1b4021771c1643006f85e0488449cd9d1819b90d4ec271bce0625a90df4ba449f1f24a7db85fae23c45df69934b8512a433b017a250b2c9843e01014f046691414c8e3a15004ec661b4a8b88620c9c1a8ea349a9b4baad947378938401d6c3f0de7f8241dac310ac0a243779a1062962d1b5c0600987d54fa37b09b0733c401b4392ec4c16b18308e0f1e938e8785d60b51b45520a297631713a9b2db223c1a2e91c9e6042c593d520870ab4d8c7090c8194266c93c74ba7b858ec7b0e8ac2ecb82c8c14760e02d33282e9e8aeee653ac1450488c0cc4629a28191a87361366719120e4dc46175a8ff7ab55748d72a197a2a80c1d329f5e93c8eb625c90e0284a93418664c019a9210f0959a0325386402a2019206170e17a3631583257eb7 hp (by decide +kernel)

private theorem case299 (hp : Nat.Prime 599) : goal 299 :=
  goodOfCheck 299 9 0x459e4da38985ce7c68b40fb0007c101c0d6eb18b8773a41654bd5e20d432648c451b0912b88ccfd1da4d56f71c1247ac98f22104c02f0d4b1068c28e50943422da61d58c962afe54295091737b6d7c978829098b9481b47f1a6526924572a32c9f210f1e10c467c2d226a9021387c599105ddaaa4c9e8ecd90b3e61aff063493f1c160853630089005ae593a75907f4096a485d7e3d8620a15bd21c53771810f0a3238d383945055744a571885c8f010c8c6961a1b010df24004b6412111086d466359d273562bc24232b0a224bf742d54f0f151ac30516b9a544e11b1ec20205dca4ce9544a9988ec6c2603ec23a89d40fb1d46606098419426dc5b48d3cd562b0e18075bbc08e6e7d1a852c722c523ab383a38382f79c7dc805751e6370b703d560523f4097085671c9d65f66b9836371200c9a7090305190178ab428ef1e0cc16cf0d378a0b213200aa06258644400 0x454c4f557c41dca92531da817193fc72b816b70a4f7744a9da3a669d61ce3382857a4516272184f1bbe22d1e2889829205e3b210a72a0fd7ccf8229854a219ca426420827d8a5c108bcfa739287960314d428d02b4402a364c734a1805b359f8908078aea47220608c3e7f6b36e00ad1e4688e5d231602cfc3a396291331a55c0252192ce4ce1c021de293d24c247b82b1198eb38979d4e27b1a622555c9255c995ab69865a72230c0f4833661edf480da1a157925cbefe4eb4448e9893f556065609e4324333085cd28c304af173e08a4e1873901bc8a370f8d4f330c249c9b46a4a4c9e103ed511942aa990f96c1dc0ad7500a0d8096ab2832e101a52048720b40768240a0d08b26eb26020f8394d31030e19df48b072394ab41a24562b7519bc7a762b01e161b3c0056c642cb4de0350e82c046d632fd2c11269e566658fc7638bb06a90a0892201060cb0d23d0c00 0x14447072a965be6c61284eacc74178768093045daeb20a285ee08b874c51e39bcd94ef82211688890850aead2042424593d289101d56011ccd294c8d9ea72412602e81541a20df040942c088040e50d84f4306518131e62c3b7132512327aa41c6cf4210d38771fa6e0e6169840d49c5c3243e82440d060dd552ed94fd101596836742f0a0e26939cee4b2435cce2f08014d80c7e285242595834062c29820f00c661450a88401e08f0e89920ea7245958a82c38344e2819406988870f818db041a441db046680492eb3945e4a01288be228a092b8b2be022a05c12084686a30032523c150cb15b691189e55acf4c0d9f425163f5a71d950ec80986f20d6a44149d0b8ff67ca0d035318ba147a1a0f5f894243cc98b236221ec794f832082d7887560cb4b9b8de25350e464545e040c80d5da1048c96939868ef3711408eb6c8e81caa7725da63f200c12c522422d0806 hp (by decide +kernel)

private theorem case300 (hp : Nat.Prime 601) : goal 300 :=
  goodOfCheck 300 9 0xdc80f27865849480c32bea388d7ea487ee6438da3a9e549f9724f35c364208578a81ea24244064bc34c3da6469535de4e30fbf09c60921c8803c409d4aebe4cbece24b0749e0e637cbf9a267379b440543a2d93703801f04adb263c210b11c3b4723a649483834640912e6c77430569d0c8dd1e3b6ac18028047309270e5bb80b2567c45594eb62ab1b05580c249417933785a9c2696c8eae5dac9e882709f646d0691fd56f102b504249178c256ad1140890501aa0c509442c507c0b311dde7160b48a345f6e91422988939c891e01178f4435a45d42898dbd9b442452a0ecb5820a4c207661a826097fbb1df0a5eae916863244dd44159b6652a582b3462045fc61860648b394f256e31d54701305588954b078671974161ea0313a20460a0d3a4b41d1e9ccd0c18fa80dc187b97622b828a4058534d0501ae54628d602e2e1ed80cf08299bf0b6335a509f72388cc00 0x48c0c9a05772ac80fb4e9fa232a119d23321359f46846372016c86291dc3b0a832f224ca041615cd976b089663702395edf2dbaa3efe79489d6b70f9a862a140c0530da2cb2dac5a5a14454333b4702803800093eba04aa8f63f6e1a49cb181019869682a6dd29c06108945f93ad5a6cf1f01d663922af8480d23bd0af085195a2a1c5db88c86f27a89b01187a9120b24c8f62e6620828992509430da220246190a87085de678668dc70885ec78861a62afe40132a99cd82e8d9510f0b45281eec04d4593cde071c6532841195ece3133e9e23c73885cccc8997a0e257400646537620cc2fc3e1c83c0f530a572327aae160e40c348368c8a3f54edb782b5288d52c10f475381a0a0f98ea144ef862351aad76346916d01ac24929249841521964c38c489178edbace16a3d2ae57f8d850d1958ad8e20561fc74162ec98f20b86bbc2b24420b0b910301112e48181cd8200 0x2b17ce2ba4a255d2c85c1a1968f3e3480cca1946c7ab06ca0910185816a330b640b43ce110225a82e90095c254382c499232e3a02ce739a7058a51613c0f092db11df2737af1dad319131b70580468622b8914452e37484098a0631b484322f1a5f4eb422b53cb733231fa55562b62a4c23a01408952a51e4f60643252f2942c06cdf318088320392c4c8a2808c9b65c783858f072786cb62b8f120f6a88e0ed1a0a082312d0a298d04a7657b6a26f5198d61c236801cbf110d31d3e691986900cd34a5dbe167caa4c2625500cc6764e155d301394b0dcaf42b8836308dcae4ab3280b4d6c34b9764ad67a161c25f5a9bc44e887945fc647303c9d054e401201a829788e6c82048ad1e81089a02759490987a292991c3993b2de0bd8ab3c9e8063118ec504a2713c295c338daac692d9b4267220898405b210f2ef29b421b2121b8d76637da14f41760331630754a08827b hp (by decide +kernel)

private theorem case303 (hp : Nat.Prime 607) : goal 303 :=
  goodOfCheck 303 9 0x49e40cb85b59ce9631bc9e68560144ccaf4e275086152a30b24d0641cab26091a90c6f3dae2022d0297a20761e2022c2e92c35105856cb4dcd44784588e143c24e306852821ea35ea51aa227f0e642ff36248ee1c4d48e3a186f420a417151004cb674c1558495881c16093e1e550be890a084e045b988cb2821684e440200586b763b39d111860dd84439213ca67f7e4a16a358aba92a4c689f5371b8f851030334b71426d51461046b6cace1c310f868264832838fc36662a4207a5a3919a165344e3c2571c500654694b0e517322f130fd76958560294a453cc54739512c62b8b238da250f972d3180ec1e0d64075821e0433c9c5c1786c82df49aecb6d71a3d9ea45123b97e67972ae34f825a35d8061191c66fa58174400a5d29de0a4653d1f297453607f023114074901c36cf09f6820e542175981e2f7570c932e23a4ae003d64bec52ef0caaa32686e9ccea153817e4400 0x10dfc7a09074deae9745206b371005d32d51a05c26552104129a3c415567e4132d710978a5604b795bcdecde8b3d1acc3500a21a11743ace8af070e05a400c128922e92c98323106118e63d0daa9aeb994b18d4863f851f0c82837c0e9e111912e2a264a9dafc301ed4e1f2b2e90a8b960bc1e5b5d9a0d8f95ead4b32322b31de76270ccc30e5e3615a874b311a6379005dfed52102914cd1920e36307826d3af2101b63d1f52b8c2a75164a152ee27b98dc247d9ac7d1a638acd3017bc46491d0f2654306582354ccf87a219c2172c200a13031e5ea03883f538e74c4493e08224851e779389e381a014286c5426b0a3300339ca2a7c58b7644265915630a81f98da8901d31490c05a324a2da1498821072f095d4235b231584b1c859285f29c12186638b6c1aca60b6500471dbb0383549960b4e42924816e06e21008a248c4df4892ea38b917688d1a057690f216bf3e9c17c00 0x16a32717004c08a73c42c3c376310d621b64075c20564811b2b78aa09f86a03bc036f52644df4ce122b8ec4986131fb0e0887d82d04392060df81a8df45722bed7a66573e5cc586abd6120f30346410b5d125f41f1a9e144618001966944a2c162a27baf958ad94c9a5e562c0565c262ab29bb0381199e2553d11966e73f00c390e0da249296702edb87628011d83d703700cef393a468032498654090d06e38863b245261b838e4772544371fc9914cb94301968fe42de7c061d90750425890d1ba8daea550c443ce71727656532580e383f6e1ac7d0623a7596bd018751b244a3c9ea1e1ab821c5323c68f4534347552552b230a8260c03d94a31a2225c031bc85de6707829fe24080320abb6f968528831a4cdb1c022f4312e1a995a25d4832a4e6403994104436ad4be3b67a2c3c8a82964c2a680b2dc878359b4fce26fb755aec7c41e2cd17b9b1b435608487a802349ce0f2 hp (by decide +kernel)

private theorem case306 (hp : Nat.Prime 613) : goal 306 :=
  goodOfCheck 306 9 0x1b4e2408093ad223224221348485aa791d494e8b931121ef111d945a92a8b34d9d288e27218f24fbbdf92e3e2e9fc3d72926201f208d8f10f1b86154a93f9a914f36b33014473322100050b1dcd2f54a05d1c602e0994a391a02d8a232d1900e7e2a93196564c3b91ebe5d8b9bec941a465263572d6130a6025de8504217646db7b07028d79025a049b29c005917560aa0cb42142d8eb801af1564f538ad3cdc3990c9b1d3b2c848323383489150da8df64a2746d8c06169f45ec838c9e08e17637a251478c665a10653e1b21e1f4c4ca545b0f1a28c7d0494918700d5887586ac660458f8c4b22004b8c32e9511b64d0366874b6a873c1c66d0201bd43244389c96ff582ce1c7010a556e5782ab4f68b3624d9eeb914bce4686eb92580c4902210853d17d7a52309ad5ea607ba8bc860206a3c257e8a5851a7c838dcf0808e07f2b0abb534c389804b0e814088608d733617e99502098200 0xf4691d43102350a4619b14451764450608ee4cbb3388541134907104705a45d308407a16390580124d7115732192312b2c486892e2e42eb6264243f0d4a9cc367e8eafdd8c57c44106188735824871e098c00c2b81e0e36314c1106f68a186ea4604c4fa065e3de4b198b4b0ea541ec54b6f66c9fda08c56a45c26d0807402c702b505aaa69c2a40ac229dd94b025278d44b14b2c84b354bf5f858538a1ca714b17ca20387a965b125c04408d7632e88ceb1f0cd9d276aba41074203e654f22789060c36780a5ef17db711d0b208be49017727cd921518e5164829064bc3f153e9da384dbccf2de6647c56e81709584e72cb7cca0d22361b6785b8b234c45424d42da26a520d1e7a4acd099512be06530a9ee10768dc8dc8167fc08dce32aa70cc0946b491eb5532c83c0b27398409d700288e64821f0b4be4b888c2fe753bc26bd941ca5280138693434713d4c6326ea41e02355cb81c00 0x13e100c33a34220fbbe62403ac0c9eed151de32d3432d05c2a07229541b08a49fc0c31b7472451632e32ef8bc84dab26f4815638162a118cc84b60528493088926187b25603f421563eb31e049ee8e44bbdbc358a160563035b8918ba0f85966ea5ea88067b352352b012940251289898c852d7a388bf1a3949a181a31addfc8d3cbec8aaa63988d6f4609e4be523d245923c44c11302c7987104f644234c8373fa516ce90f9c1ee2d401f42c994a1642f0216a58acee38231e069090e0510111951288931b7c66f0640fc950e7bb8022a697c4c0afb9308d6a0786b7dbcb61c4161a7826396170e4acb07e0f4f49954308dba10a2903c5a56a312a09067f8dae474607bbe4debd1ecc07e4a6fb641e4b14402580b6d0307a884140110455e874e69e3f0324ae572265ad2e4c0e084225602cbcad90218de527ebedbf28833d9f70e0e1422259811209cd67a159188c3d488f0017934450d4 hp (by decide +kernel)

private theorem case308 (hp : Nat.Prime 617) : goal 308 :=
  goodOfCheck 308 9 0x4f87cec6c39c14aec952a5e192c1bb2c462f252b48a020b41852a6341a9322063bd2304e5884410ca3a815ca6619440770a6e42ce4b58c9e4553160c1212d81d23d5cfb0c1e176f869abc0d120e8c5aa2d4647136ef4703198a12784cc3167fc98b4aa2e8adbab9313b02ef36d028da9023bda1a8704cb4852089ac0863c5ea4d787f5d1c04c358447c28ed7e104b23901a2a485c2f4a9f2e268a2090fd29aa43294281ee50b32ac9da929870c20089121c5cec43e82c8125613a1bc468b9103865080b9b71b81c5534255c1ad06f166aac02c67928d2ad641180983e74b00ace445b40ee92022b0be2c53879d43646afc2a5237a15dc9e093c2661b5b479380f9196dc2a47b8a00e6e431a5021a67349af1d338e1507c9098e023d24945006462b82289d26a11beb7972c9307450409907e3d48a562719bd65e3f10889b31a88960960e2a3adf4c348c1dc70f993999efe982897c345a0352c00 0x2a82e00070e8ad952810ab938a14f37920b12788876c85d14880ea42062071545b81043163bc02f0a0626d9b2983421fabb0747a5cfe4189872996f82150b77c0455af425b383d166a1dcf8567416570d609184de8e4a82a1a6c06ab09a3216a35b30742b4c32fc209d1da9d79909566a0490cf6e59344258258b9e066940823dfe6e2f01586c17aafdb07f1614e0803500aa26c6793e644663d3714c3d31c72564c3b019c82799960605174a06322995004eaa4611a01ed07d39cbeeb35ac930aa6611cb42e3e9cc8a3560091263c5108e04f634cc61e2897c152cbe2d921a3303f4688d1b1fc3110341d35dc27232abdb6b0273756a16969b53e13539706ca371c505e710ac8c6ea967a32428a62b256c910e1c070c484bed683e9398178040fc2ddc9a92219d8646d4063a4a102f5009792868371899189de892a1114af76ac7cbab97115e24872805004e649349971124bc61c6759c80f200 0x7a35e50cc11a7232437485424b78f31a411133c91ac5a3323deaec928d8dc0381134a11e64a0e2f1b9598580761a1296e4052230d2b8638bccec82240c493472bccd2642dcc5931191a481e2f3609244b17d088d8906abad952c57b39bed942a798ac66faa559203a82c1cd52d1618706248ac6a101a0f042d259b59c47f481d1e24e8130828cb3613836aa2d2e5d0df681781ef467385c47c6a4c854f820c6582da250c8a6e586a3d420d5a1c0b42d4e1e9124370a6a580b83c8a32d50d91da51028a40f60749c49fea46aac02009238b5ea750208db60a05451181f20cd05ef11624e150086b8e009a84b20d6bc98a2034a713af1a24c6a14cff317034420858049166a04eafc8e952e0ba08ab503d2107c729cc68df56c2a4e148c97410fd79b06391025b450ee85a96c7c7353a558a961b260f0076794c360944015ecd3160b5d6f91841540854502d1d0d33a548836639ad0466639b91123 hp (by decide +kernel)

private theorem case309 (hp : Nat.Prime 619) : goal 309 :=
  goodOfCheck 309 9 0xec8784cba285abd8bcfc9606985224e1f1b30e882c1ef0320371caaa1001152362e48d093320b91bcba7042044a18b0ca0ab2971b4b4a501344e4245c1ce2293698e85c3c7d4ace29a13a01489106195984986a7cd67b032b4a115952b07d212c8a5805f92c7e00d23212cf2175336c4af479c69d6bb11ac4e07d9306e387643ba9572f4ab7dcc520e06115041faf8c488341a5fcd798bbde44340a5c1d273f2d1252d5e28a69173318c727f1b835f02d633fc2a9001b2455128d9458a0a7c848765b67afc1074181186ada2a8f5b0c85002cf016038757ae17db9e0c8989b1d0ad51c450f42c1a0ce3247742a0dcb35cc61acf037b11c66c0cbc5050b67181dd0c6e8414e75650051e4a94a6e40e983a0d5c1e0892250f526898628d3b95d1d1e2613d864e6583cd49d983b4428b850524898712dca66760c253c8c5b3f4571d30a6529020fa8c5e092a2195e442b3352c586811602d4214c80a00 0xa18a0095e2b6041d492b7b38c8e3d5431db6258b4a1c0456d0d030c547b38ca5e5042dc86a37a41fb2399c91d6502a09c3d0e219c612b8900500ad94b2c4352c39bdd169990cb878d067ab4ac5c57144553466b088863392f63b122c88ce90f5f4449f1e692024a7d58174d8047db6204074394c14ed1792d247c3725d1a5a18ca43edd432d8eaa366440beff1106e5ea630421952206905cce260c72326226b4e08f10928a187b750745927233d02c24550257e157e295e094248d4701c142e4e0b461838db152115556f24e29d9126741a5aa791bb1098847f405eac92d9860c58748b564b31027ddcd74f2d42e526e4b6631744415be081b02cfe0f10af11ce5190c076336b121d83e322080c0c5600e271f5bb84fcf844be93a6b4dc61026733428728308be530680ca45bd30798e9a30065c34531b09900ecbb634a8aeba6a1e12a26992287e4e172a534ef3d23020853bb9c031a49c0c9400 0x1073796a14222685c46f76d230d08d5c9add9203e3c0284971a1932f2478918a0a62419fe80811057b1625a6dfa1e019e5d8b26a1099c8c988e5d2a256908d04e25245184b3bb08cb204b959b90177138fe1b5d2b16e0377a8d10d63b98c8a91601c9a4615646a16504e9da162c12399550c42bec7465513488cf15641ce0df6ca4a26853e209a3295d9fe685e190ca3cdb862263ae16f1b82c521fc08922f81024664d0595dc4647e225511906bf5649d8282c160199ad5347d922242262158ac950e582e8f6538fb3c822f4125a26de30aecab0554844689d8abe11adc890e09861843fcc044790799cf14ea9837107a148121b101de6119649e4ead28c409251278104768a7b31a52be14165e8b52ea39549765c9990d27f04d6f185dba43730584a9b8540ec1e21291a80486e57991d06b95db118a497d3205a484f4406a8b76468eaf26cca456ab5517e66c72831616051b4d0fc36540d1803d hp (by decide +kernel)

private theorem case315 (hp : Nat.Prime 631) : goal 315 :=
  goodOfCheck 315 9 0x459484602b38d03c74041289961ccc7a4b0cc3429098309516e0963914cde51aedda162da78e48452c91c475122dc125f6fbb8810f49924d50062cc9fe8d9532808773e25de4f156921acc86691580ba9b980369f2847d00b492c6c711c6140cca362082e291e3ec6862122b0dda4646244582cb388858caa44a181c781cc744722492a50a7907cac1b34648c9caf9570b9f026414e8346386454868f39afe5a3a698440c032d331b2159b2f48eac2e179d527639b07e281aa685a1f371084ed148a04a8ef8c3612c185408868765b0f8949d5ab5dea696a485e70250ca15e293fcbc88679ca557820873e9e85826c04fc9b0101e14e1583a42efb052ca24831da1cf42b8215da0ab7ecc1bb1375830592348188e1292c879b46f098765d05902f9b7086e1440331309ad18522ac9839107633cbab178221aab94519a2f3847399447b718c054b85013ca70b73cd45e6d8cbddec337f02138b34c41ce8a7263f09c00 0x2d8de2079a8c24c097418684e390f55b236140c88764e0b9d71624320f43b7738194e8753781e8b10ce964e126165ac2c861ae54b30a18650380349c7853731e0cd088282c9e022e1a978b907034fa693cbf5f8274643a3a2b25a74bd33098797b220dc54c12487c809a371c9054a8a3f3e44a7b55b652051154d9eea66a4097ef84db460ed797b9daaf5570e9446d8f3d048188920cfeec04168505f3aaedf6a0283418c87024862f398f874ee177846900093225a60077f224dd3185b1d1e475807e08319288d9e262b3398b182c2dd1ced39995beff0e15588cc80212280557c65a6452024c209a19424f93538089cad85a11866f288278529f8da9c86682936c5e8d0a8c06cef0b004ce039620614fa50ce1ec7158a49c70d4ca0a5b342bab196e96d3912e85062f9ba1a08ae92a492a064e89848ae24d1364a19a46c4a1087c2d78ad656882ec7149291fb71553261b35824a7116e220a312a66f015418c6a00 0x484f53b12c9d549d852e97c78922c5e6ce0584dea65028f066356c268fe9b85960ec482aaf97c4862369ea1e07a50aa36531c136f43586186fb8f929691767a4a2e6d6619cf08399959027c500f8a11d738409a9818358da5b9c09a2abf4a3f5aa8e0c8760e7b4c16c4e3002395842f14c2543395aaf0ce521a82140d40f9591af92ea1442aa8a94a0d340d9de4e5c15acc3a317c845704f733d9dc382c981f65748c4d46e963225f9119ab707645571554cd18029452467b9fa2a416b0fc9ccc2180ca4bb1d86a2ce12f8b51a6f61bcc072b4483230831641de44100be8fe9b60b8d933b5d86cc8047e961de234121070ee61a8c327c6d819e04a510aa14fa25a3c16a964bde66481dae8f49b6e139c283411f6644b81b280cd4790448aec5996004fc8e00a324d1e3f0946894495540a903603b17223d46e6525a144edc214a4d2d979995b6cb4094606738eb28a0ce3c94d430d8518c0e7272106224b71a7a12f5 hp (by decide +kernel)

private theorem case320 (hp : Nat.Prime 641) : goal 320 :=
  goodOfCheck 320 9 0x88c5d6cfe5e02cbd3632cd2404728bb8d0926089a5c849996884e141ca08a6d4b98c211466a4dfed09d3a6608c10071a4876a9f4c00d6a2a0ea4b4fa9110c39545434d8894b272c50c045f91c2ccad710a8042e20a0868a80a1201aedfa6e032f85e0852a044f215ba8e4c5f07bd82a1f6248e122437c78ce1648b75965730c3c7c2d33421ea993c224aa8b648f59cb28b0089e0a38368f30382415f4de83ae40ed67584d7aab7117662349b830f6803e10dbe46479a83aea1e2154e8293c4ca62e66131f306359c8b6c8721906e8d0db4c902879b3cfe950ca62525600889844918c925e4a1837278254508552621c3b49c7e1a9016a5278b6d80ac8c3bc290c4a0fe7a778d8e9a32d07438f4e592b28e2e07827a34d7812bd343b514ca3b3e0f2b91cf23b151f6320bc645244398acd2a158bd18ead552986cb39fb9882b0364e1cef88096276336ca74091f4826d0cec5d4d4a09c5fb8def225a0258c5c268b04696741d07200 0x13900b2710ec6e022253ce025369590953193acb4a9027d41cfb264bb849e766d031c9350c35882fc2b9246c5f9f2fe0d204b40e7ef567149e65c7b3e1b2ca59a416cb75c11c3ef78ecf1dafd1cad5222006b79922e418f0c64b2f4c8d41457a72340310898a08b072ae504c50ad1a472312e83704242c2270f43454ab1c413063e9368939868c1682600db841e65e6107ba95b3b7704d64f971cf4ca0b143005e24230f85860560acdb0e4c8a9cf0a7110c60f48592834100b115907e91811005b8f4c1a6174f8f51118621bd8d098a055352c93a61cca4409a224a35294572c72c0ee1a0219a389abb6bbb2482347a7863316ab2e6e8a911b19f11704e5540846ca9f61e681f18a3a4a99266115e9a40e92861d0f0859a2824a34514a44a662d335849b22158026b448a4cea80e0e0ee7374a519806193c86a8472cb8e0d8029e8dd176e0fd3b1643c14feff1bb51ba5d573c1fd216f94e20a69d2f014e858bade21977af8f600 0x9893dc50e98a65c8058eb518e563dc021eb18dad9963991041a2d836ae246b385ce63d0e4a97656c589194a44e2dbca3f1965259628e48bb166dd031d8acd157ccd2efa5f20df70397315bcc12c2d0d6fa470442a478983a250f0d34544ab26b30712221850420d88b9c59391b339b473182c2286776ad9867c31b5e221079c3c781014c75b6352c0627e935887637188ea8d4c49502699b03308a1d2ba994288009061d120a3652f018f04f500a8eb463da1444822a92f224a48e01339b8b9428c4a9c029218f24614949895618c56b0b48c4f8dac4562e65a01ab0545994facf46950e64d9c155ae53910b179090e23a46fb29ad95ea82e8ad3a744ec8634710d0a5e081469a26f296da1408372e14c820a40ce87f2f3e4382cfd2532d54691f05e612d95a399c11708207e5d044884123711c4bcc57612e2673540c414e1729511c48574f8e29337bedf72c268fd6d39661106edf0b4801cd009a8484222d224eeed928dc7677 hp (by decide +kernel)

private theorem case321 (hp : Nat.Prime 643) : goal 321 :=
  goodOfCheck 321 9 0x5e9aad5bce9313c598ea3f4d1cebd8c958e812649b48eca24036421e8d48e2c3f9228d841a6eaee5b008fa4ce6c533c30f6da690d202bf5f249a3229e0409e9a07ab9408b428a962517aa00481734475720e89a40727c0a295672f22caa62ec353ee7c0225a355e91298d9330e6dc5545402abe1bf268417c14641c1e10863252710697101bc46f0214b96c2c812a9ff04183f1a67019044324634c502ae27ebe98c27530c553332cb9930541093406ed2c2b6708e3c925c086140cc2c65740209c61452b1872c12a552cef6c440ea05464ac380b3d0b5c8045d25170e19933c760144350570b793ae4a5a6b8f904dc65aa0c08187ca012667f4d9568f770a53b3a11031caf98c110b71b2eb10ef0663c2a605c219020e378f0b8e2760dc25ef278bc804cc181ad2389b8894898a71e818d737893599a579f862523a5941548b043cf43b3b03b003e50673da1a6c448f190a1719fd3cd99c8d5e8d5370bc26bc681c8faf34f9056e00 0xdc15ba4450b101701ea11818a7f36561edda4d7831a3a90433b8526620360e32393432523e8d91df4392a49e66571fc95bcb67b8bc6e8a33b8033163a13884d7249404cc01db0e231c6098d66be752c8b0da20869fe0d021ce74c84617d48ec394e278979aaa8b28109ad0f89d6ccf63e6c6fc50208b378b818765ec4e1a073d06c5b3935cb25e1527ac6305248c84781e8843e68088f1fdf27d00b167c3a7889e022472c19449230b095a6a1a2bde42591374290501844bace1c421c2a9662351c7e8d439c8f630281cc878224c2e7711a7206d1669b4d0fe094dc0af48aa0d3ed22891113318c8188abc6502e5c1818bad6efb8b99130d4684ed28696b500a64c2a9c156a3164c9b6a8718da001c84a554c3573b3d3d2b96ae1de5625b1c044a921b866163c8a1ead3243881d124d2ed5cbf0511904c43ac08bc9b580f51efd6496d4ecb0eca0428521c81722a7e2656af304cc1750a83be2545a42354ca960f8c9108052ba0f000 0x12b92338281249b646234089f816120cc79f22a14411b2fa922a544aa921624aba89b42111c41a8436893c495d49212a45812f7848e48e1704b5407718c15f62867ae1a4e15f1fe4e31318362a5094a9d20cf9abfca538408c9bc02771a596b358461f085739b4f0f97d3be5936108d82c1200b566e7e98b1274f78f1c52312969764ec360b6112bb62bad7ae23c16c16a5364c85c0b268c1e4816907e523f41c387c22179e8ee2203bfd106a60ad8d20841830c2752013d38214f4fa5b0f6d8a203177d3f006c82986842a249899e4d38c02c853e7ea315e78841b994cc8c3f200088b15e4e79a0b3a44fe861c07a6f4a2fc30e206a4d14b6249ba6a4a8bbd9ae133c27c5cd544cb9ccf09495a19124519996867f46a6a4905bdda0fa229fd28de5a3c54420713b6482e009b01e03698fd24d54227d809b9c450f4388038096fb8520150877a41643404414624d41e804e8ff423bc94ea8d1dc5f240fc1a46d25cc86163d8b1de0c49 hp (by decide +kernel)

private theorem case323 (hp : Nat.Prime 647) : goal 323 :=
  goodOfCheck 323 9 0x228fb345cd05c62586952323f1bad9830b073812032422b01ac363bbd74044e33e221f97a166c037080a530491bf9550f4bb68911f354a0dedd9ca9486382e27d5a5f9dc16133105b58f7033637e4a9d38b45ee071cc38a2d50a8303c3178a3e661c7409a14c27d1808d0020250ca493f441e8bb449cd50de8a9315c3d29861f83a8639c46881b3a9b0685895e1083759ad88d0a1148e8c61391c10614148084785f069ff13434182628093b0b4d904cf0e45b1e3151ac98f2dc14ce3246c96b0108643b2c2f03c60336d8415675310b518b869115fa2f15890c67a3ccad42f0914e964a337458ce809726d7aa248ce229307aa2e6e589534de6c07b281c5272c93a7c4f8910598173339152f95a3353ca703135a8053ba62806d991c24ce91ac5d1c6980b956a2e22298411c25204ac226bb2ca0ed3b1f25afb00ace34870d95535359229230ca14cf4babf5e39a0eee3fa4c582a0a2663a167c0f822dc1a409909257a5a7e951dbca4200 0x2fe7c49029743ca6839ea1e6e34c8449407691e086c919cc5a943f19e3b1230115fa238d9ec02b68a27c22384d0a67221211d9ae6d5816e4ade8c3da76cf9a3a60ac50caba0d1c800287ee458c690ad11639ca80f7c98cd6dd32809de7c9506060aa61b2888eb670687c569e9863f327f362200c47c5950c919c09e84d3321df4c093270a45919081400995af144c1963a26a640e2cce21b6e4a67e884f4d87a53151e58e9803b56132e46c64aad9280ea1c223c1c0fa6285145f92739094244a8b81808e20b020df3177105428935509b6cc142be452f622dc6c740bb7e822e80a00feb4258bd18bd6d295f646889dc90ff6144c80c83a95dc29b40a2d70e68424c3b0b522a4be68630d44d3a69af9ea312e1789cd64c8ddc1155d3950c3b86ad4b4e39c039a8a301b41ef0c9bb2c860b484c1e091420f11415418503eac5dbaa7882668d12e39923c52aec13ac92cd22c041e61356aac1a8e494ce5af281a754eb97c13c9928904785600 0xc90cf12fc74c49e21278de65490e1b51773500c4609412948670dca650b853b608a023b830af272f9b6821605b359c9c169b66b172884870e42101c9c1b320c632d10fa78f83f359293b0e3e2047c05204f17f040e3e9a6e952bde4f1a63478c496668c4c10b1ba107cab260be2f34379c16c025643100d557319b41c00c1964c37ea3e76a33b9cd52c44d9806e8582948fa1723111de706ca7c922b1bc017e4260ac55e9b9309408799a1891cc69b901094111c9574ef9a30d74603905cd5097c274aca517984e32a3b8887a2220478b6254ecbd90cd6542da27e55c01e0339534d12389f410c7020417224459013c0ec73d43a66ac9e931c85f6335ca0f16046c9cbf449d40cc745070728b1cb40a4d0948bcb2bf799a9232086af60672682b40a880d349c06b2b0707d151f9265e6c47268c90e952bcea1408199420458b9de6c32acda7c1b34cecc6d51b1954a4b65b948a4c0b49639411916852f210b98c49896345fe2e5f1161516 hp (by decide +kernel)

private theorem case326 (hp : Nat.Prime 653) : goal 326 :=
  goodOfCheck 326 9 0x21851349a873358b0b819393802160e90b8d9665a36c4670a345375e7416a3dc76b432921fb1a8e0950e80892b070db5f4ede05305150dce39e9d0e2fc1bd026e423116d28e00b3159c3c650d0cee50caf592e18dba24e0752a7456ad81ae450b88108944eb01a70bd1e470e82691878349cb57136578f56f19a10864c0826c998f91524937c88e02760302d8f3f012c45ee413b0a78ec97b04522d2c4e9a3130aab9549790c3574431839a62448bb10f4fa31c925046084f90ad8839d55e82250f4f32535aacd94599464aea7959f148837fb7d80640e2fc1e5087210547b548fc9edc531f6688da22206b2c4d154bebb8c4c0fe782eb4ddce70c04482c6190264cf2291f9ae336a9653d05341351f007da26541a77a59ac8b54334492d131716c4710ccdb41f48281971d6795a169f6192612b77a3b43c31461be467226074580478ca47c958204942d04dc8a2077973f8c306591cc97156648190146950a860500bd8364040c501d0a75181f000 0x128770683a590e6428a26c18d2ea793186b5680792124d5a6e5f86c9074479444ca57c98530a616879661269ba079237dc91246f55cfc28065c47e641d71a0d65451c8106ad94f860b02379bbd9a544586a4b1029aa19e0195029b833969804f19279a464c07600e70fa342ba00c48a37df9084536e5c7c8e105bca02e934b72b3503d72201dc1494131ec0dfa11649920caa1bb097c894346dfcdd382c5e4f01a115c1289a85d8d394ead9e91e4b2d4fe4b481edee8d983b4423e1c165ecea0f9cda8d75a138490968345c83f2ab9cf02f264bca47690b614282462700f2036978f48e402a5326c0e3313d120b0b2233b1745666954bd0a865780b6a4e8853c2c320238ba4d646854d0b4bb488e8e5168c17e88843eb84ac2b0aa6c6d2622291a4ac58430ca083f095350494b9a831d87cd8eb022e18c60af62cf978297aa057af16191e4449673b886d6200c4548704941fe679bc1d6e1072888cca342815c53d6545cc53a7c32c182875b1c1600 0x280a799a851ec89185c76630d14a1809174b854199747db021701dc78df890f1a31e38139c6c62fc6c5ea531b405c6a50099ef28321112ada380a0889151060d1166c9823e906fce1ea8c0e0518eb58e9d9b4e136490bcbb13204d4c56b878b0ef731002d092551630b74814d7af68239dfeb8512f18c752f22cfe8f031c8f6dd643c54d432449a18445530e6906234c0a098283b1f1159e8b52aac0e215dab145198a2927eca45926a126d3b449b4f882211e994bd285d9b19c4e2ac0d6853a00067a713f1066297159cc8acd94c74d3023430c949708a18ef382b91834146d9ad5e97288817316890b82a32399a0ba40784f49eb473c49fc9b3f3487b2d0eb0d6e8e7ab51241f13421d4ae5bb5487264914db8297e2de400f9d97572b64dab1e7354115a792133a5d622952a1c124b039de4ad0503727e23823a1dc7f6404a02cb52ab9a41329cee6a3445cf1fe4155b04100720a09fb258d388fc331324da0bb46315fe3c5d0aa866d5d50c4a2f hp (by decide +kernel)

private theorem case329 (hp : Nat.Prime 659) : goal 329 :=
  goodOfCheck 329 9 0x526daa016be4a9a61e86211ea0e1e5639450e28c1b43a72584e5fe053228ca055830d56ecca3421573e1488c79368124432b393242911d949e1d8663e2958ac4092a5a645069a9108c2e9f8773b4e429aaaa37a050e1f4c32a0ac203400d6130a251d05880c8a3c9b8bccc70ad4cb2e8ed10389cae4b420b92e6c2ca98ec5b73881b4f88e2d9c6831299482ee7d2393aeb16abcf6ed39c69ec8d1f31de8d8151c65d2b113a89d4342b4242672fb0094df1ca0268f75a4422afe8948c9a212d4525030019d5e0d78fa4c4ca121cc8ee92a282a887984b206e1b4f170c251459a03840450ea4b37523f0620423830022f41289e4e60a9d1ba0e8cc0e542b24bcd9f161e9c17e348db911ed96b4fe78bb8222570e92780a7a5e07bf5c2c693b48dcb51b4bde2c386b72485604cb1bd200c4e8112d9c0597a963ea9c90bc864399c331942c204c5cab9407f4f8b19a1a1faea6a442a0448cc158c4e22f9a03d5a8e04d09164ef64d0a60fb98980a741319882e00 0x11972c9d1e8d5a02808132d490a259820ea64373e4803aa9752480e09232e4703e5c1a62e9d25c6cfa41513b9623c4bbb630d32fb08d737759914a9e0b28c2aa6a08b8862f1540917269ecadf2573547ddef698a909c7a0432c28d45430424bd331c48a99063318915642d8a8f16b9c2745e68ce09a10560f4da42a3b54b8bc4c16e021186929c8b2328b44328733e8168a5f1322310223e030ae30d106a302c0784e5594b4890a78e0342f3363099d13b92c021d461936a247b971c9282511a1d93037603dcefb6e8d286f24b2423d1a2eb298108419fcad097ed0166df681cdfcaa12418671362cf9191648b65346e61cd174627f9266cdc7ac2a8482584519d2f018090a06579420e866c27db6f070902581b02d21092d29ad54228702b4ce313b866181c49cfd9a800fafcc721829f956e94491e5460160acf29c3a3798e22342ee4739712559e0e912dd40d67e4f26a81440823a3b008d8def37a43c3429279b21676a2a387e3971bde60784d948ea00 0xd996468fe718a98450732226066231e12dfd1d8319996dd9c392250f3b8917a923f289366a9626188ef98a3d86805b4850cbd7c0bc9eb30e0567e1f242c11826503903f134eb386271874890f22722b5146f622996d08961315e6782cc1d4cd361c8286b4b3162afc5e9c65c6d40c92133f56a10868a3d881fb474da6d1804532c150ad5e52662de8e35498db2a904cf2a9d81d2e965f15204e74a0c8213678b78ee8fa1aaa6cad90cf573294b05551486e2a5f2d8754292b116bbadd063914b1cd1133bc68706133a196e41ac7946e7093bc1cb2101f577167807a702f242b88cd99fb5903316f3a616dd0c07835236ebb0f00f7a8acaaef37c0a4f1c38b659e460693d842057c0948a13fad5cedd43b11af05443c5b30b65c498a468ec0889152429df12b69304283968ae99425a0051f6418f1854d35539641f2f3f1e22b3f0d221aa3f9d0892e1b41cbc787406cc5845f39acc540c35c81e80d90a8c18d76c294542a1dacda13627a31543c9c8100805 hp (by decide +kernel)

private theorem case330 (hp : Nat.Prime 661) : goal 330 :=
  goodOfCheck 330 9 0x700558d05531a3980c10b84eb793cfa198fa38d25d29c0303672622a37639a21a741fc751a6c52cda29029c225ea470f93cea172230261343006da8785e8606c77149fc26b68f846732f250127ada910e5a279729488071273cd04592a851d1192c509b2cf0ad222efc42d00b4908b1959737289704c69834996a438f2ac8c0f17cae92bf4929854cc4b491fc9b99834ac8c7fa2d9a9f011a8210988ca5847078a90a01280b98cf253303194f010b587b311da4578e3844806a8414389773f2597dd335619041c4285b128f3e40175d9076c1be7712409350c310312034a3543e0149469ba9108a89cb582996e3ca5c9c0b2b526190e95cbcc55a39d66aa7a16d40e12a1d9c0270f4417d0e438c286dd6325c5d0c16d14131836cb1aaaf4abe5aec91e48d7304a33ba01281a320387b03c28993287bed1f3c12ac1c9213e09142f630b4064457eab89253370acd69a11ab1da2c470e906a23118cc8b25b888fcf7779c816db8dbadbf2795414407aa24e8fa00 0x1aaee4a90ca4032cbca8cea502520a344680a1323724993918658e15919841d4f44e6b01d7c400437968ce2340c60a685b6e553905d11e85076b9e63253da317e5e1b9725a544b8e980a74837c0c449a4916e4163b344eec1b4f09482080b242677d1d976b0079083a91051f93af5352d9fe3154288c86104cf8b07706411e28f24ab89b153fce2022a784cd8ad072ac4903e9795cd8964daf4f31a6a17626a950cdc8b4009c31ba6b348528e3226098e41e6d1a28a839b34a4eba420605a65624f67e7466080f1322b33c968038b4d54e81a86e52c8631f2447d2da25d6a40cbe5169387044022f1e01201148818a3b2ca1839f8bc4708c9f2810b09c12e5aacdcc150b05c57174f1b524e2333a5f0f337325ee63123f9c6b98f3ed14394fc1c4a8690364511b6e26134fd95ce95a475586a0549984454a3f9d8a5105a6b954a61c113461ea330384662e0f8495e058f97cde3d8b214e1128e1cddef686ae214c16c26594b206a04a3411da1e9106a130e6a00 0x280f03019152283c338c8437c435b0f65e344e0786e221d81d0639c14867922078c47f9218456118de50bb0a1290aa19932838676cc667ac7813ccd30d15b7d7cf185c2df2eea4144ad0e26829a89627988b94350b00f5485f1595ed09b8ae3672899366c327c2021eec758e80619444ea7637722a49f0557019b6e22c2fe829725a2c9d0444264cf072e43d384588c5e1aa9422586cbd06cdde4f44445ce11f603e9022a653118b014b8d8d0819d965e111702e8f85599ab20c481c1fa882e6e414b2664ad06114442b120a3c992d588f93e9b9567b2c9fd493e3cbf272ca8c819bcfe5c3c694110fac5125204854f82202ba8fe9f3fa15001f58408bc4b9e205a6c80ebda8e85643e5fc8920ba8f6674f9690e298c42dc90d6537c981c375190705199768cba8db1c94fd540b86e6e252c1ff0220c0e23145b87dfccd46bb290295dc8a56123a96040804f0218a4b51bcdc6771fc826a8903ab5b047093a43ed99a240830969a9076dd5409e14c2440512ea7 hp (by decide +kernel)

private theorem case336 (hp : Nat.Prime 673) : goal 336 :=
  goodOfCheck 336 9 0x6718d349b1ccfd85194a9f54e819ca8020f55c2bc4c69a50b239318250dba6f792f4f06c462e60ef8a786927143923ca6779e085da2d473826ec4764744028574c142eb0b271fe1c6dc799aac01941834e259a0ca9e6b520161117391c69195cd110317445e247a6e44d9e381591d8aa32e344e8b16bb9cc1082c45a34349ead5dcba6a2d8365614cb292225b8158d00828f154f17109426015e0da1329921d6463b5411a305964aad06800f3e67c901fc412f25a092504844c3a8843e6540d484e901c41b265fb49605274b0e042a941d90e0c4f851fcc00abf11a0903a2e5547a6acc985b6f9e5f72d1d1783ecb7bbc0db0e252897d406c4e276738dc46145499991986628a521ef44c8c89ad556a2404bb63c868b01a2048312230cc9a11f27b95a606549ba96ef7b518801d451fd0b0c2fbe866450b910864833cb861429d0be4e963f531e66a6d41814c807a49690b70cbc10274e88c326b7ecd964de1ec362a62208dd0c7b2aa94087007399b2a69a890ae5d1a9f0b400 0x95c210e2e24cedab0244118b2579b0d15e74a52d5bf23388ce86728e8680efa3594a7116110d900d67da25889718a8160c360950b4a32843a353937b8690bd7b3882b28793d4dcb2329e02c40121b58ae4968a99f3753264b0d088a44368e408f96d2c3d91e806416ccd987a24376431b8a2a936f7730289cfe7eb2c471e418626af3878ac127373c0cc0db26a79d45178d3e1a693e29d76282db45db1c4d52612904f9d664c72e3725d3f69b69bc2543065d09d9f45cbf0c5d33496bfa28201ca5761da2b4249c103f12a6534c6ab588c28e6694899f8b49347d1b2f4510cbcf94a84482ac5cab688b8210be8c02083d105319225984e93849d440c9a128f3300e0b279061b9a20a6aa7050a6e51f9f808eb4200578e302b601e6c92a70cf0a27a90c285839dd5c38772f8783a1caa4264559aa02ece601fe96f00931806e01e989f035193fe413a77a61af18104f594060f35245193eadc89106cca83a551dc4d1e926495a01411382d4294808a5182145931a40d859759000 0x21bb8f91f6f245d0a52ed2a1eea355119ea682bc4414f9530dd8e081c4c7cd9810040b4924369992e04931e0dea151136208c450fa2952b21d05ea7b7e669471951563a250e1f6ca5d8882507231e66677438ddb53772b4c908393948986ba2cc1824988cac2e893caf0d44a47535f93e04315eec63f229b0478d52e5e140f4744d3d8eaf676e7a835c4e7225c64bb3b801263c4f12220e65a43b00fac10d43df499694452ca533cf84cc27fd18b83278b30aa3841b6966a330b41e5066c0ae572e82bcdda98062a466832a044ff329922070a575b88e681012d03cfc7ec29acf12b9c17b1d922ad1ae2150a62f478e90c3ce75b9f9571f8238a56f41a3a01f320db682929173f5a61473278f51a2db816c201909d011f4c3ca68fe24451d4e05443118f8954214c8716834cf26a7ac488164f1e63e4b5dbf4e2f205b74689e6e37e7d307acd1593c1848672d65acc87e5207055bb1f69a71d71302278d06599b54a6e87fbb234d61a81d0a619d1c958673b8de4a27212288e4a hp (by decide +kernel)


set_option maxRecDepth 8000 in
theorem finite6_45 (n : ℕ) (hp : (2*n+1).Prime) (lower : 6 ≤ n)
    (upper : n ≤ 45) : goal n := by
  interval_cases n
  · exact case6 hp
  · exact ((by decide : ¬ Nat.Prime 15) hp).elim
  · exact case8 hp
  · exact case9 hp
  · exact ((by decide : ¬ Nat.Prime 21) hp).elim
  · exact case11 hp
  · exact ((by decide : ¬ Nat.Prime 25) hp).elim
  · exact ((by decide : ¬ Nat.Prime 27) hp).elim
  · exact case14 hp
  · exact case15 hp
  · exact ((by decide : ¬ Nat.Prime 33) hp).elim
  · exact ((by decide : ¬ Nat.Prime 35) hp).elim
  · exact case18 hp
  · exact ((by decide : ¬ Nat.Prime 39) hp).elim
  · exact case20 hp
  · exact case21 hp
  · exact ((by decide : ¬ Nat.Prime 45) hp).elim
  · exact case23 hp
  · exact ((by decide : ¬ Nat.Prime 49) hp).elim
  · exact ((by decide : ¬ Nat.Prime 51) hp).elim
  · exact case26 hp
  · exact ((by decide : ¬ Nat.Prime 55) hp).elim
  · exact ((by decide : ¬ Nat.Prime 57) hp).elim
  · exact case29 hp
  · exact case30 hp
  · exact ((by decide : ¬ Nat.Prime 63) hp).elim
  · exact ((by decide : ¬ Nat.Prime 65) hp).elim
  · exact case33 hp
  · exact ((by decide : ¬ Nat.Prime 69) hp).elim
  · exact case35 hp
  · exact case36 hp
  · exact ((by decide : ¬ Nat.Prime 75) hp).elim
  · exact ((by decide : ¬ Nat.Prime 77) hp).elim
  · exact case39 hp
  · exact ((by decide : ¬ Nat.Prime 81) hp).elim
  · exact case41 hp
  · exact ((by decide : ¬ Nat.Prime 85) hp).elim
  · exact ((by decide : ¬ Nat.Prime 87) hp).elim
  · exact case44 hp
  · exact ((by decide : ¬ Nat.Prime 91) hp).elim

set_option maxRecDepth 8000 in
theorem finite46_85 (n : ℕ) (hp : (2*n+1).Prime) (lower : 46 ≤ n)
    (upper : n ≤ 85) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 93) hp).elim
  · exact ((by decide : ¬ Nat.Prime 95) hp).elim
  · exact case48 hp
  · exact ((by decide : ¬ Nat.Prime 99) hp).elim
  · exact case50 hp
  · exact case51 hp
  · exact ((by decide : ¬ Nat.Prime 105) hp).elim
  · exact case53 hp
  · exact case54 hp
  · exact ((by decide : ¬ Nat.Prime 111) hp).elim
  · exact case56 hp
  · exact ((by decide : ¬ Nat.Prime 115) hp).elim
  · exact ((by decide : ¬ Nat.Prime 117) hp).elim
  · exact ((by decide : ¬ Nat.Prime 119) hp).elim
  · exact ((by decide : ¬ Nat.Prime 121) hp).elim
  · exact ((by decide : ¬ Nat.Prime 123) hp).elim
  · exact ((by decide : ¬ Nat.Prime 125) hp).elim
  · exact case63 hp
  · exact ((by decide : ¬ Nat.Prime 129) hp).elim
  · exact case65 hp
  · exact ((by decide : ¬ Nat.Prime 133) hp).elim
  · exact ((by decide : ¬ Nat.Prime 135) hp).elim
  · exact case68 hp
  · exact case69 hp
  · exact ((by decide : ¬ Nat.Prime 141) hp).elim
  · exact ((by decide : ¬ Nat.Prime 143) hp).elim
  · exact ((by decide : ¬ Nat.Prime 145) hp).elim
  · exact ((by decide : ¬ Nat.Prime 147) hp).elim
  · exact case74 hp
  · exact case75 hp
  · exact ((by decide : ¬ Nat.Prime 153) hp).elim
  · exact ((by decide : ¬ Nat.Prime 155) hp).elim
  · exact case78 hp
  · exact ((by decide : ¬ Nat.Prime 159) hp).elim
  · exact ((by decide : ¬ Nat.Prime 161) hp).elim
  · exact case81 hp
  · exact ((by decide : ¬ Nat.Prime 165) hp).elim
  · exact case83 hp
  · exact ((by decide : ¬ Nat.Prime 169) hp).elim
  · exact ((by decide : ¬ Nat.Prime 171) hp).elim

set_option maxRecDepth 8000 in
theorem finite86_125 (n : ℕ) (hp : (2*n+1).Prime) (lower : 86 ≤ n)
    (upper : n ≤ 125) : goal n := by
  interval_cases n
  · exact case86 hp
  · exact ((by decide : ¬ Nat.Prime 175) hp).elim
  · exact ((by decide : ¬ Nat.Prime 177) hp).elim
  · exact case89 hp
  · exact case90 hp
  · exact ((by decide : ¬ Nat.Prime 183) hp).elim
  · exact ((by decide : ¬ Nat.Prime 185) hp).elim
  · exact ((by decide : ¬ Nat.Prime 187) hp).elim
  · exact ((by decide : ¬ Nat.Prime 189) hp).elim
  · exact case95 hp
  · exact case96 hp
  · exact ((by decide : ¬ Nat.Prime 195) hp).elim
  · exact case98 hp
  · exact case99 hp
  · exact ((by decide : ¬ Nat.Prime 201) hp).elim
  · exact ((by decide : ¬ Nat.Prime 203) hp).elim
  · exact ((by decide : ¬ Nat.Prime 205) hp).elim
  · exact ((by decide : ¬ Nat.Prime 207) hp).elim
  · exact ((by decide : ¬ Nat.Prime 209) hp).elim
  · exact case105 hp
  · exact ((by decide : ¬ Nat.Prime 213) hp).elim
  · exact ((by decide : ¬ Nat.Prime 215) hp).elim
  · exact ((by decide : ¬ Nat.Prime 217) hp).elim
  · exact ((by decide : ¬ Nat.Prime 219) hp).elim
  · exact ((by decide : ¬ Nat.Prime 221) hp).elim
  · exact case111 hp
  · exact ((by decide : ¬ Nat.Prime 225) hp).elim
  · exact case113 hp
  · exact case114 hp
  · exact ((by decide : ¬ Nat.Prime 231) hp).elim
  · exact case116 hp
  · exact ((by decide : ¬ Nat.Prime 235) hp).elim
  · exact ((by decide : ¬ Nat.Prime 237) hp).elim
  · exact case119 hp
  · exact case120 hp
  · exact ((by decide : ¬ Nat.Prime 243) hp).elim
  · exact ((by decide : ¬ Nat.Prime 245) hp).elim
  · exact ((by decide : ¬ Nat.Prime 247) hp).elim
  · exact ((by decide : ¬ Nat.Prime 249) hp).elim
  · exact case125 hp

set_option maxRecDepth 8000 in
theorem finite126_165 (n : ℕ) (hp : (2*n+1).Prime) (lower : 126 ≤ n)
    (upper : n ≤ 165) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 253) hp).elim
  · exact ((by decide : ¬ Nat.Prime 255) hp).elim
  · exact case128 hp
  · exact ((by decide : ¬ Nat.Prime 259) hp).elim
  · exact ((by decide : ¬ Nat.Prime 261) hp).elim
  · exact case131 hp
  · exact ((by decide : ¬ Nat.Prime 265) hp).elim
  · exact ((by decide : ¬ Nat.Prime 267) hp).elim
  · exact case134 hp
  · exact case135 hp
  · exact ((by decide : ¬ Nat.Prime 273) hp).elim
  · exact ((by decide : ¬ Nat.Prime 275) hp).elim
  · exact case138 hp
  · exact ((by decide : ¬ Nat.Prime 279) hp).elim
  · exact case140 hp
  · exact case141 hp
  · exact ((by decide : ¬ Nat.Prime 285) hp).elim
  · exact ((by decide : ¬ Nat.Prime 287) hp).elim
  · exact ((by decide : ¬ Nat.Prime 289) hp).elim
  · exact ((by decide : ¬ Nat.Prime 291) hp).elim
  · exact case146 hp
  · exact ((by decide : ¬ Nat.Prime 295) hp).elim
  · exact ((by decide : ¬ Nat.Prime 297) hp).elim
  · exact ((by decide : ¬ Nat.Prime 299) hp).elim
  · exact ((by decide : ¬ Nat.Prime 301) hp).elim
  · exact ((by decide : ¬ Nat.Prime 303) hp).elim
  · exact ((by decide : ¬ Nat.Prime 305) hp).elim
  · exact case153 hp
  · exact ((by decide : ¬ Nat.Prime 309) hp).elim
  · exact case155 hp
  · exact case156 hp
  · exact ((by decide : ¬ Nat.Prime 315) hp).elim
  · exact case158 hp
  · exact ((by decide : ¬ Nat.Prime 319) hp).elim
  · exact ((by decide : ¬ Nat.Prime 321) hp).elim
  · exact ((by decide : ¬ Nat.Prime 323) hp).elim
  · exact ((by decide : ¬ Nat.Prime 325) hp).elim
  · exact ((by decide : ¬ Nat.Prime 327) hp).elim
  · exact ((by decide : ¬ Nat.Prime 329) hp).elim
  · exact case165 hp

set_option maxRecDepth 8000 in
theorem finite166_205 (n : ℕ) (hp : (2*n+1).Prime) (lower : 166 ≤ n)
    (upper : n ≤ 205) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 333) hp).elim
  · exact ((by decide : ¬ Nat.Prime 335) hp).elim
  · exact case168 hp
  · exact ((by decide : ¬ Nat.Prime 339) hp).elim
  · exact ((by decide : ¬ Nat.Prime 341) hp).elim
  · exact ((by decide : ¬ Nat.Prime 343) hp).elim
  · exact ((by decide : ¬ Nat.Prime 345) hp).elim
  · exact case173 hp
  · exact case174 hp
  · exact ((by decide : ¬ Nat.Prime 351) hp).elim
  · exact case176 hp
  · exact ((by decide : ¬ Nat.Prime 355) hp).elim
  · exact ((by decide : ¬ Nat.Prime 357) hp).elim
  · exact case179 hp
  · exact ((by decide : ¬ Nat.Prime 361) hp).elim
  · exact ((by decide : ¬ Nat.Prime 363) hp).elim
  · exact ((by decide : ¬ Nat.Prime 365) hp).elim
  · exact case183 hp
  · exact ((by decide : ¬ Nat.Prime 369) hp).elim
  · exact ((by decide : ¬ Nat.Prime 371) hp).elim
  · exact case186 hp
  · exact ((by decide : ¬ Nat.Prime 375) hp).elim
  · exact ((by decide : ¬ Nat.Prime 377) hp).elim
  · exact case189 hp
  · exact ((by decide : ¬ Nat.Prime 381) hp).elim
  · exact case191 hp
  · exact ((by decide : ¬ Nat.Prime 385) hp).elim
  · exact ((by decide : ¬ Nat.Prime 387) hp).elim
  · exact case194 hp
  · exact ((by decide : ¬ Nat.Prime 391) hp).elim
  · exact ((by decide : ¬ Nat.Prime 393) hp).elim
  · exact ((by decide : ¬ Nat.Prime 395) hp).elim
  · exact case198 hp
  · exact ((by decide : ¬ Nat.Prime 399) hp).elim
  · exact case200 hp
  · exact ((by decide : ¬ Nat.Prime 403) hp).elim
  · exact ((by decide : ¬ Nat.Prime 405) hp).elim
  · exact ((by decide : ¬ Nat.Prime 407) hp).elim
  · exact case204 hp
  · exact ((by decide : ¬ Nat.Prime 411) hp).elim

set_option maxRecDepth 8000 in
theorem finite206_245 (n : ℕ) (hp : (2*n+1).Prime) (lower : 206 ≤ n)
    (upper : n ≤ 245) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 413) hp).elim
  · exact ((by decide : ¬ Nat.Prime 415) hp).elim
  · exact ((by decide : ¬ Nat.Prime 417) hp).elim
  · exact case209 hp
  · exact case210 hp
  · exact ((by decide : ¬ Nat.Prime 423) hp).elim
  · exact ((by decide : ¬ Nat.Prime 425) hp).elim
  · exact ((by decide : ¬ Nat.Prime 427) hp).elim
  · exact ((by decide : ¬ Nat.Prime 429) hp).elim
  · exact case215 hp
  · exact case216 hp
  · exact ((by decide : ¬ Nat.Prime 435) hp).elim
  · exact ((by decide : ¬ Nat.Prime 437) hp).elim
  · exact case219 hp
  · exact ((by decide : ¬ Nat.Prime 441) hp).elim
  · exact case221 hp
  · exact ((by decide : ¬ Nat.Prime 445) hp).elim
  · exact ((by decide : ¬ Nat.Prime 447) hp).elim
  · exact case224 hp
  · exact ((by decide : ¬ Nat.Prime 451) hp).elim
  · exact ((by decide : ¬ Nat.Prime 453) hp).elim
  · exact ((by decide : ¬ Nat.Prime 455) hp).elim
  · exact case228 hp
  · exact ((by decide : ¬ Nat.Prime 459) hp).elim
  · exact case230 hp
  · exact case231 hp
  · exact ((by decide : ¬ Nat.Prime 465) hp).elim
  · exact case233 hp
  · exact ((by decide : ¬ Nat.Prime 469) hp).elim
  · exact ((by decide : ¬ Nat.Prime 471) hp).elim
  · exact ((by decide : ¬ Nat.Prime 473) hp).elim
  · exact ((by decide : ¬ Nat.Prime 475) hp).elim
  · exact ((by decide : ¬ Nat.Prime 477) hp).elim
  · exact case239 hp
  · exact ((by decide : ¬ Nat.Prime 481) hp).elim
  · exact ((by decide : ¬ Nat.Prime 483) hp).elim
  · exact ((by decide : ¬ Nat.Prime 485) hp).elim
  · exact case243 hp
  · exact ((by decide : ¬ Nat.Prime 489) hp).elim
  · exact case245 hp

set_option maxRecDepth 8000 in
theorem finite246_285 (n : ℕ) (hp : (2*n+1).Prime) (lower : 246 ≤ n)
    (upper : n ≤ 285) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 493) hp).elim
  · exact ((by decide : ¬ Nat.Prime 495) hp).elim
  · exact ((by decide : ¬ Nat.Prime 497) hp).elim
  · exact case249 hp
  · exact ((by decide : ¬ Nat.Prime 501) hp).elim
  · exact case251 hp
  · exact ((by decide : ¬ Nat.Prime 505) hp).elim
  · exact ((by decide : ¬ Nat.Prime 507) hp).elim
  · exact case254 hp
  · exact ((by decide : ¬ Nat.Prime 511) hp).elim
  · exact ((by decide : ¬ Nat.Prime 513) hp).elim
  · exact ((by decide : ¬ Nat.Prime 515) hp).elim
  · exact ((by decide : ¬ Nat.Prime 517) hp).elim
  · exact ((by decide : ¬ Nat.Prime 519) hp).elim
  · exact case260 hp
  · exact case261 hp
  · exact ((by decide : ¬ Nat.Prime 525) hp).elim
  · exact ((by decide : ¬ Nat.Prime 527) hp).elim
  · exact ((by decide : ¬ Nat.Prime 529) hp).elim
  · exact ((by decide : ¬ Nat.Prime 531) hp).elim
  · exact ((by decide : ¬ Nat.Prime 533) hp).elim
  · exact ((by decide : ¬ Nat.Prime 535) hp).elim
  · exact ((by decide : ¬ Nat.Prime 537) hp).elim
  · exact ((by decide : ¬ Nat.Prime 539) hp).elim
  · exact case270 hp
  · exact ((by decide : ¬ Nat.Prime 543) hp).elim
  · exact ((by decide : ¬ Nat.Prime 545) hp).elim
  · exact case273 hp
  · exact ((by decide : ¬ Nat.Prime 549) hp).elim
  · exact ((by decide : ¬ Nat.Prime 551) hp).elim
  · exact ((by decide : ¬ Nat.Prime 553) hp).elim
  · exact ((by decide : ¬ Nat.Prime 555) hp).elim
  · exact case278 hp
  · exact ((by decide : ¬ Nat.Prime 559) hp).elim
  · exact ((by decide : ¬ Nat.Prime 561) hp).elim
  · exact case281 hp
  · exact ((by decide : ¬ Nat.Prime 565) hp).elim
  · exact ((by decide : ¬ Nat.Prime 567) hp).elim
  · exact case284 hp
  · exact case285 hp

set_option maxRecDepth 8000 in
theorem finite286_325 (n : ℕ) (hp : (2*n+1).Prime) (lower : 286 ≤ n)
    (upper : n ≤ 325) : goal n := by
  interval_cases n
  · exact ((by decide : ¬ Nat.Prime 573) hp).elim
  · exact ((by decide : ¬ Nat.Prime 575) hp).elim
  · exact case288 hp
  · exact ((by decide : ¬ Nat.Prime 579) hp).elim
  · exact ((by decide : ¬ Nat.Prime 581) hp).elim
  · exact ((by decide : ¬ Nat.Prime 583) hp).elim
  · exact ((by decide : ¬ Nat.Prime 585) hp).elim
  · exact case293 hp
  · exact ((by decide : ¬ Nat.Prime 589) hp).elim
  · exact ((by decide : ¬ Nat.Prime 591) hp).elim
  · exact case296 hp
  · exact ((by decide : ¬ Nat.Prime 595) hp).elim
  · exact ((by decide : ¬ Nat.Prime 597) hp).elim
  · exact case299 hp
  · exact case300 hp
  · exact ((by decide : ¬ Nat.Prime 603) hp).elim
  · exact ((by decide : ¬ Nat.Prime 605) hp).elim
  · exact case303 hp
  · exact ((by decide : ¬ Nat.Prime 609) hp).elim
  · exact ((by decide : ¬ Nat.Prime 611) hp).elim
  · exact case306 hp
  · exact ((by decide : ¬ Nat.Prime 615) hp).elim
  · exact case308 hp
  · exact case309 hp
  · exact ((by decide : ¬ Nat.Prime 621) hp).elim
  · exact ((by decide : ¬ Nat.Prime 623) hp).elim
  · exact ((by decide : ¬ Nat.Prime 625) hp).elim
  · exact ((by decide : ¬ Nat.Prime 627) hp).elim
  · exact ((by decide : ¬ Nat.Prime 629) hp).elim
  · exact case315 hp
  · exact ((by decide : ¬ Nat.Prime 633) hp).elim
  · exact ((by decide : ¬ Nat.Prime 635) hp).elim
  · exact ((by decide : ¬ Nat.Prime 637) hp).elim
  · exact ((by decide : ¬ Nat.Prime 639) hp).elim
  · exact case320 hp
  · exact case321 hp
  · exact ((by decide : ¬ Nat.Prime 645) hp).elim
  · exact case323 hp
  · exact ((by decide : ¬ Nat.Prime 649) hp).elim
  · exact ((by decide : ¬ Nat.Prime 651) hp).elim

set_option maxRecDepth 8000 in
theorem finite326_337 (n : ℕ) (hp : (2*n+1).Prime) (lower : 326 ≤ n)
    (upper : n ≤ 337) : goal n := by
  interval_cases n
  · exact case326 hp
  · exact ((by decide : ¬ Nat.Prime 655) hp).elim
  · exact ((by decide : ¬ Nat.Prime 657) hp).elim
  · exact case329 hp
  · exact case330 hp
  · exact ((by decide : ¬ Nat.Prime 663) hp).elim
  · exact ((by decide : ¬ Nat.Prime 665) hp).elim
  · exact ((by decide : ¬ Nat.Prime 667) hp).elim
  · exact ((by decide : ¬ Nat.Prime 669) hp).elim
  · exact ((by decide : ¬ Nat.Prime 671) hp).elim
  · exact case336 hp
  · exact ((by decide : ¬ Nat.Prime 675) hp).elim

set_option maxRecDepth 8000 in
theorem finite (n : ℕ) (hp : (2*n+1).Prime) (hn : 11 < 2*n+1) (bound : 2*n+1 < 676) : goal n := by
  by_cases h6 : n ≤ 45
  · exact finite6_45 n hp (by omega) h6
  by_cases h46 : n ≤ 85
  · exact finite46_85 n hp (by omega) h46
  by_cases h86 : n ≤ 125
  · exact finite86_125 n hp (by omega) h86
  by_cases h126 : n ≤ 165
  · exact finite126_165 n hp (by omega) h126
  by_cases h166 : n ≤ 205
  · exact finite166_205 n hp (by omega) h166
  by_cases h206 : n ≤ 245
  · exact finite206_245 n hp (by omega) h206
  by_cases h246 : n ≤ 285
  · exact finite246_285 n hp (by omega) h246
  by_cases h286 : n ≤ 325
  · exact finite286_325 n hp (by omega) h286
  exact finite326_337 n hp (by omega) (by omega)

end QuadraticCircleFast

theorem OMA.solution : type_of% @OMA.S_oeis_a229141.main := by
  intro n hp hn
  by_cases hsmall : 2*n+1 < 676
  · exact QuadraticCircleFast.finite n hp hn hsmall
  let p := 2*n+1
  let _ : Fact p.Prime := ⟨hp⟩
  have hpLarge : 676 ≤ p := by dsimp [p]; omega
  have hn0 : 0 < n := by omega
  let R := A229141Mix.arc p n
  have ht0 : 0 < p.sqrt+3 := by omega
  have hout (x : Fin n) : 4*(p.sqrt+3) ≤ (DirRotate.outN R x).card :=
    A229141Mix.out_degree p n hpLarge rfl x
  have hin (x : Fin n) : 4*(p.sqrt+3) ≤ (DirRotate.inN R x).card :=
    A229141Mix.in_degree p n hpLarge rfl x
  have hmix : DirRotate.Mixing R (p.sqrt+3) := by
    intro X Y hX hY
    exact A229141Mix.arc_mix p n hpLarge rfl X Y hX hY
  obtain ⟨σ,hσ⟩ := DirRotate.finHamilton R hn0 ht0 hout hin hmix
  refine ⟨σ,?_⟩
  intro k
  simpa only [OMA.S_oeis_a229141.val] using (A229141Mix.arc_jacobi p n _ _).mp (hσ k)
