import OMAStatements.S_oeis_a152139

/- The single-word binary period theorem is proved inside this reduction.
The two distinct words with no proper self-borders are constructed by placing
the maximal cross overlaps on disjoint binary alphabets. -/
namespace OMA.R_oeis_a152139_R2
open OMA.S_oeis_a152139

def H1 : Prop := ∀ (m q : ℕ), 0 < m → 4 < q → ∀ x y : Fin m → Fin q, x ≠ y →
  (∃ i : Fin m, cor x y i=true ∨ cor y x i=true) →
  (let bordered := fun w : Fin m → Fin q => ∃ i : Fin m, 0 < i.val ∧ cor w w i=true
   (bordered x ∧ ¬bordered y) ∨ (¬bordered x ∧ bordered y)) →
  ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b=corMat x y

def H2 : Prop := ∀ (m q : ℕ), 0 < m → 4 < q → ∀ x y : Fin m → Fin q, x ≠ y →
  (∃ i : Fin m, cor x y i=true ∨ cor y x i=true) →
  (let bordered := fun w : Fin m → Fin q => ∃ i : Fin m, 0 < i.val ∧ cor w w i=true
   bordered x ∧ bordered y) →
  ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b=corMat x y

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152139.main := by
  classical
  intro mixed both m q hm hq
  let Over {α : Type} (m t : ℕ) (x y : ℕ → α) : Prop :=
    ∀ j < t, x (m-t+j) = y j
  let Plain {α : Type} (m : ℕ) (x : ℕ → α) : Prop :=
    ∀ t, 0 < t → t < m → ¬ Over m t x x
  have inside {α : Type} {x y : ℕ → α} {m k t : ℕ}
      (hk : k ≤ m) (ht : t ≤ k) (top : Over m k x y) :
      Over m t x y ↔ Over k t y y := by
    have eq (j : ℕ) (hj : j < t) : x (m-t+j) = y (k-t+j) := by
      rw [show m-t+j = m-k+(k-t+j) by omega]
      exact top _ (by omega)
    exact ⟨fun h j hj => (eq j hj).symm.trans (h j hj),
      fun h j hj => (eq j hj).trans (h j hj)⟩
  have crossing {α : Type} {x y : ℕ → α} {m u v : ℕ}
      (hu : u < m) (hv : v < m) (xy : Over m u x y) (yx : Over m v y x)
      (plain : Plain m x) : u+v ≤ m := by
    by_contra! big
    apply plain (u+v-m) (by omega) (by omega)
    intro j hj
    have e := xy (m-v+j) (by omega)
    rw [yx j (by omega)] at e
    rw [show m-(u+v-m)+j = m-u+(m-v+j) by omega]
    exact e
  let BinaryPeriods (α : Type) : Prop :=
    ∀ k, 0 < k → ∀ y : ℕ → α, ∃ b : ℕ → Bool,
      ∀ t ≤ k, Over k t b b ↔ Over k t y y
  let Block (tag : Bool) (cut : ℕ) (first last : ℕ → Bool) (j : ℕ) : Bool × Bool :=
    if j < cut then (tag, first j) else (!tag, last (j-cut))
  have block_plain (tag : Bool) {m cut : ℕ} (hc : 0 < cut) (hm : cut < m)
      (a b : ℕ → Bool) : Plain m (Block tag cut a b) := by
    intro t ht tm h
    let j := cut-(m-t)
    have ja : j < t := by dsimp [j]; omega
    have jb : j < cut := by dsimp [j]; omega
    have jc : ¬ m-t+j < cut := by dsimp [j]; omega
    have e := congrArg Prod.fst (h j ja)
    simp only [Block, if_pos jb, if_neg jc] at e
    cases tag <;> contradiction
  have block_cross (tag : Bool) {m i j t : ℕ} (fit : i+j ≤ m) (tmax : t ≤ m)
      (hj : j < m) (a b c d : ℕ → Bool) :
      Over m t (Block tag (m-i) a b) (Block (!tag) (m-j) c d) ↔
      t ≤ i ∧ Over i t b c := by
    by_cases ht : t ≤ i
    · simp only [ht, true_and]
      have point (l : ℕ) (hl : l < t) :
          (Block tag (m-i) a b (m-t+l) = Block (!tag) (m-j) c d l) ↔ b (i-t+l) = c l := by
        simp only [Block, if_neg (show ¬ m-t+l < m-i by omega),
          if_pos (show l < m-j by omega), Prod.mk.injEq, true_and]
        rw [show m-t+l-(m-i)=i-t+l by omega]
      exact ⟨fun h l hl => (point l hl).mp (h l hl), fun h l hl => (point l hl).mpr (h l hl)⟩
    · simp only [ht, false_and, iff_false]
      intro h
      have e := congrArg Prod.fst (h 0 (by omega))
      simp only [Nat.add_zero, Block, if_pos (show m-t < m-i by omega),
        if_pos (show 0 < m-j by omega)] at e
      cases tag <;> contradiction
  have channel {α : Type} (binary : BinaryPeriods α) {m k : ℕ} {x y : ℕ → α}
      (hk : k ≤ m) (top : Over m k x y) (maximal : ∀ t ≤ m, Over m t x y → t ≤ k) :
      ∃ b c : ℕ → Bool, ∀ t ≤ m,
        (t ≤ max 1 k ∧ Over (max 1 k) t b c) ↔ Over m t x y := by
    by_cases h : k=0
    · subst k
      refine ⟨fun _ => false,fun _ => true,?_⟩
      intro t ht
      constructor
      · intro ⟨_,e⟩
        by_cases z : t=0
        · subst t; intro l hl; omega
        · exact False.elim (Bool.false_ne_true (e 0 (by omega)))
      · intro e
        have z := maximal t ht e
        have z' : t=0 := by omega
        subst t
        exact ⟨by omega,fun l hl => by omega⟩
    · obtain ⟨b,periods⟩ := binary k (by omega) y
      refine ⟨b,b,?_⟩
      rw [max_eq_right (show 1 ≤ k by omega)]
      intro t ht
      constructor
      · rintro ⟨tk,e⟩
        exact (inside hk tk top).mpr ((periods t tk).mp e)
      · intro e
        have tk := maximal t ht e
        exact ⟨tk,(periods t tk).mpr ((inside hk tk top).mp e)⟩
  have construct {α : Type} (binary : BinaryPeriods α) {m : ℕ} (hm : 2 ≤ m)
      {x y : ℕ → α} (distinct : ¬Over m m x y) (px : Plain m x) :
      ∃ a b : ℕ → Bool × Bool, Plain m a ∧ Plain m b ∧
        (∀ t ≤ m, Over m t a b ↔ Over m t x y) ∧
        (∀ t ≤ m, Over m t b a ↔ Over m t y x) := by
    classical
    let u := Nat.findGreatest (fun t => Over m t x y) m
    let v := Nat.findGreatest (fun t => Over m t y x) m
    have umax : ∀ t ≤ m, Over m t x y → t ≤ u := fun _ h e => Nat.le_findGreatest h e
    have vmax : ∀ t ≤ m, Over m t y x → t ≤ v := fun _ h e => Nat.le_findGreatest h e
    have ut : Over m u x y := Nat.findGreatest_spec (P:=fun t => Over m t x y) (m:=0) (by omega) (by intro l hl; omega)
    have vt : Over m v y x := Nat.findGreatest_spec (P:=fun t => Over m t y x) (m:=0) (by omega) (by intro l hl; omega)
    have ul : u ≤ m := Nat.findGreatest_le _
    have vl : v ≤ m := Nat.findGreatest_le _
    have u' : u < m := lt_of_le_of_ne ul (fun e => distinct (e ▸ ut))
    have v' : v < m := by
      apply lt_of_le_of_ne vl
      intro e
      have rev : Over m m y x := e ▸ vt
      apply distinct
      intro j hj
      simpa using (rev j hj).symm
    have fit := crossing u' v' ut vt px
    let i := max 1 u
    let j := max 1 v
    have ij : i+j ≤ m := by dsimp [i,j]; omega
    obtain ⟨b,c,hbc⟩ := channel binary ul ut umax
    obtain ⟨d,a,hda⟩ := channel binary vl vt vmax
    refine ⟨Block false (m-i) a b,Block true (m-j) c d,
      block_plain _ (by dsimp [i]; omega) (by dsimp [i]; omega) _ _,
      block_plain _ (by dsimp [j]; omega) (by dsimp [j]; omega) _ _,?_,?_⟩
    · intro t ht
      exact (block_cross false ij ht (by dsimp [j]; omega) a b c d).trans (hbc t ht)
    · intro t ht
      exact (block_cross true (i:=j) (j:=i) (by omega) ht (by dsimp [i]; omega) c d a b).trans (hda t ht)
  let cutWord {α : Type} (m : ℕ) (x : ℕ → α) : Fin m → α := fun i => x i
  have officialOverlap {m q : ℕ} (x y : ℕ → Fin q) (i : Fin m) :
      cor (cutWord m x) (cutWord m y) i = true ↔ Over m (m-i.val) x y := by
    unfold cor
    rw [decide_eq_true_eq]
    have shift : m-(m-i.val) = i.val := by omega
    constructor
    · intro hit j hj
      rw [shift]
      exact hit ⟨j,by omega⟩ ⟨i.val+j,by omega⟩ rfl
    · intro h j k hk
      change x k.val = y j.val
      rw [hk,← shift]
      exact h j.val (by omega)
  have sameCor {m q r : ℕ} {a b : ℕ → Fin r} {x y : ℕ → Fin q}
      (matchLen : ∀ t ≤ m, Over m t a b ↔ Over m t x y) :
      cor (cutWord m a) (cutWord m b) = cor (cutWord m x) (cutWord m y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact (officialOverlap a b i).trans ((matchLen _ (by omega)).trans (officialOverlap x y i).symm)
  have samePlain {α β : Type} {m : ℕ} {x : ℕ → α} {y : ℕ → β}
      (px : Plain m x) (py : Plain m y) (t : ℕ) (ht : t ≤ m) :
      Over m t x x ↔ Over m t y y := by
    rcases eq_or_lt_of_le ht with h | h
    · subst t; simp [Over]
    · by_cases zero : t=0
      · subst t; simp [Over]
      · exact iff_of_false (px t (by omega) h) (py t (by omega) h)
  have overMap {α β : Type} (e : α ↪ β) (x y : ℕ → α) (m t : ℕ) :
      Over m t (e ∘ x) (e ∘ y) ↔ Over m t x y :=
    ⟨fun h j hj => e.injective (h j hj),fun h j hj => congrArg e (h j hj)⟩
  let OfficialPlain {m q : ℕ} (x : Fin m → Fin q) : Prop :=
    ∀ i : Fin m, 0 < i.val → cor x x i = false
  have liftPlain {m q : ℕ} (x : ℕ → Fin q) (plain : OfficialPlain (cutWord m x)) :
      Plain m x := by
    intro t ht tm e
    let i : Fin m := ⟨m-t,by omega⟩
    have hit := (officialOverlap x x i).mpr (by simpa [i, show m-(m-t)=t by omega] using e)
    rw [plain i (by dsimp [i]; omega)] at hit
    contradiction
  have core {m q : ℕ} (hm : 2 ≤ m) (binary : BinaryPeriods (Fin q))
      (x y : ℕ → Fin q) (diff : cutWord m x ≠ cutWord m y)
      (hx : OfficialPlain (cutWord m x)) (hy : OfficialPlain (cutWord m y)) :
      ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b = corMat (cutWord m x) (cutWord m y) := by
    have ne : ¬Over m m x y := by
      intro h
      exact diff (funext fun j => by simpa [cutWord] using h j.val j.isLt)
    obtain ⟨a,b,pa,pb,ab,ba⟩ := construct binary hm ne (liftPlain x hx)
    let e : (Bool × Bool) ↪ Fin 4 := (Fintype.equivOfCardEq (by decide)).toEmbedding
    have aa := sameCor (m:=m) (fun t ht => (overMap e a a m t).trans (samePlain pa (liftPlain x hx) t ht))
    have bb := sameCor (m:=m) (fun t ht => (overMap e b b m t).trans (samePlain pb (liftPlain y hy) t ht))
    have cross := sameCor (m:=m) (fun t ht => (overMap e a b m t).trans (ab t ht))
    have rev := sameCor (m:=m) (fun t ht => (overMap e b a m t).trans (ba t ht))
    refine ⟨_,_,?_,Prod.ext aa (Prod.ext cross (Prod.ext rev bb))⟩
    intro he
    apply ne
    apply (ab m le_rfl).mp
    intro j hj
    have eq := congrFun he (⟨j,hj⟩ : Fin m)
    simpa only [Nat.sub_self, Nat.zero_add] using e.injective eq
  have official {m q : ℕ} (binary : BinaryPeriods (Fin q)) (x y : Fin m → Fin q)
      (diff : x ≠ y) (px : OfficialPlain x) (py : OfficialPlain y) :
      ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b = corMat x y := by
    by_cases hm : 2 ≤ m
    · let expand (z : Fin m → Fin q) (i : ℕ) := z ⟨i%m,Nat.mod_lt _ (by omega)⟩
      have iden (z : Fin m → Fin q) : cutWord m (expand z)=z := by
        funext i
        apply congrArg z
        exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact (iden x) ▸ (iden y) ▸ core hm binary (expand x) (expand y)
        (by simpa only [iden] using diff) (by rwa [iden]) (by rwa [iden])
    · interval_cases m
      · exact False.elim (diff (Subsingleton.elim _ _))
      · have val : x 0 ≠ y 0 := fun eq => diff (funext fun i => by fin_cases i; exact eq)
        refine ⟨fun _ => 0,fun _ => 1,fun eq => (by decide : (0 : Fin 4) ≠ 1) (congrFun eq 0),?_⟩
        have only (i : Fin 1) : i=0 := Subsingleton.elim _ _
        simp [corMat,cor, funext_iff, Fin.forall_fin_one, val, Ne.symm val]
  let Shift {α : Type} (n p : ℕ) (x : ℕ → α) := ∀ j, j+p < n → x (j+p) = x j
  let Cycle {α : Type} (p q : ℕ) (x : ℕ → α) := ∀ j < p, x ((j+q)%p) = x j
  let rep {α : Type} (p : ℕ) (x : ℕ → α) (i : ℕ) := x (i%p)
  have shift_over {α : Type} {x : ℕ → α} {n p : ℕ} (h : p ≤ n) :
      Shift n p x ↔ Over n (n-p) x x := by
    have eq : n-(n-p)=p := by omega
    constructor
    · intro s j hj; simpa [eq, Nat.add_comm] using s j (by omega)
    · intro b j hj; simpa [eq, Nat.add_comm] using b j (by omega)
  have repeat_prefix {α : Type} {n p : ℕ} {x : ℕ → α} (hp : 0 < p) (hs : Shift n p x)
      (i : ℕ) (hi : i < n) : x i = rep p x i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < p
      · simp [rep, Nat.mod_eq_of_lt small]
      · have eq : i-p+p=i := by omega
        have sm := ih (i-p) (by omega) (by omega)
        have rem : (i-p)%p = i%p := by
          nth_rw 2 [← eq]
          simp
        unfold rep at sm ⊢
        exact (eq ▸ hs (i-p) (by omega)).trans (sm.trans (congrArg x rem))
  have cycle_shift {α : Type} {s : ℕ → α} {p q : ℕ} (hp : 0 < p)
      (h : Cycle p q s) (n : ℕ) : Shift n q (rep p s) := by
    intro j _
    simpa [rep, Nat.mod_add_mod] using h (j%p) (Nat.mod_lt _ hp)
  have shift_cycle {α : Type} {s : ℕ → α} {n p q : ℕ} (size : p+q ≤ n)
      (h : Shift n q (rep p s)) : Cycle p q s := by
    intro j hj
    simpa [rep,Nat.mod_eq_of_lt hj] using h j (by omega)
  have opposite_cycle {α : Type} {s : ℕ → α} {p q : ℕ} (hp : 0 < p) (small : q ≤ p)
      (h : Cycle p q s) : Cycle p (p-q) s := by
    intro j hj
    have atBack := h ((j+(p-q))%p) (Nat.mod_lt _ hp)
    rw [Nat.mod_add_mod, show j+(p-q)+q=j+p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj] at atBack
    exact atBack.symm
  have over_congr {α : Type} {a b : ℕ → α} {n t : ℕ} (ht : t ≤ n) (eq : ∀ j < n, a j=b j) :
      Over n t a a ↔ Over n t b b := by
    constructor <;> intro h j hj
    · rw [← eq _ (by omega),← eq _ (by omega)]; exact h j hj
    · rw [eq _ (by omega),eq _ (by omega)]; exact h j hj
  have finish {α β : Type} {x : ℕ → α} {z : ℕ → β} {p k n : ℕ}
      (sz : p+k=n) (sx : Shift n p x) (sz' : Shift n p z)
      (mx : ∀ q, 0 < q → q < p → ¬ Shift n q x)
      (mz : ∀ q, 0 < q → q < p → ¬ Shift n q z)
      (eq : ∀ t ≤ k, Over k t z z ↔ Over k t x x) :
      ∀ t ≤ n, Over n t z z ↔ Over n t x x := by
    intro t ht
    by_cases short : t ≤ k
    · have X : Over n k x x := by simpa [show n-p=k by omega] using (shift_over (by omega : p ≤ n)).mp sx
      have Z : Over n k z z := by simpa [show n-p=k by omega] using (shift_over (by omega : p ≤ n)).mp sz'
      exact (inside (by omega) short Z).trans ((eq t short).trans (inside (by omega) short X).symm)
    · by_cases all : t=n
      · subst t; simp [Over]
      · have lim : n-t ≤ n := by omega
        have transfer := @shift_over _ z n (n-t) lim
        have transfer' := @shift_over _ x n (n-t) lim
        rw [show n-(n-t)=t by omega] at transfer transfer'
        exact iff_of_false (fun h => mz (n-t) (by omega) (by omega) (transfer.mpr h))
          (fun h => mx (n-t) (by omega) (by omega) (transfer'.mpr h))
  have break_symmetry {G : Type} [AddCommGroup G] [DecidableEq G] (r : G) (s : G → Bool) :
      ∃ c : Bool, ∀ q : G, q ≠ 0 →
        ¬ ∀ j : G, (if j+q=r then c else s (j+q))=(if j=r then c else s j) := by
    classical
    by_contra! all
    obtain ⟨q,nq,A⟩ := all false
    obtain ⟨v,nv,B⟩ := all true
    have qr : r+q ≠ r := by simpa using nq
    have vr : r+v ≠ r := by simpa using nv
    have left : s (r+q)=false := by simpa [qr] using A r
    have right : s (r+v)=true := by simpa [vr] using B r
    by_cases z : r+q+v=r
    · have middle := B (r+q)
      simp [z,qr,left] at middle
    · have z' : r+v+q ≠ r := by simpa [add_right_comm] using z
      have middle := B (r+q)
      have back := A (r+v)
      simp only [if_neg z,if_neg qr,left] at middle
      simp only [if_neg z',if_neg vr,right] at back
      rw [add_right_comm] at back
      exact Bool.false_ne_true (middle.symm.trans back)
  have primitive_choice (p : ℕ) (hp : 0 < p) (s : ℕ → Bool) :
      ∃ c : Bool, ∀ q, 0 < q → q < p → ¬ Cycle p q (fun i => if i=p-1 then c else s i) := by
    let _ : NeZero p := ⟨by omega⟩
    let r : Fin p := ⟨p-1,by omega⟩
    obtain ⟨c,kill⟩ := break_symmetry r (fun i => s i.val)
    refine ⟨c,?_⟩
    intro q hq qp rot
    let t : Fin p := ⟨q,qp⟩
    apply kill t (fun e => by have h := congrArg Fin.val e; change q=0 at h; omega)
    intro j
    simpa only [← Fin.val_inj, Fin.val_add, r, t] using rot j.val j.isLt
  have large {α : Type} {x : ℕ → α} {b : ℕ → Bool} {p k n : ℕ}
      (hp : 0 < p) (pk : p ≤ k) (sz : p+k=n) (sx : Shift n p x)
      (mx : ∀ q, 0 < q → q < p → ¬ Shift n q x)
      (eq : ∀ t ≤ k, Over k t b b ↔ Over k t x x) :
      ∃ z : ℕ → Bool, ∀ t ≤ n, Over n t z z ↔ Over n t x x := by
    let z := rep p b
    have pb : Shift k p b :=
      (shift_over pk).mpr ((eq _ (by omega)).mpr ((shift_over pk).mp (fun j hj => sx j (by omega))))
    have equal : ∀ t ≤ k, Over k t z z ↔ Over k t x x := fun t ht =>
      (over_congr ht (fun i hi => (repeat_prefix hp pb i hi).symm)).trans (eq t ht)
    refine ⟨z,finish sz sx (by intro j _; simp [z,rep]) mx ?_ equal⟩
    intro q hq qp period
    have cyclic := shift_cycle (by omega : p+q ≤ n) period
    have transfer (s : ℕ) (sk : s ≤ k) (cy : Cycle p s b) : Shift k s x :=
      (shift_over sk).mpr ((equal _ (by omega)).mp ((shift_over sk).mp (cycle_shift hp cy k)))
    have fwd := transfer q (by omega) cyclic
    have back := transfer (p-q) (by omega) (opposite_cycle hp (by omega) cyclic)
    have source : Cycle p q x := by
      intro j hj
      by_cases small : j+q < p
      · rw [Nat.mod_eq_of_lt small]; exact fwd j (by omega)
      · have rem : (j+q)%p=j+q-p := by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        rw [rem]
        have s := back (j+q-p) (by omega)
        rw [show j+q-p+(p-q)=j by omega] at s
        exact s.symm
    apply mx q hq qp
    intro j hj
    exact (repeat_prefix hp sx _ hj).trans ((cycle_shift hp source n j hj).trans
      (repeat_prefix hp sx j (by omega)).symm)
  have same_prefix {b s : ℕ → Bool} {k p : ℕ} (kp : k < p)
      (eq : ∀ j < k, s j=b j) (t : ℕ) (ht : t ≤ k) :
      Over k t (rep p s) (rep p s) ↔ Over k t b b :=
    over_congr ht (fun j hj => by simpa [rep,Nat.mod_eq_of_lt (show j < p by omega)] using eq j hj)
  have short {α : Type} {x : ℕ → α} {b : ℕ → Bool} {p k n : ℕ}
      (hk : 0 < k) (kp : k < p) (sz : p+k=n) (sx : Shift n p x)
      (mx : ∀ q, 0 < q → q < p → ¬ Shift n q x)
      (eq : ∀ t ≤ k, Over k t b b ↔ Over k t x x) :
      ∃ z : ℕ → Bool, ∀ t ≤ n, Over n t z z ↔ Over n t x x := by
    let base (j : ℕ) := if j < k then b j else !b 0
    obtain ⟨c,kill⟩ := primitive_choice p (by omega) base
    let s (j : ℕ) := if j=p-1 then c else base j
    have pref (j : ℕ) (hj : j < k) : s j=b j := by
      simp [s,base,show j ≠ p-1 by omega,hj]
    have gap (j : ℕ) (lo : k ≤ j) (hi : j < p-1) : s j=(!b 0) := by
      simp [s,base,show j ≠ p-1 by omega,show ¬ j < k by omega]
    have zero : s 0=b 0 := pref 0 hk
    refine ⟨rep p s,finish sz sx (by intro j _; simp [rep]) mx ?_
      (fun t ht => (same_prefix kp pref t ht).trans (eq t ht))⟩
    intro q hq qp period
    by_cases small : q ≤ k
    · have cy : Cycle p q s := shift_cycle (s:=s) (by omega : p+q ≤ n) period
      exact kill q hq qp cy
    · by_cases before : q < p-1
      · have conflict := period 0 (by omega)
        simp only [rep,Nat.zero_add,Nat.mod_eq_of_lt qp,Nat.zero_mod,zero,
          gap q (by omega) before] at conflict
        cases hb : b 0 <;> simp [hb] at conflict
      · have last : q=p-1 := by omega
        have next (j : ℕ) (hj : j < k) : s (j+1)=s j := by
          have step := period (j+1) (by omega)
          rw [show j+1+q=j+p by omega] at step
          simpa [rep,Nat.add_mod_right,Nat.mod_eq_of_lt (show j < p by omega),
            Nat.mod_eq_of_lt (show j+1 < p by omega)] using step.symm
        have chain (i : ℕ) (hi : i ≤ k) : s i=s 0 := by
          induction i with
          | zero => rfl
          | succ i ih => exact (next i (by omega)).trans (ih (by omega))
        have conflict := chain k le_rfl
        rw [zero,gap k le_rfl (by omega)] at conflict
        cases hb : b 0 <;> simp [hb] at conflict
  have binary_periods (α : Type) : BinaryPeriods α := by
    classical
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x
      have ex : ∃ p : ℕ, 0 < p ∧ Shift n p x := ⟨n,hn,fun j hj => by omega⟩
      let p := Nat.find ex
      obtain ⟨hp,shift⟩ := Nat.find_spec ex
      have bound : p ≤ n := Nat.find_min' ex ⟨hn,fun j hj => by omega⟩
      let k := n-p
      have size : p+k=n := by dsimp [k]; omega
      have positive : 0 < p := hp
      have shortest (q : ℕ) (hq : 0 < q) (qp : q < p) : ¬ Shift n q x :=
        fun s => Nat.find_min ex qp ⟨hq,s⟩
      by_cases empty : k=0
      · let z (j : ℕ) := decide (j=0)
        have full : p=n := by omega
        refine ⟨z,finish size shift (fun j hj => by omega) shortest ?_ ?_⟩
        · intro q hq qp h
          have diff := h 0 (by omega)
          simp [z,show q ≠ 0 by omega] at diff
        · intro t ht; have : t=0 := by omega
          simp [this,Over]
      · obtain ⟨b,eq⟩ := ih k (by omega) (by omega) x
        by_cases pk : p ≤ k
        · exact large hp pk size shift shortest eq
        · exact short (by omega) (by omega) size shift shortest eq
  have unbordered_matrix {m q : ℕ} (x y : Fin m → Fin q)
      (h : x ≠ y) (px : OfficialPlain x) (py : OfficialPlain y) :
      ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b = corMat x y :=
    official (binary_periods (Fin q)) x y h px py
  have no_cross {m q : ℕ} (hm : 0 < m) (x y : Fin m → Fin q)
      (xy : ∀ i, cor x y i=false) (yx : ∀ i, cor y x i=false) :
      ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b=corMat x y := by
    classical
    let e : (Bool × Bool) ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
    have create (tag : Bool) (w : Fin m → Fin q) :
        ∃ a : Fin m → Fin 4, cor a a=cor w w ∧ ∀ i, (e.symm (a i)).1=tag := by
      let expanded (i : ℕ) := w ⟨i%m,Nat.mod_lt _ hm⟩
      obtain ⟨v,eq⟩ := binary_periods (Fin q) m hm expanded
      let enc : Bool ↪ Fin 4 := ⟨fun b => e (tag,b),fun _ _ h => congrArg Prod.snd (e.injective h)⟩
      refine ⟨cutWord m (enc ∘ v),?_,fun i => ?_⟩
      swap
      · change (e.symm (e (tag,v i.val))).1=tag
        rw [e.symm_apply_apply]
      have rest : cutWord m expanded=w := by
        funext i; exact congrArg w (Fin.ext (Nat.mod_eq_of_lt i.isLt))
      rw [←rest]
      exact sameCor (fun t ht => (overMap enc v v m t).trans (eq t ht))
    obtain ⟨a,aa,atags⟩ := create false x
    obtain ⟨b,bb,btags⟩ := create true y
    have disjoint (i j : Fin m) : a i ≠ b j := by
      intro eq
      exact Bool.false_ne_true ((atags i).symm.trans ((congrArg (fun l => (e.symm l).1) eq).trans (btags j)))
    have miss (c d : Fin m → Fin 4) (sep : ∀ i j,c i ≠ d j) (i : Fin m) :
        cor c d i=false := by
      unfold cor
      rw [decide_eq_false_iff_not]
      intro h
      apply sep i ⟨0,hm⟩
      exact h ⟨0,hm⟩ i (by simp)
    exact ⟨a,b,fun eq => disjoint ⟨0,hm⟩ ⟨0,hm⟩ (congrFun eq _),Prod.ext aa
      (Prod.ext (funext fun i => (miss a b disjoint i).trans (xy i).symm)
        (Prod.ext (funext fun i => (miss b a (fun j k => (disjoint k j).symm) i).trans (yx i).symm) bb))⟩
  have mono_attained {m q : ℕ} (hq : 4 ≤ q) :
      attained m 4 ⊆ attained m q := by
    let e : Fin 4 ↪ Fin q := Fin.castLEEmb hq
    have keep (a b : Fin m → Fin 4) : cor (e ∘ a) (e ∘ b)=cor a b := by
      funext i
      simp only [cor,decide_eq_decide]
      exact forall_congr' fun j => forall_congr' fun k => imp_congr_right fun _ => e.injective.eq_iff
    intro M mem
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨_,ne⟩ := Finset.mem_filter.mp hm
    have diff : e ∘ a ≠ e ∘ b := fun h => ne (funext fun i => e.injective (congrFun h i))
    exact Finset.mem_image.mpr ⟨(e ∘ a,e ∘ b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff⟩,
      Prod.ext (keep a a) (Prod.ext (keep a b) (Prod.ext (keep b a) (keep b b)))⟩

  have all (x y : Fin m → Fin q) (diff : x ≠ y) :
      ∃ a b : Fin m → Fin 4, a ≠ b ∧ corMat a b=corMat x y := by
    by_cases cross : ∃ i : Fin m, cor x y i=true ∨ cor y x i=true
    · let bordered (w : Fin m → Fin q) := ∃ i : Fin m, 0 < i.val ∧ cor w w i=true
      have plain (w : Fin m → Fin q) (hw : ¬bordered w) : OfficialPlain w := by
        intro i hi
        cases hv : cor w w i
        · rfl
        · exact False.elim (hw ⟨i,hi,hv⟩)
      by_cases bx : bordered x
      · by_cases by' : bordered y
        · exact both m q hm hq x y diff cross ⟨bx,by'⟩
        · exact mixed m q hm hq x y diff cross (Or.inl ⟨bx,by'⟩)
      · by_cases by' : bordered y
        · exact mixed m q hm hq x y diff cross (Or.inr ⟨bx,by'⟩)
        · exact unbordered_matrix x y diff (plain x bx) (plain y by')
    · apply no_cross hm x y
      · intro i; cases h : cor x y i
        · rfl
        · exact False.elim (cross ⟨i,Or.inl h⟩)
      · intro i; cases h : cor y x i
        · rfl
        · exact False.elim (cross ⟨i,Or.inr h⟩)
  have equal : attained m q=attained m 4 := by
    apply Finset.Subset.antisymm _ (mono_attained (by omega))
    intro M mem
    obtain ⟨⟨x,y⟩,ok,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨a,b,ne,matchMat⟩ := all x y (Finset.mem_filter.mp ok).2
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,matchMat⟩
  simp [b,equal]

end OMA.R_oeis_a152139_R2
