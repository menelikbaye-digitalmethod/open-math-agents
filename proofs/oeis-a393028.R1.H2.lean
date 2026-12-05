import OMAReductions.R_oeis_a393028_R1


private abbrev Bits := Nat × Nat
private def unite (x y : Bits) : Bits :=
  (x.1 ||| y.1, x.2 ||| y.2 ||| (x.1 &&& y.1))

private def step (b cap mask low : Nat) (old : List Bits) : List Bits :=
  let input := old.zip ((0,0)::old)
  let rec go (e : Nat) (cur : Bits) : List (Bits × Bits) → List Bits
    | [] => []
    | ((here, prev) :: t) =>
      let w := b^e
      let cur' := if w.ble cap then
        unite cur ((((prev.1 ||| 1) <<< w) &&& mask), (prev.2 <<< w) &&& mask)
        else cur
      unite here cur' :: go (e+1) cur' t
  go low (0,0) input

private abbrev PowerList := List (ℕ × ℕ)
private abbrev Pred := ℕ → PowerList → Prop

private def Sound (x : Bits) (P : Pred) : Prop :=
  (∀ n, x.1.testBit n = true → ∃ l, P n l) ∧
  (∀ n, x.2.testBit n = true → ∃ u v, u ≠ v ∧ P n u ∧ P n v)

private theorem empty_sound (P : Pred) : Sound (0,0) P := by
  constructor <;> intro n h <;> simp at h

private theorem sound_mono {x : Bits} {P Q : Pred} (h : Sound x P)
    (f : ∀ n l, P n l → Q n l) : Sound x Q := by
  constructor
  · intro n hn
    obtain ⟨l, hl⟩ := h.1 n hn
    exact ⟨l, f n l hl⟩
  · intro n hn
    obtain ⟨l, r, hne, hl, hr⟩ := h.2 n hn
    exact ⟨l, r, hne, f n l hl, f n r hr⟩

private theorem unite_sound {x y : Bits} {P Q R : Pred} (hx : Sound x P) (hy : Sound y Q)
    (hp : ∀ n l, P n l → R n l) (hq : ∀ n l, Q n l → R n l)
    (hd : ∀ n l, P n l → Q n l → False) : Sound (unite x y) R := by
  have hx' := sound_mono hx hp
  have hy' := sound_mono hy hq
  constructor
  · intro n hn
    change (x.1 ||| y.1).testBit n = true at hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    exact hn.elim (hx'.1 n) (hy'.1 n)
  · intro n hn
    change (x.2 ||| y.2 ||| (x.1 &&& y.1)).testBit n = true at hn
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hn
    rcases hn with (h | h) | ⟨ha,hb⟩
    · exact hx'.2 n h
    · exact hy'.2 n h
    · obtain ⟨l, hl⟩ := hx.1 n ha
      obtain ⟨r, hr⟩ := hy.1 n hb
      exact ⟨l,r,fun he => hd n l hl (he ▸ hr),hp n l hl,hq n r hr⟩

private def Raw (low b e : ℕ) (n : ℕ) (l : PowerList) : Prop :=
  l ≠ [] ∧ (∀ p ∈ l, b ≤ p.1 ∧ (low ≤ p.2 ∧ p.2 ≤ e) ∧ p.1 ≤ 50) ∧
    l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (l.map fun p => p.1^p.2).sum = n

private def Headed (low b e : ℕ) (n : ℕ) (l : PowerList) : Prop :=
  Raw low b e n l ∧ l.head?.map Prod.fst = some b

private theorem raw_mono {low b e b' e' n : ℕ} {l : PowerList} (h : Raw low b e n l)
    (hb : b' ≤ b) (he : e ≤ e') : Raw low b' e' n l :=
  ⟨h.1,fun p hp => let ⟨j,⟨k,m⟩,hu⟩ := h.2.1 p hp; ⟨hb.trans j,⟨k,m.trans he⟩,hu⟩,h.2.2⟩

private theorem prepend_raw {low b e n : ℕ} {l : PowerList} (hlo : low ≤ e)
    (he : 0 < e) (hbase : b ≤ 50) (h : l = [] ∧ n = 0 ∨ Raw low (b+1) (e-1) n l) :
    Headed low b e (b^e+n) ((b,e)::l) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · simp [Headed,Raw,hlo,hbase]
  · refine ⟨⟨by simp, ?_, ?_, by simp only [List.map_cons,List.sum_cons,h.2.2.2]⟩, rfl⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨le_rfl,⟨hlo,le_rfl⟩,hbase⟩
      · obtain ⟨a,⟨c,d⟩,hpmax⟩ := h.2.1 p hp
        exact ⟨by omega,⟨c,by omega⟩,hpmax⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun p hp => let ⟨a,⟨_,d⟩,_⟩ := h.2.1 p hp; ⟨by omega,by omega⟩,h.2.2.1⟩

private theorem one_bit {n : ℕ} (h : (1 : ℕ).testBit n = true) : n = 0 := by
  have he : (1 : ℕ) = 2^0 := rfl
  rw [he,Nat.testBit_two_pow,decide_eq_true_eq] at h
  omega

private theorem shift_mask_bit {a w mask n : ℕ} (h : ((a <<< w) &&& mask).testBit n = true) :
    w ≤ n ∧ a.testBit (n-w) = true := by
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

private theorem chunk_sound {prev : Bits} {low b e mask : ℕ} (hlo : low ≤ e) (he : 0 < e) (hbase : b ≤ 50)
    (h : Sound prev (Raw low (b+1) (e-1))) :
    Sound ((((prev.1 ||| 1) <<< b^e) &&& mask), (prev.2 <<< b^e) &&& mask)
      (fun n l => Headed low b e n l ∧ l.head?.map Prod.snd = some e) := by
  constructor
  · intro n hn
    obtain ⟨hwn, hn⟩ := shift_mask_bit hn
    rw [Nat.testBit_or,Bool.or_eq_true] at hn
    have hsum : b^e+(n-b^e) = n := by omega
    rcases hn with hn | hn
    · obtain ⟨l, hl⟩ := h.1 _ hn
      exact ⟨(b,e)::l,hsum ▸ prepend_raw hlo he hbase (Or.inr hl),rfl⟩
    · exact ⟨[(b,e)],hsum ▸ prepend_raw hlo he hbase (Or.inl ⟨rfl,one_bit hn⟩),rfl⟩
  · intro n hn
    obtain ⟨hwn,hn⟩ := shift_mask_bit hn
    obtain ⟨l,r,hlr,hl,hr⟩ := h.2 _ hn
    have hsum : b^e+(n-b^e) = n := by omega
    exact ⟨(b,e)::l,(b,e)::r,fun h => hlr (List.cons.inj h).2,
      ⟨hsum ▸ prepend_raw hlo he hbase (Or.inr hl),rfl⟩,⟨hsum ▸ prepend_raw hlo he hbase (Or.inr hr),rfl⟩⟩


private def Row (low b : ℕ) : ℕ → List Bits → Prop
  | _, [] => True
  | e, x :: xs => Sound x (Raw low b e) ∧ Row low b (e+1) xs

private theorem empty_row (low b e count : ℕ) : Row low b e (List.replicate count (0,0)) := by
  induction count generalizing e with
  | zero => trivial
  | succ k ih => exact ⟨empty_sound _, ih _⟩

private theorem headed_disjoint {low b f e n : ℕ} {l : PowerList}
    (h : Headed low b e n l) (h' : Raw low (b+1) f n l) : False := by
  cases l with
  | nil => exact h.1.1 rfl
  | cons p tail =>
    have hp : p.1 = b := by simpa using h.2
    have hb := (h'.2.1 p (by simp)).1
    omega

private theorem go_sound {b cap mask low : ℕ} (hlo : 0 < low) (hbase : b ≤ 50) (e : ℕ) (cur prev : Bits)
    (old : List Bits) (he : low ≤ e) (hr : Row low (b+1) e old)
    (hp : Sound prev (Raw low (b+1) (e-1))) (hc : Sound cur (Headed low b (e-1))) :
    Row low b e (step.go b cap mask e cur (old.zip (prev :: old))) := by
  induction old generalizing e cur prev with
  | nil => trivial
  | cons x xs ih =>
    change Sound x (Raw low (b+1) e) ∧ Row low (b+1) (e+1) xs at hr
    let cur' := if (b^e).ble cap then
      unite cur ((((prev.1 ||| 1) <<< b^e) &&& mask), (prev.2 <<< b^e) &&& mask)
      else cur
    have hc' : Sound cur' (Headed low b e) := by
      dsimp only [cur']
      split
      · refine unite_sound hc (chunk_sound he (lt_of_lt_of_le hlo he) hbase hp) ?_ (fun _ _ h => h.1) ?_
        · intro n l h
          exact ⟨raw_mono h.1 le_rfl (by omega),h.2⟩
        · intro n l h h'
          cases l with
          | nil => exact h.1.1 rfl
          | cons p tail =>
            have hx : p.2 = e := by simpa using h'.2
            have hi := (h.1.2.1 p (by simp)).2.1.2
            omega
      · exact sound_mono hc (fun _ _ h => ⟨raw_mono h.1 le_rfl (by omega),h.2⟩)
    have hs : Sound (unite x cur') (Raw low b e) :=
      unite_sound hr.1 hc' (fun _ _ h => raw_mono h (by omega) le_rfl) (fun _ _ h => h.1)
        (fun _ _ h h' => headed_disjoint h' h)
    change Sound (unite x cur') (Raw low b e) ∧
      Row low b (e+1) (step.go b cap mask (e+1) cur' (xs.zip (x::xs)))
    exact ⟨hs, ih (e+1) cur' x (by omega) hr.2 (by simpa using hr.1) (by simpa using hc')⟩

private theorem step_sound {b cap mask low : ℕ} (hlo : 0 < low) (hbase : b ≤ 50) (old : List Bits)
    (h : Row low (b+1) low old) : Row low b low (step b cap mask low old) :=
  go_sound hlo hbase low (0,0) (0,0) old le_rfl h (empty_sound _) (empty_sound _)

private theorem last_sound {low b e : ℕ} {xs : List Bits} (h : Row low b e xs) :
    Sound (xs.getLastD (0,0)) (fun n l => ∃ j, Raw low b j n l) := by
  induction xs generalizing e with
  | nil => exact empty_sound _
  | cons x xs ih =>
    change Sound x (Raw low b e) ∧ Row low b (e+1) xs at h
    cases xs with
    | nil => exact sound_mono h.1 (fun _ _ hr => ⟨e,hr⟩)
    | cons y ys =>
      simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using ih h.2


open OMA.S_oeis_a393028

private def Bounded (n : ℕ) (l : PowerList) : Prop :=
  IsRep n l ∧ ∀ p ∈ l, p.1 ≤ 50 ∧ 3 ≤ p.2

private theorem raw_isRep {n : ℕ} {l : PowerList} {e : ℕ} (h : Raw 3 2 e n l) :
    Bounded n l ∧ (∀ p ∈ l, 2 ≤ p.1) := by
  refine ⟨⟨⟨h.1,fun p hp => let ⟨a,⟨b,_⟩,_⟩ := h.2.1 p hp; ⟨by omega,by omega⟩,
    h.2.2.1,h.2.2.2,?_⟩,fun p hp => let ⟨_,⟨hl,_⟩,hu⟩ := h.2.1 p hp; ⟨hu,hl⟩⟩,
    fun p hp => (h.2.1 p hp).1⟩
  intro hh
  cases l with
  | nil => exact False.elim (h.1 rfl)
  | cons p tail =>
    have hp : p.1 = 1 := by simpa using hh
    have hb := (h.2.1 p (by simp)).1
    omega

private def decorate (l : PowerList) : PowerList :=
  (1, ((l.head?.map Prod.snd).getD 1) + 1) :: l

private theorem decorate_spec {n : ℕ} {l : PowerList} (h : IsRep n l)
    (hb : ∀ p ∈ l, 2 ≤ p.1) : IsRep (1+n) (decorate l) := by
  obtain ⟨hn,hpos,hord,hs,_⟩ := h
  cases l with
  | nil => contradiction
  | cons p tail =>
    change IsRep (1+n) ((1,p.2+1)::p::tail)
    refine ⟨by simp,?_,?_,?_,by simp⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have hp := (hpos p (by simp)).2
        exact ⟨le_rfl,by omega⟩
      · exact hpos q hq
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hord⟩
      intro q hq
      refine ⟨by have := hb q hq; omega,?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := ((List.pairwise_cons.mp hord).1 q hq).2
        omega
    · change (1 : ℕ)^(p.2+1) + (List.map (fun q : ℕ × ℕ => q.1^q.2) (p::tail)).sum = 1+n
      rw [one_pow, hs]

private theorem decorate_bounded {n : ℕ} {l : PowerList} (h : Bounded n l)
    (hb : ∀ p ∈ l, 2 ≤ p.1) : Bounded (1+n) (decorate l) := by
  refine ⟨decorate_spec h.1 hb,?_⟩
  cases l with
  | nil => exact False.elim (h.1.1 rfl)
  | cons p tail =>
    intro q hq
    change q ∈ (1,p.2+1)::p::tail at hq
    rcases List.mem_cons.mp hq with rfl | hh
    · have hp := (h.2 p (by simp)).2
      exact ⟨by change 1 ≤ (50 : ℕ); decide,by dsimp; omega⟩
    · exact h.2 q hh

private theorem base_one_sound {r : Bits} {mask : ℕ}
    (h : Sound r (fun n l => Bounded n l ∧ ∀ p ∈ l, 2 ≤ p.1)) :
    Sound (((r.1 <<< 1) &&& mask), ((r.2 <<< 1) &&& mask))
      (fun n l => Bounded n l ∧ l.head?.map Prod.fst = some 1) := by
  constructor
  · intro n hn
    obtain ⟨hw,hn⟩ := shift_mask_bit hn
    obtain ⟨l,hl,hb⟩ := h.1 _ hn
    have hh : 1 + (n-1) = n := by omega
    exact ⟨decorate l, hh ▸ decorate_bounded hl hb, rfl⟩
  · intro n hn
    obtain ⟨hw,hn⟩ := shift_mask_bit hn
    obtain ⟨l,r,hlr,⟨hl,ha⟩,⟨hr,hb⟩⟩ := h.2 _ hn
    have hh : 1+(n-1) = n := by omega
    exact ⟨decorate l,decorate r,fun he => hlr (List.cons.inj he).2,
      ⟨hh ▸ decorate_bounded hl ha,rfl⟩,⟨hh ▸ decorate_bounded hr hb,rfl⟩⟩

private def h2mask : Nat := (1 <<< 30000001)-1
private def row51 : List Bits := List.replicate 15 (0,0)
private def row50 : List Bits := step 50 30000000 h2mask 3 row51
private def row49 : List Bits := step 49 30000000 h2mask 3 row50
private def row48 : List Bits := step 48 30000000 h2mask 3 row49
private def row47 : List Bits := step 47 30000000 h2mask 3 row48
private def row46 : List Bits := step 46 30000000 h2mask 3 row47
private def row45 : List Bits := step 45 30000000 h2mask 3 row46
private def row44 : List Bits := step 44 30000000 h2mask 3 row45
private def row43 : List Bits := step 43 30000000 h2mask 3 row44
private def row42 : List Bits := step 42 30000000 h2mask 3 row43
private def row41 : List Bits := step 41 30000000 h2mask 3 row42
private def row40 : List Bits := step 40 30000000 h2mask 3 row41
private def row39 : List Bits := step 39 30000000 h2mask 3 row40
private def row38 : List Bits := step 38 30000000 h2mask 3 row39
private def row37 : List Bits := step 37 30000000 h2mask 3 row38
private def row36 : List Bits := step 36 30000000 h2mask 3 row37
private def row35 : List Bits := step 35 30000000 h2mask 3 row36
private def row34 : List Bits := step 34 30000000 h2mask 3 row35
private def row33 : List Bits := step 33 30000000 h2mask 3 row34
private def row32 : List Bits := step 32 30000000 h2mask 3 row33
private def row31 : List Bits := step 31 30000000 h2mask 3 row32
private def row30 : List Bits := step 30 30000000 h2mask 3 row31
private def row29 : List Bits := step 29 30000000 h2mask 3 row30
private def row28 : List Bits := step 28 30000000 h2mask 3 row29
private def row27 : List Bits := step 27 30000000 h2mask 3 row28
private def row26 : List Bits := step 26 30000000 h2mask 3 row27
private def row25 : List Bits := step 25 30000000 h2mask 3 row26
private def row24 : List Bits := step 24 30000000 h2mask 3 row25
private def row23 : List Bits := step 23 30000000 h2mask 3 row24
private def row22 : List Bits := step 22 30000000 h2mask 3 row23
private def row21 : List Bits := step 21 30000000 h2mask 3 row22
private def row20 : List Bits := step 20 30000000 h2mask 3 row21
private def row19 : List Bits := step 19 30000000 h2mask 3 row20
private def row18 : List Bits := step 18 30000000 h2mask 3 row19
private def row17 : List Bits := step 17 30000000 h2mask 3 row18
private def row16 : List Bits := step 16 30000000 h2mask 3 row17
private def row15 : List Bits := step 15 30000000 h2mask 3 row16
private def row14 : List Bits := step 14 30000000 h2mask 3 row15
private def row13 : List Bits := step 13 30000000 h2mask 3 row14
private def row12 : List Bits := step 12 30000000 h2mask 3 row13
private def row11 : List Bits := step 11 30000000 h2mask 3 row12
private def row10 : List Bits := step 10 30000000 h2mask 3 row11
private def row9 : List Bits := step 9 30000000 h2mask 3 row10
private def row8 : List Bits := step 8 30000000 h2mask 3 row9
private def row7 : List Bits := step 7 30000000 h2mask 3 row8
private def row6 : List Bits := step 6 30000000 h2mask 3 row7
private def row5 : List Bits := step 5 30000000 h2mask 3 row6
private def row4 : List Bits := step 4 30000000 h2mask 3 row5
private def row3 : List Bits := step 3 30000000 h2mask 3 row4
private def row2 : List Bits := step 2 30000000 h2mask 3 row3
private def raw : Bits := row2.getLastD (0,0)
private def result : Bits := unite raw ((raw.1 <<< 1) &&& h2mask, (raw.2 <<< 1) &&& h2mask)
private theorem row51_sound : Row 3 51 3 row51 := empty_row 3 51 3 15
private theorem row50_sound : Row 3 50 3 row50 := step_sound (by decide) (by decide) row51 row51_sound
private theorem row49_sound : Row 3 49 3 row49 := step_sound (by decide) (by decide) row50 row50_sound
private theorem row48_sound : Row 3 48 3 row48 := step_sound (by decide) (by decide) row49 row49_sound
private theorem row47_sound : Row 3 47 3 row47 := step_sound (by decide) (by decide) row48 row48_sound
private theorem row46_sound : Row 3 46 3 row46 := step_sound (by decide) (by decide) row47 row47_sound
private theorem row45_sound : Row 3 45 3 row45 := step_sound (by decide) (by decide) row46 row46_sound
private theorem row44_sound : Row 3 44 3 row44 := step_sound (by decide) (by decide) row45 row45_sound
private theorem row43_sound : Row 3 43 3 row43 := step_sound (by decide) (by decide) row44 row44_sound
private theorem row42_sound : Row 3 42 3 row42 := step_sound (by decide) (by decide) row43 row43_sound
private theorem row41_sound : Row 3 41 3 row41 := step_sound (by decide) (by decide) row42 row42_sound
private theorem row40_sound : Row 3 40 3 row40 := step_sound (by decide) (by decide) row41 row41_sound
private theorem row39_sound : Row 3 39 3 row39 := step_sound (by decide) (by decide) row40 row40_sound
private theorem row38_sound : Row 3 38 3 row38 := step_sound (by decide) (by decide) row39 row39_sound
private theorem row37_sound : Row 3 37 3 row37 := step_sound (by decide) (by decide) row38 row38_sound
private theorem row36_sound : Row 3 36 3 row36 := step_sound (by decide) (by decide) row37 row37_sound
private theorem row35_sound : Row 3 35 3 row35 := step_sound (by decide) (by decide) row36 row36_sound
private theorem row34_sound : Row 3 34 3 row34 := step_sound (by decide) (by decide) row35 row35_sound
private theorem row33_sound : Row 3 33 3 row33 := step_sound (by decide) (by decide) row34 row34_sound
private theorem row32_sound : Row 3 32 3 row32 := step_sound (by decide) (by decide) row33 row33_sound
private theorem row31_sound : Row 3 31 3 row31 := step_sound (by decide) (by decide) row32 row32_sound
private theorem row30_sound : Row 3 30 3 row30 := step_sound (by decide) (by decide) row31 row31_sound
private theorem row29_sound : Row 3 29 3 row29 := step_sound (by decide) (by decide) row30 row30_sound
private theorem row28_sound : Row 3 28 3 row28 := step_sound (by decide) (by decide) row29 row29_sound
private theorem row27_sound : Row 3 27 3 row27 := step_sound (by decide) (by decide) row28 row28_sound
private theorem row26_sound : Row 3 26 3 row26 := step_sound (by decide) (by decide) row27 row27_sound
private theorem row25_sound : Row 3 25 3 row25 := step_sound (by decide) (by decide) row26 row26_sound
private theorem row24_sound : Row 3 24 3 row24 := step_sound (by decide) (by decide) row25 row25_sound
private theorem row23_sound : Row 3 23 3 row23 := step_sound (by decide) (by decide) row24 row24_sound
private theorem row22_sound : Row 3 22 3 row22 := step_sound (by decide) (by decide) row23 row23_sound
private theorem row21_sound : Row 3 21 3 row21 := step_sound (by decide) (by decide) row22 row22_sound
private theorem row20_sound : Row 3 20 3 row20 := step_sound (by decide) (by decide) row21 row21_sound
private theorem row19_sound : Row 3 19 3 row19 := step_sound (by decide) (by decide) row20 row20_sound
private theorem row18_sound : Row 3 18 3 row18 := step_sound (by decide) (by decide) row19 row19_sound
private theorem row17_sound : Row 3 17 3 row17 := step_sound (by decide) (by decide) row18 row18_sound
private theorem row16_sound : Row 3 16 3 row16 := step_sound (by decide) (by decide) row17 row17_sound
private theorem row15_sound : Row 3 15 3 row15 := step_sound (by decide) (by decide) row16 row16_sound
private theorem row14_sound : Row 3 14 3 row14 := step_sound (by decide) (by decide) row15 row15_sound
private theorem row13_sound : Row 3 13 3 row13 := step_sound (by decide) (by decide) row14 row14_sound
private theorem row12_sound : Row 3 12 3 row12 := step_sound (by decide) (by decide) row13 row13_sound
private theorem row11_sound : Row 3 11 3 row11 := step_sound (by decide) (by decide) row12 row12_sound
private theorem row10_sound : Row 3 10 3 row10 := step_sound (by decide) (by decide) row11 row11_sound
private theorem row9_sound : Row 3 9 3 row9 := step_sound (by decide) (by decide) row10 row10_sound
private theorem row8_sound : Row 3 8 3 row8 := step_sound (by decide) (by decide) row9 row9_sound
private theorem row7_sound : Row 3 7 3 row7 := step_sound (by decide) (by decide) row8 row8_sound
private theorem row6_sound : Row 3 6 3 row6 := step_sound (by decide) (by decide) row7 row7_sound
private theorem row5_sound : Row 3 5 3 row5 := step_sound (by decide) (by decide) row6 row6_sound
private theorem row4_sound : Row 3 4 3 row4 := step_sound (by decide) (by decide) row5 row5_sound
private theorem row3_sound : Row 3 3 3 row3 := step_sound (by decide) (by decide) row4 row4_sound
private theorem row2_sound : Row 3 2 3 row2 := step_sound (by decide) (by decide) row3 row3_sound

private theorem raw_sound : Sound raw (fun n l => Bounded n l ∧ ∀ p ∈ l, 2 ≤ p.1) := by
  apply sound_mono (last_sound row2_sound)
  intro n l h
  obtain ⟨e,he⟩ := h
  exact raw_isRep he

private theorem result_sound : Sound result Bounded := by
  apply unite_sound raw_sound (base_one_sound raw_sound)
  · exact fun _ _ h => h.1
  · exact fun _ _ h => h.1
  · intro n l ha hb
    cases l with
    | nil => exact hb.1.1.1 rfl
    | cons p tail =>
      have hp : p.1 = 1 := by simpa using hb.2
      have := ha.2 p (by simp)
      omega

private theorem bit_of_tail {x start width n : ℕ}
    (h : x >>> start = (1 <<< width)-1) (h₁ : start ≤ n) (h₂ : n < start+width) :
    x.testBit n = true := by
  have hb := congrArg (fun a : ℕ => a.testBit (n-start)) h
  change (x >>> start).testBit (n-start) = ((1 <<< width)-1).testBit (n-start) at hb
  rw [Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] at hb
  have he : start + (n-start) = n := by omega
  rw [he, decide_eq_true (by omega : n-start < width)] at hb
  exact hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem verified_interval : result.2 >>> 737001 = (1 <<< 29263000)-1 := by rfl

theorem OMA.solution : OMA.R_oeis_a393028_R1.H2 := by
  intro n hn hm
  exact result_sound.2 n (bit_of_tail verified_interval hn (by omega))
