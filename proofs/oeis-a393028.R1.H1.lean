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
      let cur' := if w ≤ cap then
        unite cur ((((prev.1 ||| 1) <<< w) &&& mask), (prev.2 <<< w) &&& mask)
        else cur
      unite here cur' :: go (e+1) cur' t
  go low (0,0) input

private def cover (cap bound lo high : Nat) : Bits :=
  let mask := (1 <<< (cap+1))-1
  let row := (List.range (bound-1)).foldr (fun i a => step (i+2) cap mask lo a)
    (List.replicate (high+1-lo) (0,0))
  let r := row.getLastD (0,0)
  unite r (((r.1 <<< 1) &&& mask), ((r.2 <<< 1) &&& mask))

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
  l ≠ [] ∧ (∀ p ∈ l, b ≤ p.1 ∧ low ≤ p.2 ∧ p.2 ≤ e) ∧
    l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (l.map fun p => p.1^p.2).sum = n

private def Headed (low b e : ℕ) (n : ℕ) (l : PowerList) : Prop :=
  Raw low b e n l ∧ l.head?.map Prod.fst = some b

private theorem raw_mono {low b e b' e' n : ℕ} {l : PowerList} (h : Raw low b e n l)
    (hb : b' ≤ b) (he : e ≤ e') : Raw low b' e' n l :=
  ⟨h.1,fun p hp => let ⟨j,k,m⟩ := h.2.1 p hp; ⟨hb.trans j,k,m.trans he⟩,h.2.2⟩

private theorem prepend_raw {low b e n : ℕ} {l : PowerList} (hlo : low ≤ e)
    (he : 0 < e) (h : l = [] ∧ n = 0 ∨ Raw low (b+1) (e-1) n l) :
    Headed low b e (b^e+n) ((b,e)::l) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · simp [Headed,Raw,hlo]
  · refine ⟨⟨by simp, ?_, ?_, by simp only [List.map_cons,List.sum_cons,h.2.2.2]⟩, rfl⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨le_rfl,hlo,le_rfl⟩
      · obtain ⟨a,c,d⟩ := h.2.1 p hp
        exact ⟨by omega,c,by omega⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun p hp => let ⟨a,_,d⟩ := h.2.1 p hp; ⟨by omega,by omega⟩,h.2.2.1⟩

private theorem one_bit {n : ℕ} (h : (1 : ℕ).testBit n = true) : n = 0 := by
  have he : (1 : ℕ) = 2^0 := rfl
  rw [he,Nat.testBit_two_pow,decide_eq_true_eq] at h
  omega

private theorem shift_mask_bit {a w mask n : ℕ} (h : ((a <<< w) &&& mask).testBit n = true) :
    w ≤ n ∧ a.testBit (n-w) = true := by
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

private theorem chunk_sound {prev : Bits} {low b e mask : ℕ} (hlo : low ≤ e) (he : 0 < e)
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
      exact ⟨(b,e)::l,hsum ▸ prepend_raw hlo he (Or.inr hl),rfl⟩
    · exact ⟨[(b,e)],hsum ▸ prepend_raw hlo he (Or.inl ⟨rfl,one_bit hn⟩),rfl⟩
  · intro n hn
    obtain ⟨hwn,hn⟩ := shift_mask_bit hn
    obtain ⟨l,r,hlr,hl,hr⟩ := h.2 _ hn
    have hsum : b^e+(n-b^e) = n := by omega
    exact ⟨(b,e)::l,(b,e)::r,fun h => hlr (List.cons.inj h).2,
      ⟨hsum ▸ prepend_raw hlo he (Or.inr hl),rfl⟩,⟨hsum ▸ prepend_raw hlo he (Or.inr hr),rfl⟩⟩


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

private theorem go_sound {b cap mask low : ℕ} (hlo : 0 < low) (e : ℕ) (cur prev : Bits)
    (old : List Bits) (he : low ≤ e) (hr : Row low (b+1) e old)
    (hp : Sound prev (Raw low (b+1) (e-1))) (hc : Sound cur (Headed low b (e-1))) :
    Row low b e (step.go b cap mask e cur (old.zip (prev :: old))) := by
  induction old generalizing e cur prev with
  | nil => trivial
  | cons x xs ih =>
    change Sound x (Raw low (b+1) e) ∧ Row low (b+1) (e+1) xs at hr
    let cur' := if b^e ≤ cap then
      unite cur ((((prev.1 ||| 1) <<< b^e) &&& mask), (prev.2 <<< b^e) &&& mask)
      else cur
    have hc' : Sound cur' (Headed low b e) := by
      dsimp only [cur']
      split
      · refine unite_sound hc (chunk_sound he (lt_of_lt_of_le hlo he) hp) ?_ (fun _ _ h => h.1) ?_
        · intro n l h
          exact ⟨raw_mono h.1 le_rfl (by omega),h.2⟩
        · intro n l h h'
          cases l with
          | nil => exact h.1.1 rfl
          | cons p tail =>
            have hx : p.2 = e := by simpa using h'.2
            have hi := (h.1.2.1 p (by simp)).2.2
            omega
      · exact sound_mono hc (fun _ _ h => ⟨raw_mono h.1 le_rfl (by omega),h.2⟩)
    have hs : Sound (unite x cur') (Raw low b e) :=
      unite_sound hr.1 hc' (fun _ _ h => raw_mono h (by omega) le_rfl) (fun _ _ h => h.1)
        (fun _ _ h h' => headed_disjoint h' h)
    change Sound (unite x cur') (Raw low b e) ∧
      Row low b (e+1) (step.go b cap mask (e+1) cur' (xs.zip (x::xs)))
    exact ⟨hs, ih (e+1) cur' x (by omega) hr.2 (by simpa using hr.1) (by simpa using hc')⟩

private theorem step_sound {b cap mask low : ℕ} (hlo : 0 < low) (old : List Bits)
    (h : Row low (b+1) low old) : Row low b low (step b cap mask low old) :=
  go_sound hlo low (0,0) (0,0) old le_rfl h (empty_sound _) (empty_sound _)

private theorem fold_sound (cap mask low count : ℕ) (hlo : 0 < low) (b : ℕ) (init : List Bits)
    (h : Row low (b+count) low init) :
    Row low b low ((List.range count).foldr (fun i a => step (i+b) cap mask low a) init) := by
  induction count generalizing b with
  | zero => simpa using h
  | succ count ih =>
    rw [List.range_succ_eq_map]
    simp only [List.foldr_cons,List.foldr_map,zero_add, Nat.succ_eq_add_one]
    apply step_sound hlo
    have hf : b + (count+1) = b+1+count := by omega
    rw [hf] at h
    simpa only [Nat.add_assoc, Nat.add_comm b 1] using ih (b+1) h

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

private theorem raw_isRep {n : ℕ} {l : PowerList} {e : ℕ} (h : Raw 2 2 e n l) :
    IsRep n l ∧ (∀ p ∈ l, 2 ≤ p.1) := by
  refine ⟨⟨h.1,fun p hp => let ⟨a,b,_⟩ := h.2.1 p hp; ⟨by omega,b⟩,h.2.2.1,h.2.2.2,?_⟩,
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

private theorem base_one_sound {r : Bits} {mask : ℕ}
    (h : Sound r (fun n l => IsRep n l ∧ ∀ p ∈ l, 2 ≤ p.1)) :
    Sound (((r.1 <<< 1) &&& mask), ((r.2 <<< 1) &&& mask))
      (fun n l => IsRep n l ∧ l.head?.map Prod.fst = some 1) := by
  constructor
  · intro n hn
    obtain ⟨hw,hn⟩ := shift_mask_bit hn
    obtain ⟨l,hl,hb⟩ := h.1 _ hn
    have hh : 1 + (n-1) = n := by omega
    exact ⟨decorate l, hh ▸ decorate_spec hl hb, rfl⟩
  · intro n hn
    obtain ⟨hw,hn⟩ := shift_mask_bit hn
    obtain ⟨l,r,hlr,⟨hl,ha⟩,⟨hr,hb⟩⟩ := h.2 _ hn
    have hh : 1+(n-1) = n := by omega
    exact ⟨decorate l,decorate r,fun he => hlr (List.cons.inj he).2,
      ⟨hh ▸ decorate_spec hl ha,rfl⟩,⟨hh ▸ decorate_spec hr hb,rfl⟩⟩

private theorem cover_sound (cap bound high : ℕ) : Sound (cover cap bound 2 high) IsRep := by
  unfold cover
  dsimp only
  apply unite_sound
  · apply sound_mono (last_sound (fold_sound cap _ 2 (bound-1) (by decide) 2 _ (empty_row _ _ _ _)))
    intro n l h
    obtain ⟨e,he⟩ := h
    exact raw_isRep he
  · apply base_one_sound
    apply sound_mono (last_sound (fold_sound cap _ 2 (bound-1) (by decide) 2 _ (empty_row _ _ _ _)))
    intro n l h
    obtain ⟨e,he⟩ := h
    exact raw_isRep he
  · exact fun _ _ h => h.1
  · exact fun _ _ h => h.1
  · intro n l ha hb
    cases l with
    | nil => exact hb.1.1 rfl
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
private theorem verified_interval : (cover 739601 860 2 19).2 >>> 1544 = (1 <<< 738058)-1 := by rfl

theorem OMA.solution : OMA.R_oeis_a393028_R1.H1 := by
  intro n hn hm
  exact (cover_sound 739601 860 19).2 n (bit_of_tail verified_interval (by omega) (by omega))
