import OMAReductions.R_oeis_a279144_R1

/-!
# Rule 137 near the origin

From generation twelve, the central pattern is equivalent to two conditions on odd lattice sites.
Three sites on the axis stay dark. The number of lit sites among three neighbors above the axis
stays even. Under these conditions the site at (7, 0) and its even neighbors form an oscillator
of period three. Conversely the specified axis word forces both conditions.

The symmetry and domination arguments are adapted from Connor Anderson's reduction in PR 35114.
The initial cone certificate is adapted from KeyJayY's team contribution in PR 111598.
-/

-- uses note #463840

namespace OMA.R_oeis_a279144_R1_H2_R2

open OMA.S_oeis_a279144

/-- The odd axis sites flanking the oscillator and the inner alternating cells stay dark. -/
def H1 : Prop := ∀ t : ℕ, 12 ≤ t →
  cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false

/-- The three transverse neighbors of (7, 1) supply even parity. -/
def H2 : Prop := ∀ t : ℕ, 12 ≤ t →
  (cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2) = false

theorem mirrorY (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega,ih]
    ac_rfl

theorem swap (t : ℕ) (x y : ℤ) : cell 137 t x y = cell 137 t y x := by
  induction t generalizing x y with
  | zero => simp only [cell,and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y,ih (x+1) y,ih (x-1) y,ih x (y+1),ih x (y-1)]
    ac_rfl

theorem local_rules :
    (∀ (t : ℕ) (x y : ℤ), (x+y)%2=1 → cell 137 t x y=true →
      cell 137 t (x+1) y=true ∧ cell 137 t (x-1) y=true ∧
      cell 137 t x (y+1)=true ∧ cell 137 t x (y-1)=true) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 t x x =
      if x=0 then decide (t%2=0) else decide (t%2=1)) ∧
    (∀ t : ℕ, cell 137 t 1 0 = false) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 (t+1) x 0 =
      if x%2=0 then !cell 137 t x 0 || (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)
      else !(cell 137 t (x-1) 0 || cell 137 t (x+1) 0 || cell 137 t x 1)) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  /- On a diagonal the four neighbors occur in equal pairs, so no live cell survives. -/
  have diagonal_flip (t : ℕ) (x : ℤ) : cell 137 (t+1) x x = !cell 137 t x x := by
    rw [cell_step]
    cases h : cell 137 t x x with
    | false => exact dark_even_birth (cell_dominated t) x x (by omega) h
    | true =>
      unfold step
      rw [h,swap t (x+1) x,swap t (x-1) x]
      cases cell 137 t x (x+1) <;> cases cell 137 t x (x-1) <;> decide

  have diagonal_phase (t : ℕ) (x : ℤ) :
      cell 137 t x x = if x=0 then decide (t%2=0) else decide (t%2=1) := by
    induction t with
    | zero => by_cases h : x=0 <;> simp [cell,h]
    | succ t ih =>
      rw [diagonal_flip,ih]
      by_cases hx : x=0 <;> rcases show t%2=0 ∨ t%2=1 by omega with hp|hp <;>
        simp [hx,hp,show (t+1)%2=1-t%2 by omega]

  have first_axis_off (t : ℕ) : cell 137 t 1 0 = false := by
    cases h : cell 137 t 1 0 with
    | false => rfl
    | true =>
      obtain ⟨_,w,n,_⟩ := cell_dominated t 1 0 (by decide) h
      change cell 137 t 0 0 = true at w
      change cell 137 t 1 1 = true at n
      rw [diagonal_phase] at w n
      simp at w n
      omega

  let axisNext (x : ℤ) (c l r u : Bool) : Bool :=
    if x%2=0 then !c || (l ^^ r) else !(l || r || u)

  /- Reflection cancels the two transverse contributions in the parity test for survival. -/
  have native_axis_update (t : ℕ) (x : ℤ) :
      cell 137 (t+1) x 0 = axisNext x (cell 137 t x 0) (cell 137 t (x-1) 0)
        (cell 137 t (x+1) 0) (cell 137 t x 1) := by
    rw [cell_step]
    unfold axisNext
    by_cases hp : x%2=0
    · rw [if_pos hp]
      cases hc : cell 137 t x 0 with
      | false => simpa using dark_even_birth (cell_dominated t) x 0 (by simpa using hp) hc
      | true =>
        unfold step
        simp only [hc,zero_add,zero_sub,mirrorY t x 1]
        cases cell 137 t (x-1) 0 <;> cases cell 137 t (x+1) 0 <;> cases cell 137 t x 1 <;> decide
    · rw [if_neg hp]
      apply Bool.eq_iff_iff.mpr
      rw [odd_birth_neighbors (cell_dominated t) x 0 (by omega)]
      simp [mirrorY t x 1,and_comm,and_left_comm]
  exact ⟨cell_dominated, diagonal_phase, first_axis_off, native_axis_update⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private lemma initial_window :
    ∀ i : Fin 10, cell 137 12 i.val 0 = (469 : ℕ).testBit i.val := by
  let rows : List (List ℕ) := [[1],
    [0,2],
    [5,0,1],
    [0,10,12,14],
    [21,0,1,0,1],
    [0,42,60,62,60,62],
    [85,8,17,2,5,0,1],
    [0,162,196,232,240,250,252,254],
    [349,8,17,3,5,0,1,0,1],
    [20,682,965,1002,1009,1018,1020,1022,1020,1022],
    [1345,128,272,0,4,0,1,2,5,0,1],
    [28,2606,3143,3819,4081,4090,4092,4088,4080,4090,4092,4094],
    [5589,128,337,0,261,0,5,3,21,0,1,0,1]]
  let g (k : ℕ) (x y : ℤ) := if k < x.natAbs + y.natAbs then decide (k%2=1)
    else ((rows[k]!)[y.natAbs]!).testBit x.natAbs
  have start : ∀ i j : Fin 43, let x := (i.val : ℤ)-21
      let y := (j.val : ℤ)-21
      cell 137 0 x y = g 0 x y := by dsimp only [g, rows]; decide
  have transitions : ∀ t : Fin 12, ∀ i j : Fin 43,
      let x := (i.val : ℤ)-21
      let y := (j.val : ℤ)-21
      let k := t.val
      (137 : ℕ).testBit ((g k x y).toNat + 2 * ((g k (x+1) y).toNat +
        (g k (x-1) y).toNat + (g k x (y+1)).toNat + (g k x (y-1)).toNat)) =
        g (k+1) x y := by dsimp only [g, rows]; decide
  have grid (t : ℕ) (ht : t ≤ 12) (x y : ℤ)
      (hx : -21+(t : ℤ) ≤ x ∧ x ≤ 21-t) (hy : -21+(t : ℤ) ≤ y ∧ y ≤ 21-t) :
      cell 137 t x y = g t x y := by
    induction t generalizing x y with
    | zero =>
      let i : Fin 43 := ⟨(x+21).toNat,by omega⟩
      let j : Fin 43 := ⟨(y+21).toNat,by omega⟩
      have ix : (i.val : ℤ)-21=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-21=y := by dsimp [j]; omega
      simpa only [ix,jy] using start i j
    | succ k ih =>
      let i : Fin 43 := ⟨(x+21).toNat,by omega⟩
      let j : Fin 43 := ⟨(y+21).toNat,by omega⟩
      have ix : (i.val : ℤ)-21=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-21=y := by dsimp [j]; omega
      simp only [cell]
      rw [ih (by omega) x y (by omega) (by omega),
        ih (by omega) (x+1) y (by omega) (by omega), ih (by omega) (x-1) y (by omega) (by omega),
        ih (by omega) x (y+1) (by omega) (by omega), ih (by omega) x (y-1) (by omega) (by omega)]
      simpa only [ix,jy] using transitions ⟨k,by omega⟩ i j
  intro i
  have base : ∀ j : Fin 10, g 12 j.val 0 = (469 : ℕ).testBit j.val := by dsimp only [g, rows]; decide
  exact (grid 12 (by decide) i.val 0 (by omega) (by omega)).trans (base i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- Decoding the numerical identity recovers each of the nine axis cells. -/
private theorem decode_register :
    let phase (n : ℕ) : ℕ := match n%6 with
    | 0 => 469 | 1 => 320 | 2 => 21 | 3 => 448 | 4 => 341 | _ => 0
    OMA.R_oeis_a279144_R1.H2 ↔ ∀ t : ℕ, 12 ≤ t → ∀ i : Fin 9, cell 137 t i.val 0 = (phase t).testBit i.val := by
  let phase (n : ℕ) : ℕ :=
    match n%6 with
    | 0 => 469 | 1 => 320 | 2 => 21 | 3 => 448 | 4 => 341 | _ => 0

  let coeff (n : ℕ) : ℤ :=
    match n%6 with
    | 0 => 342 | 1 => 5 | 2 => 335 | 3 => 7 | 4 => 340 | _ => 0

  let value (b : Fin 9 → Bool) : ℤ := ∑ i : Fin 9,
    if b i then (2 : ℤ) ^ (8-i.val) else 0

  let axis (t x : ℕ) := cell 137 t (x : ℤ) 0

  let correct (t : ℕ) := ∀ i : Fin 9, axis t i.val = (phase t).testBit i.val

  have word_unique : ∀ p : Fin 6, ∀ b : Fin 9 → Bool,
      (value b - (if p.val % 2 = 0 then 1 else 0) = coeff p.val) ↔
      ∀ i, b i = (phase p.val).testBit i.val := by
    dsimp only [phase, coeff, value]
    decide +kernel

  have original_eq : OMA.R_oeis_a279144_R1.H2 ↔ ∀ t, 12 ≤ t → correct t := by
    change (∀ t : ℕ, 4 ≤ t → (∑ x ∈ Finset.range 9, if cell 137 (t+8) (x : ℤ) 0 then (2 : ℤ) ^ (8-x) else 0) - (if cell 137 t 0 0 then 1 else 0) = coeff (t+8)) ↔ _
    have eqAt (t : ℕ) :
        ((∑ x ∈ Finset.range 9, if cell 137 (t+8) (x : ℤ) 0 then (2 : ℤ) ^ (8-x) else 0) - (if cell 137 t 0 0 then 1 else 0) = coeff (t+8)) ↔ correct (t+8) := by
      let p : Fin 6 := ⟨(t+8)%6, Nat.mod_lt _ (by decide)⟩
      have hp : p.val%2=t%2 := by dsimp [p]; omega
      have oc : cell 137 t 0 0 = decide (t%2=0) := by simpa using local_rules.2.1 t 0
      have hs : (∑ x ∈ Finset.range 9, if cell 137 (t+8) (x : ℤ) 0 then (2 : ℤ) ^ (8-x) else 0) =
          value (fun i => axis (t+8) i.val) := (Fin.sum_univ_eq_sum_range _ 9).symm
      rw [hs,oc]
      simpa only [correct, hp, decide_eq_true_eq, coeff, phase, p, Nat.mod_mod] using word_unique p (fun i => axis (t+8) i.val)
    constructor
    · intro h n hn
      have hp : n-8+8=n := by omega
      exact hp ▸ (eqAt (n-8)).mp (h (n-8) (by omega))
    · intro h t ht
      exact (eqAt t).mpr (h (t+8) (by omega))

  exact original_eq

/-- The even axis cells are determined by their two odd neighbors. The next value
at the eighth cell also recovers the ninth cell on the boundary. -/
private theorem axis_pulses :
    let phase (n : ℕ) : ℕ := match n%6 with
    | 0 => 469 | 1 => 320 | 2 => 21 | 3 => 448 | 4 => 341 | _ => 0
    (∀ t : ℕ, 12 ≤ t → ∀ i : Fin 9, cell 137 t i.val 0 = (phase t).testBit i.val) ↔
    ∀ t : ℕ, 12 ≤ t → cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧
      cell 137 t 7 0 = decide (t%3=0) ∧ cell 137 t 9 0 = false := by
  let phase (n : ℕ) : ℕ :=
    match n%6 with
    | 0 => 469 | 1 => 320 | 2 => 21 | 3 => 448 | 4 => 341 | _ => 0

  let axis (t x : ℕ) := cell 137 t (x : ℤ) 0

  let correct (t : ℕ) := ∀ i : Fin 9, axis t i.val = (phase t).testBit i.val

  let Pulse (t : ℕ) : Prop :=
    axis t 3=false ∧ axis t 5=false ∧ axis t 7=decide (t%3=0) ∧ axis t 9=false

  have even_step (n t : ℕ) (hn : n%2=0) (hp : 0<n) :
      axis (t+1) n = (!axis t n || (axis t (n-1) ^^ axis t (n+1))) := by
    have he : (n : ℤ)%2=0 := by omega
    simpa only [axis, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_add, he, if_true]
      using local_rules.2.2.2 t (n:ℤ)

  have bit_even : ∀ p : Fin 6, ∀ i : Fin 4,
      let x := 2*(i.val+1)
      (phase (p.val+1)).testBit x =
        (!(phase p.val).testBit x || ((phase p.val).testBit (x-1) ^^
          (if x=8 then false else (phase p.val).testBit (x+1)))) := by
    dsimp only [phase]
    decide

  have bit_phase (n : ℕ) (i : Fin 4) :
      let x := 2*(i.val+1)
      (phase (n+1)).testBit x =
        (!(phase n).testBit x || ((phase n).testBit (x-1) ^^
          (if x=8 then false else (phase n).testBit (x+1)))) := by
    simpa only [phase, Nat.mod_mod, Nat.mod_add_mod] using bit_even ⟨n%6, Nat.mod_lt _ (by decide)⟩ i

  have odds (t : ℕ) :
      (phase t).testBit 0 = decide (t%2=0) ∧ (phase t).testBit 1=false ∧
      (phase t).testBit 3=false ∧ (phase t).testBit 5=false ∧
      (phase t).testBit 7=decide (t%3=0) := by
    have finite : ∀ p : Fin 6, (phase p.val).testBit 0 = decide (p.val%2=0) ∧
        (phase p.val).testBit 1=false ∧ (phase p.val).testBit 3=false ∧
        (phase p.val).testBit 5=false ∧ (phase p.val).testBit 7=decide (p.val%3=0) := by
      dsimp only [phase]
      decide
    simpa only [phase, Nat.mod_mod, show t%6%2=t%2 by omega, show t%6%3=t%3 by omega]
      using finite ⟨t%6, Nat.mod_lt _ (by decide)⟩

  have forward (t : ℕ) (h : correct t) (p : Pulse t) (q : Pulse (t+1)) : correct (t+1) := by
    intro i
    have izero : axis (t+1) 0 = decide ((t+1)%2=0) := by simpa [axis] using local_rules.2.1 (t+1) 0
    have ione : axis (t+1) 1 = false := local_rules.2.2.1 (t+1)
    have hstep (j : Fin 4) : axis (t+1) (2*(j.val+1)) = (phase (t+1)).testBit (2*(j.val+1)) := by
      let x := 2*(j.val+1)
      have hx : x ≤ 8 := by dsimp [x]; omega
      change axis (t+1) x = (phase (t+1)).testBit x
      rw [even_step x t (by dsimp [x]; omega) (by dsimp [x]; omega), bit_phase t j]
      rw [h ⟨x, by omega⟩, h ⟨x-1, by omega⟩]
      by_cases e : x=8
      · simp only [show 2*(j.val+1)=8 from e, if_true, e, p.2.2.2, Nat.reduceAdd]
      · simp only [show 2*(j.val+1)≠8 from e, if_false, h ⟨x+1, by omega⟩, x]
    have o := odds (t+1)
    fin_cases i
    · exact izero.trans o.1.symm
    · exact ione.trans o.2.1.symm
    · exact hstep 0
    · exact q.1.trans o.2.2.1.symm
    · exact hstep 1
    · exact q.2.1.trans o.2.2.2.1.symm
    · exact hstep 2
    · exact q.2.2.1.trans o.2.2.2.2.symm
    · exact hstep 3

  have boundary_off (t : ℕ) (a : correct t) (b : correct (t+1)) : axis t 9 = false := by
    cases h : axis t 9 with
    | false => rfl
    | true =>
      have atEight : axis t 8 = true := (local_rules.1 t 9 0 (by decide) h).2.1
      have s := even_step 8 t (by decide) (by decide)
      change axis (t+1) 8 = (!axis t 8 || (axis t 7 ^^ axis t 9)) at s
      have nextEight : axis (t+1) 8 = (phase (t+1)).testBit 8 := b 8
      have nowSeven : axis t 7 = (phase t).testBit 7 := a 7
      have nowEight : axis t 8 = (phase t).testBit 8 := a 8
      rw [nextEight, atEight, nowSeven, h] at s
      rw [nowEight] at atEight
      have tab : ∀ p : Fin 6, (phase p.val).testBit 8 = true →
          (phase (p.val+1)).testBit 8 ≠ (!true || ((phase p.val).testBit 7 ^^ true)) := by
        dsimp only [phase]
        decide
      have bad := tab ⟨t%6,Nat.mod_lt _ (by decide)⟩
      simp only [phase, Nat.mod_mod, Nat.mod_add_mod] at bad atEight s
      exact (bad atEight s).elim

  have recover (t : ℕ) (a : correct t) (b : correct (t+1)) : Pulse t :=
    ⟨(a 3).trans (odds t).2.2.1, (a 5).trans (odds t).2.2.2.1,
     (a 7).trans (odds t).2.2.2.2, boundary_off t a b⟩

  have seed : correct 12 := by
    intro i
    exact initial_window ⟨i.val, by omega⟩

  change (∀ t, 12 ≤ t → correct t) ↔ ∀ t, 12 ≤ t → Pulse t
  constructor
  · intro mask t ht
    exact recover t (mask t ht) (mask (t+1) (by omega))
  · intro hp t ht
    induction t, ht using Nat.le_induction with
    | base => exact seed
    | succ n hn ih => exact forward n ih (hp n hn) (hp (n+1) (by omega))

/-- The pulse at (7, 0) is governed by its adjacent even sites. The same pulse
schedule forces the north neighbor's phase because a dark even site is born at the next step. -/
private theorem oscillator_balance :
    (∀ t : ℕ, 12 ≤ t → cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧
      cell 137 t 7 0 = decide (t%3=0) ∧ cell 137 t 9 0 = false) ↔ H1 ∧ H2 := by
  let axis (t x : ℕ) := cell 137 t (x : ℤ) 0

  let Pulse (t : ℕ) : Prop :=
    axis t 3=false ∧ axis t 5=false ∧ axis t 7=decide (t%3=0) ∧ axis t 9=false

  let north (t : ℕ) := cell 137 t 7 1

  let transverse (t : ℕ) := cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2

  let Shell (t : ℕ) : Prop :=
    cell 137 t 3 0 = false ∧ cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false ∧
      (cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2) = false

  have even_step (n t : ℕ) (hn : n%2=0) (hp : 0<n) :
      axis (t+1) n = (!axis t n || (axis t (n-1) ^^ axis t (n+1))) := by
    have he : (n : ℤ)%2=0 := by omega
    simpa only [axis, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_add, he, if_true]
      using local_rules.2.2.2 t (n:ℤ)

  have north_free (t : ℕ) (h : north t = false) :
      cell 137 t 6 1=false ∧ cell 137 t 8 1=false ∧ cell 137 t 7 2=false ∧ axis t 7=false := by
    have dom := local_rules.1 t
    have a := dom 6 1 (by decide)
    have b := dom 8 1 (by decide)
    have c := dom 7 2 (by decide)
    have d := dom 7 0 (by decide)
    change cell 137 t 7 1 = false at h
    change _ ∧ _ ∧ _ ∧ cell 137 t 7 0 = false
    norm_num at a b c d
    grind

  have north_next (t : ℕ) :
      north (t+1) = ((!north t) ^^ (transverse t ^^ axis t 7)) := by
    cases hc : north t with
    | false =>
      obtain ⟨he,hw,hn,hs⟩ := north_free t hc
      change cell 137 t 7 0=false at hs
      change cell 137 t 7 1=false at hc
      change (137:ℕ).testBit ((cell 137 t 7 1).toNat + 2*((cell 137 t 8 1).toNat+
        (cell 137 t 6 1).toNat+(cell 137 t 7 2).toNat+(cell 137 t 7 0).toNat)) = _
      rw [hc,he,hw,hn,hs]
      simp [transverse, axis, he,hw,hn,hs]
    | true =>
      change cell 137 t 7 1=true at hc
      change (137:ℕ).testBit ((cell 137 t 7 1).toNat + 2*((cell 137 t 8 1).toNat+
        (cell 137 t 6 1).toNat+(cell 137 t 7 2).toNat+(cell 137 t 7 0).toNat)) = _
      rw [hc]
      dsimp only [transverse, axis]
      cases cell 137 t 8 1 <;> cases cell 137 t 6 1 <;> cases cell 137 t 7 2 <;>
        cases cell 137 t 7 0 <;> decide

  have north_birth (t : ℕ) (hc : north t=false) : north (t+1)=true := by
    obtain ⟨a,b,c,d⟩ := north_free t hc
    rw [north_next,hc,d]
    simp [transverse,a,b,c]

  have pulse_next (t : ℕ) :
      axis (t+1) 7 = !(axis t 6 || axis t 8 || north t) := by
    exact local_rules.2.2.2 t 7

  let lit (t : ℕ) : Bool := decide (t%3≠2)

  let pulseAt (t : ℕ) : Bool := decide (t%3=0)

  have clocks (t : ℕ) :
      lit (t+1) = (!lit t || pulseAt t) ∧ lit (t+1) = (!lit t ^^ pulseAt t) ∧
      pulseAt (t+1) = !lit t := by
    rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h
    · simp [lit,pulseAt,h,show (t+1)%3=1 by omega]
    · simp [lit,pulseAt,h,show (t+1)%3=2 by omega]
    · simp [lit,pulseAt,h,show (t+1)%3=0 by omega]

  have north_of_pulses (hp : ∀ t, 12 ≤ t → Pulse t) (t : ℕ) (ht : 12 ≤ t) :
      north t = lit t := by
    have cancel (i : ℕ) (hi : 12 ≤ i) (hr : i%3=2) : north i=false := by
      have q := (hp (i+1) (by omega)).2.2.1
      rw [show (i+1)%3=0 by omega, pulse_next] at q
      cases h : north i <;> simp_all
    by_cases h2 : t%3=2
    · simpa [lit,h2] using cancel t ht h2
    by_cases h0 : t%3=0
    · have q := (hp t ht).2.2.1
      rw [h0] at q
      have hh := (local_rules.1 t 7 0 (by decide) q).2.2.1
      simpa [lit, h2, north] using hh
    · have q := cancel (t+1) (by omega) (by omega)
      cases h : north t with
      | false => rw [north_birth t h] at q; contradiction
      | true => simp [lit,h2]

  have shell_of_pulses (hp : ∀ t, 12 ≤ t → Pulse t) (t : ℕ) (ht : 12 ≤ t) : Shell t := by
    have q := hp t ht
    refine ⟨q.1,q.2.1,q.2.2.2,?_⟩
    have e := north_next t
    rw [north_of_pulses hp (t+1) (by omega), north_of_pulses hp t ht,q.2.2.1] at e
    rw [(clocks t).2.1] at e
    change ((!lit t) ^^ pulseAt t) = ((!lit t) ^^ (transverse t ^^ pulseAt t)) at e
    change transverse t=false
    have cancel : ∀ a b c : Bool, (!a ^^ b) = (!a ^^ (c ^^ b)) → c = false := by decide
    exact cancel (lit t) (pulseAt t) (transverse t) e

  let Star (t : ℕ) : Prop :=
    axis t 6=lit t ∧ axis t 8=lit t ∧ north t=lit t ∧ axis t 7=pulseAt t

  have star_at_twelve : Star 12 := by
    have ho : axis 12 7 = true := (initial_window 7).trans (by decide)
    exact ⟨(initial_window 6).trans (by decide), (initial_window 8).trans (by decide),
      (local_rules.1 12 7 0 (by decide) ho).2.2.1, ho⟩

  have star_next (t : ℕ) (h : Star t) (s : Shell t) : Star (t+1) := by
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨_,h5,h9,par⟩ := s
    change axis t 5=false at h5
    change axis t 9=false at h9
    change transverse t=false at par
    have c6 := even_step 6 t (by decide) (by decide)
    have c8 := even_step 8 t (by decide) (by decide)
    change axis (t+1) 6 = (!axis t 6 || (axis t 5 ^^ axis t 7)) at c6
    change axis (t+1) 8 = (!axis t 8 || (axis t 7 ^^ axis t 9)) at c8
    rcases clocks t with ⟨k, l, m⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa [a,d,h5,k] using c6
    · simpa [b,d,h9,k] using c8
    · simpa [c,d,par,l] using north_next t
    · simpa [a,b,c,m] using pulse_next t

  change (∀ t, 12 ≤ t → Pulse t) ↔ H1 ∧ H2
  constructor
  · intro hp
    have hs := shell_of_pulses hp
    exact ⟨fun t ht => ⟨(hs t ht).1, (hs t ht).2.1, (hs t ht).2.2.1⟩,
      fun t ht => (hs t ht).2.2.2⟩
  · rintro ⟨quiet, balanced⟩ t ht
    have hs (i : ℕ) (hi : 12 ≤ i) : Shell i :=
      ⟨(quiet i hi).1, (quiet i hi).2.1, (quiet i hi).2.2, balanced i hi⟩
    have st : Star t := by
      induction t, ht using Nat.le_induction with
      | base => exact star_at_twelve
      | succ n hn ih => exact star_next n ih (hs n hn)
    exact ⟨(quiet t ht).1, (quiet t ht).2.1, st.2.2.2, (quiet t ht).2.2⟩

/-- Both conditions are necessary for the central axis pattern. -/
theorem activity_iff : OMA.R_oeis_a279144_R1.H2 ↔ H1 ∧ H2 :=
  decode_register.trans (axis_pulses.trans oscillator_balance)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1.H2 := by
  intro quiet balanced
  exact activity_iff.mpr ⟨quiet, balanced⟩

end OMA.R_oeis_a279144_R1_H2_R2
