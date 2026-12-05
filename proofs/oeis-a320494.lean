import OMAStatements.S_oeis_a320494

namespace OMA.A320494Proof

open OMA.S_oeis_a320494

section GraphAndDistance

def qOf (p : Point) : ℤ := (p.1 - 4 * p.2) / 7

def rFin (p : Point) : Fin 7 :=
  ⟨((p.1 - 4 * p.2) % 7).toNat, by omega⟩

def pOf (q y : ℤ) (r : Fin 7) : Point := (7 * q + 4 * y + (r.val : ℤ), y)

lemma pOf_eq (p : Point) : pOf (qOf p) p.2 (rFin p) = p :=
  Prod.ext (by dsimp [pOf, qOf, rFin]; omega) rfl

lemma qOf_pOf (q y : ℤ) (r : Fin 7) : qOf (pOf q y r) = q := by
  dsimp [qOf, pOf]; omega

lemma rFin_pOf (q y : ℤ) (r : Fin 7) : rFin (pOf q y r) = r := by
  ext; dsimp [rFin, pOf]; omega

def dirVec : Fin 6 → Point
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (-1, 1)
  | 5 => (1, -1)

def forbR (r : Fin 7) (d : Point) : Bool :=
  (r.val == 0 && (d == (1, 0) || d == (0, 1))) || (r.val == 1 && d == (-1, 1))

lemma forbidden_iff (p d : Point) : forbidden p d ↔ forbR (rFin p) d = true := by
  rcases p with ⟨x, y⟩
  rcases d with ⟨dx, dy⟩
  set r1 : ℤ := (x - y / 2) % 7
  set r2 : ℤ := (x - 4 * y) % 7
  set b : ℤ := y % 2
  have hb : b = 0 ∨ b = 1 := by omega
  have hr1 : 0 ≤ r1 ∧ r1 < 7 := by omega
  have hrel : (b = 0 ∧ r2 = r1) ∨ (b = 1 ∧ r2 = (r1 + 3) % 7) := by
    rcases hb with h0 | h1
    · left
      refine ⟨h0, ?_⟩
      have hsub : x - 4 * y = (x - y / 2) - 7 * (y / 2) := by omega
      dsimp only [r2, r1]
      rw [hsub]; omega
    · right
      refine ⟨h1, ?_⟩
      have hsub : x - 4 * y = (x - y / 2) + 3 - 7 * (y / 2 + 1) := by omega
      dsimp only [r2, r1]
      rw [hsub]; omega
  unfold forbidden cell forbR rFin
  change (((r1, b), (dx, dy)) ∈
    ([((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (-1, 1)),
      ((4, 1), (0, 1)), ((4, 1), (1, 0)), ((5, 1), (-1, 1))] : List (Point × Point))) ↔
    ((r2.toNat == 0 && ((dx, dy) == (1, 0) || (dx, dy) == (0, 1))) ||
      (r2.toNat == 1 && (dx, dy) == (-1, 1))) = true
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  rcases hrel with ⟨h0, h2⟩ | ⟨h1, h2⟩
  · rw [h0, h2]; omega
  · rw [h1, h2]; omega

def allowedR (r : Fin 7) (di : Fin 6) : Bool :=
  let v := dirVec di
  let r' : Fin 7 := ⟨(((r.val : ℤ) + v.1 - 4 * v.2) % 7).toNat, by omega⟩
  !forbR r v && !forbR r' (-v)

lemma rFin_add_dir (p : Point) (di : Fin 6) :
    rFin (p + dirVec di) =
      ⟨(((rFin p).val : ℤ) + (dirVec di).1 - 4 * (dirVec di).2) % 7 |>.toNat, by omega⟩ := by
  ext
  dsimp [rFin]
  omega

lemma adj_iff (p q : Point) :
    packingGraph.Adj p q ↔ ∃ di : Fin 6, q = p + dirVec di ∧ allowedR (rFin p) di = true := by
  unfold packingGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨hmem, hf1, hf2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hex : ∃ di : Fin 6, q - p = dirVec di := by
        rcases hmem with h | h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
      rcases hex with ⟨di, hdi⟩
      have hq : q = p + dirVec di := by rw [← hdi]; abel
      refine ⟨di, hq, ?_⟩
      rw [forbidden_iff] at hf1 hf2
      unfold allowedR
      dsimp only
      rw [← rFin_add_dir p di, ← hq]
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      have hneg : -(q - p) = -dirVec di := by rw [hdi]
      rw [hdi] at hf1
      rw [hneg] at hf2
      exact ⟨Bool.eq_false_iff.mpr hf1, Bool.eq_false_iff.mpr hf2⟩
    · rcases h with ⟨hmem, hf1, hf2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hex : ∃ di : Fin 6, q - p = dirVec di := by
        rcases hmem with h | h | h | h | h | h
        · exact ⟨1, by rw [← neg_sub, h]; rfl⟩
        · exact ⟨0, by rw [← neg_sub, h]; rfl⟩
        · exact ⟨3, by rw [← neg_sub, h]; rfl⟩
        · exact ⟨2, by rw [← neg_sub, h]; rfl⟩
        · exact ⟨5, by rw [← neg_sub, h]; rfl⟩
        · exact ⟨4, by rw [← neg_sub, h]; rfl⟩
      rcases hex with ⟨di, hdi⟩
      have hq : q = p + dirVec di := by rw [← hdi]; abel
      refine ⟨di, hq, ?_⟩
      rw [forbidden_iff] at hf1 hf2
      unfold allowedR
      dsimp only
      rw [← rFin_add_dir p di, ← hq]
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      have hpq : p - q = -dirVec di := by rw [← neg_sub, hdi]
      have hneg : -(p - q) = dirVec di := by rw [hpq, neg_neg]
      rw [hpq] at hf1
      rw [hneg] at hf2
      exact ⟨Bool.eq_false_iff.mpr hf2, Bool.eq_false_iff.mpr hf1⟩
  · rintro ⟨di, rfl, hall⟩
    have hne : p ≠ p + dirVec di := by
      intro heq
      have h0 : dirVec di = 0 := by
        have := congrArg (fun x => x - p) heq
        simpa using this.symm
      fin_cases di <;> simp [dirVec, Prod.ext_iff] at h0
    refine ⟨hne, Or.inl ?_⟩
    have hsub : p + dirVec di - p = dirVec di := by abel
    rw [hsub]
    unfold allowedR at hall
    dsimp only at hall
    rw [← rFin_add_dir p di, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hall
    refine ⟨?_, ?_, ?_⟩
    · fin_cases di <;> simp [dirVec]
    · rw [forbidden_iff]; simp [hall.1]
    · rw [forbidden_iff]; simp [hall.2]

def AB : Fin 12 → ℤ × ℤ
  | 0 => (7, 4)
  | 1 => (8, 5)
  | 2 => (7, 5)
  | 3 => (5, 4)
  | 4 => (0, 1)
  | 5 => (-3, -1)
  | 6 => (-7, -4)
  | 7 => (-8, -5)
  | 8 => (-7, -5)
  | 9 => (-5, -4)
  | 10 => (0, -1)
  | 11 => (3, 1)

def cC (r : Fin 7) : ℤ :=
  match r.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | _ => 3

def cOff (k : Fin 12) (r : Fin 7) : ℤ :=
  match k.val with
  | 0 => (r.val : ℤ) + if r.val == 1 then 1 else 0
  | 1 => (r.val : ℤ) + if r.val == 0 then 0 else 1
  | 2 => (r.val : ℤ) + 1
  | 3 => (r.val : ℤ) - if 4 ≤ r.val then 1 else 0
  | 4 => if r.val == 3 then 1 else 0
  | 5 => -cC r
  | 6 => -(r.val : ℤ)
  | 7 => -((r.val : ℤ) + if r.val == 0 then 0 else 1)
  | 8 => -(r.val : ℤ) + if r.val == 0 then 1 else 0
  | 9 => -((r.val : ℤ) - if 4 ≤ r.val then 1 else 0)
  | 10 => 0
  | _ => cC r

def F (k : Fin 12) (p : Point) : ℤ :=
  (AB k).1 * qOf p + (AB k).2 * p.2 + cOff k (rFin p)

lemma F_pOf (k : Fin 12) (q y : ℤ) (r : Fin 7) :
    F k (pOf q y r) = (AB k).1 * q + (AB k).2 * y + cOff k r := by
  unfold F
  rw [qOf_pOf, rFin_pOf]
  rfl

def delta (r : Fin 7) (di : Fin 6) (k : Fin 12) : ℤ :=
  let v := dirVec di
  let dq := ((r.val : ℤ) + v.1 - 4 * v.2) / 7
  let r' : Fin 7 := ⟨(((r.val : ℤ) + v.1 - 4 * v.2) % 7).toNat, by omega⟩
  (AB k).1 * dq + (AB k).2 * v.2 + cOff k r' - cOff k r

lemma F_add_dir (k : Fin 12) (p : Point) (di : Fin 6) :
    F k (p + dirVec di) = F k p + delta (rFin p) di k := by
  have hq : qOf (p + dirVec di) =
      qOf p + (((rFin p).val : ℤ) + (dirVec di).1 - 4 * (dirVec di).2) / 7 := by
    dsimp [qOf, rFin]
    omega
  unfold F delta
  rw [hq, rFin_add_dir]
  change (AB k).1 * (qOf p + (((rFin p).val : ℤ) + (dirVec di).1 - 4 * (dirVec di).2) / 7) +
      (AB k).2 * (p.2 + (dirVec di).2) + _ = _
  ring

def DInt (p : Point) : ℤ :=
  (List.finRange 12).foldl (fun acc k => max acc (F k p)) (F 0 p)

lemma le_DInt (p : Point) (k : Fin 12) : F k p ≤ DInt p := by
  have hgen : ∀ (l : List (Fin 12)) (a : ℤ),
      a ≤ l.foldl (fun acc j => max acc (F j p)) a ∧
      ∀ j ∈ l, F j p ≤ l.foldl (fun acc j => max acc (F j p)) a := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x xs ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a (F x p))
      refine ⟨(le_max_left _ _).trans h1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hxs
      · exact (le_max_right _ _).trans h1
      · exact h2 j hxs
  exact (hgen (List.finRange 12) (F 0 p)).2 k (List.mem_finRange k)

lemma DInt_le_iff (p : Point) (M : ℤ) : DInt p ≤ M ↔ ∀ k : Fin 12, F k p ≤ M := by
  constructor
  · intro h k; exact (le_DInt p k).trans h
  · intro h
    have hgen : ∀ (l : List (Fin 12)) (a : ℤ),
        a ≤ M → (∀ j ∈ l, F j p ≤ M) → l.foldl (fun acc j => max acc (F j p)) a ≤ M := by
      intro l
      induction l with
      | nil => intro a ha _; exact ha
      | cons x xs ih =>
        intro a ha hxs
        exact ih (max a (F x p)) (max_le ha (hxs x List.mem_cons_self))
          (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
    exact hgen (List.finRange 12) (F 0 p) (h 0) (fun j _ => h j)

lemma exists_F_eq_DInt (p : Point) : ∃ k : Fin 12, F k p = DInt p := by
  have hgen : ∀ (l : List (Fin 12)) (a : ℤ),
      l.foldl (fun acc j => max acc (F j p)) a = a ∨
      ∃ j ∈ l, l.foldl (fun acc j => max acc (F j p)) a = F j p := by
    intro l
    induction l with
    | nil => intro a; exact Or.inl rfl
    | cons x xs ih =>
      intro a
      rcases ih (max a (F x p)) with h | ⟨j, hj, h⟩
      · rcases max_choice a (F x p) with hm | hm
        · exact Or.inl (by simp only [List.foldl_cons]; rw [h, hm])
        · exact Or.inr ⟨x, List.mem_cons_self, by simp only [List.foldl_cons]; rw [h, hm]⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, by simpa only [List.foldl_cons] using h⟩
  rcases hgen (List.finRange 12) (F 0 p) with h | ⟨j, _, h⟩
  · exact ⟨0, h.symm⟩
  · exact ⟨j, h.symm⟩

def D (p : Point) : ℕ :=
  if p = (0, 0) then 0 else (DInt p).toNat

lemma F0_ge_x (p : Point) : p.1 ≤ F 0 p := by
  have hp := pOf_eq p
  have hF : F 0 p = 7 * qOf p + 4 * p.2 + (((rFin p).val : ℤ) + if (rFin p).val == 1 then 1 else 0) := rfl
  have hx : p.1 = 7 * qOf p + 4 * p.2 + ((rFin p).val : ℤ) := by
    have := congrArg Prod.fst hp; simpa [pOf] using this.symm
  omega

lemma F6_eq_neg_x (p : Point) : F 6 p = -p.1 := by
  have hp := pOf_eq p
  have hF : F 6 p = (-7) * qOf p + (-4) * p.2 + -((rFin p).val : ℤ) := rfl
  have hx : p.1 = 7 * qOf p + 4 * p.2 + ((rFin p).val : ℤ) := by
    have := congrArg Prod.fst hp; simpa [pOf] using this.symm
  omega

lemma F4_ge_y (p : Point) : p.2 ≤ F 4 p := by
  have hF : F 4 p = 0 * qOf p + 1 * p.2 + (if (rFin p).val == 3 then 1 else 0) := rfl
  omega

lemma F10_eq_neg_y (p : Point) : F 10 p = -p.2 := by
  have hF : F 10 p = 0 * qOf p + (-1) * p.2 + 0 := rfl
  omega

lemma DInt_ge_coords (p : Point) : |p.1| ≤ DInt p ∧ |p.2| ≤ DInt p := by
  have h0 := (F0_ge_x p).trans (le_DInt p 0)
  have h6 := le_DInt p 6
  rw [F6_eq_neg_x] at h6
  have h4 := (F4_ge_y p).trans (le_DInt p 4)
  have h10 := le_DInt p 10
  rw [F10_eq_neg_y] at h10
  exact ⟨abs_le.mpr ⟨by omega, h0⟩, abs_le.mpr ⟨by omega, h4⟩⟩

lemma DInt_pos {p : Point} (hp : p ≠ (0, 0)) : 1 ≤ DInt p := by
  have ⟨hx, hy⟩ := DInt_ge_coords p
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  by_contra h
  have hx0 : p.1 = 0 := by omega
  have hy0 : p.2 = 0 := by omega
  exact hp (Prod.ext hx0 hy0)

lemma D_cast_eq {p : Point} (hp : p ≠ (0, 0)) : (D p : ℤ) = DInt p := by
  unfold D
  rw [if_neg hp]
  have := DInt_pos hp
  omega

lemma D_eq_zero_iff (p : Point) : D p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    by_contra hp
    have := D_cast_eq hp
    have := DInt_pos hp
    omega
  · rintro rfl; simp [D]

lemma delta_le_one :
    ∀ r : Fin 7, ∀ di : Fin 6, ∀ k : Fin 12,
      allowedR r di = true → delta r di k ≤ 1 := by
  decide

lemma D_step {p q : Point} (h : packingGraph.Adj p q) : D q ≤ D p + 1 := by
  rw [adj_iff] at h
  rcases h with ⟨di, rfl, hall⟩
  by_cases hp : p = (0, 0)
  · subst hp
    have hD0 : D (0, 0) = 0 := by simp [D]
    rw [hD0]
    fin_cases di <;> revert hall <;> decide
  · by_cases hq : p + dirVec di = (0, 0)
    · rw [hq]; simp [D]
    · have hle : DInt (p + dirVec di) ≤ DInt p + 1 := by
        rw [DInt_le_iff]
        intro k
        rw [F_add_dir]
        have h1 := le_DInt p k
        have h2 := delta_le_one (rFin p) di k hall
        omega
      have hDp := D_cast_eq hp
      have hDq := D_cast_eq hq
      omega

lemma D_walk_le : ∀ {a b : Point} (w : packingGraph.Walk a b), D b ≤ D a + w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj w' => by
    have h1 := D_step hadj
    have h2 := D_walk_le w'
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma D_le_edist (p : Point) : (D p : ℕ∞) ≤ packingGraph.edist (0, 0) p := by
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  have h := D_walk_le w
  have h0 : D (0, 0) = 0 := by simp [D]
  rw [h0, zero_add] at h
  exact Nat.cast_le.mpr h

def farkasTriple (k j m : Fin 12) : ℤ × ℤ × ℤ :=
  let aj := (AB j).1; let bj := (AB j).2
  let ak := (AB k).1; let bk := (AB k).2
  let am := (AB m).1; let bm := (AB m).2
  let cj := aj * bk - bj * ak
  let cm := am * bk - bm * ak
  if cj == 0 then (1, if j == k then 1 else -1, 0)
  else if cm == 0 then (0, 0, 0)
  else
    let s1 : ℤ := if 0 < cm then 1 else -1
    let wj0 := s1 * cm
    let wm0 := s1 * cj
    let den := if ak != 0 then ak else bk
    let s2 : ℤ := if 0 < den then 1 else -1
    let wj := s2 * den * wj0
    let wm := s2 * den * wm0
    let wk := s2 * if ak != 0 then wj0 * aj - wm0 * am else wj0 * bj - wm0 * bm
    (wj, wk, wm)

def strictIdx (k : Fin 12) (r : Fin 7) (b : Bool) (l : Fin 12) : Bool :=
  decide (l.val < k.val) ||
    (decide (k.val = 0) && (decide (r.val = 0) || decide (r.val = 1)) && !b && decide (l.val = 11))

def eqIdx (k : Fin 12) (r : Fin 7) (b : Bool) (l : Fin 12) : Bool :=
  decide (k.val = 0) && (decide (r.val = 0) || decide (r.val = 1)) && b && decide (l.val = 11)

def checkFarkas (k : Fin 12) (r : Fin 7) (b : Bool) (di : Fin 6) (j m : Fin 12) : Bool :=
  let dj := delta r di j
  if dj == -1 then true
  else if dj == 0 && strictIdx k r b j then true
  else
    let t := farkasTriple k j m
    let wj := t.1; let wk := t.2.1; let wm := t.2.2
    let dmin : ℤ := if b then 4 else 2
    let wD := wj - (wk + wm)
    let sm : ℤ := if 0 < wm && strictIdx k r b m then wm else 0
    let C := wj * cOff j r - wk * cOff k r - wm * cOff m r
    decide (0 < wj) &&
    decide (wj * (AB j).1 = wk * (AB k).1 + wm * (AB m).1) &&
    decide (wj * (AB j).2 = wk * (AB k).2 + wm * (AB m).2) &&
    (decide (0 ≤ wm) || eqIdx k r b m) &&
    decide (0 ≤ wD) &&
    decide (-dmin * wD - sm + C ≤ -wj * dj - 1)

lemma exists_good_dir :
    ∀ k : Fin 12, ∀ r : Fin 7, ∀ b : Bool,
      (b = true → k.val = 0 ∧ (r.val = 0 ∨ r.val = 1)) →
      ∃ di : Fin 6, allowedR r di = true ∧
        ∀ j : Fin 12, ∃ m : Fin 12, checkFarkas k r b di j m = true := by
  decide +kernel

lemma checkFarkas_sound {p : Point} {k : Fin 12} {b : Bool} {di : Fin 6} {j m : Fin 12}
    (hD2 : 2 ≤ DInt p)
    (hFk : F k p = DInt p)
    (hflt : ∀ l : Fin 12, l.val < k.val → F l p ≤ DInt p - 1)
    (hb_eq : k.val = 0 → ((rFin p).val = 0 ∨ (rFin p).val = 1) → b = true → F 11 p = DInt p)
    (hb_lt : k.val = 0 → ((rFin p).val = 0 ∨ (rFin p).val = 1) → b = false → F 11 p ≤ DInt p - 1)
    (hb_D4 : b = true → 4 ≤ DInt p)
    (hchk : checkFarkas k (rFin p) b di j m = true) :
    F j p + delta (rFin p) di j ≤ DInt p - 1 := by
  set r := rFin p
  have hstrict_imp : ∀ l : Fin 12, strictIdx k r b l = true → F l p ≤ DInt p - 1 := by
    intro l hl
    unfold strictIdx at hl
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
    rcases hl with hlt | ⟨⟨⟨hk0, hr01⟩, hbf⟩, hl11⟩
    · exact hflt l hlt
    · rw [show l = 11 from Fin.ext hl11]
      exact hb_lt hk0 hr01 hbf
  have heq_imp : ∀ l : Fin 12, eqIdx k r b l = true → F l p = DInt p := by
    intro l hl
    unfold eqIdx at hl
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    rcases hl with ⟨⟨⟨hk0, hr01⟩, hbt⟩, hl11⟩
    rw [show l = 11 from Fin.ext hl11]
    exact hb_eq hk0 hr01 hbt
  unfold checkFarkas at hchk
  dsimp only at hchk
  by_cases h1 : delta r di j = -1
  · have hle := le_DInt p j; omega
  · have h1b : (delta r di j == -1) = false := beq_false_of_ne h1
    rw [h1b] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2 : (delta r di j == 0 && strictIdx k r b j) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      have := hstrict_imp j h2.2
      omega
    · rw [Bool.eq_false_iff.mpr h2] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hwj, hlin1⟩, hlin2⟩, hwm_ok⟩, hwD⟩, hineq⟩
      set wj := (farkasTriple k j m).1
      set wk := (farkasTriple k j m).2.1
      set wm := (farkasTriple k j m).2.2
      have hcomb : wj * F j p = wk * F k p + wm * F m p +
          (wj * cOff j r - wk * cOff k r - wm * cOff m r) := by
        unfold F
        change wj * ((AB j).1 * qOf p + (AB j).2 * p.2 + cOff j r) =
          wk * ((AB k).1 * qOf p + (AB k).2 * p.2 + cOff k r) +
          wm * ((AB m).1 * qOf p + (AB m).2 * p.2 + cOff m r) +
          (wj * cOff j r - wk * cOff k r - wm * cOff m r)
        linear_combination qOf p * hlin1 + p.2 * hlin2
      have hm_bound : wm * F m p ≤ wm * DInt p -
          (if 0 < wm ∧ strictIdx k r b m = true then wm else 0) := by
        split_ifs with hsm
        · have := hstrict_imp m hsm.2
          nlinarith
        · rw [sub_zero]
          rcases hwm_ok with hwm_nn | hmeq
          · have := le_DInt p m; nlinarith
          · rw [heq_imp m hmeq]
      have hdmin_le : (if b = true then (4 : ℤ) else 2) ≤ DInt p := by
        cases b
        · simpa using hD2
        · simpa using hb_D4 rfl
      have hD_term : -(DInt p) * (wj - (wk + wm)) ≤
          (-(if b = true then (4 : ℤ) else 2)) * (wj - (wk + wm)) := by nlinarith
      have hcalc : wj * (F j p + delta r di j) - wj * DInt p =
          -(DInt p) * (wj - (wk + wm)) + (wm * F m p - wm * DInt p) +
            (wj * cOff j r - wk * cOff k r - wm * cOff m r) + wj * delta r di j := by
        rw [mul_add, hcomb, hFk]; ring
      have hmul : wj * (F j p + delta r di j) ≤ wj * DInt p - 1 := by linarith
      have hlt_mul : wj * (F j p + delta r di j) < wj * DInt p := by omega
      have : F j p + delta r di j < DInt p := lt_of_mul_lt_mul_left hlt_mul (by omega)
      omega

lemma DInt_le_one_cases {p : Point} (hp : p ≠ (0, 0)) (hD : DInt p ≤ 1) :
    p = (-1, 0) ∨ p = (0, -1) ∨ p = (-1, 1) ∨ p = (1, -1) := by
  have ⟨hx, hy⟩ := DInt_ge_coords p
  have hx1 : -1 ≤ p.1 ∧ p.1 ≤ 1 := abs_le.mp (hx.trans hD)
  have hy1 : -1 ≤ p.2 ∧ p.2 ≤ 1 := abs_le.mp (hy.trans hD)
  rcases p with ⟨x, y⟩
  dsimp only at hx1 hy1
  have hxc : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hyc : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hxc with rfl | rfl | rfl <;> rcases hyc with rfl | rfl | rfl
  · exfalso; have : DInt (-1, -1) = 2 := by decide
    omega
  · left; rfl
  · right; right; left; rfl
  · right; left; rfl
  · exact False.elim (hp rfl)
  · exfalso; have : DInt (0, 1) = 2 := by decide
    omega
  · right; right; right; rfl
  · exfalso; have : DInt (1, 0) = 2 := by decide
    omega
  · exfalso; have : DInt (1, 1) = 3 := by decide
    omega

lemma exists_descent (p : Point) (hp : p ≠ (0, 0)) :
    ∃ q : Point, packingGraph.Adj q p ∧ D q < D p := by
  by_cases hD1 : DInt p ≤ 1
  · refine ⟨(0, 0), ?_, ?_⟩
    · rw [adj_iff]
      rcases DInt_le_one_cases hp hD1 with rfl | rfl | rfl | rfl
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨5, by decide, by decide⟩
    · have h0 : D (0, 0) = 0 := by simp [D]
      have hDp := D_cast_eq hp
      have hpos := DInt_pos hp
      omega
  · have hD2 : 2 ≤ DInt p := by omega
    have hne_set : ((Finset.univ : Finset (Fin 12)).filter (fun k => F k p = DInt p)).Nonempty := by
      obtain ⟨k, hk⟩ := exists_F_eq_DInt p
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let k := ((Finset.univ : Finset (Fin 12)).filter (fun k => F k p = DInt p)).min' hne_set
    have hFk : F k p = DInt p :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
    have hflt : ∀ l : Fin 12, l.val < k.val → F l p ≤ DInt p - 1 := by
      intro l hl
      have hle := le_DInt p l
      have hne : F l p ≠ DInt p := by
        intro heq
        have hmem : l ∈ (Finset.univ : Finset (Fin 12)).filter (fun j => F j p = DInt p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hk_le : k ≤ l := Finset.min'_le _ l hmem
        exact Nat.not_le_of_lt hl hk_le
      omega
    let b : Bool := decide (k.val = 0 ∧ ((rFin p).val = 0 ∨ (rFin p).val = 1) ∧ F 11 p = DInt p)
    have hb_imp : b = true → k.val = 0 ∧ ((rFin p).val = 0 ∨ (rFin p).val = 1) := by
      intro hb
      simp only [b, decide_eq_true_eq] at hb
      exact ⟨hb.1, hb.2.1⟩
    have hb_eq : k.val = 0 → ((rFin p).val = 0 ∨ (rFin p).val = 1) → b = true → F 11 p = DInt p := by
      intro _ _ hb
      simp only [b, decide_eq_true_eq] at hb
      exact hb.2.2
    have hb_lt : k.val = 0 → ((rFin p).val = 0 ∨ (rFin p).val = 1) → b = false → F 11 p ≤ DInt p - 1 := by
      intro hk0 hr01 hbf
      have hle := le_DInt p 11
      have hne : F 11 p ≠ DInt p := by
        intro heq
        have : b = true := decide_eq_true ⟨hk0, hr01, heq⟩
        rw [this] at hbf; contradiction
      omega
    have hb_D4 : b = true → 4 ≤ DInt p := by
      intro hb
      simp only [b, decide_eq_true_eq] at hb
      rcases hb with ⟨hk0, hr01, hF11⟩
      have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq] at hFk
      unfold F at hFk hF11
      dsimp [AB, cOff, cC] at hFk hF11
      rcases hr01 with hr0 | hr1
      · rw [hr0] at hFk hF11; simp only [beq_iff_eq, zero_ne_one, ↓reduceIte] at hFk hF11; omega
      · rw [hr1] at hFk hF11; simp only [beq_self_eq_true, ↓reduceIte] at hFk hF11; omega
    obtain ⟨di, hall, hcert⟩ := exists_good_dir k (rFin p) b hb_imp
    refine ⟨p + dirVec di, ?_, ?_⟩
    · exact (adj_iff p (p + dirVec di)).mpr ⟨di, rfl, hall⟩ |>.symm
    · by_cases hq0 : p + dirVec di = (0, 0)
      · rw [hq0]
        have h0 : D (0, 0) = 0 := by simp [D]
        have hDp := D_cast_eq hp
        omega
      · have hle : DInt (p + dirVec di) ≤ DInt p - 1 := by
          rw [DInt_le_iff]
          intro j
          rw [F_add_dir]
          obtain ⟨m, hm⟩ := hcert j
          exact checkFarkas_sound hD2 hFk hflt hb_eq hb_lt hb_D4 hm
        have hDp := D_cast_eq hp
        have hDq := D_cast_eq hq0
        omega

lemma edist_le_D (p : Point) : packingGraph.edist (0, 0) p ≤ (D p : ℕ∞) := by
  suffices ∀ n : ℕ, ∀ p : Point, D p = n → packingGraph.edist (0, 0) p ≤ (n : ℕ∞) by
    exact this (D p) p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hDp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp0 : p = (0, 0) := (D_eq_zero_iff p).mp hDp
      subst hp0
      simp
    · have hp : p ≠ (0, 0) := by
        intro h0; rw [h0] at hDp; simp [D] at hDp; omega
      obtain ⟨q, hadj, hDq_lt⟩ := exists_descent p hp
      have h1 : packingGraph.edist (0, 0) q ≤ (D q : ℕ∞) := ih (D q) (by omega) q rfl
      have h2 : packingGraph.edist q p ≤ 1 := by
        rw [SimpleGraph.edist_eq_sInf]
        refine sInf_le ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
      have htri := SimpleGraph.edist_triangle (G := packingGraph) (u := (0, 0)) (v := q) (w := p)
      have hadd : (D q : ℕ∞) + 1 ≤ (n : ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact Nat.cast_le.mpr (by omega)
      exact htri.trans ((add_le_add h1 h2).trans hadd)

lemma edist_eq_D (p : Point) : packingGraph.edist (0, 0) p = (D p : ℕ∞) :=
  le_antisymm (edist_le_D p) (D_le_edist p)

lemma a_eq_ncard_D (n : ℕ) : a n = ({p : Point | D p = n}.ncard : ℤ) := by
  unfold a
  congr 2
  ext p
  simp [edist_eq_D]

end GraphAndDistance

section Periodicity

def wQ : Fin 12 → ℤ
  | 0 => 9 | 1 => 5 | 2 => 0 | 3 => -5 | 4 => -9 | 5 => -10
  | 6 => -9 | 7 => -5 | 8 => 0 | 9 => 5 | 10 => 9 | 11 => 10

def wY : Fin 12 → ℤ
  | 0 => -12 | 1 => -5 | 2 => 3 | 3 => 10 | 4 => 15 | 5 => 15
  | 6 => 12 | 7 => 5 | 8 => -3 | 9 => -10 | 10 => -15 | 11 => -15

def W (k : Fin 12) : Point := (7 * wQ k + 4 * wY k, wY k)

def dW (k j : Fin 12) : ℤ := (AB j).1 * wQ k + (AB j).2 * wY k

def stepK (k : Fin 12) : ℤ := if k.val % 2 == 0 then 3 else 5

def nextK (k : Fin 12) : Fin 12 := ⟨(k.val + 1) % 12, by omega⟩

def prevK (k : Fin 12) : Fin 12 := ⟨(k.val + 11) % 12, by omega⟩

lemma rFin_add_W (p : Point) (k : Fin 12) : rFin (p + W k) = rFin p := by
  ext; dsimp [rFin, W]
  omega

lemma rFin_sub_W (p : Point) (k : Fin 12) : rFin (p - W k) = rFin p := by
  ext; dsimp [rFin, W]
  omega

lemma F_add_W (j k : Fin 12) (p : Point) : F j (p + W k) = F j p + dW k j := by
  have hq : qOf (p + W k) = qOf p + wQ k := by
    dsimp [qOf, W]
    omega
  unfold F dW
  rw [hq, rFin_add_W]
  change (AB j).1 * (qOf p + wQ k) + (AB j).2 * (p.2 + wY k) + _ = _
  ring

lemma F_sub_W (j k : Fin 12) (p : Point) : F j (p - W k) = F j p - dW k j := by
  have h := F_add_W j k (p - W k)
  rw [sub_add_cancel] at h
  linarith

lemma dW_props :
    ∀ k : Fin 12,
      dW k k = 15 ∧
      dW k (prevK k) = 15 ∧
      dW k (nextK k) = 15 - stepK k ∧
      ∀ j : Fin 12, dW k j ≤ 15 := by
  decide

lemma AB_consec_props :
    ∀ k : Fin 12,
      (AB k).1 * (AB (nextK k)).2 - (AB (nextK k)).1 * (AB k).2 = stepK k ∧
      stepK k ∣ ((AB k).1 + (AB (nextK k)).1) ∧
      stepK k ∣ ((AB k).2 + (AB (nextK k)).2) ∧
      0 < stepK k := by
  decide

def Sk (n : ℕ) (k : Fin 12) : Set Point :=
  {p : Point | p ≠ (0, 0) ∧ F k p = (n : ℤ) ∧
    (∀ j : Fin 12, j.val < k.val → F j p < (n : ℤ)) ∧
    (∀ j : Fin 12, F j p ≤ (n : ℤ))}

lemma Sk_finite (n : ℕ) (k : Fin 12) : (Sk n k).Finite := by
  let B : Finset Point := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hsub : Sk n k ⊆ (B : Set Point) := by
    intro p hp
    have hD : DInt p ≤ (n : ℤ) := (DInt_le_iff p n).mpr hp.2.2.2
    have ⟨hx, hy⟩ := DInt_ge_coords p
    have hx' := abs_le.mp (hx.trans hD)
    have hy' := abs_le.mp (hy.trans hD)
    simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hx', hy'⟩
  exact B.finite_toSet.subset hsub

lemma D_eq_biUnion_Sk {n : ℕ} (hn : 1 ≤ n) :
    {p : Point | D p = n} = ⋃ k : Fin 12, Sk n k := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hD
    have hp : p ≠ (0, 0) := by
      intro h0; rw [h0] at hD; simp [D] at hD; omega
    have hDint : DInt p = (n : ℤ) := by have := D_cast_eq hp; omega
    have hne : ((Finset.univ : Finset (Fin 12)).filter (fun k => F k p = DInt p)).Nonempty := by
      obtain ⟨k, hk⟩ := exists_F_eq_DInt p
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let k := ((Finset.univ : Finset (Fin 12)).filter (fun k => F k p = DInt p)).min' hne
    refine ⟨k, hp, ?_, ?_, ?_⟩
    · rw [← hDint]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    · intro j hj
      rw [← hDint]
      have hle := le_DInt p j
      have hneq : F j p ≠ DInt p := by
        intro heq
        have hmem : j ∈ (Finset.univ : Finset (Fin 12)).filter (fun l => F l p = DInt p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact Nat.not_le_of_lt hj (Finset.min'_le _ j hmem)
      omega
    · intro j; rw [← hDint]; exact le_DInt p j
  · rintro ⟨k, hp, hFk, _, hall⟩
    have hDint : DInt p = (n : ℤ) := le_antisymm ((DInt_le_iff p n).mpr hall) (hFk ▸ le_DInt p k)
    have := D_cast_eq hp
    omega

lemma Sk_disjoint (n : ℕ) : Pairwise fun k₁ k₂ : Fin 12 => Disjoint (Sk n k₁) (Sk n k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro p h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := h2.2.2.1 k₁ hlt; linarith [h1.2.1]
  · have := h1.2.2.1 k₂ hlt; linarith [h2.2.1]

lemma a_eq_sum_Sk {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ k : Fin 12, ((Sk n k).ncard : ℤ) := by
  rw [a_eq_ncard_D, D_eq_biUnion_Sk hn]
  have hcard : ∀ S : Finset (Fin 12),
      (⋃ k ∈ S, Sk n k).ncard = ∑ k ∈ S, (Sk n k).ncard := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
      have hdisj : Disjoint (Sk n a) (⋃ k ∈ s, Sk n k) := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        exact Sk_disjoint n (fun heq => ha (heq ▸ hk))
      have hfin_s : (⋃ k ∈ s, Sk n k).Finite := s.finite_toSet.biUnion fun k _ => Sk_finite n k
      exact Set.ncard_union_eq hdisj (Sk_finite n a) hfin_s
  have hunion : (⋃ k : Fin 12, Sk n k) = ⋃ k ∈ (Finset.univ : Finset (Fin 12)), Sk n k := by
    simp
  rw [hunion, hcard Finset.univ]
  push_cast
  rfl

lemma F_zero_le_one : ∀ k : Fin 12, F k (0, 0) ≤ 1 := by decide

lemma shift_subset_Sk (n : ℕ) (k : Fin 12) :
    (fun p => p + W k) '' Sk n k ⊆ Sk (n + 15) k := by
  rintro _ ⟨p, hp, rfl⟩
  have ⟨hdWk, _, _, hdWle⟩ := dW_props k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have hF : F k (0, 0) = (n : ℤ) + 15 := by
      rw [← h0, F_add_W, hp.2.1, hdWk]
    have := F_zero_le_one k
    omega
  · rw [F_add_W, hp.2.1, hdWk]; omega
  · intro j hj
    rw [F_add_W]
    have h1 := hp.2.2.1 j hj
    have h2 := hdWle j
    omega
  · intro j
    rw [F_add_W]
    have h1 := hp.2.2.2 j
    have h2 := hdWle j
    omega

def extraPt (n : ℕ) (k : Fin 12) (r : Fin 7) : Point :=
  let m : ℤ := (n : ℤ) + 15
  let kn := nextK k
  let a1 := (AB k).1; let b1 := (AB k).2
  let a2 := (AB kn).1; let b2 := (AB kn).2
  let s := stepK k
  let u := m - cOff k r
  let vlo := (m - s + if k.val == 11 then 0 else 1) - cOff kn r
  let v := vlo + ((-u - vlo) % s)
  let q := (b2 * u - b1 * v) / s
  let y := (-a2 * u + a1 * v) / s
  pOf q y r

lemma extraPt_coords (n : ℕ) (k : Fin 12) (r : Fin 7) :
    let m : ℤ := (n : ℤ) + 15
    let s := stepK k
    let kn := nextK k
    let p := extraPt n k r
    rFin p = r ∧
    F k p = m ∧
    (m - s + (if k.val == 11 then 0 else 1)) ≤ F kn p ∧
    F kn p ≤ m - (if k.val == 11 then 1 else 0) := by
  dsimp only
  set m : ℤ := (n : ℤ) + 15
  set kn := nextK k
  set a1 := (AB k).1
  set b1 := (AB k).2
  set a2 := (AB kn).1
  set b2 := (AB kn).2
  set s := stepK k
  set u := m - cOff k r
  set vlo := (m - s + if k.val == 11 then 0 else 1) - cOff kn r
  set v := vlo + ((-u - vlo) % s)
  have ⟨hdet, hdA, hdB, hspos⟩ := AB_consec_props k
  have hmod_bounds : 0 ≤ (-u - vlo) % s ∧ (-u - vlo) % s < s :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hspos⟩
  have hs35 : s = 3 ∨ s = 5 := by dsimp [s, stepK]; split_ifs <;> omega
  have huv_dvd : s ∣ (u + v) := by
    have hrem : (u + v) % s = 0 := by
      dsimp [v]
      rcases hs35 with hs | hs <;> rw [hs] <;> omega
    exact Int.dvd_of_emod_eq_zero hrem
  have hdvd1 : s ∣ (b2 * u - b1 * v) := by
    rcases hdB with ⟨tb, htb⟩
    rcases huv_dvd with ⟨tuv, htuv⟩
    refine ⟨tb * u - b1 * tuv, ?_⟩
    linear_combination u * htb - b1 * htuv
  have hdvd2 : s ∣ (-a2 * u + a1 * v) := by
    rcases hdA with ⟨ta, hta⟩
    rcases huv_dvd with ⟨tuv, htuv⟩
    refine ⟨-ta * u + a1 * tuv, ?_⟩
    linear_combination -u * hta + a1 * htuv
  set q := (b2 * u - b1 * v) / s
  set y := (-a2 * u + a1 * v) / s
  have hsq : s * q = b2 * u - b1 * v := Int.mul_ediv_cancel' hdvd1
  have hsy : s * y = -a2 * u + a1 * v := Int.mul_ediv_cancel' hdvd2
  have hlin1 : a1 * q + b1 * y = u := by
    have hmul : s * (a1 * q + b1 * y) = s * u := by
      calc s * (a1 * q + b1 * y)
          = a1 * (s * q) + b1 * (s * y) := by ring
        _ = a1 * (b2 * u - b1 * v) + b1 * (-a2 * u + a1 * v) := by rw [hsq, hsy]
        _ = (a1 * b2 - a2 * b1) * u := by ring
        _ = s * u := by rw [hdet]
    exact mul_left_cancel₀ (by omega) hmul
  have hlin2 : a2 * q + b2 * y = v := by
    have hmul : s * (a2 * q + b2 * y) = s * v := by
      calc s * (a2 * q + b2 * y)
          = a2 * (s * q) + b2 * (s * y) := by ring
        _ = a2 * (b2 * u - b1 * v) + b2 * (-a2 * u + a1 * v) := by rw [hsq, hsy]
        _ = (a1 * b2 - a2 * b1) * v := by ring
        _ = s * v := by rw [hdet]
    exact mul_left_cancel₀ (by omega) hmul
  have hr : rFin (extraPt n k r) = r := rFin_pOf q y r
  have hFk : F k (extraPt n k r) = m := by
    change F k (pOf q y r) = m
    rw [F_pOf]
    change a1 * q + b1 * y + cOff k r = m
    rw [hlin1]
    dsimp [u]; ring
  have hFkn : F kn (extraPt n k r) = v + cOff kn r := by
    change F kn (pOf q y r) = v + cOff kn r
    rw [F_pOf]
    change a2 * q + b2 * y + cOff kn r = v + cOff kn r
    rw [hlin2]
  have hv_bounds : vlo ≤ v ∧ v < vlo + s := by dsimp [v]; omega
  refine ⟨hr, hFk, ?_, ?_⟩
  · rw [hFkn]; dsimp [vlo] at hv_bounds; omega
  · rw [hFkn]; dsimp [vlo] at hv_bounds
    split_ifs at hv_bounds ⊢ <;> omega

def checkExtra : Bool :=
  (List.finRange 12).all fun k =>
    let kn := nextK k
    let a1 := (AB k).1; let b1 := (AB k).2
    let a2 := (AB kn).1; let b2 := (AB kn).2
    let s := stepK k
    let dlo : ℤ := -s + if k.val == 11 then 0 else 1
    let dhi : ℤ := if k.val == 11 then -1 else 0
    (List.finRange 7).all fun r =>
      (List.finRange 12).all fun j =>
        if j == k || j == kn then true
        else
          let aj := (AB j).1; let bj := (AB j).2
          let alpha := aj * b2 - bj * a2
          let beta := a1 * bj - b1 * aj
          let C := s * cOff j r - alpha * cOff k r - beta * cOff kn r
          let rhs : ℤ := if j.val < k.val then -1 else s - 1
          let bterm : ℤ := if 0 ≤ beta then beta * dhi else beta * dlo
          decide (alpha + beta ≤ s) &&
          decide ((alpha + beta - s) * 19 + bterm + C ≤ rhs)

lemma checkExtra_true : checkExtra = true := by decide

lemma extraPt_mem_Sk {n : ℕ} (hn : 4 ≤ n) (k : Fin 12) (r : Fin 7) :
    extraPt n k r ∈ Sk (n + 15) k := by
  have ⟨hr, hFk, hlo, hhi⟩ := extraPt_coords n k r
  set p := extraPt n k r
  set m : ℤ := (n : ℤ) + 15
  have hm19 : 19 ≤ m := by omega
  have hchk := checkExtra_true
  unfold checkExtra at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hbound : ∀ j : Fin 12, F j p ≤ m - (if j.val < k.val then 1 else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp [hFk]
    · by_cases hjkn : j = nextK k
      · subst hjkn
        by_cases hk11 : k.val = 11
        · have : (nextK k).val < k.val := by dsimp [nextK]; omega
          simp only [this, ↓reduceIte]
          simp only [hk11, beq_self_eq_true, ↓reduceIte] at hhi
          exact hhi
        · have : ¬ (nextK k).val < k.val := by dsimp [nextK]; omega
          simp only [this, ↓reduceIte, sub_zero]
          simp only [beq_iff_eq, hk11, ↓reduceIte, sub_zero] at hhi
          exact hhi
      · have hj := hchk k r j
        have hne_bool : ((j == k) || (j == nextK k)) = false := by
          simp [hjk, hjkn]
        rw [hne_bool] at hj
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hj
        rcases hj with ⟨hab_le, h19⟩
        have ⟨hdet, _, _, hspos⟩ := AB_consec_props k
        set kn := nextK k
        set a1 := (AB k).1; set b1 := (AB k).2
        set a2 := (AB kn).1; set b2 := (AB kn).2
        set s := stepK k
        set alpha := (AB j).1 * b2 - (AB j).2 * a2
        set beta := a1 * (AB j).2 - b1 * (AB j).1
        have hcomb : s * F j p = alpha * F k p + beta * F kn p +
            (s * cOff j r - alpha * cOff k r - beta * cOff kn r) := by
          unfold F
          rw [hr]
          linear_combination ((AB j).1 * qOf p + (AB j).2 * p.2) * hdet.symm
        have hbeta_term : beta * (F kn p - m) ≤
            (if 0 ≤ beta then beta * (if k.val == 11 then -1 else 0)
             else beta * (-s + if k.val == 11 then 0 else 1)) := by
          split_ifs with hb0 hk11 hk11 <;>
            simp only [hk11, Bool.false_eq_true, ↓reduceIte] at hlo hhi <;> nlinarith
        have hsm : s * F j p ≤ s * m + (if j.val < k.val then -1 else s - 1) := by
          have : (alpha + beta - s) * m ≤ (alpha + beta - s) * 19 := by nlinarith
          have hcalc : s * F j p - s * m =
              (alpha + beta - s) * m + beta * (F kn p - m) +
                (s * cOff j r - alpha * cOff k r - beta * cOff kn r) := by
            rw [hcomb, hFk]; ring
          linarith
        split_ifs at hsm ⊢ with hlt
        · have : s * F j p < s * m := by linarith
          have : F j p < m := lt_of_mul_lt_mul_left this (by omega)
          omega
        · have : s * F j p < s * (m + 1) := by linarith
          have : F j p < m + 1 := lt_of_mul_lt_mul_left this (by omega)
          omega
  refine ⟨?_, by exact_mod_cast hFk, ?_, ?_⟩
  · intro h0
    have := F_zero_le_one k
    rw [h0] at hFk
    omega
  · intro j hj
    have := hbound j
    simp only [hj, ↓reduceIte] at this
    omega
  · intro j
    have := hbound j
    split_ifs at this <;> omega

lemma extraPt_not_mem_shift (n : ℕ) (k : Fin 12) (r : Fin 7) :
    extraPt n k r ∉ (fun p => p + W k) '' Sk n k := by
  rintro ⟨p, hp, heq⟩
  have ⟨_, _, hlo, _⟩ := extraPt_coords n k r
  have ⟨_, _, hdWkn, _⟩ := dW_props k
  have hF : F (nextK k) (extraPt n k r) = F (nextK k) p + (15 - stepK k) := by
    rw [← heq, F_add_W, hdWkn]
  by_cases hk11 : k.val = 11
  · have hlt : (nextK k).val < k.val := by dsimp [nextK]; omega
    have h1 := hp.2.2.1 (nextK k) hlt
    simp only [hk11, beq_self_eq_true, ↓reduceIte] at hlo
    omega
  · have h1 := hp.2.2.2 (nextK k)
    simp only [beq_iff_eq, hk11, ↓reduceIte] at hlo
    omega

def checkUniq : Bool :=
  (List.finRange 12).all fun k =>
    let kp := prevK k
    let kn := nextK k
    let a1 := (AB k).1; let b1 := (AB k).2
    let sn := stepK k
    (List.finRange 7).all fun r =>
      (List.finRange 12).all fun j =>
        if j == k || j == kp || j == kn then true
        else
          let aj := (AB j).1; let bj := (AB j).2
          let targetOff : ℤ := dW k j - 15 - if j.val < k.val then 1 else 0
          let okPair (mIdx : Fin 12) (mOff : ℤ) : Bool :=
            let a2 := (AB mIdx).1; let b2 := (AB mIdx).2
            let det := a1 * b2 - a2 * b1
            let sgn : ℤ := if 0 < det then 1 else -1
            let ddet := sgn * det
            let alpha := sgn * (aj * b2 - bj * a2)
            let beta := sgn * (a1 * bj - b1 * aj)
            let C := ddet * cOff j r - alpha * cOff k r - beta * cOff mIdx r
            decide (0 < ddet) &&
            decide (0 ≤ beta) &&
            decide (alpha + beta ≤ ddet) &&
            decide ((alpha + beta - ddet) * 19 + beta * mOff + C ≤ ddet * targetOff + (ddet - 1))
          okPair kp (if kp.val < k.val then -1 else 0) ||
          okPair kn (-sn - if k.val == 11 then 1 else 0)

lemma checkUniq_true : checkUniq = true := by decide

lemma sub_W_mem_Sk_of_Fkn_le {n : ℕ} (hn : 4 ≤ n) {k : Fin 12} {p : Point}
    (hp : p ∈ Sk (n + 15) k)
    (hkn : F (nextK k) p ≤ (n : ℤ) + 15 - stepK k - (if k.val == 11 then 1 else 0)) :
    p - W k ∈ Sk n k := by
  have ⟨hdWk, hdWkp, hdWkn, _⟩ := dW_props k
  set m : ℤ := (n : ℤ) + 15
  have hm19 : 19 ≤ m := by omega
  have hFk : F k p = m := by exact_mod_cast hp.2.1
  have hchk := checkUniq_true
  unfold checkUniq at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hbound : ∀ j : Fin 12, F j (p - W k) ≤ (n : ℤ) - (if j.val < k.val then 1 else 0) := by
    intro j
    rw [F_sub_W]
    by_cases hjk : j = k
    · subst hjk; simp [hFk, hdWk, m]
    · by_cases hjkp : j = prevK k
      · subst hjkp
        rw [hdWkp]
        by_cases hlt : (prevK k).val < k.val
        · simp only [hlt, ↓reduceIte]
          have := hp.2.2.1 (prevK k) hlt; omega
        · simp only [hlt, ↓reduceIte, sub_zero]
          have := hp.2.2.2 (prevK k); omega
      · by_cases hjkn : j = nextK k
        · subst hjkn
          rw [hdWkn]
          by_cases hk11 : k.val = 11
          · have hlt : (nextK k).val < k.val := by dsimp [nextK]; omega
            simp only [hlt, ↓reduceIte]
            simp only [hk11, beq_self_eq_true, ↓reduceIte] at hkn
            omega
          · have hlt : ¬ (nextK k).val < k.val := by dsimp [nextK]; omega
            simp only [hlt, ↓reduceIte, sub_zero]
            simp only [beq_iff_eq, hk11, ↓reduceIte, sub_zero] at hkn
            omega
        · have hj := hchk k (rFin p) j
          have hne_bool : ((j == k) || (j == prevK k) || (j == nextK k)) = false := by
            simp [hjk, hjkp, hjkn]
          rw [hne_bool] at hj
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hj
          have hpair : ∀ (mIdx : Fin 12) (mOff : ℤ),
              F mIdx p ≤ m + mOff →
              let a1 := (AB k).1; let b1 := (AB k).2
              let a2 := (AB mIdx).1; let b2 := (AB mIdx).2
              let det := a1 * b2 - a2 * b1
              let sgn : ℤ := if 0 < det then 1 else -1
              let ddet := sgn * det
              let alpha := sgn * ((AB j).1 * b2 - (AB j).2 * a2)
              let beta := sgn * (a1 * (AB j).2 - b1 * (AB j).1)
              let C := ddet * cOff j (rFin p) - alpha * cOff k (rFin p) - beta * cOff mIdx (rFin p)
              let targetOff : ℤ := dW k j - 15 - if j.val < k.val then 1 else 0
              (decide (0 < ddet) && decide (0 ≤ beta) && decide (alpha + beta ≤ ddet) &&
                decide ((alpha + beta - ddet) * 19 + beta * mOff + C ≤
                  ddet * targetOff + (ddet - 1))) = true →
              F j p - dW k j ≤ (n : ℤ) - (if j.val < k.val then 1 else 0) := by
            intro mIdx mOff hFm
            dsimp only
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            rintro ⟨⟨⟨hddet, hbeta⟩, hab⟩, h19⟩
            set a1 := (AB k).1; set b1 := (AB k).2
            set a2 := (AB mIdx).1; set b2 := (AB mIdx).2
            set det := a1 * b2 - a2 * b1
            set sgn : ℤ := if 0 < det then 1 else -1
            set ddet := sgn * det
            set alpha := sgn * ((AB j).1 * b2 - (AB j).2 * a2)
            set beta := sgn * (a1 * (AB j).2 - b1 * (AB j).1)
            set r := rFin p
            have hcomb : ddet * F j p = alpha * F k p + beta * F mIdx p +
                (ddet * cOff j r - alpha * cOff k r - beta * cOff mIdx r) := by
              unfold F
              dsimp only [ddet, det, alpha, beta, a1, b1, a2, b2, r]
              ring
            have hstep : ddet * F j p ≤
                ddet * (m + (dW k j - 15 - if j.val < k.val then 1 else 0)) + (ddet - 1) := by
              have h1 : (alpha + beta - ddet) * m ≤ (alpha + beta - ddet) * 19 := by nlinarith
              have h2 : beta * (F mIdx p - m) ≤ beta * mOff := by nlinarith
              have hcalc : ddet * F j p - ddet * m =
                  (alpha + beta - ddet) * m + beta * (F mIdx p - m) +
                    (ddet * cOff j r - alpha * cOff k r - beta * cOff mIdx r) := by
                rw [hcomb, hFk]; ring
              linarith
            have hlt : ddet * F j p <
                ddet * (m + (dW k j - 15 - if j.val < k.val then 1 else 0) + 1) := by linarith
            have hFlt : F j p < m + (dW k j - 15 - if j.val < k.val then 1 else 0) + 1 :=
              lt_of_mul_lt_mul_left hlt (by omega)
            omega
          rcases hj with hkp_ok | hkn_ok
          · apply hpair (prevK k) (if (prevK k).val < k.val then -1 else 0) _ hkp_ok
            split_ifs with hlt
            · have := hp.2.2.1 (prevK k) hlt; omega
            · have := hp.2.2.2 (prevK k); omega
          · exact hpair (nextK k) (-stepK k - if k.val == 11 then 1 else 0) (by omega) hkn_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := F_zero_le_one k
    have hF : F k (p - W k) = (n : ℤ) := by rw [F_sub_W, hFk, hdWk]; omega
    rw [h0] at hF
    omega
  · rw [F_sub_W, hFk, hdWk]; omega
  · intro j hj
    have := hbound j
    simp only [hj, ↓reduceIte] at this
    omega
  · intro j
    have := hbound j
    split_ifs at this <;> omega

lemma extra_eq_range_extraPt {n : ℕ} (hn : 4 ≤ n) (k : Fin 12) :
    Sk (n + 15) k \ ((fun p => p + W k) '' Sk n k) = Set.range (extraPt n k) := by
  ext p
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨rFin p, ?_⟩
    have hkn_gt : (n : ℤ) + 15 - stepK k - (if k.val == 11 then 1 else 0) < F (nextK k) p := by
      by_contra hle
      push Not at hle
      have hmem := sub_W_mem_Sk_of_Fkn_le hn hp hle
      exact hnot ⟨p - W k, hmem, sub_add_cancel p (W k)⟩
    have hkn_le : F (nextK k) p ≤ (n : ℤ) + 15 - (if k.val == 11 then 1 else 0) := by
      by_cases hk11 : k.val = 11
      · have hlt : (nextK k).val < k.val := by dsimp [nextK]; omega
        have := hp.2.2.1 (nextK k) hlt
        simp only [hk11, beq_self_eq_true, ↓reduceIte]
        omega
      · have := hp.2.2.2 (nextK k)
        simp only [beq_iff_eq, hk11, ↓reduceIte, sub_zero]
        omega
    set r := rFin p
    set m : ℤ := (n : ℤ) + 15
    set kn := nextK k
    set a1 := (AB k).1; set b1 := (AB k).2
    set a2 := (AB kn).1; set b2 := (AB kn).2
    set s := stepK k
    set u := m - cOff k r
    set vlo := (m - s + if k.val == 11 then 0 else 1) - cOff kn r
    set v := F kn p - cOff kn r
    have ⟨hdet, hdA, hdB, hspos⟩ := AB_consec_props k
    have hlin1 : a1 * qOf p + b1 * p.2 = u := by
      have hFk : F k p = m := by exact_mod_cast hp.2.1
      unfold F at hFk
      dsimp only [a1, b1, u, r]
      linarith
    have hlin2 : a2 * qOf p + b2 * p.2 = v := by
      dsimp only [a2, b2, v, r, kn]
      unfold F
      ring
    have huv_dvd : s ∣ (u + v) := by
      rcases hdA with ⟨ta, hta⟩
      rcases hdB with ⟨tb, htb⟩
      refine ⟨ta * qOf p + tb * p.2, ?_⟩
      linear_combination -hlin1 - hlin2 + qOf p * hta + p.2 * htb
    have hv_lo : vlo ≤ v := by
      dsimp [v, vlo]
      split_ifs at hkn_gt ⊢ <;> omega
    have hv_hi : v < vlo + s := by
      dsimp [v, vlo]
      split_ifs at hkn_le ⊢ <;> omega
    have hv_eq : v = vlo + ((-u - vlo) % s) := by
      have hrem : (u + v) % s = 0 := Int.emod_eq_zero_of_dvd huv_dvd
      have hs35 : s = 3 ∨ s = 5 := by dsimp [s, stepK]; split_ifs <;> omega
      rcases hs35 with hs | hs <;> rw [hs] at hrem hv_hi ⊢ <;> omega
    have hq_eq : qOf p = (b2 * u - b1 * v) / s := by
      have hsq : s * qOf p = b2 * u - b1 * v := by
        calc s * qOf p = (a1 * b2 - a2 * b1) * qOf p := by rw [hdet]
          _ = b2 * (a1 * qOf p + b1 * p.2) - b1 * (a2 * qOf p + b2 * p.2) := by ring
          _ = b2 * u - b1 * v := by rw [hlin1, hlin2]
      rw [← hsq, Int.mul_ediv_cancel_left _ (by omega)]
    have hy_eq : p.2 = (-a2 * u + a1 * v) / s := by
      have hsy : s * p.2 = -a2 * u + a1 * v := by
        calc s * p.2 = (a1 * b2 - a2 * b1) * p.2 := by rw [hdet]
          _ = -a2 * (a1 * qOf p + b1 * p.2) + a1 * (a2 * qOf p + b2 * p.2) := by ring
          _ = -a2 * u + a1 * v := by rw [hlin1, hlin2]
      rw [← hsy, Int.mul_ediv_cancel_left _ (by omega)]
    dsimp [extraPt]
    change pOf ((b2 * u - b1 * (vlo + (-u - vlo) % s)) / s)
      ((-a2 * u + a1 * (vlo + (-u - vlo) % s)) / s) r = p
    rw [← hv_eq, ← hq_eq, ← hy_eq]
    exact pOf_eq p
  · rintro ⟨r, rfl⟩
    exact ⟨extraPt_mem_Sk hn k r, extraPt_not_mem_shift n k r⟩

lemma Sk_ncard_add_15 {n : ℕ} (hn : 4 ≤ n) (k : Fin 12) :
    (Sk (n + 15) k).ncard = (Sk n k).ncard + 7 := by
  set Sh := (fun p => p + W k) '' Sk n k
  have hsub : Sh ⊆ Sk (n + 15) k := shift_subset_Sk n k
  have hfin : (Sk (n + 15) k).Finite := Sk_finite (n + 15) k
  have hsplit : (Sk (n + 15) k).ncard = Sh.ncard + (Sk (n + 15) k \ Sh).ncard := by
    have hunion : Sh ∪ (Sk (n + 15) k \ Sh) = Sk (n + 15) k := Set.union_sdiff_cancel hsub
    nth_rw 1 [← hunion]
    exact Set.ncard_union_eq disjoint_sdiff_self_right (hfin.subset hsub) (hfin.subset Set.sdiff_subset)
  have hSh_card : Sh.ncard = (Sk n k).ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hextra_card : (Sk (n + 15) k \ Sh).ncard = 7 := by
    rw [extra_eq_range_extraPt hn k]
    have hinj : Function.Injective (extraPt n k) := by
      intro r₁ r₂ heq
      have h1 := (extraPt_coords n k r₁).1
      have h2 := (extraPt_coords n k r₂).1
      rw [heq] at h1
      exact h1.symm.trans h2
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  omega

lemma a_add_15 {n : ℕ} (hn : 4 ≤ n) : a (n + 15) = a n + 84 := by
  rw [a_eq_sum_Sk (by omega), a_eq_sum_Sk (by omega)]
  have hsum : ∑ k : Fin 12, ((Sk (n + 15) k).ncard : ℤ) =
      ∑ k : Fin 12, (((Sk n k).ncard : ℤ) + 7) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact_mod_cast Sk_ncard_add_15 hn k
  rw [hsum, Finset.sum_add_distrib]
  simp

end Periodicity

section BaseValues

def box18 : List Point :=
  (List.range 37).flatMap fun (ix : ℕ) =>
    (List.range 37).map fun (iy : ℕ) => ((ix : ℤ) - 18, (iy : ℤ) - 18)

lemma box18_nodup : box18.Nodup := by
  unfold box18
  rw [List.nodup_flatMap]
  refine ⟨fun ix _ => ?_, ?_⟩
  · exact List.nodup_range.map fun a b h => by
      have := congrArg Prod.snd h; dsimp at this; omega
  · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => by
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      have := congrArg Prod.fst heq; dsimp at this; omega

lemma mem_box18_of_D_le {p : Point} {n : ℕ} (hD : D p = n) (hn : n ≤ 18) : p ∈ box18 := by
  have hx : -18 ≤ p.1 ∧ p.1 ≤ 18 := by
    by_cases hp0 : p = (0, 0)
    · rw [hp0]; omega
    · have hcoords := DInt_ge_coords p
      have hcast := D_cast_eq hp0
      have hx' := abs_le.mp hcoords.1
      omega
  have hy : -18 ≤ p.2 ∧ p.2 ≤ 18 := by
    by_cases hp0 : p = (0, 0)
    · rw [hp0]; omega
    · have hcoords := DInt_ge_coords p
      have hcast := D_cast_eq hp0
      have hy' := abs_le.mp hcoords.2
      omega
  unfold box18
  rw [List.mem_flatMap]
  refine ⟨(p.1 + 18).toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  refine ⟨(p.2 + 18).toNat, List.mem_range.mpr (by omega), ?_⟩
  ext <;> dsimp <;> omega

def addHist : ℕ → List ℕ → List ℕ
  | 0, x :: xs => (x + 1) :: xs
  | d + 1, x :: xs => x :: addHist d xs
  | _, [] => []

lemma addHist_length (d : ℕ) (l : List ℕ) : (addHist d l).length = l.length := by
  induction d generalizing l with
  | zero => cases l <;> simp [addHist]
  | succ d ih => cases l <;> simp [addHist, ih]

lemma addHist_getD (d n : ℕ) (l : List ℕ) (hn : n < l.length) :
    (addHist d l).getD n 0 = l.getD n 0 + if d = n then 1 else 0 := by
  induction d generalizing n l with
  | zero =>
    cases l with
    | nil => simp at hn
    | cons x xs =>
      cases n <;> simp [addHist]
  | succ d ih =>
    cases l with
    | nil => simp at hn
    | cons x xs =>
      cases n with
      | zero => simp [addHist]
      | succ n =>
        simp only [addHist, List.getD_cons_succ]
        rw [ih n xs (by simpa using hn)]
        simp

def hist18 : List Point → List ℕ
  | [] => List.replicate 19 0
  | p :: ps => addHist (D p) (hist18 ps)

lemma hist18_length (l : List Point) : (hist18 l).length = 19 := by
  induction l with
  | nil => simp [hist18]
  | cons p ps ih => simp [hist18, addHist_length, ih]

lemma hist18_getD (l : List Point) {n : ℕ} (hn : n < 19) :
    (hist18 l).getD n 0 = l.countP (fun p => decide (D p = n)) := by
  induction l with
  | nil =>
    rw [hist18, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hn]
  | cons p ps ih =>
    simp only [hist18, List.countP_cons]
    rw [addHist_getD (D p) n (hist18 ps) (by rw [hist18_length]; exact hn), ih]
    split_ifs <;> simp_all

def baseList : List ℕ :=
  [1, 4, 11, 15, 22, 28, 32, 39, 45, 48, 56, 62, 65, 73, 78, 82, 90, 95, 99]

lemma hist18_box18 : hist18 box18 = baseList := by decide +kernel

lemma a_base {n : ℕ} (hn : n ≤ 18) : a n = (baseList.getD n 0 : ℤ) := by
  rw [a_eq_ncard_D]
  have hset : {p : Point | D p = n} = ((box18.filter (fun p => decide (D p = n))).toFinset : Set Point) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨fun h => ⟨mem_box18_of_D_le h hn, h⟩, fun h => h.2⟩
  rw [hset, Set.ncard_coe_finset]
  have hnodup : (box18.filter (fun p => decide (D p = n))).Nodup := box18_nodup.filter _
  rw [List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter,
      ← hist18_getD box18 (by omega), hist18_box18]

end BaseValues

section MainProof

lemma a_val_le26 {n : ℕ} (hn : n ≤ 26) :
    a n = if n ≤ 18 then (baseList.getD n 0 : ℤ) else (baseList.getD (n - 15) 0 : ℤ) + 84 := by
  split_ifs with h18
  · exact a_base h18
  · have h := a_add_15 (n := n - 15) (by omega)
    rw [show n - 15 + 15 = n from by omega] at h
    rw [h, a_base (by omega)]

lemma a_recurrence (n : ℕ) (hn : 9 < n) : a n = a (n - 3) + a (n - 5) - a (n - 8) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h26 : n ≤ 26
    · rw [a_val_le26 h26, a_val_le26 (by omega), a_val_le26 (by omega), a_val_le26 (by omega)]
      interval_cases n <;> decide
    · have h0 := a_add_15 (n := n - 15) (by omega)
      have h3 := a_add_15 (n := n - 18) (by omega)
      have h5 := a_add_15 (n := n - 20) (by omega)
      have h8 := a_add_15 (n := n - 23) (by omega)
      rw [show n - 15 + 15 = n from by omega] at h0
      rw [show n - 18 + 15 = n - 3 from by omega] at h3
      rw [show n - 20 + 15 = n - 5 from by omega] at h5
      rw [show n - 23 + 15 = n - 8 from by omega] at h8
      have hrec := ih (n - 15) (by omega) (by omega)
      rw [show n - 15 - 3 = n - 18 from by omega,
          show n - 15 - 5 = n - 20 from by omega,
          show n - 15 - 8 = n - 23 from by omega] at hrec
      omega

lemma coeff_C_mul_X_pow (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) = if n = k then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

theorem main_proof :
    (let x : PowerSeries ℤ := PowerSeries.X
     (1 - x ^ 3) * (1 - x ^ 5) * PowerSeries.mk a =
       1 + 4 * x + 11 * x ^ 2 + 14 * x ^ 3 + 18 * x ^ 4 + 16 * x ^ 5 + 13 * x ^ 6 + 6 * x ^ 7 +
         3 * x ^ 8 - 2 * x ^ 9) ∧
    (∀ n : ℕ, 9 < n → a n = a (n - 3) + a (n - 5) - a (n - 8)) := by
  refine ⟨?_, a_recurrence⟩
  dsimp only
  have hmul : ((1 : PowerSeries ℤ) - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5) * PowerSeries.mk a =
      PowerSeries.mk a - PowerSeries.X ^ 3 * PowerSeries.mk a -
      PowerSeries.X ^ 5 * PowerSeries.mk a + PowerSeries.X ^ 8 * PowerSeries.mk a := by ring
  have hrhs : (1 : PowerSeries ℤ) + 4 * PowerSeries.X + 11 * PowerSeries.X ^ 2 +
      14 * PowerSeries.X ^ 3 + 18 * PowerSeries.X ^ 4 + 16 * PowerSeries.X ^ 5 +
      13 * PowerSeries.X ^ 6 + 6 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 8 -
      2 * PowerSeries.X ^ 9 =
      PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 4 * PowerSeries.X ^ 1 +
      PowerSeries.C 11 * PowerSeries.X ^ 2 + PowerSeries.C 14 * PowerSeries.X ^ 3 +
      PowerSeries.C 18 * PowerSeries.X ^ 4 + PowerSeries.C 16 * PowerSeries.X ^ 5 +
      PowerSeries.C 13 * PowerSeries.X ^ 6 + PowerSeries.C 6 * PowerSeries.X ^ 7 +
      PowerSeries.C 3 * PowerSeries.X ^ 8 - PowerSeries.C 2 * PowerSeries.X ^ 9 := by
    simp [map_ofNat]
  rw [hmul, hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    coeff_C_mul_X_pow]
  by_cases hn : n ≤ 9
  · interval_cases n <;> simp [a_base, baseList]
  · have hgt : 9 < n := by omega
    have hrec := a_recurrence n hgt
    have h3 : 3 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    simp [h3, h5, h8, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega]
    linarith

end MainProof

end OMA.A320494Proof

open OMA.A320494Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a320494.main :=
  main_proof
