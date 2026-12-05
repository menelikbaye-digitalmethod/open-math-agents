import OMAStatements.S_arxiv_2611_14718


open OMA.S_arxiv_2611_14718

private def p1 (u v : ℕ) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (u == 1 && (v == 0 || v == 2 || v == 7)) ||
  (u == 2 && (v == 0 || v == 1 || v == 11)) ||
  (u == 3 && (v == 0 || v == 4 || v == 5)) ||
  (u == 4 && v == 3) ||
  (u == 5 && (v == 3 || v == 6)) ||
  (u == 6 && v == 5) ||
  (u == 7 && (v == 1 || v == 8 || v == 9)) ||
  (u == 8 && v == 7) ||
  (u == 9 && (v == 7 || v == 10)) ||
  (u == 10 && v == 9) ||
  (u == 11 && (v == 2 || v == 12 || v == 13)) ||
  (u == 12 && v == 11) ||
  (u == 13 && (v == 11 || v == 14)) ||
  (u == 14 && v == 13)

private def G : SimpleGraph (Fin 15) where
  Adj u v := p1 u.val v.val = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [p1]⟩
  loopless := ⟨by
    intro v
    fin_cases v <;> simp [p1]⟩

private instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (p1 u.val v.val = true))

private theorem p2 : ∀ v : Fin 15, G.degree v ≤ 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private def p3 : Fin 15 → ℕ
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 135
  | ⟨2, _⟩ => 2055
  | ⟨3, _⟩ => 57
  | ⟨4, _⟩ => 24
  | ⟨5, _⟩ => 104
  | ⟨6, _⟩ => 96
  | ⟨7, _⟩ => 898
  | ⟨8, _⟩ => 384
  | ⟨9, _⟩ => 1664
  | ⟨10, _⟩ => 1536
  | ⟨11, _⟩ => 14340
  | ⟨12, _⟩ => 6144
  | ⟨13, _⟩ => 26624
  | ⟨14, _⟩ => 24576

private theorem p4 : closedMask G = p3 := by
  funext v
  fin_cases v <;> decide

private theorem p5 :
    (jammedSizes p3 (List.finRange 15) 0 0).countP (fun j => j ≤ 6) = 1 := by
  decide

private theorem p6 :
    (jammedSizes p3 (List.finRange 15) 0 0).length = 55 := by
  decide

private theorem p7 : staticCDF p3 6 = (1 : ℚ) / 55 := by
  simp only [staticCDF, p5, p6]
  norm_num

private inductive BState
  | F
  | B
  | H
  | E
  deriving DecidableEq

private instance : Fintype BState where
  elems := {.F, .B, .H, .E}
  complete x := by cases x <;> simp

private def p8 (j : Fin 3) (st : BState) : ℕ :=
  let c := j.val
  let h := 3 + 4 * j.val
  let l := 4 + 4 * j.val
  let a := 5 + 4 * j.val
  let b := 6 + 4 * j.val
  match st with
  | .F => (1 <<< c) ||| (1 <<< h) ||| (1 <<< l) ||| (1 <<< a) ||| (1 <<< b)
  | .B => (1 <<< c) ||| (1 <<< h) ||| (1 <<< l)
  | .H => 1 <<< b
  | .E => 0

private def p9 : BState → ℕ
  | .F => 2
  | .B => 1
  | .H => 1
  | .E => 0

private def bW : BState → ℕ
  | .F => 4
  | .B => 5
  | .H => 15
  | .E => 15

private def p10 (s0 s1 s2 : BState) : ℕ :=
  p8 0 s0 ||| p8 1 s1 ||| p8 2 s2

private def p11 (s0 s1 s2 : BState) (i : Fin 15) : Option (BState × BState × BState) :=
  match i.val with
  | 3 =>
    match s0 with
    | .F => some (.H, s1, s2)
    | .B => some (.E, s1, s2)
    | _ => none
  | 6 =>
    match s0 with
    | .F => some (.B, s1, s2)
    | .H => some (.E, s1, s2)
    | _ => none
  | 7 =>
    match s1 with
    | .F => some (s0, .H, s2)
    | .B => some (s0, .E, s2)
    | _ => none
  | 10 =>
    match s1 with
    | .F => some (s0, .B, s2)
    | .H => some (s0, .E, s2)
    | _ => none
  | 11 =>
    match s2 with
    | .F => some (s0, s1, .H)
    | .B => some (s0, s1, .E)
    | _ => none
  | 14 =>
    match s2 with
    | .F => some (s0, s1, .B)
    | .H => some (s0, s1, .E)
    | _ => none
  | _ => none

private def p12 (s0 s1 s2 : BState) (i : Fin 15) : ℕ :=
  match p11 s0 s1 s2 i with
  | some (t0, t1, t2) => bW t0 * bW t1 * bW t2
  | none => 0

private def p13 (s0 s1 s2 : BState) (i : Fin 15) : Bool :=
  match p11 s0 s1 s2 i with
  | none => true
  | some (t0, t1, t2) =>
    (p10 s0 s1 s2 ^^^ (p10 s0 s1 s2 &&& p3 i) == p10 t0 t1 t2) &&
    (p9 t0 + p9 t1 + p9 t2 + 1 == p9 s0 + p9 s1 + p9 s2)

private theorem p14 :
    ∀ (s0 s1 s2 : BState) (i : Fin 15), p13 s0 s1 s2 i = true := by
  decide

private theorem p15 (s0 s1 s2 : BState) (i : Fin 15) (t0 t1 t2 : BState)
    (h : p11 s0 s1 s2 i = some (t0, t1, t2)) :
    p10 s0 s1 s2 ^^^ (p10 s0 s1 s2 &&& p3 i) = p10 t0 t1 t2 ∧
    p9 t0 + p9 t1 + p9 t2 + 1 = p9 s0 + p9 s1 + p9 s2 := by
  have hc := p14 s0 s1 s2 i
  simp only [p13, h, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

private theorem p16 :
    ∀ (s0 s1 s2 : BState), 0 < p9 s0 + p9 s1 + p9 s2 →
      ((seats 15 (p10 s0 s1 s2)).map (p12 s0 s1 s2)).sum =
      (seats 15 (p10 s0 s1 s2)).length * (bW s0 * bW s1 * bW s2) := by
  decide

private theorem p17 :
    ∀ (s0 s1 s2 : BState), 0 < p9 s0 + p9 s1 + p9 s2 →
      p10 s0 s1 s2 ≠ 0 ∧ 0 < (seats 15 (p10 s0 s1 s2)).length := by
  decide

private theorem p18 :
    ∀ (s0 s1 s2 : BState), p9 s0 + p9 s1 + p9 s2 = 0 →
      p10 s0 s1 s2 = 0 ∧ bW s0 * bW s1 * bW s2 = 3375 := by
  decide

private theorem p19 {n : ℕ} (N : Fin n → ℕ) :
    ∀ (k s : ℕ), 0 ≤ seqCDF N k s
  | 0, s => by
    unfold seqCDF
    split_ifs <;> norm_num
  | k + 1, s => by
    unfold seqCDF
    split_ifs
    · norm_num
    · apply div_nonneg
      · exact List.sum_nonneg (fun q hq => by
          rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
          exact p19 N k _)
      · exact Nat.cast_nonneg _

private theorem p20 {α : Type*} (l : List α) (f : α → ℕ) (d : ℚ) :
    (l.map (fun x => (f x : ℚ) / d)).sum = ((l.map f).sum : ℚ) / d := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]

private theorem p21 {α : Type*} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem p22 :
    ∀ (k : ℕ) (s0 s1 s2 : BState),
      p9 s0 + p9 s1 + p9 s2 = k →
      ((bW s0 * bW s1 * bW s2 : ℕ) : ℚ) / 3375 ≤ seqCDF p3 k (p10 s0 s1 s2)
  | 0, s0, s1, s2, hk => by
    obtain ⟨hm, hw⟩ := p18 s0 s1 s2 hk
    rw [hm, hw]
    simp [seqCDF]
  | k + 1, s0, s1, s2, hk => by
    have hpos : 0 < p9 s0 + p9 s1 + p9 s2 := by omega
    obtain ⟨hmne, hlen⟩ := p17 s0 s1 s2 hpos
    unfold seqCDF
    rw [if_neg hmne]
    set m := p10 s0 s1 s2
    set xs := seats 15 m
    have hpoint : ∀ i ∈ xs,
        ((p12 s0 s1 s2 i : ℕ) : ℚ) / 3375 ≤
          seqCDF p3 k (m ^^^ (m &&& p3 i)) := by
      intro i _
      cases hnext : p11 s0 s1 s2 i with
      | none =>
        simp only [p12, hnext, Nat.cast_zero, zero_div]
        exact p19 p3 k _
      | some t =>
        rcases t with ⟨t0, t1, t2⟩
        have hspec := p15 s0 s1 s2 i t0 t1 t2 hnext
        simp only [p12, hnext]
        rw [hspec.1]
        exact p22 k t0 t1 t2 (by omega)
    have hsum :
        (xs.map (fun i => ((p12 s0 s1 s2 i : ℕ) : ℚ) / 3375)).sum ≤
        (xs.map (fun i => seqCDF p3 k (m ^^^ (m &&& p3 i)))).sum :=
      p21 xs _ _ hpoint
    have hsum_eq :
        (xs.map (fun i => ((p12 s0 s1 s2 i : ℕ) : ℚ) / 3375)).sum =
        (xs.length : ℚ) * (((bW s0 * bW s1 * bW s2 : ℕ) : ℚ) / 3375) := by
      rw [p20, p16 s0 s1 s2 hpos, Nat.cast_mul, mul_div_assoc]
    have hlen_pos : (0 : ℚ) < (xs.length : ℚ) := Nat.cast_pos.mpr hlen
    have hdiv := div_le_div_of_nonneg_right hsum hlen_pos.le
    rw [hsum_eq, mul_div_cancel_left₀ _ hlen_pos.ne'] at hdiv
    exact hdiv

private theorem p23 :
    (64 : ℚ) / 3375 ≤ seqCDF p3 6 (2 ^ 15 - 1) := by
  have h := p22 6 .F .F .F rfl
  have hm : p10 .F .F .F = 2 ^ 15 - 1 := by decide
  have hw : bW .F * bW .F * bW .F = 64 := by decide
  rw [hm, hw] at h
  simpa using h


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_14718.main) := by
  intro h
  have hle := h G p2 6
  rw [p4] at hle
  rw [p7] at hle
  have hlb := p23
  linarith
