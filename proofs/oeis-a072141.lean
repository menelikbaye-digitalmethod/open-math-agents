import OMAStatements.S_oeis_a072141

/-! Exclusion of three-cycles for decimal reverse and subtract. -/
namespace ReverseSubtract

private abbrev Col := Fin 3 → Fin 10
private abbrev Bits := Bool × Bool × Bool
private def bit (b : Bool) : ℤ := if b then 1 else 0
private def signed (b : Bool) (x : ℤ) : ℤ := if b then x else -x
private def atBit (x : Bits) (i : Fin 3) : Bool :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
private def pack (f : Fin 3 → Bool) : Bits := (f 0, f 1, f 2)
private theorem at_pack (f : Fin 3 → Bool) (i : Fin 3) : atBit (pack f) i = f i := by
  fin_cases i <;> rfl
private def val (l : List Col) (i : Fin 3) : ℤ :=
  (Nat.ofDigits 10 (l.map (fun d => (d i).val)) : ℕ)
private def weight (l : List Col) : ℤ := 10 ^ l.length
private def Eqns (l : List Col) (s a z : Bits) : Prop := ∀ i : Fin 3,
  val l (i+1) = signed (atBit s i) (val l i - val l.reverse i) - bit (atBit a i) +
    weight l * bit (atBit z i)
private def low (a A : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  -d - bit (atBit a i) + 10 * bit (atBit A i)
private def high (z Z : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  d - bit (atBit Z i) + 10 * bit (atBit z i)
private def advance (s a z A Z : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  signed (atBit s (i+1)) (high z Z i d - low a A i d)
private def digitOK (outer : Bool) (a z A Z : Bits) (i : Fin 3) (d : ℤ) : Bool :=
  decide (0 ≤ low a A i d ∧ low a A i d < 10 ∧ bit outer ≤ high z Z i d ∧ high z Z i d < 10)
private def edge (outer : Bool) (s a z A Z : Bits) (x : Fin 19) : Bool :=
  let d : ℤ := (x.val : ℤ) - 9
  let d₁ := advance s a z A Z 0 d
  let d₂ := advance s a z A Z 1 d₁
  digitOK outer a z A Z 0 d && digitOK outer a z A Z 1 d₁ && digitOK outer a z A Z 2 d₂ &&
    decide (advance s a z A Z 2 d₂ = d)
private def noBits : Bits := (false, false, false)

private def live (s a z : Bits) : Bool :=
  [((false, false, true), (true, true, true), (false, true, true)),
   ((false, false, true), (true, true, true), (true, false, false)),
   ((false, true, false), (true, true, true), (false, false, true)),
   ((false, true, false), (true, true, true), (true, true, false)),
   ((false, true, true), (false, true, true), (true, true, false)),
   ((false, true, true), (true, false, true), (true, false, false)),
   ((false, true, true), (true, true, true), (false, true, false)),
   ((true, false, false), (true, true, true), (false, true, false)),
   ((true, false, false), (true, true, true), (true, false, true)),
   ((true, false, true), (true, false, true), (false, true, true)),
   ((true, false, true), (true, true, false), (false, true, false)),
   ((true, false, true), (true, true, true), (false, false, true)),
   ((true, true, false), (false, true, true), (false, false, true)),
   ((true, true, false), (true, true, false), (true, false, true)),
   ((true, true, false), (true, true, true), (true, false, false))].contains (s,a,z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem startTable : ∀ (s A Z : Bits) (x : Fin 19),
    edge true s noBits noBits A Z x = true → live s A Z = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem closeTable : ∀ (s a z : Bits), live s a z = true →
    ∀ (A Z : Bits) (x : Fin 19), edge false s a z A Z x = true → live s A Z = true := by decide +kernel

private theorem centerTable : ∀ (s a : Bits), live s a a = false := by decide +kernel

private def scalar (d : Col) (i : Fin 3) : ℤ := ((d i).val : ℤ)
private theorem scalar_bounds (d : Col) (i : Fin 3) : 0 ≤ scalar d i ∧ scalar d i < 10 := by
  have h := (d i).isLt
  simp only [scalar]
  omega

private theorem val_bounds (l : List Col) (i : Fin 3) : 0 ≤ val l i ∧ val l i < weight l := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := l.map (fun d => (d i).val))
    (by decide) (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂];
                    exact fun d _ => (d i).isLt)
  simp only [List.length_map] at h
  refine ⟨by simp [val], ?_⟩
  dsimp [val, weight]
  exact_mod_cast h

private theorem val_wrap (lo hi : Col) (l : List Col) (i : Fin 3) :
    val (lo :: (l ++ [hi])) i = scalar lo i + 10 * (val l i + weight l * scalar hi i) := by
  simp [val, scalar, weight, Nat.ofDigits_cons, Nat.ofDigits_append]

private theorem reverse_wrap (lo hi : Col) (l : List Col) :
    (lo :: (l ++ [hi])).reverse = hi :: (l.reverse ++ [lo]) := by simp
private theorem weight_wrap (lo hi : Col) (l : List Col) :
    weight (lo :: (l ++ [hi])) = 100 * weight l := by
  simp [weight, pow_succ]; ring
private theorem weight_pos (l : List Col) : 0 < weight l := by dsimp [weight]; positivity

private theorem unique_blocks {p x y u v : ℤ} (hp : 0 < p) (hx : 0 ≤ x ∧ x < p)
    (hy : 0 ≤ y ∧ y < p) (h : x + p*u = y + p*v) : x = y ∧ u = v := by
  have hm := congrArg (· % p) h
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hx.1 hx.2,
    Int.emod_eq_of_lt hy.1 hy.2] at hm
  refine ⟨hm, ?_⟩
  rw [hm, add_right_inj, mul_right_inj' (ne_of_gt hp)] at h
  exact h

private theorem split_blocks {p d t w h l : ℤ} (a z : Bool)
    (hp : 0 < p) (hd : -9 ≤ d ∧ d ≤ 9) (ht : -p < t ∧ t < p) (hw : 0 ≤ w ∧ w < p)
    (hl : 0 ≤ l ∧ l < 10)
    (eq : l + 10*(w + p*h) = -d - bit a + 10*(t + p*(d + 10*bit z))) :
    ∃ A Z : Bool, l = -d - bit a + 10*bit A ∧ h = d - bit Z + 10*bit z ∧
      w = t - bit A + p*bit Z := by
  let A : Bool := decide (-d - bit a < 0)
  have ha : 0 ≤ -d - bit a + 10*bit A ∧ -d - bit a + 10*bit A < 10 := by
    dsimp [A]; cases a <;> simp [bit] <;> split <;> omega
  have e1 : l + 10*(w + p*h) = (-d-bit a+10*bit A) + 10*(t-bit A + p*(d+10*bit z)) := by
    rw [eq]; ring
  obtain ⟨elo, ehi⟩ := unique_blocks (p := 10) (by decide) hl ha e1
  let Z : Bool := decide (t - bit A < 0)
  have hz : 0 ≤ t-bit A + p*bit Z ∧ t-bit A + p*bit Z < p := by
    dsimp [Z]; cases A <;> simp [bit] <;> split <;> omega
  have e2 : w + p*h = (t-bit A+p*bit Z) + p*(d-bit Z+10*bit z) := by
    rw [ehi]; ring
  obtain ⟨emid, ehead⟩ := unique_blocks hp hw hz e2
  exact ⟨A, Z, elo, ehead, emid⟩

private theorem one_column (lo hi : Col) (l : List Col) (s a z : Bits) (i : Fin 3)
    (eqn : Eqns (lo :: (l ++ [hi])) s a z) :
    let d := signed (atBit s i) (scalar hi i - scalar lo i)
    let t := signed (atBit s i) (val l i - val l.reverse i)
    ∃ A Z : Bool, scalar lo (i+1) = -d - bit (atBit a i) + 10*bit A ∧
      scalar hi (i+1) = d - bit Z + 10*bit (atBit z i) ∧
      val l (i+1) = t - bit A + weight l * bit Z := by
  dsimp only
  let b := atBit s i
  let d := signed b (scalar hi i - scalar lo i)
  let t := signed b (val l i - val l.reverse i)
  have hlo := scalar_bounds lo i
  have hhi := scalar_bounds hi i
  have hv := val_bounds l i
  have hr := val_bounds l.reverse i
  have wr : weight l.reverse = weight l := by simp [weight]
  rw [wr] at hr
  have hd : -9 ≤ d ∧ d ≤ 9 := by dsimp [d]; cases b <;> simp [signed] <;> omega
  have ht : -weight l < t ∧ t < weight l := by dsimp [t]; cases b <;> simp [signed] <;> omega
  apply split_blocks (atBit a i) (atBit z i) (weight_pos l) hd ht (val_bounds l (i+1))
    (scalar_bounds lo (i+1))
  have he := eqn i
  rw [reverse_wrap, val_wrap, val_wrap, val_wrap, weight_wrap, wr] at he
  rw [he]
  change signed b _ - _ + _ = -d - _ + _
  dsimp only [d, t]
  cases b <;> simp [signed] <;> ring

private theorem peel (lo hi : Col) (l : List Col) (s a z : Bits) (outer : Bool)
    (eqn : Eqns (lo :: (l ++ [hi])) s a z)
    (hhi : ∀ i, bit outer ≤ scalar hi i) :
    ∃ (A Z : Bits) (x : Fin 19), Eqns l s A Z ∧ edge outer s a z A Z x = true := by
  let d := fun i => signed (atBit s i) (scalar hi i - scalar lo i)
  choose A Z hlow hhigh hmid using fun i => one_column lo hi l s a z i eqn
  let A' := pack A
  let Z' := pack Z
  have lang (i : Fin 3) : low a A' i (d i) = scalar lo (i+1) := by
    simpa only [low, A', at_pack, d] using (hlow i).symm
  have hang (i : Fin 3) : high z Z' i (d i) = scalar hi (i+1) := by
    simpa only [high, Z', at_pack, d] using (hhigh i).symm
  have nx (i : Fin 3) : advance s a z A' Z' i (d i) = d (i+1) := by
    simp only [advance, hang, lang, d]
  have ok (i : Fin 3) : digitOK outer a z A' Z' i (d i) = true := by
    simp only [digitOK, lang, hang, decide_eq_true_eq]
    exact ⟨(scalar_bounds lo _).1, (scalar_bounds lo _).2, hhi _, (scalar_bounds hi _).2⟩
  have hd : -9 ≤ d 0 ∧ d 0 ≤ 9 := by
    have hl := scalar_bounds lo 0
    have hh := scalar_bounds hi 0
    dsimp [d, signed]; split <;> omega
  let x : Fin 19 := ⟨(d 0 + 9).toNat, by omega⟩
  have hx : (x.val : ℤ) - 9 = d 0 := by dsimp [x]; omega
  refine ⟨A', Z', x, ?_, ?_⟩
  · intro i
    simpa only [A', Z', at_pack] using hmid i
  · unfold edge
    simp only [hx]
    have n0 : advance s a z A' Z' 0 (d 0) = d 1 := nx 0
    have n1 : advance s a z A' Z' 1 (d 1) = d 2 := nx 1
    have n2 : advance s a z A' Z' 2 (d 2) = d 0 := nx 2
    simp only [n0,n1,n2,ok,decide_true,Bool.and_self]

private theorem pack_at (b : Bits) : pack (atBit b) = b := by
  rcases b with ⟨x,y,z⟩; rfl

private theorem equal_bits {a z : Bits} (h : ∀ i, atBit a i = atBit z i) : a = z := by
  rw [← pack_at a, ← pack_at z]; congr 1; funext i; exact h i

private theorem center_nil (s a z : Bits) (h : Eqns [] s a z) : a = z := by
  apply equal_bits
  intro i
  have eq := h i
  cases ha : atBit a i <;> cases hz : atBit z i <;> simp_all [val, weight, signed, bit]

private theorem center_one (x : Col) (s a z : Bits) (h : Eqns [x] s a z) : a = z := by
  apply equal_bits
  intro i
  have eq := h i
  have hv := scalar_bounds x (i+1)
  have v : val [x] (i+1) = scalar x (i+1) := by simp [val,scalar]
  simp only [List.reverse_singleton, sub_self] at eq
  have : signed (atBit s i) 0 = 0 := by simp [signed]
  rw [this,v] at eq
  have w : weight [x] = 10 := by rfl
  rw [w] at eq
  cases ha : atBit a i <;> cases hz : atBit z i <;> simp_all [bit]

private theorem no_middle (l : List Col) (s a z : Bits) (eqn : Eqns l s a z)
    (reachable : live s a z = true) : False := by
  induction l using List.bidirectionalRecOn generalizing a z with
  | H0 =>
    rw [center_nil s a z eqn, centerTable] at reachable; contradiction
  | H1 x =>
    rw [center_one x s a z eqn, centerTable] at reachable; contradiction
  | Hn lo l hi ih =>
    obtain ⟨A,Z,x,h,e⟩ := peel lo hi l s a z false eqn (fun i => (scalar_bounds hi i).1)
    exact ih A Z h (closeTable s a z reachable A Z x e)

private theorem impossible (l : List (Fin 3 → Fin 10)) (s : Fin 3 → Bool)
    (h : ∀ i, val l (i+1) = signed (s i) (val l i - val l.reverse i))
    (lead : ∀ i, ∃ d rest, l = rest ++ [d] ∧ 0 < (d i).val) : False := by
  have eqn : Eqns l (pack s) noBits noBits := by
    intro i
    rw [at_pack]
    have hz : atBit noBits i = false := by fin_cases i <;> rfl
    simpa [hz, bit] using h i
  induction l using List.bidirectionalRecOn with
  | H0 => obtain ⟨d,rest,hrest,_⟩ := lead 0; simp at hrest
  | H1 x =>
    have h₀ := h 0
    have : val [x] 1 = scalar x 1 := by simp [val,scalar]
    change val [x] 1 = _ at h₀
    simp [this,signed] at h₀
    obtain ⟨d,rest,hd,hdpos⟩ := lead 1
    have he : d = x := by simpa using congrArg List.getLast? hd.symm
    subst d
    simp [scalar] at h₀
    omega
  | Hn lo l hi _ =>
    have hp (i : Fin 3) : bit true ≤ scalar hi i := by
      obtain ⟨d,rest,hd,hpos⟩ := lead i
      change (lo :: l) ++ [hi] = rest ++ [d] at hd
      have hes : [hi] = [d] := List.append_inj_right' (s₁ := lo :: l) (t₁ := [hi]) hd rfl
      have he : d = hi := by simpa using hes.symm
      subst d
      simp [bit, scalar]; omega
    obtain ⟨A,Z,x,eqmid,e⟩ := peel lo hi l (pack s) noBits noBits true eqn hp
    exact no_middle l (pack s) A Z eqmid (startTable (pack s) A Z x e)

open OMA.S_oeis_a072141

private theorem step_width (n : ℕ) :
    (Nat.digits 10 (step n)).length ≤ (Nat.digits 10 n).length := by
  apply (Nat.digits_length_le_iff (by decide) _).mpr
  have hn := Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)
  have hr := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (Nat.digits 10 n).reverse)
    (by decide) (fun _ hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  rw [List.length_reverse] at hr
  unfold step
  dsimp
  omega

private theorem cycle_columns (q : Fin 3 → ℕ) (hc : ∀ i, q (i+1) = step (q i))
    (hz : ∀ i, q i ≠ 0) :
    ∃ (l : List Col) (s : Fin 3 → Bool),
      (∀ i, val l (i+1) = signed (s i) (val l i - val l.reverse i)) ∧
      (∀ i, ∃ d rest, l = rest ++ [d] ∧ 0 < (d i).val) := by
  let w := (Nat.digits 10 (q 0)).length
  have hle (i : Fin 3) : (Nat.digits 10 (q (i+1))).length ≤ (Nat.digits 10 (q i)).length :=
    hc i ▸ step_width (q i)
  have le₀ := hle 0
  have le₁ := hle 1
  have le₂ := hle 2
  change (Nat.digits 10 (q 1)).length ≤ (Nat.digits 10 (q 0)).length at le₀
  change (Nat.digits 10 (q 2)).length ≤ (Nat.digits 10 (q 1)).length at le₁
  change (Nat.digits 10 (q 0)).length ≤ (Nat.digits 10 (q 2)).length at le₂
  have hw (i : Fin 3) : (Nat.digits 10 (q i)).length = w := by
    unfold w
    fin_cases i
    · rfl
    · exact le_antisymm le₀ (le₂.trans le₁)
    · exact le_antisymm (le₁.trans le₀) le₂
  let col (k : Fin w) (i : Fin 3) : Fin 10 :=
    ⟨(Nat.digits 10 (q i))[k.val]'(by rw [hw]; exact k.isLt),
      Nat.digits_lt_base (by decide) (List.getElem_mem _)⟩
  let l : List Col := List.ofFn col
  have readDigit (i : Fin 3) :
      l.map (fun d => (d i).val) = Nat.digits 10 (q i) := by
    apply List.ext_getElem
    · simp [l, hw]
    · intro j h₁ h₂
      simp [l, col]
  let s (i : Fin 3) := decide (Nat.ofDigits 10 (Nat.digits 10 (q i)).reverse ≤ q i)
  refine ⟨l, s, ?_, ?_⟩
  · intro i
    simp only [val, List.map_reverse, readDigit, Nat.ofDigits_digits, hc i, step]
    by_cases h : Nat.ofDigits 10 (Nat.digits 10 (q i)).reverse ≤ q i
    · simp [s, signed, h]
    · simp [s, signed, h]
      omega
  · intro i
    have hn : l ≠ [] := by
      intro h
      have := readDigit i
      rw [h] at this
      exact (Nat.digits_ne_nil_iff_ne_zero.mpr (hz i)) this.symm
    let d := l.getLast hn
    have he : l = l.dropLast ++ [d] := (List.dropLast_concat_getLast hn).symm
    refine ⟨d, l.dropLast, he, ?_⟩
    have hd : Nat.digits 10 (q i) = (l.dropLast.map (fun e => (e i).val)) ++ [(d i).val] := by
      calc
        _ = l.map (fun e => (e i).val) := (readDigit i).symm
        _ = _ := congrArg (List.map (fun e => (e i).val)) he |>.trans (by simp)
    have hlast := Nat.getLast_digit_ne_zero 10 (hz i)
    simp [hd] at hlast
    omega

private theorem no_period_three
    (core : ∀ (l : List Col) (s : Fin 3 → Bool),
      (∀ i, val l (i+1) = signed (s i) (val l i - val l.reverse i)) →
      (∀ i, ∃ d rest, l = rest ++ [d] ∧ 0 < (d i).val) → False) :
    ∃ k : ℕ, 1 < k ∧ ∀ n : ℕ, ¬ ExactPeriod n k := by
  refine ⟨3, by decide, ?_⟩
  intro n H
  obtain ⟨ret, early⟩ := H
  change step (step (step n)) = n at ret
  have h₀ : step 0 = 0 := by simp [step]
  have hn : n ≠ 0 := by
    rintro rfl
    exact early 1 (by decide) (by decide) h₀
  have hn₁ : step n ≠ 0 := by
    intro h
    simp [h, h₀] at ret
    exact hn ret.symm
  have hn₂ : step (step n) ≠ 0 := by
    intro h
    rw [h, h₀] at ret
    exact hn ret.symm
  let q : Fin 3 → ℕ := ![n, step n, step (step n)]
  have hc : ∀ i : Fin 3, q (i+1) = step (q i) := by
    intro i
    fin_cases i <;> first | rfl | exact ret.symm
  have hz : ∀ i : Fin 3, q i ≠ 0 := by
    intro i
    fin_cases i <;> first | exact hn | exact hn₁ | exact hn₂
  obtain ⟨l, s, h, lead⟩ := cycle_columns q hc hz
  exact core l s h lead

end ReverseSubtract

theorem OMA.solution : type_of% @OMA.S_oeis_a072141.main := by
  exact ReverseSubtract.no_period_three ReverseSubtract.impossible
