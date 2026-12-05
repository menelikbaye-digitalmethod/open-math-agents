import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R2.H2.R2 of step RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R2.H2
-- Credit: @leyanpan
-- Four of the eight weight-four first columns (170, 204, 212, 240) are refuted here by kernel-checked
-- resolution certificates; each hypothesis is the same gluing claim for the remaining columns.

-- The resolution checker, clause generator and orbit normalization below are copied from the
-- merged parent reduction (PR 69319), which adapted them from Cole Dexter (PR 52414).
-- The certificates for the weight-four first columns are new (proof-logging CDCL with the
-- parent symmetry-breaking clauses, trimmed to the resolution core).

namespace OMA.R45W
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
private theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨i, hi, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_⟩
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := i * 16 + j
      set v := getAt al i * 16 + getAt ag j
      have hu_lt : u < n * 16 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private def columnClauses (n col : Nat) : List (Nat × Nat) :=
  (List.finRange n).map fun i =>
    if col.testBit (n - 1 - i.val) then (bit (i.val * 16), 0)
    else (0, bit (i.val * 16))

private lemma columnClauses_sound {n col : Nat} {a : Nat → Bool}
    (ha : ∀ i : Fin n, a (i.val * 16) = col.testBit (n - 1 - i.val)) :
    ∀ cl ∈ columnClauses n col, validCl a cl := by
  intro cl hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  split
  next h =>
    refine ⟨by simp, i.val * 16, Or.inl ⟨by simp [testBit_bit], (ha i).trans h⟩⟩
  next h =>
    refine ⟨by simp, i.val * 16, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩
    simpa [ha i] using Bool.eq_false_iff.mpr h

private def checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat) : Bool :=
  let rCls := filterMask rMask (ramseyClauses n mask)
  let sCls := filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)
  match loadTree depth (rCls ++ sCls) with
  | none => false
  | some t =>
    runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
private theorem refute_of_checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat)
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true)
    (hSpec : symSpec.all (fun sp => decide (sp.1 < autsL.length) && decide (sp.2.1 < autsG.length)) = true)
    (hCheck : checkColumn n mask col depth tokBits tokMask perChunkM1 steps chainFuel autsL autsG symSpec rMask sMask chunks = true)
    (rows' : Fin n → Fin 16 → Bool)
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
       IsAuto n mask al → IsAuto 16 g16Mask ag →
       lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
       lexValNat (extendRows n rows') (colOrderNat n))
    (hCol : ∀ i : Fin n, rows' i 0 = col.testBit (n - 1 - i.val)) :
    HasClique n mask rows' := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < n * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin n) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < n * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ symSpec, sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex hAutsL hAutsG symSpec (n * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hAllValid : ∀ cl ∈ filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col), validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · have hm := mem_filterMask h1
      exact validCl_agree (hRam cl hm).1 (hRam cl hm).2 hAgree
    · rcases List.mem_append.mp (mem_filterMask h2) with hs | hu
      · exact hSym cl hs
      · apply columnClauses_sound (a := aExt) (col := col) _ cl hu
        intro i
        have hi := i.isLt
        have hh := hAgree (i.val * 16) (by omega)
        rw [hh]
        simpa using (ha0 i 0).trans (hCol i)
  unfold checkColumn at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ chainFuel (loadTree_all hAllValid hload) hCheck

end OMA.R45W

namespace R45WCert

open OMA.R45W

private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private def c170 : List Nat := [
0x8044ab3823a50901d9ace0006a34814a8729c00006459a850ae10094d94e312a2b11e209b800461f10a6a6c009a9a88e9448080a8a6538ce6a00070451e900fcd4001408048dd34,
0x683d99e8868001aced6abb10eed0038e091b9bce26a48029a0a872198d1587323cdc00129a874d40e341a40935001a92847350002857091d0e60702018dc12000c4a87434010e800,
0x9122cbaf77b2209c0a5c2251a642f2a4c80054278ba5d0033da01d22ab062363b34000d053ab062d0000dc6a7c67800402253274647c1ab40705d54a78522b4b25c30d0002a8f6f7,
0x462a45c9b559689e8e278013aa62e8c9ee7c7b22180bf3d8e078a9580a450964b860500023399ce647abd10e9e834155127932309c0a5b2251a63302a5ce004f220949e002754d23,
0x4f0024e4e932309c00198d1581d1129d2a5472000aad877b91aeee72bb5cecf6808c3e2114075ea457a21d3d0682aa24f26279d8783e3aaa5a52126346408a3318d6ee5000c49c38,
0x2a170615c0024e3f931e51809749ddd03d4c2a4488b000c465232a489164e543de14f684a78c895110a958a91a8e4feab21c31410b320003a1e121293cac548d4727f5910c9685,
0x95c4e54b43d00122a2788c1e0a151aec38264faacbea3000301a5375ba9ca6e9b1199d1f66c79c864532d83c454d2e24f26463a5d098121284e4d54a65743e1e854ee840482cce27,
0x5689122da6c9717c505ea38d6812d940008246131068d2e17000ab128b1f70c13249f50b5e3296a915194948a517a9400f7853da12a05a8016abc312f00112948ea23283d020f114,
0x4125241a0d9bc3400852485cab4e449b8f388b6de4b548b69e2d978215e2000d05922937bc29f70c7b425f50b50428001f102b11c000e87a10455641c8e1f52ca4f528919507322,
0x7eb4df8866a0003e20234d19e94471608c00198d21d252ac3648504723c1c0f2a29c464710cd8acf12406922194c9c05af9692bdf0d11dab900fd6a3f1a6863800056af1dab90029,
0xc1b4d8081e001f69355bce24f288ad5e6007dc31f50b5abec00480e8894c3119151202323ac46a566a0f1502b4b860e296040a4927d54908e200581f85af96925df0d10c1c52cd4,
0x931e51809289e0c6415490400f3544424f0f934a55625862a616381f2cd6265310dd6e650044a5311942ce52005ca34a2510029862322a2c4acf3540f878a9583505c2d01a4d2e17,
0x2cc7d631e5b2e07ca95c98e6c001b95c6acf58b3a3e2166c7928b6072e1052793231d24a7424518005323ca8a60004022d86b9c52823238847845328c46cb13b0de3f1e5b2e24e3f,
0x4116062363b33a3ecd8f2d9708b2c85162941080401362a10158213284cd6ce8fb363c82272a048fb54aac72820033d9d1f66c79044e54091f6a9559008000462b042650704e6c6b,
0x4b25b2e97cc2633299b75bcfe8abfe011660b7e031761382051861b8607196238a34c5634dc0202223323acb8e31c4ec8649c08c41530743c45]

set_option maxRecDepth 2000000 in
private theorem checked170 : checkColumn 8 59186376 170 9 9 511 63 60 69 leftAuts rightAuts specs 0x8000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000010000000000000000000001b0000000000000104100000000000000100028506db00000009600000000000000000000030001000000900014002a5229b0000000000000000000000000039010000000000190090000400001100000000002000000442422f3203000402820a2203000000000400000000040010400260000000000000000000000000400a200000000004808000000000000000007f0000000400000000000000400860000000000000000000000000080260000000000000000000000000040000370000000000800000000000000000004441a430601fc0000000000440000053ac00e01fc00000000004000040008430405ff8000000002000000000002001177 0x3fc0000000a000000028000000000000000280000000a00000002800000000000000000000000000000000000000000a0000000000000000a0000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001512880000000a000000028000000000000000280000000a000000000000000000000000000000000000000002800000000000000028000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000001914880000000a0000000280000000a000000028000000000000000280000000000000000000000000000000028000000000000000280000000a0000000280000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000002a20000000000000000000018944800000000000000028000000000000000280000000a000000028000000000000000000000000a0000000000000000a0000000280000000a0000000000000000a00000000000000000000000000000000000000000000000000000000000000000000006c8a45000000000000000000000000000000000280000000a00000000000000000 c170 = true := by decide +kernel

theorem glue170 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (170 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 170 9 9 511 63 60 69 leftAuts rightAuts specs 0x8000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000010000000000000000000001b0000000000000104100000000000000100028506db00000009600000000000000000000030001000000900014002a5229b0000000000000000000000000039010000000000190090000400001100000000002000000442422f3203000402820a2203000000000400000000040010400260000000000000000000000000400a200000000004808000000000000000007f0000000400000000000000400860000000000000000000000000080260000000000000000000000000040000370000000000800000000000000000004441a430601fc0000000000440000053ac00e01fc00000000004000040008430405ff8000000002000000000002001177 0x3fc0000000a000000028000000000000000280000000a00000002800000000000000000000000000000000000000000a0000000000000000a0000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001512880000000a000000028000000000000000280000000a000000000000000000000000000000000000000002800000000000000028000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000001914880000000a0000000280000000a000000028000000000000000280000000000000000000000000000000028000000000000000280000000a0000000280000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000002a20000000000000000000018944800000000000000028000000000000000280000000a000000028000000000000000000000000a0000000000000000a0000000280000000a0000000000000000a00000000000000000000000000000000000000000000000000000000000000000000006c8a45000000000000000000000000000000000280000000a00000000000000000 c170 autL_ok autG_ok specs_ok checked170 r hm hw

private def c204 : List Nat := [
0x8eae29a9474716d4daa4736aae3195b3471ad0da396071a0002a04c381254002ee49493036aef49a47e4a0005267bc6ea930001542b2444acfdc533f665cf0c003c36c8f09b2a256ccf080002204661a498002264995b492,
0x398e9424226716000a386365c731d88337607c5d73ad8e80003c0793ec7cd39a7023ee300041d0aa159e1c1c4ac32c668a852eb012a0790faa59542aa27e23c4c240786001d78de852fb5d74287deeb5f819359045dd7800,
0xc68a5e180083a1560e2ec488139fe1c67f60cd9a1f80e2e2c0032b7f6ff1d7bc3380e323a2ec7162992b06a0de128d2a541c029d132550c4f0c002704dc1f1d3ba67167bc420854e229d2a04a09289cd206071600019ba4,
0x3f09e08ec74000701fe3fb6681d5c5c2a3880dce184e49a928e391f716000298693490a8002ec09c70d24837845078e242183e14d139a40d4e2c0042a7d8f0dfb3f7716700283fc388fec2183766870c3887509c7fd76096,
0xf221d073470010a46f07a0f70ad03c2c08c64da38006681c43aa3753e5163980049471c534288590ae14a2c8e8e2836baf366bb91280f08c1006e87810e220c4a0c0671d00024d39447dc50000be1a529baf000cd038875,
0xf2a45170901328a5541458ea001a39c58590ac6f22c44a21c440dd0f0a34c1a88080471060de0010a46f07a0f70a1240aa8ea89d010740ea489480de0003743c1a70da8b8438885111d40003306e4692442868e8b112878,
0x7eee2e0ec1c8e6ff1fdb340e21d4fc29f0663315c0a78e8515761c609ce2c0022a0b6161251c74c24723a000488165229c214eb01fabf48e816e398de75e18129bf127efca3aaa60ec1f5170995244890120706f1cc00078,
0xc4174d99a24c29988134300029c542b82989552b84b1bc0003c38c4e41fe398003810742cc1c48a70853ac08e6d1d802933061e4231f031210c0618a526001d7c730f31d5170888e6000f7a9606e4fce52530c11cc003f6,
0x52637960497933268f7a2506e1e8f84990001e64c29729b268003af9307bd4b0332584fce72530c9264000780f2e313907b11a8c114848930001efc737bd258321cc0667c83f88344a8b1a1c970006912984992c0003605e,
0x716cadfdbfc932bb1224961ba1e03c9f60860dce998a0b61a83780c34af0c004963dea581bc543e01e83ea2555515c4b4564df1564b0007bef7a4b0a71509583506f4aa694310e044d2580025492c1283022744a2024b000,
0x686e99d3a6f0fe20d1634300029c542b84ae531f7000590379600a67dc949f691c5307c4639185369bc418c70007bd4b3a40de1e83eaaa12c26137a7274e1f1d33a544a89d1306792c000f829725c1bc00029228e35ff3c3,
0x9611c349cc7dd264c383a716e906f3437d851c63c990007c8f887f7160007000a34468c260df461264003a4068d0ca38de74e2a5d325274a29913b2e1003780026f0fe20d371f414c471290de000d0d12a27100d0c003a5,
0x29a8ba3a888934001fbbf6656fedfe49a4a92586e8780f2cc0f8129083260ca1d10be02c251a94a8001efbde5c012c23a5639829854254092689af35f6c2d891508010a9c12a0009321e1981298e726a4d00092cf7def2e0,
0xe2688fe06c1028be4b80018e8a4390d910e8c0d122e0e01c00008b1127f06380014e2a13ea7c106d0c000740ea7f06f0004981383505238c9261141e84307d132270ef2640032b7f6ff1221c083a1660e24592c29c3ca97,
0x932139fdae0492718fc85b83d0883ac2144f07e4e8007bef79701c07f8fee4c8640d2710208de0e125c3524d52726e4e27c50e25856b3492e000530b8494b20a3c9c0002504d1fd936001148721b28c0d1495526001150d9,
0x45e8a84c9455512780049e7f61e03cbfc3801642aa4538429c2318701e36d030710eb1d42d85864a6c06d4750008bd1508828b1d55494d8ea000fc8710ea22c4529f28a8a9148690da1a1702280b61cd94c9e000911263fc,
0x8ea631fe3fb3f21c43aa9f1985155c22a14f2702a85b0b09291426114c1cc5528792e0017042a0d48a5268969389f24e0003801642a9c208c100c380a01e36d032020e21d41a0383183690bc9e0b66cd252e70dae28c6000,
0x22c37949ac9936315528960fea3a4e00024f2719a075938000c32e0082190ca2931b47f0fe896318000938436687fc3888312c8a5170659380004f09f7c03ee0dab7184438940be18124dfcbc330c45c12bfe4a926a4bc9d,
0x6e10d010dd314610062c90001d46e077504a0c3e92240e0dc21a02314374c600030c1002318701e36d030710eaa003987d42e26517a2e0b61b4d980f000f7def2436a70a9a91c448eff859bfc7f7270c32e03184a820864,
0xe2a003987d0eca0459aac80a3763ac0768f019a38003061002319440e02c2198a8ea0019d24a0b68bd152271321913386d5588c1560001722b93fb3a000af462aac27cb199d14f16ead53293f5580014107d0eca0c91207,
0x15eeb1d5c75558618950253f0ea1d4a2a452259528c527ab217014b29600093b8d3f0ea1d4a2a452258ffaa50864f4e22ac0001a43306d4cf1d4003557f6d1dfeb527f8d51a38007fcff0e00590aa914e10b101e0a4c62c9,
0x8e8a52788610e23458a8f938001361ef2364f40002968e7c03eaac5042615600006e10cf78dd3066282080b328d1c000791be1e9361ef74ee901b83374ce94c722544e028330550ce699560007ecfde4e3474ec1c43aa75,
0x4a19034bfe346ff0051cc49e61c5783a4dce2c8c2c8000ab0c30257fcff24e0790f41f5361ef504e9dd2096130e99d2a9c44a89c3e06744cab00026d3e02ce3a93d0f0a724e05945c21c4ca804522c4322559380018ba50,
0x296cadfdaac7bef796418c24ee35ff3fc4869402386945273127c2784709a1218c000619700250c81a5ff2297f873127c2784709a1218c0001e46f87a0fab2093b8d7fcff121a5008e7312783315e7c947096590000c32e0,
0xb80015285009e1ace324684507a10c1f44a89c49aa50007112384116726c6f2ac0c0bb08b2bd494315f83ec54afbdf689651ca94001c648c46d5600005249d7633409c1d4e32468440de0f42138907c29a273481a964000,
0x1ba8a8f90801069c52800030cb8012bfe7f87042384b39893e138af16308e1342445420042a7153820c628007ecfdd21b536a4ff9fe3fb590619702a50b81402786b38c91a1141e84307d12a27100170001c448ea4d5605c,
0xaecc14e9d322c48c999944ae02c588ae35299163ac527cb1c000790fa9f8f7a8274ee904c09674ca71d287c44e898268c5000f7def05c656fec6282924ebb1c6bfe7f870528047096180e624f84e0cc578b184709971c24,
0x6a4d54003537f8d49ff353000cadfdb4730c09563bfe62eb81fe0c508e12ce9a6d3e093c9184127a2c4e88dd4ae124d005e68e0001492768ee34f83fe18aff0e0b470004a812bfe7f870462a6d3e01049e9d11ba1e025049,
0x216ffda8c9292ead85f0bf7c44315bbe19262887e915140fe4c625068efd9fbb554ec1d438a7515e2c5d62b8756a9412b8d30c49d528003827e1d43a94544f1641865c0a9435a3d54a0009e0564964f0003557f6d4daa1c1,
0x44892ab62c8001aaadd89f138b189c898d1a2592959abb0ad04e5f6be9230d72e0b386534a52a5917d0006562f05eb4622c2857604e48c2b9358831089a94e0a2180b0cb1800660d18b1b4600044892b2b6aa000018fa,
0x688cb0b24686b2e8dd13586aed5a35469694b74b1afa1fc43da334a0003f48731a68a589a50009260140310c808dbda232c806dc600370802590b82fa5ba58cb800022a4a18d3452c45c00041a7b3065ed4187b8ad9ee963,
0x9cfed9a24938c1d60f42244f0860fb4a000e18beada09d264e19a406e14ce2499000094892e148814c271c43860b5c30000540a0c338700008dc334d6fee05c3b4e706e21a7b896a0d287d913926e240017004c49a35ba1,
0x12cf94001c05b89120089c8009315f05b0b41809499e3843700883b44e8bcc988c10e0f506a0e3f01f64c80013c27c7d913498e1e4c85b6947042705249271a0f42284307d132270eed2800025224495fe986488ff08a127,
0x83e8957507f1001a920388000ad85e2be22c285f2a493870785742284307dc42ee0a67112391b710000292260ee89c3525d1749f13e8837100009c3e309c13d5c9ca5dc91df283d0a82b08dbe4322385040730ec9e93ca30,
0x7ca001c41f90e27e01dba8302048bfc112e02704ea4c09c14924be5146a054008b0ec8ecb80004eaeb1d5ba97ca138279b538891d1ec1024225a07a7a2e0001249c3230f94003881389302724938707851c2248f08428053,
0x5680dc1987a11a8124c80044e718460870f20dc19a0e932000151152500a1c380500c43202164807264b1970803000fc8750e27e01c83b750644c0811024f95261b51381613aa2a758ea5d59700001382d85a44e8bcd48e8,
0x665f06ca040f21f513a82131264001c1048094891252c8725220be17ef888605b0b43f4503e130c67922bdf24e02c060dc16267117bf1276b01dabf37e4ed1d9bb232865417c994729d4482390012643019d02e3ccc1a11,
0x2269c0005b09c148e33886bad71adb5a3526a0064110009302724938ce220f42283f085248004987248b24c00016c2922744c1ddc400074058e0cbda73e2f9f110c830f71cf3e17ba5f5efab7052450511c90b6138e3037,
0x687e8d38002fe6d01b06838869c003de473069ecc994923f6089c922c4a4120292fa01886404807006001f90ea1c4d384f49a2cd5ea4a2721594fa2a288934001c60706040917f36a0d82c0573968bd138500a63a0d51a7,
0x56cfb451ab97cef99f22850e61d916a3027e26951bf0000308602c39320002705248c71a0f42284307d130770ec1c86da270d4694861642c669d1d05338891c8d9a700069c1b9c40a014d129b11c269c001a7024388c0835,
0x4930447ec110005c1269a738290c8917000069ce4a4c22c4a4120291443f45017d00c430b1c997e0918e341e8440e21098183e048bf9b506c710280530d0894d9a271c21d4fc9a7000f8c27a47166af5253f07d81449cbef,
0x2a1221cdc8090ee723f39d8fab4cb1000688d14b1345000fd9fbb4a2e009813926392590e096309c148e34228430452341e83e8983b8760e436d1386a34a01403356350d5dac35947414d23aac1464053a900230639a5000,
0x3b1204a84805a71fa3e950000ab11322544e1404d88231c0d4eb1f10880f4c69f63b10384d40d41b02e0509b0007f0fd08f31c001aeb5c2c40d5ad97f6b402cd4aac000758ea844092634051a836c398729fa451225cd481,
0x2fe6387118e00107df241e7ccae5f3b9c001254241d773a001128500a226c2584a3b46d4220e231a638050353507c40b03d5de26c0004e0a426c3504a5d47682984431a028db0e231d225cd035910e6cb11f190ee701eb9d,
0x3b08982387c3e67d5d689675cc85d809f7629c19080005445494026050e1d9780500c3ec8632c2c65903f8833dc0eda295073a6381a89b840f8c27b9c3e20f4ec1db08e1101faea5de124da80b02c62d778001365884d800,
0x26c3c0793ec10c1b9de09a12cee9a434a14c0600a4605f83d83a3e6540000fb21858d908000524519089b44c14426a2544e2004d8000f61f1129f33eaeb441bae760ec5372714e02b84d8003de0dc199f00f489428051,
0x5c28b1151a20bcd89af1ea6c2d7c209e27340001b8333b05f023848014696400001fa4395bc810006957104b07ee6cb189e13eadc872ec30443c05b3036c2142f22f7360005f0bf56e3f5761821fc02d981b610a17917b9b,
0x966940600a2fd2240005109a1202a225340689ae8e56b4d711535b10a778f98302a00020cbda830f71eec926425f41495009c13e40aec1fc43d980789007c8f7b8b0fe20c42b9a736030c103f07c76dcd80092a14426848,
0x3bc0f0230303e6215561a534211c73a2a31a39556000018028c68fe21e39cd48fd21caf95600044c8964483491089c429f375aeb9d83b14dc9c48d48700012c251a53d6030050462fc634180f43e7220001dd7160fc1d1de,
0x5f4d01a2052d6872b5b454778428433ec9044d2ac00009c89926658d643f8836b07b9ab8316ac54243b5d6b9044eeaac07812c254883488b429889461044004226b7085ad41f34107824ab94b27ac96922663044001dd,
0x88774b10002c40d41a35b90ed68251a83d60282318d90e000ee83c08c588eab446e2dc10d2181a456d7d9620000d5ad9806b402cd4c87000144268480a814912b5d6b8ab0028063586cd7601122c4a4d4b301ca215152ac,
0x34c11c74a295be000028061f6431b7c8790e000be1a1015220002250a12241a8349000140318e3000dc711db3b07e82340a31b02e0740d912000bec80900000eec897160f02300500c0fcea98d3041240500b36d22400038,
0x73400028c873d81fc41a2c0bc8ac4139a00a018711b590e000beb9a052e68000272264999607f1067b9160310bc7aa438008227b03f8833dcab0b14896bad7243adf068d6e4435a5be000eeadf078118be2e1014394299a5,
0x9f21d5602722649996359106d60f7357062d58f504a092178d222e45e11c4d085344c552080a1d611976c870007b0419ee735202449595ee864b52ac0008690d96a912000028061f64317639c070111c59db5da0f806182,
0x3a665c3f8301d67cd150855be0001291224b24a40aac330b842584933c67005adf0003ec8616455800015026050e1c028fb2185916e04b08e678e601107264643800834f6577c8773cd55cfba05de001cd9ed5bf081f184e,
0x8f72263cc7a30645c952c37c80001997c1d60691508210a8a0fb20c0bc17c790355e2bc4001ef3e00cc4d0962f83ad01917254d01f300083ef920f3e6578f9df38005df21d6fadd1fa43802b2f5b46601391324c12c23b2c,
0x65ef9df239b3def981bb9b0001fe0e3df836f85f12ef90e0cc1b97c014069cdaf108e174ceb9b00012c2505636874515b676d6da1b539b0011ee449838f31ea4380022e4a961aef000134241d3086f9a0e3df836f85f12f1,
0x8a5065ed4187b8f7640aec1fc43d980783dee901bba53e0e983eba74d827a28ab74df14061096554e6c0041c7bf06df0be22c6bbcf6c871060cc1b9ee2f87881ac0e0ba7aa06a2e09502c4d22f81483442be4000b747e90e,
0x1069ecc197b5061ee3dd9026d8198372f87c0050790f4894288565da8991387c12a260f9bad07eeb8c13b0016ec4c026e518464db0003de1e03c9f6086778c104d09402c061b636c0021047c7c6e6e0d3d909c13df21ec,
0x5f68790f8d843c0002584a0ac6d1158e67c800112b8b0ac0fcef3e6000150288525dc8947f10f1cecc0db0003d86d96e8fd21ccbc8c8377cc7c03c9190007bc3c0793ec10ce984d0961282b1d1336104c18e64568b43d919,
0x15cdd40016e3ba87c1f83a3a65f1f200a3ba000f99f41ce0f0c997c03087c0004d0987782196e1ce2157722f0dc5b8001f61343c8b73155f087cae96e00058cf68830ff224f71b63ba0f0be00a7ccf90ef04307e7cc7396c,
0x3e6eb5d73b07629b93827115cdcc0041f83cae5ba0790f07d9ba0003da20c3f9ee25aa554db3117a31161ac4176dd0001838dcdc90f2dd1fa439978830ff22636b738d8dd1baab93ba8954c45f0ad1722f2278ba21538271,
0x838f7e00c1b7c300df14042c8e1dbab7500044c933a1658e89d1ba3000dd47d90c808cb201c008024640017d05245093b9b233071efc1b7c2f8977b758440de10b746e67d4f687c10a8992004d6ea0004187f44a15913885,
0x8121ee044063bc1342584a3368b47321d0007bdd203306e614f800a0f4875d2ba674e9b04f09f8a2ade280c292c8740022590c1591399e0163e0c402f3e72147a9943260d6419f49048710e96f43a0007d90c658e8800400,
0x842930004207c613827a4c392e69238a222d254288b34d0930001c344a0d01a85031c7101bb750011ca38c708deb7e0ec537bce8dbac52744e1c8c82404a44892b9e6aa61a40ba024ee7d0ec050f21e0f802d0860b8c19f3,
0xfe700b19ee0766381a9c3840f8c27b9c3887c41ec88000c044187f9100908939e6aaab0e4ba070ce7c4f243910000e0a4c2fa0a4e484e0a470c19837910711ad0506b68c9ae35d9100007db213dc930e1a466eb08a0f41f,
0x226499d1b013925904187f38258c271ee38c91a1141e23508535c1f146895238509100024441d7bd0060e3df80706df0c047c4e1cb23013825f41491424e724271c66e70881bc216e92200048822a0a1c3b1a1f643156083,
0x660dcf807a0f2c6112a2644e1403e0953964681ab1c418240e08000480948912573cd54e4986902e802d85a22849dcfa4448a6784f00b6586705f93b7e2b01dabf3156fc9363b40f0ecd983b21fc6512200080122013027,
0x4f2d28001a44ba1b05da2e4f625a440000fe200ff830064714fe8630a2225182290e4d3c004207c6e71ce0007f0d35fbb4f7f0001c4bf9694876443a238244dd1b173820017fb87602910e09ec2fa0a4e485b0b4138291c6,
0x3fe0c0191c53fa18c288894528c03934f00020dc4ac424e31c3822e0ca1c0002ef586876440644889ed588bb188b116200011e25914a440009e5588735620002a0510a4bb8e29ca1fc47d2521d0000c818a007120003a075,
0xe0c164427b50a1fc4028741448c918000e726d140310bc7093d8000660d01b0de2fe6064da87016068919829100003d07d50a1c00039c48d07a0fc21844d3d219981461a523b4f00058e1524715a2b051c9217ad3da5070,
0x2143a0751bc8458911423e1794628f45c2d45609a50aa1400488064484ff8850e8370c10fd4f4a444e2b10007f4410da4145fc21c880001fc4020a06410cfe97f1b49ec00243330274348600c891ce51971462906ca29,
0x10a83499885400091963854139239ca50a0dc1b17f1b47f4fe08312c875428004f6ac441a1d13425942831242105c49fe4101d08a11f518a14002856025fcfe0da50a0008a127086bbd05b010008b8360653448a46ca1d,
0x836f84b23e2562002151c40868284189643aa140002604e44c934022c9005ac3576acd3d42a4685491c518ad159249218bd2c6d291386a39446d58ac45880002906a44c6946d86a00020c3fac443ae24938962fe7f06d2c4,
0x6e7113d80064248ce204f0d219836a253623853d80006e0d8bf8da0247f0c08710687e89180004a44892b9e558619c391424eac6151c405a0b942b34740e7ccc06432e3651487a0fa821a78000eaa154280083af7a0e3df,
0x67a2b05b92150c3799e8004f4cf44e0a3148ae52513f0a28b59e80063072441b1c38c5fcfe0da6300002104130482c088761348b91806c0a26cce30003ff220211c90003706f182084c60000964888b832b1c0009ecbec2a,
0x45c953406800020cbda830f71eec8130402c6e18041410441a0b43a1f4e300000a0187d90c64291cc8828086608058dc300724419c63220018c02a22a4a01e9911c28203987667a20c4d31c45c7f83606507675cc8800,
0x38e644000830fe8b0e3000381069eca7b3871f02784e8f6710c8b872faa148a127086718af9c99101dc428741b8ec8209825c23f64aa2d766ed1daa7a522270af8001068744d340306b8505c878f4370b3c795f888caf95f,
0xdc1997c1b29ed119cb3940d42d9fd10420517a230001a4369b1030f11b1a8506a720e13c209e88c001fd300369428002c67081a991030068d90690c8729880600f48953d80030002c6d1824182144207c45e85c2d83f,
0x39416d1788410285a3d8000d26740a99b0be16113c7a0001dc400741b88251583c0b05f0cf8148f60010504339416d13c7c0c11eccec7a0280540bc792f866c1e3c5412f18393c8454f25df3bf780f04df9ba2ba34d109bf,
0xab0060e3df80706df0c047c4e1cbe82922849d779c644660e3d96371071cdf9ca086726440771001d03a8dc7648acc13b31faed1daa905189e852c7b0001a43684f362f11b1bc237e001c404e710000e147b41410e3d1bf,
0x83f0aa0f0fb48cd3c00083446c70af9c0388724e1c06811025a78fb218e71118002fa874c191424e269a034f0000dcbeb21246724000590aa718af8000cc7182c9c085413c7d9c348d08a0f42183e88c0034f2bf075ef059,
0x764da5e2963766da1e33b46cef21dabc95a854da23482c090991a790ec29548323000701a79c309f018e2408813221c397d3060a4218418f27fcfe8748f20003c87843a858444790003ec8639c91000203c2239301a109c4,
0x452191918000d21b4d8b636470881b8338425f20f8d90310795ca48850645d90352587221642b8528b04608841c8ac45bb3678ed1dab3c000a14c8991000714c1c8472cd9241b976cb209cc3667328b0460881d08591599d,
0x6d2f15b43c66cef21e4ad42a64d9a22d56dc5b4b5b6d434b54000771001d516bb3768ed53ca90518294960006461e44488b1d24b02183f3946202d80c01467ccd0e80c88e0c40003fe2006e22b5bc1609600045c3a04399d,
0x2f80d46c991030068d90646201e4449fd620000e2983908e58c41635aa10cff88010a1d115a160b0ec8ef92c0a8b54001ca39616c292d510420517ad50007f5d912c45e3a043a2a0c86c9b1c8372ed92413986cae65b322b,
0x402c419a0754142658e310000e803eb9f330191149971b2c4000359800b123dc05620095562b1854710169c330701a04c088f600111c7983af782c855803071efc03836f86023e270e5f5ce02922849d77b3c5aa0dc199cb,
0x32200038a443f01901d1a44041506d9a5678000348660db0a87d90c58858cdf84f44a918e2a3a11a1d91d85238e09c148383f079c8c065640b54002dc4864504ea5c5880001291224ae795649270f0a8e218605a10c8a127,
0x7e0280508ad63eae49c2a01803055f3f00009d99b09c13a28c600c163eaf8273f07e0000e233c392cf0001980c88d4cb8d9526000e01c32fa1381491424ecf031a9348826900b40678000e3b3c3222704fa766780012538a,
0x678000919cb06a0d0c01fa1b4da4001c4402724c400022e4a99b92c000701218278f0e384e8a38eee3d3f4767201d84c89a7228c1173440d81b8b0aee6924a911800526cf08992648efc04b2440c86902a23034a36d9e000,
0x48e90c4e8a31489f83809943a01911ad5001069ecb21832f6a0c3dc7bb24a409c470e5f42198201660020ae13101b04c89a45cda40033c00a0187d90c48e88df80750e2c71220990c61949618804c09db4a0b06071ce284e,
0x1462918fab94fc1cc3b33c89b0503844c82a8c225c1682e550cc06445265c6c9540011ddc7c76720e45a234b6dc584b8b6d594d25678cf192321662b52a853d62154000a4cfe805064608ff8dc6780016ab3c6d270089926,
0xea7fc191fd1b45fc219ca09c1a913b4a000711c397d39245021a0a0ee1d03a9fd764105708544608b449bb3768ed5a5290518295a50007b6f71eec92902711c397d39210cc120a1b8f6c001c004c44c9347871c91d2189d,
0xe61d91d85238e09c1483861479c3a8710ca89d140687e0000aa3d96940147d90c64291df807567a099429ff064fc0001c439270c273db054454940283101cc3b33d67a001429ff084f6c003db7b4d281302722649923bf0,
0x30aa0d9d40c16902d312640b6990002805021f54280013c29d603af4a6fd512bc27e2fd03d07b390fc903a922448e80003705c714c185f02a66d8800071071c171bf394b54003105aafc0348660db0a87dac409e6fd1d1c5,
0x33a6c5e23636208e93240c50a29dd7a257842483d9c840e8101e23a0005905f2b71442c63aa85166a140008d1208b2060006681d438c7a3060ccc2a032061cd3aa7714e8e80023a2c82f95b8a21631d459a8581436438872,
0x75e0dc17310390ebc001cb6200ccc28d940880c3ebaf00080439876524808913100005905f2b71442c53203705c10d009c84141d83aa02506489320003969906c87230a0cc1e2024c8001400760fa81d0203c4c80003486d,
0x665f16a80004809489125559249c398622849d6aa45474ebd9a0714c81cc3b0b467a27853a7a474000b22756742f85f8b157ccf40031c1322d0002014060cd3200075f031882014060cdd78000fa265173100009904f0a7,
0x74f1340009f8a3141a53880b6708aa1880ec1f51486433acf10106a08ce38000370668119e00040460c1e01430a1a8002d5254d01532a80eaebcc40001b21c8be033078808aa00038e645a500044e8a89f3af000991008d9,
0xec1f514a300c905ce119d0d505c003880a871cc8aee1fd05c001178f01d83ea024528c023064384720e5b880a864533b3a23e9398f8006809f9400751548292704314672922b888f0001d233c0fa1e96aa2522ee953f3a6,
0x1f6431909c282d0543b07d4521916e02863ecf03aa024140f021a0482c000962014060d20a8001b21c43931f5b88183203c5b70580011424ecd98f80070e5f41491424ee3a0b8d90e4550be1c80660e9014170011358fa64,
0x1636914a280f416112ade0c00c0e3b8e00036438872818c7d6e17f0c83696da1707905800416818c420b97d5aa0a48a12722e4a9c727e500cdc550be49c92c518b348aaddecbdd7b4f719b8001f643190c1538505c00417,
0x1e65840000a2066259a92228cce13f80006846906a7e0f82ed3f91a000c05059ca06016d0422a0f41ed182092449fd9c0aa28ccd55a8000e61d98807d42e8a5181224fece05514666b0500024e496914522d5000b70bf864,
0x7f4bf8da02a000fc829228c7d3b10c138551a51c27104200033704c09c899262c670818c1671c45093b1f5de1d56ac1423482d5a8304882598e2080c81eccea301e26000aa7f2c20f08e98966a420a33386700010698d,
0x22ed0140478758911d5ba98f00004f8fb227144be9f88a00a48a127066d29c405b3846201e076404420000d90e21ca0618f13e3ec899f92a80a4e134a71063c0010804c4998f8150620c8e41cb3fe1041b0dc41263c1d18f,
0x8f00001402922849e3c12663ebbc3aab5063051c73378b11662d45b4888a8ff85b06071d5a80053eaa05eb370009d54009d71c000398b43fb050001c83960c01b9ff4162d15a8003f0ea019c780ec8081d03c3911e000201,
0x39072c1ebdb7b6000130273220c60a1fc322000e11c8396e20c8b3a49c92c8f991000e3a3c17d2184b20aa0139648e3c00004c09c933378b11662d45b8f00c40a97f488368fe478000708e43880606444e0a14ec1d5221ff,
0x24c0c55ab8e258cdd7545863f1643ac5a8b68a98785b06871d0583056a000399fd3f42641a22c6ccd95b21c738ae202fb0656a000e11c837f1e00033831e4215ac780e61d8c897d3f07e402875168f6c1d834078824c8800,
0x227144bec50052450939543f00d01e2020ee1d86d98830816e3d1c737f054002b50e30320a82624c0c40ab1f82a000fcb1f2a84320a80056a7e01a03c4041dc3b0db71d0548e90c4965f4c211c0531e8e3b8856a00013027,
0x61c82c2f83033671d888da0b61e83da2845e8b4df961750ea5d5bac66a4f8a32a754e0000d27f496914810a45026fc0007137e3ec8997d2a8550001bf04c4981896382c6fc001bf5b85f5909bf0005518f90c37e0020a8fb,
0x24c0c4b199d5b845093b1f5de1d63d2840e61d83ebc238e16d13a2f45417c4ca2d42c85c7983c31a6fdd23a574ce9d5c94375eaa50b800784d902fb65456d99e100054e0d08d20d41e92d2287c060294523115081e942000,
0xec1f5e133c38e809c404633a1a83500042f05d6e17d64305c0002805245093c4d00b05c089820ec1f421a0440e0f20b80089b1e839876784808e38467101a8cec4d000804233404041d46d87b3088963d04f8f400013027,
0x484a444caa600019831855452364390874608b90e86c0dc018d621d000fc2298590ab1491d1910d21b4d8bc46c71e20a95482e3ec89c512fb1401491424e1a93247a3104a82003467816c2c2a65501e8f013e44afc000073,
0x48a708b1b2117e6909daad5604449797c54c0001291224aff5753fc22891542a450002784f8fb34914e294518a0a9812bfd5d4ff19e19d3063a1530003845f60d3d922849e0cbda830f71eeab729aaa4a28cc454b043a8a7,
0x8260e048e88106ca03363906e5ce1b64904e61b2b996cc8ade2bb30b0f19da1df790ed42a3c95808c16a1482764c83b1532aa4dd551b7596580a98000d21b4d8b636c8d95b322c1108ac342a622649922963384a98002a6,
0x6426b16206e0d28c0b00003908b9160690dad98d8b656c6d90b00002a61b02c8654521a6150fb558c85621530007224239654c8a4e5a2e0c80b81f03d11070a0d3d9643065ed4187b8f76494813925f4c111424e02cc03b2,
0xa3ed5648802291a0f41f843088e19c504c0c0c12d4000b506c8713443ee441535a80011e2290e622c4d2280bc54c7d9135c31e412ad400091d230ad1469d8a98007f61e43c21d2a6364390872c01b02c8653440187daac,
0x1b87fdcc8003f0ea01d0392645f48a14871c9d55307613a22d33a8314a4c80011c49692055148000a053a89d14899d5300000a430089823540f87418163e1d445a2a40eea43b3ab71ceb0990000d816432ad40d219a151b1,
0x7648584ca425121d44ea782640001291224aba95ba9f22849ca2b344541d4990007320901291224aab0b202e5d49d4d213b24e5215120e116e640013204c4981839922849d8faef0ea77cfd833732000c0aea1d04b0d5099,
0x1b8f6c0022e46022046076512a21450b60d00002aa1d8f270c4589a80cd0204183812e64000690cc1b4d89c86c6d91b2b664582204608745617c3439913c27c7d91370e69229c528a3140991f82fa52014a8876a2a1da3b3,
0x3fc7f07404106c62d7200c1b8150fdae5074b940009e13e3ec89b877b60948912505c618e411424e8759a08b7b6000e11f82fa7241491424e10dcc9c86941482714838714e294518a01a045aa01782f55f2aa21c268c13db,
0xe71728753fe7ec4c94871cb9400114896498fc3a8752eadd627554c2702a06854c001ce31f0ea7fcfd899290e3a2580011222d7290c24c5f41491424e9d84e09d898d294144b0a41383b2a22a68b49dc4c000e718f981,
0x7f81411424e10c1ba001b824cc122c00ae648992663e370003db3841550e88b2a7081f1c8880ce7203c0817c49a04be770e60c510a004a1054149b384000e402e07c0f4e144f89d13114a2e0c8221532e5218498be9c2,
0x6c8ad00039c2c67016e32333ab541402922849d9e2ef38a60c0280602466c2c1c2078635018764609fce10003120306dade40e0f8e10002c0b50991cb3843643888745c3701291224aab01702d924720c18630aa3a4d18dc,
0x180c0c11b20007085f0bf2185f5c38296786c83b0994611e50b2b408071cc18526466c8001b2834f660cbda830f71eeab7144a00588af4966c8003235aa60c8b8405008308e9b20008595a04027660d158e86cc6c9b2b63,
0x1b460c7ea2b08c6283da07086ad000034070cf1072dc3927240002724ce70b1adc33ab108a1275de624e2ae406005cefaee0b66240003406e838c48004528b83208836409813926062e70b1a16418c8cce83c0683c4c49c5,
0x290408be2c10006c83486d362d8cc49c9568714e1b646cad99160884561613f8e833ac84b18bf276ac15692f2225f15a0005c86a82300c0226113f8005b85f5909c2001081f184f911019ce05f5b8e1e040be337025f380b,
0x568002103e30bef9ccd94d1b4aa5141451b4001173235aa220c18a7080a210611d3920020d3d9832f6a0c3dc7baadc610be5828a5a51450a4aa1180765820003486d09e534d89c5552d8db20cc6cab05b30a74582214428d,
0x67860e04c0880c714e182e05e16503b230f61a51619d1d0c8c002b40d816432a290d30a87db21588b10002b413c27c7d9132fa0a48a127678b04e04538a5146281c90d21b4ce9b16c6368e2b646cad99160881d08ad3f858,
0x147058002c404aab0c283c06881cc182e812716044065880016206c0b2194e01a2642b100040c45c8b23c8690dad98d89c26cad8c14029228d91939c70b68bc3a21606a480e2b240beb10002c404a44892bfd559249fe186,
0xb64749028851823049a2f5040007d90c63ead00005573270e44399000094891255586188a127668c8c0011324c0c4b231f3f8b10003fb0f21e10eb231b21c4390875880988992606258cb231f7390596e0590d290d23a46,
0x8a0a805e0bd5541da4d89a556ec82029118860ddaabd812ed214408767019159c58530b215aab000a4e151c3694139498001188b0490938f27f5178400b660ce38e91cf250490004ec2704ea820ed26c4d2838f22952524b,
0x9c89926062e70b242138a0c20f9fa2909d5408a41469220f8000e81ccfdb8e29107c00422069084fd41f0e82220f1fb45e9181805b38f08400089116b11919f93f00a01491424e0d1ccab45042784f89252714e29451,
0x8570a61408c514a205b0a751292c3b11f40f0a40022c45cd983486d6ca6c5b23638500003a0884588be1485b85092a1480004809489125558c8cc307567860e04c0880c70ce282e4085213aa786642784f8a856f1d0a2945,
0xaad0ec1f28a7e01e03b0690a4a44207c72220339c2fb0205f4097ce6107e80c1b660903843840000e29484eaa04520a34905200009e13e3ecbe8295270a6103e380cf9e0410e812610060db30481c21c2900071616148,
0x5a90806c87110e0542aa1d112b11919f9608d3c8a127732fe00040c458d99b2c7904c44c930312c8c7c0a815000c8e3c9f90500a55a17c0688e049a2f3fe16c219c7394d903486d6c66c63c80045d0a0349c738a8e027238,
0x3c0c00000236fee0649b837080187d90c744c85c2a47486d104e09d146d195ca58252505770dc00044c9324762e58d2189c13a29051a5a5729603139c284c6d370840fecc5378b16a0001a83f67f0fe5fbc7b7e10146e416,
0x706e10030fb218e8815b8548ed11802ee0c01b8eaa463b646c1580022c4a5a3300000d406e2ff388b50e03006421e43c17d4660dc271c346600012aac5c2b50001c0642145c39a25c25f4050410520dd713007161882f03a,
0x358d79fcbf76bed85b122812a250710816027b8bf84008482dfc8003ae0a8209ed3c063814bf70008a51836211c245b09f16be47ceba6e4e245c5525a7f2001c39a25c27b4050835c47b82330000008811b7f70324d751d7,
0x68cfd8002fe3da144419a63dc0c4808620bc781af83c6c2ba5b12284523bdfc80048c680809010000acf62fe388145800061f643123c7b386fe64447b0000dc1b11b2feae5230e22705082f22845aa5448c7b00070c3105e,
0x3f89188a0a34f31ec001a334c028808001e4600058ef3047f021b17000e898b913926bfd7f8000d88cdaac7b04c09c8992648ec5dacb586aed58d21a2014d79fc8236fee05c1b8470ad11fb2ee0c01b8809a67f20007f10f,
0x1462b5958bc68c2b9358831089a94e0a29329a8001634862704e8a4146d195ca46282e718d8701088b8380008f658d2199813a29051a467381803830245c2123d8005fc7b428a441068d1818312023c98b9803944187784e,
0x620a39f8000224ff521bfc7e0000862ac642701bfb81706e11c2b440e08740002604e44c9335748e591ab47b6fee05c1b8470ad103826a572919ce233106205379fd1660c9371ff1011ec002312712494a89c194d1919800,
0x7140901702d8e6e2df80002fab681491424e0de0d3d98e670e0cbda7167c8274187b89103fb8a7baced5b94771400123a1d926e1ce23f02fab681491406f069ec963387065ed0be09d061ee3027ba1e15b9f21442cd2207f,
0x7c0dc1b03431cc0c003013e20f8c120b016104bf83e0000a88a9280500f597a440fe2690938a00124dc397d5b4710f68290860dc28a4410670c80a346061398b89a604100429834163a58b8007f6fc04f09f1f724dc39c4,
0x8f6fc1aab1700a3ec86247386089bfb81706e11c2b444d4ae5232432701399589c636d18420ca52ad1800243462b704e0840c0c6d21800388bf981a4638646ce180009d22181b026364598180010a2111a3037147b43f89a,
0x6582784f9139005f4f78299308fc000bf24d200beada3de0a4288790f08a4f823f53a238f9a9a2628fc0002404a44892bfd924ff0c311424f2704f09f930adc610be92d2700016417c2fd5b8a29383164e0007f2bfdacb58,
0xc0178f003c068ba4f880b060bc1748002fe7f005c1302d03c779aa825041148606c4781b0b5f354001170f230002c779823f80c08a21110a8bc2584a64e975920b220c96d088007448fdaa9ec2264999623f000fee4e23f,
0x82703c4141246f042121ce84d09d1b8005dc7847f10f6becc1b08856c48dd0880045c8bc4d08210a7f0f991424e0c1a01e362a0d0301df5d200080a110d8690d104b014d78d511424ebbd749a102c600790eb4526a80039c,
0x2fe910711fc422000609d53ae0d14780022e0a92d2583da2a4552441061fd77c994d6a3c6089c15eaf86080004c09c933573dad59220830fe7b8189aa0a219c2619832ed797486e42245d2d42346e45093aef46e000bf9fc,
0x761171d7298536eb4969f12720013727165c2a92d8a365693c9c9390003ec89c8070e5f56d11424e145801010d88b84d0f268121cc1c7c1d27590403f30482c7c1aa0007b48a92865e7b40008145a8a048ae90000a8201ed,
0x75cec1d8a71240489462594bc2b52c8000524509390100c432442ef51e1303604945c225140513ac0f0ec18d0860287298b016390da22f0964040003406e76028800900b6828b002021b11709a1d2d00c19010004e5d8c5d,
0x5b40a63989b3e5224acaf74325a97b800048094891257faab2493fc5c2660cb84c0d81242580a5d28bd7122e126214179f3126001aa9ed48820c3f9ee8bc6a91b9392025f50890c910a3c2606c45c268638894240d5d69d6,
0x250cbc4d80022c4a598487000e1e4017d5b40a48a127834f64b1c197b42fa0c3dc7baadc511598f87c8fa8788f80012207f8f81b12d0b115e9c63e0006208b9a007990e26e3e47c00020c421f52b20004f09f1f6e1e4017d,
0x142215c5a7075aec5d73b04e00001a181426049d6839300eb81b3b03eeec43ca6e23096d278a38e60001402922849c19aef51c1b1771d50c4c400031045c1e5c5bad75cec1d8a7151c9b84e8aa49ea380008310921cac915,
0x250cbd978000680ccc09c202412cbf8363ee1e43d4731308bd13a2a0d8181b11ac6c2d79afc730009103fb108e68641d839426864004894b65a10ca182d48640038b75aeb9d83b14e29b85525b49e28d2d80045ca3917879,
0x3e60c0e78340666040a00074ae99d3ab94dc508a045d5651722e8000f2e7114a2e1ca1b0d027000096cf91f50f096c002440fe96d380797381b1149a01ca96c002f78f80140310c6427310cc7365e7c83c4873eb1cc00115,
0x8e4d3638c708de8fdacb584b2fec4989b8e60981391324cd5cb1b5633065c25b5e4b6e91380143ea21517a274541b03005e6c4d85af9e13c4738208140009103fc5e0288bc429f306073cea0340280003645d44e68042814,
0xf47c13693d27c001aa9ec3d8001c61ef52d1503787d0f48962b93e8ad15537c0c5504a8c32645500003c87811021d4bc873eacc22d38c9302643db02460148a72d514ea205945967f160672a87180022f8660c6155a334e,
0xfa1e912a428ae25a2b26f8aa9080032c17c2fc9f0790f021cf84873eacc22d099138cfd57203306ea0743a933aeadecbac7b4a01ee0a27baadcfa80022e4a9402ae8b3161570006780b4beb3f0007bd363a474ee99d2a25,
0xbeadc4e8a314897d2f8008b619032aa87190a9c60002264999614100114dd1c5270e7b0fa89e13f146282a80da908f78790f0a5d39b304e45345e09956e274518a4652af12f9415500012107910e7c19fa42000a5a2a06f,
0x8ea4e8002b71864e95e25515c4e80009e13e97cf7b8c52d1503787d0f48962bc568aa9bc480965504a812aaa2fa49e2b80030c991540005ff2724049c0002f85fabe7180003c87811021d39b301782fd4bb8c4528a03694d,
0x1660b0000700d8195a8070000015560e3304604720350627fd051c20f221c34864452190003a228324cfa800136e88a0b873d915d9613e17c2fc3c87810e9b59829d1382849d2298b6190329f58ae00034c2a0b24e8510b3,
0x6609cd4b8bc29aadc4e9121485f5339141480019626d17c2fd9829d1382849d29d0000b41b97d0440022b82269adfdc0b4e706e11c29f51062044232f90e8581606492644c933a3688592152470e09a8ffa46100e718ca6f,
0x5fecb09f0be17e1e43c29c45c7c0360590ca08970ad43448a42097d1d6394c00430166294e00013c27dc62ff3dea5a4e06f0b21e9162ff0001e43c22e90e1664c2ff5fe0003486d8541651607a3e0088f787853a2784fb8c,
0x38c1fd8e02922849d6d06c0ca689802e10a2029af052080119a01841348a5b10e56c2895af85e3c01440002369adfdc0c9369ce0dc2027226499d1a4770ad11fb0704d4ae5232330d818977233000e88a09f570e7b1fd8a4,
0x5de9685f2b715e2c598a7118c1e83fac04e87c94c8ac900509232990002784fab7298cc453ac053c1f43d34044a258311f2695200a6000452a79b10c819ad854c35f11a760f902253c0011622e0f4610003553da7b8be95f,
0x6bc9c0c50620bc601afb616c48a51422a12a9c0001cf3c00c8c000044e8944018a000e1c289840d8164329a25c2b51af1172fab681491424f069ecc197b5061ee3dd902a643c8784527d872822086104c51800167d80014c,
0x4667d81391324ce8cb22703da7b8e307f0621b0329a4344029af11f34089460b5a6ba395ae2296b63a4ee1a60606d8efafe0963a4000620bc8acf01e5104d7db0b6245412d239ca63247c8f80030858c36065330d40d104b,
0x6fee05a738370891dc2b441b89a95ca467384e036065056918001c64629bc9c0a2140a524c9380006106e06c1b80007486d855075ef3a30b257d58c1c7bf24cbea2c3db06df082922849c3d0807c4bbe1422f3d016e49800,
0x6421b0329cc84f098cac238488a43c87a44a188d99ac2049b9388aa32a00127a5a13a654001ed3dc7183f86c0caa3c3105e3666b115811014d78710827eed7c1e03b6c2654c13620848a8e21db09aa3c001d87eefdc0034d,
0x43e4853fa698db1529c17f00501629c6b30024980500c3ec864046acab147c0332b0043486d3623851606548c4088b9d53aeba8198140009692c25c1524080005e09e8accd8e248c001d1b576b0a3c0040380291947984,
0x7ae694cc1a47ac125a60f97128b0361ea2b4f54ab1587a8d11a2c683ff1a4181bc2f0064e08005e4bd8ad15a0003f887abe7f40000d818346a94000770e88b5a60001062044221645a0c83b9ff1f20007d10b56cad800001,
0x2f668c75a2a3f68a025834078225809e9204001182290e4428001ff0e87f4189750346882484c6991a0003d808e12031bd734a660d23d6092d307cb893d4569ea9582acf51a23458d07fe348303785e00cc69000f6023848,
0x92bbd872410c0c380003708e122349a43821243f8801f2e24ff8302f07900d8432f63e4002a52f00c234083204690d104b0343acbaa294540c64d8f210a378bda4122849c1b8605de77c1b800092131a638940042a4d8f2,
0x7f4c3a150f90a014c279a43401ac23b5a314689ae8186b85e1ad8303bcd74001980d611ce9997060060bc0f90003e4b199808e12d529972f0d780d0302ea73c18834078d7db0b624528a83c87d0ee1d03a88542a8a08a127,
0x1fe441ae0422f6078da0212ea0ec1ab49688dc5b81565e4bd90d0d22ac000ac156444558003d42a4f55a4af25ecdc4ad8d26e0881a48002fe0747117545a0ec391fa6b80001302722649a35b572c8d5a352b62e80247e90e,
0xfc211782f63864183b06a6340c9b41c405916a2b0ec18d041a891120c001751c6048ff4833ce8ac2e87344a8504548300121831c8536b20cad4822b05951248300045894abe692000bf8121c45d51683b0e47e8fd000,
0x3847302583b0725d4bc0e31c284c38875455220003d884afa0238487aeb70e11d93b4f5824b4c3f52207f9102acb08fd83c2ea80071ac2001091f4c237d4b09f5ac200120e4403c2ea80071c880007ecc6c0a81d02e06c88,
0x22a4a0143495852217c9d93ae12c1d9751c67f838875454be400049098d30fd2e9214f60211d80760e4ba9fe2f004838a2a096b70da0190426acad1582cabe57c8004000ec1a9fb3b01c81ea2d2f01cc448e1410f6000163,
0x344d79af9d8082378fe0810e67f9178382ec395138624c44019c942280a919c8007f6ff0e642784c7e9b14246c308dafa4f4a4d78541a24a2124108004548a44287d6847e8000fb218ad9ec0002e6014030fb218dbcba02a,
0x15ec1743840a17c8005f200c020fa216ffe40bfe7b0e1cbd1162520a57018608e12c8b92a042ce5152290e81d4428de450d09d909a766ed1daa795222819c8006c41c5b0b3909213174b4c3fc8bc220400d87ad9c800,
0x1506892884949e0013c8713d6124262e92c47f8b1000344680068e52ee89c208de3d6001150741bc8a0208492ee68006a7900011d4880500c3ec8636f7b05d0151152500a161349584000b9ae00063e885828053204bd291,
0x45412ce69d90a6588001cc3ae14cf58002ea7f87180d0005cd488030083e885bff6a212c3486170f204bd02930c589fdb5339874e1384584c61c7024f4541d03aa2842a124209a02ee034b10006c5091b0c236be93d2935e,
0x4fa9e0588b10009a52e89e686288003a86beefc19ba96bcf00bb3ab782eb0dc9bb4f05c86a964374e300b0a22eea242188a4165c8000730ec8b561000672b08b100500c3ec863d82e80a88a928050d26441eb07603438875,
0x5a83fc8825c13cd0d603f57e86a5610a22e4d09078f411410d1304f46076c4b1244f86a4003f1094fc93d277106259d622f75617832ba93aa6a513ba805a39d071a900014c24ac22e4835078841e810d181db12c2889227c,
0x79cb4ddabcb666f35e60b100017cea82d2ee3dd2c09e7f43015146029318557a7a19820d524600009692c1184b00008a9287f42c40036077c11c242e034a0a08a1272f40407f10f040661db39f76ee81dc3347721c43a8b1,
0x34c0016a1d71fe441afb616c48a8fd07510021434861684678ea82005a0d0199872ee0bc0e2133243d8fd00022a4a15ba160003f887b42163181148f71345dcd1a160451f9c9bb278c7563eb94766f1de43cf72aed1e4bca,
0x86109701e00c098c000530da6602586133c898100e735039c004276bf099af42432f08c29a30112898272614c62b05ba874c6001d039f33065c25b5e3f4124262e96988a9178720d8670cf01f0405dcd30220c25d9130e5,
0x58c9693135e13c65d5b84e0a43006622654821d2d0000921316134c4c68a825ae033045093853144cd08508b16e0cd058433b64908f2783b6001079d80862dc003620e21c9b0b2345a3fc883424c639d181d81120891320b,
0x7250992d4604522883a07510a8a231bc58c42c4d48004541342584a5c0695612282280cd933226842245124423c3d1048a20011811504b5c06601984f3ab180000740ea215143428c718231460000d8838872848d8611b5f,
0x24c5d0b2418000e820cbda73f061ee39e7baa46494190000147d90c558f60ba02a04c0a0e11d961412438ac28b4e399bc598b0c28003596b0d74b102404a44892b9e559204d4a162f43f88780334c76d6a1d71fe44213c7f,
0x24a0a08a1279025e87f0030406620d3b67b3065dbb347701c5dca032e4330001a41fe01004998834f660cc18522b80120252244941411424e5e985a5c6683f88787313c1c55f38c8b4a7e2c0cc8b2ae13b8a74b800013113,
0x507081c83b69212cbc1750220496f19e3345fc34b5e084d7d863610fad8902a2a0eac30003608b6ef8238486146952e049584d306611324cad8cc41a7b30655c0710e48f8d28008b4e399bc598b0ae0002915c009012912,
0x5ef64368613386791d8201cc684d08004607603d079044821ec80004e44c932b62c858e0c19832e3f48704b6bc0600d3fa2f05d41803139e0e9afb616c48a83b8740ea8558fade000014032ac7b0c84ba4183980a88a928,
0x7fed45c3c816a65e81202952212d150770e81d5142060921151e1d30fa1a51eb0d000d88393613425cd488041f4ffda884b6a673213a4f84c6840002404a44892bfd902859fe17a006660cb84b6bcd7ceb849098b0916b0d,
0x238aec978000e81d5142c40925d4d101a05a001fdb0c5bc68584b0d2e60901291224aff640a167f85e8cc0fe21e12d1507445012570a3c1fe1f51e8610d2754cf02d4b03d4bb89e4ac2a084b3e57e5259f0000060107d10b,
0x646000ebc274b50992d00004c09c8992656c5920c0091fa439fd12f326688cb84c0a6429529a32f03c8184683460000c0eb2f11a0181930008d59002d4541342584a348b0914053258cdc852a5326224181fb4164609792b,
0x52a44fc84b0e21d5151a30005cc1202522449640a162f43f887b2346a98d858734501291507554027850276616001c62b75403015000009213029b4c450b088522a11212d322e04c600038b231fe4412d049098d3161263,
0x2f05d4181cf3a60d034a5b4e096c0044a7a0f45e93d33526959f1a300a3ed563d8830c10ba02a22a0a0fc8710eac259022a09a12c251da3b28a08f0534ba978852441522e044a86152000d1b0b0060107d10b70f204bd024,
0x70f205a997a0480a6439cc0f81e213c2649e8a8428973de8181a0453a874c360694788a43eb87000a4570024224495fe828902ff0bd198006a440002604e44c931412b2ad8b216332c5d0cc0091fa4382384b7f465c0c01a,
0xfe11ce60390767d0e10004b6b5d48847096e1cb982404a44892bfd902859fe17a32e3f887b5e6601f03c3d96bed85b122a10a25cf7833044619029f02ee3ddfe8003ae13073a303b01f4173d97b2000018041f442dffb51,
0x1042241e0341343c8f497b602268003053300d02595143674cb515e5fa4d09a9b8268000d1197092568299e05d06b41a0165e8ba0000473486602495a3d4194319c60ca001fdbfd00aab1d13d86425d04dad68300a1979c2,
0x5a43421e0003665ccd98001f442d958eb0000981391324c5055b09b8307b8048fd21c0c5fd3458790f61f2f25ec34832ae8030068759780604d0ad09a0968a842882450125209b3936141149b30006902484c0a68a0f0229,
0x2eed9c071af35e0013aac64f0278532b757a32e0e000838f7e0dbe156cf895b000152709aa9ed1d66cc028061f6431d14182e826c8a9280507b9a4b450770f21e98e87c0d5792f61a434d0d2f42d435a33ad08cd19232ad1,
0x90e1e0f78df8a24b95f93d13ce315bc961803000029665a2fa2838c2371445026d18b144001d23a015e0d8002ee7c06f8df0003acfcc4a0e21d4fc3a8838eb1d5ba94541582684b0948a1b5b6a35e7a4f203a01c00020b68,
0x35e12d150770e81d5142060ae110229d435e000d78580ae8a8e90770e81d42204042a6bc001d0450dac3a36a4546bc2b1af0001c838a060881164b04b3a67502c92e00074a0d8590b415cda9d36ce135b422d6d4dae4b000,
0xe21d51504000000c020fa216ffe40c9242c5e88b1290480a5ff18622e4a95b45201cfedfe2d81806bc2384808015ce904407061cbb0e01ba80a290003a0b08203423a41f03c05d44c100003835b0bcd7a95c5b00006012e,
0x37c5989620d66ee3972118256ae4740002fec21620310e8744e722a0b21541a03c0e48be06209110824001753fc068789996103b82cb063a80c9840000af03cea1753fc0c8bf9fc1dc5fc002c406303cbfc1082704a07800,
0x4887fd1b00008e12c2031f4123a0461753fc0689587210ee20d59ac1dc131168e80008a914074256001620310e88a84622f0b2168f508c000240441ff7100c0f51e50aa2300004981e5d4ff01a358138ad3882ae21c460e8,
0x3ca230000720e2c7c3688c2ea7f80d0877106acd622d0981b40004d0b6c51169ab0620f0f006d0005d4ff01a1dc6acd58005b866c8a12763ed9d778710ea8da2d848570b091b0000808d82b05b6d6bb9b53683d479436830,
0x2b4598b29be37c0002031f2febaa0792c2ea068d615a2cc6f0df0d11a20011b06d8b61216112c570eaa053a9816ea20698d81c1b40006d2568a02b04d0b61d03992c5dc14c8508911883cffa0b4880cc1a1ab0da00018032,
0x258221772270c0264000e80da160248571a316c241b15b8c7c38875570264399b10006f97512c0e61d84c8751bcb118a0320825d4bd81a0365e0d883a0a05f9180f8362001178993fe7f41909900045093b1f5de1c5772b8,
0x24ec7c0d2ef0ea635dfbc07826e4de0d42d26f58b01b0605e18b000080c7d6e09935c8bd1507210e0c5139750c0068d60990001dc189753a80681803235c5e1080ed35c00018a15078118c69e30300c0bc0310001d039a2f,
0x8501649600008e1216e19b584d308a31f6ce4b0388ee0ac16c4620f7500cdd4a0b75622dd62815002d84ea531dc0001836b6d4da0e885933a8bc770ee0008b43d87c4568502a8303a60c00005809215c4cbbe08eb70ce914,
0x6c41c98fb615b80683a1ad0b274ce883277a00117899110131138600c26011835f6bc664d68ef35a0011684c1320c42d1753580680d0000ac1342585b584d316e19b1184b18fb670e28a107b6b066da905b68116220e89e5,
0xa6eb07332a512a205b360000619028ff2201c60e3424062290091850e9f8540a64cd0700011424ecd038a64116228852410a64280002604e44c93402747061dd964803128048fd21cef2003fa77a6c4b1b161dc4b095840,
0x2ee8a1893a9242ead453ac242000c32051fe4400f3422ee2281120103c00195b300f81e1169ef0445dcf80ef1de001db39f76ee81dc355772b09a641c22849c853346c0ef838a034c8ea019972116229d4976040c55d59b4,
0xc06744b00033c668cf8551d88b11600012e25913ba574ce9d3626f13c9bc0005609a12c2505b6c066db38ef5840788a253242c754536b6d4da0f50594aa67482b600008b51587b51400038a034c8ea01988b1145d80b0e6,
0x33a05c799760445dc819861fe4407b3422060008a0336789550188b1ee1cc3b07d30ac799e903150a2081800656cc1d007c0f0e7cf7ba40447c03e87a4de8148a0334c82582384864c955940bb12c000f0a2c1ea8bd138f3,
0x40481e0284380c77d4680005ea0c1e1df2f217c300ed208ca93128d16ca340019d4aa05cbb02206678c5db260fa81d7322e0bea0d30252154b9800124520a0c542830003b07b2e65cc0005d8b55202ec000710ea10117847,
0x580fd5fa0005cca343c87d0f4805160220665dcf08f80c089d1600081309c19a8d84c8be1208712108d0120a4a4a0d468003c67842186040ea0d2ba521762a93040900109c19b5f84c5d9af42481205ccd4238103d52928d,
0x81cb18c291084a001fab3c7ea00187ae66c41c9163615cc001150777eacf204a292ec1a40b99e5ccb98000790fa991fa800452184ef8432ee81c0e02f0785e57300033a05cbb0335ccc3d9e07d61e000392e65cc001f9bf4,
0x4a49805526200109daf83c84cd7a1219a846b1931252260181419df0445dc0e1092f2afc7b22e29452559a62000a804f0a04eca800011424ecd1fa3f25cd095f404733a9540b976066fd605072848fa6058bb846faa06beb,
0x32007508000510a408f290000281c62b74ac5905c256000674f301703a3d82a976626678110352ee6400e31300011db0a62140e315b96417095d2925616429c2aa9281829c000b814cafd5e8cd170001311e33c2a0c30257,
0xe622101a64402e201a3155d63cdc4000140e315b96453e2e22c2788b2c4c0010384a619028ff2201cc3b20605ea803eb1308e3d5b10a71ea001152290d26787aa5642078d0220c0843d40003c520ed5da3b376484076979,
0x69880d89ba8752eadd62786649d4530a84caaf4a23550001011533012e4840019b1deb088181e0b445090a53206001f88490ae2587ab9f740a80388750808be2d8478b4e209dc588b29e13ba751509dc0029f5424ec9d800,
0x4de7c0430006aaa81d039f42866cce0470d28a11522912ad54002141cc1cc4a3303e01e0111ef42800101a05066990bb0e61cc001140481de8b5452c20f81ec2aa1433c0b80f97742800090c5b08e1222d10373ee81aaac2,
0x40a1642a9647dc1fa060b84a2a492b8b2524000cd8ef0901304a9144ac6182c81d33a0740025312a6752a90512a0002c85a33c78483c274a509a11c2412a001981f00f0088f79f00003bd168721de000388866607bdd2022,
0xb2168ce1e11de130f0800812619028ff0fc8b50304c3c6785418604a495d300aa154002048553386787781f0985dcf18438120014522b0981e83dc0981200213b5f84cd7a1219933508d2925120f090000a0228959c62b7,
0x6ce0892a8476c30904b11400066d2999d4aa4152a8003386780f8f02ee8bc1104310e241050220001543498412221d008223c4181132270981d04b0960001642d19c3d4d9db43670001cc3e9f03e00000e8476c2a4a120aa,
0x22669af8003f21c43a9f80760e4ba8123ce1022d847090ae1610490aeba9178f65d40002b04b09416cf39b50b279c0045277a5cc12025224495cf2b19028596c17a1fc43db02776aad88432a0740e7cf0b6b6d47c102914,
0x8a6ee9ef11400a0187d90c808ab1ec4188065d20082a22a4a014400692e8a252ea642be42384b0808143b07d40cd78e7adb07e5e00899e0b21543499f452610763ba0000e5af9786c2045b119e4521a5af000072d7cbc35e,
0x13c2995babd196c1c001763a506c2c8570ba74da604508489d768791c081e0d8000880e0bb0dd4041f03f20122e4a9a1176000cad980df0f07bc1c03683637c0022a2427e43ba060881164b1f90001f03bc870ee0021e41d,
0x74cea05983a00075b34080f78002b65ae11c8b8eb6681008b80083af795b2b6000b5ce642784c93d15082450125709a222e4a80982134017c8b80039b075ef2d856c37c971f909106d839f80eaea18f3a9756eb13ab32,
0x56c768220453fe80041844000c1c8b84c5aec102397639909e1324f4544843ba0608a74cea0690d88a51e07d49e0016c0477bc5da0e8450988a89087740c1300012e6601e03e1ef40ce904b8ea4de89c300613588c02604c,
0x13c2995babd19632c000560b60ea1842f4c2ea5d5bac4ea9e0530a84ca2a00022885d0b534a654c22c1308003c87a41d03a00093dfe3fb1d6cd1ef44a0e21d4240470887e1d43a9756eb13ab324f0278532b757a32d27800,
0x94735fe3fb1d6111a63ff0001156c04d096128e6a533a01586fc2d860d309742f85ca28fc3a8150a28001c05b0b60003fc7f63ad9a44a0e21d42684b0947e1613a8150768229ff196eb1d5ba9478910298450009d599278,
0x3b273424b21584ae02500009a129612030760e4ba8123ce734ed25d642479c704d00012c238402240001211224a5e90b02400100558c032e7011588000083e885bff6a2f61c6c9242cff8bd1162520a527a8a56cb5c2684b,
0x706b64ad2d9000e899b44a0e21d48904d08116c2404a7cac84090490ae7481da030fa8101e9783cc0442a99e090001612030765d4e90120b2168da8120007e15c03b072b08ba97809215c089e63a48bc2a8f67cabb9f2800,
0x1080fc920132f03840ca12114a1d043a7146e91d32ba74a894d4063638761a09331460010b0bc57c2e45d27d4f820c5e00036a7b44d88f0fe7f89126b4e2294478000e41c516a3001a38840889244899938620d86d4da800,
0x2247d0ba800380b656c80009611d15085104201140493ae0ec1c80d3e61d4f98003b27364a853642974ed2d909223d619ed1367b83f9224d69c452a5d000d31610bc13ab0c880a3076478baa8b1c6491002c3000834fd98d,
0x800ac52ead909611cba9f36c4d85afa123da26da29ee87a5441dc3e69075d7b2f22b4dc4248d22b6781b822006a0040011201a0edce9d73d6124ec2c207a848bc0e1424000e635f6be001909cc6bc0ec1c87d0f45d5090e3,
0x48a91723246c8e91f24248b766ef0c61fc32881106214336f10d221b7986b111bd43688adee1bc466f90e1be8146fd0e623b807050ea2443b892ee8038081f8435ffc180485ccba0fb218dbc151152500a1a4848]

set_option maxRecDepth 2000000 in
private theorem checked204 : checkColumn 8 59186376 204 11 11 2047 63 991 95 leftAuts rightAuts specs 0x14000000000006083300061f140970e7f000c7511003c87e0014644309f1f77000000000020000001490000080137003dbc211d6db3300000000000000ce00000000059000000000020100000000020000000014a868506ff000ee747ef7fff000effdffffffe00037f9fffffff0000424decdc24fff04040e007cb000fffffffffff000fffffffffff0000010380d00000008002000000000ffffffff001000ddfeeefb79f000000000001022000008000070a13600000000000e0060000110000061a680000010008100680116c51aff9260000000600008800004000428e600007ee00062ce600007e00000008000007f6000e84c200007f4fe0e87779e7980180000243102000000000000800010453b030a01fce4f77bc70e01fc5fcffffffffe00ff95bffffffe00e4ff7bc70e15ffc0ed73c31e95ff 0x3fc0000000000000000000000000000000000000000000000000000000000000000000000000052000000d4800000352000000c48000000520000001480000031200000000000000000000000000000000000000001480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000312000000c4800000312000000c4800000312000000d480000000019644a44800000000000000000000000000000000000000000000000000000000000b9644a44800000312000000d4800000352000000d480000005200000014800000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000035200000000000000352000000d4800000352000000d480000035200000000000000352000000d4800000312000000d4800000352000000d480191291200000000001912b520000001480000031200000000000000312000000c480000000000000000000000312000000d4800000352000000c48000000520000001480000000000000000000000312000000c480000031200000000000000312000000c4800000312dde44a4480000000000000000000000000000000c48000000520000000000000005200000000000000352000000c4800000352000000c4800000312000000d4800000352 c204 = true := by decide +kernel

theorem glue204 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (204 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 204 11 11 2047 63 991 95 leftAuts rightAuts specs 0x14000000000006083300061f140970e7f000c7511003c87e0014644309f1f77000000000020000001490000080137003dbc211d6db3300000000000000ce00000000059000000000020100000000020000000014a868506ff000ee747ef7fff000effdffffffe00037f9fffffff0000424decdc24fff04040e007cb000fffffffffff000fffffffffff0000010380d00000008002000000000ffffffff001000ddfeeefb79f000000000001022000008000070a13600000000000e0060000110000061a680000010008100680116c51aff9260000000600008800004000428e600007ee00062ce600007e00000008000007f6000e84c200007f4fe0e87779e7980180000243102000000000000800010453b030a01fce4f77bc70e01fc5fcffffffffe00ff95bffffffe00e4ff7bc70e15ffc0ed73c31e95ff 0x3fc0000000000000000000000000000000000000000000000000000000000000000000000000052000000d4800000352000000c48000000520000001480000031200000000000000000000000000000000000000001480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000312000000c4800000312000000c4800000312000000d480000000019644a44800000000000000000000000000000000000000000000000000000000000b9644a44800000312000000d4800000352000000d480000005200000014800000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000035200000000000000352000000d4800000352000000d480000035200000000000000352000000d4800000312000000d4800000352000000d480191291200000000001912b520000001480000031200000000000000312000000c480000000000000000000000312000000d4800000352000000c48000000520000001480000000000000000000000312000000c480000031200000000000000312000000c4800000312dde44a4480000000000000000000000000000000c48000000520000000000000005200000000000000352000000c4800000352000000c4800000312000000d4800000352 c204 autL_ok autG_ok specs_ok checked204 r hm hw

private def c212 : List Nat := [
0x57f6c46c54a749e07607737036e37106c1e60a03873f63310911b83eb6c500007807c3702b76c16c500049d4a54a30766c400069c56669b56769a3684566c224d08d4583491f00384a749e4d24c92326c30003e83691f06c200006906749e6c1,
0x3223210816c900002c1b23e608108232a6c80002872946c40376c700002a02d2873210300813226c600002b03032232308508f09837e08f00002802969956328729469856402c02d1b203769728c3e60810823e70da6c333208c08e34903857e,
0x3316ce00069c56669b56769a3686c245608d13a24d4580ee17f3f46cd0006c902e02f1b36c86ca02b29628303503603a2896cb3e732a0d80823e66cc0000850810833e63253361400983f63e80e46cb0003223210816ca0006c66c828702b030,
0x2832a6cd00000b57d6cc02802969956329428769856402c02d1b25960376976c73e628d0810825983e75971756c56cd33208c08e34903803d57e57f6ce6cf3686c207813a30737506c6ce0000550592b06cf0004f938c07906a4fd3870a013a,
0x6c300011a11d2ef6d40003763871ed6d300024e1434d04cd2336d200033208c08e6c56cf3686d00783073090766d100049d2af0676d00004a34f936e0780791e63710a03f66cc2b02b514328d6001b85ff3eb5fe6c500007105b3096cc00002f,
0x6d62b42b00676d70006d54c84ce22911f2351172e96d60002332394cc6d50004c84ce2e811f2290001186d46d400006a06c57336e2b457224b6d42284cc2392293602280002332283602280006c313a3f43f56d306a36e24b6d44d04cd233,
0x28b69a3686c260045608d24d4580ee6d46d94a36d06d90000796d73714a42283176d263e6a86c363d6a76a64656d922924b6d80913f46d36d90006d52b05ff5fe6d85a75a62bf22d4646d31ed63b63a39739816f6d900036e1e63ed3eb0eb6d8,
0x5660360985673e80e43f609f6da1d94d548b4890536ce0004da37b3790526da00002902b6ca6c300003002e2872280003e71751b40d80da3e60825fb6cd6c902969956328729469856402d5fd0375a56972985fc0386d169c56603503669b567,
0x24e45658430730907658300021a2194ce58400000d2b206a06c2c10152986d403845658558458330721a2194ce5850004d04cd2336d900002c2286da0006ce6d90851320810833e61b22286c328728302f1b302803e03a2982966ca32533603c,
0x6d94c900b13a2f422d37506a06c31c6db0005852336d54cb03128f01449e4c92315850004c84ce11f23111d23535c49e03401428f0314d34cc12958500000c00a00f28f2940376d958528d03b58369c69b69a45611811d2294cb233583000332,
0x8d3490320383096d70006cf6c208d3490320386d16d100069c56669b56769a6c245608d24d3490320386dc00d00e2946d70366d70002b55856db4c84ce11f11d23535c2e90341221293604d30316dc0002336d52394cb0360312e911d28f11f,
0x4a400e6d229422903611724b4cc36e6d812106a0914653f46d312100000c00f6d911811d2294cb2336dc00000d4a403503429400f2b56d12336d54cb03111d28f35b01411f4c95830004c84ce11f11d35c6d10005836d76d100d2b505b07b6c2,
0xb5a503503631728b6005ff5fe6d824b5a76285a62bf22d2ee11f6dd6df0e845b62a62939a6e13976e014b16f1ed4206df0000bb0c41853c06e100039739816f6e00003f64642556df00063f5716ce6de0003f43f56d36dd0004ce6d111d034,
0x6c500003203734929829414000f2b558300005b6c208d3490320383326cc08c36e6dc00000a00f2b229406a03736e33208c12100069c56669b56769a6c245608d24d3494580320380ee5836dc1212336db4cb2b42b02b511d06c00e6d26d9294,
0x825983e75971750da6c54f93680595675845664566dc33208e24e34935503811b3566c50000330374a129400f6dc0000780796d73716df6dc58333208c08e0a03493f60386c500c12100d6d228d4561b84591104ce4cb2336c50002b56c500d,
0x31400b00c63829863703803d6e306c0752b12b501407a4a66e400036d3686350596342b53943950570c83936e300002d02f2876e20000296c302d6c86d70001301733e66df0001321753e71210006c928769956302d1b25966985643e6697081,
0x6e600025a25035b35c23325a0003f63770e406c3e83750916e50004d505348b2b503600e2966c50006c92876c55631b259649d4a35643e60760670810825983e75976d000d6396e403234929808d08e1363e836d3861f007509e3726e40006c4,
0x933f66e51d84d54890506ea0000810826cd6e90003e60d83e70850836e76e70002fc4d905c0824d56e80006c505c6ce28300d4a40352fc0506e66e700003a03e28f4a463f57100d00e6ce6ce0003346e50923e83790e405237b25a467466230,
0x506e66e504a0933256e600003a03e3363252890960980366ce37b32905009f03c4ee6ce00000d00e2836de03a2856de0003694d709803633628903a00d2836ce0004a30780796e76ce04a2834a400d6e700000a00f28529603a035324325,
0x6704a3146ea00003a03e3363250983e837b0e409f3f66de0006ea6e76de6ce48905c0604ee03a03e3362890960364f16e70003246c50920933793250670353114ee0003f66e51d86c50000780796c505c0626ce3246e63690923f66e51d86ce,
0x2fb6ec0004d537437304e6ed00007c06906130b2fb37403604e3730960981353292850436ec0000760623746eb00009209337936932505206704a3136ce0004890610626de3246ea3f60e41d83e83770980673752fb04e6ea000092093379325,
0x6da6d76e26e41b30286c86ca69c56669b56769a6e93e60d83e70850836e74a06ea6eb6ec03a6de28f33607c06906100a0960982b74a13e81350361f537d34732940b0a31b90e34046e70002833246ec6ce3f60e43e80986ed1d837737506704e,
0x2ac2ab05200b2ad6ea0006e46ea0726ec2ab2fe00b1362ad3770526ce0006ea4a34fc1336ea00003a3360983e86de1d96e44d54893740500522ab2ad00b6de0006de3793690526de0000600784896e40000306c36c300000312f1725651216df,
0x32531d0354ee0003694d50926c56ec0006e80506e66e50920931363e83793250e405204e04a03537b2a825a00a0141352ae3366ed3896a805c1336a72bf6a613e3290431bc4701144b92f421e6e80002ff6e80356e80006ea6ec4a02fe018050,
0x3e66da2870d80d91b33e70850836de2833246ce6ea6ec4ee0790506e66e86e56eb09209313637b3e83793250e404e04a0352a825a00a0141352ae3366ed6a805c6a76a64704f249813e4f20000431bc47011421f4b94700004896c505c0934ee,
0x6005c07506c1b43694703ea3710e00e10763e909009232c3300324853090102946ec39750a3980c70ad1484164f200019719a39a6ec0004b24b32304ee0000940a033203233027e09d00b0113344842ae03b05f30347000032102a1b11216df,
0x366ce0003242832e00182e00003f66e809a38c3ed1d76ea0003f03251c26e80000931363252c504a03500c4a232847021a21445725612b34d34c2e011f2e00004b84d02204700004f20285632875641736df3670d61b148232d0830843683ef,
0x5005a31f6ce3242830182e06e63f66e809a13834748a0352e00000931363253822c504a03500c3284a213d0522c16ed4c46de21a21425034d2de11f6e600025622c4cd6ed0004c434c2146de0006ea2e02e000003d03a32528509a00a3474a1,
0x6225a03403a32528533609a00a0984a12b73e80361350e43473293f61331b909f2963eb3861d705a38e36c04e0506e51573973980c76c500039339a3990bc6e500032431231303604a32509a0933473f60950e43e825a0004a02fe1334fc05b,
0x4d548905005b05a6cb6cb0002e00550596c54d548905005a6cb32428331225a0360522b438100c00a2850436ed3e83290e413d3f62961330186e66c500009513732809a13d3252c104a6ed6de4c52536ed00003403a48a2856cb00a2c56cb000,
0x13334709637f4061e425a0004a029605513d3123290432e00003f60e43e809509813734733609a32538237f6e804a04e0644f532049a3132b404300b13d25a2564cd23621634f25a0004c44c523725a0000350363106ed00003a3360983e81d9,
0x2146ee00047021621a2334576de00031131d0556e60002fc2fa0552e00002853361356cb00009613d37f2b404e6c50006c56cb32428325a1d906105e3e831f0950926ea25a0004d548905005b05a6ed25a0920931363e83822c51f500a2852e0,
0x5204e2962ba6f039a3991a06de0001573983970c76f00000966de05204e3891336ef2524cb4ce2336de0006ee6ef25635b6ef0002c32be00c6d96de6ef6036026015ff6e515e39b39e3940bd6de0006ee25625812635a5000436ef00035934c,
0x6e553218a6de0002e06e605b05a0506de0550626e56ea0c80c20af39539d3985290bc04e5a01475a12c33c81366de00039b39e3940bd6ea0001332524cb4ce23325200031a6de3f66ea0e40953e86de00009209313632504a6de32832938e133,
0x32538204a6f15ff6016026036ee6ef32904348b00c6d91181263576f10000966c56ef37f05206a2be6ef0006ea30b19b04318c32952909609c0ab3c96f100005c6de03532509a0931383f60e41d83e838b09509813707538c3ed4a60551bb6ec,
0x936f105b05a6de05c06a30d25a00038e36f06c0520503170556ea6e50c80c23986de00048905c38e38306c0553166f10003242835fe6cb59f6de4d548905b05a0506ed6f109509813734709a38237f6c504e06a2c16c50003e80e43f6093136,
0x25135a6ef0000940a033433209e0323306de00036b0943e936a1d36f100037005536d09409036b32c0610313724fa4a131214203b2806c500032102a1b11216df3e66da2870d80d91b33e708508325a6e46c503403a32533609a0983e80e43f6,
0x6ef32c0903e90e01d33f036c0a06de33203203333027e01114028003f28f00a1394a82940456ef0000316ef03b28001127e03d0323320a03f033a0e109c3ed6ef0006de3713f03720e03e909233003228100c01049f4ee21a2192f14c8113230,
0x32c05906206103b6c537228005c1372b62b90104f20003e90e01d33f00a033203233027e09e01138628007603f4fc6f30001d50750683f036d0946f20006de3f01d50e06f13713e90610550623723140920323306de00005b05a6c50786f105c,
0x983756de00004704d27e32f00b1362a928b00a6f30000e00e63ea3fc09832337b04709f32f6ef0006c34f21306da2876e94f20004f225a0285632875640050061736df0d61b132d0830843ef1b46ef49d6de5996f26f16f359b09409059a371,
0x6007808f04703b30306537c6de6ef0006ef3e959b59a6f332f6de09205032330303b6ef00003903c3096f300027e32f00b1362b96de0006de25a06008f6f33e937c1dd25a0006ef3e96f332330909203932f25a0000780506ef3e96f3323092,
0x3903d03c28132328000c09509813732b3fc09a3ed3281d41bb38d2b638f1e201e17b0594932b707508f0003e90e01d30e63ea3fc09a0983231b93ee1d436c38e38305204e05a0530506ea6e50c80c239825a0004834824d406c05225a5996ef,
0x5b6f404704d03b27e32f00b0920931362b83ea3720e10506ea31e04e4ee31521921a4752186e50c80c23986f500032328009509209813732f3fc03903d28130032b00b00c05009a2b72c36ea3ed32806c1d41bb4ed6e514319e4a86f40006de,
0x25a59b59a6f56f76f832309509232f03d32b09a3ed1d438d38f0766f700004704d32f0920933ea1d537205205105431e6f800005a05b6f604704d32f09209337205205031e6f700032309232f03903d28130000b00c0520502c36f600008f05a,
0x7a0582fc6fd00009509232f03d32b09a3ed1d438d38f0766fc00007805b0726fa04704d3206fb00032328009213732f2b703900c2816fa00008f05a07805b0726ea6f56396386376356343950c80ab0d23934181d46f90002b82b700c6f5000,
0x510522c36f900005405936e6f70005996f76fc3e90e01d30e63ea3fc09a09832304704d1b93ee1d438307805b0723206fc00059b59a6f96fb6fc32304704d27e32f00b0932813ea0371d56fd6fe36b06005e3206fc00005205131e6fe000054,
0x28132300b04727e7000000556f86fb7000006ff03903828132300b00c0956f94d96ff00032f0920933233ea04d1d56fe36b2fe0606ff0000620763806f80006f832309509232f03904828132b00b00c09a40d1d46f76f930007705a38d6f7000,
0x48c15e48c00003903804828132328000c09509209813728b32b3fc09a32840d0411d432e1436ff6f705a05038c0556ea6e519e6ff00038f38d0551e26fa2b607517b4936f70004d930005505a6fa38d0756ff0006f77006ff0546fd4d9037095,
0xb0920931362813233ea03704d1d50e00e128b37200a7012b92bd63605504e6353804f86347025e905c4a013332b3285ea5eb42d1aa1ab39c6ff00038e2c013d70200005032031e4ee21a48c31a21846d4751107010000552196ea4752186e5,
0x9209813732f3fc03904828132b00c09a28b32840d0411d432e6f71437030000477036de06470300005905805b70204f70332309509838870200004704d27e32f00b1362bd28b00a7030004d92e009503732328104700b27e7020006ff27e32f,
0x3832f0933ea1d537236b06006105e31f6fc0001b602902b6d73220d60851320810833fe1b36ef6fc6ff3e90e00e63ea3fc09a09832632303704728127e00b6ff0007007026ff7030780726fb05531f03928100b00c2c56ff000703323280095,
0x1362813ea0371d52943450963fc6d705b07807231f0550612b738213d6d700049d6d71e213337e4a30616d700009509209832f3fc03928100b00c6d705b0780722c56ef00049d4fc1e206137e6d70001321751213220d65633ef564082095331,
0x70025234004328b7017010004bc4bb23370000031a31f06a05c37f6ef00049d08f27e32f00b0920931362813313ea0371d534537209605204e2bd4eb00a03b04328b08f0000390383230954fc0556f831408f08f0006ef33103827e32f00b093,
0x6cf06205c2fd31c05004e6ea6e519b0c83987010006f66f46f60004d90503872c31e26fb00027e32f00b0920931362813313ea3720370e00e10502943450966ef0557012b76f513d06238270100070103b3401332525844b323325646d701000,
0x70028b2530413411c24050ee45e25835621a3604c811e08f0005981305972b56cf1433716fb0000920933726f60006c83220d60d70850813fe6d708f05a05b70103903828132328000b00c0950920981373403fc6fb0556fa6f628b041294010,
0x2812f100032f03903828128033100c1370950916d734003128b4a149f03d4ee4a821a01e4c82304cc1131142e82f111117646045f45d0f02f10000a10a43326fb3e60d63ef0da3ff0e23ed09b13e3ea3712940552b708f03d5013410416d7000,
0x753716d70006d70560752b76d70006d73404fc03105507628b4a14fe03d06c6fb4a837e01e05c2b66d70000a10a43326fb3e60d63ef0da3ff0e23ed61109b13e3712940556132b66126d700005a05b2f10926f633107807203827e32000b033,
0x3323ec0d65630e01d33ef56408236d3ea36a09b05c36c6d70006fc7016995636985646972f149d6d732f0930a11114a33711330a10000550766de1110000560776de0a100003903828128033100c1370950916d705905836e4fc0a13324f909b,
0x3712f14f94a10850980313406fc0000556fc3e63e90d60e03f009b36c3ed1d46fc0000815981306fb36d5972b40184ee5846fc00033208508109834033e3e63e91b70d73fc70100009b14336e05c2b51306df3e936a1d32f1000132175121322,
0x850813fe3453e90ea09a3ea6fc0000390382803316d728100c1115645636c83220d70850810983fe3e93fc0e61110006fc1330820a23e63e90e01d33ea36a11105c36c09b09a3321110004a13842b708509a01434528f0411110007016fc4d9,
0x14034509a13d36d4f806c4ee2bc5847030006f408159813008d59770336d4f905570300007837209e1403452b213d06c4f87030003e63e90d60d70e03f009e3fe3450da09a3ef6f40004a149f4ee21a4c82304cc1131143646fa0006c83220d7,
0x6d700005a05b11127e32f00b7031321751216d73223ec0d60d70375630330e01d33ef29456413308201936d28f3ea36a05c09e36c3fe0e63fc09733c03b28033113f7030002810372946fc5630335646fa00a7031330823e63e90e01d33ea09e,
0x6f40001330824a33e63e90550760d60d70e036a3ea11136d0853fe3860e609f3fc32f0980383311110004ee05c21936c4ce09a1153224606996976981110001321751216d73ec0d60370391d33ef29427e36d13308201900b06c4a336a2bd062,
0x7043e63e90d60d70e01d33ef3ea36a0da05c3fe36c09e09b32f3320396f40005981305972b100a2b56f73716d001401628027e03870400070203927e32f1406f70002813321437020000850814fc6f83e63e90550d60e036a3863f005c09b36c,
0x56307556437136e09b70500070556405204e5636c83226fc0d70851320810373fe3e92813181dd00c04137c4e74a125a0607050006d71116f470536d4f90557050000850814fc6f83e63e90550d60e03863ea09b36c3ed1d470500007506c6f4,
0x4a34fc1331110000380a13310600913736f40000787030520500a127e32f30300b1360922a933100a03b04328b25a0000390383090a10003693676f609132f37503903805f3097030000a170349d7050590584a331d1330374fc0853224f9332,
0x3833228033108c08e1370916d02af37536e0650710a125a0000787033696f608259813009132f5972a64dc0390380a100a03133228007608c01b13737136e28128b1436cc03d4a86f400008513208148307506c25a1110676eb6de6f46de000,
0x32f00b09f13f3322ae03707605f31a25a0005640525633226fc13203748328107800b0a127e6fc0006de3224de56307506c5646f46d708225a1751213ef0d66d70003677030606d700008259813070459725a27e32f1360936d037125a000039,
0x6de0004de07506c07836925a08259813008d59732f2a60390380a100a33228007608c01b37136e6f76cc2b56de0003e63e93670e005c3ea25a0390380a133228007605f09f09b36e37536c0a213a1dd2a83ff00b0150e228d4091b825a00027e,
0x6c56470436706036925a7040000825981305972a66fc7046f432f03903833228033108c13a0143756d02af36e0650710a170400008d36907a37111109e6f40001751213ef0d66fc0006fc6de0851320814833e63e90780d73693fe0980e63fc,
0x27e3496f42b50161406d03716de0003696f327e34900b08d13f2813672ae03705c05f07631a7040000390a13320760a03716f30007054826d76de7040851320811114833e63e90676eb0e038637c4e73ea09f0606f332f7050003224de563075,
0x25a6d00590140182b128f06c0314a125a0004f937107525a00027e34908e7040670766d005913601638507506c2b52b100a6d70004f911107509e3717040004824de07506c7040780603671302a600a6de0390383322800a00143716d06de000,
0x31c13d33c03b28f17670752e14718839e3940ad1953ce70600016939e3940ad0c03ce50718870700006c4ee5846d703903833228128000c6fb01870600027e34900b08d2813720370331406fa2b200a6d700049d6d70390383322812800a000c,
0x1693a66fb00070752e14718839e3940ad1953ce70700005570636d09470803903833228128000b00c6fb1372c537207270600027e34900b1366f62816f507203307631e7080000787062b400c00a2810370390332943496d708d08e6f606a36f,
0x315013f009c0e13ed6d700059813059725a05b05a7064f93710780940a03320370390332943496d76fa08d09e06c06a00a34731c13d33c03b28f6fb39e7081887091950ad3ce7060003d73d90d070900050719518f3c03b20cc70800014715e,
0x3723f00e00e13e93ed0906f613713e09c2942b608f03d34150103108f00027e34900b6f62813e90370e03ea0a009e3861124b24b325b21e45a11200021921a46036411211200036d6f50946f637233013703828025a0000393323143180a003d,
0x8f4f937106005c0940a036e3e93321d303703903329431d31a13c05b05f6fa00a13d4e825a06c2bc0256fb28039e39403b1963176fa00031c03b28f6fb39e3940bf1953b839d0c725a00005505906106225a05c1120390383322812800a000c,
0x7807c0723684f90556ea7066de0390333207050004a20762b400a1472915290310af0b04fa3123c118961113d3a42946126136de00000b00c2c57060007050830843226fc6995636985646976de7063e60d63ef6fa05a6f249d6fa0006f1,
0xb25a6d52332390364cb2f429423112701e2e65856db08f00033d37603413a4a62ae6e014550250318950200009109437637508c57f57e57d6f217625a23322d2392f408f0004c84ce23125a00024e25c4562e52e61162e50003ed3f00f06f2,
0x37557f66757e66657d6645856f125a1763ed1e66db6f018a2942e500023323922d2f46f100050a52914558500039a3df3930c06db00024e26245a24e00036c1e63ed3eb40b1760eb0e925a25f4584611152e500008f50208c0a02e56f26d9176,
0x5ff3764ea59960103128b6026d56034c835c23270a0000a009433d03456c31756b03163e6d563d4c82232e208f07136e24b2e81396dd1b70ec46d11200037613a63b4a62ae63a6e008f00007b06708f3f66632e508c3765020912e50002e5091,
0x1760a470b3eb1b833c0362946f054852c0a90a539870b00059b5fe09159a5ff3754ea5996011dc03128b6026d56036d146870b00070a33d03456c1b831756b03163e6d563d4c808f22323207146846f36e24b6d32e813970a00059b5fe09159a,
0x5856d318954152b1486d30000910943754ea3f657f6a858b03157e6a758c6d557d6a658d4c82304cc46d08c3766dd23258f58e47720d20b2102d147700036e1e622b3ed1764ce12a11f35c46d1b846d00056d1123f670a08c36e1e60713ed40b,
0x7103436e31703163e6d563d4c82326d96d358f5851895033931450ae39758f00013a63b4a663a39716f2d10bf1920ad42158f0003933d80c62d10001b86d313a63b1394a663a29439716f5411ed6e539618a1865296d30005415370ad541000,
0x13c5a62945a52e500017602547736c2c113c70b0001e63ed5a713c5a62945a547700005b3682a736906c08d2a634900a63f6680390382e537170b47758f08c0a036e3f61e607140b3eb0a41b833c0362946f054852c0a90a539858f00050233d,
0x2946d303707633d29150003b6d300058d2100c70c61563d858c00039e3970c221000039339a1560bb39758d0002b52b200a58e0002b400c00a2b270b5844562e536c13c2942c10376d96d411a11d17f4644664cb1226d30001e64770eb3eb5a7,
0x33d6a20346d32b42b00766a14a76a001845b58417945645824d45b00000a13d2915010316d300036c58c2b000c00a6d308d34903903833d6d929103403158b49e4a707658b00014202550158413c45624b11d2294cb23358b0003723e813c0ee,
0x45611d4ce4cb23345b00023603703329431c13d33c03b28f17670745b00033d6d929103b50049e2360254ce4cb23323600058e58b1e645b3ed3eb1760eb5843e845845624d58b0005a76115a66125a561429461501e13c61637208d349039038,
0x58c2b000c00a6d92a645b02570b4a72324c84c921a24d45670b00045b4c84ce12a45b00021a2334564cb11d45b00045b3682a736906707606c08d2a634903903850250200005536d58b06c06a2b436c00c00a45b08d3490390386d949e025584,
0x1b81b73f470a2a645b6d900b00c2ba2b06a15876a05885894761126e020d20b20845458800018519150311200000a63f2b063e63d63b63a3971565031865335470ae70a00061170b70b0002b42a749e00c0256d945b58b00058e13c294613612,
0x13c13d33c0344a417670770700058e2e513c58c2942b003503703600c31733d6d903b11245b50058b3970252324c84c921a23312712d3662df5bf1625be3965bd58700008d34903903833d6a258603458b06c58e31770b36e1e64773eb17658a,
0x1953ce70700033d6d929103103b58b06c58e2a645b1760254774a72324c84c921a23312712d4562df36624b11d5bf45d5be62a5bd62939939a1626e13977070005883e83696d858706c06a2b400c00a70733d58b29103b58800003703329431c,
0x63d4c908f70923200b6d97090006e119739a6fb0004c82232e22e824b7080002334cc12d1164582df0ee22d6dd63b63a39739618e0ca42870900000c00a70703703903329434913c13d08d09e2b233c06c06a03431c4a46fb39e708188709189,
0x4c84ce46a23011c4cc4581147070006116287072b42b506c13c29461303503703661231733d56c56b7082334cc12d1164580ee6fb39722d57d14016234939657e57f22d0002992df22d39618e0ca42822d0003692a608d63f3496dd63e13a,
0x4f936d05522d0005024f937158856d22d36e6d81e606a3e83ed3eb08d17634903903833d58b0341b83173f66a80311b73f458700c00a6d92a645b5870007095874c870725558700023321a4cc45812d5870002a66a76a67072337094cc12d709,
0x36c1e63ed17625a2334cb2312f100c00a6d92a645b5870002f12b02a60160144c912712d2f22f100037136e0a01431e63f66d93eb0e924e5880002f105536c1e63ed3eb1760eb5843e845645824d2f10003712f136e4776d917645b2f1000368,
0x3714c84c947723321a12736e4562df62824b11d5bf45d5be62a5bd6296e558b0001383713720760670911374a701e6e02940354ec18550816f1563954ec0002b059a59928d28b01e0362942f100058708e08c34903903822d58b06c58e588067,
0x70500070558f58759b5fe6f634903903858b3684f90552f100c00a4a26de29107639e39403149e0bd0bf0ad4fa3ca14209437258f0002b42b54a10760364a229401e2f100058b06c58e4ec2f100c00a6d928d2a645b6001760255ff4a7076232,
0x3518b58729431d3971dc1571e61851514165850004a67051f04c82304cc23a46d45808c1136dd45e0ec6dd00003403531431d0715870002af28b5ff60058b0001380182b505831d0354a61f03e87054c82304cc21b23a4586de00026025f4d1,
0x6dd0000bd0c054e6dd00012712b12d2f42f40002af1123971562d13930c726900038757557639739618e0ca3b12650002af1120183977054a64c81f02304cc23a4584d125b2652695347050005fe0943f658b1380181356de2b53876c25856dd,
0x2e11ed6e045e00013a3da3c81680ae39a6de0003e85000ee4cd4c94ca1162de22f4651ed58b6dd0c70cb39a54e1684cd0006dd3d839a0c66dd0000bd0ad53358b0002302324cc4cd11616f4651ed6dd39a3ce18a4cd0006dd3d80cc0d00b742a,
0x653e85870a470533c7050003971856e152952e39c0ac06550346d00047736e31d08c13c33d26956d06556c6fb56b3977082f44cd45e58b6dd0c70ce0cb39a54e5330b80b142a45e0005b01b85af6de4c92302234cc4591164582df0ee11a465,
0x6d805808c31d33d50003556c4a656b4712604d321b23b4651ed58b6dd0c70cb39a54e1682600004c87082321394713f41ed4710000a433c0344a613a6de0581e60713ed37608c50200031d6fb6de18e0ca3b16de0002af5870184a65880001f0,
0x36834906c0382b13180144a66e04ec1122f10002b52f106c2b13186e018511215113839550816f2f10004f93714a311170406c1763492b13165ab0385716a80315726a75746a658526557f5ac57e5ae57d45e2b546d70558856d5023e83690ee,
0x2943114a563801e6376e36e300058f49d70400c00a2b106c3684f922d0590764a50370390332943494fa13d08d6f60936f23e81f27040002f103903334929908d7046d013601622d2b56c20597040002606d00760674a53140342f10596f407a,
0x3fe4f20006fa1b11216df3e66c80810825986995633e75976985640dc0da69770458f49d6e307522d6fa00005a07936858f00049d0750680773684f92af0590576396e300c4a50370390332943494fa13d0931366f22981766e30004a1036033,
0x27e03d32533a0316c800005a0790732ab00b64b0112ad0770704822ac07c6fa29434731908a08b64a3ea3926491f664764639939b14d53b52a0aa6ff00004003628f49f00a6fa0004f202c02d1b25966ff6fa1b30286e96c80d71b1322085083,
0x5640520530505632ad3823922c432b0925840610494b25004b425c7040003e93340eb6c86e337036d0676e30000536e36e300005205004e2c57060112ad28004203c31525a58421445845712b6e300000a28f03b04028029434701113d08a,
0x4a404414e0006550641db65441d65214e39b41f1ad0e942341339c3ea0a90cc0a03d814e0001de5843842b74b208b17825532846235104611a4b46e30006e308909034004004229434728001008b01127e70437036b0760670612b8372137704,
0x6f549e37213714e00056405056370614e00a6c828f33404004208929434728032b13d01139238227e2c40920620610495845004b44b225c14e0002c349f01128004233628f0903e93346510eb65603c6e331563c63b63a14e3842b708b016328,
0x6fa3286e300036d0536fa38434708b6e30007040903400402940102ad07605237070400070405337036d0677040007043700500527062ad7040000760672ad36d70605070400070448263005b62f62e14e37005536d08909036b340062061042,
0x69833a6974575841162472a92ae45c00a0141ba4bd4bd00014e5fa5f97046e308909034004029434701008b2ad2f15640530505633822ab39232b06205d13603431a28d0496e300037036b0622f10003e93340346e31de3704fd56405308a563,
0x400443171160004bd3e933445c07606725a36a23305c36c08a08b3ea1ba32533a69903103369833628f6971394572945840363044bd00037108a34704004431745c0000890903ea38937f34007625a05c0400422332fd29434769903101008b,
0x8909032b34004404231c14e00045c37106a08a36e4bd00006c4bd56405305005256370406725a23321445758411534b29434701008a08b2a93826f005c6e534b00004004430d34b35021f34b00011634708a3ea38932b0903e93341ba704000,
0x56405305056314e0400446fa33628f32548200a58449f2c34b204600b25b2554b435f12a14e00034708a08b38205c14e31c31933403c14e0004bd56405305056370406a14e3342600446fa3254a46c808a2c338c1406c800031c31a03c260000,
0x400443363180900463863830a008b33a34b0002943110102b92bd0146f02ae39a3935f91955fa2806c80006ff6e307834b6c814e6fa04033628f0903e91de36a05c36c08a1393722c113a14e00029434708a36b05c31c04233628f1396fa000,
0x6134b6ff2943476e301008a08b6c42b82ad5f90595fa38409034004228001113727e4ff04934b00004004433609036d3855640a05633256ff00029434701008b2b82ad6390590576e66383846376356343933953940c86e300007506c05c6c8,
0x5634650003ed0ec1e640636e0502c32be00c00a2812ba1c063c63b63a14e1d36e56ea15e6f400041d42041f0b614e0000890903893fc1e36e300007907549d6ff0001b402c02e2280050061301733380833ef1b50d60db14e49d1114e3076067,
0x63c1e363b63a41f1861925034710004936e070539a3930bb45e0000c22100c13940bd3e57050003ed1e636c0502c32be6ea6e515e5880000890906f233608b04149f33a00c0452814710006e33e933403f28001127e1b803d6f408a371325564,
0x45e0760673863830a008b32533a0310333185880003882bb2c238f13945e00049d48205b07863062f62e4650554713e933403f28001127e6211b803d58808a08b5a73ea5013254ff4e45a60e004c04156306228133656400c13a2c362061f45e,
0x6dd07606758b3ed1e636c0500536ea6e50c80c23986dd00008a08b2483ea32533a0f069903103369830469721945d58b00046508a3253715635646dd0006f23ed0a01e636e0500522bf2ba0106f028139a51b3991a20c90c03d94650004e305c,
0x4a170900005905547108b6f20940a038536d07606205130f70604c2815850004fa3840410903364710006ff47106c4ee6dd0890906e36f237f06107606758b04528158839d3983950bb58b00015014852a58800033403f28001127e03d588078,
0x58b00027e3491405850001b502a02d02f6e20050061301733380833ef0dc58b4835853705645637093340890906f232533608b5a70450415a62814fa01005b2c270900003f28001127e2c403d05005132549d0a008a04e4fe38f2bb04605800a,
0x62f62e70b33e14328d17a24e4d04b421a4760001b71b858619170770b0002a76305f905b62f5fa58e2b462e00c00a2812911750413ef3ec0d658503828058b0a033d1b71b858619170770a00041d41f18e5860001971853bf7070004f84f7142,
0x24e4d04d223312745735b24966b64f12045a66a64e2ef24d64d6903ee64c68f5aa43c5a958a00070b18918a7073d63970b158900029734914058a0006d54c84ce2304574cc11420b0000dc0da1e640b20d00017501b3ef3ec2a61760d663028f,
0x2806cc33e01458e14328d64e00065034958508e58e33d6cc03b64f0000382806cc58e47628100c14333d65670b5ce5cd5cc2a60142b065565465270739716f0b13d96500005fa0360355f93174a42a600a58a03858933e14328d65017a014016,
0x2876995631b25fd0376985645fc69737108908a36e57969306a5a65786925a857769164e0dc1e66d820d4013ed3ee0a06510d608d33d34903d31765058964e0003ef3ec1760d60eb65166958a64f28f31764e58558e05b07130464e00003803d,
0xc70cb3d63960b11dc41f6920006923174a404103b5853100326cc69200004503d28127e00b69200003a03e6cd34031708309806c06a38e69300008a3714fd56405005303504556332a13209628138900b00c06c2c36500000811305fb6e932a,
0xa157905c21821a57858e57700628f22901422900069956369856469736e05c6cc36a58e1dd69e69d45a0e91be40969100033465669333828708300500617332a3e956365156436e05c06a36a6556546526921b16ed0350713171b7707397398,
0x6f92c30a14ee21a4c821323034f4cc11422900056356436e05c6cc36a49f1dd4ee3fe2490d76914a814333e65670b65565465270739716f0b13d940100003d33e09f14369169100034031709803d4f733e4ee09f1432496914d90500536f938c,
0x1b58e2a614363028d62f01662e2ba1dc4091bb5866e118541369100028100c40140100034028f01401b13a28d7004f72236914ee4c811569100027e58500b28100558e05b07148558a00013208328100b00c27f0382802290414014d9050053,
0x4140117500501b3ef58e2a61760d60db0eb63062f62e70b33e0a009f14328d0162ba1dc4091bb5866e118541340100028140100c0a04a833e65665565465270739716f3d83d90d040100003d33e0a009f20d3ef1760d60db0eb691041401005,
0x1673c018639654d1dc66900058a07122900c14328b4a44a601864f00028d4a72a901422900058a00c1434a858a00028d6d926269117600658e17a45a46011d58a0004a401617a6d445a69100022932a56356436e05c36a58a0382806cc691317,
0x6556546527073976903d63cf18d6900000ca0b139641f1dc6900000c70cb3d63960b11dc41f69100033e28d58a2620716912ae01826200000b00c29766900003858933e0a009f20d64f1320053ef2a61764a414328d66970715164f000397156,
0x4a84a44a602534f0002aa2a868f00a35000010f12c35034f25d12c0004ca4cc23068f0000984f70522a963f63e63d63b63a3973963980cb64f00069956369856469736e57905c57836a57764f66969033e09f3491326d92622620006561b7,
0x5005356338c32a09f08333e38e09834004103b49f49e58b3500004011b15fa0360355f931726232a4d913208305005335033e09f4f538703864f34f14335000003b34f35000b00c2a86f96e01971451913bf3500006d964f12c387350140350,
0x373e96513501b30286cd6934d913208333e0500533fe09f0d70dc4f538c03857905c06a57857764f5fa0360355f958a34f1436d922921664f00028100b00c1436f958e0a10065886302bc39839d62f1450c462e41264f00035006c06a36e564,
0x11107907864e65064f3714fd56405005303504556332a13208328100b00c27f2c303d04e3890982291760d60d90db2ba3ea3fe0f41be3ee4090eb3501357002472504b346623064f0003ed3f01be2290003343e91b23500000896921b269f,
0x25a48523321a45769200005b07b2ae2a901b58a00003704504632b02856303228756466900500613036b29833833a06005c06201108308b3722ae34909205536c64e00007907506f6ff2c00286e96cd0836f838d08a09632b38a04513e4a5650,
0x13f3e958929726200008b5a76285a66922811b15fa0365f950107b4a52ae2a96d900a13a6d53404c812a4ce1760062871b269345d62a1bb62939a15a1685436920001182484566930001321753ef1760d66c458a50103604129101b0192c1076,
0x46446400049d4a50762610001731b22872df00049f2ac14217c0002ae2a91426a749f6a668f24a26145645811a17c46417f2df2de23046400007b2ae2a901400a13a28d6d53404c812a4ce1760063f03ed6f22871bb3ef1b24060810f44056f6,
0x46400032b0286995636985646972df26107837269246413217558a3ef1760d611a4010365012624640004854820764010005f95845fa4564b445711d2334ce11a00017c0762ae2a901b2620002816d91b15fa0365f926250109917c3400766a8,
0x1a319d1a143564d0000531f76f63ff40908b25d0000d91731b23f06e82834803341be6cb05c0623096ec3971a319d1a143512c0006f80a13144fe4e306705c2c038d13e6920004640352811321756cd32a3ef2df2614016991760d669811a697,
0x6cd32b13208303503e27f25d12c0591206e83ea1be1c264d6e80000d91b23f06e81be64d6e800039739c39e0c51200000626f936b24e0006f831464c0000780696f831425d00069212c3ea3fe1be1c264d39739c0c539e07b25d0a133412c000,
0x35f0992553ff70c0004820a13042870410050066d525a66a00003503d4820a13040672870413140050066d525a66b00066927e03664d00007807a06949d07631431804166903d32b4a85016e008b1911971853c13943950d212c0001b30286e9,
0x1971854cf3a752a59a0b859b52e3e91de70c0001321753ef1760db1f370c49e01b28f3b86fb4cf59b59a3b80003973980ce0c71483b852d1663b80001911971853a44cf00006725a2332394574ca1152314cf6e070c1911971853a470c000340,
0x9113a4a66e014550850316f0bb39d3b80003ea36b05c3b86d54c870d70c34009809909133a3e90ea25514513a52a6c118d3a43a70bb3a400028f4bf1762553ef3fe0dc2550003973980c70cb1483a739952a0b70b85ac3c35ad0983da70d000,
0x2a60673b84bf14570e17528b1510145034a64ec70e00052d3ef15917620b70e00059903c3a41305fb08d2875fd5fc2a72a60673b83404bf1451911974cf5083953a25a60cb0b95a73df3a40003973986e00cb4a63963da01b6f116a25a4bf000,
0xdc0da6f20383fe08b4a64ec08333c4570001321753ef17625a2332394574ca35a11523124711e35f6fb4570003a76d528b4c80184ce11f12a35c4bf00013217501b3ef17628f1971853a752a52d0b73a70000811305fb08d2875fd0385fc2a7,
0x4bf3973986e00c70cb4a63965ac5ad70e36b70d05c70e00013008c6db05c2af2b101470e0001971851914cf11250839505c5a66f60cb3a25a73df0b94bf00066a1b10363a470e36b05c70d4bf2ac4576d528b68f4c825a23523017600645f287,
0x52a05c5ac0b939a5ad3df3da0b70963e44ec0001305fb2875fd5fc2b458e06716f2b039515666a00007606224e2b41303a400049d06707631431803d1910414a839516f45700005907b66b32b69956369856469737245749d4fe31806731403c,
0x2614fe1434ec00064e46400b00c6e82df12c64d5ab70e1203a466a4ec45711e06705549f48203611e00011e3b80c739d3950bb11e00039339a0bb3b800005c5a636b37f3825a70500996ea0a60c50c23c211e0003986e00c70cb14858858e396,
0x56405056332a08338038d05c66a00066a2a91485043c105c0d20b93b266a00000a01b66a36f51a13a0833406cd04149f66a00005c2b40061730112983e96211de6203ed61f1e63de3ef08366a00007807a06106937c1306e928758e2b3037076,
0x12c0003980ce0c70cb39666a0811305fb6e932a2872df6995fd0376985fc69758e6e04a570a06770e1562b028d00a2a94945f903b5fa2822815854764760003943bf0ab70e00066a45705c37c36a05066a00038336c0504570000670552ac66a,
0x1306e932a2b32df28770a03747600036a0516ea3960bd0ca5103d619d18d19e31070f0002ac2a70050061301730112983e92aa0516e802803248212c1b10366ed00c00a03829158b5890830a033d4640004d50382f73000356e800049f482036,
0x66a0000c50c20a639d3c10d27140000670552ac46471112c0286cd13208371205c2a73800060112982aa6e805071300038e09834019719851a71200000c00a2a971100056405056338032a08371000006246446400047607606246405570f081,
0x5645fc58e70a0670767143940bb15639d2b016f00a49428d11247600070a2b370a00071366a07606246436a63056405162f5636ea62e32a0c50c20a608339a52c3bf3c120d1e91d40bf0d24243e00d07130007146ea3940bb0bd0bf39d0c766a,
0x3973980c711220b58a4010366d568f4c825a23522b23017645d45f1e645f00000b64d16f1480380a166b4a652c3c11b103601b1e616a20b20b0002613146d000b64d16f03d03c0144a61120001204767130811305fb6e932a2872df5635fd037,
0xec2a93fc13a3b50002a70050061730112982aa7106e802803249d4826f10364c84ce12a2356d94cc58812239839d3600bb7073600000811305fb6e932a2872df6995635fd0376985645fc69770a2a606736c45f1455030bb39c3a10ad45f000,
0x25520b00008309834019751a5040a920b00039d15a0c40bb2a900b64d2aa6211dc62061f70a0983404051bb70a00032a6fb3d849314370a0006cd7120837120003973980ce0c70cb3b551a4570836cd2df49d3e90501de36f5043ed3ef1480dc,
0x1320836f838d08a32b0350452814fe13e65000065011e08908a4ec47605907b71145f20b06770a05c36c38305320b00036a37c05370a0002ac36005c3b57122df49d4823e905303603536c36f1de3ed70a20b32a6fb3ef3a73400da6d513a4c8,
0xd900b0922983ea1be1c240945f0002df49d4ec5f95fa11e13208328138e00c09149f34004145f00032a69956369856469736f09134004149f00c2811753ef1760d611a11e00048203603550132b17c5633725644ec0000796ff2c00286e96cd,
0x3b50000286cd13208338d38e09834004103a3240374762ac71248528d0350150182aa29805003830071200000b00c2992aa0a10380500353007120005f90555fa45728100b00c2c347600008964e45f1b30286cd32b13208303522928138e176,
0x1305fb6e932a2872df49d5635fd0375645fc2a75f90555fa36c11e71200045f7122df3e93600554576ea6e50c819e39d49f16e15e2c17120002ac48212c03600a02528f6096086073b508338e4f817c36000032a56356436c1de1db3ef3fc0dc,
0x71500016652d42e1860d13da66a00066b28d4bf58e7130c70b43d266b0005046db18671300000c66b28b4bf58e58814828750452a18d66b00039d3950c00bc3da58e00000528711214850452a18d66b00039d3951660c00bc3e4112000712081,
0x5435390b871a00018a19718d41d7190003004bf6ec4bf00059b13759a71659971800032b30008918f3e95391db4bf00036c08909213764e71603a48203532b4bf58e7170c70b43d27170005046db0a871700028d28b00c71600039c39d39a0c7,
0x59f28f0256d54c82553b50001305fb2a72875fc5fd4bf00013208108309838d34004171771a1b302803a71b3fe1f73ff14228b0151372993240a14bf03571a0001731b233428313771b0002df4823381b10350377183e91de1db4bf719504185,
0x2ac2aa01571a0004e217c03747671a00071205904f2ac36f71571a6cd32a2df49d4820364bf3b536c08909109213764e34066b3493b50006363b508909109263564e3496347181753a73ef1de1f366a3b50003e93b51de5a113a3ef5a01750da,
0x4c82553b50003b507b0623600811306e932a2a72872b32df5635f90550375645fa36c11e36000045f71a0552ac2a70050061730112983e93602aa0280516e836000036c45737d5646ea6e556319e32a13208338e09934071a03a324037476716,
0x2aa2996920503722f771803832445f0002df49d4ec4823ea07b04f03603571537232b71a3e90910926357186341321753a73493ef66a1f345f0001de1db0ea11e0833ef3b517571a0003fe3ff1f711e0003ef0dc3fc5a113a5a059f28f0256d5,
0x1f328f5536090d10d36083db60771200013208309611e3400ea3e96f61377164cf58e4763930c00bc3da66b00018d0c73d24760005640530505636ea6e532a19e0834f86920006360552ac45f0286cd32b13208309603503e34028104100b00c,
0x964f834004166b0000592ac4821b103603532b33a66b7127175a113a0915a03e959f0ea28f1763ef3b51e37170003407173e933c6fb0e91b77195393930b518941f7170006f61377164cf58e4763930c00bc3da7170001753a701b1663ef176,
0x3933b80c00bc3da6920002df49d3ea69237236b0627157174ec5f95fa66b32a69969869711a00b00c64d49f2c362104162034061f0913e90e971c2c149e01003828771700013a28f17616852e54e18671c0002811753ef1760d611a11a000083,
0x5fb6e932a2df49d4bf2876995f90595fd6985fa5fc6972b411a00c69200045f7170286cd32b13208309603503e28134064c00b00c04171669271d3724d61376920000530502c371d0002c12ac64513e05964433e3a42c36437150506416f6640,
0x4fa0c608b5046500003134fb08c08e3496f20d664f57019256f56e56c56b6d02b007239939b18d0af1474116500003953933940c864f0003ef6f26f20001371422b064e0000670554bf36000064f20b06c06d06a65036008a08b64e692081130,
0x6f236f0d608d09134934003871304119718d4fa64e49e28007618a58e4a741114871700005907b3084fb1b108c08e6f236f3490db09171334019718d18a58e41e39f0a920b00007a65007649d4bf2b407205a00c00a6ea291147041505508,
0x42b71e0001451971913a23c13950b971e0002612af6396386376356343951483a20b40b93c145f0000911353726d00736501455055070c47170003983960b61861923a265000065020b71708b08c4fa4fb03604107648234049d05a09137220b,
0xab0d10b03954230be72000019718d18a41141e1860a93da3950be71f00052f3c10d151900049d4bf2b45f958400c5fa4b44b245812a2374ce71700005907a07b1f306b3134fb2a608e34971734045f71e3986500735190c70ce0cb3df0b90d2,
0x18639b7141476502b05a013559f28f6500001f271707625a3134fb45f23708e0724583495841153084617210910903ee5aa1e75a96ea5191860ab3df3de3950be71700034071f7203c152c0f11e76ea0d20d10b042572100018518639b3da,
0x5fa28f03828004164e4fa6500003134fb45f08e34965034072250572358e7243db3c40d06500000d20b93944110ac7240007141913947230001861853da58e0d20a90b939441e0ac7220005a109137205a0733086505055070b739f3a2189650,
0x71e0003403870414a116939b58258158057e57d2aa05638939e08909f0cb0ca0bd3d97170000811305fb6e932a4f92df2876995635fd0376985645fc69736036d08920b5a65a75a86f21760d60db71e7176500760704bf2b43726f65f900a349,
0x2df33403e6ce31748305a6ce0000414a116939b7271b218e52a72800033433803a72700072572639b1462aa05639e3171a17260000a614739671d1467260000414a114739b1462aa5f95fa28103733433803a7250000a80ab39b20b00032b229,
0x7260551114d94a005205017672571e08972600014605105f6e84d90672ac2a702501129872600039b2ab14614600007405105f6e86e80000690640651114d94a031f70605217600671e08972652e7170987286ce52a3e90b81df52f6ce0001b2,
0x550622ac2ab2a701172600017671e52e08972872800005105f7174d90670553812ac1427170003400987177061df4a100a28f2910060372857290000460362811df00005105f4d94da4d50670550382ac2a70060112987170000414a100c147,
0x1765a83383ed0375aa5a97287170364a166900a29172900028127f00b7170006211860386204f761f0631dd54c3df1203fe0be0cc0d70dc3d64220b17280000670552a712c00600a28f6ce00032a1320836ce7290417264a17173207284a0067,
0x1854a100c00a72b72c30f0372815fa5f972a2ac00601129872c0000670634f94a00830063382a60375f92815fa72c00062103218662028161f5fa5f972a0064a00674645a01db5a154272b0002a62a706372a0003406ce36e4f94a05a6083098,
0x72962162061f72d0670551de6ce4643ed59f1bb5a04055a14640004f950608333818d18e3bf3de0be72d0007290670552a72ac0060112987290004f95060830b833803718d7173bf5fa0ac5f93a17290001321754f93ef1de72b00072959f041,
0x36e56356472a00008a08b32b4fd02807766b66b00007405105f36b4d908a0282df4644640000670690550622ac2a70110061732aa2980740516e836b02808a4646e80001320054f90670550622a772900007406505f36b0893e91dc72b72c52a,
0xb00c64d7066604a162106606562065e04137161f3400890983e91dc72852a72d72d00008a08b0963400414a100c4a203704533a4640007296e84f94a000646470631f1df4a100a72a5f95fa28104503266b72672a00048372a03505d66b726,
0x4ec2ad48300c0364a14ec00013217500572b6cd3ec49d28712c08959b03700c4ec59a0735992aa28d0154ec0001114f91320834a01760064643ed65d72d4d971e0500897061df4a24a103700a28572772d0000285632df33856403736e4a2661,
0x690551f317608959b6350375642ac59a63401b59928f7282aa06672d52a50572a18d1665a739a5a672d00000b01528d7280003726f609113734928d72d72d00052a50518d1663c139d0b972a00018514866a39d72d00072a72d0670690552ac,
0x6603203837108908a3e936e06b31758933e7161430184a672600007b0710541114f94a036e4d907c05b08317608a0284833383f03712df0360370770731e03e92ac31f7180384f76e800013217500572b7296cd32a4f93ef3ec2df287563067,
0x6f20dc0da0a03fe72e00008a08b5a733a32b5a61b20370380287153ea4ff49d7183e96511dc1de0ea11e08333c65665565465272c52e54e1866ce0000b80d13d072c0001114a007c05b0530064832ad4d91b103603500b00c0282ab2992df287,
0x3a5a67273507165a81b21dc1de1794095aa1bb5a940509873214839d3981550a53d63de0a773300052a52e52f0b87320000285630322df56472f3e91dc1de3ed7300833380384f70983404051bb7310004fb72e73000008971837272f0003ef,
0x3603500b00c2ab29906662162061f6ce73132a32b08308973430005304f71073349d38d0371b35a67273345a849259959a59c7353e959e1dc59d4095aa5a93bf1481453987100000d91d73ed73500003803c33473400005304f49d38d3181b3,
0x73173100062061f7311ec71352a14818639d54d0cf0c43d139809106b36f71300018d18e7135471e77130003724a609134071f71306b6e018519152a3c13950b97310000622f10762b305a2a77330006364ec72d6e87260670690552ac4832ad,
0x6db71f72d00014872d1125ac5ad72d0002612a907306b6086e536f60709271f6ce0006693492a909206b36f7130002ae00b64d62103871373172d52a18d18e39952c1e773100014818639d3950bb1893963af06b0b70cf36f3d109172d0006f6,
0x18d50452c1e77260002614a701b72a28f1861857130731f620b39b3fe39d0aa0d10903db7310006f63727220917130003496f609236f0573080363206690732616ce00005930803603573101b72a28f6097135ab18672d2a96ce06b6086f6607,
0x7203fc0921bb3ee45f00072d6ce03803d73100c2436f63720913400417224a850550816773100072618614839d3950bb39868424336f09209158e2430001e70573081893af0b70cf41d3d153b0906830f440968268168044143f24324300052a,
0x70c72d6e539a3931ec0c00bc1894223db0cf6ce00018d18a47641e3d23af0cc72d00003604130834028f05a1391352b66ce00007a0614fa38203604130834028f05a1352af73100073107a1f206136b45f72605a0731f63083fe036090320340,
0x4a109206b36f73100003504571731303d45f0001321750056cd32a4f93ef2df2875631760d60db03756436d0893ea7333134fb59945f08b5a75a67316ce6f637271534909134070c58e4763931920c03da70c0006ce4fa0591f33083ff090340,
0x7360006f54a103604128001401828f14500007a07c1114ec0000370460322873386690060832b82983491366e80004a231300c73172614839539d5700bb56f39856e56c56b6f506b36f09209158e24300028733858809039534019104158e398,
0x38632b0597354832ad71103614373158814828952a18d0b93c173700039539d3980bb73100039558e19124300008932b0285632df5643ea6e84a231300b00c64d03c1454ec2437314ff6f609134073652a18d3c10b90b839d64d00014818558e,
0x5773430014502814500056456332a32b0837380370467274a100a28f2850067380004a200c7064a14570500360413864837171430577344a601401828f73800070a73736c06b7350587312ad14852a0b40b93c173700056405304f563111383,
0x6f546464f63936d6346e863531363763846400064d1454ec7387064a22ad1df0375f94a13205fa00a03232a08372727a28f00614500005e07237c7380007376f573836d36c0831450370467274a100a28f2850061450004a200c4a1036483717,
0x45f14508a08b5a732b5a60285632df5643ea4644ec64d4832ad03600b33a6692ab03703862162031361f7370966e836d7370003407364cf24352a0b60b93da73700005905b11164d0000900960914f74f94ff1ee3fe3ff0dc1f33ef6e8000,
0x66b07b0541114f94a04d96e808317602808a08b3f02df11e3e90ea66b00014536d36a6e806208a66b11137103505a48366b00056405105256370632a1df0834a131232000a03c46403a29128f03700628514500058b49e46400036c36a05d6e8,
0x73300014545f24e1df31273308373b73933803773300002803e32b73b00008b0964f834003a73a0006cd73349d73300000b00c70607424e37124e0001df4a131246400a03b2917390004f92f173307405a2ab2ac01173300007607737145f000,
0x66b03a7277252df03752a28118d18e5fa3bf3c15f91890be3ac72500029128f03700628566b00066b08973307b64d0540711114f94a04d937148336e0831760060280741b108b0963f02872df6e511e3401f919718a18d0da4763d13d24240d0,
0x73700008908a6e814600024e3ea45f1df49d4a131207231e03d32b0322815fa5f914652a4762f14fa50507008b0b350447600008333873a18d72650436b05d47600014614714600056405105256370632a1df0834a131232000a73a03d32b089,
0x3f0993296920007096ff47608908a3343ed03f1e62804d701103227f7090006f236b08b06050104927e34a0116f628033403f4760002ad3704fa05508b36d6f20897090006625a570969265071070c7377334ec72514624e1df31273b2df476,
0x27e72500005304f4e349d7104836ff06005c45e6c80676c800005805945e7100007095645636924fa4e56ff06005c7156dd0890903253363fc0491e327e1200111ae28039819a70900033403f31c04e4ee6dd6dd00008b6f23ed0890ec3343fc,
0x64f3140bb0bc05071d39606c70900007825d1116c80001b502a02d02f6e22df29400500613001028133804c0833ef0dc7096c87252ad3700597250006ff72508908a3343ed03f1e62804d701103227f7250006f237108b07a05933a2ae049011,
0x5fa5f92ae7280142aa2a906c73300003e04a6c824e38205c7334a528d2810505fa5f92ae7280142aa2a906c24e00006f0797334a524e00000b00c73371565070906771d2c04fe13e7330000750792c311164c06673300011138971d06c650000,
0x4a27060504fe11113e29429603e31328a0670550182ac50500059903b0341ba27f2803e901559b6f559a24e00024e3386ff38206005c73303970c06c3891200671ae73173300049d31905070c00073303403d7177330007334a528d281050,
0x14538004e50500004904a50504e14505070631f2ad06105a38250500011137e06114500049d38105006131f50500050504904a2df3383ea24e73949d4f80500434f34994f749e13f73900004e5040670683897390003127311ae1901af3d5504,
0x960916cd2df3ea3e90ea0e90e042173d0003403da6f673d03b1962fd50103173d0002fa4e803173d0004a54fe49713e73c00005c06f36b73300007806d06014536b0966ff6cd73900056456332a32b1320830963407337395054a270605005e,
0x2ae6975f911a5fa7180000286cd2fd2fa2e01320432ac7167287180187342987180000960916cd32a2df29431c3ea3e913973e33e33c13e03129173e00003b1951ba2915010101ad2853d018f73e00006c06712073164f0cb0ce0bb0c00ad73d,
0x33c03374000002804a32b73f00007537137271573d73d00073b2df6ff3ea37137271573d31c03b34009609132a3e90331ba50173e00073c07937137271573d73e34071873b03b31c7180007182df31c0434f849f08300c32a33c28d699137698,
0x74400018c18b39e7430000b70cf0c43d17420004f84fa08374100009613932a4fa4fb03113e29173900006706837171800006605a2aa2ac72873e00073973371873e73d73f6ff31c3727403400434f850108304933c3496f673d00009609132a,
0x1324a24a100c74500032a32b13203d24e74600031371874506605673e2aa4a500b7450003710553087450286cd32b1320964a200c4a174374474239d3a114874500029473934074103132a32b1324a274374474239d3a11487450003af3a0148,
0x32a4d92fb1320550662ad70674900037137224e74074703332a32b2fb1327180554822ad74374474239d3a11487480003127417187470007460320334fa50113209624e34024e00032a74609634074600074573b2df2943ea7393407460314fa,
0x694d973900074673924e0320336693204fa0720667381320832b92ad3485f91365fa27e24e0007393400314fa1324a24a100c73900074573f2df3ea7487497460320334fa7416691320967182ad3406f55f903b5fa27f280015749000747033,
0x2ad00b01e13e6692ab4fe62111e0736200db0ea4a661f3e972f24373652a52e0b97490003400961394fb29113e74700032a32b13203448373d00050573d74974702873b4d92fb0695050002df2943ea24e7477390334d92fb069747000313739,
0x7490003953930b418852a74600027e3060150732b973900030803474759f03b0317494f94fb13e4a54a217558a01d3ef06b5a01761f331c5a125a71823936d24e0732386e54d315e15c5537490007156f674224352d5530ab24e000132083096,
0x1322ad72f13e33e73e00033c4fb13713e28d73900073b2df2943ea73d5635647490330326692ae2ad13217501b01d4f93ef2a91761f306b28f60903b60831c60771825a36d24e73903474657056f56e56c56b2b92390732386e54d315e15c553,
0x30831363673e32a32b1320830962ad00b2ab06672f0537183722ac71b3ea11e0da0ea0f63e963563474874242f41714873e00039d39c14818b3a17480001114fe06713e2ac29628a01872f00002856329456474771803149d2ac73e372739,
0x74800005004f38a7440004d97482fd7186c174216806b49d74452e11e18b1480da0ea39742f0bb7480002ae2ad13217501b32a4f93ef2a90331760db1f306b33c28f3ff09074539a74252d5531850aa0d13db74a00015c52d5531880af3af745,
0x2a903171a73e00032a13208309634072f0530793727332fd2fa0437187162ac1370150187342987160001114a564c72f72f00074973e73f2df2943ea74a00b01013e28703966927e03332a32b1320830961c549a2983401760437442fb748066,
0x3ea37137273371573c73e7362ae28d1370141552912a95033933956096081850b40c76073d271600013e33e6f609134074273652a0b50b83e452e0830db11e7360007182ac31c73e01013e28733e03809166934004373e00028d1370143e9291,
0x4851b174934003103b31c06c71158a6d56d968f6932353646930006071392912a960960874900071859a31c59b03b1953e972c3401de09613952e3ef2910dc13e1485553d80cf73e00032a32b13203403d7177360007160285632df2946ff564,
0x3403332b69300071659973b2df2946ff3ea73669956369856469737137273371573c73e69301001e28770d34009613909128f3e91760ea1ba3ef49317506c1e32ac31c3b519518f1ad3d070d00003103b66931c5ab06c73170d15f3b870d000,
0x2ae73e32a32b0960341ba03d34027e3e903b01559b2f759a0532b973e00056303303256437137273371573e74671859a49d31c59b03b3e934071a1392a973e0000bb0bc0c019531c06c7112a929713913f3da73e00000b00c01028703927e297,
0x2946ff3ea73e71649d69306c31105c73337f56409656332a71600005337274034071a03303271608334933c6f671600011e3480ea6f63e971600032a32b08304971a71a00005311e7330ea2fd3e90436f634871a00011149d067693000599693,
0x64d4bf0a106c1b17112a60191393400316d568f23536411324b45674800007806d38a2b113970d0004fb4f90330323606694fa34936d4ec64d6f62ae2ad17501b3ef2a91f306b74539a6e53930731552af73e0005054ec64d74870d73f2df,
0x1b241f3ff1bd7480006f81116d300072534708a08b7160811305fb6e908c32a2872df2946995635fd6985645fc69773e6ff37136070d37208d3490320384fe7485054a76d303d33e28d1377250005016d30312b02910146d300000c01e2b5505,
0x73e00002f1b30286e96cd34713208309608a08b34073b73f32b6d307270628d2811b15fa5f92ab64b7480773813900621364a03341761b23f03fe1f670d0003820624d931f3894a005264a0641763906493126ea3f013664774319b1c2334646,
0x32a32b1320810830963383ea6d334007270673603931f06207638173600073628d2811b15fa5f92ab64b3503827480620ea4d93e90521363907360000771f63903fe1360ea35035000056356445f74103303134009613937029106200c0102b4,
0x3870d00038206205f05d31f3894d903804e31c70d00002873e29473e0007364ec07a07c07106e6e245e00673600070d2df2947361b502a02d6e200513001028133804c0834fa3ef08b0dc6f269256303256432014606573600034708a08b73e,
0x3ef4fa0dc08b6926f256303208956427e33b36d37001103f6c133b00034708a08b73e32a1320810830966d370d73b73f71638206205f4a03894d970604e28d2810185fa2ac5f973e00007705a0732ac2aa72871600033870d07707007331c319,
0x6dd03f2fd6dd0000780604e371600007b05407137136e08a33b00073633b07b05407137036e13208108308a45f37107473e31f64d4d92ab2ac02803272826073600002d02f33873e00073e1b502a02d02f6e22df29400513001033828108304c,
0x2df2942876ff6995635fd6985645fc69737145f3722a750549d08d5f93495fa03211a5050001b502a02d02f6e22df2946ff00500613001073e28108304c3ef0dc33b7166dd56303256427e47601108928033403f4760006924e506205d6e3334,
0x34b00007811107649d6e96cd73b73f6c80836c800050556432a32b1320830966d307938206205f6ef4d904903d0526502815fa5f92ac2aa72872800000b00c65065000033831c0385630000285636ff56436b3710625640000811305fb6e932a,
0x487170453286fd08b47638105245f72800006205f31f47600008908a32873733b7257062811df0370454a131032400a0624a000627b27a03a72800073806572500007707005a38d73700034b73772573647634708a08b6c872807b33b111079,
0x32a1320810834837286fd32b04871747604532808b73638105245f6fd00007b0544d973600008908a32873733b6fd0620551460517062811df0450373106fd0004d94a005105200670631f2811df0470394a146432400a03a27a6fd00072832b,
0x613048365007b05407133b05b37036e0772c008308b01033928104c6500006505050517062c428101104c2803200476500004d505f05d70636e28108a08b04c45f7415050000620764d530f05104c70628165000007b07105b06e45e728000,
0x31e04c6f400005248263062f62e6f428100b00c6f96f400004c6fe49f30f04704906005d28031c32546401108908a0833273e938f3ef1b80796f46f400007b05407133b36e07707407908a2c03250100482813190456fd0006fd02d02f27b005,
0xb00c6f95640000620766f838107807908b3286fd71728104704800b00c3006f95050000450460373106fd0001b502d02f27b0050061301736fd6f40620764d530f04d04c28028101100c6f96f40006f44d505f05d36e08a32545f048717,
0x1320810835054d90510525642816996ef27b4e217306005d3fe69832b08908a3e938e0e60983fc6ef00004804531969800003903732831908a09606f6ef6ef0001b304a73f3fe08908a1731b232432803a04627a00a48b2c328905d14038c699,
0x7a05969907506706c73156432b0481ae27f39c39700b2ae2a915a56400008908a70a32805c19f4576e55640004821b304a73f3fe08908a1731b23243282a703a04605c27a38e38d00a09807905328930004727f33f1406990006506f432a736,
0x4ee69905371045e71168f21511424a22b45d3391e60833ef7110004d537105c08a36e69900032a13208108356448305805905b38f4d909604f3885640005644d905304f38809632838f04503705c05832b38048008917370a3fe3e91dd564000,
0x5640005641b502d02f04c27b00500613017345d48305805905b38f71008b04f33937008345d00071107a05948206c0677315882ae2a901101427e2b90470532f745d00071148205805b38f71008a08b04f3f03393710831f13ef71100007506c,
0x71728104704800b6f44d950505330838f05850500007a0593096f40004d905304f38f38806f0583173097252a863f63e63d63b63a3973963980cb50500022b02d02f32527b04800571722b00032a32b13204871722b0000811306e932a27b02d,
0x896f232508304822934327f6691362b97110000780790506ea7150d30d155545d00045d22b08908a5051b502d02f32427b03f0050066f428071704865030948348206e07806071107538830d2bb04113a32950500005805b38f65000032a132,
0x19219439b52e1476dd0007114d506005c66904532508908a36c11a0002fd2fa03f66900071108a08b3254e533904805c08327f66934a45d0112b928013603f32471100005506748269700071105c06f31030b04803f27f28001171100045d383,
0x6ea31019206139971571415e16e3962c104e6dd0001b502d02f04c27b00517369711a6f54833124a163003f62f28062e01127e62104832508908a3e93ed1b81796dd0571d41476ea39e3946200bd19461f54e14700014716e41314700064f457,
0x69230070d00001601529028003b70d0000471b84f714e04e72371412049339415669200064f6dd08a08b73f32b04827f01528004d3123397413483201961951b213672539c3fe3ea1ee6dd00032804504603732b4a131208938336c45705a320,
0x4d28069200005c06f3826dd00048363005562f6f562e6dd05770d08a08b73f32b04827f01528004d3393481b21363fe3e93ea0ea70d0003280450460376fd32b4a131206173508900a3fe3e90db1b30e63ed27b3fc1c01d400609870d27e047,
0x36f0550982f704727f33f14074d00069727b38336c17345d3fe0db74c00005c06f6fd74b00008a08b73f32b69704804527f00b6dd64f6921b23fe3ea0db0ea3e971a2b945d0780792fd2fa7151953b500001513628034804d71a00027b339011,
0xda0db0e61793ef3fc0984f773204e1487311790004d836a13206171704704830074d00014732a13208370d3b532804504603732b08932474b74c1b303a3fe0d917327a00a48b28906174d74e06738d71d05014038b3b500038345d74e00036c,
0x32403f6e300002f73f73f00071132a32b69208304804527f31a00b71a0502b97110001b502d04c71127b71100032a32b08304827f6921b23fe3e93ea0ea69200013217532a3ef1b56f50007172816f504770628072505037c3867350a03fe3e9,
0xb71174e14805506930970d00038f07971d31704e1480004d936c4d506105530971100008a08b22b3b573f6e332a32b4d908309604804571131a06505038804e31c4f804d6e30001b502d04c3f032527b33904817308327f3ef0111f16e3280,
0x28108904800b00c74c38f14807807971d0417154a804e4ee68f6e024a1970bb72c51b74c00069774c74e1b20db3fe74c00002f1b36cd3280833fe0d91731b271e08932403e03a27a00a70d3b504636e38f28914805014038c70d000717281047,
0x38f27f0780790117152801aa1a755514700032474e03f69728038f07807905071514f53b0c90d339b74e00032a32808374c4d93b569722b36c08974c00074c3b504503738f32b27b0780891733fe3e90db0e674e3fc1dd09838e74c00022b717,
0x11a0000895fe22b6dd3f032537f74b04c11a08b04809030f5ff3ed27f3434ee60013624728b4bb00a23022a2bc4c217d11a0003b569722b28108958837c7310785880006e370d74c1b502d27b17314708974e36e36c6976e300022b3253b5048,
0x1dd74e00037c36a0780501207316ea0cb71439674c00022b6dd74b08b32874e0001b33fe1b258808932403a03e30d14700022b73f5880001b502d02f27b00617358811a3243e903f28001127e04832531030d08a0411b73ed3293fc1e60983ef,
0x71700002f1b36cd58808308908a3fe3281731b232403a27a00a4a104d1df0467067117350572b44d514704e71100045771105505038f7110006e305c06f06a11a32a08314774e08908a3286fd71728104800c74c69731704131049f1b23fe3e9,
0x11a3b569728145770611a00038f36e2c405011a00032a3280835882817061470577177170004570554d938f0501470003b50374a027b00658800022b71728104704800c7064a17250413001790554a031717600604e3ed27b4f71e11b20983fc,
0x4fa3390836920007171b502d3ed27b32400617303f3e928001127e0481b832511a0571d474d2c472530005017904c4a100a2bb63c04e1e17413fc14263b32963a1c014e11a0007301790833fe1dd0e64f73fc0981790003b569774d17974d000,
0xb71a0502b838806504e74131c04d58800011a1b502d04c3f06f23ed27b3254a11c50e108300617304804500c00a27f3433201362b805637105038f2bb63c1e13fc63b63a41d4200b91ae52711a00032858811a00011a08a08b22b69204c02d,
0x63062f62e71169208922b3b511a08b00c32a4a04d932b5880830961760060486420574063f027b27f6413891e11b200b71a64004e3fe2b87410ea63663563442d1ab1ac39e69200002d04c4fa33908300c00032a5884d932b08309604827f31f,
0x780792a436936709d05c32f2a103901e01d2816f50004a32a405356200007a0594010a133027e14140100007b0542a42a101e01d28174e00019018852a71100000100212e1715626e74f207f0805f834b1b602902b0306ef5645056f574e483,
0x5050005fe09533103818f33027e52a13614120b28d6001955ff39512e0002a42a101e01d2816e700002c02e32d3b50003220280291b032d02d1b23e61726f507b07a0590a14dd33006c06709d73133136971105330431403b6f50004a305b053,
0xa31716dd05c09e38132f0383310953e937d1d33670a10521710006e70505050524f839003109d28f33103849b14128100701b0192c11710007155053e909512e3310070382982813301415050000e03ea09e32f3900a106c1d31207316e50c7,
0x1d50553727316ef06a6ef00006c06773134b00031e31b0506ef00006056456400027e27f0074f20000780692b92af0105640006eb0626fe1d536b22b0004a307807917103203371133009e09d3313720506fe31e39d06c31539819a171000332,
0x28f4092b617b5050003304f209e09d1414a507950537205000100007606238100b0006dd05c09e38132f06703837d33109522b00007806d06006931431837d03b09533156400003203303771133029609e09d3ea0e03e922b4f213656434b4dd,
0x3e63f30d45050003b53226f50280291b032d02d1b23e60d61721716ef3320a322b00b5640010380a133105509d09564f3e90e03ea09b36c5050796ff3141741b83ff4090e222b0005057150500bb0bc0c03144a503d1b81434314a61b70e6155,
0x31802404027231b03406731411a00036909d0953f63240de1d80343f937732506709b36c58800005304f31803a3273140950673793270004d54890530020003f837937b3690e40670a30533f733909e0463253110341710004a347d053001000,
0x74b3f90a34e51d839006734b6e519f17100000107b05900205c5881d105304f11a02e27732700704a32527809e01d3f62752c01d806734b6e519f11a0002df00727711a17109d0a40953f64023393240de1b80460343f934332509b11a0004a5,
0x2963142833240790501367156ea6e570915e7090003f60de1d03f96e50a339007506c34b1200c774d00005506737909d3f63771d017900006200b4d50a31d23f971700005c06f06a6ed29601d0192b200a00004a32527809e01d3f62750de036,
0x27809e0173f629f0e413c3f836c09558800005c06f06a4d54894e212017905034b6ea0ce53418c18b31017100002e27700700a17170947958805570632527809e01d3f629f0de1383f936c09b7090000350342fa70600017974d09e325035034,
0x74d00005c06a00a6ed12027729602e22817132527809e13c01715d1643f63433de2830de1b80cb0ca0bd43070900018b1a65351710007177092df17158817974d64f09e3250350342833111530790505346ea6e50af588000479588055706325,
0x15d1643de0cb0ca0bd4306e300002e27700774d09e09d32503503404a29628332401d0196a51362852bc6a404e6a338e71d6a101f6a06ee4d01262581185003570432580004d035b2334d00003f60de0e43f93f80a309539032406c03403a317,
0x3f837938e0350e429631a13e04947025921a2334676e300071570d6e325864f0bf0ad5346e30002df0076e327709e1713256e300039e1200d10c50d31cf43270d0003f60de0e43f93f80a309539033932406c03603412029631a3252781b813c,
0x33128009513a0207252ba22b00009f1413ea4f20e00383e933109511a00032226f13246700032d32102858800013408522b02a02b1b15050d80d91731b23e76e40d40d51b011a5884a347d0790507096e30521d23f90a339038109e09d325,
0x7114e048511a7520000750794f67510002a46e70210394f27500006ff64d11156248205306c36770305c3e92a10e001d3ea6f774f00007806d0604ec4f631637e00907522b03827e32f0212a42bc05463f63e63d63b63a39871133228111a258,
0x21b00070300974f05405304f4f63164ee03121b27e32f02028075371139d39819a21b0004fe2811417530000a103821b28068f02721b00075005c05836774f00064d11174f48205306c3697030983e93fc0e670300007a07b0590a148232f34b,
0x4a0752782c001d64d00036909572728f01b0192a275200005304f32704a27801d2752c006734b2b619f58d74f0003b558802d1b25050d71723fe1741b30d446702975175221b07806d0604ec25837e00974f09622b05434503803727e32f753,
0x1d1672c12be5351610ae39900200006734b64f0ce0ad53421b00075205570664f27801d2a229f15575200007507938d2c001d27203504a73c74f00021b02a02b1b15051731b233871602e02827700913200700164d00207b05c75205332774f,
0x57439857557600200002a02b1b15050d80d91731b233871602e1b302827700913200712100a0d500247d11107905074d75225839c70d75200032527814001d2bf75200071774f71575270d21b25827801d0022c005000200018b1a3534258000,
0x216f72986dd0390a33326f70004f63810500a233103831e3150317540000520513810a233103831e3150317030003672a436b1d416c6f753b09a34554a18d74d00007806d0604a33164f637e00922b03827e32f0212a42bc052571753572711,
0x4971127e31539839d02019a28075600002116c2982ba53b03903818e28128039616f15a39d75500031637e6f70960983453310370382814fe32f11a6f70006f72bc63f63e63d63b63a3987110ce0cb0c72813320a311a3823de09b6f7000,
0x33234209609838e6f70000200276f975600003903731d31a05047500005c06a12074d7037544ee6f70507554a42bc75628147527e32f3150200121412802b503b33e0936dd37f13b7550000a103803d1d421821a33147509511033e35c25e475,
0x2a436b6f70383310950a23fa37d1d370300027e32f1406f70000097557504752816f77157540a103833128009516b3fa53b0e61d30b864f4320bb75400027e32f02075328005018f52a53b0aa0a739b75400005275628003827e32f6fe141031,
0x3fa37d1d375700070375532f74d4750526fe03128f35c11a28101901b2c170300033234209609838e35c00033128013f25e0002a46f66f73fa3ea0e074d0000390386e73312800500520a23904f813f03171d2be28f01a75500005c06a703367,
0x390380a16e73310500953fa0e61d36ea0c50d10d343274d00027e32f74d25e05018f52a53b0aa0a739b74d00005c06a12075727e32f74d25e0503157587110cb0c720b39b0d24181d44e048511a75700039d39819a7580000380a13310950a2,
0x6d06037c37e0933820a30974fe34503770300075705c06a1207317110c77031d475400205031431803b7030006ea20b0d24180020006f636a7540004e048511a70300071564f18f52a53b0aa39e0b10bf3c775700000275411170375771574d,
0x74d6977030390383310950a23fa00b56437d0e00e605c3ea3fc71564f0980bc0bb0c033243243309f0b10bf3ca74d00027e32f25e7030766eb0626f800b0780a30a27546fe0510330316ea33235c3421ad1870961d452c3bc0af703000703078,
0x1360690650642ba56400009309f38537a0566e30003f61d00e53923f90a364d0000527171d20514a33f931f0a339238109f32503d2583240953f81d937905a39c70d7520006e364d7523b558802d1b25050d60d71723fe4671741b30d4029751,
0x32509f3f63781d04d800075264d56470370d25832527809f1673f95250e30e50ce0cb0c743570300039c70d70d0006e332503404a32431309505606837970300056432509e09309f6e372738506906431756400003503404a296283324313019,
0x9e09d32504403417129628332401313628f0424da4f732904e32770d70337a13e2bd2a905000f2c556400005a0576e67030004a32ba05012100000105905337a2bd13e32700002e1b30282770091321214d80d570300107b05907a37a32704a,
0x9e09d3253f80440341d92962833244e248901301713604e0502b22c570300f01f2ad7590002a347906175a00000107a7590005643f60e50e43f93f80a309533932403603429632527809b14301700e3432b82ad03c05605530000164d752000,
0x4a02a100913201d4a356258f75200002a02b1b15050d80d91731b24d83381340852873e70071740d51b027775975b71775247d64d05209d4e23f81d971700000107b75b0007174a347d64d05209e09d37932505a17170d75200075275975a64d,
0x35c0007594d86eb06200b0550a236a33103832f6f60931d53ea7590004a04a313200758f2a401d2a129405d03736b3326f70a31430384fa28203101b28f4d80001340093fe4a048317469706200b6f805a7540a232f33103875900007b054071,
0xa30a23310384f26fe03303133232e28f08513213b3fe2811740122b435c0004a04a331f13200705a75503905d3323810a37550001340093fe4f64a017405a00b0557566ea0a30a22800386fe0330311ad18735c33232e39c3bc1d40960ae52c,
0x1ad18733232e3bc0960af3c27550004d86eb07606200b0550a30a233103832f4f27556fe31e36a07409336b75500003303133232e28f08513213b3fe2811740122b47550004a04a34d81320720524de7554d80007590520514dd35c75506200b,
0x4fb32e3c20967590004f637c75304e09303737e3823450977590000950a237d4d800005a1d537c3ea09509333132f03875200036a2a009533103832f4f213635c00075235c7551340094a048300b0556f80a30a207205a3316ea038320033031,
0x2164d75c05a0507576ea3201d41871ad3bc39d0af00275d0004f675304e71173175c0002a02a51360571d536d36c3ea09a64d0000950a23fa3840e60983fc75200006135c7524d833103832f4f27590726ea3200330311ad1872813bc1410af,
0x1564d64d0004de36d09533103832f0936f63ea1d575e00035c1320054de75e0690651d331f3e903809533135c00036d09533103832f4f213629d06105e31f75e0004a048305506135c35c0001340093fe4a048305575975233103832f4f2020,
0x4a007a06175d7594d808533103832f4f209e3ea0e01d53e93821360a32b82b74fb01f03729675900035c75f75e64d1320594a075f0004de4831327600000561d33e90956f633132f03875f00075e0851323fe7524832a033103832f4f2016,
0x3e931f09503833175900075900913200500764d75e32f4f235c7621360937630616d03820500a33204fb0337590004a331f0507630003853840a37620000950a23847610001d56e33ea35c0000390383323310a309538475e00005905b4a364d,
0x33135c00005964d4a000976400075d75e76176232f4f233113609335c3ea0e176400712e4fa3120a303b4fb28f03701929612e00003303133228f11a0196c42960506ea12e19e39d00212e0002b82b711a01f4fb2960377640007590551d3065,
0x7340953f837b1c10873f712e00003002c02e33835c00074d7173b558802d1b25050d60d71724670280291b075576075f75976475d35c12e0851323fe75233103832f4f275c05a0507576ea3201d41ad39d0c80024670000551d37633e9038095,
0x795357152a516671700001d00d29f7550006d307975f0a308700b47d05205139075d0003323f904a1da2786fd01d27575f00064d75b4db05c12e05375927203e04a31412e00001d00d2b67590002f712e33008733204a27801d00d29f12e000,
0x53575d00007806038074d00071612e75d71774d3320a30873303f60e43f80954d833405c1d864f6e539019207506c70539671700004a27801d00d29627174b64f7591930790505346ea6e50af74d00047d47905c64f75527203e04a28364c149,
0x3303f60480e42783f800d4d827105c1d864f6ea6e51930af53475700004a27801d00d27527174b75964f7150501936ea54f0d375700075d47d47906275d00005205174d12e3f975f1da75d4db75d0000a308739012e0000790572c06e514a15c,
0x6f3792c009501972728f75d0000780606e406d74d06911a2b10753170193102750417570007171b611a27800d76576607976705375d75776600047975505c7670002af75905c7660000780602af76500004804a33033208711a000757332087,
0x192713343322756cb0a30414e576900076706706c12076816714b5357670002722bc03e0192713342bf0951363f83f60e476800012e33204a27801d00d2c127101b03a28f7670004a34e305506705c3792c009501972728f717000079056075,
0x27527103a32c08676975d76b05076c06706c31776c00012e2be39033214004633a76c0002c02c206776b00030d38104e76a00005c06a30d75d00007907506f2c076900075d71705076705c06a4db12005576916714b5357670002722bc03e04a,
0xd76976b27107c05303a3002a232c04704d01b08633033a28e14033500005c0584db75700075776c47d47905506705c3792f70950a276776d11a04704d27833033533a03a14028e76c00072728f76d00001b0192c176700076711a27801d00d,
0x27876f05329f2a258d16618a53576f0002b658d18a19f0c753431839719876f00001901d28f27203a03570631105376e00076737976d09576600007974f6d375700026e1723f376676c75733571664d00106776737976d09576c00011a27801d,
0x76f76e2750356ed27877006c1201675350ad0ae3937700007672c128f03a2710162be05f71564f15577000001901d28f27259f03a03570625831105012039c39e6e504e5a00c50d30c812e5a13dd76e00075b64d00171576606c34b76e275035,
0x76f76876776676d28f0556a509503a47d6a43f838e2710506a30e412e6a13f73f96a01362be71d01d01f13d27238103504a1da6ee5004d012611804335776f00006706c47d12005025876831701d03a2bf27101676800064d00176606776f000,
0x27804833008733203777007506c0672bc71700031c4ef04d4f849f13d77000007806006d2b137e01976b37c76513576f00076c32d33802b76c00002f1b302827700913217500500776c02b1b17163f376f05c00a47948905376c000757770717,
0x6c05212071564f1670bc0ad3cb1260003902c005071700071776676b05305b47d4dd06776600001901d7664dd07506c0672bc76600005b0552bb47d04f76600071727576976b03733208732f03804830033105009512e3fa1dd71700001901d,
0x1d2780483300873327684dd07506c2bc07634b71537637b1ae0860953970c50bb0c43d777100005b05947d2bb04f76800012601901d27804833008733203777007506c1202bc1ae07634b1260002757690373320a308732f038048278300717,
0x2902b3fe2771741b300913200577105c06f06a1262750373320a308732f0383310953fa7660580714dd0a11dd07837c7710003814d81dd76600001901d2b212600076f76612677127576903733208732f0380483000530542c26f4771000019,
0xab16d0d24164173e01bb0c34327790001921897773ca0bf7770003943951707780002103973de0c319118541777700033132f0387760000950a27663fa7750003814f70a277400009609a37f7730000a309b6dd7720000200212a576f0001b6,
0x7727733f94fe1ef7790002a407677a09634577903703503625d3183484a87773943950c80ab16d0d23a23e054a41a18e1bb0c343177a0006527776517770003f77797724fe03903334a77a00034503703503625d3183484a81b87773943950c8,
0x4120b07770000ce0cc16c77f4240e60b043241a18577f0000ce16c43077f00077d0d30b23cc77e0005133e018d77d00077b21039739e0c50ba3e177c0000ad0bd0bf3ca77b0003143187773943950c80ab0d23a241a18e3de0ce0c3397777000,
0x3fa0e61dd3fc37d0867800007727735003f91ef77a00007874d37e0866dd7770670652a43160212982ba63f63e63d63b63a39739616c18e51377700037c6530937761b177a0212980397793457771ef07631677c39477e77f3971850c33a8,
0x272c35ac05f5ad64f77b77a00005c06a77577712076f2980380397743311b177a3450350364ff7805fe09377b78139477f4a82a502777f00016c53b18e18d3de0ce7311ef07677f31777f0000675ff2a460016c13828c14316f5005571ef781,
0x78207806037e37c7750863820937761b178377777b77500021039739e3930c50ba0a677c3cc77309b0b03f941b0f678300012076f2985ab77777b0bd5ad5ac6e539b3960c278200064f3930762a12a415d77700074d12076f2985ab03877449e,
0x5ab03803977a1dd0673fa2a12a47505fe09515d16c1b178139a53b4ff0b70b503518b4173993455355ac0965ad3c83ca0a57500005634f749e0a20274f812c0360556e777a00012021039739e0600690650a62a43993a302118e29878200077a,
0x1741b30d45f77515f677f78406d06c76f2980380394f749e77477a0950273fa2c30e605f71564f16b0bb0c04327840007755dd78278476f7502985df0380395de77a3fa1dd78400007806006937e2a12a408615d16c38251c13c78400076f298,
0x2a618b14f5317820005df0bb0ad5de50a3fa0861f73fb50a00039739c0c50c40bb77f1dd06741747d2a12a418500e28f29c15a7500003790950a23d73d072c13218f41a27749e18515a28f77f0003fe3f30d777a0001770040093fe2770da0db,
0x9828f03133c03b31c71950a29834a13f50a0005ab1b83f75ad5ac39918e0ca3cf50a0001dd0672a12a415d01d00e01e39a29c50a7823fa5380b70b50b843a3b61ea78200059b09525259a5997000161380142982a92a803803974e05f4ff1b1,
0x7507824dd3791b10950a23b60e63f209877550a0bf0ad50c50a00050a7852a407b71572c16641a3d70ab0a639850a00001d1672a13d753507b14b71558a0c56e078500027750a50a0002a52c129c00e7750003fa3fb1f73b60000e63f213a,
0x713743731dd0670862a43b659b09559a37b59908777678213200501d29a29600d03703503628d34a1430384ff78200025270000d0161381352a929801e0382964ff03578200050a06c4dd3797751b10950a23b60e63f25a113a5a028f59f50a,
0x3315996a306c1dd0672a42a101e28c1386a14ff6a003531d05b29c0270144912ba2a90316f11ef68f46f23b46f00005c05807137429a29c0a11dd3fa5fe09563563450a39c50e78118b4ff50a00014f16b42650a0006934ec64d05350a05c06a,
0x5f75f646f07806006d74d06906531637e1dd2a43fa02159b2982ba59a03963f13559963e28c63d01e63b2a163a0716e046f00076f29862103803950a46f3fa0e61dd3fc4f64f705b0984dd2aa1b16201dc61f3f746f00059b6a509559a6a44f7,
0xbe0ac3cc7810000580714fe31408750a3957821b83f777334577d3971853a83a30b978200016c0ce77d77d00077b19139750a0003957823971854143a80b978200016c16f4262a90b95713b45725765745757820006365dd782177004009277,
0xb40a34153d40a578200062d05462c73162b0b44174150ea7810000780604ec06d07a31637e37c1770040090952775f75f62a402129803803922b1b178231d2a178116c15d3b353b3b977b0c00ac0b90873ce3b30003971851973a63a33930b8,
0x73162b0c70ce3930c00ad41a3c70b778100039739c3b80bb0c50c477f7817820ea0f641742f0a50b43d40880a208637b75b18518834278200022b0a57820012a118515728f78200007b34b7820b40a23d478200041a4150b822b00007b34b37b,
0x7754dd0950a21b13b60e63f25a113a5a028f59f75b00078278175b3930c773107b5622a115d75b00077b0bf0ad08750c3c775b71573137b37618f0b71900983095351b175b0000765622a100e15d29c6e539a05f14f29a75b00062d05462c715,
0x1900950984e04fe3b633d1b10e65350d03e05a75a65a529613928f19139641f4321ea50900039739c0c50c40bb7500b60b941a0a53e308737b0950983d77850003d43a20a57500005f60535f737c2770052af2b113578200075b04f06c4f6379,
0x7860000b91907870ab3e308737b4fe0950983b67863d70e63964310d01ea43278600041a4180b70d03e05ea5ec5ed5ee44344243c1017870000ab3e33d70870d04e033d3e00345a75a65a529613928f03b18530078600077b0ad08750937b0b9,
0x3d43a20ab75b0003930c773107b2a42a115d78200077b0bf0bd0ad0875ad3c75ac50906a06c6e531c18d5090003960bb3cc09533e03d19131734205929c2a813a50900064d75b5e905c06a0713737310867827850c70cb0ce5097863d43a20ab,
0xb878800005c0580713737310867857850000bb0c039706c4f749e09516b3fa4320e650900050975b06a06c3934f60c705b3953742aa05f75b0007825e905c05807137329a29c7310860c70cb0ce75b1500b97872a90ab13a3e337b08775b000,
0x53b5310d775b00018d18f31c50900046f3b37861770040092775f75f676f2985ab03803975b39c50978806a06c3934f749e31c09516b18d3cf7880003970c47853937887310b453b16b2a52a24a701e78800007b2a11574912ba18505f3a341a,
0x12039c06a06c0c50d30d14f675b3b30bc39946f53b3d11ea0864314364f80e60ed1ad3fb4f70953b30000b718f43a4f71ea0954323fa0e646f0003937863d13cf0860954f84f71ad3b30000b50b718f39943a4f71ea1dc0953fa7860000af509,
0x8638209377677b1b164f3953945e90c70d20ab0cb0ce75b78777900039e3b307806006d74d1456936d337c4d83972100860c50a63820937761b178375b77939577c0ba09b3cc5280b278300072419041a7790c33e17790005135310b275b000,
0xae0c65313c70d71721b178506c7891dd41742f0a51ef3987890003957770527890004827850e61d33fc3953940863814f805f19e5633197850004175380a50953c638e7760960873cd7850000bf0ad3c73b300007806006d1456936d337c4d8,
0x3825310930b034818639643a1ea78d00078b3813740865110a54140e61d33f278c0001dd41442f0a51ef39878b0003c73d30b178a0000671dd4145385c259b0955c159a5c05992a42a101d2527001380162980383314ff1b118b5317850000c7,
0x954f84f703804331578e0000a50c541477f0e61d30555313f20b13cf09538e4f703819a28f31515a1390502a278e00005c06a78c3953945106d378d38177408603837f5110930a54f33a205078d00007605247d3a20a50aa18751153b0860d7,
0xa50c577f5e44141d30e63f277f00078f7903c63d10b17900000865a14f85a059f28f7672771873d059b13525259a70059979000041441a0e65390865a172c5a059b59f59a28f59976713525270078f00078c78e39806205f3960ca3d13cf086,
0x1ef7850006dd37d0937761b178e0c33cc0b018c78734818e78d00041a4120b078e00079005c64f39305f18d5633197900003817744d808808618f5210ce0cc3ce0b10b03dd41a0a57900003b378a0ce0cc78d78939a39369378578e5e37905e5,
0xaa5c13955c06d31ef07647d18778934518d3e03d60cc42f0e64340d73f24240860b06dd09334818639643a1ea78f0007727735573f90d77890000c20a60c578d0880863737850ce0cc3ce41a0b078d0003cc3e10b07734187871d40cb3f9395,
0x68768668544343c1014420cb39d7891ef78900039479006c78f64f7770527900005e905c4d878d78f7850ce0cc41a78e0b80b01b13ce77608778f00078541a0b80b03cc7850000c60b70d03cc3e10b07727877850cb37b7891ef7850005c20ab,
0x930a57764171b10e63f27890000671dd7895c25c15c02a478d78534518d3e00ca0d00aa3de39b5ad0931405ac53f5ab1322987890005a713c5a62965a57850000ce0cc0a542f3981ef78d0006dd37f08678f0004170c60b70d00cc4163e0688,
0xae0c618d41241756370c1d33a17940000b70b841a7930000c70b939a7867920000ce0a539877206205f2a42a139615d0b539a79100038177408808618f3c939a0ae77200068905c06a78f7893817740880a208618f5210ce0cc3ce0b13d93dd,
0x78d5c15c02a42a101d15d39a18f0b50b70b839943a1ea3fa59b09525259a3315997001380164ff29818b5ab3ca5ac5ad25200079341739a0c67960007945c25c15c07917950b850978679100039a71552118d0a256338131905f79500079339a,
0x5c07724d837c3cc0b70bb4223961ea7720006930672a478534518d3e00d00aa42239b1ea7720007934133cc0f90a27663fb76600079069378925206c7927947720b850978678600039a71579518d0a556377231905f7720007910671dd7965c2,
0x1020005c25c15c010339a71518d0762962a415d1020000b70b80bb43a39668e68d68c68b68a43f76644210210344c0ab0aa3cd3c93e00961030000c718d3cd3c934509676600005c06a78f0937723817740a218f5217720007800d77665c25c1,
0x4fa77200032d33802b1020000dc0d80da3fe78400076c02d1b277177a0da0db1741b30d475178878478377977f78677b0bf0bd0ad0877721024f679550918f0b87930bb3994f746f0a20aa52278800006c10279339a71518d0520762962a415d,
0x3f20860963823f909b77f0001b602902b2771324de05805739e77279339c7867950671dd0653fa31f09503833177200075275e33104d4fa32008607205e37e7950000631e27523fc33108604d4fa7860000a60aa3970631e275254433108604d,
0xbe41a41b3a80b30f60760614180e13f208637d38256f09356e77677918c18931277900042053614e1901eb31339256c13256b2a07790000771ee41b0b93950be0ac3cc76c0007614d81320614a07710003cc0ac0af41b4183a83e10f60e1061,
0x3953ce1ef0874207761b15360000b90b641b4184310f60e13f95360871eb3925360001320964a02a03450760610373954a237d38215013829e44c0000b00b241b3a84320760f43954310b646f0007610987830003f23fc0d777f00057077f0ba,
0x771ee73141b0b976c00077176c39e3972107793cc0c30ba41a3a50b905239576c0000b041a41b4180c30f60e13e146f1327734a00617790003f90a30874fa77618c46f0005e306304e1e277f0865e45e578376c39e39c7793a50b346f44c536,
0xa653600076c7524d87830d705d3f21e21207310570ab0a90b63763e30874d800006806312076c00079353676c0671dd0684a039e39c39721013206531f0382527793313cc1b10c378e2520000950a23fa4fa0d719b78e49115925200076c39c,
0x1e27920000b80b93950be0ac3cc44c00039e0a60ab0aa3971e277f08678379439c46f3cc3ce0877761b14200f61ef4333950be46f0000b04334320f60f40d746f43113244c18e2a029815246f0000b50b84314334320f479400006806339e397,
0x1e277f4335e45e57890003980bb3cc7960867911324fa4de1893132fb0337910002a029b14979100037337605e08737579600039d7310bb1e24337900001721b17607600000ab20b1900b63940733133084fe1890873ca7890000a90a5398433,
0x39739c18f7930c50a57893765004fb0987910000a30873e37890004ec07a0094a04d80000670684a03970091324ec37a39c0a30870b50b70c53e55360002525c25c15c053646f0770571ee7890a27714d846f00044c7927893957907915e3,
0x37406105e31f39b18e7720000ab0a60aa46f0880863dd46f0007413811870612fe46f00041b41a0f60b34180e11e177f08638106105e4a012e1323f953600077246f76407106b5364d87310b91900b67911ee41b7920ab7893764fb37b098791,
0x77246f79378d0640690654a031f12e1320394fb05d0703817790a278d00077178d7795360b944c0b03ce05d0a338178d00007044c41b41a1e70b341878d0003972107793cc0c341a4120b91b13ce77608777900062b46f62c62d46f00039e057,
0xa63e55360005360700573794dd0a202b7414f607312e20b39d50f0b518c39b53600039e39c0a60aa18f7944f749e0e60950a23fb3fa7411771b61871bd27728f01b53600079339c07039d0b40b941b4181e777200078d0584d84dd02b78d000,
0x7980000b87930c50d30d53974321cf79700047d4790617910000580717604de37a02b0873783f71d847948905378d00010202d1b277a0db1740d479178d77253605807106b3794dd0950a202b4f63b60e677f09837a08737707339c3970b50b7,
0x2b6ed1f540b29613d79a0007993f81d93813802b40881f53f94fb0e36fd40b27513d79900076106439779979900004e0523977993f81d90e41263f62750876fd4fb79a0000950a27617254fa39206919b08731f3174fb0497990001721b126e,
0x778d79879a79939c0b50b70b843a0e50e43f93f80a308776139276c1d838179a0000700574de37a02b0873783f71d807348979900079179a0700574de37a02b08737805e07248979a00039e79a79905d0513813802b412e0a23f975f3f80e3,
0x5a05638664f57056f56e79c0091324fb03779d49d49577079d0001ee79d44c19079079d00053c09377602b1b170353118979d0002770295f74fe5f60372a070356b56c79c00002a02d02f32d79b00053602f1b302877a2770d91731b2009132,
0xb60ab7897920004f612e0737a00004fa3923f70360661ec0733454f609b53c79a44c25231164f7907921890b63ca79f00079d0950a279e09879c77f4f80681e238637605a79d00037a38405679e00013209827702903303134279c00037b057,
0x875367920681ee7527831b677f1e27312524150ab0a80a93e37520002520b60ab0a978925200012e7a00661b675279200077602b1b179f7a00681ee79264f3943955360ab41553600079253c53109a18934531331204679200044c252790792,
0x27263701d2752b60466393126385360000950a276179e76c1da38179e0000a30873923f60660e47613f87920001b277a0db1741b30d475207007707412e2520a200b74131f79c03803931c3320367520003794f705a03838047625200079d0a3,
0x1323f64fa3843921dc1d840247938138205004e09b4891261b627540b1bf7920000d90db77a79e0007521021b302877a2771730091320077987997923f979e53637905a3802c01da01d4fb27804a53600007706864f37b4fb76263405a04a635,
0x34529613e7a100038479f4f67903f71dc1ea3fa79f0000d77601d33fa7900001b602b3fa4dd1d31dc3f779f00039e39c0d10c50d379d1771b60d749d1ea3f713209827774218741a79d0003fa4320e679d0001731b21021b3028277798009,
0x671dd3f74a03fa1ea0091b66937890001320984a077f00b0670e61e27717313fb1200ce0cb0c70ed77b7894160ab78900012e38174172505f79d77b79f1320982774a077f0290330e64a23fb3fa5380ed1777a103618d4dd41605518739479f,
0x500367907a200012e3817414f605e0360503794f703804379005579200929628f01979d0002982a00150162a57920004a02a400901d2967900001731b21021b30282777981323f73f80e479f00009579277a1741b30d410279f789384392790,
0x5e0310434ff0342fb31350404e7a30002774a05f700b5f62a06397a30617920380394a23130344ff09b1433452a50364a877877b15539c7a300038237d09b1383450370360354a23134a86387786376346357a30000674a00091326934fa392,
0x40b2b513d76e0002853360190862754fa0360463327a200072703a0933122fb04304162d4ff29662c04a62b4fb3321da1d225876e77251476e0000a308778979f77a1741b310277602b79d7a27a30091324fa39203634529609b01938228f05f,
0x2b576c51413d79a38e79d0001d906437f76e00002b11a26e33227201d00d27527104603a4fa32c0863370007613f876e02b11a75f26e33227276201d00d09327527104603a4fa33708675f0007a272703a76e0933121d90413824e32961f501d,
0x3f813678979d4fa3820431da1d94ff4fb04a79d00008676e79d2755a50356ed2721da37a0552fe4a362d05062c2bf62b5a65a740b0d57a416752578e0cb39b79d00039e39c78e7427a400026e33200d04a27878900001d27804a4fb3321da258,
0x7a70005f75f62a105d37f7a51675350ad53f76e0937a600039e79a46f4157a500041751e18676e00001d0192bc75f0001324a00670550693790a279c4f87890001b302877a2771731b20091327983f90e30e53f675f3377a272703a095093271,
0x79a5147ab0000556eb7aa00037a4fb0550377907a90004fa0334fb33200b0367907a800006906406531f0394fb33202b1b13f90f61ef75f2960360354fa4a40a208677f0e67a62fe62d62c62b7a739e41541b0d17797a60001675354170ad,
0x9513f3fa28e0e659f77f5a05a17ac0000295f75f67a80a208677f6577a97aa7902a45a503701d3323422a11b103665c1bb5a605d3f95a71ef4f703b1bc03833e3206481ed3f709364737f64665b65a6587ab16753543a18a0b154b3d10b854b,
0x7630520384f70a24fa7ad7a600037a4fb7a90550397637a90007aa2fe76305203938133205d0365637ad0001b602b4de3320550370392fe27532f62d01975f62c06362b7707ac04d4fa08677f0e61e13fa6356344144174160b37ac0004f749e,
0x31f75e1b13f90f61ef46f78e7a95f65f77ad0864fa38103618c05d27553115c18e3997a900077f7427791670cc4a43cc18b7ad00041541c7791e47790002a401d1672a17a57a90006367897a64a00557aa37a7a60000097a654b7ac7a97aa2fe,
0x33234203603b3127a500027534513d7a90000726ea7a907600b06246f08677f0e67ad5f75f629e29d01d0162be49975e1b13f97a70f67a57ad0007ad33275e33103732004327528f0197ad0001b13f978e0f67427791670cc2783cc18b7ad000,
0xad3934161e97790000090057ac02902b33275e33103747604d2756fe01d29e7ac0006d37ad7ac76347d7907a80370863327a51b14f73f91ef7ac0000527634f70387630005f77a85f654b00007600b0624f70862b47a529634513d7ac000037,
0x3b28e1367ac78649f01f2b90502a57a51ae1963957ad00039e39c16e7a50001207311ae7ac0007ac2774a00295f754b0760626f85f608677f0e67797747920387790000726ea46f7791b133275e0333207790003f978e0f67427790cc0c63cc,
0x2b79533178604d32007205e3807950007ad3457635f754b0335f608679277f00929601d13d49f4a81e27ac7ad00027727500901d01928f2786097ac60860777f1e24f704303b3127630001b602902b27727577633100901d01904d278312320,
0x627747740007617794fb7620370397ad79554b4f60726ea31f3194f332046f1af0610933957ab0bf3b30ad7933cc54b00054b27727500900501928f6097861e260877f60754b00075f12606178600054b03308632077f0721e238a54b0001b6,
0x3420313124a132003c3311b178e7427791bb7ab0c618d3a37ab0000024164183ce0ac7ab00034513d2962950277790000390333207ad0007925ab0380397745004a23130a209879c77f3424f84a11e277812077b0bd1915ad3965ac774000076,
0x4a00295f75f62a056b7747710617ab7630377ad3450727730964f61e277f7630004fe4a231307256c6ea56e7632c549a76203833376300001601229e76300077817057018956f3ce37d0c50863c97620000766f800b0720866ea77f46f0e67ad,
0x53c54b00039b39978e15c54b0005f75f62a101928f03149f00f2aa64b64a64964764639b39915e77400002902b2770091320074de05a6f82c031f01d0482787ab0000352787a741518e18d3997a70007a379d1021b277a1740d47a654b132277,
0x7707407012e7ab54b1021b302877a2771730091327986d33f905a1da37454b0001b277a1741b30d44f605a7603746eb3774dd4764a00390091323f91f97742fe62d62c62b54b2750367a74fa0e608677f54b00001d27803d33e09354b18e1a1,
0x6c47a112e0004fb0334fa08677f38a1e27740007ab0a30874fa7760362967a101d0192bd27804e0342fb12e0004fb37a0370572966e601d01927828f03403b3317ab0001024891b302806177a79853679f7991d864764f6460bf0ad421799000,
0x12e7994fb37a05a0560574a364f7a20287ad10212e0007ab1024897a204a06103a27253648e1567a20001b27ab77a1b37ab0000a308739279900037a05a0567ab7617ab0006480660737614a37991b277a1b34f612e7740a30874fa776033036,
0x77100005a05764f57077b56f75237c0617520003080363484a177818919250b7a20000320333487990003136c456c7a156e7717760364a177857077b56f75273877100009509877177f5360e61e277b3fb3187781bd4a1771000009132005007,
0x3134a207305a56c56e7ab7a73427a60317417a700078309637b3450617a237d7a77a700077f3761e27a600056f1365702c57787a70000a208637b77f3760611e23747ab0000a30877a00682a056b7993134a256c56e75229b0047a17a2073771,
0x12e2774a00285f71025f61b277a1747897a037a05a4f67747740000a30877a04fa7990683134a22a076156b77656c03656e7a175200429b7a00007717892a056b7a70320337ad03729831207334556c4f638609656e1367a67527890004fe,
0x30062d05004f62c6c473131862b6e016f50a4170c439c76300076354b77402902b2771320054de05605776164f75e0a30874fa79f04d77a3311b354b0004fb75e1b333777a1b275e0001023311b275e03704d77a79527531253601d19627875e,
0x954ff09b33718953150d50e0b733700039575e39c7740b70cf53b3370004173e50ab7740000ce0c73de75e00016714b53579f0004f64f73b609576100076303903727534301d0192780342fb04f32776300031303427801d27503634a0381b8,
0x3453677479534a6680381b866733766666433700003603129628f0197950006c47a103634a6680381b866777466666477400018977b53150d39c0b75360003957745360954ff09b14375e2a539c1667740005385160b70d039c5360001ea3b6,
0x77400077b50d50d0007a13374a579976300003731318953150d18d79a0b739a50d0002967a101d0192bd27806b04f7063370003376931dc0533b659b09559a3795990672fe56279079979503534a0384ff14313828d7900007635f77995f6313,
0x2c20190a30004d876476037a4de0a30873783f76637901b302877a1b21d84794e30500a30001022df77a0d479006607376303703631334a6681b866766666450d39553641479318d0b977439a0ce5e97877900000ab0a93e353600018d79a393,
0x79a39578977412e4144150ea79a00018653612e0000ce0c70cb3de3935a75a678900057077b18919256f5313ca79a0ba3833c809679a0000a132f7a00006930673790950a20983b677f0e67900000091320050070a302902b4de05805b059768,
0x50d1b839578977441412e77400037a37b7900957523867520000887ab7ab0007993134a256c56e79a75237b7a15a50363487a739578977412e4144150ea79a00057018919256f5333b61b87a70000950983b677f0e67520004fe7a15a5036348,
0x77a07307725260937831f0950a20383b649e0e613f77f2ba6076086d30000a32774a00280291b05f707a0591025f676029b1b200477a1747ab7520877a07994a27a15a50363480387747902a079a56b7740003783f77740671dc761774000313,
0x2805fc0250182b01330004a53143180260340312b55016e047719164f09500033027b0380a12807650180a200013307f08208446707e5f535c78878479b79e54b77407105407b4a02fe2a100913200702802901d0192df6d31024d876456228f,
0x3940ab0d252e7740007640bf0ad0bd41e3cb0b30b70d039a4371e677400039e12039c0d11e30bb0d34327640001891925293cb4670cc0c60d041e4370b71e639a78800039e12039c0aa0a61e30b742846700006d07809509500033027b0385fd,
0xa200002a02b32a3492876ff1b00380325fd5fc08249d2af4a531408406c0180343953184a616a6e052e18508400005305b29a08200049d2af4a531406c0180343184a61916e008400013302a02b1b132a3492876ff1b00325fd5fc095774395,
0x29418519752c5300f00a20006c632a6c60000dc1750da7740a202a02b08432a3492876ff06d07876507a1b003803231849d4a53145870180310264fd68f23a4c925b4d101e6e047729419719139323a00033027b0a20385fd05b2805fc2af018,
0x76037a04f0533e708c08e0a049d0da3496f20671f373177425b07f5293c40b00cd42b54b0000ab0a942b07f00052c5300f058700018e0b90b43df25b0000ce0cb0c73df0b90d242b7740001891921913cb3a90b30b93df0840004a601e6e016f,
0x64764639939b18a18d0c241d7900007527ab05107237279a0007ad3206ea33218c1871b15297ab00058f05a0706fe4de70c03675200037a4fb0550390370333852944fa4a101f13d2b86f21361762982520003ef3e70d63e700007a05907b368,
0x3603687604de00f0513e82940ee0360356fe0387904ff79a00079a6210380326203321b13e80ee7906ea7611f41f23f54ff09003d4e679a0006f20a352952e0b07610001870aa0a64fa4320970b05320a300005a0704bf00f2942be64b64a649,
0x3903331e79d0000370353327a200045f05245f00078307b05437178300050d29477107807a06d31d4a33892b11e61761393ed78300037237b05305905831d7710000373321b10353e84fd1f005937b50d0004f954b25207649d2b479a069055,
0x5a50377a23325004fd0360380557a805031e6ea34b20b0d20c86e53c15a65a77ae00049d31406c03b3187a800045f49d2b407837205179d3321b17a329401f00f01a6d92a729121603145b6fe02503849e7620000350364ff6fe0387a3000,
0x4fd38903409033d7b30002b431e01f01a0312917b200079d06c1207b10554fd3893151ae09039d3986e17b10006ea73120b0d20ce1903c342a0d07b100049d06c2b101a2b501e4a50332970166cf4a33891761396f27b00000380325007af,
0x6546d57e2a257d0256de2f44cd70800061f09d09e08e79a6ff7837627b207806d1f02b13e80d61b16f23320390372947b01393767b200037237b7ae2947af7b00507b13321b17b206c1207b305534b6ea20b0c80ce0cb5293990b11e64377b2,
0x1463d0344a608f00d6de00007806d07a4a34fd38917603d0906f233d08c56d0004f954b6a800007b0710544f936e6ff08c29e37133209413c1b133d2942a103403617600308249d06c3172b16a82695716a756d5726a656c57456b26570857f,
0x1de2f400071546d2220005731e306a71546d57f57e57d4cd3f53413f45720f55712eb7006005ff5fe6fb53254514b5730002222242212eb2eb0005a113a5a028f59f4cd0002be16150b39918a46d00049d06c2b13187b363f0676d005963e314,
0x6353416341851974167830003973987747620002223752f40907b00003714a30535730003327af1b16de05b08205300329e37100d00e29d2940676c15a57a257337609013a28f2f47156fb39739814b0cb3a93cb0b76de0001e65a65a76f23eb,
0x6f21760d664d3095731f37b149d4a56d006c06734b2b13183140140340a256d00008205329e37200d00e0a429d2946366c11de5a50357837621e306a4cd71553214b3dc0b80d10ac4277b10007147837150bb0c44273e518e7830001e62f4090,
0x69b0001e67854773eb1de7ae0001e306a4cd3f47152225b057f5ac57e5ae57d5af6d601c16e28f3e56fb0cf0b74285730006f16d64ce2e22246d600049d6d006c2b131863f01463e4a663d00d08f7b100008205329e29d00d0a200056d6de08c,
0xe2942a106a1e67853173eb1b71b871954752c1867b100007806d0652b131826557157457269a00007a0597af0a47b10820530a200369b29e0676c169a00d00e29403657337613a28f7ae2226fb57f6e039739857e6d914b57d6d4529456263,
0x17600323a25f00025a25f4c92312304cb25f0007086a86ff56d0940a033233d1b169c03469b7b149d4a54a306c1760033172b103163f57163e57263d5742655021f00653e823a0a46a80007af08f05831d6fb6e039750250200008205300329e,
0x1722b47a500f01c29428f03503623a0a45010940a069c2b214b7ae52950f7156fb1860ab3a93e50b769c0001e306a4cd6fb22253205014b29e69c00049d6d006c0672b131401403d25f23a1f03e80d61b16d725f0007af4ff0a023a0000a425f,
0x69c0000a456d06c06a49e2b471564f7a50250bc0ad0bb4cd3c856d0001207310ce0cb0c750208c3321b169b33d0900944ed72203152950118b56d00078864f3941e60ab4354161b869b00025b3df42a0d20d03e55020000553600676c1309003,
0x5293961856c200005536030717200f29403546d2b214b5291861853cb3a90cc0b73ae46d0001e306a60871939a60746d3f40511ed6c23f50a40a050146d00025f07869c56d7af08c0a06f23720d60503e86ea0f771476206c06a49e2b471516e,
0x1b12360a42e550103d1a118b33c5290901853c82e50000940a033c7883942d11e67854773eb1f41b71b82e51857053bf2e50005860ae0b170e4342e50003932d10c82d10003e86c20940a02e523633d16f7882d12360004ff3721a118b050,
0x2528f60903146d3541e306a60831c6072e53321b17193f43f56e51ed35400008c0a02534ff5010a42e50001a119d6db2530002b22e533230708c0a05842360a450103d33c1377002512533543540004ff3721a10506ea39616e1850c23c2236,
0x5020000940a033d50003d7880a431703134f5021e64771767853eb1b869c1861855473980c75020005293bf0ae69c0007156e13986e00ce0cb0c74a54a750239913c0502a117616854e3e41dc0d00b742650200069c07649d2b407849e7a501c,
0x70518e0ca4287050003990502a21684323e40d070500049d0522a216852e3b91860d03e43b90000c60c70ae3cd46d00050233208c0a06f24fd3711761a14a305039b3967145020001b15027b34fd08c1a103518b4f03cb1e60c60d00cc437,
0x940a033233d1b103d78831703134f46d7051e647717678569c53e1861b854754700039a6e125f08f13c7052a105205149e3962be16170500017670570500036e38c05108f0007053b97050000ec1b70ee52b42d3e81860d30d00a43e525f,
0x25f33233d1b17883f53f41b81ed52b39b1865020004fd3711a105039b7b40000940a06fb33233d5001b17880a45323d70b10cc0b742a25f00019d46d4fd0a069c0005025474fd37138903d1a105109033d39b39651f08c0a60b06f25290d6502,
0x49d2b14a33160141760030312801b13e80a409545f0520940a029e4e847726909500050207806d0652b131626557157457250200050276c39c39e2b449e16e50200050206c1e306a49d2b449e31c02501c28f60960860769c39a16e7b40940a0,
0x56d7b506a1e65473894fd37109003d1a105133d6ea39608c0a60c252c50200008f08c33246d1b139339a0bc0bf0ad3cb41e0b77b500056d23a7af03d1a108c0a03143717b405071438c39606a56d00012006c2b449e7a525f00007806d1f0765,
0x317784a135400064f57063456f56d3843181440314a156d00007305a37854700049d6d004e63936c63863563756d00007607449d37805a7b500039c39e0d10950762b449e7a50950004fb4a20a03c41874fa4a11440950006ff35450209525f,
0x1b13e80ee7610944e67b80c80c20af3ce41d0d37947940003933991927b80000d61f23e87b70004fb31308c0a003d6f20d61f23e80a44fa3840310903417b60000957b54fb4a208c54749d6d006856b31356c56e56d0574de36804e318731084,
0x5506736837849d0503540003540697b60767b549d2b439e0723920a47b77b93327941b13e80ee7ba3ed0f01e93f55a113b4333972100c50a63c243300063c5a063b59f63a28f4331694330005a713d5a62945a57ba00008c0a06f27b9000332,
0x22d22d0001824fb4a23130a003d7bb0a414423a4a12b454705703131836804e1820004fa3840310903417bb0000767b549d2b449e02501c28f0314fa3120a47ba03d4ff0940a022d33246d0501b16ea3e816e1823c27741863ce3df0b0182000,
0x3926ea0a47b77b933246d1b13e80ee7610944e67b87ba2e50d20d10b03ce7b20003df52e1862e500028f29102622d00018222d4fb31364f08c1920ad6db3cb0c61820000767b52b449e31c02501c28f0314fa3122e50a403d46d4ff7b8094051,
0x1b402c02e2283e73253216ff2df00603402a1b13710013244a31710900781203f21cf43300002b0303221820001305fb6da6cd6c60291b06e22872df6fc5fd5fc3e70dc0da7b23495ab0380326a85024f94333541827b60767b549d2b4072,
0x4337bc7bd39e7be39c06006d37f7bd0000c50d13dc7be00007a05950206749d31c0530423696f633f0a43f71c24007bd00005c06a37f7bc00009e0a03f73f90de6a80000440343240906c62fa31105350200005c06a3736c600032232a02a7b6,
0x533687c20007c205506706935436831c70c05004204928f28d01a1362c37c20002fa1cf0507c10620617316e50b420b3be7c200037f3737037c10003f73920de09c3f97c000049d3110677bf0003704a30502c439131a13604928d4330006ff,
0x39e39c7be32700049d6c425a0497c425910b12733f34e04225900007b05906b2ad36800e05332749d4a506725a0492b80147c410b1271282d91280003613622317c40003704a31cf0506ee3872c425125013636128d0497c30004337bf7c2059,
0x1b16a83250440341712943283240106b00903f20dd7bd7c26af6ae6ad6ac7c312825932761f7c52516ee4d558f0616f67c50002512503612510000500733727c600062104962028d1362c500f13d2ab05a39e3827be06139c7c50007c0547072,
0x2946f23716136110506122bf2590003273490323320a03ea4fd0e01c23e90903894051e332700009d09e3727c63ea6f24fd0e03e90903897bc04e25103204531a32700028133213e1412be2510001827b61b402c02e2283e73212df00500602a,
0x2d6e232c0060312593200322280002287603701d504e7bd2280006ff06c7bd22800009e0a03303320326a80003ea3890e00903e97bd0000783276e200625903203333009d09e3727c63ea0530e031e3e906c0903893270002813320120100a0,
0x9c6f40315017c700007832703228133213e09c2590530503826ea6e50620c80c234b58e2513270003722a229f13725900033009d6f67c60536ea6e50c80c20af3c63c90b309c3bb38218706231e34b32700022849d48205a05b3273714f9050,
0x27e1362a00503200332813321417c800049d45f7c703231433203d09c5017bb03102d32c7c700033027e1362b91410126e22872527c70006ff7bc32749d45f06c37f06034b7c733027e1362b91410123322877113270000323143327a831803d,
0x18932c00013b0992b03f117a4d14d312d4d100036d29b36072b3e97b20001340807b27c50280291b02df6fc3e73e61b40d61721b16a83ea6f20e03e90902286973277601d50597c77c803233209c4fa38203106232c31302d03d7bb7c5000330,
0x3ee0f10f01e77b818a2280b40b34247c700052a53b1860aa39b2280003403fc1b73270001305fb4bf36028745f04e4e63845fd0384fb03408b5fc08e7b93472a61760db03625a23832c4a24a11447c700017501b3ec0eb4d134071f72070b3bf,
0x6c14e638403408b3476f20361760d94a13ea3e92283270eb09913b3ee2900f11e71bb7b818a1970b44207c70001306a84fb4a208e08c3923471440364a17c90000760622a76a80002df7b20537c73ea3e91f61e04e638408b3476f20eb327099,
0x6a84fb08e08c7b93471760d90db7cb7c90094bf36028725a31371f5fd2387b85fc29a04e2147cc7317227243c17cc0002371f24617217cc00005308229b5970095962877cb0003084820767ca00002a1b17c71770092ab29b0210200537c9734,
0x72d06b7b87ce00061108b6ce29401d13e2a906b31c6e525a15c2382395534d315e2380006136ce6126ce0006360675ff1de6352aa60063401528d14176e74239d1637cd61113e2946136123a739972d7ce00034772a25b07f7cd0005981305fb,
0x8b3476f20d93ea1f63fc2281bb7cf7d04fb4d30090052877ce00007606230f7d000018e18d39b54a52c0aa7cf0004a14a21444d300007a07b0534fb29b29c00917500501b2df2873ef3ea0381760db1f37ce31359903423834772a185186396,
0x19164f7210004ff7142624a66e07d10000720507c636d29a64e59428059364e0004a27cc3924d31440362c527b0225fd2b55fc7c70000720507c629b59405559336d3132a003c1372807cc00007305a7ca02a1b17c75fe0903400317cc7ce4fa,
0x1305fb08e08c7b91761b50d60d90db3477c70092873605fd0383135fc03d7bb64e6ea72130828058401b4b225c35635512312b11b2e47bb0005fa7955f94bf29a25a04e2142a601b7d12371f24584c911525c32c2d94614d20906e0721340,
0x2142372a637f45801b0901153ec4d14d100006706917c4ff12b00030828058401b4b225c35635512312b11b2e43550004a27c702a5fa5f92ab14139208b4d33470367c70006973136ea03c28072114417016e38239d0617c70002c52b7015721,
0x29c17c08b09906734772a3407222620007c70091750052df2873ef6e20381760d60db3555fa7955f94fa08b34703512b6ea4d14ff71417c0993407d11424a826204e36d71372a2620002626e026200029c7d104e7d10000611f236b2a725a04e,
0x3864e0000091750052873ef6a86e22b40381760d61f463059405562f59362e28001b28f0314fa31214264e03d4ff6ea1f216e4254130ab3550004fb7bb2620720505ac7c67cc5ad0091750052df2873ef6e20381760d60db3555fa7955f94fa,
0xaf3d67cc00059405559328164e3844fa38209003113034048802d64e00008b6f21761b51f464e6ea7bb2807210272f114201c1f24ff28f03d03131264e00003803c30f4e60310903407bb00072114414216e1705592f10000502f113048864e,
0x26207606235564e7ca6a829b02a1b11301730503823ea2aa08b0116f23472ac1f46ed0691f26ea7d17c745818a18d0c84245140c664e0003c13e20aa4580000d20d10b04257c70001851865424d10000dc0f02287cf7d10003e970b1890b2,
0x1b100917500501b2df3ef2877cb7b21760db1f35985fe0906f679528f3ea72d5a761108b4100e93a731324e5a606b5a52a929413e3a70006365ff6356006347392946136123a771566a3a700034772a7cd18518611239d72d3df1de0c066a72d,
0x6b2380004fb31359903b0342382380000373135996ce6ce00034736f03706b4fb2a92a814124e0000675ff49960001524e03771129434739d08b16674a52514174a0004fb28d14124e0005ab0327ce64e07a07b0590534fb7ca37229b29c02a,
0x34030808e05a3826ea09919e18751974a0000550670696970363204fa7c617c24e00007a07b05905329b29c00917500501b2df6e23ef2877cb7b23491760d60db1f35985fe0926f628f3ea7c603130674a24e61108b6ce2942387117457316e5,
0x2d33674a0006f21b50d934934724e74a64e7393200330314fb7ce34008e05a0900996ea3e919e1870eb5197ce00005007336d6f67390004fb7ca0363204d30500730097b26f67ce0003844fa09003134064e0000610721f23200330310364fb,
0x6f234726273932003103634030609905a6ea19e1874583c20d12620000721f232003103634030609905a6ea19e1875192620007ce08b4fa0330314fb08c74a05506706969724e2ac02a66a00902702029b71d24e00074729466a00038464e090,
0x56203ef28762217603762329462401d0197c42484b23532311221292ec35300032a02a02d26f26e00524e0000291b03a723824e0760622621b502a02d6f248227b08b05a1303822620003492620550697296a82ac00601129826200064e08b,
0x3ec6fb04f0e91b739771941f0ad39325c00034031809004f36d1230006e557c18a57b57a5785773a72ab2ad29b14104f4fe73119f3a70000091750052df2b63ef2870db1f318d41107f39d73139515504f29c3a70007ca48248327e306009175,
0x6130360356123a76486476466ce2ad29b04f25c14138538a0906ce00029829702625c0000091750052df2873ef0371760db1f34fe4a531408c1413ea29712303b25c1ec6ce04f73117043b53d18d0b739a6ce00036d6ce6ce0004ff09236d,
0x2ad29b29804f14146132c0006113531b16ce32c0091750052df2943ef2870191761f35fd28f6094d204f06b60829a7bf73c6075fc7455fb39339a7111897423af4d20002a946113e4d20002ad29b04f46114113e29232c00038538a090461,
0x39c1851970c458752d5870005ad1415ac2ab35300034961f4d26f23471760d90db1f332c0091750052870377ca4fe4a512303608e1413ea2976ce04f06b36d36f0926ce00073117055353d18d0b70b60b93e23c10d01850a939c3964391ec6ce,
0x52877d604f06b60836d36f4cf60709258e7d47d60007317d37d45ad08e5ac7d552a3c10b97d60001850a83967d500077425b7457d400018a18d41107f7d30002ad29b04f7313537747450b40b60b93df7d200007f3c40d20cd42b745000397,
0x7d900052a0b60b91503c33c40b70d00ce39a4376890f01e76884104ff6870e96863fa6851374424431001011c72c77d80005ad5ac7d552a0b40b60b97b83963c33c452e1910c40d05160924ff52f1e70eb4167d70006f23470d90db1f37d2009,
0x903fa7d800052a0b91503c352e3c42880b71f30ce0387d83ae18b7d80000d80d93ef7dd0000da0db3ef7dc0007d91f33ef0f07da52a52e0b97db0001850ab0a90a83e54374350d01ec3977da0007d81850ab0a907f0a84390b90e93da3fa090,
0x1f33ef0dc0f07da7da00007f4390b90e90f43da3fa0907df00007b07606264e30e02d7de00005506769749d2ac17700902002729b2ab0510664fe3182ad08c0313ea4fa7d80b40c70c83d57d80007d81850ab0a87da3973e50f00d03ef5181de,
0x7d80007d934934a02a0330316973187de7d90000327d87de4fe31831408c03103b03d3ea4fa6f402a7d90b40c70c83d57d90007da52a0b93c352e0b71761f339a5a65a57df13e2942951777d97d90006c44a20097df0001850ab0a90a87d57df,
0x74a06769702a03634031b0906423e96411de0e96403ef0f07e052a52e0b97e10000a90a84357e000007b05904f7ca29b02a0091236937da0006090316084fa34a60707b05904f06b0324fe7ca29b29c08c02a1b100900569373c28771271f39a,
0x7e44fe39d08c74a0550672ac49d16b17753b0b80b50b73e47e30000767de05149d05529b0097e400007b7da3187da0000317d84fa07b3984fe39d1850c408c52a3c30b87e300003203334a7e20007da4fa7e113008c4fe6a87de0557e10003ea,
0x73c4d20000321886ce1b51a952e7e500039d7d873139560804f0c00bb60729b29c3db3dc1660b13af7d900006769749d2ac02a00916b0202ad25c5283535ab7d80000767de7e449d0552aa2ac0207e40007e27e37d97e17d87e30007e37da392,
0x5ab2927d80007317d90597da04f03229b6ce0090056e23a70004fa74a03308e4fe7d90006090314fa0597d94d206769749d2ac02a0090202ad2aa25c6206214d20007e54fe7ca31408c02a1b103b0343ea4d26215ab6207d704f06b29b3a7009,
0xb87d80005a708b7d907a0694fa7de0330314fe74a08c7d90007e35ad61f7e44d27d87d905506769749d2ac02a0090202ad2aa5ac5ab25c0337e13187d90007d90597da7e57d900039d3a70550676977d849d2ac0360330090204fe2ad35313e,
0x4f0666207da58761f77476239d1850bb1973c14140b87da0007d864e07a0596ce5ab0327da4fe3147ca6097d66ce0000550670696971de6932ac0360090200274fa29929b2aa04f1f36210320666207da58761f77476239d1850bb1973c1414,
0x29a7ca04e7e47244113c118a7e40001850ab3a93941897e400039557019156f39836d04e4d200034009009936d38338637c3ee3f11301e76fd3187df04e1442b47d80000550670696971de6932ac0360090200274a129929b2aa1f3621032,
0x19f08e3c13c252a0b812300007a0611f27d80313127e40320373494e313008e08d2873853ee1770901bb1c04087d80004fe7df4d314400549f2b056b56c56e4d27e40b40b60b94583df39408e57037c56f7e40007e463062f62e41141e0a97e4,
0x34009009936d3833864e65a65a81234d203204534908e3ea3e90eb3ee5aa1e75a94ff7e31883c17244d200039539d1957e30007df31814404e49d12c0090574d234903c03d4ff4d200061f1412c32986206214d200012304f032731349188,
0x7d720b04e72636d6f67d700039539d7311920c05a039b5a10d33db72200034903d23a73158e5a05a123a0007d425b0f752a72209009938323a3ee1e723a00005912334932c0090052870374fe7df14414129732c0005ab0324fe3147ca7d6123,
0x31203b7237d703204534932064864764672639539d7310c05a05a13db3dc0cf0bf0ad5254213af08e5943ea5931ec4f22804ff13f7d700018819f7243c17260004fe7df7e44d314400549f2885fd5fc5fb3ea23a61f1412976215ab03d620722,
0x30e17700903732c7de4d234009036d38337c0510701306ea6a82b416d59413b59327d14417055726200003131249f03b0272805fa5f96a829b1306fe05122837c7cf0901bb3fc4d200005506912c2ac02732c0006ce7da7d84d260959f03132c,
0x13e0907447d90001d11d04105ad5ac5ab29229713e4fe7d71ae1af3975531997d900039d3985250c47d700034009032413008c36027133e02001801404928e4d20006cd24e0291b02627dc7dd7d96f21761b50d63475a57d707b0760621f449d,
0x8c13e7d82942951b00310277dc7dd3ef2881f315007f52a6ce0003471b502a3ef27b0d41d11730120107d22925ab7da00008c13e32529429502029203d0493147d80000090052877de00069300902702029b2ad2aa0667d93ef1761de2753ec,
0x7a07b0592ad29b05304f4617316ce4eb3180904e723a7da04419f7df32532b13002a26e4610001b01883ef3ec3c13bf0d60eb0ac0c04137df00008b08c13e23a32504404903429227b01223a0001b00337dd3ea3ec33a1ba23a0000400427da,
0x7211cf7a57311a620b0d23c37da00029b2ad0503922ab1416ce00006107238239205a2ab2ad13601226e27103423a00007606230e48813038207305a0703922aa49531964b13664a2b764964764639b39915e7df00033634013002a26e4eb000,
0x7da3ef1b52750102b81377c66ea72116e7a539d1a620b0d23c37da0000d57da7da00026e02a5fa32b5f903429b2710503922ab1367e100032523a7da29b6ce0505003920927da00059405a59327b2801730113fc27e0dd4001c24107396f66ea,
0x3d0493143a700029b2ad7d84fe38a0495a004e5a22ac49d0201770272973fc5a41cf1bd5a37dd23a1af1ae53d3dc0b97e500039d52816b23a0003fc4060d93fc0007e100613032523a7da29b2ad0500122ab7da00059405a59328001127e049,
0x48232972105a1423823a700008b3840904eb59f0400427df7da3a713008c6da26e4fe38a02a5fa32b5f903404929b30a27104e0612ac02002723a1372971af1ae3945241551993c53dc0a90ac3ae0ac0004e33250617e559459327b28001127e,
0x311303363ea0903844e13ec08b1ba3474e403605a4820ac0000ac3a77da02a27b1303250447df3340904eb0423292801372b82730103a700003f03d28027e0117df00034732b0447da0000760627d048830e1303254d504405134702a04b280,
0x7e700008b3475a50440403400900994e73ec3830eb5a63ee5a85aa1e75a94ff7e370e19539c0ad0ce42370e0006da27b5fa5f92ad32938409034004004203128802701f2957e600008b3470400363402880901443853290000760627d048830e,
0x29b2ad0500122ab7ea00028001127e03203d1c230970363062f62e7e90507c62a01377e90006ea72116e7a539d0cb0ce4217e90004e306170e38409033604004203133a7e77e82ad59459328027e01170e0000120102927e800003203d314,
0x506da2ab02070e0006a80510112ab7e90004613a71b07dc7dd3ef1b50d60ac7e61303ea70e7ea59405a5937eb34708b3843820900613360420317e933a7eb0000440404e434006109038436d3343ec08b0990500eb4ff6ea7e30c820b5197eb,
0x1ae1af39e04f7d90ac0001b00313ef3401de0903ec3a70000061301730100ac32c49f2750311b03403ef0901de3ec0ac00004f0ac3477e827508b6210321b06203183ef3ea61f0311f333a4101c20ac0000440400363253182970320ac0007ea,
0x4e47eb3407bc0416e56fe0c80c218d0af7d14243d20c67eb0000900994ff7a37342814f20127eb0002620301b402c02e7de7eb05506706969729b2ac02a7e92ad70e49d0270202ab0660ac28803634708b3a732b0342714d201827513e4fe23a,
0x16d6411202805576400381e931e4370310cc0bf3403d80907d100000929412601d06a29e31c70c03870c0000051303ea36b38205108b6ea6f21b50d61f43476fd7eb02c0444e47eb0007eb03528101201027f3a42be03d1447bc33d0907eb000,
0x6116f245852c0d61f47c71e61bf0eb40246100008b26203829834902208d29e7c66fe6ea19e1871ad3c27d90002804ff14226200034708b38208c70c7d17c608d3497e203828128001f0272947d10006ea79d28101f17049529464206a177027,
0x19e4613406e513b06a2b27d900003803d28002701c5844b24b32331226d12e42e40000314613400904610007d936b3822620382986fe02203129034013b7d90007d95010313400904617c608d34903828002701c28f7d90006ea19e1876e5612,
0x3828025f01c16e19d1a139a06a2b23961670a652d7ee00008b7ec28025f26201c14219d28f7c66e503106a31e2367ed0000383496d16ea31e03119e1871ad3403c20997ec0000517c636b08d6d10002810267d92e429802229e0516fe6ea031,
0x13002a26e7ef00002903024e7ee0006a82ac13001136b2aa0517eb0007eb6a84882b463059402c02d62f59362e7d16136fd7d90091753ef1760d61f47ed7ee0517c66d129d29e34903828025f1371561673945034240ab7d90006ea46150131e,
0x4fc05307270e7e16ce2ab38433e01606806404931e3193150436122956146156166ee2262252d94c921411f3647f100007806007530e7f20000061307160ac7f04e34fc05e02a7df3912c43240121362ad2b80567f10007ea05a7f000032532b,
0x3844910647f400026e02a5fa0343284fc5f961108b05307270e7e16ce38433e06404931a3156120426142956156166ee22534e4c921411f36434e00071607806013026e02a0344fc30a0697f30007f126e02a03432870327161108b7f20ac29b,
0x30c27b03102a4fc07a06931030a0347f500071637e02d0904fc37c0697f100024e1b402c02e7de7ef0447f17f30ac37034e0061307f41b502a7df3ef3240d50904063891cf7f40003284fc27508b0530727ea2c45940115932800424eb090139,
0x7f65f97f60002807f900901b2b17fa0002811442b468f4ee24a7f900038638a0907f80006fd4fe31431808c08e3497f609071f7f73953944580d27f60001891913983a925b7f70006ea7204580b00d14137200003835893ec3eb1e67f60007f2,
0x4fc1b502a02d3ef6f27de27b1b408b0061304e305e3912c401175328000c03f06e3343880907fc00007806006d7f11307f502c02d4fc07a0697f808c08e7b93473490d60377e70383180317f66ff0752a72b45940275932807fb0005017fa5fa,
0xeb1e03f11e00000424ea31509003203c33e8010003ea1e03ec59b09013659a33659903104204028429501f80000027b0061307f02c43ea0112807fe1b504b3ef6f21b408b4fa7ff0004f94fd0423360903343e91ba7fe00002c02d4f97fd000,
0x39d6e18020007f40281b07dc7dd7fb0ac3707fc0530723917fd7de7ff02a5fa4f95f91b47ea2ab2ad70e3ef7e61410221760648018023ec1e02bc3891163472951391e00008001e008d1e000059b09013659a4ea59903104028429501f802000,
0x6a6e564f18d0af51441e0bf7f400037f74c0907fc0006970550672ac0112982aa5ab0320380505ac6935ad1777db38232c08b3477db00004f37f3180900313fa6511de6f208b33c6560346554ff65413a6522a98027db0b40c83d07db000398,
0x56836b56956a8040003714fc4fd0530506ea80306a05c7ac7313891207f420b0c80d20900cb3c151f08c08d33e7af50031503b80300071564f6e50d10c50bc52739619d06c31c3190388030000ac7fd8000000530503826ea08b3476f20d67fc,
0x80734063b13a63a28e1761683ef4311e380800003103b33c8070002aa6e501516113f64050929f34952a64503831c18a6443ac6430a90a564158e36c09080600031b49d03617700976f02716b2992aa53b5ab5ac0b70b818e5ad3e4805000130,
0x34034980971f52a3933b81860c03da71f00036c3e908b0e933c80a34913f29702702571229871200062162061f80952a80a5a15a059f71c17716b53b80a0003404d11b780a0000b70b818e3e480900034731c08b0383496f613f6473b66460e9,
0x71580952a0a918541e3971890c739371c00005373371580952a07f1860ab1f31f76f253b08b0cf3e58060005981305970a27f808c08e7b93491f37d471200063c06c06b04f4822ac7153721b180429a5fc5fb3ea805806648808036712090092,
0x13f3e908b27e0e00e980d0316e133c2973971b70250cb78241f18980d00034013a2a82a928e6481760181686473ef29f6460f015f43680d00031431803b3091b10344ff0923e96e10e91b73970cb0c741f39318980c00005c7bc70a09080b000,
0x6206ea80d39d73134b06a49e31c6e516e19e49f80d00020b0c80d23c16e508b6dd80d00005971f7317123ea71180b71580d5ab0a11b171c5ad80c5ac0536e56f636c0b40c80c708b3d571c00080631431871c71c00034980c05329c3726f636c,
0x31e6e519e7400007c605009236c3e908b0e00e971f17680e2c149e2a574019501d01e17a71128c80e00013f27e29800917579516642233c18980e00049e7408073407400003ef4311e371f0002c149e2a57e301d01e17a74028c740000621038,
0x16b3147a81964ff7a80000e00e942181000080f0502a229c2a559401d01e59328180f00080c31459419559328080f00073305c7bc7f437c0907f400006c06a71564f0c00bc0bb74080e49d31b03731419549e02002727e49f03680e0006ea319,
0x7c680f0003ea7f471564f0c00bc0bb7a803880d61f8093e43da52a0cf60709053b3e91770dc3ef17680f7311200a90ad8107a800006c60849e49d6094cd28f7c601c6ea49f18780f00034980e7311203967110ce0ad80f8103e90900923db7c6,
0x13a80e00009013734048f03103d50180e00016f1702b57f400071564f0c00bc0bb7f406c2b480d08e08d7af7407c64fe31b6fd80d00034980903825f49e0bf16e3b280d0007311203960ce0ad80f3498093e441e0cf0d742a7f400008e08d7f8,
0x3401c81cc1051bc45210500041668668544343c4421018130000337ac5018120005004ff7ac7f600003203880e6ea3948110507f83187e708c7b90313470d67f680e00029d29e1568110000d245808b08c7af7f44a780e33d03d501031340494,
0x80e0003496f613f3e94991de6483ef80817503629829902580800080371c7a859813059780d68906a7311200c70ce0cb80e34908e08d80f6ea20b3960d245852e3c30c56880d60d052f6870eb7f68130ad4210f34371e66863ec685090443442,
0x6c06a04f7153713728046970551b12ac2a75fc5fb3ea8058085ab03831c03680e80952a1861cc18a3994520900993e933c0e980a8080003401853d13d20b145200041e0a541d1db1e31e53e90905de7423da5df42e0d11cc0005ad13f5ac2aa,
0x29c80e8140004fc6930550676c10202aa81400034980903852a1868064fc6936c117716b53b8060000533713728063980c50c41853e534009980600005c0587330534fc6930670092a77db0067db0005981305970824fc0550672a780a00063c,
0x80880a3ea7db71580661f81481505305b37137271829c6f669713f3e92aa1de3ef6f20dc1752980251682976f155503603116b4953404c81392558140004fc6936970550670092ac31b0200270362998150006215ab03862081405305b372718,
0x18f1ad3403b239b39e0900ce0bf0ca3d925500003203825f7db06c06a49e2a72b471505516e7b47db00080849e8067db0000677184fd7b438905003d1a109039633d71408c8080002a72b405502502701c3714fd2bc12103d02201628d806000,
0x49f16139b39919e81700016e7a57b481600069705503503650112b12b0005981305977db4fc0550672a77db0007db34908d08e7c62551206f10674fd3893150908021ae50033d03b7db0002a731e0550313156f100006c06a79d31e715500031,
0x1203893150900318023e90cb1ba39b39633c71408b81a0000320388171208188193714fd7b40501a13960c571471508b6dd81800006712b34731c08b6dd8190004fc6933180676c102703149f81800006c06a49e71531c12b3714fc0508162c3,
0xbf81d00063c06a71581581b6487c664709213f6463e90e91db1de3ef0dc1753fc29863b16863a71f81c00031e31903681b0003714fc4fd05081a63c06c06a31e71531903103534048209063b6303e963a62f0e00e91db62e41f41d0b581a000,
0x3ea3e91d51ec81041f0bf5e75e843f44020a20a0001055dd8147db3ea81834981a6970550678191b12ac81c12081e81d69381532c6dd34708b8180002aa81b01105c2a781e0007c60500927333e97151de18f3ef6f20dc08b53b0d30b13d041e,
0x2aa06662061f8153ea1f11ec3ef1f341008b7d445739d3950900bb58e1050005981305972a781500034908e3ea1f13ef1762980207532ac59359481400003819249e02702049f12c2c303163034031862f09063c5e362e38363b5e408c63a5e6,
0x4f905005a02e3917de7f02ab2ad7e627b1413293857e13290000560660682ac2aa0200110156e228728373b10500002c02d1b25fd5966cd24e1b07dc8008186ff07906f0750094fc31b0374fe81462103849e02010532c64f31420a800000059,
0x29c47801127e03230948573401025925900005905b65037104f7f838809c0904e77df32533a03303131820a00002e6cd6cd0004fc0793703293290000750ac37004e3291b502a02f27b7de1307f03880903844e708b7df6f23251b08140004fc,
0x36c2a12a413c18200049d05207637011106c6e245e13005c37c1110000291827ee12f7ee00007b05437125900020a7ef71607a07c2ad4e301205e2c420a0002597ef27e0110122ae7ef00081d0320497ef7ef00030931403c81d0000537ea733,
0x3656781c81f0516fe6ea03c14c49e52916e18650e50b08d81c00029d29e00d81f0006ea7b814c6121e652961154a0aa81a0000780723203786ea08d14c7b75291860ab0aa3ac3d95550be81c0003e636a1b01d27b63f91b481d00007b071054,
0x3e61b07b61b402c3f93211d202a4d981a0001305fb2876da6e25fd7fd32a5fc0781b081f3e76fc0510520dc5836ea2b433e14c00f5292940ab1876133cd6fe81a46769c81a00007606281d1306da6e22b432a00f1b02943e76fd0dc33233e566,
0x1404a482000007b07105433b18236c17600681c4fc4d907c05b0821b036929c05f7dd3e70186e50dc1b429f57c46d57757b39c57a16857852e55531a0a703251f33208d1b13e618200002a02d27b81c00000300412f1725652df11118281c81a,
0x2a476f2a505d05f00602531a2874a87a27540000780724f936d3847fd3916ea1b47de8200d51b01d282108a34711604063c1cf34063b09963a8224580d10d23c24340aa82300019c0c85548220003213f91b18210003e73ef08a1763472c4044,
0x1b402c0440403348251760063ef6da4882721d202105d8224997b88260004a48242ac49e5f97345fa27e4f514082500075628f6da01c0116f98240007547b64d91b402c8213e71d27540001b07dd3e73e61b41b133203203327e3495856fe754,
0x3ec3e70d608a62f70b62e8260008237545f808a1463470510526ea8261b08284f97fd3911b47de82082800082773403249e33e03d8287b808f19e49f34f02515e1402bf82800006a05c12031770f1917078280006fe74003106a31582700032a,
0x12058c3ef4775f88111e616c46d3d900258c00005282974082705d7fd48882a00003233e03d03c49e7566da2874bf4f95fd6305fc2b402501c22d4a47548238261752816d91b145b21682900034726078582300002201f2ba2bf06a7540003ef,
0x5d5fc6327b836c5fd6310af0c80c208a2873963e746d3cd1771e339c0cf42858c00025f81182c00050320b0aa3d982b0004f558c28717776f49949b06c17631503149c16916d55558c00002c5fd5fc29d29e29a14058549949b5fa06c1765f9,
0x2c103c15e27133e6f904901627282a0001b07dd58c0780724f97fd3911b48207de58c00058c05105f37082b82c81139c12039e0d30d10c519506a1ad3db4e836c09758c0005033940ab0aa3d982b0006ea82a37058c03233e03c82b19282c633,
0x58c6ea2c48286f901c2ba06a2bf7b815e82a0002a436a6e805d13c2bf82800005105f36a58c0008281305fb58c32a4d91b402c6da0510527567de27b7986ea48859305d81b82a0783918201d23f959508a5943472aa03502127282a0006e549e,
0x617382e0d51d23fa32709709934703619e0404588240d10d22805591b94e10003ef3e73e90d61f40eb08a7c734745819e82e00007205158c36d82b13029e2b48111207a506a2c145713c82d00082a02a02d81c7de00613033403f28001127e,
0xaf0c218d52a2280aa1770d73d170b13b22d8240006616607cf0d70dc1f53ef1f47c74580af65e70b65d3403ee0998240003272287cf09918d1e94580d10d23c25570aa7cf00003118734009709934719e4583c20d182e0001b402c7d04884e1,
0x4062b228f6076086098300003ef3e73ec0d61f40eb59542559416e59328082f00002a02d7de7d004b04c1a828075672114233308a45815e19e29481d0004e124e4e61b07dd3e982e7d06fe49f7ad82408a09781d3270d78240003476628247b8,
0x65d0dc0aa3ed5571f48330004580b00d10d282f0dc8320aa4133c21f20ee09940683300055754a1e98320000d61d43ed8310007b80af0c80c215e18d2be82f0dc17583041d4110ec0aa3ed5571f48300000d61b13ed2812800ec02602275601c,
0x31e34918708d3c281d00002c48813037d4e14e100007838481d8241304886a82b402c1b224e4e61b082e7ad6fe03883361108a13d0978347b86127ba6137562958330000af0c80c23c98340003476628306616608318330af0c818d65e82f411,
0x83082f00066166082f0af0c819e65e6fe49f65d0383ed3eb49e0d61f40eb16e42582f0004580b00d10d282f37d3e982e6fe49f0387cf16949e1770d701c70b28f82f0001308152b483116981d03849e82f75601c0dc28f70b3eb4041e982f000,
0x7d048882e13037d83500002a02d81c7d013004c37d3210970313427cf00082f02d81c7d004b1a849e45875601119e71d29415e82f0003476626fd33e4e124e1b07dd82f7d048882e13037d82f00059682f6e574019e03849f49e15e2be0116a8,
0x6ea83536d82b36a07813082c48829e29d03801649982a00083382f08a7cf4e124e1b07dd3e70dc83579d3321b16df2b44676e58366fe03849e02575601c7857ba2b238406a83500018718c5298360000af0c883446d5293cd097467384467000,
0x39649e09706d38482f00036d81182f06d7cf21082f00049e39c19582f00006d1f03970c50a60ba4193b71e67cf0003833476626616608350c865e55765d1f43ed8350004588320d28350006ea39e39405105f58c81113082d00082a07606282d,
0x5553321880d03cd18200036a81113082f00081a18282a4e782d82f4fc02a81c03f00613028011158c75602082811100007606249d30e37c17702c02d13024e2b41b002716d51683508a3e782f05179d3321b11898365296fe0ab0a61860383c9,
0x500bf0ad82f6335b405c45771508a0c018281a1b04d619619530081a0007dc7dd3e70dc1b47b68283e60d61b152e5553321880d03cd81a00059863259763159641e1721b127b8280001305b65b53341961953001b03e76df0dc1b40d61b152e,
0x28606c13c73129f0a91555035690003e61721b133227b48271106c73156a00013017356836a56a05c56936c71533408a1820d51b03fa7b64d450202a3003271951a50973d75020003e76df1b41721b17b629c33201103227e1820006ea39e394,
0x81f02c24e50200081a05305b5020a263305c36c71508a37b5691b07b64d64d470630002a03b1951a53403d70975690007dc7dd3e70dc1b47b656a59863208d59763159628700429c81c27b16b02734942a28803203103633e34003403c13a31c,
0x974d60000d51b04d605305050206a7311200ab0d20c80cb3c345839608a7b602c1991a675d50200071564f45d6e50d30c50bc0d60af0c83965571cf0de41f5020004d650205c36c71508a7b602c6da00427b0343007e31950ab5034d6000479,
0xdc46764206a1e66417311206400ab0d20ce3c34370d04670006e545d4670d64670004d663305c71536c0d30d10c508a3e70dc5550d63e663263142a4281e37313970ce4d60000a229e29d82b82c15639c1200d30d10c51951ad06a3db4e836c,
0x1b05557b61b519934082f00006c06a7407156e573431c49e19e16e49f5020005027dc7dd4d605305046771481a06c06a7156e50d30af0c856812f81c34719e49f16e15e2c14d60003e73cd0dc1e30b74285680007311203960cb81a00008a3e7,
0x7b81b82b7b81920c239682b0001113863850785694d613017382f36a05c71536c0d30d108a4670d553b14f2a22a513c5690003e76df0dc0d655546700005305050273112081a0ab0d20c87143b83c308a05c0d037d09782f7dc46782f0000d5,
0x3e70dc1b47b679407906d6ff7f20604e737c31b0371303322b481b16d7b85160c219239682f0003844e61117b80320af0c846d83433209902a1b17944f95371f479400032081b03333211100036d36c07906d7f208a4e731b02c02d0374fc332,
0x33e6470393917d082f0003e71b44e67b619211182f00082b05482f12f08a38305a0782aa48238402a34712c0358246a808f4f97fd14004028634013b82400000613082408f4f914004029034013b8240000618248240000d30aa0b2413467000,
0x82b00012f08a38305a2ac2aa7560112876a87fd82b00082438638507882400007407707082482f0797f24e738331b02c02d03708a4fc33207b81b39439b19282400036d05439439b64682f12f08a38305a2aa48264b02a81b64a347192649036,
0x12f08a24e38302c05a2aa48202a3470440367d008f1402722780068240007b61b402c3f98217981308210007dd82482b0790756ff06f38638331b0746e557c57b57a5785772be2c102082b00036d38505405105207082f82b3e70dc1b47947b6,
0x82271d39a16e8220002aa2ac01179400006907838f82f00005105f4d72f90445690000560660686ff7f22aa2ac02082b00056982b1b08240790756ff06f38638300408a24e02c30e0624fc02a81c32113082400036d3850540510520701d2821,
0x2a4d933b00012f5f808a24e1b402c82b33b56982f4d70524d682279438f0555690004d736e0440622f94d70001d24d682239b39e0cb0ca55782200026e6da5fa7565f92ac4d600000613033479405582203f03b34782504482200049e31c011,
0x6ff82b00482b0000d51b04d712f08a56924e07007105c06a02c8354d547913083500005105248830e00613007833479405582203f49e0112c32ba01c8350003471168220007b682102c1d233b1306da47900406281c4d94d70004d5321062,
0x7de82b83328748800475606205d06024e81c27b49e4fc81b7348295fb4e10001303347163e983312f1726df83300024e7941d36df5955945937cf49956903d05c75d30f03183300001101249e28103c03331e7cf0004992be032010281569,
0x3c49e25f01c46d28f8382be39939a16183900006a6121e66113eb5898380000051305b63e95b55b48377f17947cf0567cf00006d0787f17f10007946300551d36df59508a62f59434762e5937cf49956903d70b06a3177cf00012f1726df837,
0x1c22d83e00018d51b39a0b883d00005c06a2a72b41206f105503c03d31749e03175602501c34f2ba78582316239670719183c0000690784fc83b0000560796a84fc83a00000300412f1726ff49d3e73323e60785985972b400f2946130366fe,
0x81b0363e603c59508a34f59408f1402aa75400048233263008a75483d49f52a3cf1870a739b7540002a72b46307541b15fa81b5f95f83e65fb82984000083f03103b6fe49e03d82602501c34f17575428175400083e2c101f01a27d83f000756,
0x5283c1b402c3e73ef3ec82b12f5f808a1761b51de34783b4fc82204004406a8254a408f1305fb1404d649982983c0004e102d5fd59632a79d33e59959a59c7cf83983a83b83c7540556a883c0004fc2608405fc5fb3e959e59d7541b1593034,
0x18208a36e3ed1e66f300007b07136e08a3e71b424e18281c83a4fc08205b05f29c36982906c6f328776f0272a828813a03303134282900059680a3e61b13326f303731a6f30004822aa1b176f3e64bf8290001306df1823e91d3182000054051,
0x6fd58533e03d31782670b1e63eb8260004d62a72b429e05536e13c2a12c10254d60000061301823e908a65136e34736f0556971de32c6fd29c12c1b16ed3ef33e01c02c0dc28f24e3276904cd4d600005606683a7948250001b502a81c3ef697,
0x84000029c48212c02701c1b128f6907540006308268260004882a72b429e02c63005524e8263e746d0dc1e68398316d83eb52c54a3ee3e61dc0b10a708d5334e10005a713c5a65a529476f02729249e03883900059508a62f59434783162e593,
0x24e79d33e7cf2a72b429e6f105583982603d3478316fc3e77023176138388330007de4888331827944bd05583300005f4d606a1204e10061301823e908a6513476fd33e84030f6ed4d50316973172a445c03d58584000002c24e7540558262a4,
0x5f29e13c2a12a21760251685555060b10a716c0d03cd2943cb16f5ad1401df5ac2995ab8400008258408334d60624d936e08a3e71821b483827b28781b76f0322c333e02703c49e8330005fd79d5fc3325fb1b13e683800005c06a83302c,
0x2a43e982665129c01129803d3176900d61b13ef4656900003e718246d0dc1e629e29a6d85a713c5a65a529416c4370bf0ce3d97cf0008316d854a3ee3e60b10d008d3cb6d800036e08a6fc3e718246d0dc39a3998408400000bd0cb0ca3d9825,
0x14b50b5331b81ed4047080008296f383307607706c76c4fc4d98254657de4bd36e84008a1b43e746500005c7cf08a45c3476fd6ed33e27b28100601229803d3173100314bd00002c84005c7cf08a3476fd33e69029e29a826465000005006130,
0x3e903265133e65603d6553176548021b76527073976916910003ef3ed1e68290000607f183b1306e281c00484000046500412f1725658376ff6e26fc3e76c93e62876da0dc59859659729e00e29403733e33256656736908d34903c70825f825,
0x1de3ef3ed0dc1b40ec3fc53b2980990aa0a70cf5ab3e580e45c00005c06a8291760d68260551de29a3e91308260004fc4d945c2a46916fd12033e82569029a82627b6ed8260000051304bd3e969082665175469000005b08229c005130011298,
0x1b10366913e659681575400008a34782636e71536f0670556972ac03645c69159603781533e3e96566511de6553ef3ed6540dc0ec6523fc09972c55552e0aa0cf3d782600028728802769100002c6da28802769000000500613014f0113e952a,
0x3e659859729e4d613c06c76c2a22a131782517616803b8026fb55552e5175000ab0cf09908d3e54d600006705569775436929a1b105c3e631c08d34903203c33e4bd0003477544fc36e05c06a1e629a08212082546d6d86d80000670556972ac,
0x36929a5fc5fb3e61b10a13494f213f4d600005b8334d65fb4d600027b69103303103633e34003431706c49513c1392868410002a22a513c4e10005fd5965fc4d629e13c2a22a129417616816b5554d60003e93e61d38330000377a233e3321b1,
0x3344d565165605c65571565465269905569729c02a03401114f32730053b3bd03b03c0aa28e3d013a09736f4bd0004d969902a3216990007dc7dd4656f38263e71820dc1b424e6d84bd4fc4d605c06a0821208257cf4d60007154e18415fd4d6,
0x31b31c05305081e2aa7340203604d60000366910374fe05305012c2aa16e16139b4d60004bd0560660686ff29c2aa0204bd0004d60d51b083524e02c4bd81c26e4794d905c05529c69003634747b2fd13c0422720344d24bd0000061301733fa,
0x24e71439d1b402c08a0d227b7981713c33171998260000d80d92df7dd17783539d0d25555520d06d80000670556972ac02a4d60050061301737940110510506934fe17781e71505c30e02c0392984d600014f16b53b81e0002a76a805c7154d6,
0x2550000d70dc3ec59e59d46520b4113bf0af0c739e7cf0003d93d80cf4650000d80d92df7dd17783570d71582539b3990d10c65526d800006a12082539b3960c50a60c26d88267dc83c71439d08a0ce0d23e73c30dc1e60d04378260001b0835,
0xc85686f300034738c25527b0366912886f382539b3990c515e3962c106c6f300076c39e2c10d145815e6f300082546d3997cf00002c59603783d24e33e59959a59c7cf2553fa52a53b59e20b0cf59d3d825500059808d5977af50025531503b,
0x2286f300081c4fc0530508266d86f30d51b083524e7151b402c27b79859356859508a59434782203606c6912ac5680007cf82139e1200de0d30c51cf4280b50b73994220af56800083c7156f308a3e77cf0dc39e1200d30c51e34280b53990af,
0x24e71565102c3346566556546528260530503bd6d80004fc38f02a08a32182600083c3e971559e6f34fc0530503bd59d59c59a59933e3344756d800046520b3bd3c00b73bd0001b502a02d3ef3340dc1b403f24e28014f01127e0324fe053050,
0x39639b20b7140d252e08a0d63e66f30001b083524e39d02c4e305305039b20b3960d23c31991a675d3bd00082683c6f34fc0530501203bd8250bb3968260000d51b03fa24e59e02c3344e359905305059a3bd59c59d8260006d80d51b08353fa,
0x34903825f82514b50b3bd00005305b36929e70808d00e3492940a10320387a233e7b10677ae6c12226f30004bd6f30560660686ff2ac2aa0204bd0004d65681301736d805c06a82639c8253bd83c39d2550530506f36f30004fc4e302d255000,
0x13a69900083c1b07b68211b402c6da0de3f713032133402a03427800e14029404075d2bf2be06783c0007dc8376c96fc3e73e66e22876da5fb6935fd5fc6f35833325b25b13bd83c37b08d34903825f82539b50b14b14c2b583c00036929e08d,
0x365b137b08d3495ab03857e57d7b178825f82514b5333cb1b80d05406c90007b16d60677ae6c114271557301c80922d6fb3973a914b7b10000d51b08357b602c6da1303fa32133402a0345b26933275b105037b4d569930005c06703b77528f,
0x56756683c00070802a69981c0061302c433401103f2807b10000048372876990004f91b48207080008404bd00300412f1725b32df6ff83c57f6997dc8376c96fc3e73e66e22876da0dc5fb6935fd0505fc29e70800e00d2947a203733e3325b2,
0x2c43fa3340111402bc7ae8221163271392753bc00002a03f2807ae00028727b81c7984fc82211607c08a4bd03417133e33439739e04908d0c50a63153bc1990b03c33bc00031727204213c1402952c50274bd00000412f5652874d713037a321,
0x6883c2ab48257d14002a4f94fc1b407c6e33e73ef08a17634704412c03604031e29057e58058158239b39615b6e30001b07b127203534708a6e34d76e30000061302783340347b100069983c1b083c0007b10d51b083c24e1b43bc006130173,
0x32a0670551b00954828152ac1b13e93e61de72b08a29b7e934773003709500000412f17283735449d36837a3e74de6fc3e605005306208d7ad2b43e800f0ee2940363200387906c109582539b16e14c50e0950000690650647fd3917de3bc056,
0x7080000061303e93bc50e3912c47080110560682ac3bc0000670551de2ac29b3ef0117e91b42984fb24e0323bc0003704fc05050e0001b502a81c3ef6970061301b437033424e4837ae83301108a2c427f05103273073000002c02d1b25967fd,
0x39e0491ad31e83500017670d82517139b27214016c71d55516983500004e76c1168221714bd7300002ac05204e37a82208a3bc0007dd7303bc28727b7080670556a82ac37a69108a0363477080004f950e1b43913ef7081760560682c42ac020,
0x69323a3470200270362ab2880661301737b181e16f39c7e90003704fc50e0533918350061302c41402787b104432134708a3bc00028727b7985937308350560682ac8350000200272c57300003bc59459573049e8352c414027203417133e39c,
0x903347ae81e49d45e04e7080003893fc1e37e900028727b0040940000940a08246c96e30957de83c7080d51b024e1b47e91b502a81c6970061301733343fa7ae01127e2c46211b862040f61f0a00003bc06705569729b2ac7e937a70e2ad08a,
0x37f06220a7316ea0c87640007086970953343fa58c7df0e920a4e405c71564f0bc0c00bb76443671f3980c771f0000907bc3fc1e337f06273120a71512064f7420cb0c03e452e5ad6f61885ac0507535ab27e0950003710510504e305c7157e9,
0x71f0007bc38931c06c7640003ef6f23f00dc1b41f10f024e71f7647e909033403f7df7ae4e44ff01113a05c5692ba06c4e400069776409009733403f7df7ae4e44ff33a01113a06205c04c03127e56927d20a22834b1507640007bc3fc6e51e3,
0x7f831864f31408c1921911894573c809020a0000096fc6c85955f81e04e40001b502a02d7de09400613017371671f12f6993211b071f0004e40d51b032524e0447df33409033604271f7bc76431c2fd69745f31120a45d71f00010507906f311,
0x31b17702703720a2812800383494f208e75307431e7081631605571f91f43f020a00039b39919e7080001b15fa5f95f83e71f11f03f108d34920a09518d18a41e5291860a539620a0003933990bd18653009500018a1975293c81867e9000074,
0x8c0c254a5160001b15935833e71f04673e808d3498243405180c21850c54191e60f00950950000908244e70348240005955f87fb5946a85830003e78361f05013e80998240006f21f24675180c21850c54584130b06c90000756ff06f2a72b4,
0x9554a5955f87fb45f6c82b479d17716d02728128017003834931e08e08d1871ad55752f1f41f03ef54a0003e70dc1f054a08c7b90d66c90904e75163831e654a0003406c96c90007f833245f79d54a0004673e851608d0993497e2192701396,
0x6c80513a47fa16d8245183401850c50c25295084190ad1e639382400039e3948117fa0000957f808c7b908e3473490370387e72813183142800315017fa1447b72b02b51376e070719109500045f6c80512b429e02702128027e0380950006ea,
0x7f100002c1b232a1b07dc8240030046ff6d06c800d7f82b508c08e00f3473496c70377e71443185010318240004e420a54a5bd0951b15935833e71f03e808d3490325be5bf8247f87e731831408c0315010996c939e3941890bd1913c8824000,
0x1372d145708c82c00036b3ea0626c75955f88188180003e73e60dc1e30e03fc3e90906c700012f17281f3e65975988400006ea7406e503849e31c19e49f7a519d4ff50114282400084006d0600787f14fc13007a82409430a28703400432b7f5,
0x23622d23600009512f6c854a0003e73e60dc0d60e03e90907bc37f06271564f45d0bc0bb0ad6f63c80950005955f880006245f7d96c80007bc37f6e58240620c834b2d100006c06a8240507c637184081859808d59734929d7fa03849e82c25f,
0x6d13491330380322e449e26202701c50122d0312e400079d33228108c08e0261443473496132e446150146100012f6c86c80003ea54a3893714fd7bd0900503e63e96ea12f8031ba45f82479d82705c6dd33e0382b482e08b7f909913b49e009,
0x7d100012f80345f2b482779d7d103803d1a149e39602702583e19b7ed33c7d10006c86fc3e70dc46145f2e42b417281f0506ea79d14c33252908e0a63493961862e400080d7311e60c70ce0cb4370b10d03bb3cb20b80f46100045f6a82b4461,
0x45f0627d97d90007310c70ce0cb7fc05c6e539339a3b80500ad0c08103e90906f63da7fc0003827fc08b7fc00009402c5fd59682c1202365985fb5972e43893714fd0900506ea7d13e70dc46145f82782479d03d1a11e633e39608c0a60c252c,
0x63062f62e2e46ea0d35023db0902e40000507c62e423601028103303249f27e34901a01176f09228f49e33403b2e40002c129f1552360001b43ef0d62e427e62162061f3da3e40cf1a50b749e53b4cd1772e400001149e2a51a51804222e4000,
0x900990974fd3e96f274c34770f0eb19d0a651954a0002e43714fd0506ea0950903403897bc03106c6e549f15e2bf2c10112e40003e93341ba0950002e46c70951202e40005957d97fc06a71564f0bc0c00bb2e42e40001207fc7fc00006c482,
0x6c06a2ac2e46c88243710502e40002e42aa7940202872e40000503717d971564f0bc0c00bb54a0906f63da2e400045733409508b19533a31c03654a0007d10050061305b68373ea2e48045b50505b46ea38254a06c06a8247d100012037f54a,
0x83631e03849e02701c22d6c214250118b1a15293960a64610000507c66d129d7fa34983603849e1421375014e80344e800059512f6c880359445f8156c80003ea3e659512f5942e47fc45f7d93714fd3890500340907943342a782405c2e4000,
0x3490bc0c00bb7880323da0904e945708c78800045f06c7311200c70ce0cb82c05080f34969b6c239464f83605c30b80f0000ad8116338286c20006ea20b6e583652905c18b31082c00002c5fd59682c5fc1206c83e70dc46145f2b44e86ea79d,
0x80f05037129a29c7d963305c69163271564f63116b42a0bf39e5081877d90006ea80f2ac2aa02080f00045f06c12073181a0c76e505c2a67f415b2ae2b001480f0003e71b480f48805c7886ea6e58366912882c115e7880007c605f08d71564f,
0x5f949f2ac02778800006c34b1200ad0bf8103e90907423da3c30921883141951964ff2d10006ea5024e337c0907bc2d182406c50200005c06271564f0bc0c00bb0d33963db5020905020000797d11b15932e41305fb461699287177788595594,
0x6fc3e60d61721b16d728134927e1416d70006994e305c06271564f0bc0c00bb2d149d31b1774613e66c70d673155552e16b18849e3141954610005f878809481e49e1954e73140900330453403da3fc5011bc0921bb08b3ee4610005fa036,
0x5c2d100030e63305c71564f31b0c00bb03669149e1954e70903db3dc0b10bf8282d100045f06230e5020003ea50246102c2d149d0042e47a86c77317f87116d74610005957a87a800005f05136b2e400045f06c34b7f87116d759512f7a82d1,
0x5fc7a880d06a1207f873108c7b908e0c70cb0ce0d63df0d20b939441e0ad80d00045f49d2b402749e03834908e08d3720516fe6ea8244990311ad06a02134039c2b209082515b3967a80000945022d106c34b1207f80c70cb08c08e3476db6ed,
0x3e749e2c16311b41f101a3f01762d11e346134929808e0213862860906ec54541d0ad54500003203c3144610007f873108c08e72634931403c2d100002c5fd0375fc2b402749e2c103801f34928108e81b4fe0747a80004611305fb2d102c5fd,
0x3140900333dc31e6d71ec7d10003be1ec6d77d141e4210b67d10000a90be3c47d10000bd0bf4216d70006e520b0b40c73be3be0000740625026e537c18d09022834031e0312d10001305fb7a80945024881b178803603564f6335f849f691632,
0x796ff06f1f14fc17700431b3ef3e707b0591f35955f88004822ac03669181e39a39d0b452a07f2d10007d94fc80d0756ff06f17700400931b5453ea1f13ef3e70d65955f878848263062f62e2d164f8000947d139d0c00bb81e49e4617e34e7,
0x2c5fd59680484081871c7313e656a7111b140156a0004fc05980c49d31b1770044822ac1b103681e3e66915955f880080c00006c34b5453970cb0ce0c73930c00ad8103e90907423da3c380c18880c0000bb3b87460b431852a185545000075,
0xbb54a0906f658e54a00069128703103617776f16b34031c2aa53b0900991ad0b73d754a7ef00006c34b8187ef14f1b152a3e607f0ab0a91f31f741e6f253b08b0b13d581800069128703117716b34053b09013a0b40954932a93b86e0818000,
0x5085030007e31950a950350300002c5fd5965fc0a24fc05954a06c34b71271200049d81500454a0003ea2d180b25971580c05305b37237156a7de69929c8184821b13e67ef14f79452a54a07f0ab0a91f31f741e6f253b08b0b13d580b000395,
0x2597126990942871775034fc0597742a72ac05c69131b03671200006c34b7f808c08e7b93471f303576277439c5877450bb75d0b439377400005305b0a237129c63305c69163271503103303663116b34034742a09008c33e50331c34b0a90ce,
0x1de0eb4fd3ee1be3ee0004fc6930670551770044822ac1b10203e62aa5955f82e480030e05c31b71503681e6912d10000750796ff06f2d14fc00431b32c32c0007d180b1305fb7120750796ff06f4fc00431b0594828152ac036596691712000,
0x3117716b34053b0900b83e95551de5030007942aa2870207740000946973714fd05009509034038903131e0328175690428170007333ee0533ee00012f1723e67d100003581b31c03880b0005692810125690006dd7bc0970900996f23473e9,
0x59459356904004231c5870004880942870621b15933713e67565952ac5945870007158171b15933e65955942ac7740507c63718195030060115874950106fa17781e8190006fa29803203c73428d1376fa00003512c03614233a587000691287,
0x3134031509063c6c73e963b62f0e01db63a62e41d18f18d39a7ef00031c31a0385080001b15933e65955f88005942e46a880b4fd81700000580405079d79456905580b4fd8190007de8192e45877940554fd0950903403890316c731e595032,
0x921851861cc76245c00045f06c0673894fd7bd0905955f80958007bd00058702c8198176974823714fd4756300505087ef49e7bd5955f88006c781603170883f1616f97ef00049f31e81681600039c39a19d6c70003e66c77bd7bd00003831e,
0x412f80834729413900e2b27db0000457a280808e4f58080003ea32c2d17d13ee7bd7ef25905305b71537237129c4821b13e65955f88007de50300601114f52a45c49531c0106fa17781e45c00003503633a08b0991426f245c3404522971f3,
0x3070355014ff1428080006990944882ac05c6917740310330363a734034731b31c1b409008c7c633d08d03c3493a700045f06c7180674fc4fd38905005309076c7db09403503434708c82533e39b3961ae0c539d7db00002c5fd5967db5fc,
0x39d8097b057f57e57d6d614216e7834277625df5735de7b00002227b006a7b00002b400f2945a50377bd80834908d08e37b8080000380a149e0368088080007bd49e2c10382f43496d16f608d3057a37bd00001c22d03180803831e3496d17bd,
0x6a1e625f69c7b41a152c3960a669c00034750808c06a7b338933209012f33d6f103d7b30000553a702c5fd5965fc81554a00300412f1726fc3e70dc80825905337229e08d00e00d3492945ab0320380a15a549e6de03503608c7b91de1f37d4,
0x8c03263133e0903403890316912ac5945953e71e369c39c39a46d69c0001a019a39b39941d0af69c00002c5fd79d5fc2b47b303569c59512f5f88006f106a6c783f0316fe81603849e6f10006f180603849e6f10003e733208c08e34938c038,
0x28e73300031b4e305c7120006da09448800403405c31b31c05305b0424d970629c4d282b0001b07dc7dd7126365dd45c1305fb69c07582b07905659654a69c0007db7b03714fc4fd0500536f16990944881b159303503463305c34731a31c632,
0x31c04234009013973428f31928e05076f73400009448803405c33431c09004234082b00013008c6da09448800403405c31b31c04234009033e0493190504d92e07757064d24d200082b00613027571205305b7337752fd011042340090139734,
0x82b0004fc7f80677f800005308271805c2fa7e80003be03403d0943217e800612f27527e0112802ae0423401394944910670597ac3be0003340903407bc38904206734b2fd3110500533be3be0007334d271282b0062757347bc6dd097734000,
0x32b32a1b402c0447da3be07507906f31b69c00073445f06c3be13008c7986da0940045930342717f87e812017159559482b05c4d22fa80f0503be00071806705038931a09004933e4d20004792a605001480f06738909013933e295049042315,
0x2c1b25967fd03732a1b071f49d0040097f17a83ea3e67601d57a80001305fb8150570597a87a80005955f80ac7f100005a07379a7d17ca1b13e65955f80ac71f00059813081559700412f6fc3e73780dc61f08d08e79a79a00071f7f169c,
0x1b40443e74fd5955f80ac0ac0001057341303ea80f4fc7f13e76df1b41b11d548373400005a07371f80f0000941b15fa03669128849e2ac05a0575f94fc5022c15f805901f3e71b44fa3124a213d7e372673400032b32a0443be0007742ac71f,
0x941b10363e669131249e03b03c34034909008e38682b0002ac4827600270366df2887540007ce1306df3ea0d61b10e07606f26973e905b4717c809c0323327ce00075409448803503606269149e2ac05b50131203b03c3407ce0977ce000,
0x6fc5985972b482b56705556681f64e33205014409c08e6ea4a24f482e7ec31249e03d1424ff7ec00079a36805082b0007de6997340ac4f97f13e70dc7ce49d50275405505964e82b1306df0d61b16f25a709c5a633271504681e49f2c113d502,
0x7bb34908e08d3324fb3727a37bb0007608153e67ce00005505964e7543e60d61b16f233209c7540005981305972b475433228114475400003503631275449e7bb31e34973975400002701c02514228f4ff03b75400000412f5657d183749d54b,
0x4287540005957f159450e71f7ce0007dd3ef3e76991765957f150e2c471f5945930941300113ea49e7fe7fe0005a53be1b07dd50202c5967fd0377a87ec7f16fc7ce05505975464e49d7bb3e60d61b16f233209c7bb0005981305972b402749e,
0x7be0420dd39e31c55325905809c37a7ec00000300412f1725b383c27549d6da3215b209c00e1715b17b139c3680907420537be5247b100013008c09448879883c5936336326317ce1713f94d739c0de3f708d37277170d12039e0d91cf0c50d3,
0x71d7ec0007fe0d51b032b7547b17ec08b7f17ce3714fc50e59305371f09463000617362f2752c462e01001149e0423400901393843343fa49127d1ba1d31db63c40063b0df63a42041d1ae0b95277540003211b103417133439c0907423403fc,
0x7b10000047d149d82b05a7540001b402c7de7547ec12f7f180f4fc7ec0003e70d51b032b7ec13008c0944d703437a7037ec0003210347033343680903403fc59f0421cf31c49e37305d37a09c7ec10580f7e57ec00000300427549d6da00f011,
0x3ea7606ea1d579a0003477ce09c36876037a3e66df05148859679a7ce0007bb3477ec32a4f91b07dd7f17ce7603e66df08c37a6a800469949d59682b7ec00005905564e09734003149f31213d03b2942950277ce00012f7f17f100005a05731b,
0x3407e94587207c71f472000005a05775449d02754a6f23830d67b70900923403490310383122807e97b80744fb4d354a00009c0973324fb3401b10360743123207b818a1973c952920b54a0007603e654a82b82b00048830f30e1306df82e072,
0x3db3dd0d27bb0006f20d67b71f208d0993493400380312807e97bb4fb4d37bb0001f40517fa4587c77bb0006ea82e3123200387546f27200d67b714c08d0995290a61863c87200005a709c0975a68347b87540006f20d67b71f208d142099280,
0x79806105e1714fc39152707c08d39e0d20d10b03ce82b00032a4f91b006907a7f10617dc7dd64e6fc7ce5a579a59603782b7bb3e60d61b16f233209c7bb0001302b454a72007249d0040277bb5a709c0975a63324fb3400360513127fa4cf16d,
0x3fc2f81cf4fc50e39137307c7c36ce2aa05d57d31a57e58058158239939b3960c27c10000030042752870104337c36126166146157c30004d737a4d700082b3210343340903fc2f84d93891cf7c10000690612f87c11cf2f800013008c488094,
0x5fa5f970407031a57e58058158239939b0af0c214d41e3ad3d20cc70400038270405d06431a2b76ea57e15e58039958158270400013008c4880947e105d03433e31a0497c30003e70d51b032b3be7da6117c17b13684d709c08c321034334090,
0x39939b0af19c3ad0ac00032b3be7da08b7c37040d54d77b10704822aa31a03464b33464a0906493fc6471cf64639639939b0c270400038205d31a03d3340903fc3891cf4d70007dc7dd3ef3ea1760d60952752c40907e113657d340011042280,
0xaf15e3ad49f0b31874114d70004fd4d713008c48809405d81b03449503264a33e64909064734064603139939b49f15e4d70003ea38209505d09049531a34038964a03106464949f6ea64715e6463994d70000ac07005a48281b64a649647646,
0x13d01105e2c170400005405b04f38809009709533a03103331809500032532104412f24e0ac0007ec7bb1b402c7de7c159512f5f87f11e04fc50e3703910547041b07dd3ef1760d62c464b0ac34708b4d707005a49531a64a64964764639939b,
0x5805b31b5690005a50ac1b03ef6996f23f00dc1b44825a75a65697f10590553e64711d57044710003700955691d50566df47108b56900070400c4714fa28156906504b0100502e449e2c271581e56900008b09c3326fd04c03249f4f231e,
0x5697567f10556c57044fa74a03170400037070400c4fa28104b03101201028033674a2c429475681e09006539d39c3e90cb0ce0c70e943575600008b09c0973e63324060e004c0320ee3e930f33031e6fe09205005e73218852852539d0cf704,
0x7f000037004e38909009733400c4fa7ae0310113182c40507ae0000590953700950004d71b502a02d0947de00613017347170432532112f7f148224e7df3707b11b43343ef0900d53894061cf7040001b07dc3ef6996f23f00dc1b40f04827b1,
0x3892bc1398140001b502a02d0947de0061301737f01b03ef6996f23f01b44830958147ae7f10553e66c50e004e3e909033637f0310614a14fa31203f7df2622620000681d56df5955f881481400032532112f7f17df37033404e0903893887f0,
0x5f87f13293290008144c97f10673f91713850de39e0903f77be08d3c50a60ab0aa3dd8140003704fc50e04e73038909038533e4d20496123156140422766156166ee2234b73614c91194c90003ef3e71765957f127559437050e2ab2ad04e022,
0x9c13e3842b813683c0007f13e73210d40d51b103417133470309037a3683403fc09c04e59f0422f80dd7318140030042752df28713e4007457c214d0b91e73c47e020b1d07c20006ce7e581400013008c6da09479883c59303481406870337a,
0x4fc05383c0003297c283c7f13e73210d51b103417133439e0907be3fc39c2f87c200037050e04e38909033403403d09432131500612f0422c428001183c0000687c24fc50e05a39183c2ad7ea2ab0941410343852711367c200000383c2752c4,
0x20b4a61a618b41270e00083c7f105906707a3e737a1b47603e608c08e7b93491f35ab7d27b90003be32b32a7da1b46117c283c7f105906707a36837a05309c08c32103433431109061234061459f0427e57d8003004275615128616128000370,
0x57056f56e56c56b2a02b804e1447f87e60002ad37a1447e600009c09737a4fb34005703203364f34931219108d1895323e80ee7ea0003704f94fc50e04e1b43913ef3e71760d65955f87ff2c41e05fa5f92ad7ea70e0221417e67d780110576c,
0x1b17601d50e06f26c53e909c04e4fb7f80327c87ea0001300941b17e67ea09c0974fb34003203334931208d03403b3104ff0617ea0006f23471760366ed0617ea4fb4d37ea00072603273179204e7ea0007ea3470364a13127e605a05764f383,
0x14459782e2b72b539439e15609000070e6f23470d60373e64fb08e4d35470360314de34005709038370e00009c09737a4fb3400370390337033494a103b25202713d29570e0007de1281b07dc7dd6997b970e7f10673e71b464e7ea3ea3e60d6,
0x77de7ea00008313107d7c56cd7ee0a069c70445f2627ea02c1b25967fd32a7f10671b06fc7dc0907b90047d154b09000064e70e09009c0974fb3400370390333494a131225202713d03b2950900006f23470d60373e66df4a24fb5984d3,
0xd97be70d09137226200013008c7983858210de3f60923f826213d01f00f01a4f82b826e28f0437430176094f75345350611f27910c31532b23956081cf0cd6075432620002b701301728f2b50420614f72620000670550693684dd1791b17b9,
0x422b72850134da00003417128301301728f04254b1204da04e4da0000617912b204e54b00032d1b10341713f332439e0d917328301301728f0427040617912b204e70400039c70d4da7be09170400026232d4e21b10341710613f332439e39c,
0x6454b39e39c7be7040001ae1a652554b0001b117139e5270d10b03cc39c5350c30643972620006ea7041b11715270d20d10b03953cc0be7040003b513008c26e38500f1362b77040007b926270413008c7983858210de3f60924da26e33100f,
0x7b94da3b513008c79826e37a00f0572b764f1491535344da0001b103470336837a09c08c13e3843f32b82ad0d917300f7c05641360612c530a0724da0003f77c01d07c00004da3704a30503912c409d7042623b533113008c04228513938932e,
0x9e09b3f78210de07d00032b70470400004004428f2780130242b80830000760626ed4e232813008c4798211d27f10002df28713032d5051b10a00000082757044da3704a305005a5472c437a09c08c6ce32d1720343f3324173136283131000,
0x4a30503912c409e09d3be32b32813145f1d282108c14109c32d4e226203405d3844337040007b907d3b51307987040760624790511d23f908e3f732f3900a43f83311c170400008332827508c70482109e0de3f77040001b17f1083328275704,
0x3e70d40d57ea0a00087044334da4a354709e3be32b3281314da0007b90833282754da32b27813c4da0000740700774330624e230e13058f5477981d208e3f94330003704a33912c41d205a09e8214dd3be32b08e141034433324433000704370,
0x35443354734949d0324a23134fb56d3e60d61b17607761d50a43ea3ff09b0e23ed56d00059813008c5976d056b56c56e56d0573684de04e3187f70317784a156d00009e25208e3e63ea7601d543300006805606935437909d35400032a1b402c,
0x56d00870409e09d13158f08e3e63ea7601d558f00037a3854fb05a0570370330324974a129801f1362b858f0000680560693791310005473490324a24fb43303128f0133542b701f2962b60360574de7040000660563783540004fa4d3433000,
0x54734935439238b31b0380a40973311b10366df3122af7b80137e928f7b500009e09d1317b508e1113320381b14f73f87b70ee76139439b0bc0bd1863c57b50003e63ea6eb1d57b500049d7b575205a09d7604de6eb6df3f82b40ee790752000,
0x1eb6ea8364a131211175413d5a529656d0003463ed38b66265d1e966166065e2e50d20d10b04203c20a61110004fa3928360517fa1310001721b12817760240a400b39213005129e58f00036837805175200058f0740700770627ad7520087b5,
0x58f49d56d1721b17762800a438407d1372b756d0006df3f62b407d0a47764f73f856d7b70720ee6ea1111690a352e56d0004fa39203107222d49e01c07d00000858f6df3f656d7760a44fa39203105128f2a001358f0001310a44f73f87b70ee,
0x56d00007606256d61f09e09d58f07d1721b133103827f7ab05136d2a01367ab0007ad7ab2811417ab0003e66df3f808e0ee07d07d00005506937958f00007d7ab0517fa3727617b707d0006210386204f76ea7b776107d000349032038752055,
0x49d25200006705558f7604de0a483639e5245220cc56d00009e09d0a306758f0a30000a33e608e4fb25203200829856d0a30000d61721b13f03310e003827f0a325256d0080a300008e1413e92b81360a30004fb3850370331362964a12b801f,
0x5967b57ab0a33490320384a24fb43303156d31303d2527761b10363e634608c0a30000a439238409134109b1432520d67608313ed64f0e25703ff56f59813056e59756c29e56b0502af2520003e66df5985972b529e22d0503182af04e013,
0x33108c4fb0334a14fa31213d09703b2963410457ab0001d53e608e37a4fb38505a0570330324a12981362b82b601f2520000d67601d53f01d50003497040324a24fb43331302403103c03d28f0132a02b714401c3924a605006131830e04e704,
0x7040760627d04e203103328f0132a048d2b705101a29603633208e34939203c0a433170400070409e09d2527ab3e66df08e4fb3850330324a13123202981362b82a001f0502964892b66130450616124ff7e36117267040000d61b16f232d,
0x4da00034040603b7b73314ff0344da0000d61b16f233109703b34056d0001d505a0574f664f57056f56e56c56b2a004e38a0973477266f27317b70a30001340804da1b07dc7dd6fc3e70dc1b44f90a30a000870406758f0a409d4fa35456d704,
0x76139b3940bc0bd1863c57610004e63847b80973470364a17d079013b71900828f7900004da3490324fb31308c43303c3470310363403310910993844da00008d08e37a4fb3850330934fa3120a356d3f80ee4da0973477266f20457b74ff7e3,
0x34740b58922d16d54f5550be0d23d95890006097196087b85891e940458900003383633283600007273973900005a0730707604de37981b3f87b70320ee4067610934e638479003d7b80970043477c92ab0360081404a17d013b719290761000,
0x5893495477b71721b133177603c7d048848603101327a7b70003f83f60ee1c14f73310727b71316ea4061110977b700061f08e7617396ea5891b13320337ad7d05890003f80ee8364a14fa7d03123207ad07d03c3320934f77b740660713b097,
0x4a17d03120381b85896ea07d54f79008c83483658900034740b38b7e91e94580d20be4307900000aa0b252907d00054f8361f43f55570ec0ab42d5291898360004065550ec0be42d8360004a616439c7be7610000510722a029e464017589000,
0x4f67b708d3497525470325891b133208c3a483138b7b70003f658933208c40b0ec3a46ea39238b07d09982e1e954f5443120c20ba1b84584300d258900057f05157e36d2a081f29e57d0912817020173a43401440314fa3a4000131099340031,
0x8352720420eb0443404023450976e30003bc6e36e30000082c41402722bc03401327158900032b2624da00070d17132b2720931408352c400883500032a4f91b07dc7dd6fc3e777a0dc1307b70670554f658f36808d0503787b70004da076062,
0x28f1395890006e30670554f658f36808d0503786e30003704fc50e39108d08e3f83f937a0df5670566e332309426e0420080043402c428f0132716001b95ff5fe4020977da3471400442726e30005665654da0936e30085892c404e0641404f7,
0x27139e1364da7392c58353973a43bc0a073016d07d04e1cf82b49e54439c0971ad4f83bc0004796f606107d00053454f0b23a40001533950ab0cd3c43bc0000a60c53c583500030a4f64fe0617ac37204e4da00032309426e042008004340275,
0x5270d20be3953bc0003bc3f70de82108c7da3470400443402721432b813801701600d36d3840940a02ad1d00992c53f80e44da6ed6ea63306171416d63281a6311cf4283bc00005a0573834da00008d08e37a3850933be32b7da589034171703,
0x35c3e77ea1300d40d51b07983bc7f137050e3911d208e8217f10000760624f64884790500081d282108e08c7525473923477f104004426e34027200400d28f6cf13b7f10006e33bc4fc50e39108d08e37a38505a0936ea3be32b7da3a4589171,
0x3408b7e14f64fe30a04e54b0611205890006a80527b74f634508b08a7e13847b70000670694f605071f0087b73452756b008b08c08a7e132b03433e04981b6af6ae6ad6ac6ee2243644ad2143bc0000446ed2720620242ad7b70007b71b402c,
0x2713847e14f64fe31130a04e04938a1356e37c407d39221221d4aa1310001365892ab07d00024821c2542da6e30007c421225034c5890000527d04f603634508b08a7e13847b70003bc7b72ad58908c7da3471430442723bc00038508932b7da,
0x4f680f0087b72ad0242720440343452756b008b08c08a7e133e04981b6af6ae6ad6ac6ee2243644ad2147b70007d007003681b31c34503c08b08c08a7e132b33e0497b70007b72ad13108a0893473850441432721310003be32b7da03408b08c,
0x2716b008b08a01513638433e04954b31a6af6ae22539e5278350d139739c06422500006834e0080132756ad6ac6ee2262254f70423152214b62ec24c11f3612250000642253152d904221436336411f22500010534e34e0003bc131067069066,
0x8d08e2250522e13454be08b08a3847e17e10003be0441402722e10003456b008b08a7e132b0347c327133e00801301701504927531a0706af05d2bc6ae2b50646ad01f4f76ac0426ee2214b64be11c11d1102e14be0002ad022272044034345,
0x2229013b2250364f804e31564a64964764639639b15b7b70004be04e4f83052e164a5a76495a66477086462250003153040324be0004f830564a64964764639b19e1874583c20d12e100032a02c35c7ea13026e5fa5f929b7b74fc50e3912ab,
0x4f86fe30f08b64a05d38e64906464764639b3993960c27c30007b70527c35fa0365f96fe30f64a05d64964764639b3990af19c3ad7b700009427a0132b713b3844f80894fd05a07030570857e5825805817c30003850891364fd2b72b805a,
0x48030563364a63264963164764639b18752d4110b00b23c454f0cc7b70005a50400443407b782005a0682250707c370803658230558157e5802250002ad02229011c03622530582e64a39b6496466472250004f828913b11c0008204fd820,
0x16352d3961994be00063005a62f62e34e20b5253981a60a639e3bc00082005a2ad4be02203128910516317039b1310005253981991050004f803134027a1392961777b763005a62f4fd62e34e20b18752539e1a62d900052d4111a60b73c534e,
0x2964961773bc66416016366354f5575250cc0c30f83981310643853951360be3c418755a0f14542031fb2402c91fb0004404411082071074544540004f739d1a513100039b18718c52d3ac4110cc0b73c53bc0002d904e1313bc2ad4be10520b,
0x1a639b8351080003892bc1392961778202073960a683552d1a610800016016354f5253980c320700052439e1a68200008201fb04e0683851362b701f2961772c95251053982900c315b54f39b1601fb00016317039b2c90004f8031340290139,
0x221fb0341084f83bc03103358266416334033e5816635251311365801a628357e17716031581b54f5576840640c30f86833954866820bc0be6333c552763218763155a4280f168145468010800004e1080683851362b72832c9177525398207,
0x29b29e4880550172a04be0007fd3704f94fc50e3913387ea1b466508d08e1303ef1760d62c464b57d22534508b08a1080524f80313404be4fd82018752d34e1a60b052750e00005a07031949664a13964927a6473bc6464be0004be5fa5f92ad,
0x4e27843fe82e69f7ad3ef1770d70f43204a169e2811f458417069d1444b355446326851242118e4be0000740500724be10808936d05529b29a0051080002e43726d113034929a29e05559436d29d59301713709428003810800002c35c7ea130,
0x41152d4b34af2667900002d90d30d154f3c33c40cc2d90003c51961fb34529631916d6425576411f41e96403f042d1ba2d900061319e81d3936116121fb0001750073ef3550d66fe18752d4110b73c552f0cc1f25212250000050061303ea382,
0x2d90004b02d32111fb00024b24c2672ef2ef00049a0221362b548d02601f1702d91770d70dc29641152d0b73c51fb1962d900031232003d8360003387d009403103382e18700834027a28139238413508e6cf48601a17003d2d91770d70dc584,
0x24b2674c326700083603103382e18734000b39238408d08e2257902812d903803d48d1361352c522d02601f17017773016d28054f5570241531f42b23ef6f25553f063c0d10f01c263b52f63a0ee5864280e042d18d2ef1fb21924821a364,
0x221362b548d02601f17029015b01c1fb5a519e81d5a75a67083930bd0bc3c51fb00081d3c10d181d00034529631917716d64254f5576411f41e96403ef5553f00d10be52f42d0ee1b90e04284f72671fb2544c34c52341fb00046246a21a1fb,
0x3476f219e1f25197900006117902ef2961777302800242b529017016d15b5571f43ef52e0d152f0ee42818e2673966aa6a96a76a646a21423721a2d423700009448a02456d00013901e29079000061319e6127083930bd0bc3c52ef00049a,
0x735522500000b39208d2f10002257904fa7d03204a108b7ad0383476f22814f71760d61f41f21441702f140c4675592800c50243dd42013b1bb29079000003103382e18734028100b3923846ab08e1fb56d0384f77902370230262b4790,
0x63005559462f6ea59362e4be79029d29e0160174f22c309435503203828128002601f02701c5844b34b21222da6d411b3567900002d97902f108b82e0993476f27d03206fd0d61f40382254a12811421441702800244a61f24674253dd0c5790,
0x4be0004677c73e23db0c22d90001f20eb76151d18e1924144be00020b7240c84583550003ea7843fe37f0f412b3127cc09238b4095a65aa1bb5a85a94d13c152d52a0d20b018e4204210c312b00006412b1de7613ec51209218e18d3de12b000,
0x29b4832ab6ed0360357a34fa4a11f24677c72d940c3e213b18d0af0c241d1bb29028f0217a300031e30503612b0002f109908b82e3403476f27d03205a56fd0d61f40382254832ab4a103514212b7c908d2d91f24a676101602251d28c1864be,
0x4160341b92904f701a2672372484c54c32344c500045646346210a2370000b70cc3c542500029628f1397c900033e13628c48d02263667f2b563567e01f17063467d29617716d5571e941667c67b43c43e2082250003476f21760d61f412b225,
0xcc7900003476f212b6ed1de18618e4142250004be7a308b00b3924f813008e0310331876a83400070084832ab1b103618c57d4117c91777300212b516d54f4253ad4123c35820b60b50be5815574135801f40ee57e3f081b0f0642641640225,
0x8d55738e1f61f53f17900003ea3fe1f67a30000050076a84c50004837ca0077ca00022508b34738b12b58157e58022500000b3921305816a858000757e48381b2250002ab2aa0077eb0007904c56ea39b39e0690bd7eb00748322508b524522,
0x82d39e0691624a658b4be00038b22509f14058239b3990af0c80c218d3ab41141d0aa3dd5a109913b5a038e59f1e429040c1760ec3ef22500079005a0707eb57d22558239b3990af0c83ad0b34c54831b14111870aa4fa08b6f238b1f47a308e,
0x4c512b57d4831b10360354fa7d04a10382250704be0232d420b1860a639646a1e91e14202d40003ed3eb1f40eb2d940c09946a00041118e18d3ac4583bf0be2d40000b00af45802300018e1924113bf0af1fb0003fe52a1f518d51951900039b,
0x46a4111fb18d3994583bf1e90d17c70be3c251d42108d0f33fe1fb00020b1860a60aa39622546a82a41d42018d1e939982a0001e10ec1bb38b3ef34009f1f482a5570071774a122d13b82a0000d60d78313ef40d7b80ec18d4282250007eb,
0x63005505a62f6ea62e82e18719e2f152d4113c20b71fb00079008a0893472d463005505a59462f6ea38436d4e66fd59362e82e7d032083603882a1fb0d60d78313ef40d3fe38b1750ec13009f2814a140683002602413b6072b229060860982a,
0x4883401fb61108b08a08c3922f12d418752d79063005559462f2ef59362e7c927a4111770134256cf54f16d7900007eb3020363bc18c7c94111771600b655779000039b5245226460cc64739e64905a0707eb30264b81b64a2d4000347036480,
0x4e05a2a06f601706129e1080004fa4fb03382a0001fb02c7ad3084fa4fb03103608c3407843fe3ef1771767c91fb0003387ea1302ad2ab29b13604e2b717073139806115b2a61fb0000760624f610882a1b402c35c3ef7d01301760d61f4031,
0x366ce0090077472941fb0000673840921fb63059462f59362e10802c4fa82a0311872ef08c3407843fe3ef1771767c91080003387ea13008c09482a1b43ef0d610852d4114250b75503c51f20d039d54f0b60f342110800020b0a60aa398528,
0x52d7ea27a0941760d60137c94112b717742516d54f2ef00038178452a06152d4250b75218300007eb64b1fb1b402c35c3ef52d13008d1760d63bc7c928f6da2ef12b03601306928330703c3bc0001777b718c3bc41116042554f3bc00030882a,
0x4f64f85220310330cc0c339e05a7a37eb1fb08d64b1b402c64a3ef7ea30581b2ad6421636411313986400691f23943f10bc1e74542032044434540001084f64f80310331873403bc63005559462f38459362e0922ef83013008c82a1b402c3ef,
0x6476636494540673846ea3940920bd0bc3c520b0a718639d2042033387ea08c29b82a04e1b43983ef0c31f255066500002c7ad3084fa82a03603108c3407843fe3ef1771767c920300059405a59352808c35c3383fe4f27ad1771414a5204000,
0x5243942034892a630c48b1770271390420401052951887241653c454f0d04540006330616327d76311887244113c40ad2030004fa82a03103308c3407ca7843fe0363ef1771767c92040004f65220730cc39e3c50003926652ef39b524646664,
0x17628f7473407c913561361229f2b60504540002041b402c35c3ef7ea13008c0d62ad29b0504f64fe06704e03338a4542ef1880aa5282ef00052d2ef1057241703c41a616f2892ef00030c0612037d77787242b72883c40170131a62862ef000,
0xd62044f834e4fe05a0500722a03720171372a534e00079973909234e1885255283950cf39d0611f25500c315339829d04e34e00052d41134e0b30b75014130571f239a34e0000310333404fe0910727c620400035c7843fe4fa3ef177031033,
0x1876324116312e10003042ab04e64b2e12e10006360670690551de59a6353053027eb59963463364b2836321776317b741476e20b13176e0003853ec1de45400061108b08a6652ef63005559462f38459362e45413008c82a1b402c3ef7ea094,
0x30c7d706111c0002ab02228611c28906704e7782c952539819c0bb0c33e111c00005559459309427a0132b82b72a002413b77811c50104e05a4fe30c2032030000330362044fe09427a01376e2b82b72a013b3922e163005a62f56d6ea62e633,
0x27a0132b72a013b2e13920506ce0002ad29b2e16ce0502ab20303303682e48030439b06104e16339d3093051a06ce0004f606704e30c3180617267312e10002ab39202214428920300045459b0890912e12032ad29b11c0504f64fe06704e726,
0x52a7240b33c12030000a80a90ab42139418930500073139539d5a01890c05a16d73dc2030000330320373207ea4a14832ad29b1b10504f62e106704e31277872639819111c0001b402c35c0400443ef7ea1303400d611c08e6ce055594593094,
0x7130670691de69317c3ec7c608917c00031272305007373907229a7b234929c59708901b59828f72a7137130004f672328f31801b04e29c29a06172300059f7e45970615987233fe20308909f3ec3497cc70b3941897230003ea0f420330552d,
0x34939220382e11c00011c4fb3081b10364fa4330091750050077de3ef59617617c3200387133122030233553af72306129a2a704e3982a615917c00039b39419220300073139539d1893af1662ac29c04e7230000670696c112c58b713000,
0x890916f217652c63913563828f6371776353fe40b63413008e1bf39527a3497d452c0002a000900528f29d01b0190612a237205752c0000504f631804e11c00011c08e09f3fe17730582e18719e3ff52c1bf3050006ea2037a34f24a5141305,
0x320373494f23387ea73908e4a14f63850891366f22a02b80d604e7787262e139819172600032003203c2034fb4330091750073ef2801760d601b35528f39559f1917223981f25a04675a13db0d10be4233050000310333404fb31330511c36d,
0x59512f5f87e11b07dc7dd50e79034e3476ce17c63005559462f59362e52c4fa3123057264fb4330091750077de3ef1760d645434903c28001b28f7e411225b41141e0a97900007392e14a54540005ad1415ac4f25ab2e10000610727e47e4000,
0x72d45400013408036837937a6fc76005004f09d0a43e649d3493f679908c6686631dc4a231866703166666452b33c6356344545361654143de0b445400039d3987140c43e545400060050a5ff5fe80252b53652b00005407b3707040007047f1,
0x37272d0912380001b402c7ea7b21340800a03e70081741b07b90017b900083c0590674f605336829b12f7b200032a4f91b00590677dc7dd4544f605336812f29b29c0091750077de01b7b23ef3606976f60891760d61f311e3497c628f08b099,
0x37a5ab08912f3be32b7da29b26e03474458930a2713116e31352380006367b932a4f91b005907a0677dc7dd23808058f09d3783544547b90007b24f60091750076fc7de72b0533ef3ec12f1760d61f308929c3606973ff23801b7a308b28f6f6,
0x341362717b200037812f29b2ab2ad26e04f05302273127216304403451e3963453140c308b0493e33481af72d00037840f12f0e429b2ab2ad26e04f05302273127216304403451e39630a3110c10c30c41d74384540005ad73908e5ac4f6385,
0x2a63b01390b13c416a4624c37c423126424c46326400024824b2544624620000d41b032a1b402c35c7ea1307987b223872b12f29b2ad26e1d01d140e08b7da3470890353852721437da0003683f71d072b00072d08e38537a08912f32b2ab26e,
0x121417314f638538a4fe16308909213665903318803239648d65803465726433828917001f0262383476f219f1f33c13c20b80cd42b2380006114627b261319f6123992380004c37c423123524c3587b2000596037190711345411598189597,
0x3ef5961760d61f36c459808e7cb5974fe29a03704f34529638a2a61396c40003fe3ff08b3470374fb30831309f7957233ea7d30f46e506b72a0536c43181411446092971236c400036d6f629c72a1e77e072a0004832ab29b2ad1b102204f053,
0x29c1127cd7cd0001305fb08c3470362387ea29b4a22ab04f02273128916314417039651e3e30c32380005fd5fc29a08204f3187317d57f725b4144111b818a4096e53bf1e80897d42380006c476037a3f308e6c400012f2380091750050077de,
0x12f29b04f7317d208914345728966114417066012e23840e5511b80cd3eb3c165d65e3eb0001f31e83ed2380007d26f21f37d20006c434937803212f4fb3083131b10342383387843ef1f33ff08b7cd04f05373131825b7d552a7cd00029b,
0x3e73683f60dc04f11c5b040b7315af1bb0f025b75e7194153de0a966000008c09c7843ff3ef1f36620007ea3384a213008c3476620363eb3e73683f60dc04f5b07315af66128814417012e3e35290cd18a3c13eb0000241652893a41443e3661,
0x3495ab0325ac4fb3083135ae1b10343eb59666234766012f7d404f11c73160925b6c45985977f77d67d20894572387d307f3bf7d60001750073ef7d61f30897d307f3bf7d600052a53a0a96c400029b36d29c1751120893ef7d41f37d4000,
0x2ad48d1b16604112646b21896b14147c41b724824b25435d4632313eb00039d5255280cf2380007ea3384832ad29b1b104f7311887d46606b26b17c424824b4564632133eb00029825c00866000061319f61239339a0c03c33c40b70ad4117d4,
0x2643387843fe6c47113ef0b40b94fb1f33c145809f0a93ea4390f426400008e08d38537a4fe08919f1886f23c13c21f30d20b80cd42b26400061166238537a4fe08912f0333eb59603723871118819059813059729a04f7442a61352af009483,
0x3854fe38a0913eb03318852d4257451a60ce16f2895511704250000b94253c45511a616f17028942500026e32b03454b30a7456336316323eb00032a7cd6487d65ad6b56477395ac6b46464f65ab6b33eb34726473104f06b36d36f092264000,
0x1347450000d47dc7da0007fd3700a00530084a383c00005907a36873104f26400083c05907a7da7dc7dd2641b402c35c3ef3e77ea1300d61f312f2ad29b04f05373142534704030c31863319f63263107f4113c10230cd42b42500066208b08a,
0x1b07983eb45405905b05837074504f02a79b26e0940030042c22bb00e01327248e03d03f32f32308d3eb00008012f42526e02a3eb0007b637a3eb07a45408e35c3b579b1342df56400845400045472b45400074579b08e39172b3eb00083c425,
0x2c7ea08305905b37074504f1d102a79b13079826e0940030044892bb6330136322b863116542b53442a0b208300036837a1d145408379b13008e79872b3780830004253281340a000808308300009c08c3ff4540000d80d91731b27dd7ea0d5,
0x65008c4fe1881a952e7450001342c22bb0132b848e15f03f39333119409d0a452e32f12e3230004257451340590a036837a76004f0536df3f308e3f63783496636680327e76673184a56660310241656642891441703e37450000d51b07b61b4,
0x52e7600000833e76fc1b47b674502d5967fd42505936837a7604de04f0533f359808c08e5973493783f666803246125b6636673133186661b80846644140a95365343de0a418a3467600007451b502a79b4de13005905b05809437000804f323,
0x72b08400005905b0583702c204f00e7102bb27201328303f03d33132f09d08400008012f73e13026e1b03ef1b448305905b65008c4fe1881a952e3eb0003eb76008012f4251b502a02d73e7ea13026e1b03ef1b448305905b65008c4fe1881a9,
0x7607b91b502a02d7ea3eb79b1300940080843ef1b47b64de05905b05805637004f46165008c4fe1881a952e4610001342c22bb0136f028360003f5ff3315fe09d0a432f7e212e4fb31808c50a3bf4610001b07b626e7981b400408437a08e378,
0x81b03ef1b44833eb7604fb28108c08e4336f203108927a0133680553842b71443eb00037039111c3680001881a952e7600003eb0550760627d04f604c05a2810242b529e1700516ea3eb0003700512c420b52e1a90d228139b1633eb000704,
0x1b400472b32333108d32f3f60de3f908c3260553703911d032600008327204404903d3453142713260a413739205007247e32600003f04227128501332300037a08e37872b72b0000170242b80830000550674dd74500008012f73e13009426e,
0x2c408d64b33104b6fe30f64a05d64964764639b3990c85640003263ef1b47b64de7604fb4a208e43302416532f03104b33172b0553703913680500a431812e04e52e5220d272b00031303d2860132b71707781441923e372b0001b07b626e798,
0x2d7ea3eb79b13009400872b5647450760627d04dd30e04c04b05a33108d7d67c00dc1b47b63321b003108c3ed0ec4061340a42853920130512a07c00003e71b07984790517c06ea2f10d20c80a44587c00000990913847d6000370051052391,
0x4830550563700510523912c44f608e08d64b7c304c03134228127a0242d409756452252439e0cc2d40001a818752e56400034540b6f20ec0f00895642b513b2d41a819e4582d400063305d63270863182542939e4150a65640004617901b502a,
0x7d030e56405a7fa6ea05172b00008e08d33233104c03f3127c30002d479b7451303700940510520083912c408e08d64b33104b4f86fe30f64a05d64964764639b3998340c209739638e0642d400008012f73e13009426e0081b07dd3ef0dc1b4,
0xc24066463965a113b5a027a59f70400079b1300943eb1b07b626e7981b400432333108d7523f60de3f908c4613703910517520000760627d030e47905a0516ea3901a80a434545819e4610003ef1b47b64de7c372b3703910513eb000076062,
0x7b900005974506708012f4f629b0534250007b942513408083c26483c0007047901b502a02d7ea2d475208012f73e13009426e0081b03ef0dc1b448372b3700510523912c44f664b05a6ea5644fa3123204a130f08b64a05d40b6497b80ec647,
0xc10c306549a3997527b900079b1300940080843ef0dc1b47b64de0580567b908e08d4fb5257d73310320c10c306503f49a3997521342bb2830137b900045e54f16075200032f3910320654fb4a231808c0248026502bc59b13401359a283599,
0x1f80002bb48901305e28339103f08d33172b00008012f73e38813026e1b03ef0dc1b454f48365008c08b08a5253850d00918355505511f875200042537004f0533987b908012f73e13009426e0081b03ef0dc1b448305865008c4fb5257d7032,
0x1923ed2e53e40ec0f00b30c14292e500083c1b502a02d7ea7b93951f805907a26473112f04f29b26400037004f0537313980bb0ba75279b1300940080843ef0dc1b47b64de72b13438854f65008c0974fb5253857e20d00910938355505511f8,
0x33136831839e0a404e5225240cc4330003952e508012f73e13026e1b03ef0dc1b44831f808c08e6f20894da4e619452e5550a70aa3df3e439e0c61f800038582a08908b6f21f800079b1300943267dd3ef1b47b67c332f77b0324fb31308c194,
0x8020c40c536827a52404c13b4a17900004fb04c03232005006523832600079b7451303700943267dd3ef0dc1b47b64de05643308e08d4fb52533104c03232005006539d2380cf0b71a709e42a5270cc43300032f3910320504fb43304b031564,
0x26f00326400002a79b73e12f02926f32600005407b47c2a302900373e29b4fc05b4330006cd7ee7da7c07042647901b502a02d7ea1f843308012f73e13026e1b03ef0dc1b448305537032608c08e6f23ed3910890ec0500654064f639d063398,
0x370963287b900036873f04a08909a3863471430372722e500031831303a3680005051b233837070473b03403a27234014309837b7c000032431327173f04a13827270400006758f2ac09801833627403a37000005905b4fc1f800002902b277,
0x3e93ed3fe59e5aa17759d5a94923bf15a0a55217520000d572b40b1d783c00073116a2e53381b27b972b52e0ab0a975231831373d08909a09f34783c7520001900373d432808b7520000d40d53fe72b00052e3e90a81b73df71983c0004fe38a,
0x7d36c40b60b93df7d30003531415ab66035300052a52e0b97c000027747c17600300600804f05326f2ad4fc1b107a7c07520674f63802ac1b301827459903473d03a59a08909a31834059c34738d0985a50375a62725a80222ab0666e083c735,
0x45f4f674105a08b2e477a31e1740382803311427520004331f87520281b03381b27d148329b2ad1b104f0533e64fc4f607a0677317114fe3180313537d308b34812e7c00db1f34547d30003477d37c03ed0a80a91bb3de7197d30000db1f3,
0x2032e500039563419139804e2a063963863763537c3e90611b70e00e939d53941f0b57e200005a5013828361ba0610503e96f62e500050577a0d71d50e01743fa43305531203b33128009214232f50103d1d50004a04fc3710260504a27ad433,
0x1461d50006ea4f382e0384a183613b02628f2907300242801d500009609a3403ea0314a17521d562f08b62e7412e54fc43305a2e50000553122e579934828103d77850119119205a1ee3da7e26c40b92e50002e57e27114fe2817532e1170660,
0x31202603b43362f62e2660891463e958c6fe38b70b8312660003ea36b2e46fe6ea38b1708312660db1743ed2801bb1421112660003fe1770f45844094b31bb0f15862374240a626652a26600077a3311741422804330003400987761d50512e4,
0xa61973c27520003fe0d70f41d50924f75191f518540c5861bb6e80003e970b1d50003401d50936e882d58c82e4a16fe83602613b03828f29073002428082d0003ea2e46ea82e4a183602614413b17028f29017716d1835571d50001d50314a1,
0x77608f05d2b52b402245f0524f208914314633e06303d3171460000556f800b07606226682d0314a131203b43362f62e7520931463e958c6fe70b0d78312287b818d7520003ea36b2e46fe6ea1706e80db1740f63ed2801bb0e114216e420,
0x39e17482e1702803207e307275200022913b38206137211c4f36ea2c904e71439822900028f2901772293fe0db2290007377524a00060080264a103134009814661f82d6216202c564b02264a2b564905d64770864614600027f4760222b582d,
0x4da0574f631864f04e6342a06356396376387140007522b52b701571411c05e2a571400031f4f36ea0617142a581a04e71400011c7252a57250000267784a022908975237d06179211c4f32c904e73175200013b14428f2904fe1770271963fe,
0x7c63ed4a136e2a50895aa1bf8315a63e95a81dc5a97524f773239e65639d50775e0a87320001681613df6560001871ad3c27320006561b965573265418765239e3d60a70d04226540001dd06376c7626d73d63bf0a70a53de75200031371405a,
0x15672529001c7140006ea5074a10264a06552800244a629006113b37d38208965500073001c22d65500018719e3c13c20d15070000267781704a057056f36a0617af4ff39d1431552a571400027f0120227140550564a04fc4f5176026050072,
0x5a63e65a862f0895a962e3e96511dc65409f73275203875200050033e65465400039b31f18618e52a26600005a0570564fc4f631864c64f38304e6342a063563963763822900011c0651dc36e4f77525a65a95a875200002677871457039e56f,
0x2617071432083603865533165500011c2a063956b63856c63756e6357387e379271403d71400039e6ea19611c2a06391566386376357250180142906540007783944a15077320000554a04fc1760263ed4a15aa1bf50726611c0657c636e831,
0x1b777f62f62e70b27f7920504fe75c4d334875c0000926356376386392a00504f604e3983970cb75e7140006ea32002317019272239806170b0923da3c80be08951d36b04e7320003e970b3270d770b0003400982297523137326346545074a1,
0x2b61770273fe28017414600075c33162f62e1d56ea3208361703985a05a170b0895011443dd0aa0d352a3c218d1d50001d56350896376386392a00504f64fe04e4d33975011961d50007384575008312e14d31d53481d50000987327143e9738,
0x5fe7cc4be4be0000060082a71d50003400984f70690643172e500038b64764639b39902318d0c252a3ab0aa0643d14f70983ab0004836302e53475a503728114665559f0314a102601f4a005531377803b6341911d505a0574da635637638639,
0x3ac3da0be75c0004647613ae51d5120b57610000701f67b822818d22800034013b22d17702116d3fe2900db16955565500009608b3407410313ab00034703503612b4a103864a6493ab05d0702e51d54a006971358b4a602402101628d6005ff,
0x3ea2284fd0627324f76e81110db1f41f23fe51940c0f41851bb14e5190003ed1111bb1110006476e86460db0f63ad3ac3ed0c31bb4206e800009814209237f38b7617320db0f63ed2d91e11f53fc7320003fe1f50f42d94091e9732000191192,
0x82522b1f60003127782031911897cc39808904e5a03ea4f66e85a175c6e800005011c4f64fe04e0674d335331277834819119239853625b52a3530000520514f67eb7ad64b3ab3474be03503612b3122033554a174103864a0236496557cc089,
0x1ee6c43fe0b90f43dc6d72c90003470350370364a10264a03532ab2c932064b02203864a6491f631220365559f6e82c900065529074115b04e39865500006971306739d4f758b1744f67410984a63fe1447427a31f63af0890233e939b1de186,
0x7eb2a731f64b05d03851909609a08b34032b3ea73d39080b2741363507483e90ea35000034738c03571e12c1400252795190000281461b15933e659559429b5192ad2c909609a08b3ab3403ea04e0314a10264a0067312778034189191501398,
0x73d04327451901813e2765190003502ad0264a103632809609a08b34032b3ea73d04327401827613e5194f62ac07271d80b35000004e7b95193897730670613137ac5190001ee7a35190002a72ac39006113631f33e03980b0000520516a84f6,
0x1b15933e65955943501b35192a774834703503771e0364a10260254a20516a847605d08f2ab03814027971e00009609a08b34032b73d73f2740182ac06105e4fc2ab3907a364b80b1417484a27480000522ad0264a103632809609a34032b3ea,
0x1c00a70501474e383c7480003ed1c00a70501474e37353ed00032427413832400003a3400983f80e43f609f09351902318a18939b3d63bf0a70a70005345371a451900009609a73b7040670683897480001b272b7d12c927747c26f176006008,
0x3505f95f85053f80e43f60932c94a23ed0d540b0e30a70501474e383c1470007376ed1d905d38e2c90002ad2a70516a805d08f2ab14035000005204e74834703503632b2724a10264a22ad5f95f850532403a3400983f80e43f60933ed0d540b,
0x7c73dc3c40a67900000921368356f93dc1696f90003772ab13670400059508b5943902ab1366030004a27040265ff4a160104360227660301e13e4fe05071d6ee13625639035b2571181252e72e700034703503632b2724a132402603a340098,
0x3477ea0352ab2ad2720221470000295f77ea5f629b7d300079008513208135c7843262647d371e3381b302827747c17600300600826f7985fa59374814709609a34032b73b73f7270352745fe0182e705160350525870470339e6f93f60e40e5,
0x6f900000917500701b0192af2612796a16a017a1d14ca4101351b84024ca00041441517a17a0000d40d51d140b4101bb1b840642717617025a26c4694ca46e11b2131172d84ca00037a12f14702c4fb03703934530602b6f90007d326e02a02b,
0x29c04f0533681a219f1a43de17a0002ab2ad0222610006f908708837839112f06707a14702c02d1b25fd4f45fc0390a103808229a31302b62d04f5916a203434562c3182a67315905a503662b7f778925b3b04ca2ab2ad27716316a3963df197,
0x1b24f408e37a3854fb12f04a26e27226100900717a2fb27104f05301638a2a813517a00003a72328519f1a401b6e554829c06b1d705330c17a0003784f412f26e03527226100900717a2fb31304f7311a219f1a43de4f400003a72328501b,
0x17a00034717a2d800946e5fd0375fc4fb08737812f08229a36804f17a0004f408e08d37a4fb12f46e29c2fb01b03a28546e00004f05373148919f1a46336e53e13e05486321e80d363142b46e00027747c00304f05326f2613680350372722d8,
0x7480000d44154110ea1894142e70003481a23de3df0cd26c0000d91d840d40f1d764739351c39a6460c00cf43a25a00005407b2d81327ea7fd4f400029b2a30032d800005965046e0006f902e02f1b30284f906707a17a02b3064de0a112f26e,
0x6707a08302273128728816f1770261702771b404034030c11c08663319f63263125a26c5ad08e08d6475ac37a3856465ab08928e1352712e740b7481d01d143955342c0cd0c33e23970cf1e739a7480004154111893931e81e755339c4ff1a5,
0x1b404034028509113a4022a51e800e2a26f900062d04f05359162c4f659062b6f979864874800412f28748937a17463305e0876323f66311d81d041171e27208314b1dc06841439739c0bb7480000440354de71e00026e2ad02a0350364fc272,
0x6326316617312435a05a166100053675e6614150f46610005471ea2a566139d3951552560001dc06735458f4254f602a0361ea34840b6686676666646f947c7994a202466148a2a528939d63301c16e6322853e33e56311bb0c30cf428257000,
0x7480003387ea0811305fb74829b2d800412f17207a28737a71e1740870883f63786636611d80e44894793f85471ea7990a248a40b1dc42502402a4a26f96610002570832a02720131b079928559f0400314a2313348668667666664256489633,
0x3830ba25b06b39871e0003770673136f908834871e18919250b50b00039578912e25b2e771e00037b7a60986f900062d04f05359162c4f64fc4fe59062b06707a08708827731373134817616a25b41118a1893df3e25497893930c94151e739c,
0x3403f23760e61bb06b71e54951a53e0be42500018d18a53171e00050b7a73480384253132a071e56b56e56c42500006706658f6932e50983f21bb40d40a1ea4250000880864fe3403f21bb40d40a1ea7a700034871e5707a718919256f3ca531,
0x3404061bb2560006005ff5fe4021e80ed71540613a4cd28f6e07f70c418541750b00078471e3f75b05af3de3df0be0cd39d3950d172c06758f3e509174253e0001320814a272b74829b2d847c00412f07a77a79e17442508737b6f9098092,
0x39d8090d142725700009133c2574a20246c113a4cd28f6e07f71bb7191853de3df4140cd80939d25700017500779f6c139c13a4cd16628f53f7f72570000da0db1743f76c11dc1ea40d25609113a4cd40233c28f1e850b7f77154a253f16650b,
0x5f75f629a29d00300481f54750b34024312e25b39f3a218924300060750b28f31813506b38350b0006096087317f712e25b3a250b00006706658f4f605308230029e0030041b050b3f65b01dc1ea5af40b2573402561bb7191f33de3df0be0cd,
0x1b00917500511228f29129a25b53617616a59740f5525981b816672b3a14141892430003785ac5ae53e59813059725731324338304f11c50b50b00029a29d00300d2783830007317f725b7895363a22e73f61b81d041450b0000a8536536000,
0x53e5981305fb59717a2a67f73b07892e74ca4a27481d01d140e74800078472b4111897894142e71b83ff40f1f353e00030047e47c00511229a25b53659759872b41118a1897893934142e74151e71b840925700024304f05331824300047e47c,
0x4173e51dc1617eb4520003000667eb38b02217f18106b2782d94ca39d3986561974ca00025b1633d575e4ca0006001b85ff3b65fe17a0003136a27485f75f629b29c00511229a25b53659753e59874800024325762d04f05362c7314f662b25b,
0x4f466102c02d1b25960373081b10350364257fd4fb07a0870883495ab03850b12f7486360674f74f605329b29c00917500780a72b11e0db40f17a33c63509113708963434028d4ca45225b5364140e60ea40745200039d8091663af5524520b0,
0x76486b437a7fd6476b312f07a6464f248273171a6b21902af6b15977c45986b672b53b3fe1aa0db40d6b86b755b0c80c73d571a0004434421c81fc55b55b0004ca04d33908113037a26e12f4ca00034633104612f33926e1304ca0003455a5,
0x4de08171a00026e4830056b700034334804634300008808638a6b80000370393434ca0006b508738a08671a4ca02d26413200737a7fd12f69771a0004ca08d10212f26e4830054ca0003860910934ca02d1b2596037039264346306009132005,
0x4d800177a13200500759834959703850b38330035400100004f0533682b306750b00005407b2fe7480001a21a419f3de55b00004f0536b86b600000312f27737a1324520004521b602902b0302f662d05404f05362c30862b71a4ca6b712f32d,
0x6b02231827842516a53616341b75e6610002fb25725700062d04f05362c3684fc31862b06707a03a4d813217500734981572b3fe3ff1f340f0f442525b53a4150ce66100039d39880919853a4250002772740080182ac4d800000300412f277,
0x59881504f0537444f95970673862a62af1352570003443086610886b64524fb29b13266100003703934434400002b1b13475a50370350016612fe29b07a00913217500534929a0385fc3005fb72b3fe11e3ff4a51f340f0f425706706638d7eb,
0x152aa06630017f38e06b7d72a96e01a419a52117f00013708d76d17f00058a7d76e016f19a39c0010004fb4fe13205347c6610001b25fd5966610874522573084fb02b1324fe47c0532570000370393471b602b2643fe2f6306009132005007,
0x2fe0091321750054897d71a419f3e05482430673850923e10cf0d35531f31e85523930c024300038d1e81d75513ff0d308d5212430002772ad0060262722610226202996212fe0002fe29b07a00913200500729c27201b28503a2fb271067018,
0x1370664ff39c6e019a7f700039d17f04f6b67313980670c50c42ac3e53af01b0c918a2853e019817f00029c01b16611228552506703a08827133c0151372aa38e06606b30075817f00061f0874526b702b34703503666117f04f0536b64fc07a,
0x3a4d87f700039d7313980670c50c42ac3e53af1680c918a3e217f00000900500727217f55b4fb0887f729c01b28503a2fb27133c0670151372aa38e06606b3002a916f6e039c19a7f700004f0533683184a506703a16f0221432ac27133c2aa,
0x5ff0bb0c45fe53f7440006b702b3470350367f713208147c2772ad04f0536b60060080264fc33a27207a14326102266174429955b09839d73139837b0670892ac72715a23a2857440004f934907a7f747c27704f0536b600817f55b368318067,
0x62a355b00013208147c35c2570000280293387ea4fc1302a381c00824300046e71a02e02f1b302874825724374400300412f1722773f61321750054f93494de07a02b34703527800d27160003c03a1b828501b47e04f05331855b39d731398,
0x5b24371a00000312f2a337a0594f400005407b07155b4f42577fd47905f3910877482d82a347c05b00300803002e4fc81c7480000090076da74802a02f26e00312f2a133200f04c2887480000280294f41f805b02d2437ea0032a34f4000005,
0x79929629808800e00f7a637637706b07331c2a503b01528b66100061f0877a637637b4dd4f606b0927f74a233e03b31c49e71e13f39a6606216203991921860b54147f700003703229631929800e07313f2a57f70007ea33808108c4f47d3059,
0x3dd3d13db0b96b70000c90d33da42e0c06b70003932a015537500008813e7a13b634861303571e59b03861239a2a274212e1e21e53791372a063659a63559963428b42e16e12e0003750734ff1372a063663563441712e18539812e000037032,
0x71e61239a2a23750671dc76b58f3b61ea0913fc34012e6b700008109609a78477a3403f21740e665c0316577f77a06b74f66931e26f96b87994a213e7a161371e61239a3752a26b70006614a212e7a637637706b1e565b07365a7156587426b7,
0x731ea78780953b0cf0d33e534a00039d39c71553677b0c70ce5e93e378a0d27877870006934a576313e61371e61239a2a23932b615576300029b2d800300412f17207a6b74f44de08708c08809b37878477a79e79940f1744a213e7a1613036,
0x11e0db76339d39a7957a10006934a511213e7952b639a39315512e00006b6122a961313e2943750000b40c80c73d57950008091665520d13e553d0c91f753b76300000312f1724de37a79508708c08834a3783f779e799668663667666664763,
0x7951903a139a6963d43d30b27a10000cd0ce55641839c1e76960001665255521900d10cd3d45ec0000db1f33ff5ed0005e906b6125ea38a2a96145ec6e301f6157c42976176961636956944425ee6185ed61a5ee0003490394fb08809b37512e,
0x37a4fb08a04a1a479539a34a33a1af3d45510b90b61f31e84384360e40f33fe6b70001b219053a34a0000280291b05f75f671a02c02d1b25961f86b70091321750050074ec7fd34a29c29a01b5975987a108737a4fb08a08b5ed5ec39d188,
0x4f16629c6950001a41af3d40b90b755271a00039d6b708709b34979539a06b61261378d1b203911e77a71a12f78d00078d12f58a04a1a41a233a3e31af78d00077a78d78d00071a05358a29c13e01b27528501803a27158a00072f31803a71a,
0x5311e7f72fd0d97951a040f3991d87f700003503633a7a000006b61258a61358a00005311e29c0d901b11240f2850671d803a2aa2710157f700077a3783f71d869400047950b50b00045237a4fb26e08a04a33a27203601d27517671a7d7525,
0x34980940f53a0f453c0ce0bf3950672ac2c001b06b4924257f70000393490872381a434a69500079869508709b3497f704a33a27204601d29617600371a58a06b7313980670c42ac5521687f700047b49705358a00030850b69412f58a7a073c,
0x1f35ab4625510d342a0d550b4c72ee2312ee00025024521d45950b0001d81d01ec4154250005fd5965fc81529a08206704f38a3852af2b113578d0007f71b602b3fe4de1b212f26e7f700078d7f71b211e77a5ed3fe12f08a6954fb4a508713e,
0xd54180fc0006771d76764180d566d54f66c0cf2c644639c0fc20c56020c00001b01849227103a6610004972c019f06739a3b83852b63936e56530161560bc1550c06522a23dc65162d04f13562c58d49262b42543554c1bb5ad4315ac1760d9,
0x5a01665a120c5531f31f71e54060fc0000d20d33db20c00048963367a6326796316782ee64206b61264161364029617666129c2ac2ae62d67016f16a62c66f55655262b66e20c41e0fc39c1e74180d51d154f5510b20fc0000c40cf6e042a1e7,
0x7ea10202b12f27b7f700002f1b34f905907a0fc08808b37a0fc0007f75fb08c45237a4fb08a04a78d79826e27202b01d0fc39d23852505316629c0fc0001a40fc05329c01b28559f03a2fb2710670160187eb27507361319f3006120016ec39a,
0x8809b34940f37866803903866366766666400180953176369333731361371e18961239300100005376347e76300039d78779554735439a3376126130010003084de0a13062f603712f3494824f26b56b46b36b26b17c42484b24a92137eb000,
0x19079561e41161d61b7bf5ee1af3d53d40ce7bf0007bf3931897bf00039d37537a4fb08a19079539a6963d43d30ab0b24116960006960a96960000677c43852502452d534d21f33700009b79539a61237561301929437500000312f45279e087,
0x5b0584f92c204c00f2880010007f702d1b27fd72b05907a7eb02b1b100169608808b37a6960005ed6967bf0873498090390387636934a531313e7232945365a553e69600037a4fb5ec08a03903729c2ac29462d04f05306701962c7312b162b,
0x47200100008109609a34038a03a13e4d827406701831373104a1a434a33a7a00432767630000091321750050076da0fc6965fb08c4fb4520017637fd07a45200002a02b4f91f87de45278d45200000102d7fd0597eb76300027b00312f4de059,
0x39a1a261f0d33e362900036831806703a4d83680003fe59808c81580a5974fb38a23837a3862a60390371a416a19008a13913534954f41e48d0b20b11895515561d14140e92db00162a1e862939362a00024824b2db4562132db0004ab245213,
0x5525510f01d14182db00069639a7150c80661ec5513851d10915215500ef0fc0d82db4ab2152132122f20fc00055240f0c16474316460fc00016b0cf0d30c92ac2765523e45510670d81d13112db03c4ab4c124569600061303619f6122992fe,
0x59678d62a1772ee00027226102201e16f6485ef5560fc4896336326312ee64264164062939739c0c42db5525550dc2ee0001ec1e74184361d15f140e5f062900017754f6290fc6426416402db39c1ec1e74184361d15f140e5f00fc0000cf0d3,
0x1b102676336804a2ee7846954e327226101e6b734940f6946686631d81d008a6673fe3ff33a7a06661770f966458a6421e864164041941879371a0d153a3983e50c371a00061f0872fe2386b771a6b70005fb08c38a23837a1a416a08a2ee1b2,
0x32662d04f0536b626427762c38a3884f61f833817600300862b07a0672ad1b273113e72b16a79541a41874239a6121e86134544002941ee17739c5550d06b700002e02f1b347c26427762d04f0536b61f817600300600862c4fc4832ad62b07a,
0x27530a3112711396e307d7c472d21221d4aa62a0007fd76302a26f26e35c1302fe0004f94fc0307630000597fd36802a26f26e35c1303680004f91f803036800008808b6b637a47c05905b03002c55b4fc26e02a2ee00008109609a25735c784,
0x72d0006290fc27502616a28841a5554181af0d01e855a39c1e762900001e1392722a66e304903433707d0fc00072d40f62927502616a28841a5554181af0d01e855a39c1ec62900001e1392722a654b77239c425629000008083278045049034,
0x16f72319f31129227503c62116a4ff62055661f1ec40f62900039a3930c05525550cf7230000450343112db00064261264161364072d27516a5525550cf62966d5c466c5c55c64ab4aa24b62900001e1390fc2722a66e372d0497c421221d4aa,
0x915ca5c85c762a6da1776291760d91f372d2db27226102201e16f27503604019f28830c39a3b839317039755355a0b71ec4105ad5ac5ab28e13527118941166d5c466c5c55c64aa4ad21f62900061261372d27572d0006292db27226102201e,
0x4275510ce5560f00e943662a0000cf0d039c2e75561e74364181ec1d13960c341e5510b272d00001e1396ad2a66ac3377c407d0181362450342796602a84ae04322e49307d0000301b402c35c4f613008c06779826e4fe23837a38a38508a5cb,
0x6ae6407bf1ee4fe37a38a38503919008a34907d29229402113616317748d55503472d5527841242152132e64c224b48d0004ac4ab4ae12412400008708c09b13e4543497844002940385521ee17727655516b0d039c1ee0001d11e84187bf000,
0x3110341ee08c09b13e78479549772317748d0004fe37a03919008a1ee79515f5fb78d2920211242152132e64c224b1ee0003b83931894113a972b5975981ee0005a50374fb31308708c09b34978479553e55239a0b753e0006426126af641613,
0x2fe48d02a02d26f26e35c13048d00062926427726f4f61760060080261b106773116a48d33828808c0364fe37a38a3852e601e1ee2722db48d0001172152132e64c224b2e60004ac4ab4aa11711700001e0fc2723490491ee0001b259648d53e,
0x8834248d00026e4eb02a0360867d04f80520772ff4f40007446b06116287487a145271a6b74f448d07a07c2fe45200000300412f4f408c35c79b2774f400037a4f405b71004f4f40002ee3682ad29b62d6705c004f05362c66f5c162b66e5c3,
0x626b70000510524f67483912c408d1406b702a3233316b70003404fd0867374f84dd0366b70007d00620360463027457376cf6ea14c5345350cc48d3313f803f03c1a53404f339c0860871f51f23843f93ce40b0930f10d25567480002f17d6,
0x71a0006ed30c05a7480002ad14702677864805011c30c63306163273163119f17016f26c25a39e5245ad5ac5ab28e1352711892e78284110c30be41d3e20dd0cf42c39a1e725a00040d40b0db40b0004f400300412f00d6da2711746b72a3479,
0x4f808874800026e4eb02a5fa0360864f80670833846916da28817702140b7484792a029b06113850105a05764f2a215617d17e55a16d15e51c74800062d04e62c62b25a5f95f874806173171a3181c019f3f926c08774800005005a392501093,
0x4eb2fe02a0360864f826c05004e14731705a74800029b2ff05a26c00000300412f5652a36da17408351c25a3912c408708d14037a5670565664fd33132325a00006505076c4f625a00014b16453451c00074800412f6da08305574506737a036,
0x931365272c42c51691470000864eb04282b04e3971051990d252382b0004f714782b0080132c42bc13606438582b0006da82b73009327633e38513d06449f1051af82b0000170166da71d73013d2761470003450440402726b774825a26e,
0x6da4bd61311661204e2be4bd0002762924bd04203c5e304e0644eb33e0865e41c34f85e51c64021db6b78251a039c4bd00039b4311696b700017104403439e27182b14733e38504952304e0644f839c4f71ad82b0003973151051990d2523523,
0x3427113638533e04954b31a61261482b0684f82263151051af16339b82b0000644f780f0420080132756156166ee2212262ec4b611f24c3612260005278200d152339c06482b00005a5f95f83f982b2724fd13c1400932c42c5385176008025,
0x4f88201ad39c5211a61710bf0ce6033d880f0000440404f422100005a0702ab81b64b64a64964764639b3990af0c23ad39619c4bd27203404927133e1364bd0000210166da27100826027506415e2b74bd0004bd2ad37a2612ab08a08b272044,
0x13c2c40084882be05d11f00003427180f2ec06411f08608b4eb38917109339e39733e19b04931e11f0004f882011f33e04931519b39639782511f0006ea11f38433e08608b0494eb6fe19b18c1af3c92ec00060314717111f0004f70424eb086,
0x5d31a2ec0000423233407c982b00025a0444bd05204e37a05a05745e25a0007b137a4dd07081b03404927133e1364bd00027225a00e0524f605a4dd02a2750400363404f808625a00026e2fe02a5fa59305039108d82b0524bd11f2724fd140,
0x33e38504952306306480f14700011f00300412f5b36da2c40504f676304e02a32345e3882bb33161213a1396132762c40003912c408d25a2ec2721404fd02a3233312c400004482b33102a5b20341712755b127139e14700e00f37a33e2b5049,
0x216342c56356372c43116386392b801e0262752c40000402c406147930c04e2c40006e523819f2c40002c42a34792d817600300826e2fe81c5fa59326c05a5f90440345f82fc27117105d01839e14705e39c47e0d11a555214700039114708d,
0x33104908d32f2fe0002c400300412f00d00e6da02426c0777d04f605a4dd02a0362752c400037a2b805526c00026e02a2c44f605a2ab26101607022106227181b1d503c27531c0692b72037b815e2c400007606726108338505a0576da4fe64f,
0x59327133e27522612f00f3784bd2c52fe0007046032260002fe26e02a03427170329b37a2ad2ab08b39208d13633e38504906806981b31e4f671f4f761200817482b6141772267d72071af39b2fe00000300412f5656da37a82b56705a5664fe,
0x79100012039706130b48719b2070001760081696da17716d5557d70000864eb0424bd7a913d0252764bd0002c57210162b506112047e04e4bd0000440400363400863925010932c40002c42720442fe0770700627b131948830203d04900802a,
0x3427179118b1a61715255950cb5943ad7910004bd3920931362c57d727515e01a61b20768404e47970679163361239c7a56326140d10d30c57be47e6316156830421a56166176827c928e5521771a00d94281e168161a68061843f440561106,
0x7a97d601f13c50118c1ad53539d3ad2c40000673856ea2c47912720832616da5f91777300215f82c57d716d2757a901f13c39250126c08d18c5353ad3ce3950c51ad1563974ff04e75a7910001af0d25550db3f83a41f20cc39c4a71ad3ad000,
0xd208d0933f83dc1f21f55a15555a016d59f2852c400080f39c7d60d10d30c53db5610000080187d748828806139c49e1ad20700005506937a80f08b08d3924bd0002722610555f96ea0835f86da48817773002106149e2c50427d716d340275,
0x8b2c40000172722b57437a98202f115e80f0693846033f95341f41d21533931e94180020d13ce80f0007914f62c40400363404f80867910002c40342714bd3856ea60317120756106148830b17408301318c5342b52b25350c31537a9395392,
0x6077633dc7be0d25615462210001621643ac7630003f91f41d21e94180020d13ce11f0003197b85230002075464061d21e91f54195460001e11e41cf4192070001f41f27c756100004282b03c02128e4bd0000550692ab02182b4f708d2f1378,
0x4dd33339301751c0866cf1ad39238414c3cc3ce0930be0025560f133300026e02a5fa5937917d00760622214f648847900817462d27562c62b80f27103427213c2c46ea2b718c15e7a901a2f14bd4f752311f5955942ab2a602128560919b608,
0x56705556608338527204482b33108d4f33f703d04927113727600f7632c50611814a75460007d00621f44791d27635460367456ea33354600082b27627502a7453317212f114254600000e00f2b576300061304404003604619e61227234248d,
0x26c17018316f55a55a0006211c362041061f33300006175a30c04e22100005f0514795460002fe22100300412f5656da3f917454607606737a08338556727256604482b33108d3f732f1c303d27113727600f7632c50611814a72fe00054637a,
0x4250d90bc0cf4282ca13527118941166d5c466c5c55c64aa4ad21f5cb00028e62162061f4100dd0ed1fc24223e23d2ca2ca00044255c1fc1fc0003f955a1767d702652426c19c63972363806130a55a00022123819f7230f833334828e093135,
0x57056f56e56c56b2b726c0265ca00061304404004661227264f0836340946da28863502a5931770040216373400865cb55a59559429b2ad62d6705c004e02662c66f5c15ca30c22162b66e5c35c86332385c763219f17016f63172339a3b8524,
0x492a66e37c422e21221d2d622e00017600300826e81c6da5931775ca59559429b2ad62d04e02662c38a2b728862b56b1352a663306163223863116a1af5525553940d057042556f40f56e5ad13656c5ac3115ab0fc29242500037a05770364f,
0x3941562d60001af18c39d3953cd1551a547e5cb00012f5f826e29b5f95fa4250000730664f64fe3855cb42522e37a05731164f57056f56e56c56b2b726c01f49727500402a26e22e00012f5f826e02a5fa2755f929b2ad04e01e38a2721392db,
0x34239c39d7d60ce3cc4aa00049e5001372ca0007a902716d4f847e5cb18c0421ad53534239d7d63ad4aa00039e3941560fc0002722a517113739e39c4f71551a53953a50ab21d0002d62722a50491370150144f728e0422d60000832885cb39e,
0x16f27226c0000612214896fd04202727682b0004f605007242537a0553852a04aa61304461227230064f7151380fc1567be1ad0865014aa0004aa26e09400400d82b2a53311374aa00002a27521d08301e6da1770fc4aa2d628818c2ca0421ad,
0x8626e82002a17128e39c6211a00d11a56203e461f21d0007ac04954b1c539e39c0c51550d10d33db3955a10861af5a034859f09328e5561b52ca00005004e4fe2386b87ac2721380fc5011af82b0002a02b726c05004e01f4fe82b2381207ac,
0x1af2d600082b21d08301600d1380fc0946da81c1775cb2d60424eb7d613528e62162061f3f70de1c13f84670db5550d10d239d2d600050047e1372d60005cb69147e0424eb08613550128e0495cb0002722a51370150142ca500042285342004,
0x39d3cc0ce82b00005082b4f682b0004aa0673852d612f5f808a08b42526e05004e02a5fa4fe38a5f92ad26c2712b703401f5012750462d600082b1350612a626c0003f926c2d606107222175a30a4894fe04e00438a10526e1350342b23100fc,
0x74861108c1472fe54622e2d600300826e82b1052b72b802614700005506729b4f605010500001882b0550670692ac82b00038582b06107247930e30a4fe04e03430c2723101050fc1af82b00082b42547e2a50420fc4eb7d77d628818c1ad39c,
0x2a04c26f33212f22e00002b26426f02d32612f3327c304c3917d02d600082b02a02d02f32626f13012f33274504c3916fe08d04933127203f00d27182b0002774f90030060086a805582b0000870883927480000301b402c02e35c61c130798,
0x3f574100017716d55542500013d01a15e2f152311f0dc0da3a45553f816d0d30ee22d3ce40660919b0ce60760839752300003703934532081b18c1af6425376411d21e96404182fe00033822e4f939102a7c326f12f22e0000627d0488008277,
0x5c46b766c1805c51245c61800001af5193cd3ce1d20b74114aa0003945221935230002d64f622e02d7fd27706217600300802626f1d51b15fa05a5f96ea5f81692fe4257411df18c3452945237410007416fe0863428347b87ba3455491bb1e9,
0x620867d626f1d54fa3923841b15fa1df0935f93475f83f852316918c4255342b319305a1800d81b23f92851d20e31394182760c81ad3ce1800004aa22d13915b27603c1ad49a3ce0c80ce39355639739c11f5c91e40f05c841d4185c70b666d,
0x1b15fa05a7410265f96ea4e63125f816918c1df2fe42534729413d01a2f139222d09359f19b5c83cd3ce5370b71d24117410005c95a05a13dc20c0ce3cc5c80003963970cb5c90002742b774102f1b303a03e2772644f9340176003008026025,
0x4182d600048d2f104313d2762fe0001af5193cd1d20c30cc41b3c90f17d64183ce15e1ad2765190004fa31208603a34022e0006ea39439b73705a0571522be49a13d2034fa3111df49a0002d622e4f602d1b27fd27706217600300826f1d52b4,
0x18074102f1b32772644f917600300801806226f1d52b41b15fa0265f95f849a1694252b305a22e1df18c3475345192fe2d65c759f04303a19b2764e65c813d09339274100034022d0861353845c70003cd5373ce0cc1d21ad41b2760f115e,
0x1b502f32600300412f4de74505618008874808c4fa0506b71ac1a852618000039e5240c60d00cc3e06b70004fb04c4fa4a108600f40651939132008d0473311800000500652382c26b81a95e91e11cf40d4185ea5eb51900000613027732649a,
0x34917600300805506757e26f2ad4d82ac1d557d1b103602603403c03a01834734008c13e09b7844ff69440f13a1d83fe1777176e34ab4c424421210e2dc11535f22421f2e35c60004f60677fd4f933804c08c11c3450415c60001b602b26426f,
0x39b1630001b33ff1c640359e59d11534a1a410e00039d4651150000500660652382e34fa4a16b804e4f602f2774f90030260552ad69400004c0461af4f934739e0550670ce37a52208b2e30000870887484fa57f0500660655c602f1b32774f9,
0x26102a02f32626f12f00d74527439103c08d3312610002774f900305526126100004c0462774f934700300805506706926f2612ad37a4d82ac2ab08b6005990343925ff59a27213f5fe59c1b259681578410e4f716339d1151951630001af163,
0x40f1b31d877a3fe5951775942ad26113e2710186cb2760431630004a231426102f32611c08c04134516300027734900302603c26f2b703601834727613e26100005105274874174100026105174882b82b0001805c64fb694163320049039272,
0x2a02f0942610000870887484fa3840501631b602b26404d26f1b502d02f32604c00412f08c4a231330832f33140b03d09127240600d00e2b72b62af7780571e105e77b12016300016304c04627734934717600303908c26f7844e3338593,
0x4111b22df2851b31355342741935c60003403c919b18000059508b5943922ad2ab0261362b75c60004fa4a132083631208603927220308369402b26426f02f32612f00d14c7c32b87781701923c93ca0ba69400026127722e176169287425694,
0x3943951af10e00002b26426f02d02f32604c12f4fa4a13127c36b803f32f04e03d30f27205e08346469400069404c0462772644f934717600300826f1b15935c65ca6ea18c1af5253951805a17d63ce0c40b70d10cf3985555a01770d559f,
0x1171ec1e721221347247200059634a59759834a0005ca35f39e18c1af1805897d65c50000bf0ad53435f00018c1af5255283ce0cf5890002b72b80262b80005955942ad0262b76391356382a63116e31ee0393495891ee0001ee1174c22131ee,
0x6346356372b86391546383115c54f604e38a7d61351ee5895ca0fc39e2b277b05e0937ac7f64930435c50001b304a5c559508a08b5942ad1e705e2381af4725c50001d504e38a2a61351e70001a452204e38a1352a66e334a26c27215601e556,
0x2f632003904726e12f4de0554f939102f79b08d3315c60000515462f67fd0552f600014747c62d6705c062c66f5c162b66e5c349a82b7411634fb3855c60506945c54fa6b804e4f602f22e69400004c0462774f934717600300826f1b159310e,
0x2f60001632f64f972907606205506900312f2b43793744de00f08d2753783493540356ed05103830072900002a02f81c2f612f7483322f600016302d04c2615c61630004f972907606205506900312f2b437937400f08d2753546fd16300002b,
0x10a2dd2dd0001760251692701ad04334063b63a16366d4201cf1e14184200006721d467141861a66d61866c4472c61c866d0001e91d241816300005154607407229d03703929e7fa01601d27529217602516927655216739c0cf1ad55522e1b6,
0x2ed66e0004a934d21934d0002482544a935124510a0004c44ab21466e00027527801d66f0002fb29d29e03a01634027c1356700003192946af61201d01901f15e1266ae61429e61b63c6ad61562d6706ac61762c66f62b66e4205844b24a910d,
0x1af66e1b604d1ac27055701b02516e1f427566f01d01f15e12604a69829e8324f262d6b013f62c6af4f762b6ae2076ad4066ac34d2442162142ed66e0003476b061108b38438161c2dd04a67066f02602527004334010a66e01934d244216214,
0x1af20704d1ad0433473400867d67c93843ce1761690b20af5550d50d73f967062d62c62b1634183930f10ad41b67000029e67001d29467000027002566f04a4f225e20700012f5f84c55f963067505a5fa62f6746ea6fd26e62e673039349320,
0x2dd4de02b2dd0004c505a6ea6fd67002b1b13f91f420762d1d262c62b78e2dd1af18c1807d63ce0b70d116e4112d62df5341b320700032022e0397de2dd0002fb47929e03403901d66f3200251af18c2761801ad7d63ce20700026e039349320,
0x5b10350363743834fa31222e62d0510880866fe62c37820362b08d14c8347b807011f38300002a02d02f81c54612f74833266e0002dd02a02d02f81c04c5467d07f712f3917c32dd0004f90760622b42b32f674866e20700300f2756fd04605a,
0xc30cc3972f12750251692fe2d641b0c80020f12fe00001915e13d22d2f160911f3f86086e51f51e46074062f10002df29441101913d0b722d3842f13923ce59f19b0930d25c85c80002fb29d29e5c701d03a2945b300000312f5b300f5b2275,
0x3db3dd0d240d00002b1b15fa3834c505a5f95f840d0510722fb29d0345c730003b3830007486ea3f91f42fe4fa31222e32008603c8344647b81e97ba40d5490d51f50d10d20b04193c90a640d00003618c3475355b362d1d262c62b5c81b3534,
0x16e14266f27801d2f10e71bb4064081f483600034127d0890222be1e94085594030e70e70001700c827d7b81bb1e94082f100004d1ac27054f01b02540d27561304119e27d1705571f45550be3936128326112fe00001f12627d60919b608607,
0xdb01b02516e55540d0d227555761319e0410f627d8327083936e52be0bd0be02201518151a2b227840f08b08a04813f3845581e440610a4b021a2472e85580004a94b02444b00006128326118320004fa31283632008608b03c40b27001b025,
0x7fa01640308734904803c3004030003321e42fe4fa08b40b83203a03e34130008903c27c7671e940840317840300046427e03c83200004d2fe3001b304827e2fe0000867d64fa04d2fe4f71b31e400074833212f4c505a6ea83604d1ac2fe270,
0x41d1cf40d0006e539c5216120ce0cc61155440b1e91e400031222e83632003c4640d50d71f527041316e8360000877483490510720382fb30003d2fe0007fa6ea05117800012f4de33205a74881f0515580001b65580510740722fb29d81f29e,
0x29d5b35c70414fa8360860ab0aa0a63dd83600062d62c62b8362d727002583e5840414a927521601f4b42d700003804334922d3405c701a0863842f124f2442d54a92d711858421a0262ea2d70000e721a21935e2f10004a93512450e7000411,
0x4903d3132fe00033238504a0493313490925580004fa31208803b03a3323f93853310923493f71c32fe0007292dd66e4f90760622b42b33834035584c526e63005a1782fe33262f62e8360510722fb29d29e5b35c701604103a8328360002d7,
0x7d68320003323f93854033490938324fa31208634034111a5580451c527501900f28e2881361b25966cf5970615987e31901ae53c40300004627566f01955828f04d8320000491c366f3f70460934fa3410864030002fe04104366f558087349,
0x5195c15c25190003303f71c353c0000730572b640300005506505676c7a539e30071d1ac1a85262fe0004f90552fe4030870887483494fa83231304904666f83200003d03c27800d01d83205a0500723008320002b62af2b90570611433414ff,
0x1d81373fa2fe0004de8321b502d02f26179b1b651908708874808c3304fa57f04804757e27257d00d01d79f2fe4036b71ac1a85552fe0002fe06576c49e2fe0003323f904c4fa28808600f40653c7c308d05505633103f04727132000d2a45c0,
0x2fd21c2182272da2270000730574032af2b90615fc2385fb15f3fe7230db56700002f81c35400000312f1725652fe02a02b5664f956737a0870887483f73494fa03666f34727504903d08c74713e3130434a528d3540651dc0671ea7633794a7,
0x5672382fd0d50d71905c04115c15c22270004ff04a27e2276236242270001360184f266f04a56600021834734010a34d2452443620e72192180001b604d27001b27c1366b26b156721c4ff22704a2180000610722af21c0007ac4f704e7c429d,
0x6b46206b36222275655fc5fb72b77a50b1b333104d0433472943400194b021936235d2542270002af29d05056500029401d01947f49305004e4f62180001365664f227004a04334127c13556600062f62e21804327001b56621c227073057,
0x1f78634604e6b03196af6ae6ad6ac34d2452112143612ed10d2ed00059f04327001b50b50b00005a0572af2b92b60616e523815f2b600019b1af3985255a01665a139d3dd0611ac2b02af29d02566f27558404a01f4a94b221121410d2ed50b,
0x56700003b03a33134608b6510003403411b604a5673fc3fe7ac1e24f77e31901ae3d239e39c0c556700010e6526515662272b66ea1af52550b2ed04d1ad34734039d0612af2f124425434d65200027001b16639d0612b02af29d02566f27504a,
0x5a76950004fb3850390376533496b561f09209356747830605056621c5655fc5fb6954827eb04e3453466b804d4fa6530001b36956950001365664f24fa31204a03a0863415660006306524fa31232008665134104a27e13621c565567597598,
0x55205a05740308912e6db15c7240001b65667d67760897954ff7230575660003fc34109b40b25b0ed53b53d1ac56600077a3fe3ff0891b60d71bf79528f72417641872400063901863866f6375a504163528f63439464f3950c80d21ac5a63e2,
0x56600034734009b73c7d60574ff73c00005a0503007a40001b640309b7957230574ff3007d60503fc2b91bd16a4005525554180e10d07a41bd00025b75e53b4151ac1ec6b740300004127d7240db1b340f5b05af56634028f11c7d616a300776,
0x181bd0004fa22e0887ea4fb37a03708b34756600026e1b25fd5966530870887483494fa3845ab0390385ac3083132705ae03d01b69521c5651125fc5365fb72b72466f17640f5b05af7a42b956603a1bd29434713e65300073c1b65663fe1b3,
0x2b05fc5fb5ec39d1a434a34a0007ea2945fd01d2790250182b00615fc4f75fb3375ec61639d61579561439a61272400008708874808c3493841bd31303403a29401d01913e2796954a521c0730503006950000390497f727266f03a01d271276,
0x6116954fb38537a08908b40304904a0343497ea2942fb09259601911c0612a72a604e5660004f704e2a650459759811c00066f17673c0250182b00610e17ea0393490927244030001b303a34a0e100027927601d73c00027327101d5fd279025,
0x22e2fb70348e6950500e16ea0861af18c18022e00003603722e7de7eb0000350343477033133124e62fb74304904a69534929409201d0197eb4f77ac04e4e60000612b260804e6072b30726ea1af1807eb00004303b312567000566043036347,
0x72b3fe53616a1ec0f355241b1660ce5501ec0006095665f95f85674e622e4fb0884fa03669534722e0007eb34773c66f6110181760252b006122e7ea2df5fd0395fc3495fb08777a3853f90f60920934f74034ff08605a4076b81e222e00003a,
0xbd61239d6141906153d56164bf6ee7c42506ee0006391366382fb56604e3c54996950004924900505660001af1ad39d4e600008708c34903c0396cb2716cb0004fb31366a08774809b08c0341b334940f03c73c01b01828529121c1b21124ff,
0x2a604e6ee0005f92b65f81af18c1ad3ce2180004e652415c6953372b621870305719539a6950006ea2b62b60006ee1891957e339a19061261461561633739b20b0bd3a13d55984bf59704e2a63370005653c53373370002fb48e05039b6e50bc,
0x7eb06121c6ee29d2b021801a2a728a04e1891951934231c45511af15b3987eb0004e66161950bc2fb48e39b0507eb00039d1a45505511c46160007ea2945960390193490936950616ee6391366382fb56604e4f649905069500021c29d2182a7,
0x69527127348e59603901915c39221839b0930bc3376161b33370000341956956161b36950002fb48e05048e0006390181356382852fb03934913656604e4030612a72b35f97030505f86ea1af18c1ad3ce4030004e62ac5227030bf39e403000,
0x937240342fb04e11c7f67035ec0001b304a73c01b0252852b01b25fd0395fc3495fb0873fe3ff34a5ec0f91935505ec00063901813563873c2fb04904a34913656604e4994f60505660006cb4033370616ee2b001a2941b37eb6cb0004e6524,
0x5fa22e3400867d64fa3840363477c96111761ec10e6346356376cb5665ec06121c29d2b074862d02562c27673c62b01903404a2df7432a72a604e21c0005f97032b65f81267431af5353ce0bb0b740d7430005ec7ea2944f7596039019349087,
0x69329405013e56674945400066a74728528f1b328a1b217660003445472b3fe40f5ff3000f91b81ea5fe62d46752062c19362b53841379374700052452239e0cc6cb0005ec0d30d13db56600039d3a10ab5ec00004303828574300065302b1b1,
0x870883494fa0397430462853471bd08c7430001b602b26e6971b25961b33fe8154540004fb30808708874802b1b13494fa06603634708c7436cb18c4545b90185b828f27572f19b13e05074956672f00074719b45403a27328d13e454000,
0x2856cb5245225960661660cc81539b39d3d50b67de0000460450374fa7987de28527208608b1b303b2710152aa0663fd39e39c0c50d320c3dd7de0001561675250ce19f0cb51a3e05480b11bb1d71c042241e4080f41dc5d953f5d80893fd3fd,
0x672ac2a701b5d772f45474337a7de23834708b4fa5252e31af0665223922aa1a413f4f72fe00052539d1665250000460450377134fa7982852721b308608b03a2710152aa0663fd30039e39c0500c520c2382380007de34708b08a4fa0434e6,
0x929b0550567fd2a324355b0083540946912884f91b15fa1b47d75f939e5f81714fd83639207276f2a52e383600039b3918250933920000401163400630864f883600034729213c2e30006940091750050076da8362fe3544f921c5b7055069,
0x6506439131708d03426233e0933910006908362886217d739e1714fd3103926330726206322a561f63116c40f77b1d81dc42683600003203383652502c02d7fd03782a05534708b37a2380007ea3381302870082a305529b37a12f525000004,
0x47d30550562a31760080942611b15fa5f95f83f983603134008639176f3926487de18718c78e13106376c3171711310004886336326314110e30e53f708d6471316460d20c84361310008206cb3170637de0002c57d739e8203924fd392000,
0x1903473a241408b5fc1b75fb77f4540000092a04a11364252981767430000050062a029813652500057019156f56e56c56b2a00090050077ea2df29d5fd0375fc3476515fb08b1b11895313c91902380002384fb4fe1b402c35c7ea525130177,
0x63901363863763563439439564f1880d20c83a54184252854546131bb1c06124065436110d70dc0c30c52d93e10f308d40f82a00034565108b08d3304540003403490922383943951880d25257434540070082a02981362380002872df5fd037,
0x28869113d29572f0000080832a34fb52500037a7d312f37a00033132f08d74300030b0611c04ff7f654b5a039c5a17be23800005a0573111c00004fe05a29e0612a55001374fb00082a4fb0860320333122381b502a02d73e7ea1302a04a1261,
0x30b01f0614a74fb00003118718c3424127d65000610727302c529516d01f3ad3953ce8110b73a33ad0000081740830135252a329e04206134228576f2a57d600473027a02a1b15fa28e5f96215f86203f861f1c13f7525000086342031042525,
0x63276f2a563128e13850117139c1201a50c51a00d16845526830d968242868168044043f1ce4fb00030b3100343ad00018718c1ad4133ce3cc0d20c80ce39c0721f200241b0f10020000fc8202868200004fb0fc0211383ad501288691034295,
0x5250004fe05a72f5252612870941771b15fa5f95f83f94fb2a317601821c0313427d613582018718c78e6940cf0d15554fb0003ce3cc0d20ce3a86940002883ad7d70fc6ea2a505e21c0004fb0423427d613582000228869116d7d73ad633061,
0x1372ca27c6090423310894ff7f654b60839c6077be27c00028527c00427c00002a1b15fa28e2935f90425f83f92ca2894ff13d0937992ca0002612870942886913ad06176f2a529213813d01a50179928e03409259f0422382380000087d7288,
0x57028e56f1767d756e52456c19c30b7230617d70000830132864fb0003454fb03203327c0571c064f56c57056e56f27c00027c3940fc7fa6ea39e0bf0ad05e54b2a528901c1371552863cc0420894ff27c0005252a323808301329e0612a5015,
0x18c1874113a13a00b73a00007ea33808c3456b727c0360940082a310574512f1050004fa4f85250672a327c00013138582a1b402c35c7ea1302a056b37a27c0440404fb26128709434017703608613528828602113850105a0574fe4fc64f032,
0x56f56e56c56b2a029d0090075fc0615fb66a03619e77630812f08905728012e6db1eb00034566a66a00064f3a50573081b103618c34541108c0b77845ec4131eb1f240f1eb0000660653a03381051303a000002c1b27fd4fa0550673086cb1b1,
0x893457760361120004ff06129d38263908c6386376356343953a225b12e00039439e1920bf3e366a0000731eb39457019256f3e356e0bf56c56b2a029d0090075fc06166a5fb03677630812f0890572803d512e11225b1eb0001871eb570192,
0x63763563439439564f5360d20c80573a53df3e22d80b60cf0b239f5ec0615ec00002c02d1b25fd7fd4fa31334903103c03d3407d611212e1eb0050062a063913563829063700d63529b63405764f1eb00066a4ff18706112e38213012e00009b,
0x172a51eb0000327ad7920726b700039439e0fc6ea1960724a658b7d70007d70870887487993a03841eb7ea3382a013008c6393455ec6b74fb03103609401328527a0043a00004fa5250440402a33105014fb0611386912a54fb000073314638,
0x3a51911923da51d0be3a50003a53a22680b33e13a50001b15932dc59512f59429b45900079e77f83478e1bb74240b4191f52dc00033212f29b28001c0157305844b24b31221292dc24545a4564590e012900034577908b17477a4fb00046458b,
0x500613069e2a078400b69d0880863400315673124a16a26a16a07d76b71eb07246f3204fb5a57544593a533217412f3fe29b2811770d71f55844562d92372461841b746918400008b75475400045933212912f29b28073014216e5844b24b3,
0x1f525640b11b0000d71d440b1220001b15fa5f95f88347b83f540b1f54674193e20d12da0001e91bb3f53f50000ab0aa0a63dd73000078446f45945900028028101c73001801e5844b24b31222da6d411b3564b20000310365c7280027469000,
0x61211b0003844fa0315c70094b21b159335660335600077913d01829577900048d3405c708617716d4fa18718c3560d15550db1f23f83560004133ce1f20d24253560003454694fa3120863407302da3322804b262f16e01d62e2be1224131f2,
0x79934900b4fa03808c4693455c700011b5c70310023405957d65944f75930384f25c70004fa3121eb08603b3405c70000330311873323405c71b118c7d617716d4114f700218f5573cc39c0ce00200007279d49903811b61135613d7792be613,
0x4692a32d81760080182612870944f91771b15fa1b421c5f90310365f83403450867d608c38413582018c1875356940cf0d155521c00007606248829e01746900002c02d1b269f7fd0760624f618429d29e7fa81f01701629a2b46305c7087088,
0x4fa7fd2d87ea4fa0000624c500300412f3744dd13081b38402c4fa0310363403457c94fa0004fa3120862037b88344fa0002877d001303128538400029b4c54c50002a00057ea29d7fd06282000002a02d4dd7d312f7d30005c77ea3382a0130,
0x55b7ea3382d82a30561760030080182432612870944f91771b15fa1b45f95f826208874810582000083603303139133e3402a50911382624fd2620000760620554f64c512f00d58f7aa08d13054729e82000021c0740770707484f605a7d3820,
0x5351ef76c3a40cc7de0000887481057480000760620690554f67d34c500300412f1727aa4dd58f13008d54737876329e2966fd0366ed4f802c0883490382622b446454700000717402428c3f66001ed1b81ea5ff4045fe2620005b95b88207fd,
0x39203525834739e09609a3897be06439c3910004fd2721383920002fe0280291b05f75f63a04fa5b78205477fd55b7ea3382d82a30561760030082432612870944f91771b15fa1b45f95f87483f983603303139134076f0863927de05f18c488,
0x39059504e0525943872ad0960263474a10363340000690550674d88360004fc05031f7045955942ab01633403903833e27908903534722609604e06838933400033427208903534722609604e06838933400077a1b2334391068056704704000,
0x2105264a66b3902ac64906464764639b39615b4e500077a3f81b20e433a4e53f61d90871402ab05631706338e2c91d783c4a270478e1695490c619f0b30af39c3c70d31933d94e500039e39b8257040005b90185b88364fc334050087088704,
0x77a58f1740983400314a14f84641420382a53200663340001b302847c27749a62d17600300862c26f62b1b159333427460003a0345ff3405fe0960860983470364a10260254e50690550672ac4e50004fc05031f03c2794e55955942ab2ad64b,
0x412f17277a79e58f6eb1740986dc3404a20314a14f801f46414208829603803b2a232033e7ba0927a77a700047c2772740500030082ac2ab02512c34709634003b4f713f37739008b83c0005b95b83342778360033340005f75f629b12f00d,
0x390383340561d904e0526dc4a20960263454a103633400049e0646dc0960863454f80361d900038738908709333e6dc0002ab01627903534709609a3344d822606433e38708733400004e0683893340000690550674f633483c5f75f629b003,
0x18e39b3fb0002c933e29e09305d38c2fe00028003827f31f0160722a51d90003c706531f79d0381d92803c700049e2a503801627f3c70360313473400963c70004a14f80882c934729213d3c70000350374fd33e1382c900047c26f05059331f,
0x563c70631d91b15fa5f95f877a1dd3fb0722a51201562c934709609a3893fb00003571e2c94fd08709a1383fa3d61ea0b10ca5332c900031f7ad6dc09608609834503603571e4a14fd0264a22fe08738c77c05d29e1387803fb3d65380f9467,
0x310634a14f846413d03829427f76f58000031f7ad03828c0264a12c503157d34057e09609858034533162f62e5811225824124110b718e0b33e10c30cc39677206458100018718639b58200038c7085815825810005b90185b83345f75f62d8,
0x18f54953d1bf1bf00006376c31719d2c927f82d0222a53341686565490871be1bf33e4000932c90003e139d0ce33400071551b1683c70006210381a162028033161f62f3df3de75e62e1680cc39d39a1224244221ed2c900034709609a340389,
0x630644a14f846402513d0382a52942920212c90000360374a128c02658000058107258003728c0264a10313400960860982c92b438e4f705f12203827f0222a51bf19e18d39e52219d0ae0bf4fd5313d00892c90001bf39c3341bf0001681ad,
0x19119239658100006506431f3170384590522d85f95f877a71e1dd3fa1f55801911923964590003d653846718e39b5800004f80880867044593877305912dc5905952795941402ab4590002745f75f62d86302c958034709609a340389031,
0x3f254108750a3483d65380d00b125b4245410008255410ce3e078a0d00b943a5410000880865413f20ce1bb78a5490b93f20004f846408603b34058000031f03849e06305276c3172d85f95f877a71e1dd3fa5813d65800d00b10ca0f3422581,
0x982e531f27f82d07202272576c4f71bf19e18d39e5223d00bf54100006376c31719d1bf33450065608776c00003803d3172e50632e50001b15fa5930340364fd4a10260254a245958105005f2d85f95f877a71e58006376c7801dd1ef3171ea,
0x83c6490642c934709634038764764639b3960c219b39973a05d7962c900012c0360264f84a20860703403876476463993961972c90002c96005ff5fe54109609a3404fd03b03428026f0250314a154100034503754126f2810264a1031340086,
0x8708834825b39d3af0b725b00004103634008600b3082292290001b302877a27749a12f5f800826f5fa0365f94a16a80264a25410005b74e53381b272b7a74a04fc1760030060083fb54106606805631f2d82ab4831d503959164b59064a274,
0x3080266344da2776355f76375f66382a06393080001b125b00b07607407073708808612b2037b873018d18a41125b0004a27780266341892775f75f62a06396386376354da29b12f77a53117425b73806132020337d17008850f25b0005806f9,
0x3402da6eb12f29b1d55912775902da0005f95f877a1745800723202037302da2da00030833802827749a00326f0350362723124a103a02634008600b7a02ad2b81384da3080001b203772b5412293124a125b3087376eb48312f3080004a2778,
0x59429b2da00077a79e71e5316eb59f03b1914da4f837d0617925ab19277c77f3c81e25ad81a5ac6eb0005a10985a050077c08777c0000880863c977f0b91bb5494da00034065408609817037d44c0613e239d0d36eb00000b6f8076062088086,
0x12f26f7ca5f76305f662f2a01eb62e7d76eb7307ca00077a1745800723202037302dc2dc00040b3fc1bb1e20000d71f54124137426eb0003fa3273270001b15fa5930363124a12da4a20267782776341895f75f62a06396386376356eb59512f,
0x5f75f62dc4f22c503803d7af4ff0871121437250180142907250000150222a52dc0004a17780266342775f75f62a063963863763537d0617927af03803d08750166a1431704a639d16e66a00000b6f80760880863405670413124a11e20d72dc,
0x6390007925ab1920837a515539d75e1705ad6ea5ac0830002a500d08328008300008609866a04111206172577863465417019e39d0c00d33e27250002b772572500037d38209308977611200072500300400d27728f5f70145f62a572500026f,
0xfc13877a3f81690e44253f666b08715b38605081a04e38e1d754918a0c85343951933080003381b203772b2da7ca4a23137253405670411e24a10d77780266341912775f75f62a063963863763508306173837d37c3202030881f51704673dd,
0x4a103c16903a02602527942534031766b08604e01a3903811402ab2be5f905d5f877a1d754918a0c85343951931d70003086391b302847c27749a17600326f1b15fa0350363124a103a02634008609800b5014a22b82ad0376fd5f92720615f8,
0x4f846f0861e21f56eb4670af3e21f50002d85f95f871e3e20b20aa4123a80d02d80003402910864f80522a02d81355f937d5f805d71e7b881a0004a22b80260184a103626f1d95905916390001b302847c26f0501b15fa0350363206ea4fd312,
0x6491692ad0707b838c18a0c21406476463963ba0b30c640d3d21b20867a031f0001d73381b203772b6391f526f2815f70265f62b70181d91f50001b15fa0363124a10260251f55800522a02a50fc1692d81f50000723206ea16942581a2d8052,
0x4fb1eb0000030080252807d70005a50370724a00030262811eb00000b0766f87d71eb07232075407200027726f0034830003473084a04fc1760030081f507305a31f48329b2ab1b103503662d59164b3124a162c59064a03c20302602562b279,
0x3383121b20344fd50107208b5a577a7791740720004830285f70313385f63124a11b22a056b56c56e7d72a31eb1f54fb50138203d0617922a30006135a50376124a264f01f57056f1f506173837d6ea3207541f50002a27151551f50001eb00b,
0x41c5320001b272b41178e0b318e3990b300007262d59105105262c5906ea62b2771760080251694251eb03a31204119b2763dc3db79213d0ca00b3ba0720002df72b78e7920c219b3126fe4f87b87ba1eb0003dc3db0d07920002572a0028031,
0x19b39e0fc6ea2792b51ae05e39d07200003a31304a10e2791540fc15619b3dc6030000724a12b703147c27749a62d05105217600300801862c6ea2c52b462b18c19b01606205d4762793890b33387271b31366033f677a5322581c20e41cf7be,
0x82b802602562c6032ad4a262b3387795f910e1b23825f815472b77f41a5a47925a319b1915a20fc6ea5a027905e5045a40004a12b704103147c27749a62d17601862c27662b6033381b272b0724a231301e03427907200010e15441a742792,
0x2b77212c52b40160624762794fc03404905a33e2262b70000870883905a40002a31b15fa5935320725a431203a0343384fd5011b208b77a1741f55915902772b80267794a20371f50002a056b77956c1f556e1f500004103147c27762d176003,
0x2ad4a205a70305710e2db1541912793dc1562b80002b82a02775f65f72a00000740700775a42ab31232073a2037b883407000004103127749a4830030085932b702527613d38100b3904764fc05a2ab64b64a64964764639b39915e2ab000,
0x8815558e39a79558e00000300802629b4a205a05703703264f77934857008756f38629b00004103147c27748362d17600301862c27662b2b802601e13e27903431310e04a1543381b272b41a79219b04e0502c539b1522c500038a4f604e04e,
0x80262ad4a205a03703904e7793480872c900025729b4a037d4fb0734a201f77829657017756f3277780007ad0327990732980871363860730006135a50376124a264f4cf01f57056f58e32020375417037d72206137d0000737384fe2a2087,
0x19119639756c0002ad2616da1f883b00429a76f29c05f01801471f2ba06c56e0000080172a42ad00079007e5925f54527de13208135c7843262642c931f61109609a34059f5671f50702a056b2c53124a103a56c33856e1b2778591590277003,
0x6505f0822bb1771944a239752739c1990d13d719400016c16454f4a200019119439752616c19400003274308b79908d56b38906c06d4f756b00060713927a60960856b4ff6e40650212ba56b00056c56b1991a639756b0005523d81a956b000,
0x8248430727a05f06c38c0874b915a15739a5690003963978254b900008c13c56b56934227d13956900059f0404b938906c06d3075695690005a10861395a01942ba0216e445e31c0824702332392e94b922324b36312724d3614ff03d4b9000,
0x1a27a04204034508c13c13d1942831770210274a228252779908d56b2ba39706505f18539c3a30b819400006c06d4f756b0006005ff5fe56b2820276e431c06c1944b91991913d75523d80d219400028460003f5ff5fe56982f34538f46e040,
0xe13c29a3894fd05f13931a2ba03d0212835690001b502a2610081742a12a400e01e26e1b03ef19456904b04c03128227a2e947082f34538f04408205f38c08708d4ff0934b915a15739a19400008c13934247000006c06d4f630705b2e9000,
0x4a239c5271a51ad16b55354f1fa0cd5571fa00000300829a29c6da09405f69076f03671f31a34706c08c0973172a836315a39a39c0c20c10c75535541fa6900003963971a13630000420403472fc31c03106c56900300829c69024d0002a12a4,
0x2a516616855256e00031506505f1262b12a201b1940000301b402c02e35c7ea08113056e1941f883b24d3406902a12a400e29a29c05f36106c8221165693610007741741fa38c38e08d36100008c09713c1394fd27a28503503417702731c284,
0x2fc4d900913217500500717600304847834905b08756e3881944a16c77902a52a201d1940001661685527900001262b12a201b77800006006529e2b32b163f63e63d63b63a3963975c90ca1671625544f21ef1a354f4a100006c06d2c06c701d,
0x2ff46b0000050061301735b649a2a12a402803101000e33829c69f5b501169e5b429869d3745ab03956303828156b0354fd08a1e21771f76d923b12a0db1742aa80e1ea40a4051bb80e00011e46b14212a6d54ce12a0001b602902b26447d2ff,
0x38c08d7de0001760030081d529c05f0180252aa0203ae45277448250803603528b4fd03b56b13f38c37708a3ae00002803a27445200013217579039a39c0c60ae5523a13ae0be0a546b2df7745084bf18d3d15390aa1e51db42e3ae0000281a3,
0x3129c29a05f7de2c51742ad2205082602837de00004e4fd13c38e38c13f08d2983381e20321b21f76d923b22012a22000003504528104e0007744822aa5080354fd13c14038c2c500017776f2982aa0322ad28128c03b26003456b4fd13c1e2,
0x26e0051f50000032a12a400e07000038e38c13f2a000004e1df4fd13c36e38e0860980914cd33c76f2985ab3ae05f5ac0825ad13017378411e17a0db40f17a0002aa38c17408d11e3381b23ae00060960860780e3ae2a12a447d00e01d01e028,
0x28c2ad0160142c52ba06c2c50004782ff2fc03531f00002a02d02f1f502973e7ea08113081c0082ad2a12a474e03227f76f28360003f5ff2e95fe45e05b08229c05f30377939c3971610c50bb0c43993d719745481c00015d16239977900026f,
0x55754f1ef37d0001b259680a78405a3714fd38936308611e1dd1ef3b65de5df07339939a0b51a10c53d50730000c179542f07300008a09b09a77a3321ef1b13f905a00001e13c28128c4fd03456700071f5083120002a12a474e13c01e4fd034,
0x1e04e4fd31713c36e38c0870931404b92ba15a19739a29b00034531a0322c500600802529a63331206c0730942872883381b176f03108108c2a834031713a36315a39a39c0c11a10c70ae3a10a58280da1ef5548280008284215500e4828000,
0x252574fb4fd3170312881b259603780a78405a4fb0000350456c727b1681b259607380a27f78416105a39952719d4fb00036e38c0872570356c716851b19d39719715a4812570004fd3170930314b928b19719139939a3d60c92570002a12a4,
0x14019756239a17679056f0002aa2a02a00000356c774e1767908280008284fb57036e38c2a038e0872aa08d3ae00833808629b0373427de4fb0004a00082a12a42c513c0454fd5700002aa4820354fd08a37937713f4a000006c29b006008018,
0x3556376406c09709649111e0310db1dd33c40f6a51ea6a46a36a16a046823323935a2390004fb00913217500701b7ea2df59680a56f4a031a31203207306c0730000374a082805a4fd4a000034536e38c0370878284fd0932a006c2a83174b9,
0x3a339f0bb0b13d651100017411e53a0861645113a318517a00038e37451208917a3177de0985111971850ba3a339f3d60b17de00012a3fa3fe1dc0db40f7de0001771f71ea6d940f23b12a0db12a0007de17a34017a00056713c5b90144fd5b8,
0x3610001944fc19400081c1941f84fc29c31f02807305f0820050061301730112a12a429878433801062103203869f62028169e61f69d23934536e83d04e1df4fd7de06c31751108611e1dd3b659b13859a28c59981c00037351108919718539a,
0x2c3e71b04d933b02a13026e4d407005633b00036107507905619481c4fc02902b47847d00336100002a02d02f4dd75112f0291f581c00003002e4f619400036107081c07c06019402a02d02f1f50292557ea13029e3546e402402128127f032,
0x6df3e65985fb50a06c06d4e17de05b64d49d00850a00050a07c0600656e43162b126557157457250a0004e17de05b64d31631d0080180250310a028b5fd03860050a5fc5ff29e5fe6fb39746d70550a00029a05f5972c55960080a07de0001b4,
0x34538c04008d27a38e15706c3975b700007e0800855883e71301b026e3610005b75dd36113407e0800856cd36e7ee33b7b61b07dd6fc3e70dc50a0750790566ff4dd00802a4a350a00007025909e09b50a02a33233003250a0003490323321b1,
0x36173e08113027b26e0082ad1b02a12a429d63367a06005f6326796e563167815d39c5b713c5270c00d11a72e93973891570c165909727a2ba6583d718576f6570914172834ff1ba22b6776760fa1c91ca1cb4530fa00044543d2d00fa0fa000,
0x7e0800857363e71b07360004fc3381f807808113029c29a05f6e557c6902a12a457715d56938c82208d06c38e56900057b57a5781fa06c3975691570162ba56900071f31c1742ad0421fa3401fa00000801871f24d06c4ea6906900001b502a,
0x2fc0090050072b37690605776e557857c57a57b72800002d81c1f50030042a17285776e566957857c57a57b7280004fc75102f5690000301b402c02e7360750790747517f231b6e513407e6406ff36e6410086432a16446457360000700fa569,
0x3880fa27e6907787236c782805f19d27031539719a77800006076529e0166900001b303e3fe33d47a5981355972b10fa00007507907472813407e0856cd36e7ee31b6ff0082a14a357702d5787f257a6e557b57c72800038f56902902b728264,
0x6c2c500801802528728829f76f0330312a84707740002c529b03231a2c500057077431a0080322c577400034538c08d38e06c29b01802525756e0001b602902b2642ff4d91f531f47d2fc0091321750050070480451b259605b17634956e087,
0x1402a038e1743ae3fe08617734280e22029a3ae0006416435702a12a464501d6442c550806c57000000601829a29f5fc6455fb64478431a50803206c05a4fd38936303d0960971390c111e7952a81ef76f55428d13e5700007ea33813056e774,
0x81e16c39c57000038e5123740895100ba0be0bf3a839c3971863da0984cd12a81e12a0006e56407741b25fd57034536e38c0370873ae00600801802529a2a05fc06c5fb25778400913201b56f3ae0002a12a474e01d01e03603556e29b4fd06c,
0xa20050061301730112a12a478433829801069f62103203869e62028169d61f4cb56713c4fd03531c06c58d14d15d5144cb00034536e83d04e1df4fd12a06c31717a5706d923b22f2324c82de2334cb11035a4cf3a93971897824cb00017753b,
0x73e0811303540082ad2a12a474e29d03263306005f4f26326e577976f63139c28303f2e945e39705b0c20c10bb30329c1971851613454543a83e513c08c1a908d4ff3ae4144151ba4540000d81da5543ae0007781f84fc31f07802829c3ae05f,
0x856cd7da36e25924e7ee09e09b1b06fc7dd4cb02a1b13496df0327de07c06e06076531629e13826933d0540004e17de7de00033232f0324cb0003490323321b13f36df5985fb7de64d00801828729d5fd5fc7de0004cb02a02d02f1f50291b0,
0x7ee2b376907e06064538f7706446436416406e50564dd48212f4540007511346ff4a30084540000301b402c02e19431b30e13407e0800850440626ff3e70081b02c24a302a79b36113000e2727de00005407b07150a73672807045413407e080,
0x38c7360000291f500300412f2c232d6c300e0811305a42723326987360004541b302876956907e0856cd4540001b602b2640091320050077ee2b376907e01d72826e1b25963fe59759876900000312f27811a72800045402b264009132005007,
0x42516950a0006e52c157c15e57713d57b52357a70357807b00000700827707c0000030042772b30077f200007e0856cd4540004541b502a02d02f7365697f231b13407e0800856ff4dd6ca0080561b02c26e53e76456401f16443f064309e641,
0x76900005658f7aa37708d07b00002f1b302876945438d6f808c0811306e97f207c2b32b46a883a0090274832771b15fa1765f95f807b50a39439b35f1524522743405230861520001541522be13d39052308d4e73f80931f05563f91f9152000,
0x7360621526ff02a02d4e230f30e08104c0297ee1f55a412f3326ff0006ff02926407c0090052b36ff00030e4f61b213407e0800856ff7b60081b03e71f107b7692af0132b128f06d0314f831e0a40384f76ff0001306df00b3ea1b10a409e776,
0x1b125849000059562f59462e5934831751261675524d008a4c16dd4c100034712219d41e5480b91e94244d00005a708c5a633e5a56a528a6a40180161356a32706a10386a034949004349c0264d022c4c134c2454c100007507906f0747de,
0x2a57de0001320964833470357360004c12fc6c70354831757902a22a501d4c100005c29e47929a1b26301525954c159417847a59301801648327017516703855231516904349c4c100077a49048333217516708708c5523494d01a10b03e5152,
0x5a65eb6dd3895a508c28a33e0180161352700383495f068d5f168c7695540b941e1d467243567168b68a4422cc2421520001e91ed4357690001523320881520002fc6c70354831751267902a20740006dc4c10864c100017700954f27416c018,
0x2ff2fc0354c100005206c4d92ff47d12003e04a1760030061a37de68e13273648338903549008a3471520004c168e5ef05f54629e29a1b26306750745e915259349059459568e00048317512616755215262f67462e6734d05a75ea08a08b,
0x47568d00005005f47d29e2b401d0252a268a00013208148327749a5fa00368a09a3470352ff0514d005c6ed2a71b25f977a5f84d00004d038c09f4d00004fd03e7364d85f95f849039e39c7be68a00009a38c38e09309834003a72733e4754d0,
0x22d2914b01482490224c04ae2444ae0002ff2fc6c77902c12a501d7be00047d28f60903a68d2782bc04a60833e33260708968c08b39009220c1a339e39c7be68d0005215220c520c0d33dd20c00038c38e09268c00001d2c12be01502228328d,
0x3db7be00008908b4c03901a309220c7be00048300917500576768a5a468d17600326e1b27be4753324ae03e33e68c08908b3900924c01a35215227900d32ac27054f63018f0d762f41e62e4ae00039e39c5270d14c00004fd08908a33e03a340,
0x59a0863dd5993400c51983b23d35981305975962713922a000034738c38e08d78468d59512f5942a02ac68d0003f977a1b21da6ed68d00003e04a03533e34731a7be0863900934c01a318b4901a15953ac5947be0007be49039e39c0d10d30c5,
0x2ff2b368a06a12046b1ab54f24900005206c2ff12046b1ab54f4b000006d0600784fc3881b602b2640091321752b332a0522ff47d47904a0480031b25963490870fa0654a13150fa00000549a68c0007cf46d59b09339939a6e53900cb0ca0b5,
0x3fe68b00033268b7cf46d59b0936e559a34959903927139268b00039e39c0d30d154f5551a41760d65574a453c01d1402bf68b00005c06a31703a29133233d0892910006fd66f00326e1b20393fe34908d0937044b90c519852129100005105f,
0x6a2912b41203170d50d703a24933246d3f96fd53c1e966f09317670441816924900012f08908a26e33d3470372490001b602b26400913217532a4b02495a468b03e04a11a33d0894c01ab1a354f68b0004fd29168b12f08a26e38c38e1b208d,
0x59f0937972771765550d50dc79341b3f90f14180af0c840d5344651b21da19327131076a2b46ed01808d2d676a00000917576728f3f92851767901d21b24757972c141122d01d18c4a879700059512f08a59468d2a705c68d0004834ae17505c,
0x6a2b412031746d03a2d66fd0f12771761da0937044b91691981633a43f90dc0f10003903870861da00017512666f3f91760251632761690437043100930393490f100033e6dc0930863902d60002a039e12039c0d30d10c53db5a10865a0390,
0x5a40f103e04a33e76a12f5f80894c01a36dc5fa5935f97be2a705c7be0004ae26e05c06a78f1b22a71da6dc08d63008652162f5220d30c562e54f3960d70b541e6dc0003325934907be12006a76a0004fd2ff62d62c62b2491b159368d76a05c,
0x7a50251a11a32753de19d15200013208148327777a5fa0031d55f85f94d00000780652b317800927717650a4ae0000fa68b4fc1524d032a7be05105f5462ff47d2b403e04a17600302547e03834908733e0934c01a37de68e06a4ae4c10fa000,
0x3803947e7a47a516e03e1a333d5211371520003494ad7be00000312f2753326fd7de0002a705517829d0164b12194c702568e2c116706a1204ad0004ad4c72454c70004a94b12454b100017616955268e00008808738134908c0382f747e7a4,
0x1751673f95351e91ed1f40b043624900038e0f181146d3930f100039c7a51ad2c14e150113d0f100003e2587a21207a506a7752e076a00008708c3493470380353006dc00059512f5942a768b00048300917501d2b31527de2a705517829d7be,
0x4d026448327700b74d1b20256ed34777313d06a2c124900064805154629e1b24ae4d032a15202b1b159368b77a6dc76a30003834964708d64658f1780f106a12046d24927717616968d0dc3a45550ce0b10d33ce68d0003f968e7690cc68d000,
0x6133f95356121e91f40b06115491520001761696dc68e0dc3a45550ce0b10d33ce1520000d00cc5210c51ad4b93db0930865016dc00048333217512604a6fd7de66f2a717605517816968e1670d047f55562d0d762c3f962b16376a000132081,
0x17616940d1633903f90860dc3403a45551980ca3964900002772781751673f95351f41630b041b0001761691633f90dc7843a455508d0ce0b10d33ce40d00005558f7aa37708d4ae00047929e3001b203877a34908d58f17815227766f175167,
0x1e400029e3007be0387be00039034903827001c16e1422b25214ff1670ce0bf0893d815200003e04a1a333d08978f41b34908d52116e0d327054f18f0d741e40d0001a136351d0c508d52141b00046d76a02b1b149015262d62c62b4ae17841b,
0x7a52c176315e2a76e50551e400006a12049012f68b2a759363005548326e62f1781751261b262e40d1527be62d62c62b1e402516968e2700d00cc0c66dc3e008d08b00b1520002782751676136126111224120d572b1d208d5540c85c91e40c5,
0x2b300927717650a4b40001521e46e546d0c60af0c815e12f68b2c12be2a759302516e0156755cc4835d427529d6745cd1755d36fd6c762d6735cf55427862c1f41d202262b78e6725d06715d15d24a94b42164b40000554ae6a812f6a800039e,
0x77a37417412249f3e60410863401e400012f04e68d00601229803803d4f733e0910897bc0fa0002b42b502468d00012039c06a0d10c50d33db09609838e24900002e02f1b302845407c5d65d568c0fa0620762b468d24932a5a46a81784b4078,
0x40d00013b15b7bc4b90897be0001e412f5f80fa15200621649f2c31df0122160002162810120244f24a803879c4f72160005fa0365f931e4a816451218d18e3e03ac0b12160002b42b568d1642811df5125fa31e18d18e5f93e03ac0b1152000,
0x59512f7be7942b268b5932810260224f20384644f779c40d0000067945945932810124f20384644f779c7940003741223e608673083478e0d00cc3e049000077a3fe1770d77be22d03131e0384f70987307bc08933e4b91910c23d60b10d0412,
0x49e03881b31e05c06a03677334576a00049f2b403606205d56331a76a00079d40d7be7303400314f831e0384f76dc17449f46440d00077a3fe08b0d738b0928253990c60af4126dc00009609838e7be00005c06a38177334721640d0db174490,
0x4f761f0981424097bc2a55aa0891645a98253de4b000001201128129c59359429100040d0061632980384f749e1427970000120112812ac59359416300029e68b5932810224f20384f728014240d00079e49049000040d68c48307c27776a025,
0x59307b0004b07be49079783439a0d10c50d33db4b000059512f08b7973476fd79700017477a08b38e1422a52a216415e51a49000006a7733475a56fd5a65a849059512f7970081743fe1ea4b029829129e29a0245942815934b0000621038620,
0x864b000000817477a3fe59512f08b1770d71ea3476fd07b69e29169d2986210386204f761f09879c4093401bb23724a4cc2334ce11022a2190357194a851a16479c0003076e72192190005790fa22a5784a85770172e822a00029a68d594281,
0x30746a0002e41ea08909f6d74095aa5a93d63bf0aa83a00006205f05d5085a47be3400314f809c83d52a53a0a50aa3d10fa00049f76a06205f05d5087be04134076a0003812b408849a82e76a00076a05105f3814b079c49f2b449a03182e340,
0x7be38e3406f831e38b09f0923ea37f3e970b0f428b6d70177074a858619d1db6e55860000512e41ea07b29108909f6d74092987071bb5866f800006a5a65a883a15231e69e03869d4f70983407bc08909f70b38728b46a0171bb4a8237035584,
0x8809c1447d13470231df04e5a50372811b15935055955947071743fe46a05183a4905a85a646a00031e03858b4a61645123ac18e46a0004647970386fe70700076a00817407c77a3fe59512f5f81770d70fa38108809c82e3470235a503746a,
0x1bb1ea33e40a0927aa0002a20252982a10117aa1787aa0000310410432fd4b000006a77334712203750508678f3401e23f50411ea58040a33e0935860002494b058646a06205f05d5085a47be7d13400414f809c14438c04e09f4fd46a000381,
0x9813b4f722d03804331e83a00038e38b09236b0000517aa17477a3fe59512f08b17734703758601c14222d4f738e03b06a33e08936b78f7aa00029c2a559402459328158600079737479e5867be34077f4b046403803b7aa13d34738e1e2037,
0xca3cf6fe0007aa6ea70439b59b0cb0ca59a59983a49006a7733470377943744ae12250578f2d679400059512f08970779478f0416a87b43157940007be36b3403dd77308b65c65b77f65a65765849000017407c77a3fe79d08b08917736b7bc,
0x1631e400006205f05d5087be0413405080006fe06205f05d50839b7be0bd0ca3400414f831e03818e4643cf83a6fe00038179408809c1447d13471df0372811b15935055957075940086fe58629a58b2910382986fe0000516fe39b83a18e0bd,
0x985a93406f80b10ad3d683a00039b15221608883a31e18e18652a83a0000311df3400120982984f703883a00005f05d50839b4f831e0bd0ca08b18e36b3cf50800049f5083812b449a0330313400960987be0863474f71e47d10360385954f2,
0x72b46a39e6fe1e400817407c77a3fe59512f5f80d750838108b3475a503783a7be34004121605179c0882e46f80890ae0b10ad3d683a00039b36b31e0bd0ca18e3cf2160005a65a883a0511ea79c58607b0880112e429808909f0384094f75aa,
0x2d5461f530f5a412f04c3326fe00026407c0092b31e400013407e0807ee7da30e49d02c02d1b200807c4a31b00695081302b12af0135080003817d13f30a40d61b17766ef09e3326f209c50800008513208135c78432674d2644f63381b269f,
0x31e46a2e400008c08e38b79c0000320497b626e79827208651c39e39c0d10c50d33db46a0001b60290307ee68c54626e7985a412f33210204c7d04f831e0860474064f708d1da1e33f953c1da00006d06007850874d1944f613002902b7ee1e4,
0x79430f04c04b4f732205129e02401728129d12f17276351c7451202a106a79400015209970712f33208c08879c3228291b032200026f28103168d34214470700005f05d79c2e415208b38e38b08d7940004f839004b08d4f715200033204c4f8,
0xe51c3f92bf4c01c314040f1c300038e38b08d70700004c04b4f708d09970749049000030230f04c04b4f708d09970749006a12038777b0553941a85521a60d075d3db19b7aa00031c79c04132e49000012f08b26e34538b03104475d707000,
0x1c305105f54629e30230f02401704c04b03129d4f705508d40f1ea2d600412f07028374375d03d1c300027d28213a34240608c34540b04417b75d2a12d60001527aa06205d79c49031e70708b0971c334204004231c1c300003204926e798272,
0x75d1200443457c91774a25640001b502a02d1c313407e0807ee5880a01305641520a433103f04b28330f31e01305d28579c0423327b60321c300005105f54629e30f1b004b5644f739e0a41645225640001da4f63387ea1302610081747941b4,
0x6a75d56412028c03428112f17251c0fa00079428203634531c7c92d61774a21da0007450702a127a13938e08d13a32f28203c2d62831774a228200012f5f829a5f90555fa2a127a13938e13a2822d616415d51a79400039e39c1ad2d600006a,
0x2b26468c33229e6fd01d49571e00058076a03733d71e09200500638e29813d0112a271e00034549513d76a00033d3320921b138e13d2a249502571e2a139a05516e17871e0004e230f13029e54648802401702903303100700817429d3401da,
0x1f1422a22190003401e21770d71ea82e00700817407c58614207b69e29169d29862103862061f4091bb2374d124a4cc2334ce2190357194a839a51a14f1643a321900049f7971422a52c101d82e0003e737477a08817449f46403834971e029,
0x49f46403834908e08d37938e13d2a24950257a22a10551780f10f100059512f08b29a38e4ef59408d03759334903871e49f46407b00000702428171e00078438072b71e59512f08b38e4ef0990372191b602902b2641e268c07c76727d2b4,
0x5ff5fe82e38e4ef08d0993493405ab5ac5ae70b1b13f62625b01ea0885af40b3e76fb7e93de3da1bb0f039a1640b84297e900071e74507070b00009708c34033203b1b14f708d34926282e0000326fd29834531c76f09729634013d03b28b719,
0x22d2817670f100000700817407c26403334026212f5f871938113029e29a71e5f95fa26200009909738e71900077a13029e01729d70b03634531c7c92d61774a22620004f821913029e07b0f100700817407c0240172641b029d4f671928c600,
0x6c716e05517868a0003407193814e70f112f81f0707450f100059303668b34531c49508c2d600f13c15d29a39a18f1ad1783b23c50550ce4fd3cd18b4e70000051302643813407192190003400f14f20384f749e7d713a02728f0f100076f022,
0x1400f100002902b7ee26468c17512629e2b44ad04d4f749e30014204838134908d4ad0004f84640880860387de3494ad5853894ad0007e94b026221929e2b468a3400f17196fd0333814e770c48368a00002902b04d2641e430031c49e30768a,
0x22d34013b2620004f849f4640383490f129e7ba61303761261120d26208e33212f40d27e5850090220166d128d58040d00072b4e712f5856d178f2620003323e70874e700034513d7ba29276f7ba00000500613079729878472b0113e72a578f,
0x5ff6121965fe61153f1221dc4227e900008e08c34934703804149e02701c22d26200026200513049a78472b0330313400860993e78374f759503816327e1630002b426274b0397ba2620002627974833321b009c08820d3e726200000970c041,
0xb10ad3d63e20930b04fd1780557e900040d16338113029e2b41f93407e974b03370c48340d00026233212f48263062f62e7e90384f749e13a02722d7e900004103170c4831f900027e58576f02216201628129d28d17570c1670556006134fd,
0xcc0ce0eb50a3cd17818b0554fd7e90004f84640383497ba64761303564661261120d7e91f972b3e608878f58009333d58000008e08d46d3f93791ed1e940b1770d53e758033d0934fd0551f41785654361690162981f900016779f53529a0ae,
0x44223c23f2092c64550fb45500058003670c34583907149e0383497ba6d138108716316300002502701c27722d03107100034908d4f73790433401f976f29817650a1783c55220550ce4fd3cd18b16300029422d1391f900016c76f54f42d298,
0x2b468b16374b03970c3453497ba6b06116418396476d14f83816af61264064608703361c08d6ae61427761b3791760031c60dc0da1e645535f3f87e92946ad6156ac6171c60003f91ed1e91c64361693c55531c60000dc0da1e635f61a61843c,
0x59512f29158629858b03858b0000330310712a50244a228f01a2961df12f17251c1c60001774a24a20004ad4f640d1b15931c600513049a78438172b0f149f0360313453400970f10007976df0860883403f90311ed4643f70380f10f100029e,
0x74b0390333453494f809708b34077a13008d29e4f701703b28b1c60001c64f858b74b03934529813d76f29658b00058b29e02401716428c29d40d77a82e34720d3e708608834033246d1b15483f558b00012f5f829a71e5f95fa40d00013077a,
0x3fe77a69d1770d71ea59512f08b2913472995a56210385a66204f75a861f0994093407bc5aa1bb0895a92374d124a4cc2334ce11022a0883bf6f80ad6f800029e01716440d28b29d77a6005ff82e5fe20d3e708846d3328257691b13f982e000,
0x68a64206a1200f100700817407c2641b04f658b1c66f803134082e29e68d0171644a240d28d29d22a5224d131703471e17251c22a00005574550c18c4d10000860973e720d22a00013038177a09959512f4f729103829882e0004f882e13069e,
0x5644f704282e00011682282309738982300039008e08d20c4f756404320c00082e1b00330313e73400865a439008d4f72d646d1da06205d2a439a1641ad5221da00029e02401756429d1da1da00047947d06282e00064805105f0fa02c1b269f,
0x3994f40000172714f40624ae1786e52b019e15e2754f40002600400444f43404fd00e0972bf3901404f400005c06a1207a948a2b52b204401a2757a90001b05903e75915928230000171644a228320c8234ae2b082e3400310417a97a9000099,
0x59239b39959115e5902751c20004fd2a40445c01d23194961a113939b39927a0af1b14124225c21c11c25c13f11c20005225211ad1da00030f4f805d71934004204031c7a90001da8237987a979c7073f91d23e74f427204431c3192d61a146d,
0x313905f608d5f54f71da52d3ef0ce5825543151f41d200079c7071c26da09400459303681b71f31c5942d659546d39a3991a01c20000081744f412f08b08a39008d4f72d60433401da1640cc0ce5541c20621f448a2b529e0441d23193ef1a1,
0x1614f40001760257902b439c39a5fc0ca18d5fb53b4f400002201e2be7a900049f31e4640381c20000301b402c35c1307a91c205c06a4881200081744f41d216420c82e08b3403470401d200048a2b529e2b20441a601a34527508c08b1b05f7,
0x39b0551a13157a90001b602902b7ee26468c07c5a41754f41f57987f748800312f05d3f933253c69808d66f4f704604731e6980001b25fd1c204d4f749e01b4f405c2b414238139008d4f400031c03704170833212f27d7a94f42780486c74f2,
0x6410971774a264039029e08d5914f75921da0bf0cc0ce1583d83633960933150ca5571e91f442d3f01ba48667f67e67d67c67b43e43c20848600061303619d6123026111227a918782e2b529e15b59136359281d81d00071e12f51c82e000178,
0x6322a44a463159159281d7c93194960045827b41393c30b027a4111b13ae00003619d7083326e50ca1a112f59a31529827a5991361582831774264281db81d00064205c06a30f48812000817407c1b059003303148775d34001381d3457c908c,
0xbf0cc0ce3d859b0933ae48a2b529e5915927dd81d7c931917700403c1a158239b3993c352d1ad0b016d65e0c215e52f55765d4960ee1c11f442841f2671b14af30227a21a48c01352f00003619d7086c73026e50b505581d81d0006330623ae,
0x52f03631c1a01ad39b7d00004f869149f2c113d52f00000807c1b059052f4f831e7d009708b03248c41f39e0d10d30c53db7d00007cf46d59b6e539959a1a15994a402401728c41f00039c39a46d48c00003303134071939008d4f71da2d6164,
0x33282562f09309262e4fd4f76c718f1612a562d83f2b459759878472b53b3ef0d762c41162b3ae00039e39c2d649e31c16e7082c316181d0000055b649a5b50315b42194860007ea33813048679c70765f7d028709400459381b71f59459548c,
0x6306970384fd6e74f26c783f1621612b43ae2c15970db1395983fe28f1778240005a479c09f7da72b00b3fe7d14fd1771a128f4f27671411df2600001760034826300628250930928244f76970384f21623ae20c0005a479c78472b3ef062000,
0x4ae6dc00078477a6dc08b2166dc0005a479c06209c7842160d636b3ec6fb0eb4672d93d11f483d6fb0006dc7306dc00039e39c0d10d30c53db26000031c31903883f0000370360417083400ca71939020c26033282512f36b0930924828244f7,
0x890924f71da0380cc74012b0554fd6e73156c75f663c1ad0b55f563b63a0625535543ef0f84670000dc1e34280620007843ff5543ef0f82160005a479c09f7d100b1df4fd1411a149b6fb0004f831e7190383404f76fb6dc70708b46d41f6e5,
0x33e7301910c23d60b10d041246700083f03720c6dc48682400700817407c1b05f74676dc0001c200700817407c6dc1b06dc00039e39c2600d37194f83907082d60bc0b54f709108d3cf20c0006dc0360417083400ca0cb7193906fb33282512f,
0x3e70d61787bc09f0893873ec1f40eb1de2d96ea2d900013008d4863870bd18e1864144111de02317817800046713008d4860ca0cb3dd1973e01641582b246700039651d1641582b24860008234ae29e29d0178240003fe77a7bc0d70897044b9,
0x2674c34ba23711023700055468e1f42773ef5f75f55f668e0004f831e1c203903817407c4f71b00993402d934508b09c77a33246d13008d1b148638777b3f60ca0cb18e1864ae8243dd4146ea1e60e80c54192d900061361261120d4675a43ef,
0x70c00003104327749e02523700009739008d4f71da0430380bf0cc0ce4993153d81366a809329d6ea62d1ad68e0da1e623727732a17616962c41862b1690005f779d1875f61f94194165f50210ee1b90eb3c33f02b250a0b00e04703ce411462,
0x31549103801c49e3550006a81f46ea35555419e0d00cc3e035500008639008d4f71da0380bf0cc0ce4993154123d81366a862b29d62c62d23700034570c64108c6402373400971693901b008d4834f71da5930380cc0ce68b3153cd4ae18c6ea,
0x970990863474f732a7d10360385074823156ea05535500003104368c4f749e2b41423550001302b470c61303703604161226233234061112f20d48263012262f62e3550d51b040b32a1e908639008d4f71da0cc0ce5542620002373ef176355,
0xbf0cc0ce1583d83960ca5571f41e92622404411fd20e20844e44e00043e43c2082620005a426234720d8290363e70d682e12f1df70c3810991444f72b503801229870c00013008e2b52b239013b70c00008c09738126200026272b381355340,
0x7c1b059079d03134070c44e3810970990863474f75070386ea31512b05569800013044e61303661233261112f1df71e68d29e2b259113b59239008d4f75070386ea31512b05544e0003457c96410971774a264039029e2b208d4f70381da315,
0x44e00005c06a22a13008e3904f34860a41a14f703803c28348a0174860004e238137402c1b209c32a5051b083122a00012006a79c50739000b09e4c01d200009c0a438e50700022a1d26984f67d01b25966dc64205c06a1202d9355007008174,
0x59f19e7c932e0003996e54ae4860a47194f71a031a31e81b04604132e4ae0004f839009d09e4f74fd1a031a81b0460443324860001d248679c5074f839000b09d09e4f74fd1da0cc44e3b558832a1b283f1b07086fb7080001b118b3f35350d8,
0xa44f73797a931e30f0387a900004328f01344e29601a2b56cf16431531741b7a97a900004603633202c04475d44e0004f839009d09e4f73721da04316428f2b501a2960460363be3328231b448600048c7074ae46d39e1208345a17195a04f8,
0x22d01a83800025105c22a13008e2b44f322d01c03849e25100079c83f5075057d10363900d609e2516f22510000070087087a983405c4e202c1b232a50579d1b133270800048c4ae46d39e83471939000b09e4c083400013032e05c06a120486,
0x7100702401716429d4ca2835461b00313e775d1b403d3494ca00002c4ca32a34928c03103803d4f73170a44d15224ca0000a02b46da4ca32a3491b00386fc49e0710710007080a02df02c1c232a0311b079d6fc2518383321b10366df2942b4,
0x2967c913c3414ef00002c32a03333203631b31c03834909e6d16d10004f830f0a402c4f737203809e3494ca0004ca5074f838113008e08c29e07108f4ef01703629d74550700006a22a12013008e08c29e4ca4f830f0a402c4f73490384ca000,
0x83805105f5074ca4ef06a12046d44e1b402c3e74e21b013054605100032a1b00330313e733244e0dc1e61b16df29e6d11642b429422d01a44e0005344370b16d10004b06d14e20a013000829e5460240171b003329d28d3e71b470b0360344ef,
0x9e1b01760060083e729e2b16e46da47757134908f57203909b57426506556513833d26947700008012f4fc3881b602902b0307ee26468c2ff07c08600917529e04858534927e38208e6900654a13154e200083a6fe1c369813407e0807ee7da,
0x35c30c13029e6e42614790210081742ad0314a229d48b39e39706515b2ba4e200003035c30c08c0403454770004e24774fc3881b602902b0307ee26468c2ff47d07c00917504800334927e0876900654a13154a100013407e7ee45f4d93164a3,
0x3035c1303540081742ad2a42a14a216415d2836e53996000ca5ff3e05fe08c8254e20000600784a102a02d69079b13029e4790296e42611340040214e271e4f203269000008012f4e21f502973e13029e6e426171e0210324f2690000030,
0x12f40d04e1ae34508c3d83d90d02650000301b435c13026129e4791742ad4a229d28360003f5ff5fe4a10441a603d19634555274308c08b3d83d70d226900030d3100314a100005f05d0704e21f502973e1303540082a42a16e77790324f24e2,
0x3173151a136339939b0c24ca0004c11f54ef0001b602902b1f52fc2ff47d1b25fd1ab6c71765fc5550b85fb53b44e0001b502a02d4e226926502968c4794e200073e7ea13026129e4791742ad0244a14a229d28360003f03d1965ff7435fe,
0x4c12fc2ff47d26f6c71767902a52a201d2cf0003387ea4ef13077928728869176f2a52a229c15d01a6e53992ba0cb0bd17650a5072021fe2cf2ce2cb10077900043e43c43d1045070000082ad2a42a116415d77939949b0ca0323e0567779,
0x13031a3634fd34f13c4e12a169100844e00044e7791b25fd5fc5fb7842cf1c34fd36383831a4f219d6c73991611622a544e0006984f538c03205a1c300009f0934b969800003536331a8380007044b98250c23994b90001a136339939b0c2363,
0x68c2ff47d0741760740004ca4b08383632ff31054683800034931a6983714fd38908683819d3824f239913016229e8380000383634fd34f69838c09b08a13c4e146d48c2a11683993a618654600005f05d0704ca4b044e03002c35c822116042,
0x1dc1ea0d042654e0006641866634143f61dd59d00075e3de5071642021fe2012ce59e0006e771e4cb17628008a08901833d82529d59975e59a59c5460c63d83e40be59d59e40440f5541ed4040000dc0da40454c1ed40400039a51b168546000,
0x59d62e62f6db00075e59e0ae0c615d3cb2a12a259508917601859429d59328117540f1dc1ea1ed40240b4240e26db00039a51b6db0c00d159e59e0004041b15fa5f95f846d48c77b80939359d54e51b59e0d140400013c4e12a117616854e3e4,
0x5e24040001301736dd78405a6dd00029e2a40066db0003174a14fd4b01b203834f6db0061302a16e715d13c1b15fa39a51b34736e83d0c00d151577708651159e5f959d5f859d00029a63040409b14334736e83d0886db0bd1863a24141d3411,
0x29454d61361261112242478e0de83a0001b00326fe3de20d1220cc4126fe0006880976876dd59c09b08a3ca3cd0cc6fe0004fd38203d08c33d0913ce59540d59459327b03828040429d1350160182ba59c0006365dd6355de6345e08132625e1,
0x4145dd6fe34770b3d62625de5e25e05e183a0000ae1973a94111d370b0005ea09b5eb8252625de5e25e05e16fe00039639b51f0c20d10d20a60b03a183a6fe12f3ca3cb0cc83a00068c2ff47d07c47904803d17603847e01827400917501d167,
0x42d1d34d90005fa18b5f96945f84d100020d0710d51b040b68c4d94791e90871b272b08d3e10cc0ce55422a0000713e03e20cc0b04123a11220710000b10d03a14121220710004f538783a0ca0cb0bd1a13172ff4a14fd0291b01861b218e3a2,
0xad0b05cd8135060873321b118b4fd09333d3d91b80ce2513f91ef1e94357080000dc0da54f2510000d40d51b068c4d92ff47d07c4790871760031b229a72b08d4d148300917501d1672945520481ab0d20b04f254f5540160bf0de1e929d422,
0x8613008d4d100b5ce14b5cd4f23320161ae29d7a900b00069412f4f201602229d7a90d21ae2811674125520d600b00040433c1963d93d80d07a900008709b45f83400017578408c08d69459512f08a08b59438959359c28116f6f20005ce0b1,
0xb0004fd78f04804913008d7084d169412f40d28100901d2944ae00059c09308a05a08d6940b10ad3d959c0001021b203905a05a0003714fd38978f04908613008d70869459c12f59c00031519b00b14013c49b29200800b0003714fd38978f,
0x5cc00b0dc1757841e613008d41959c69459512f08a08b5944fd5937a90496f26940003154f219b01602229d2817a91ae7a90000b10ad0b055542d0eb59c0001402e349b00870800000b59c0d216f0ce5064ae08a05a08d3cc7080320492ff,
0x27b3a100083a6940cb16205a3714fd78f0871a113049b00329a4f21b15fa18b5f95f83cd5370cc1ef53453700009309f82505a00039639b0c20c50a622a5a76885a66875a54d98346943a114b0b029a29c50600613001178478f49b08a05a694,
0x1fe2cc52500039639b0c50a63a108d40403d6946da0940044d129a4d10001742ad4a228369400031503152549b76f0166da29629d28317416476319655029a8130eb1d378e4040004f538751f04903d0d20b033e3cd4043a109112f29d4d1017,
0x5eb0c65ea20d8223491a13172ff0291b04a11863471b218e4173a270b70b0000308228220005370301b402c35c82211613008c5ea6884795eb6871b04a11a64d10cb0bd1628251a12624f531570849b24103138900300852524029a2927fa139,
0x917516728d54d3e416f1dc1ed55442f08c0be3de6fe0005f10ca0cb0bd5f070b2625e26fe3491b402c35c82213008c4794a11a65541ef1ed40f0d60f83f740e08b40e0001a12ff4fd1b04a11861b218e3a24145dd5e16fe5e03d65de6fe000,
0x1ed4d100020d75e3de0cc54d5541ed18e00070b20d75e3de3df0bf0cc54d1ed42f0e81dc3940d10b07c70713cb0d61721220aa3ef29a3d60881300893827c700009b08c37178f70b0001b068c2ff47d47904804903d1b203872b47e01829d274,
0x2510b10d03ca3e408b0d23e34d10004d10480494fc53759512f08b6dd40d29a5945934c416f28100901d2944c40004c454d5541ed4c40000d01670cc4ee28137d21a24801e1774c44c40003321b13f93f71ed5370002ff4fd08a4cb1b13f93f7,
0x5f95f86dd0006fe7c718e5a75a65a54c40dc1750da7841e62641304fc4d170835977b6dd6dd00012f5f808a29a5f94fd5fa04903d71e4ee33e21a2472483593590000d00cc2517080003e43cb0b114b0b042d55729a7fa1d31ed3f66dd0000ce,
0x6fe0005543cd1ef76918b1640947c700012f5f808b29a5f96305fa62f09462e1742ad16469429d7696001965545ff5fe3d753f0ab1d341218e00008709f45f4c400062162061f6dd0301b402c35c1304794a103d6946da0940041b15fa17129a,
0x19653f59a59b7c70000050062912983a10000d00cc3e018e0001b602926440b2ff1671e91ab5543e00ce7c70000301b402c35c1168221304791b04a11a618e7c71ae4041b11714040000947430081744a204229648747040400000300400e296,
0x6b12e200701d1672941b60291ab47d2731766001965555ff5fe3d73d80d27c70002644fc2e23524b32302e200021a2482173642e22ea11d2e200020d7c734774b18e3a129a40d63059412262f59362e4f258542276f0160224fd29d28d1dc599,
0x1b16d135f0ce3d83cd09318b4fd2ea0004f233276f0161405654fd5dd1ae3cd0b10ad42d3d82625de5e25e05e111d00000500613017329878472b1403e778f36400059512f7c75a708b08a5a63824fd5a513029a5945934f276f0160226b229d,
0x29a2ea83a11d1b13f95357690ad18b0ce3d84fd0932ea0004f233276f0161405654fd1ae3cd5540ad1ef1ed1e93d826211d2411fe2020d745111d0000d00cc7693f90d71b137d4f23321ae1404fd83a0001ef7697690000dc0da1e670811d,
0xc70c65ea20d8224045544244c40d61721b112234929a4780320051301731b028172e14378f2ea0001ed1e942240b0d74040006dd2ea34935c82240408c2ea0006b56b46b34c44047c73642ea00317214b47d0296fe61361261120d18e5352ea,
0x6b25652816b16fd4f02e22e20000301b402c35c1168221302fc08c29a4a11a640e27b0082ad6942a129d60019615d13c5ff39a3713895fe0863d73d80d10ab3a68220001b159317159459540e00036331a5250006895e95255ef40e2ea5eb0ae,
0x59e0d10b80c07fa3e554e09738972e0003496b56b46b32e272e4f233276f0161405654fd1ae3cd0b10ad54f3d816459b4ee59a21a2175994bc72e0001b135f1a60b118b54f4fd0ce0933d872e0005343cd0ce1a60005955945934f276f016022,
0x7083174fd0311404e12982990254660007084f233276f0166b21ae5656b137d0d71ea3f91ef35f3d959b59a5997002232174667080001b118b3f95341ef7080000dc1750d80da78470813029a72e62166857e03262066757d61f66659d1a13e4,
0x5350b10ad18b4fd0933d63d84660ce46600001d2a12a21767903d90000d01670cc18e0b73d313029a46659559459337d3492e26b56b36b437d0006210326206e728161f17616f40f37d1ea37d00046662103262053761f4660003496b56b46b3,
0x61303a12986fd1404f038208b2e200029a2e22e20003e746662103262053761f5370003496b56b46b346600613029814038938208646600029a4664f233276f01614029d4fd1ae3cd0b10ad7083d816459b4ee59a21a2175994bc4660001b1,
0x39a5374c434966857e03266757d66659d1a137d18e36e51b0880d13e553700008c09b09c38237d00072e37d3d95375952e262166857e03262066757d61f66659d1a103d54d3e433d1ed0d10895543e538975e0975370003496b56b46b32e2,
0x44e6db2ea07082283807457f0291b04fc5370ae0c70c615d2a100600829a2e24c437d3494f066857e03219d66757d66659d8380003cd5955945932e262166857e03262066757d61f66659d19d4f02943590092e20002e25850094fd29419d2e2,
0x1a63d80b113842d29d1dc46300070b1438291764a36d26d923222c47346321a46300046d6d10cc0ce1a63d80b109142d3e80e844e00034933002a52900017214b83752951c5346e20cc3493cb1868370001b402c3e71b04d54791304d50004e2,
0x9b46d48c39333b7b65291b04cb7dd1b13f36df5fb3b929e2a45fc0085fd2873b900013c2a11760081683b952e28718680951f54e3b900005c6db4d57b61b03e77dd6fc0dc1e683752903270202a1b13f33f66df29a46346d44e6d13870cc0ce,
0x5fa6e726f2814ee28001802501e21a54629d19d2173174fd03108968f1132e81773fe7802e800000649a2a16e715d5fa03539a51b5f93174fd0d15115150865110003632ff4fd1c31c300069012083813407e0807ee45f7da09e77b46308f4e1,
0x370aa5953a129a5945932814f20224f000077a3b378a1ef0cc0ce78b42f3943a23930e60c20aa0ae42841d0d70aa0006210390381c305f62077361f36e4f083d2e877a77b78a0cc0ce78b2535107774fd13800629d7770005f851129a40d5f9,
0x629876f0220116d92811df29c23222c1b14c82f045b23310b12d36645b00000317214b7d129853178f16218d14075e18e4240aa00059512f3a129a5945932814f20227770000707774f005f31a4f56984fd03504e4f20224f00007734f083d,
0xb13943e20b02320005ad05a5ac39639b0c20a618e78e6f700037178f4c600077777a79e1741ef0aa45b29a1223e678f6f70350363173f51400932972986607800251776d923222c4c82f04c61274c80004f53480880861e23f51ea40a3f5000,
0xc20000ae0c619d4124243172ff1861974043964040005ad05a5ac39639b0a60c50c20710710003fe7803fa36a1dd36a00077a79e1ef2321b11223313730982320006f777b75e2320ae18d53123200018e2322320000cb75e75e00042f4241dd,
0x35c7843262643384fc1b207872b12040c2a42a56db02505f05d1c34ca31a0414a849c19d6c71613993b90004f057905c7733450375785774c85ab0384c623208936a0d707175e40418e0c24241ef1e94091ea0f338740c09840c0000b10ad3d6,
0xd51b040b1e80526c72f968c29a47900312f1727f281f1b247d3f30784d058f39c08d0c40c50bb3773f742e1dc2f900002c0442f92f900034702b03026447868c1260032756c700002a02d2f50520000546ff4b405105207606c3b9085132081,
0xc50bb08d5293773f76686676631dc66666453f3e509108837652900007a4ec47d0294b40000c119753530418a0540003476c70296c700074d37439c12f29a29c14f3a35120a505100003002c34704404030d6ff00002a02d02f3024d00000d4,
0x5140a508953a5105381dd40c00007a0784fc02902b47d47800307600008113029a00300481f4b406739c47d0c40c50291b04a33e72f95531e81f740b4b40000880863762f90002f94d06ff05108113029a00300412f17281f3e74b439c3790c4,
0x6c707639c0c40c50bb40c4b479e3733670861c329a29c00614f05d75006775000000305d06734b81f7500b40b90b61735523df77a6f90871c300047d0280291b033803705f18531730403505d0003a379305f00012f29a29c13017314f3a3,
0x13676573800039c0c40c57504fc3474e306734b0371b264c37c31872b03b0913091b10354ff08909379e3e677a2f95367932e72e70001b626440b1321e87ee5536b67500005297501b502a02d0523010291b018573e3a37721306e429a004052,
0x64c00064c32a52d18518831864c0006b662c55362b1e81f377240b3b01770c94893e50370874fe64c0001b01d124e5536b62e700037e63b63d2e707a4fc02902b26468c07c0091321262b17ee63f6b663e31730404a048045343315292065738,
0x47380006ff56538013064c4f602807c7f22a75650000291e464c00073808113064c07a3884fc63b02b2647ee63d0096b62b163f63e31730404a04834331508706556538613556500039c0c40c50bb7504fc34706734b64c1b01d132a5536b6,
0x3c40001b05f71884165f64155f50e93c44350cd3c40004f61d502827505200020d05262d05356502a02d02f30173802903068c1f500412f2b179b6c363f08163e63d63b38a38808707a74533039c2af04704815a00d27956500073e130480489,
0x5723030520652af38613505200039c2ae1aa16a5280520001751b40d80da7841e626408113008c4fc4fe38a07a63b09739c63d0c40c50bb3d709137b12f08a2a663f13915a63e2ae30c05206734b1903b00c93c427532a17616a62c62a62b7bf,
0x2d02f4d030141607805339c2f50bb19a02940c30973e0327432f500073802903068c26e00412f2b179b57108c57238a57457541600008177362a00002902b03026468c0091321262b17ee27557115901b17600355227604734908738a575574,
0x57157277200007c32a6b662c3d755362b1d11f37bf77252909b08c51477200038a09137b12f2a72a634b15a1392ae27516a52900013068c35c68c0001b05f78235f608b5f55533ef1f375000002903026468c17512605227508200334300002a,
0x63a5655a76415a66405a562a2f534377207639c0c40c50bb6b613017378405172b40c37379e09755205f0b80a53d477200029a29e6fe6b600029a81f3c400062d0533c44fc07a39c0c40c50bb75068c77202c02e47730c48938a0045752a6574,
0x3265650001f81b602902b03026468c00913217564c7ee07506c39745e3882b163a17600363b63f15901b55226e63d63e2701b20383493150877657150bb1aa0b85284263b00cd1dd54f34300006576538613576500064206f05c06a058397576,
0x829d06c0212a138839730c13913c1852ba5273a30650b87152ba00004f62a3883975765755741990290301f500300445e3730004e37ea48930c26108c0045720084fe26e5712bc0321b05f71850215f627f5f51b419952d19900000513035c,
0x56338e3734cd17781e81e0003d13401e27420d31f742c43b0f437300004f0535f63973804fc5f507a06734b71554534300005905b65034302a02d02f5652ba0755691944880290084791f504f00445e2ba0003734790706db0293540174f6489,
0x297153b819a15a1971572762f50000530a207006734300000500613017368c56535c78472b0280295f775134307671581e3970510c50bb40c36779e2f905f0a53d414f29c2a52a200e81e00006c38005137412f29c14f0113a351429808a186,
0x8234347912f3790a137434908d05200064c06c3971262b157663a63f01b05276b26e27003703830434963e08763d38a63b05200000312f17276b45e07a34b3b819f05476b00002a02d4d048007506c0043973015762f534338f2b173807a067,
0x30c31865e7dd7da65909779971118865d66265808d4154143c365737b0e01b916a4624c326a2314744c300019f19731805f00029a29e00400e2b12a215a4d000006c04f1944f629a0287f205400002902b03026407c00913217532a052078053,
0x90c903b65f62a17616a34030c65e5523e465909702c1b265d0da78408e08d6583d724e26f37b65709362c1b146255662b0010e94274141d124e0001942a707c6620000281b05f74f65f606734b5f539315f0b405f31134749803b65f62a340,
0x4790380a130003524e0004fc07a7150543970c40c50bb4d062d24e0030044892b102c15a1577f227707c13217512676b58a1570000284c34f64a50670373934971571570002a615a2ae4c366206734b39315f0b405f58a3b0311347498275,
0x24e5bd0005ba4cd3405bb0410405bc3495be5bf2eb24e0280324d04c34887ea0246d96d42d510d10f3582eb0001b28093a31863da0c00d176b58a3f71dc1ea4274061e54c30000dc1e340658a0001f31de42776b0000c41853a30b80b53e44d0,
0x4812a919a0243092a403206734b39315f1a929f5522dc1b44f22dc0002ba81e2f55bd07507919464c7510287f266281e0000521570780530820a234371529e0706b600300412f17258f37400d00e08d0812a23775bd2eb39715a28f0404d0349,
0x1746313773f61dc1d84145bd0000817be78410279e3401b218577a41722b0ea2ba0001b502a02d56573e2610810084e04dd30712f19a29c27a15a4e00002dc12f07074534b3932f534508c4e037b03208d32f4e000019f1973042f500029c15a,
0x18f4bf3d505200017716b76f2a84d028e1761685551570006211a06203e561f4d00000350362866910242eb00000412f1723792ba5bd3407190913d75bd00019a18531c1973b85bd1b25fd5fc5fb78479e77a41722b0ea5bd00010228763208d,
0x30731c4f70351973b86d46910242891420273d759b13759a2835996d40001b25fd5fc5fb78452d4173430db5623fe1776d400079355222b0e90ea40f53a0920870cd3d83430001761de5622a101e5620003407193d70910894f715728f285008,
0x5b50001305b63385b55b60005bd29c15a2a96d40817be7843383401b219a18531c4171973b85dd4c31771f756279341a22b0e90ea43b53a0c90cd3cf5075de5e25e05e15620003fc3fe0e64c30006d43400527193793d70916d40004b019a185,
0x312f4cd3792d50001b502a02d73e2610815b55bd06c3970bb4e06d40004dd30712f1a703f29c5520dc5550c916b3e428308d01338e27a08a59f19a3973dc5a05a15bd0000cf0c439706c2e94dd1a703f12f5553db1775a12835a001359f27a,
0x18900002c1b25fd5fc5fb74253b3d37191770d71f711e53d0db1740d177516616e2d54823b63cf5fe09156b38e3790381ad08a2975560150ea28b4146000a95ff3953b600015535831c4f703609128b3b61890e641d3b60001ad19528b358000,
0x1d84284261e50e942c5bf00079c7073dd08b0cd54f5511f75bf0000d60d91891a503b3492830322ad13733d76b33c08c08836c18a0002e931c03504034903218976b4a44fd2a12ad5670892833d618a41d1b71e542718900039339518a0cd41e,
0x3403db4b00d118a17700454429c1e569117454f0cd3953dd1db08c42743040b0e318a00028700817418a38e37908b08c3dd0cd54f5511f718a00008d18a12f5bf29c18a0004dd3771b13f61ea1d84284261e50e942c18a00018a58a40f5bf1ea,
0x1b20d309a3471e23731f718d43b3991ea63500002e1b302868c0016cd47447a2712746361b25fd1751666355fc5523e45fb79e08711e33e08b03734763600019503e3004740001327be4523400010002a229c2a500e5be0003933950c85bf000,
0x26a0003e408d56b38e37919508a08b28352717716b0275552840d91f31ad0625532310007843381b272b1b90cf0d35520db79e11e3fe08b7191f734737343b18d1ea3991b90003db71911e0db5520b73b61b90000817be7843383403db7423dc,
0x2615b50815bd5bd0006365b66351b95986325976315962310cf3db5a15e45a05e659f40c1775550d90db4281e55e75e844043f10710644144b55e07f1ff3a81ff00028328519513a4f740c0004dd3791b108d0913773f71ea4281e540242c0e9,
0x77a11e12f08b0862cf3473400671973935b50001b602b2f74781aa19a07054f30434b1a45bd0006340bc0bb1550c03975e306c5bd1b602902b03068c2f74780471951aa12f27127455537902d13279e08d3496340001ff1b502a02d02f56573e,
0x39337b0b408d0913cf4dc00002e02f1b302868c5bd44b2771ff1325966cd5b55975985bd0000030182a931f06734b39329f15f44b00047d27706700939328519a1972fd1ff0007845b50d91b255216847d27706700939328519a1972fd5b5000,
0x5460db0ea22b25c00077a11e12f08b2a93470371973093930350675464a42a101e54600034009809636f34708603711e30449417403603549331702206734b25c3937957af14325c00002902b2f74780471aa19a12f07032f4dc7454d434b087,
0x50003303269128e00854600035c7843381b272b25c5b519a5463002f72fd0355b50003405b577a11e08b08609936f5b50000db7dc5520860b81683d44910cd34b5b500019a1855464170db0ea22b54600013225c44b27725c00025c19a185417,
0x2a91655e80000863d75530911f337b55207f0cd5e80000d80d97dd41a0cd07f2f937b3763d709141a00012f08b2a955315f1f729654f16b07f0000702bc2a902425c0001ff2fd0401ff00034028500476f2a94812eb34509708c3d71570912fd,
0x2855b50005b50815986325976315965464b019a6910081741ff1b018525c06734b39319734508c41a4154140e05e807f37612f2a916515f25129616b5b50006590976583d765709150037b79903212f4622a97b215f07f00052d5e837612f07f,
0x4d830003e05200078411e3d50d90b85525bd0001320817be35c34048319a3002fd0354dc0000281b05b656256200002902b0302642f747813219a04700312f33028e37913f13f00006c3970c40c515a5bd4dc5b65b502a02d6d42f747819a004,
0x75500002902b03026468c2f747807c00913204700312f7ee3304dd37911a08772808d66f33275533503711a0003970c40c515a13f56268c4dc05219a2f73002fd03513f0003407193d709138e37912f08a05202e1b307c5bd815596285009157,
0x60b60f29f6a660c1067843381b218f11e3d50db0d15526100005986325976315965623d759b59a59928317716b76f0525531e560e60d44055f10610920f2d21060000d80620520000d10d31ad5272846005ff5fe7550d806256200055253f1de,
0x8d40f60c0000dc1b40d80da1e30524290c916b0f028728540b00860903b08c6082836072ad01558a40876b2981f30f539503242b54233e0cd0933dc60f0005bc15a01b01c0145bb3406ab60771913a6aa60838e3794f76a960a61013908a6a7,
0x60869160700817460a1065bc42e42c0e943b1611a02985bc0001f71e51f34282ad16b2835bc0005523ef60b55342b42e42c0880cd0e93dd43b0c91060000d960c08c60b55308b4dd3791b108d3f93f70e560a0001f71e540660b00070738e1d8,
0x60b0e642e5390000db79e11e71908b3d13470c937360f0005986326795976316785967ea60f5bc34028571917700416b76f3d75531e54280d97dd67755267616828e1a03e520523c2412c644a4490fe5bc00043f4442052050006094b003b042,
0x1060403491890326d20005533e51f71e50c94286d20002896d50172841891f71e51f30f84284fd40816b6d24b818900042e42c0e91b743b3f70c912f3db1894281771890005bc35c7843381b203818f34960f5397193d73d50935bc000539106,
0x5bc2e956b31c1b10350361895426d21b260a3386d20006d21b960f5396d20000dc0d87841e354463208d0c96315424290f50f040840b08c5420007190913d71890000b80b51b91b900059863208d5976315967ea6910081746d2719142340,
0x77f5531de08808b4fd3a651a0890cd3d834300059863260a08d5976315964156910ea0e900840f1de2a42a14fd17d13c40917d0006d20d10d35bf3db5a17195a059f5425521760d90db28f11e1776326314284261db6d20007840525d85d9542,
0x23c24123f2c717d0002f73002fd0356d20000281b05b66106d25e50c55e434065c4b019a18565b2e956b31c65a0351976583936573430d80da78458a63208d17663141541476b0e90f02a42a14fd40913c34300041752d17d3383fc1b21f7343,
0xcd0e93db43b0c910600055260b10642e42b0d50cd4063951db1060000d10d35bf5523db1760d95a147d5a01de75559f42659b17759a28559901427160a0000dc1751b478427732a17600316801858a4d85557195e403c0c90d33d75e5349205,
0x1f35521686102855bc16b5dc4285db31f00001b61027702e61000028516b76f28e1a03e520523c2412c644a4490fe5bc0003404b003b04227107c01869147d1b31060d960c60b08c55308b3793f908d0e53f710600010676b1f339542e42b42c,
0x9371b0003d13d216b5391b271b72737908971b00072b60f5395390007191893d73790895bd3d51b31b91b90000d10d35523db0d90db71911e6100005986325d85976315da59679860a1065a17191895a05533d737959f1f71e512f08931f372,
0x1610f44024311db3430003074f731c13a08d09103628540f34879917733e5401b817d0007423db59813016859759618a6d22771a518a00002818a18a00034368c6d217d71b5e519a5e434071b00031f6101b934003b71b0b818f0b53dc3e4727,
0x23d65e44f65d65e00076f01528528313960029f5ff4490001a02051c72412c644a4490fe44a00028376f2981a02051c72412c71b900008d09179934933d03c31f0005551771f72852d54bf01413913a00828329f37960003c08a5ff2985565fe,
0x254c15551772851396a747b6a60366d54b835e21f65e0000281b017d1a534316831f37912f65e4650cd44f61f65d1744bf71f76f62029862165e00054f5511f765d00079934933e03c44f0005fe4492981a044a20540f1c71cd1d80e42c6399,
0x2830142c60003431682981a020531f40f3e30cd39571f1f70f442c1cd0004284261db71f00044a23f31f0003074f731c13a08d0910360352852866913481770270174285402841e51b841065f0000d967760c67665f08c65e6d21a5277483168,
0x3c34738e33c13a03627a44f00008d08e38e46508a31f4bf34352717676b29876f01528529f1394bf0001680cd29865d76f1744bf4bf00003203c33d31f0005fe09138e4491cd17629803c1a020531f2c61774284261e542c4100e91cd000285,
0x12f4d80281b03b63383b600065e3cf3d509108937965e00059813067959767859665e44f6d21a52774831760031680180255554d81771f703c28542c42713a0e938e13929f47b1db03643129916165e00002826a12f65f1a51cd4bf44f34908c,
0x1760034c15554d817703c4b834921e24c21f36518a00002865f1a51ad6d569100834333c03c34929908d76f38e3794b84ce08a21f52734300059b09159a38e5993432c60d917771f34300065f0d960c17d08c65f00035c3cf59b09159a379599,
0x6573382ba4170351973fc1b23931f73a842c4050e90c943b2ba0000b87933a81de3a800042c3cf0e90920894054fd76b40500071b0cf0b70c416654218a5a16ab7195a06aa59f6a965e0d116e5bf3b65981305975963436d21a51ad6d5277483,
0x7155be6345b537302a02f5654dd12f4780296d45b500013f5ba5e311a18a1320817be35c78434074265c65b65a2ba43b3381b26353d13d20c909a3733473730000b80b563563500002845227701843b0000c54dc19a6581850281b03074f731c,
0x412f6ca10208137366907506c3976b871045e0c40c534b6d45550c91aa3e54df08d1f50001a71a93096d400038d4dd08c0597103322c204f00e07027205604566966900039c39a39d07581c38d71005608c04f66933219f37300007905305b,
0x23a0006ca26e2dc1b05f75f65f53ef0dc4845556d434b52838f08c4840000c94841a719a3c33e431818808d08e34b37b38f52708a48400030948476015a16b34b2bb48400000412f45e74534b3b82f54976f015f2bd6ca0001b60290301f5003,
0x1b25fd1aa5fc53b5fb4840001b502a02d02f5651f57514f673e2617ea71506c0810083970c40c50bb48463005965071038808c0970044fe3d726e0320911b07990935271a71a97434ff23a62f04549862e13927a2bc18502127f1b44125531d6,
0x34b3b82f514a2752f50001f56d262d1d162c62b4173351b23fe0db0ea22b1f500026e7f700312f7283357593350000473490920930873d537b18f12f26e1f50000596501f83881b602902b03026409668c00917571017600379055226e2700b8,
0x14a1760081f55520dc1751b40da55522b02116b29c2ae01e0262e66961a42e600028549713922b0007c927502113928e14a00016a1682ae1f50001b602902b03026468c07c00913217532a6b83d75531f559859759626e79800312f45e535067,
0x4931394930005be15a5465460007843381b25456b83d45ed0cd55254500068c2e62e600008109609a38a3d509c14a0002e635c78432a6b83d45530cd1f35522e600059808c59738a4fe38659609109779837b12f08a26e2db4ff27232b19a03c,
0x4fe3865966590910977991880330327ea65837b09365712f7b20086912882ae0264f10004934975f67505f50d85304140e01ba4624ff7b219a13927a7b20005be15a2a915f49729376f4970001b12db4ff19a22b5467501b40d82984620217b2,
0x1a404a19f5212722fd47b08d6fe01d3494d803c14a00014a6cd6b879508c4fe1a452108d3e33491a21a20007953d409b1a44fe79500007506c7153970c40c50bb4842f54fc06734b3b805f0b44f131114a2e60281b05f75b654559808c59738a,
0xb80b75527b20000d10d35555201771a42c04fe4a513e2880001320012770030182ac7950000d979e5ed08b1a200039a39d0b40c81a204f14a79571908b09c34077a4fe03a1b204a19f2712fa27247b00d83601d14a00008159808c5974fe596,
0x7982f53d43d51a409b4fe54500071909c3403f97270e50923f72f50005452e677a3791b27982f571909c3403f97270e50923f75450003d509b5280c90cf5523e50c009272c2f500008b08a3d52e60000d10d355552809b08755640f0f4545000,
0x3351b23fe0db1b37b253b1aa30749e7687903350004f61f84fc1b302868c07c14a7956cd54559808c5974fe59604a2722884842ac16b2c001d43b4eb2851394eb00000400e2c04840005205281a42880007841a27b25452882e677a3791b2,
0x1495350c17923c91a953c00077281e63367a5b45d70605b523a4f119438d4eb1b602902b26468c07c0091321757672c032a57701d76826e1b25fd5fc5fb3353fe39a39d1b357c15f48257b2bd05957a04f5782fc81e00000312f7287684dd768,
0x72300059808c59759626e12f72800f33277049f04653c0001b502d02f79826e00412f79b4dd6c308153c06f05c06a39e2b12b330f3971741581ac54f6c300038d08c33204c4f830f6b808606058a2603f905653c72364f38608d0934f703f271,
0x890937761a80001b502d26e0042b115b48b1a81ac5551ac0001320812643266c30006c364c26407c06005c0091321752c038d32a64501d53c7231b37283fe26e1b27230007707f76441b26433fe6410db64039a7237b253b0d31aa39e307056,
0x1b602902b03068c72307506c39e39712021063a0606c37ee1ac2640091751262b163f15b01b1592b50b027004d04734908738a76563b49c63d01663e2b03150670b000012f1727de53537d0b20b00000b20b03e20b200037e3823fe1b3780091,
0x4021120002772780091434a511200008162a78471637e0b23471b20986fd72b3c23e13186b80c31984121121b13c20001b502d02f5652614f67ea75106c39e3971200606e430c00419b48b31015b42516d2b20d202452837d47734504e477000,
0x83538259213059129e81f3a329d1360171352977f52b119016d5288350000b23476ff6fd4fe31431803a19119b3955bf0d220d4585f56b80873483df03d0b65013103a31b25f65f711217654955240f1bb0c31b83e14140d40d541e4060e2091,
0x6739e3971202100c50a60603c211237d38a4fe38609709183568c2970040091af02c30c26e19b3ad3ad00026f27759317650a2b52b00211381352a65945951af5012990491af0001af18c3ce1af0002b12af135297000028590033799032093,
0x3922b6086096e900000300e2786e60001770040093fe26f0d91b27a073b83631173b00073b03a0875a43401d809640f73b0003802b37f26622b46e900905527717650a39e06f38d08c4fe6e603a5233400866620006e630a0376e600007506c,
0x1973b874f0001b25fd0375fc3115fb06677a39b2e60c90b639d2e60001af0c50d10d33db5a109609732a28808c09b08778434973b2c013e1394a52bd0395a028559f8350004fe28828800039a39d0c81af000055066795501260120349046607,
0x27439d1380cf5565521f115400034038a40665c45265765b13815465a3dc6581540001b25963fe5975982e60002c06e674f5a10971395221a439d0c939b0665237312e65a028559f74f00034003a2e626e27274f27113c27783664f3111543dc,
0x2868c07c66206005c38d83539e15408c09b09c7843d552273b2c013e4a504a73f1a40875a439d6e90b70b50b864f3e40ba0963da0ba0004fe28804a74f1770040092771762e62720211540550662aa15400064f3861540960975225231a40be,
0x81d0001b602902b0307ee55568c1761b50d90db27707c3fe54f7675bf2b47a52c176301d01f26e27d27803704a7705bf0006332e663226e63112f81d72800d27119371f5bf5bf0004f84dd81d1ad7a474304881d0000b04774fc3ad1944f61b3,
0x4cd1392a266b00049e23613a4cd66b17613e7b23324115cd5ce66b0005552e60db21900021925f29e81f71e81f00002c35c13009400817415417700454f27a15347029f1530002854cd4702a215400030047e04413a48300917516628f552176,
0x13a0362c12ac50115e0554ef14805014038b14800000976728581f0004f81ad31c4f703604620c19e3070503e25cc81d1b01873a605564f15381f5b45d75b654266b3387ea09408d08c4cb59512f58627a13a66b0001b22191770d766b00828f,
0x37b255517728514864f71713901e38e3473e21df09113a0c833c1932ac7e37077a47e30002c123616e13a2c671d7171951404ff7170001481392c116e13a1535014ff1ad14800008a58f4ef71d7171401530003cf3d319319300038e3473e2,
0x552ff4757a500064f6e50502fa47471700000942527717642500081f28527750a1761480005d75427e31b25fd0372195fc3471770d50d75fb7c977a17608a7b25011ad3004ff62d05009162c3cf62b0bc4113990af0af00027281f483277176,
0xdc5976007b25985ff1935fe4c000022d28f2b41760035d75975425985527b277a08a4c00552ac16683659919359a59b4c000081f4832771765551770dc2857e303503e3472c61392c17e300004a0af6fd2b43477a52c11396e615e2a7148717,
0x33c03e19308d7073490500383001930004c064f0bc35822d28f2b417659721959877a3ff08a5560f44316810ed68043644043f0c81074412190007671392772c123616e01813a0503585a45003580004c07671392772c117616e0185552b4274,
0x50800081e0ba07807939e39c2601200d10c50d35a168406c06a5a068324971959f6825bf66b1b502f73e1525554f80dc1ea1ad40f4f708d5bf00066b02e1b30286cd68c07c7a57e31b25961932191774252e62b466b00038e3473e209119e18d,
0xc50a641c4190f02100004a331631d0061976e42b103763f63e63d63b38909e34969a39331419131d00002c6e41301733b53f31b181e00005807a4a33161760030060082a66da63f7b663e1b063d82963b6c637608c0ba00050849d07a0084a3,
0x1855723c35710b82b152a1306e100031831603934b34971108e08d37b0ba0000084a306734b6e149231830c0137112af1306e10001856e13c32970b81306c46e100006d06007850807539763a81e7b61b03e71f021007a0ba31d21000021039e,
0x1301733b53f31b16e10007b61b07dd3e70dc1e66e105336909d0a43493e51860b53a36e10006e149d30e37437913009d0a42b13498093e51580c942a6e10006e16c637613008c08e4894093498090ba1854154140e96e10005755746e10a00ba,
0x3770a41b106633934817913030027103c3a30003a307506734b3973b805f2966f015f2bd3a300031b0400443be28f27809e0130242b90557453771b106617939739c5be15a3a300006f05c06a39739c1205760c50bb0c40586e102c4d5053489,
0x37958f64d64f40900009d0a43e505f0005d90b70b50b83e409e09d3ea4f75d818f5d730e6f000039c39a39d1f10b44294150a552109d0a45363be0001b402c3e70a01b00084a33a306c31b0400443be28f27809e0130244a52b904605558f745,
0xd34280b70b518f3e44f709d41c0006335d741c39e64d4dd3791b13e66326310520c90cf05f3e60000d10d34284325d90d65d83e641c0000c50bb0c439e64d4dd3791b109d05f3f60c90b50e94260ba0006f04294150c50bb0c40a542a0c905f,
0x3234134909e3410003973981f16f04150ab0a90a818842a3963180cf06605f3144f703b0a900039c39a39d1f10b44150a952109d0a45360b400006c1e349d31b0084a33be4091f10ba3e630e0374a502441c39e64d04f37429e1303e60000d1,
0x7467460000b40ba64d3490323181854154140e90e03f641500009e08e37b77164d50d0080a064d00053a52a0a50ba00009d05f3490c91864264150e90e03f60b400049d31b0084a30b40a93411f10ba3410006f0409415627185626318625045,
0x32804004428f3000131ad27134803c1cf0000b70b53e42d600056b37938e1a505b39e2d60d14f855209709c0d63dc82109e0de3f609c0003a37b61b07dd3e70dc3e634107539c3971200c50bb0c44150b50b805f3e43c309e64d185527318067,
0x6c0d917309c79809d0a43f60dd39070d1d84d54d500005305b4d53771d80dd0000c539e05305b5be6d215a04228f33f00039706c09c09d0a41cf39e05305b3775be6d24cd1a504233f4d01cf0000d10d32d64281cf0dd4103ff0de13082108c,
0x39706c1e30cf0dd5274280d339e05f05b3795270000b82d63c309e09d3dc52737938e58f7c609705b7404f85825270000c90b50520dd0000b70cf4280cf0000c50bb0c439e05305b3690b405f0b50b40000d51b032a1b402c0a000833f3971cf,
0x6f4dd30e31b05663363263139c1b07dd3e70dc1f10a94291e31f10007b60400442852720130242b939c00039c39d07507906f4dd31b39a1af05619f3144a503f16515f4f72c20a46f45221af0002106e174607939c4d57dd3e70dc1b47b60b4,
0x326f400001315828342a03f0c933105f1f10007b626e1b43233e73310a45531d14d40700593230001f139706c06a4dd70d04f0593712a436e2a113c39700039e0d10d34323e70d51b070d7b632331c30004470d0000dc1e3432432000075079,
0x39e07507906f4dd31b05639c64f3953b81b00597602c24a515f64f00039e4d44896f405c06c04f4dd0592c22a437136e13c39e00005b0533694d409d0a405f32f7991a03094d400048963305c6326313231b07dd3e70dc1f14922bb19a6f4743,
0x3973741c20550502ff1c20001dd0674172ff5c25c05c13970004dc1dd0674174c15c25c05c139e0007be4dc77f62d0e662c41762b4dc0004ec83b3944ec0005bf13407e0800854547da7ee5271b502a02d79b0a01300086e41af3970c50bb0c4,
0x6c44b05c6c60822a64fc6936d037c13544b00039e7815be44b15a44b0003946931c239c5e40960980865e33471af1dd0674170a51853d431718f0353311c20007be38105c1af00077f3400e618541739c00048339e05c06a773347036035,
0x5051b23381b325832b27209a32460003a5ff3405fe0983f80e43f605a4220ae0c232400007883b4fc39407a1c20004ec1c21f844b39c5e40960985e334737937b08777675e03539534b3171dd18541744b00048327768c00344b2a74dc05c44b,
0x6f0567953240003243943951f80c70ce0cb3b878a06f05c06a0b877336770a43a5493df0530931e84e342e1b20e972b3f05490003240281b03381b277a50539c0d71b15e409609840b3315e33470e218f19a0374273041d332400048368c1b1,
0x72b1b23382583911f832400105c7273704fc2ff0534520003953930c77270004e30820010007952a705c79500007506f79532400039432439100105c06a7736ed3473910007be00179534005572739200100006c067317727452391391000075,
0x45200048327768c07c1b100345239e1b325877a1b23911f800132405c7273704fc2ff05339e0007513381b277a44b1771e809609a7bc39e72739e00034740b5a50360352560980861e83794f81f81e80003973943957891f80876f91e80000d4,
0x5e50c50bb0c41c25495f539e0281b05f77513385f61b277a17444b39c17709609808634740b5a55aa0013244520671dd05c5a66db4175a816c0a55a93e03240003943957891f80876f93240003791af1f80010007be0671dd83d41778a0a5,
0x6e577f1ea0e63fa10300006c3980c70ce0cb5c978a0b70b879318f19043a0ab25e51739339405c1f87736f930975e0871b15055170000671dd4fc5171ea0500960983fa75e5006f60875170000ad77b1035ad0875ac5057d15ab1b127f25e25e,
0x46418f3d13c60b149f0000ad0bf3b350c18f1f84f709834003149f46410300037477b3b310318f5054f70d70980923fa4c33740003957270ce05c78a3747931f80ab3943740000ad0bf77b0bd3b30c00870b779318f43a1037664f706a098092,
0x1b33385175170001b21d84e347905049f0000281b07513381b277a1745174f61033c65051b14dd1f849f0967be8313c600000174277f49f0e61f83c60d10d33db3c600042e60b3982f93760ce0cb3e30873c600009800108600100034003149f,
0x6a0357733471030006c64d86d203b1030005df0ad0bf77b0bd5de41242250c0873fa1f87301ea39b7350001b325879577a35f1f81b23910d10d35553db0d50967be00173534706f6ed39100007506c3985c90ce0cb78a0b70b843a49f72b77a,
0x10306d06007874d71683b3984fc37e0751b20ce0cb07a0960985c972b77a78a34777e1741b379318f39425e25e0003c648327768c07c1b10035173917513384f61b272b77a5053740015dd74234077f0e67354175c25c15c01030554c12ff05c,
0x4c33fa0890927bc4f738e18f08b3d43910000d71ea4227350000987be4f705c18f5121030007423403db0310d34f839b08b3471e20d71ea42277e0004835fa5f94d83ac0341950503007930001731b233802848307c5fa7955f932400079e324,
0x3fa41742e0ed40b08b4f860b3980ce5363d409218f4f73fc0000d773539639b3991f750942e41d1db00100005c06a7733985c93477351e23c60003db3d10b83d10000d10d33db5170000ad0bf0bd0bb0c07931037423da3db77e0d31f83ac735,
0x1af0007423400313fc0c518519a4174c30d74125ce0ae0b15cd5cc30718b62a3b85dd0ed09a08b4fd4f811e1de0ea0e64074070000c23e05de0ce5e05075e15e20ed00005c06a7bc62a0890c262a0005173d10b10c93c67270013fe4c33fc0db,
0x74d32472b12c02848368c07c5fa7955f912c0007513384f63911af48327768c07c5fa59368b5f905c4d82ac7be03402534003b30031c05312c12c0005904070960987be1033474f705c06a0ce03718f0383980a552a5920865911af3a1082,
0x9f03b4ff7360357e727f75375300006007871683b4fc37c1b203707a08925d4fe31838203a03b0412800c50bb1c22800003985c90c70ce75e3e05ad0d35ac1c25ab56c2804a514166028000017777d16b3fe4a817413b1442802a95fa5f9280,
0x77d00005336f08611e3d40ce78b36f0003985c90c70ce75e0503e05ad0d35ac5ab3a166005c36f0860873d450018f4a800029e7776600004fc06734b0c70ce75e3e07531ae0373384e302805c68c2727273b86e015616c2b97530004fe314318,
0x3a10001f805308229c68c3a129115a6210387af0a12a82a962003561f4ff75e14334b6db29100072706783d36f51577d0860ce78b0ba36f00005c7275dd06783d36f77d0ce0a578b4172e60d74120ae0b10ed7950003d43d30860c936e39b050,
0x39b6ea0ca0b50673d33171987950003985c936f0004c129c06702501872728b4742910003381b203772b4a80c50bb0c479536f2913945dd0673a10a536a3e03d318d3a10000b10c939b0507354c636a08936a0004171dd3fe0d74120ae0b10ed,
0x5173da08709f2801e208b3d43a10d91d843a3a100072b3fe4c31b33e933809218f1904ff3141963a10003471e21e20000d50d74220f41d83ea2800000960983472807533a102848327768c7365fa0365f979529a29105c75300005005336f0c5,
0x62a0003471e20d50d72800bb1970c905c7bc62a0890c90007270673890893d60c20c97353990c90003985c93d10cb7350b12800000c50bb1973d662a0c973541239b18508268c62a0004fc37e38a06706005c7317270c70ce0cb0ad0bb0c06e5,
0x3e11910000bf1913e13980c719100039d3340c733400025e59512f5f812c07506c7537423403a10780c909a08b7733897bc06734b7270c70ce0cb0bb0c06e55172803da0503d462a0d91d843a0c90003fe4c31b33fa3386f609218f190087500,
0x7d507814509a00071539d33405c0c70cb75e09237e18e0c27354127d520b27768c1f805300329a7d500006d06a71509600007506f74d39d39a0c70980007bc71506d06037f37f00009609834733406d07871683b4fc03725d3181913950c70ce,
0x2b03026407c12627517600308213232605039b0d25525550d032600029e1675520d27fa0673892ff08a1ae3323260002b452102508d27634904713200033475e08d6c300008513208135c7843266c30c919134009837f09a1e21770d50d7096,
0x7f64830423a400000912616729655217608500039b7fa5ac0675ab38908a13c1403cc2930b100854f2921b30c90001910b10d03ca3e408b0d23e519100054f0db4065550e60d20b93e308b77b42d4260e31d43f91910001f80536b6132000029,
0x40800036f39b20b19b0d20c90b10d03e455208d0d60db3cc41242255008b08a0de5014081ae1bc50040800054f5550db0c900029e6b61915ad08d0c90d27300853a40d054f5550db3a40005520d60db3a454f59508a0b15943894125930671b0,
0xad68543c4434421011bc0000db7dc41868668544344210010123c2c743c1561512b22c70003493261741b328703803950032600055054c0f33260000b10d04123a400052108d51d1ea40f54c0db51d0003263401324080506b63a419152108d,
0xf36ad61520b4196ac6174136196180ad44344243c10173000054c0f34234380ad68668544344243c1016860001bc1741b36da2943260810d27303db2c773000039b05029e7fa13c0673890810000b10d03a473520b19b0005500f3435421686,
0x1b60d76e21746861bc08d6e20007300dc1751b40da2511e64d12640b143543808d3401323cc0ee52108b08a4063891760f70672775517f68128077f403b1c148f2981367300004081771b60d50d713251d19b73008d6860db1741b340f2941ea,
0x2ae01b2642944fe30c0200392920ee0000302642640005525550d073000038a7301b502a02d6e24060ef08d4d119137648012f0ef00043817454f5500b10d00ee0ef3cc55208b0d25530ef00035426112f03037b3320581ae04c310438000177,
0x5931ae09427e02c76f6602941263b00005ce0ad5cd42642d1d40e33f91d40004fe4fc1ae0673863b07fa0932970ad62d8124ff50100962c04362b30c02c1b24834111b13b000005837b12f08229a2a63b159157113957659057527557416a572,
0x62316a27b6241b22bd05029e7fa0160671dd2732ff4261962bd0003b12bd57657101b5752762ae57404d5cc5721d43cc10a4ab4c23622442300e73661142bd0000ad1d43941dd1d40003b005029e6b67fa6fe5cc0671dd1d43cc59508a5944fd,
0x62b27541216a1b17982ae02c01b26f0ee00039b62062104d3b062d05062c4fe62b1ae4124ff5010e21c44190ee00029e7fa16c0676da2944fd1261ae6603b00001ab4ff50104d04d0000ee39b6206216223b002902b0302640091262922757de,
0x5f24485f35f416a00016a4fe4fc1ae06738629700916c48a02c1b219041e0d61b173026f0d275016a00002926427501b1762ae73016a16a0000da0db1741b30d47dc5927300d20b92bd0b10d03cc55312f08a0ee0582a629a13962d59162c590,
0x5d441e4b15d36725d05d26715d123d00002c02e6da04200856423d0004ff5011c41c40000580822a629a57113916a1751b40d81e62644354fe4fc1ae0674ff3861c129716c48a19041e3a91b157626f5751b01885745723035ef1fc5f020623d,
0x26f0670344fd27300023d0d20ab5521760d63a41b02751261392772a602c59426e59323d00055139b0f76207306210b91c41ae4fe5000507c629e29a16f16c6755cc5946745cd5936735cf23d40d2813b012602803e5d647933d2735d51b2136,
0x7f40003e30d20c93e40d023d00061f0ee54f5500b10d03cc59512f08a16a04d23d1751b43c355139b1c41ae4fe05029e29a16f5942815933c30000d20ab7f43c35922735945934832810331ae5013c30002a629a2ae13959101401c5902732b0,
0xab2c74185c96191ea6184314434420e610010123c44d44d0006861bc08d68600023d08d5213c31b502a02d02f43800717454f0b13cc12f26e4800291b05900584a11ae4fe50003f04b30b0677f41b42693ef5915927f40002652810507f439b,
0xef0977f41771b60d50d70dc6e26860db1741b37dc6da2df2942871266ad6151396ac2b22b161716f6fe13c13251d44d08d09153640f3490f303941333d0ad1b881344d00032661f44d39b6200506217fa0674fd1ae28177718b3cc44d0000d2,
0x4a22b24160000c70ce0cb6500297ee26e6b800300423d2b171008d08e3013e176541636f5766500006e42617381746504a208c48a4fe1ae6500001771b648968600071539d68905c0c70ce0cb6c35a76b061108c6885a66af6126875a56ae614,
0x26e4a21b05f74a129e2b55f65f53ef1b41f07f439857657538a40637d0ec40b4060000ce0cb1ae54f5504fe28116d08d1443e37f400007a38865039857663a57563b57463d41602926e0030042b171063f30163e6500006e430c261572174571,
0x23d08c09738a7f40001b502a02d02f6866504060290307ee26e6b800412f2b15710ec3985767f408d08e3ce5280b13ce00032f77b04839530d0695723885745757f40000ce0cb23d08d08e3cc3320b11a90c90ec0006e42617ea416004174574,
0x4fc83b07a0ec75e7f408c17738a3862970ec00008d08e3e138a4fe3860971ae6fd09329750100400903310e32b0ad8113cc62d5f862c62b2b026e26f02c0ec0001b15fa5f92a61391352752b002527604330c1b219041e4110d42b000075e,
0x2f02342340000ec37d3de3476fd1973180ec00038a52816c2b22b513b15b3e30ec0002b12af1513030000c70ce0cb0ec1b602902b2647f400912608d08e2b13e138a57101b5a776536f3995765a65755a5574276572047315303055297386765,
0xbd8113030040090ec08d08e3cc38a5284fe38665963b16c6fd08965863d2b22b534765763f15113b02701a15b63e5226ea30c02c1b20397c424824b4622542d31b121235113b00023404a1967c44ba2507c400050103332b12407c245213362,
0x6506d06038638a29709700400938864c4fc75107a02852207c16d2b416d00002a02f26f75102938800009644d0600783ce76539857663a13b2640092b157130306506938857557457231731504844d0003953033030004fc83b07a3950ad0bf,
0x39d39a0c739a00006d06050850a00044d07507906f19438d08c16d39d52806d0600b10d038a3983cd09712f35464c4fc83b75107a3867273031b30280910bf00955007c2775221f22b450a1f20003543880073540000c70ce0cb3993b739a,
0x37632963880000820536fe29e44d00006005c71514c0001b502a02d2616e471539d6c305c0ce0cb08c48916d14c36126e1b41b076033236100017251c53429e2b505014c39b14c00008205317251c29e16d00007507906f39a6e450a02d50a,
0x77b55000039d3981f063a3030693164a331d1851765e98291e64195ea5eb31600007871539d6c30c70ce0cb5a708c5a65a544d38805f13b3e71b08217b60de02c54c26e79809e17132b6c30000dc1e643713b0000b10d03bb3cc05f0ab05f000,
0x8713a37b6c600012f1727d178a3f379e2f90b91901507877306d90871f726d3f90f645a46c10f46c00079b5650805650001301f213407e0804547da7ee50a09636114c6c348902c7b61b03e73160c70ce0cb05f13b39a3991f006555072708d,
0x1129445a00f10c10d10f2f22f200005305846c29c0112985ab0320a11b16c67d575e5a708b08a5a611e37f5a51742940107497490005ad5ac2a809f7af09213a33e34037f3277d508a7d500008709f80409f00078a6c66df79e2f91507872a9,
0xd719b19b00008a08b38245a00078a77a79e8233e70b919015017455278f7306d918e0d726d37d7853f96db2a50f60116c645a58410c10d2de2de00012f1727d178a3f379e82378f0b91901501745526d918e26d5a737d7855a63f92a55a50f6,
0x78712f08929c0112980387e74ff7e700078737b08778700045a37d78a4fe1902de00007871539d0c70ce0cb2de1773fe0db7dc7300d20b93d478a08b08634740b2562560007492f22de45a33475e3e009219b3fe3fa7dc7804c33810992de000,
0x5f4374a30004a36ef74531831433203b37d33182909d72777b4a300035c78472b68c02859033869f69e69d25638037e4fc06737c0917e739d39839507a0ad0bf3cc45a3473e16fd1973183e10000c70ce0cb3e10972de05907a5ed3ef592591,
0x78a79e0b97305521771b60d50d718e3e75a75a65a544d78f37d3f94351741b329413c2b22b501a43500077a0e50e34354350000050061735652643e113407e0804547da5050d60d71721b15883b57b66f51b03e74a307871539d1e60c70ce0cb,
0x52807a5761ab31757557257409900007871539d0c70ce0cb43512f08245a33475e3e009201a73e3477801b272b09919b7800003386ed02826e7800003fe3fa7dc7804c33810990990001b602902b7ee26e1b23fe3fa7804c338109901a00079b,
0x1775a70971a23fe23d5a63ef61f0875a50ee0ee0001b602902b7ee6b809900300412f17271079b4db2641b212679f72b2752780370484e73494db00026f26e00902d1b22b13fe57101b0db2707300473490870990ce0d20b93d409900039d398,
0x6772b37c0912971773fe0db7dc7306b81a83821b108944c51575b4e30001b602902b7ee6b84db26407c7f71b21a833400079826e7f712f72879f7f700002d79b26e12f4db0004db73e4e32551b206707a72b37c71539d0912970c70ce0cb334,
0x39d0003160c70ce0cb05f7117c020b4373323182811852e10e237d76220b00044c02c1b27b65051b00d61721b13e70826f53160080ce0cb05f7117c06c43323181850b94013b43b400048928716d44c00035c78478038037e0ee3344e32551b2,
0x7507906f09839a13407e08045406d0607ee79b50809800009614c4a34e313407e0804547da7ee79b3b439d2875886e40081b17155050d87dd0d51b070958800002c1b27b65051b00d60d71721b16fc3e720b07871539d1e60c70ce0cb05f437,
0x3793b32f50cc72755206672c3770922f500012f08a08b26e2ac7a075717700973027716875700075743b34022b7570001b602902b7ee68c4db07c4830097f77672c01b22e63350db1b37307b27700d10c053b0373941aa056309335000550588,
0x78438074d33573e7515691b302868c07c75783572c79e77a7b21b23b32f572705575700012f08b5220ce0bf3950560662ac2aa39b16172c0001f81a27b22f51b22e677a53a17712f0cc1a32c02ac55216827727801d75700079875777a78a,
0x4842c06e415d01e72c3991f80662ac7272b91557030005fd5960375fc2b37f216b16c8152790567037271957030001b602902b7ee81c64c26407c0605970097672c059601d26e53c76881c0001b502d35481c79812f05672735f0c00da73081c,
0x543148157f205400034b06731408e08c75e31400037b37638609131400000300d2772780191ae2964fe3183145a508e56c78931800007507906f19438d7575981305fb08c81c7514fe02f1b302828804a07c0b10d30ca0d07037982721a616c,
0x94832771b117681501956c7313940ce0d20d30c98150000550672a756c0000c035f7300da01900006c06a4f68151b305535f7278150002b306c34b0672af08e08c75e27800038a3862972af0000047f206c34b0672b12af31831800007a1f8,
0x75e3983033030002781770094832771b15fa5931765f968b06c34b6b80ce0cb23d1f50877300c94fe0da0b119041e1f500005481506d0693182af08e08c77b75e3950540001770094832771b11760191c23950d20d30ce0c9318000318278177,
0x975011f829a5915927da54f0b141e3a90d60bb3f041481010e00032a07c05412f5f856c1f506d07a6b83031770094835fa5f929a62d62c62b68b0ce0cb23d0874fe38a3860371ae09334750110e2b00ad10e0003953980bb68b0002af08e08c,
0xbb8115c905030300006c06a7270ad0bf0bd0bb0c08110506ea3997070d35170c62510c95a15521770d75a01760db59f41e7c918d3a90004fc10e0281b05904f606c06730368b1770040ce0cb7f408e4fe38a3860371ae190033188093347,
0x7af40d4f258501638937128d0865993d759a59b58500061108a3894fd1ae3a240d66017501d3d92946126133a200039b3960c53960007af03d09133e3a20000a23a968b0c70ce3033940d20c50d30ab5c93e005008c3a218f2d619008d5003a9,
0x2ff6af1ae7a26ae3325001b118b03418f41e33e28d0da1b30d46a55352944116a41676ad6a36d96ac6a12636a034c6ad0003493ca03903833230018b0d20001f805313237b24e08d34913200008e08c75e5c90003a275e34718e3e008d0370d3,
0x56c4fd3961ae05029e29a07447d16f6306755cc5945a617662f6745cd5935a562e6735cf4835d417501d1670857905d37b22762947350d10c00381b303e23d3d741e28d6725d01366715d14b15d26ad00013239605029e16f0d208d37b055074,
0x5d632a07c5d56ad75e34718e3e008d0370b10d350003818f5a712f08256c3963b205029e29a07447d2ff16f12220d17603541e5521b31dd0c04f253f0165fe28d5ff6000740001327a237b3960550502ff5a70005a76b06ad59512f08b08a082,
0x8d7af37b05b05539605029e16f5a70371ae3474fd14013c2e32960085a70003325001b118f6ad5a718b41141e0ab0da0db3b25353f91dd0d01670f64274266d90f21ea26d26343646026b5a70004fd31709303b33e5a700015619528d6ad000,
0xd71ea4506590003498097af4140911853405850000c70ce0cb5c90740281b05a712f5f808239605029e29a16f0555f93a25fa75e34758508d0375006ad6ad0005a734975e4d177b3ca4cb8098230b11b129e3f714b0823961ea1dc4265a7000,
0x3523520003cd46d0b15075e25e165932a07c5c208d09337b0554fd7a218b33248304a1262945c20003498090390384263320d518b4143005c25c05c15c20000281b058508d0932417af37b0551fe4fd38918b65924074365818f19a657426315,
0x673602a63b215835200008d7af35250018f19a0220503150550673602a63b215835200029e29a5945934f213602228d02200003703334708b4f806738963b63d3525fa5f96b62a605063f31563e3520004f213628a1261397002a6223217250,
0x6306755cc59462f6745cd59362e6735cf4835d41751265d35545530f87b229450003819a3493150500221b346b41e6725d06715d15d24a90e72445d600003704a29429400029a2a605063f39b63e1a13152230000283523498097af091389055,
0x550673602a63b21583600008020894fd7b41a10883e57b40003d70888023c03170a518619d3de80200032a07c08856c3d73e50891a14fd5d400011559b5de59a5e05995c259512f5f80890823525d632a07c5d556c4fd38909163b08663d223,
0x7b40281b05d48025de5e05d33403170910353316ad0001851974145075e15e25d30000550677453771b105029e29a14b3aa4110a55d400032a0883d73e559b1a159a3005990530505a40674fd31704134f14313828d7b400012f0825d40287b4,
0x1356a06042b216c5550d10b842660660550743d43c16f2421040fd2cd6060004658253960502ff0341ae33e5d600003903850036000029a2a605039605a8254fd3890341352747b40006ad39863a0c50bb0c45d608e08c349347344809038360,
0x19a5574fd4265001c53f03f10eb1c500029a76f5f927f5fa16000005506756c29a2a61d517405029836f39616015854f1d500007c27748356c1761b15fa7b45f95f801946d5d659b6a55fe09359a6a45ff4fd3895996a36010352743476a1602,
0x1c529e76f16016c27f2985f817600846d5550d10b81684261044fd0932e33d66136114e16121c50000350343472e329238913901e3f15de5e05e15e243d43c2421040fd2cd10400046533e1ae3f10000505f636f3963155f50ca0cb05a0b5,
0x8090c543d43d00008e08c5c93498093473980380c50c443d80231704119734f50716c5e23d64265e15de5e034f0000351a119d4833de5071b08020a55e25de4145e15e080200005506756c2a63b215843d0000bf0bd0c03960c905016c29e0fd,
0xc90ce2950002954658257040c70ce75e4d105023d29e29a09754e19119100059b5de08909159a5e03873765990507a429e0281b003113828b28c02701f0246e016f2955d329500008d6067af0281b05f71c51c50000551d529a36005008d36f,
0x71e6e71a32b47d71430004fd3001430284f80360311df71e27d7671430006ad1770040090820fd34f43d1c53498090390383602955334fd3171915330001a103d39633e05009129e29a38916c0894263321dc1d318b5335330000c50d10d3398,
0xb876a3b23c50ce3cd7d700005047531a50003519d18f4833990280ca31e71f0315e53405e47d70005df0bf0c01965de0c933e16c16b4752a57a200000412f3887a238800008e08c79c34934734405003829e36e0700880821431a103519d3de,
0x7b00005047531a50003519d3990ca0cb82559b59a5997a234000748327f02813612b70021725024f3513510000077672b422d0070006096ec6083dd6077a20001770097a27d729e76f16016c27f2985f803518b4c117600831a0285552b40d1,
0x3887d735129e07b50018f3d968d2fc02866033218b1f960919a6086075173c93b20ce1f90003407c90082b41f91f900003504e6e768d02668d0001753d93d90005df1965de33e7000000371ae04a2fc56b0334f807b09734019a3dd3c90b1,
0x3f43f400034713c2a14950087d700003703934734908d1f935100070708a46d7cf3995de0930ca0cb0bc0b55e03900973dd0c53b25070a55e25e14144260d507b00008204f0702b40001f94fd09308a7cf05029e4e13d91402980080252b41f9,
0x1a146d39946400008d36038e1f91f90003498090383c928b08a4e113c54e46d2a11861683a628b00075e46559b08913859a46d33259951a03628b16446428b0000bd0c077b3e408a0c618e3c90000bf0c00c93880004654260890911dc1db1d3,
0x38b0001432b43511f934980966803836068d4647003c94fd35100034738b05029e0703d968d4fd2ff28b02868d00046405066729e07029a6663d93f44fd68d31c2fd02846400054e13c0ca0cb6642a13f46631760dc40f3f400007b3904fd08b,
0x281b014b00412f2d55d439f3c81863a900038b08204f12f29e14b50c50f0ce50f00038b08d36037b12f56c29a07c05002812b83f38b00034980938b37705029e29a12f14b3aa50f0ce38b00039037708b37700075e38b05029e29a12f14b50f,
0x17214b53539f00038c05066736e0706660884ef3e53d71b00b56641a15de6633175e05d30d80d940f24e0000bf0bd0c03de3e40c610e00002c1b25fd5965fc10e0783a95dd5335e306c06a35105550f08e08c79c34980934705024e29e29a5be,
0x50c0ae50c0001a103519d3de4dd1a33510001b404404034009113a28528617716c5401dc1de40f54000006c0673981164fc0c50c434966824e05c20d39f6ed3510503961a13173100416ed00047929e0284a109403d69435100005308229e12f,
0x2853330027200400d03c2835d400005b05536e07008828202e0284ef2820004f80360460410943400081742ad2a42820242820000d80d960c60c0006976910363c80000286cd30047808803c03633c2711375330004dd69103624e00051a,
0x27b00017407c16402403251a4850ae1b141e48500004054011634063c13a63b28563a17716c71f63c0002825be50c0cc5b002e04404024e34000816413a29024e0003495ab3515ac5ae5d44dd24e1b10361741643f62895b016e1425af3e55b0,
0x2a454034907c1b00b20c650c0cc03519d3e43070d118950734020175819a43f2002010000ca1a01863074141b14110ae0b20ed0b20000c60cc3e40d11893e534014204128950c00051a54c0ae0c61ea41e3e440b0e20d142b0c600069127b036,
0x19d4873de1585330006cd0883e50ca1a130d1971983e053300063305c63270738d38e63105060c24e12f5f848502e0283494ef26e0550355be5334850004850555f95fa0940082a42a116415d51a4850005be27b00817420163c485349485000,
0x3892412401a15753155745725712b26fe1622a62cc1fe57200008e08c5c934710e3955dd83b6ed48553370738d38e05024e47929e12f02808248830f6fd00802404179434053300006a20d3986ff0c50c43495334f648839f07c30f4a10411a1,
0xda1b440e04209434000817456440e0002817771b118b0345346940da0db1dd2873f97b217716c42642d0e30da0000bb7003981ae7000004fc4fe30c06734b30a3861ae03b0934ff57100044d05036f3965760c50bb0cb82505a39450734b4fd,
0x29e4a16fe4425dd06770023e2cb40e5f18251623985f00c55ef50749b2412021fe0082ce2020006211a162039623e0007fa29d2950171772874420005dd06770040e46539859b0c559a5075992412021fe6944422cb23e2cb0000ce1ae16f500,
0x20200068b7270c71566e51c205029f13c4ff19528317716c3882020003863110931954ff1c200006007883b6e44fe68668b7271ae38848a16c64000064205c64164020207883b6e44fe68668b2951ae1c248a38816c64100057144d5726b6479,
0x1ae16f19615648f48f00020227284106734b7270c71c26e55ac0505ab2a51556422832871951744ff08a35f7431b120200017716b3886420004fc4fd4a409308a0030087cf8410504e18410002020674fd09314008a13c7cf4965ac0085ab2e3,
0x5952a95946fe0000c70ce1ae16f50031a28709417776f16c1b15fa2952e32920c92511043890b842d1394262a90e35f93f95f83f90000086942a103b49447031a00036f31a5250c50c40321f854650019a52500005005331a3631c200068b727,
0x8d6416402026fe3117270674fc1c22a42a517600816828717716b5556410000bb19670036f5dd3110502a51556422833110006fe48f5dd0677004fc1c22fc5255ac5ab3f946539859b0930c459a38959969428709476f59318b2923cd01e139,
0x36f4980000bf0bd0bb77b39836f08b23d7991774fe2871ea17454c49600049806734b7270c70ce0cb16f0ad77b1566e508b23d1770d72872b91741ea4214980004fc3174fd13c49617600828717716c5551684e149805019a36f4980005ad61f,
0x59318b0342953f16fe09709179950023d3987580c45463cd5945956fe0000ce0cb23d23d0003403890314e16916fe0003117270674fc1c22a52a416817600828717716b5554a60004982724967270674fc3174fd4a40310086914e14a605019a,
0x7850003964f51a14f500049834b0cb1ae4fe44d0503964980004fc44d0503964f51a149800007883b38a68668b09723d4a60006404984a648f5dd0677004fc1c22fc6fe0081746942a14a203d03413c32f38908b7c9348031700000287094177,
0x6734b0ce0cb4983ca48944d0503963ca00017716c2957f438844d3943ca0006b64421f84980004986b647929e1f84420677850945fa18b5f95f832f0ce0cb3ca7850003983cd0c432f0000081746944a203d03478534932f38956408b031348,
0x57100005005336f39605a4fd1a104a31550019a57200006734b0c70ce57163305c6327276e56310ad6d741e1d85710004795715725710007ea64170005c4a678548a30d3ca4fc4fd44d13c4a131027504317600827628716816b1775553ca000,
0x6862fa0500533963ca00047905c7272fa4742fa0004fe7f404a17768627205c16f58d2b96860004fc4f54792fc05c2fc0000500534f53962723174fd82503a1382714f500008d57157100006007883b30c30a03a44d0005714fc5724792fc05c,
0x7cf45d59b39259a27159945d00006734b7890c70cb4d149677b3c96e512f08b26e23d0350361ea5014101f74100004fc4fe38a06734b0450977890c70ce0cb7f47990bb1772726e058d2b96e00003ca1b302879844d5712fc06734b0c70ce0cb,
0x6d76e53032d61d841e7890004fc4f54ef0704f50007ea6e041011634945d4960326fe05005336f3874ca4b96ec0915006fe0000706fe4fd4e127b0082ad4a42a15676fe0000356fe6e70086fe00007c4832772870354c11761774fd05005308a,
0x28317716c38858d00037b5be08a4f54ff1956fe00048f1962a54f552e0004fe38a3860450461880970935014ff1f819537b12f4f529c5915927dd52e7d40d67d40006421552834f50006fe02e1b30287984f506734b7890c70ce0cb6860ad0c0,
0x4fd8413174e113c0416912a100884100006734b7270c70c06e521b0504fe38a3860450460970934ff5011951f84f537b12f2ae16f2721b05907d42ae00052e6fe1f858d2a56424f52871951747f608a21b3311b121b00058d29f13c4ff195,
0x8d2ae02e1b30287986ec27284121b7270674fc57261200015635f27108a1954ff21b0002ff06734b7270c758d84100003504526e33212f6ec0007ea2ae4fc11645d84105005336f4ca6986ec4fd5000452ae0000708410350450946e7008841,
0x5e032f5d30b10ed0d84173c90004a11f829a00412f28744c1740210005f65f502169806734b7270c70c06e53c10501884fe3c10004fc4fd05005338c69869800005c82948a4a16ff1760534fe4890320212980210006113ca6135a5612640789,
0x17e43942b1d842b00016c5d32871b41745520d60d941e5d30001164fd3170700417793c95ad0935ac5ab3c70bb0c039851b0c77790001150c73d65d32a52a43c73c700014016c2982870085d30003c975e7274653985dd5de0890c50c4197185,
0x5c75d4790413100534fc48934b16c0c70ce3e05d30000281b05f77ea3c102163305c63263177906734b7270c70ce0cb75e0ad0c06e518e3e05ad08d0d35ac5ab42b16c1565d32834ff19542b0002a54f516b15519528729f500174046548289,
0x871e5d305c29e0822b205036f3961580ca3e05d30005d30530503636e53993490670cb08d4ca7585005d30002a406772752e5d300042b2725d36982ff30006772715619527169800069806734b7270c70ce16f1566e53e005016c2b9698000,
0xbd0bb0c04f56421952874f700808d4cd3da4cd0002ff4fd0700284e17d72a417600816828717716b55561200013c7d72a127b0087d700006d64064000006c6123475d30786404fc4fe07a74b5d300069803504404519d3326ec4fe12f028094,
0x4b01ad03334028613915a49571f00867729367662103c1a062033e39b44a1c700028700836304203103b19a8074f828929816e6211a020562024123f1c73992c80c710743e1c70003407c93630002832c60150422982980003993191a0698000,
0x16e1423e582559b13759a2835993e30003e53e30cc3e500031c1c74ca2870082963630420313492891a013d16e3e53e30cc1c700017702716b2894b034028671915a23d05271f5570d90e540f4ca00061f08d37912f08b1c717776f02716b289,
0x2c843e10733e00060003b5ff2865fe01c1152890ce1ad5223d765d0d042b0003e329642b03203c33e2832c613703137928908b16e3e533e00029834960003b1a55ff3403e45fe7190d13d742b0008251a05fe2985ff6002960004f7307036289,
0x17700476f02716b4ca3c828908d0081744b003656b37954f28608b0ce01442b4654af21e24c21f2f32f30004af4b52474af00028700817433e61f08d56b37929608a08b37242b2c629803104019a80762128950162016e3992050c723f23c241,
0x35f16c00017700400976f16c3887270555be33e4a22aa42b27b69131c4954b01ad34071913928e6211a06203e561f27b00002e02827742b0001744a24a200017616855533e00027248a2a502863367a7ea4f66326796316784cd7270551c733e,
0x1de1db4310520003d75220d065d6aa00054c4d11ea1dc54f53f0d04d10000030082876da1b302879826e47930059316c5be01802527103b34081f2856ab71913913a6aa47b2c03796a903608a6a75016a66d54b835e21f6ab000594055595727,
0x13850160b1f31f30004f62871740241640172836000525be05572719531c4f73004a708d04603277b34808b0520004cd7270555ff5fe8251150c73994d108d56b37903b12f08a08b28529a15a6336326316aa0d10d31ad0520c95011ea1f7402,
0x1d01e2ff4fd03213828c1f30001372832840270520006122f327b6ab05202e1b302842b79807c47930017516701d81f6332a22c06094b003a19a6326082834f563160701572760a2be1f308b53558f0b108d1373dd8254d10ce1f30003d7553,
0x52f02e0284ef71e00009449e5fa03518b5f93476985f852f4b01ad3407195223c50ce3cd52f0003f111503e0340ce1ae09451a4a771e0084a203b04436371e0001f334738e08d10e75e72746559b09159a3405994b00403490525be2a52a2055,
0x4f81ea1f74021de1db43140200002e1b302804a03e1a333d7986ec07c4792fd2714fe3472e063313701863237942b63112f08b17581f16626e60919a18b60860a41e6075515220d960b2e00005be2a52a21f805515d01e00e71e59b59a599694,
0x54f3dd0ce60a0000910523404b02510006912870944b003617700476f16b34031c49533e7191ad13928e5ab1a13e55ad5ac2aa39b1f828e0008253f11150340c70ce09451a3991744d108d56b03b3405e47195e56aa0d10d30ab1ad54f2513a6,
0x1442d0ae19d44a42239b1b14d027a2931396790005f11a05f03195ef44a00042d5075e15e242d0005bc1390142711b944a0442930140006094b019a60860751760a2832962980172ad58f08a08b3724f83e520523f23c1ce2c823f00017716b,
0x1562712830284a252f52f0007275dd71e2e07ea4f640259b5fe5de59a5e059925156b38e28e00817423f3402c64495e471917700416b4a25e554f29e2a40ce0cc63367a5d758f55763267954208a63167837271f0d96770e30e573067640f0d1,
0x4cd05072770749b6005ff5fe8251153990c74cd0001f349b0434f831e08b1a046d39949b0003402c671917702016b4f839033e1ad39b1a044a49b12b05549b00031c4f708d39008b0977cf3400520411f30001f36791964f55be2a52a21f815d,
0x49e08d0083773904f308b09746d3406e504005545d41f0324f30005e534019a04351731e39b1a05e50005e47195e54f83901ad6ea39b5220cb1a00dd05a44a0cc55412b5530550f80df4fd3ef0446ec5925905915e500070738d05049b0004f6,
0x50143b04634022b22b0004f302e1b30286cd79807c2c12a081f01d60927260804a6074fe0503dd0c519a39b5001a108d3494f300051739b0ca0cb3dd3dd00042b4830035fa5932ac5f916c5f84fc2580504fd2a02a00007ea4f60505e531c4f7,
0x5512b00008d0913773870553770005e352f04f49b4f34cd02e1b302879807c22b0502be34081f71942b0251682c316139b0d37e35e300060903a6082716070153dd71d2be0c519813d5222be0002884fe0b10d016b04a1a62c027208a08b01d,
0x12b0505be2a52a215d00e01e4e13407194f877b13928549427a27b0334c101e00034751a03616409477b0004b04f87194e151a0ce16475849e4e10004e108b38905572748f77b58d08d4e100036f7073964b90c56ea3774f719a1a031531912b,
0x1773a66d54b84ce21f4ce0003403764b012f08b6910081742a848f19a75803b60a5170ce29865d4d00d02a80004f76d208d49672777b8251154d10ce48f0005fe0525ff60077b00036f19a15a31c2a81971613992a800001e1f80535be01e000,
0x5460001ad29000817430436317764216b54f0ce0cc39854636300004603630430400028709428e17716b03631733e49527b2901392900004b069100817448f75803b0420c70ce33c05237912f0824ce65d0d016b4d02980520000d12950ab16e,
0x6aa31c4f73076d208d13a2eb7994942eb0003636910081746aa0c50d12953981770dc0c70ab2c62853a660019513a7273795ff12f5fe0827554ce1a56aa0005462c628560019515a7273985ff0ce5fe6aa6aa00017764216b54f0ce0cc398546,
0x81740525220c52951ad3981ea4f70cb54c08d3630000ce16468b2a405505200038e08d09110e75e1152eb00030434731c3633630001f805318938e08d10e75e7274655fe2515ff6001890002a87192eb05236f0c50bb0c419a1894f7189000,
0x37608b34738e60c1ad08d0ce0bf16468b2015dd6910000521ad7d70cb03b31c4f704008d07c49672777b4d17d700019a03b60a4f52837272ad05503b00039868b15a0552bc3890707d77d700034751a0c71973981ad0003407194f83632eb290,
0x39868b0c50bb0c45ff3d75fe3f10002c14ef3f11f82a001d27204a6ec4fe1c23110557272c10002ac12f6e637637935f03e3f10913f10005be2a500e26e4ef59316c4ef0007ea4f601e18912b0503634b06914f830f0081747196336326317d7,
0x2f900062d49b62c62b4ef43b1751661d12f908b1d10001d13985540c51985225510530df2883a41d10000c70ce0cb39905028822b0d33a45511d11d100034081f71942b4830034d86000342723f10c70cb16f3992a90501392882c016b4ef000,
0x2995016b26d56b14b821e21f3656d500043b03a4b019a7580091757671662834f536f0ce0cb01801572747d4c771933c25137912f26e2a916f27218b42241e1d833c00037651708b5223e54d04c723521f2243574c700038e2eb08d34075e758,
0x5543b00005036f3960c515a1616ea2c30550250271212c300034770738d2f96ec7a42f90001d14796d26336326312f933c34081f71942b4830030254c14d860003403c3f12723490c70cb16f27b6b508d3992a96b43791396b308a2c047b304,
0x5530a00036f3960c51980b53b240d00047929e0284a14f648830f0780081744a201703103328334056440d0343324a10006405e369102e1b30286cd79807c2c16d51f82f922b2c343b81f4835934c116c64000043b03a0092834f501872747d,
0x1641582b25330004790216b60356b600002e02844d07c2a700300412f7f242b1321267de00a02e0001f84a15224f648805000836f3960c50b56ea3b20551641582bc5220006cd30a34075d30c0861a305052236f0c552200003a40d0504fc30a,
0x74308b47000028527a0042850003074dd1a703f5d35be58a5527300d00c41773db2c65a159f5a03db0000dc58a5555a116b5a02c659f58a00005005349b15208b5d30003a95335d364005c06a52202e4f64883026b605005336f3960c50b53b2,
0x46a00028501347015a3dd2eb04634260a04c2834f803f08b31c7430450327a404600009713a4f856b04b04600034538e2eb08d34251775e10e04639411577b2eb0001523dd7193dd0002a22a54a216400e15d28351a26e03f47031c0460324f8,
0x49039982331e1a179827226e51c60900060908e08c5c910e3950552a42a116415d51a6090000466094b06084f860703b2a22a54a216401715d28351a03f08b31c46a04060900003b31c4f704008d46a08b75e10e39511577b03b00074346a332,
0x37700005b0533074dd5be1a703f04b12f4f526e4e039836f0c70ce0cb51a08b2844810420c92830154f262162061f54c23d1ea54c00017716b0c90c900001301c2842840000c44e04e000006c06d06a4f63db05b6090505d379c1522e446d1b4,
0x1a903f3da4f708d60a0004b04f871903b03b00008c5c934551a39819715a2851970003074dd03f04b12f4f54f826e4e008b39838e75e08d75e0005be2a22a501715d4e12854704e100005049b5d379c3dd2e47cf46d0c43b81b43775524f71a7,
0x6fd15a2852b204082e04000029e4420672652694420004f60781da05c30205b30f04b04c4f732205029e44205526526930f0001523221b47aa32200054c3774e175e05219703b28501315a3982eb0cb60a09713a4f84f71da1da00060a4ed283,
0x4b04103127626e76304100034208c5c90403453983016fd19a30934200002748b04b04c12250028534213a34200001c02716e2b24890170502836ea7046005fe5ff02700004c0314fe79826e05012f36f51c15a2b212200008c5c9345122398,
0x59a28359974b00004131076304b5760c50bb39406774b0503967040b51a174312f08926e4801b05f71856305f662f5f562e7dd3f04114140e074b0004fe38a74b57534557419974b00039836f1ae0504fe04b00075819a1ae36f4fe050763000,
0x25c15a46e0005be2a505b0594a245e16d00005c14405873848016d12f73800044234274b08e08c5c934520d3986fd0c50c45521a74a702456d2b52b219d1441583e03e50ca14400074b30c28575d05001304b3960c51580ca8256ea54f59b177,
0x6d23091b01887601ae3a64180677270ad5431bb3454966fe08d3450005434310861d81ea41d2950e25515430004fe38a1ae1a90c971045e3140677273864f509108903f4ff3140000bb15a7270672a425c4a205b2bb2bb00008c5c946e34b398,
0x5f701315859b5f654f59a5f50b15997603ef3cd4af1b421e4bb4b32474bb00016d46e2bb39836f0c70ce0cb31405b6d40c92ad03f6d23091b01887603a64180677270a20ad15563329f63263134554328517b2bb0002834f52ad7270672ad000,
0x132bc0130001774a254f2bc1584bb0002bb0534af08c5c938f34b2bb0004fe38a4bb39804b4af79826e27251c12f4af0001b05907605915924af00048948a4a248a0005760c50bb0c457572757406745e38f1770044a219909726e2bc3d71b0,
0x28326e13c49603f1964ff08d51b0004a20c92a50c90007270672a10702a426e4a216415d69445e60003f5ff5fe8254651a950008d3de4d14d10001a91883a61a900036f3960c50ca0cb6ea34b4bb0132836005ff5fe82508e08c38c4bb000017,
0x58d5ab14018e4f25521b45ad0004963de4960002a52724f51551b003f29f28950008d4963de28900004c18876028941801c16e17e5432855511bb1426512890004fe04c0242a528915529f2b901f0240000240172b90240000132a10702a451b,
0x82939582f41600038a04b57557604b0007382bb4bb6330504af08c5c938f34b7380004426336326315ad08c5c934b2a469436e6000883f16330004d10ad0bf0bd0bb0c03980c70c951b06752e02428901729f28300e03f26e4965ad08d5ac7f6,
0xc43d759b13559a27159913500047906005c07004733008d08e33237b0550597277ac3883001aa7ac0000480473000470005331b502a02d02f2617ea00817460930f7380600786e441648a0044a25747f329e1b05f75f65f504b08e08c5c910e,
0xcb05305039632f00048317579f7282721ab6ec1ae38827539575f74575f0001350451b502f04c74327231014b05371032f37b0ce0cb7f408d1350001ab0485557431a774300048317512679f2752720450450000786b82af38a2b106536f0bb,
0x54f0b81dd42652600032f2af5281e42780ce52654f0b81dd4262780000530503963947de0cb27056c75831532f00079826e00300412f7ac32f08e5c90883303f104860027227100d7ac00033213505c75f1b502f74301927272714b74532f45e,
0x3602703d72780d063b0000ad0c03887300d01aa0d627053512f2700000530507047de6ea39656c4fd05a0893493320397040001ab04838834908d52627801b33e2b12750530506fd3947de36f50056c19a4910480000782af5281e40690ce526,
0x1d33150ce3b254f1dd3b200011575867e31567d6481dc67c64767b6465074220ae3150002af2b11e401b0672702ff47d1ab1765287b20ce42654f1dd2b10000487046b82af38a2b11e463f01b0674fd31763e63d63b63a39836f23d06508d093,
0x2a10503992bf1622bf0002957ac02d1b25fd48307c5fc0091751263b208e08c5c90883493e580910e40b3953980ca4265dd0c45530f20e24240ae0ed10e00063b29e1672b107839f0477de7fa34947856c67f2ff47d1ab17633e3887b247e426,
0x79f2727286ec2757706ec0001b25fd5fc64c0504f407b1b34fd1ab1a354f07b00004734908d2a17278113882365971ab01d5962722360000194782cf0552a100012f07058f0190001b502d02f79826e00300412f46d74301927272700e7452c2,
0xd33e42d63d30cc3e50003002fd0352fd0005985fb4161b602902b0307ee10e06c06d06a17508e08c49b04734933002d12f26e5980002bf48307c17523604f6ec5fd5fc64c0503885dd07b05550f1750007276ea3880d338800079826e00312f,
0x1a13d33cf3950cc59b67f83b59a67e30059967d62d62c62b5533980c53361b272b4114140ae67c50767b6680003382722711981383364ff09133600006c06a04f5a43816670506664f638d4fc6641b383566355340f0f81de42f5530003e50d1,
0x43e43c0c55172420ff55d36b0000ce0cb3b73990503b700072739505c0ce3d33e07b21900db79e4fe08b45a11e2950004114120b771600006d06007871683b6b82af4fc4fe68b17707a1902955155150000870883496683e50ca0cb0bc0b51a0,
0xb10d30d03a453542112f1d02e76ea6ea0001b272b3a47160ae0ad18b2955dd36b4fd0ce0cc1153984175de0c55e05075e15e20ff0003d33e00b77b241779e1de08a4fd4fd00006c06a3b71155285de0505e036b3990b54141db5e15e2507,
0x27259b59a59927139201600d16c2aa39200054f3d30d50b70b54123990ae3b70003b739568b0ad0bf0bd0bb35f06c06a6ea3d112f5f852079381f5a159f5a05f80000c70ce0cb6ea54f3d33e00d50b77b241217679e18b27708b08a66f7a03b7,
0x62d62c62b0ff3381b35f875d0b10d30ca0d03a45354221d012f39b2e775d00075d0c70ce54f3d30d50b74120ad18b4fd75d0005280500533923983960b58253d359b1a319859a79575d81f5992c127727401875d00006c06a3b70bf1a3115,
0x2514b038e33a08b29a0003ac49f3fe41e7357b238d1a222b49f0001b218f03872b4113498050ce0bf0a555411539841d59b0920931db59a38e42e59908b0f81e583676779028f4b04f85011a38050003ac53a3d41b308608b8053401e21ea805,
0x83666f08b7a025100054f3d31770b70b50b87b22d617679e27712f76781f76d4b003a19a0892713d11360862aa33a73518b81f0000b10d30ca0d053542259512f59429c29a16b05c2fd4c10678053381b349f0ce0bf1a311559b08959a5992c6,
0x8b8367671a30db1b30f679040028f1f74b04f87670003ff11e0f879028f4b04f85011a31a300005c06a39f78f09308934980977a78c78c0003384791b305c2fd4c106716c77528881f0ce0bf1a311527259b59a59927125100d13801858f38e,
0xc70d32952950003384791b305c4c116c7275be4f54744740000ce0bf39525100029a2511b272b7673d37b218f17679e2fd47d12f05c56c7670000ce0bf0cc55411552859b59a59978c2fd4c118f03806705553b34977517709209358f38e019,
0x47e0000c081106047e18f53a3d30db0d055247e00030047e19615547a47e0000d60d773079f0007f779833826e66812f79f33227204a26e00002b1b159366851575d7674741b22952fd72770619547f47a15647f00005c06a3c481168b1f8394,
0x5124141dd47a0000870883498090ca3d38090000ad0c071679f2af00025147e62d62c62b2af7270ad0c071679f47e00005c06a68b0cb0882af0500a23962af0000870883e508800006d06007814529737c14500047e7273952950cb0870883e5,
0x5e15e22b37163a40ae36b5073980c56680000d71721d33fe1b31dd4822b300005c06a1266cc0ce0cc41766811578c2b34fc0671260000876683491d30a166800080947a7163a40ae3d33e04fd7b218f29479e4fe6cc45a6cc0000d60d77b23fe,
0xbf3981260a51260002cf12f07077a7451b32cf0004782cf0552cf0007b218f1762f747d0552f700062d62c62b2af1266688096cc7163a40ae3d336b0b70b57b24173991761de05045e6680000d62b37b24146cc0000ce0cc4176681155de5e0,
0x48300926e1b272b1261b63fe0db7b273053b0d10c00b10d01aa1ab0a239774d30062d62c62b6cc7160a20002517273943d405c06a0a26b80a200047e5dd83b6682f72cf05c06a29e16712653a3d378a5121b30d312f06769308236a1260000ce,
0xfc0c73e745a0d14588110007270ad0bd0bb0c08112af79f0602e90db7b25523d30d08110002e677a53a4210f40b77b22d618f2e96f636c3ea08a2e900080912668b55406c2e90f84f677e3ff0862e90000c71886e54fe73512600032a07c47f,
0x3fe59412668b06c4f63ac1ea1260008115918235927da3ef3fe53a0d61770b70b518f14552d45705c06a68b7110ab3091f839445a74c30329737e8110007270ad6d70f43ea08908a34745718d39945700081105c06a29529e3c429d68b8091f8,
0x2518111b15932af05c06a68b3035928095912952950007da6c43fe0b717752d0ab29730339f39430300037e37c2972970007270ad0bd0c02af3ac0b77b25350db3fe1774571458091262af00053a3d30db0d05523ac0000b77b25354220db595,
0x7163a40ae3cf5075de5e25e05e13ff0000b50b87b22d618f0880db79e1155540890920f84f756b3ff06738908655400005c06a3980a552d41759259129e16425578c3a41b12b329e0003cf51378c78c0000b57b20881de11525578c255000,
0x8609153d4f71f70384f834903624144a43f64800042453541d5951db5944275be1e50f216816b00164616118649934964864764800071f40b16b08b4f80310363407c916b0004177163ff0ae0d178e3a61de78e0000c50a54173ff1b12b3115,
0x1775945be6470ae0b118b5073cf3d15e25de0895a10860915e05a053d11e50138e5e159f03642f7c90f816855250100041d0011db5f11864273491f75f081b5ef6470005176101870864f844a0000db1745520d16480ae0b150753b3cf3d1200,
0xf259a5994220011864f21611622a51e500071f40b0ca08b0884223e54f80920337af4f213676f18128d4220005ce0ae0b150753b3cf3d120008609153d4f70191f70384f83494f203308724133243f5cd1615cc5be20000059364877a3fe595,
0x51704f0005925915541e50d71721b179f3fe53b0d11740b10ca1156972b308839853842f4273cd06c0f248240b1f808b4f83e50330926e77af1684f22a22a513656701d56700078e0a539806c4f644a50120042453541d12f1db53842759b1e5,
0x154d0b16f63cf3cf00079d39b0ca1863cf3d13494f259b71913659a21659914128d4f200005361061000004f6101876470b13cf3d108909137204f0005171877194f818700011e61076b08b36e61000005004f83f81b0361864f839b719,
0x3e94fe0880bb0003d378a5120d30d00674fc36a39f36a0000ce0bf0cc29e5677da7d13ef3e752d3fe0d60a517739806c4f66100b50b82d618f50939973556b0500b10923e275508a37156b00004f6101874f25ef0501ea3cf5f11865f0349610,
0x4fe5007350927550c23a608b0ab3d750000005c06a36a0b70b50b87b22d679f0db79e3fe0bb3e03474fc38006738000039f45a39634773505018d0c26f63470005540880c71904fe39f45a19b3e03e00005df0ad0bb6d75de39836f1dc1901ea,
0xb70b50b87b22d618f79f0db79e3fe0bb08a59208859150008a0007184f750951a09239908a75505037108a00006c06711e39605036e71808a71800005311e36e08b11e0004fc4f60674fc0000ad0bb06c4f65097353990bb0005540c7190399,
0xd30000ce5670290000d00cc3d302a0000bf0c03ac0c000059835c78418502a73e4db0295980000a20280291b05903381b22955dd83b56b3804fc08a53a3d378a3ac7dc0b10d30ca0d00c03d408b0863401e20d77353a418500136f06c185000,
0x3960530000ce0a53980370000d60b70b57b218f08a14f0db79e0ce0bf56759512f71850931c49e3990375860505860000c002a0d37da7d13ef3e752d6c40ba3fe0d639817706c6100d600002951253a3d378a06c0671dd0d35383d4089086389,
0x1f80c002a77a52d5380ce0373984170c51153ff1740d73fe53800051253a3ac1dd0d15383d40890867bc5380007da52d53a03752d00077a78a1740ce11539877a0000b70b57b214f0db79e3fe12f05329c6301f862f39662e7351f8000050053,
0x613017356568c26442b35c78472b5903385b65b45382515090c051053a78a3ac7270897dc0d17bc3d40867dc0000b70b57b218f14f0db3fe17715039568b0ad06c06d06a4f65096e57355090001901504a54a70781500005dd83b4fc58606a,
0x53a6c452a0ba0cc25103774506c06d06a71f0dd1e34dd41c0b11d38330563cb3cd4276f61d647539b2812e18330000b82d618f09d3313310000d80d91b27dd32d1b01b132a17132509e40f0de0e48213f809b0a43283390367dd000703598005,
0x4dd31c7b131b6982a40502a40005d90b70b50b82d65d809d08e09e5d746d7c602c7b61b03e74ff0b70006e448937b05b7c639639906a7c600018f3311b11a63e818b1f04ff4f70754ff00079b7dd3f30d71721b13b532d7b61b03e76fc3313b3,
0xe808e40f40f0007277456d10e382108e08c5c940f51a42f1dc34b38c7450000ce16427218b04474506c2a47450005345350cc5350000ae0b142a0ce25116427218b04474506c4dd7b12a405c06a2b23981582b200007506c3982bc15806c000,
0x1b108e3323cd18842a0000d00cc42a0d00003e70d51b07b602c81e6da79800835f5350ae0b12b20d940f0cc0c46d10e38215c93953984344301db7980005520d174506f05c06a47948944c0533940cb1790132716003f15ff0a45fe3f853f3d8,
0x804547da7ee8331300b77980dc1b40d87b61b00d042a0ce0bf25167f5dd03767d3bb3cd0a508e0dd3cb0010000ae0b10624260c50a55073c067b67e67c67d67d0003980370c54143c03bb5de0ae5e05075e15e203700042a0b10ca5343bb3cb,
0x6b96ba6bb6bc6bd6be6bf6c06926d30902c93b964f09a0987dc13407e]

set_option maxRecDepth 2000000 in
private theorem checked212 : checkColumn 8 59186376 212 12 12 4095 63 6345 73 leftAuts rightAuts specs 0x51005000a00fff7ffeffffff001ff77389ffffd00fff7ffbdefb7f00000000000000000fff5fb9f7dfbb00fffff7efffbff00000000000000241d9bce3ffff00011400814188000802006201181ffeffffffffff000fffffefffff000ffffffffffe0005f214af75ffffffffffffffff000dbff45f47b0000fffffffb7ff000fffffffffff000fbdbef7f93d000a000025f039000fffffffffff000fffffffffff0005285000006290006e4c9d1bf9e6980000080086184100bf9bddaff7dff80920cdbc8e403180ffecfffff9e7980000060452800100e000eece600007fffeceffff9e7980e000e64e200007fffecfffff9e7980e000eece600007fcb7dd47ffffa0014f061034d4000e4ff7bc70e95fffffffffffffe00ecff7bcf0e95fffffffffffffe00e4ff7bc70e95ffe6ff7bc70e95ff 0x3fc000000000000001480000000000000000000000000000000000000000000000000000000151200000544800001552000005548000000520000001480000005200000000000000052000005448000000000000000000000000000000000000000000000000000000015120000054480000151200000544800001512000005448000015120000000000000000000000000000000000000000148000000000000000000000000000000000000001552000005548000015520000055480000000000000000000000000000000000000000000000000000000000000000544800000000000000000000000000000000000000155200000554800001552000005548000000520000001480000005200000000000000000000000148000000520000000000000000000000000000000000000000000000015520365555480191455200015554800000052000000148000000520000000000000155200000554800001552000005548000015520324515480d9145520000000000000005200000000000000052000000148000000520000001480000000000000000000001552000005548000015520000055480000005200000014800000052000000000000000000000000000000151200000544800000000000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001552000005548000015520000055480000005200000014800000052 c212 = true := by decide +kernel

theorem glue212 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (212 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 212 12 12 4095 63 6345 73 leftAuts rightAuts specs 0x51005000a00fff7ffeffffff001ff77389ffffd00fff7ffbdefb7f00000000000000000fff5fb9f7dfbb00fffff7efffbff00000000000000241d9bce3ffff00011400814188000802006201181ffeffffffffff000fffffefffff000ffffffffffe0005f214af75ffffffffffffffff000dbff45f47b0000fffffffb7ff000fffffffffff000fbdbef7f93d000a000025f039000fffffffffff000fffffffffff0005285000006290006e4c9d1bf9e6980000080086184100bf9bddaff7dff80920cdbc8e403180ffecfffff9e7980000060452800100e000eece600007fffeceffff9e7980e000e64e200007fffecfffff9e7980e000eece600007fcb7dd47ffffa0014f061034d4000e4ff7bc70e95fffffffffffffe00ecff7bcf0e95fffffffffffffe00e4ff7bc70e95ffe6ff7bc70e95ff 0x3fc000000000000001480000000000000000000000000000000000000000000000000000000151200000544800001552000005548000000520000001480000005200000000000000052000005448000000000000000000000000000000000000000000000000000000015120000054480000151200000544800001512000005448000015120000000000000000000000000000000000000000148000000000000000000000000000000000000001552000005548000015520000055480000000000000000000000000000000000000000000000000000000000000000544800000000000000000000000000000000000000155200000554800001552000005548000000520000001480000005200000000000000000000000148000000520000000000000000000000000000000000000000000000015520365555480191455200015554800000052000000148000000520000000000000155200000554800001552000005548000015520324515480d9145520000000000000005200000000000000052000000148000000520000001480000000000000000000001552000005548000015520000055480000005200000014800000052000000000000000000000000000000151200000544800000000000000148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001552000005548000015520000055480000005200000014800000052 c212 autL_ok autG_ok specs_ok checked212 r hm hw

private def c240 : List Nat := [
0x2e4665b1d21196d00049114475dd6a000431116a5b4175b05f115775b400abc20086b8aec0010d6d5a84e5a80008c286a6ba000200855b096b8ae6591104974eb900047121d397c44ae40010442966b8,
0x80201a0c8b25a1633c00354d68b4d6001d7a286ea28009f285380e11ba0a75c72a1400a168a31a8a000d22121621000ae443119d37486605c005b0b901eb976e6c95067090226a2b900013aed6d5a9d3,
0x749e1198671bde01505e7fe6a948220915117800080219b9a366e730882f09081585c4682607fd6b2f68a34a83318e57c8e1211ff000cfa14c631dff3588b88a2d8ba2f28dff000d83f22288800348cf,
0x8dc9b000e33c6082609ba38ec210bda869c4e9374ed4f655cf2b608001324ce3a2f4004791f8c084002606d8c4a280005c49114475a9765a4072e0561605e10dff0802166e5f0945e00252950257fc00,
0x10d7b97c4a0882566db15684519c299d4816d4350e25d6780f134535f850a282a695b31f87082292a5cef3b2942509b73d322f69d235238b48d002a1a713a4dd3b53d9573cad73c0047884a748d4d132,
0x205e1160559759e03d640bcc67884b781a51fa0950e9c4210d43a3aa78eb3e62d8ecf73fd0a90c5e000fb3f230a78eb42d0e50e376251250c0039ce17e89625e098240078a60311e2000c632e8331800,
0x66c220925f155e12047d781c41502a5a41c03a60590620ba755a40094824095af8ec00aed6a05cf70004712041ae4c60000d5b45e10442abebb0802101cb89cc6a2366e08a5f584460a57666c4a09275,
0x7f0cda0dfd22e2e4a918872358789f4a800a09fc7ec8a7f00047d208ee3b000e839282428005780f0655d9842d574000b0fb986282fe3b002755e02e03d640380005c49115757786619e3b080219ce6e,
0x128296880e0002208e5f5a4005a442abc20086739b86a08a5f119757799b15467091e12047d781c41504b0a8309801c0384a689760a55d0b2612fddf1b90a8ee9c4350e4aa3a336168509257400384e7,
0x9801c2340f5700e0a44d68a61128bf6c86e7f617a713236ccda3c82248f081c8d000bda74e1458dba6540a914753549644db000e93aa1784a1524617000fd47d1e8a1fd0000f0657e9844e03c005e55c,
0x234431184877a592e08d0016997c256c4b8aee595b04723400178c63dc072e15d10c445a48d20aaf7fc82000200865f66c2520800116b9abc200867397c6a095b1564670d5b52047d6cdf00a8341444b,
0xaeddb2e4661a0f794c28090266e4c6000200855b9e4253dc0010844125682e40574d671904676c0400003010b6208052dd5d10844125d25b04620800236af57443119d2574005a6546a0255740008021,
0x14062dde62e25108021964f7002519ac220915194400319691785e00041abebb080212e2733dc00178219e425ae4f795c071156c17800014b75b270116b90026d09550014b75b26b1145e000060216a,
0xa620c2749432a0f8de3950a9800293a4294276900012d1785e001ed6e04a14c290e25a96c1f968000d50f55c1f045556002a0d10e1444b61a7a29c8062a7b2fded6e04a0a65b178003dc5e10c4612167,
0xac290d05112e7a6e0801c5e91e46d9edef1382b001ed1c5b70d55707c11555800a84b688290da5b68c4fa44001365a1c5b70d557045556002a0d05112e7a2027b1e4bf6ec29689541285ea40f03aa91,
0x13752149641900022fa711e8a0a2412348bc004b5334c93f61d404023e470dc899170011648d00875000011f45d1c8be1a2922f00298a444a0adb71c5b80a43896d5707e910003555c1f0465b55580,
0x6e04a0a59e96e771345307c6da41577bcef140df0aa7a560c490000559a504a5e3c51728a97401048a62a37cdc29628878f5a81465124037c00409048d104000738bc85642a147d1947a28289048d8a2,
0x54d9b018b7116919003555c1f045556002a0d05112e7a56080041070ac4a13da27bc291b5bb900001369017a7b3a90796dbb128797b507000293c1b88e0711e5074560c608ca2a23941c006dc6b1c5ed,
0x631866129c47cfb8c0e080e06230ca8de058e5426f0004213343584610003a0e47ddf63298c0029c47cfb61a30380eb814a6000e139e03618006198d630a6634006f46d1e5bc9ec2d6f0009e42209655,
0x7e09023e1384c00320d0a18d0001084350e4fd8750209a7a3a370d73f0eb89a2d3fd87001749e8c4794001557307c11599710a83012c549e8806f04a7a25b1b42e70dbc001e5688710a5bc0b27b2fd70,
0x10c259b65200041abc20086731a0b89004311a555bd9b088062dc246f1e31ac71701e40a44a96c1f5cc5867a771b5c30bde512da55c4d084d87a70fc3d8fba7a3042ceb8ca373e10944a43424003a0e4,
0x3adf2900003d0f949e1a49c00384e79f67d000555cc1f045665c42a151d62006c9e9c31882e96dbc00045119db9e468095b95440094e6b94824094065465300045119db94c680a024099b994c0059e52,
0x54670090259e4431216859de6018682e2556f1e31ac71759c0790590a45868d730bc1f0465b59571189a09f527a790e4190b900e88c1243ccfb3fd2587a3d9063290a332a0a1256a0a8000a70fb8c0e0,
0x29c50d43000e98260900164708c0708004350ea7a3a3d0fc380e8a6699002739e4b810d6f42400190653dc09426a0198b790a52080212a2a000045119db9080059c439e5db0944766ca80025308021,
0x5b5645782c8ecce984e92fddf4a86e5d8000641a985640b5640002c8ee612fddf4286ea710d43a3a338cd7e61685088338005d4135b84a9d4817845867a5d7884b5c9e02f07e70a09a6543390cba0de2,
0x2dd092eebb01c082e25f10e6e781c45986f1c1e1184555d4132f16e584580a5ea6944b5d4000a8305d96104d75155e11f5e01504b981a20704a59178780000a5e2155e11f481782751504b12a605d81c,
0x4190b3823c818ca246398163750906002960b18c9ed702fe960015e6f4cc1e6969ee8439a96000e139d8680a8721a870016606c125cc61155e31c5c077429161a55d04b18400aec070208daec0019867,
0x12a5b07d731619e9dde512d723421361dc358cc061c0061e9c3f0f63ee1f8c0f83ae3261c001557307c1196d711884a1527a774801c687a59066f47c1e5c39ec2d418000b2999ee9c2fcfc3ed70a7a30,
0x9ac43096547fc00949672e8437fdff00041abc200859b090255d6bb2ec099cc681a4b89e50910c06954610a83061dc01c5e31557307c115c44b1527a6888012a5b7a02e1ddc361c000a50678c751c5dd,
0x7fc20086b959c439c06619ca82ed6a95c252a0009c0255aa792e86997de6024475b270000bb1aa5f2e80876d6a5a8009c2572ee7000005018b7575d22ec43ae56c094479e6731a6b9001ff014062de51,
0x73c0095024096bb660215aa792ea5f5b009aec00abebb084bb02679970baaec00952afaec20084bb6e4692e27954c2295000952702ec6a05e422ea540015008a549b4ba9500008021545b91a67000187,
0xa713236ccda3c923c0e281ce20001906a615f84e068001c8bf7a6611349b001b45587d1f8706d5b60f835564bc04c159c97b548531344a69c4b82292a5cec270efa50992520026dcf4c8bda748e48e2d,
0x389a204c6e129596c83426c13000350e159568131c00073c2a561b6070701b9f01444b388295fa5d9d68aa28001284f5ed7e04c185655c0d17e0015a68813129590d0356d4819d49b85c1a0384d7f661,
0x4a1304f7b67a7bc771c47b6edb70d04c002bb1986790841abc2008481090259da76000819e673088b854c81000bb56c07020b897d699ba8a1c1b51f4817c1b31444b0aa60070130a6755f8810015a,
0xe04a5625d6d19e69e771cc4d14c4ba40ef3c6971f1ef37e730002a311b81c5b70d03555c1f045801444b9e9a22004a9ede9a6158041070d0001dc797be7b13a7b000291325b07d570e1b69dd58310c4,
0xa0382daad954270e000779a91a03800064195af79868ab400080219643e002adab882012a02a04511a76014062dd6c57441abcbb080219cc681a4b89e422096550d15506c1255c3e0d5b71c4756e1ed,
0x11c419ad970d55704580554510f1ac6646b1b04d139d77780065dab1346b77197000380942754e5501447958380026d6bc412e438958450e00010c46121772dc3e0e25909827ab5de1a0696bc4300023,
0x1b08012de37be781344f0fd9d1d40002c11561570fc35671ab128717b4560003b0f1576b0751b1e37bc4d13c56675ed5ed9a2fc376b9ae0026b115970d55704580554510f1ac6646b1b04d139d765c00,
0x3c9fe5149c7f8004390f6358a29ca70029c8e0d95169f5140015a883c8ed7f8932469c3f0fba6a9a0010e4350f62891000932461424c003a4ea3a212158009d65b309e3001e61a0565543c6b9ac60075,
0x914003a4eaa4cf28a51ca7a33439134c103416448b11b8b0004051c8951c000fc3f51e8ce2941629001eb5e47f30c14a68a784a887f8f2a2688000e93aa1298aa13f0fda6e120014e98a662aa6200288,
0x4e9c78b0004ed364e5c6718000ec3c55dac0446b1b1806adef12c5113e741e1ed78c3f56010032888b245a71fd1fe113c8ed8a6110028da4e1126a110010e43d329151c8f92345a1b914003f0fd47a45,
0x3a8004dd3b4e98e63800a21e91e6880015502c11561570fc356e9ab1b46b7bdac13c3969e5b679c1028735edc68b0f2936a14ddcd98d002b4ae91e48654de734004c9339364d0011f47a473c8004f535,
0x7343b0f21155dac0446b1b1806adef12c5113e7478c3f562780400c1fe88211ed5ecbf210009148485dfda7084000792fd8ea851f3f4ea210eda4e0b83cf02321021000a6c843c09384084000e93aa9b,
0x7b43c1295502d580fc399dda71b5c67be2c3ca4da8537522635ec000d557045556003c12dac1ac6c201ef9e04f0fe5b0300a5ed8e916a147ceea79134518b9313492cab2c0b17417b000ed3ba953b800,
0x1d84a000400e9576b43d1e9b0600000f1b01ac6c6adef0c45067c350002509d5301406779971d445210685ed8002c11561570fc35679ab128717b43f001556003c12dac1ac807ad800017b6ac6b1c5ac,
0x3b0f1b01ac6c6adef6b4315601e02e5d5fc376851c47d1e13d167214c731cb2b0af2ccb49219164cda730004d5363c9160011c4584fa85324ce3e470004ed3a91c4f0012345a1b458001284f7b5ef,
0xf1a10c83796d57075cb001cc559a602c51561ab6b47672ded6ac000bc396adb01adab0006d1e9b00f4399d440601a405a2c98e6572d4a459c772c004dd3b98e642b54a7466300265a854a935c74d9cb,
0x9d440601a4074162d191a85324464e644003f91e3ca484e4b2645910013d4d5ca724ac2d1922d0009364e4e4b26464e0002f0e95397432029520c8007b4767bdad141cb5580b5617c0e80a9757c0003b,
0x780b6051c47d194791613e4a4f6a34e53092d344be3e93d2c604004c9338f930002a39250e4c11b92d2e4d243a8c003caa24e5344ad3293e504c1388fe4a46e4a001566980b560326b46d1e9b00f663,
0xc9580780b5fe580004b1459f9615602d585e832059ad6006d1ea756c03d960000ec3c6c06b1b1eb7bdad138325601e30d79984169600067a5867c166019f0004d6ad7c14d910f1b01ac6c7bdad0c958,
0x6cc7c2f1eb5e8000ec3c0c5aa6c1581e07a079ef6b65d5e44e0dc166ca6130d79001ed5f076139ef5f000698315601e02d7f5fc00194b60e03f9b5af104b91a2ad1165c0184a606586983c0d5b01b1ad,
0x6c1581e07a0780b7bdad974376c87f30e61059ce939414f6464691b48e1f9380047d1947a2093800472a15053293941001374ed3a991ce63d4b2a5c57380067d795580b5617a0c8166b5801e9b00f675,
0x9280047d194791692a4a0017c9395602d580c9ad1d87a6c03d6ce6388440601aa304320025d9d40a0747c55d32a851947a1f884fa88400441324b58860d0c4c8005f5a41025d9d4c05f4000ec3c0c5aa,
0x6a06a2e4259704511de6ae800962ba6a06a2e4680966d105e61165c00c060e04a5fc4b1457a13432929ed1d8786b5aa0bc405625d0784b0024e5580b5602f6b47a6c03d98d7d8b24aa864d4d9c77214a,
0x1af6a5532d953002ba1156912e5f094276a2b8190659ad5109c002e803019539e5af1a84b0002509d5354c00089692ea796bc6a5a40009026ae15b9ac065a5a81906554445000230a04b2e8641a6ba,
0x19a55000ba1906774a6a74c46080b96c4240965c6c40010daf080210fab811e790882556cb76c5db1a8686e5af000641a5b16c40097cba01a795aa7900027198672dda96bd53089af000280902656da9,
0x6699c2fc5776a710006b1c5d67005d0a5726700b18974084006c42865a56080210965556ddb2dc6a1a1b9094000a024099a9954b776c6a1a1b90a00065820955db2e656970039580011848954b6749d3,
0x84dc34f9487ca68a850d43a3a1c4003f0fb8c268000eb381f27c80099e684f93e00024099a9014062de7176c6a1a1b96a400118489add29bc652d868085b77602c1557304571176711b1c30d82e585b8,
0x5985d0c67d7586b1b0806f9c39e02e18a5b9dc0a30961610a63a0e49a2a14ed3c6513a7d8c9a05f920e1b8c2314a231000ff3ce1b86c007606b1c5d67005d0a57202c115d1731885a6959e9dc309f46d,
0x482288acff8ac007606b7585d5c80b045745cc62169e71b5c37b82e0b4736965b678309f40a4f9614a5f29a29d8c10d3e4f4a861a2b4ae37a693cc003a1f27c8003fcf38721d4a529000711557304571,
0x5985d0a9d61b08070e780b86267278002313cc555cc115c566174300c67d75a741ac6c70c2e78c629e07f1e561700bf2fc009fc7986e198c0790022b9a0796f479000e024e7f9fc003e4f4866190011f,
0x3e4f4a861a2b4ae37a69a740015573045715985d0c27d75a741ac787013b47e2ba787f4cdbf9a0a63a1330021b8669e8c133a869c4ed4e91d3b001d39b0652d8205bc05018b72fe6f085d81557304571,
0xb4110829d9be6f0026b6c06b754555cc115c56617430664110007a1b5d679c5d189725d00b7580070c2e0b42f4cdd51add61757202c115d1731885a96d9e695ee028339f4735853e4a5f2a76309a10d,
0x344c5811f47c4877c400488fc3ee278a91d3e0a0262688c8eb8c80039cd1316048d0982600061811488fc3ee6889ceb3e232044003a5866180084e99a701100046122781a8b919868748b65bc06759c3,
0x1606781618d7358000a7c6314e7596dec1b47c028111ccbc57d0a4c69c484f68622488c9e8900043508615834c531000116fc11001739d01d058c1578118c9f184e8ca70d343940a7a9f3769f000e7,
0x8388a0005016dd25be5d1ac0a7556e1485b0005d169725d00b174001d87a701dc0a45d5c9a602c2a0c1741805a5be04589a418e7596cc09d400891607ca1339cc58120d25e04002139a29c4350e8ea13,
0x498009a29c4350e8ea9c002992993b3a2684ec00229f3a667ea2e683529c7dce47cc00380e89fa7e0006b1d10a7ce82a2e68394898b62e499f3000e024df37cc0039ce1618e9a01f31acd39f1f522899,
0x30c0061a7e9a21b866306180057816984c32f9bf2f800380e1618e9a006b1d1d49f07839489498fc3ecf6880f60013b3806b1c9d4380004ec6b1d10aa70eb382159f089498fc3ecf6880e00022d8b926,
0x10844124250882330cba190671a5d274c461a8b997024099b9004006a66f76e6d1a8b9198680825c6e40301a7570dd90b82d0bc5d7705b5d00b0317297565170570c1a12f8f66186b7507877df330e61,
0x2b0ac6b2aceb4ad6b6adea5a9aa7aa2a9aaaabab273004022d5af]

set_option maxRecDepth 2000000 in
private theorem checked240 : checkColumn 8 59186376 240 10 10 1023 63 330 62 leftAuts rightAuts specs 0x1b00000000000009b000400400000400fff400b8c6a770037f00004e0833000000000000000000830020401a000037f0000441833000000000002801d000000010000590010020102814a0000000000804f0000010000856f12701b5d3bc000635b2e04cf90000c0a3a59964000513efadb7ff0000200801cdec000592feafa79f000eccef000a42000005086540000002190095d080000f4aaaafb7930007c2faafb201000000000042000000046001028800000a000980680000000400000961061800000000871861800180c4af71869800100900f71869001380104d7187180138090496127980100070468106000028838529906100e0002446400007f28590c1102200000100040080000109010308020001ff4ef00ffa40084ff6bc70e01fce5fd72c30e95ffe47973470e95ffe43278c70e95ff 0x3fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036491248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c240 = true := by decide +kernel

theorem glue240 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (240 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 240 10 10 1023 63 330 62 leftAuts rightAuts specs 0x1b00000000000009b000400400000400fff400b8c6a770037f00004e0833000000000000000000830020401a000037f0000441833000000000002801d000000010000590010020102814a0000000000804f0000010000856f12701b5d3bc000635b2e04cf90000c0a3a59964000513efadb7ff0000200801cdec000592feafa79f000eccef000a42000005086540000002190095d080000f4aaaafb7930007c2faafb201000000000042000000046001028800000a000980680000000400000961061800000000871861800180c4af71869800100900f71869001380104d7187180138090496127980100070468106000028838529906100e0002446400007f28590c1102200000100040080000109010308020001ff4ef00ffa40084ff6bc70e01fce5fd72c30e95ffe47973470e95ffe43278c70e95ff 0x3fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036491248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 c240 autL_ok autG_ok specs_ok checked240 r hm hw

end R45WCert

namespace OMA.R45W

private abbrev Rows := Fin 8 → Fin 16 → Bool

private def Maximal (r : Rows) : Prop :=
  ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
    IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
    lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
    lexValNat (extendRows 8 r) (colOrderNat 8)

private def firstColumn := (List.range 8).map (fun i => (i, 0))
private def laterColumns := ((List.range 16).drop 1).flatMap
  (fun j => (List.range 8).map (fun i => (i,j)))

private def word (c : Fin 8 → Bool) : Nat :=
  lexValNat (fun i _ => c (Fin.ofNat 8 i)) firstColumn

private lemma lex_append (f : Nat → Nat → Bool) (front tail : List (Nat × Nat)) :
    lexValNat f (front ++ tail) = lexValNat f front * 2 ^ tail.length + lexValNat f tail := by
  induction front with
  | nil => simp [lexValNat]
  | cons p front ih =>
    simp only [List.cons_append, lexValNat, List.length_append, pow_add, ih]
    split <;> ring

set_option maxRecDepth 4096 in
private lemma lex_split (r : Rows) :
    lexValNat (extendRows 8 r) (colOrderNat 8) =
      word (fun i => r i 0) * 2^120 + lexValNat (extendRows 8 r) laterColumns := by
  change lexValNat _ (firstColumn ++ laterColumns) = _
  have hlen : laterColumns.length = 120 := by decide +kernel
  rw [lex_append, hlen]
  rfl

set_option maxRecDepth 4096 in
private lemma word_mono (r s : Rows) (h :
    lexValNat (extendRows 8 r) (colOrderNat 8) ≤
    lexValNat (extendRows 8 s) (colOrderNat 8)) :
    word (fun i => r i 0) ≤ word (fun i => s i 0) := by
  rw [lex_split, lex_split] at h
  have hlt := lexValNat_lt (extendRows 8 s) laterColumns
  have hlen : laterColumns.length = 120 := by decide +kernel
  rw [hlen] at hlt
  omega

private def rotations (k i : Fin 8) : Fin 8 := i + k
private def reflections (k i : Fin 8) : Fin 8 := k - i

private theorem dihedral_auto : ∀ k : Fin 8,
    IsAuto 8 59186376 (rotations k) ∧ IsAuto 8 59186376 (reflections k) := by
  unfold IsAuto Function.Injective
  decide +kernel

private def isBracelet (c : Fin 8 → Bool) : Prop :=
  ∀ k, word (c ∘ rotations k) ≤ word c ∧ word (c ∘ reflections k) ≤ word c

private lemma maximal_column (r : Rows) (h : Maximal r) :
    isBracelet (fun i => r i 0) := by
  intro k
  exact ⟨word_mono _ _ (h _ id (dihedral_auto k).1 (isAuto_id _ _)),
         word_mono _ _ (h _ id (dihedral_auto k).2 (isAuto_id _ _))⟩





private theorem packedBits : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) i =
      (word ![a,b,c,d,e,f,g,h]).testBit (8 - 1 - i.val) := by decide +kernel

private theorem firstColumnBits (c : Fin 8 → Bool) (i : Fin 8) :
    c i = (word c).testBit (8 - 1 - i.val) := by
  have heq : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] : Fin 8 → Bool) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [heq] using packedBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) i



theorem col_proved (r : Rows) (hm : Maximal r)
    (hw : word (fun i => r i 0) ∈ ([170,204,212,240] : List Nat)) : HasClique 8 59186376 r := by
  have hb := firstColumnBits (fun i => r i 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h
  · rw [h] at hb
    exact R45WCert.glue170 r hm hb
  · rw [h] at hb
    exact R45WCert.glue204 r hm hb
  · rw [h] at hb
    exact R45WCert.glue212 r hm hb
  · rw [h] at hb
    exact R45WCert.glue240 r hm hb

end OMA.R45W

theorem lexT_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex f L = OMA.R45W.lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2.lex, OMA.R45W.lexValNat, ih]

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2

def H1 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [228] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

def H2 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [232] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

def H3 : Prop :=
  let maskG : Nat := 0xcb94e332f53ae143a3b6933356490b
  let bit := fun (m i j : Nat) => m.testBit (j * (j-1) / 2 + i)
  let edge := fun m i j => if i < j then bit m i j else bit m j i
  let aut := fun (n m : Nat) (p : Fin n → Fin n) =>
    Function.Injective p ∧ ∀ i j, i ≠ j → edge m (p i).val (p j).val = edge m i.val j.val
  let rec lex (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat
    | [] => 0
    | (i,j) :: t => (if f i j then 2 ^ t.length else 0) + lex f t
  let score := fun (r : Fin 8 → Fin 16 → Bool) => lex
    (fun i j => if h : i < 8 ∧ j < 16 then r ⟨i,h.1⟩ ⟨j,h.2⟩ else false)
    ((List.range 16).flatMap fun j => (List.range 8).map fun i => (i,j))
  ∀ r : Fin 8 → Fin 16 → Bool,
    (∀ p q, aut 8 59186376 p → aut 16 maskG q →
      score (fun i j => r (p i) (q j)) ≤ score r) →
    lex (fun i _ => r (Fin.ofNat 8 i) 0) ((List.range 8).map fun i => (i,0)) ∈ [210,216] →
    ∃ (c : Bool) (s : Finset (Fin 8)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → bit 59186376 i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → bit maskG i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, r i j = c

theorem lexH1_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H1.lex f L = OMA.R45W.lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H1.lex, OMA.R45W.lexValNat, ih]

theorem lexH2_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H2.lex f L = OMA.R45W.lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H2.lex, OMA.R45W.lexValNat, ih]

theorem lexH3_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H3.lex f L = OMA.R45W.lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2.H3.lex, OMA.R45W.lexValNat, ih]

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H2 := by
  intro h1 h2 h3 r hm hw
  have hmax : OMA.R45W.Maximal r := by
    intro p q hp hq
    have h := hm p q hp hq
    simp only [lexT_eq] at h
    exact h
  rw [lexT_eq] at hw
  have hw' : OMA.R45W.word (fun i => r i 0) ∈ ([170,204,210,212,216,228,232,240] : List Nat) := hw
  by_cases hin : OMA.R45W.word (fun i => r i 0) ∈ ([170,204,212,240] : List Nat)
  · exact OMA.R45W.col_proved r hmax hin
  by_cases hk1 : OMA.R45W.word (fun i => r i 0) ∈ ([228] : List Nat)
  · apply h1 r
    · intro p q hp hq
      simp only [lexH1_eq]
      exact hmax p q hp hq
    · rw [lexH1_eq]
      exact hk1
  by_cases hk2 : OMA.R45W.word (fun i => r i 0) ∈ ([232] : List Nat)
  · apply h2 r
    · intro p q hp hq
      simp only [lexH2_eq]
      exact hmax p q hp hq
    · rw [lexH2_eq]
      exact hk2
  by_cases hk3 : OMA.R45W.word (fun i => r i 0) ∈ ([210,216] : List Nat)
  · apply h3 r
    · intro p q hp hq
      simp only [lexH3_eq]
      exact hmax p q hp hq
    · rw [lexH3_eq]
      exact hk3
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' hin hk1 hk2 hk3
  omega

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R2