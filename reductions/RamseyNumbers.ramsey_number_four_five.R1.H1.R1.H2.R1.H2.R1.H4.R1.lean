import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Splits the gluing instances of this step (one per listed graph) into consecutive segments of resolution
refutations. For each instance, `baseF_x` is its CNF (Ramsey clauses and lex-leader symmetry clauses); each
hypothesis states that an explicit list of clauses follows from the previous ones; the last segment of each
refutation, which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1_H4_R1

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
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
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
private def checkInstance (n mask depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat) : Bool :=
  let rCls := filterMask rMask (ramseyClauses n mask)
  let sCls := filterMask sMask (symClausesAux n autsL autsG symSpec (n * 16))
  match loadTree depth (rCls ++ sCls) with
  | none => false
  | some t =>
    runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
theorem refute_of_checkInstance (n mask depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat)
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true)
    (hSpec : symSpec.all (fun sp => decide (sp.1 < autsL.length) && decide (sp.2.1 < autsG.length)) = true)
    (hCheck : checkInstance n mask depth tokBits tokMask perChunkM1 steps chainFuel autsL autsG symSpec rMask sMask chunks = true)
    (rows : Fin n → Fin 16 → Bool) :
    HasClique n mask rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit n mask rows
  apply hlift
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
      filterMask sMask (symClausesAux n autsL autsG symSpec (n * 16)), validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · have hm := mem_filterMask h1
      exact validCl_agree (hRam cl hm).1 (hRam cl hm).2 hAgree
    · exact hSym cl (mem_filterMask h2)
  unfold checkInstance at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask (symClausesAux n autsL autsG symSpec (n * 16))) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ chainFuel (loadTree_all hAllValid hload) hCheck
private def autsL_a : List (List Nat) := [
[0,1,2,3,4,5],
[0,1,3,2,4,5],
[5,4,2,3,1,0],
[5,4,3,2,1,0]
]
private def autsG_a : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]
private def specs_a : List (Nat × Nat × Nat) := [
(0,1,8),(0,2,8),(0,3,8),(0,4,8),(0,5,8),(0,6,8),(0,7,8),(1,0,8),(1,1,8),(1,2,8),(1,3,8),(1,4,8),(1,5,8),(1,6,8),(1,7,8),(2,0,8),
(2,1,8),(2,2,8),(2,3,8),(2,4,8),(2,5,8),(2,6,8),(2,7,8),(3,0,8),(3,1,8),(3,2,8),(3,3,8),(3,4,8),(3,5,8),(3,6,8),(3,7,8)
]
private def baseF_a : List (Nat × Nat) :=
  ramseyClauses 6 3136 ++ symClausesAux 6 autsL_a autsG_a specs_a (6 * 16)
private def sega1_0 : List (Nat × Nat) := [
(0x9000900,0x300000000),
(0x10059005900,0x0),
(0x42004200,0x180000000000),
(0xe00000000,0x1000000000000000f),
(0x60000120e00000000,0x0),
(0x2002300a00000000,0x200000000000000),
(0x10001c00000,0xa80000000000),
(0x88008800,0x4102000000000000),
(0xa0000001e00000000,0x14),
(0x8000000098009800,0x200000000000000),
(0x12023430289600000,0xa800400200a3),
(0x2060c000c00,0x101000000000000),
(0x20042068c00ce00,0x100000000000000),
(0x8000920008289200,0x100000000000000),
(0x10051000000000000,0x200000000000000070),
(0x21a02101c000000000,0x0),
(0x18213124608080000,0x200000000000002400000100010000),
(0x20609080000,0x1000000000000000f),
(0x21a021028409400000,0x0),
(0x9003021200000000,0x200200000080020073),
(0x40000120600000000,0x200000000000000022),
(0x200420600004200,0x800000000000000),
(0x100000000,0x10200000000000102000000000000000000000007),
(0xc00000000005c00000,0x80000000000000000000),
(0x300020649004900,0x400000000000000),
(0x60000120608280000,0x0),
(0x1401100000c400000,0x40000000000000054),
(0x10c0000,0x401000000000000),
(0x4010c0000,0x40100000000),
(0x100600000000,0x4c00000000000000),
(0x13001021209400000,0x200000000000000072),
(0x10051000000000000,0x40000000000000054),
(0x40000000400040000,0x10000000000000000000000000000000000000),
(0x41080000,0x84040000000000000000),
(0x400000000009400000,0xa0040000000000000000),
(0x520210000010c0000,0x12000000000000000000),
(0x8000000008009800,0x200000044020000),
(0x41000000000041880000,0x88),
(0x12021000000000000,0x3000000000000000000),
(0x0,0x2000000000000080200000000),
(0x200062000a00ea00,0x102000000020000),
(0x100000481048100000,0x40000000000000000),
(0x11c011044200000000,0x0),
(0x5620106060904f600,0x400000000000000000001000101000100b0),
(0x40000000001840000,0xa0000000000000000000),
(0x410046004600000000,0xe7),
(0x80008180000,0x108000000000),
(0x40014091000000000000,0x90),
(0x4400000c4298440000,0x40000000000000000000),
(0x24000000242200000000,0x22),
(0x9004000000040000,0x44020000),
(0x9024000080040000,0x2000000),
(0x240200000000,0x81000000000000000000),
(0x513012402010c5100,0x400000006000000),
(0x80808380000,0x10000000000),
(0x2002200200000000,0x8000000000000000a0020000),
(0x600010c0600,0x801000000000000),
(0xff00,0x40810004081000408102040810000000000000000000300ff),
(0x40204020000,0x810880000000),
(0x510a01060209088e00,0x40100000804000082),
(0x1801100000000,0x500000000000000),
(0x2000600060000,0x10000000000000000000000000000000000000),
(0x110000c01100000000,0x20000000000000000),
(0x201060000,0xc0100010000),
(0xd00080000000d000,0x80004000000),
(0x1600100000000,0x804000000000000),
(0x39001040a040a0000,0x0),
(0x39001000a044a0000,0x48),
(0x18201030e0502c300,0x5000400000500ea),
(0x6000000000006000,0x440000),
(0x1060000030e00000000,0x80000000088),
(0x20000100600000000,0x44000000000000000000),
(0x33001020609400000,0x44000000000000000000),
(0x3000000000003000,0x88000000000),
(0x602060000,0x80000000000),
(0x203400102060000,0x200000000000000400000000010000),
(0x2001700100000000,0x400000000000000),
(0x203400106060000,0x200000000000000000000000010000),
(0x510001005100,0x8000000),
(0x1300100000000,0xa00000000000000),
(0x212821000008200000,0x2000000000000000000),
(0x410000004100,0x22000000000000),
(0x4802400000000,0x102000000000000),
(0x104110c00000000,0x200000000000000),
(0x80210001000000000000,0x700000000000000),
(0x10000000000000000000000000000100060e02ff00,0x100000400000000000000000000000800010500ff),
(0x80405040c00,0x102010000),
(0x1c00000000001000000,0x80080000),
(0x21c2130d0e0706c200,0x800000000000000000000000000000020108080000),
(0x800019000100d900,0x200040008000000),
(0x10001090e0e06ff00,0x200010800f6),
(0x40204020000,0x20081080000),
(0x2140110c2000000000,0x60000000000000014),
(0x10001090e0606ff00,0x8000000400000000000000000000000201010900ff),
(0x600060000,0x4000000000000000000000000000000000000),
(0x80018031000000000000,0x30),
(0x20000040a040a0000,0x80000000000000000000),
(0x1800000000001040000,0x80080044),
(0x920204020606e200,0x400000408000000),
(0xd0a06060000,0x1000000000000000f),
(0x38011040a040a0000,0x100000000000030),
(0x52000200000000,0x200400000000),
(0x180110d0a060eee00,0x5000205090000ba),
(0x100010d0a0606fe00,0x400000000000000000005000205090100fa),
(0x19001000000000000,0x44000000000000000000),
(0xc20000000200c200,0x400000),
(0x280000282800000000,0x2000000000000000000),
(0x40810001000000000000,0x802000000000000),
(0x13001000000000000,0xa000000000000000000),
(0xa181010d0882009300,0x20800020008000000),
(0x100010d0a0606ff00,0x400002000000000000004000205080100fe),
(0x10001044304020000,0x80000000000000000000000000000000000000000010000),
(0xa10001000000000000,0x902000000000000),
(0x7000000020007000,0x4000000),
(0x9c40000,0xa0000000000000000000),
(0x11c201060200004600,0x100000400000000),
(0x8400000a0009440000,0x20000000210420000000),
(0xe0000,0x1000000000000000f),
(0x5100000001005100,0x4000000),
(0x4000000000000000000000001000100000000,0x0),
(0x13965000001040000,0x2000000000000000044),
(0xc20000000200c200,0x4000000),
(0x820200000206c200,0x400000004000000),
(0x20204020206c200,0x808000404000000),
(0x41800000000001000000,0x18000000),
(0x10001000100000000,0x10000000000000100000000000000000000000005),
(0x2442000004020000,0x40000),
(0x83808080000,0x1000000),
(0x10001008100000000,0x4000000000000040000000000000000000000000000810000),
(0x8001048104800000,0x1000000000000000000000000000000000010200010000),
(0x58005801100,0xa4040000000),
(0x1418501040000,0x4000000000000040000000000000000000800000000010005),
(0x1408100000000,0x802000000000000),
(0x1000100000000,0x500050000000000),
(0x1408100000000,0xa400000000000000),
(0x2001602100000000,0x2000000000000),
(0x100000001840000,0x2010000000000000),
(0x8000082892009200,0x100000000000000),
(0x18c01040000,0x80000000),
(0xc00000000010e0000,0x80000000000000000000),
(0x2c0000282802840000,0x0),
(0x1801105c000000000,0x800000000000000c8),
(0x80000481800000000,0x40000000000000014),
(0x190154d8846063400,0x1000204890000de),
(0x48004800000,0x80080000000000000000),
(0x80000410800000000,0x84040000000000000000),
(0x90802060000,0x1000000000000000f),
(0x118013418000120000,0x82),
(0x1130014da846920000,0x4000000000000008a),
(0x14d800606ff00,0x4000001090000ff),
(0x418000000000,0x80020000000000000000),
(0x410800000000,0x84040000000000000000),
(0x11c011418004420000,0x0),
(0xac00240000,0x10000000),
(0x81808000000,0x10800000),
(0x24000000ac00000000,0x88),
(0x6000600,0x900000000),
(0x412821090000000000,0x12000000020000000000),
(0x2100000418082120000,0x0),
(0x52021418c82060000,0x8a),
(0x12421498c86167800,0x8000000000000000003000401200100de),
(0x413021094000000000,0x2000000000000000000),
(0x200000002060000,0x4c00000000000000),
(0x980080009800,0x40000000),
(0x40000000090040000,0x44000000000000000000),
(0x109800406ff00,0x4000000008000000000000000000000003000100ff),
(0x11d011000004420000,0x0),
(0x4420000,0xc0000000000000000000),
(0x2020616,0x0),
(0x0,0x80000000000000000004040000),
(0x400260026000000,0x800000000000000),
(0x80a083a,0x1000000),
(0x800000000010c,0x410000000000000),
(0x20052,0x20040000),
(0x6020000,0x10100000000),
(0x600000006820000,0x800000000000000),
(0x1006,0x4c00000000000000),
(0x1006,0x4800000000000000),
(0x1104,0x410000000000000),
(0x10c,0x40100000000),
(0xa0000201e,0x0),
(0x8820000008000000,0x40020000),
(0x602010c,0x80100000000),
(0x206,0x80100000000),
(0x104000000001184,0x800000000000000),
(0x1040000118c,0x0),
(0x2402000004020052,0x40000),
(0x18041c0,0x40000),
(0x10400000000118c,0x0),
(0x24020002,0x8100),
(0x12021a,0x10000),
(0x40200002642,0x0),
(0x3003000000000000,0x8000000000000003800),
(0x20007001000000000000,0x5000000000000000000),
(0x284,0x2050000000000000),
(0xc000c000000,0x5000),
(0x104118c,0x0),
(0x2048284,0x20000),
(0x1200000000021a,0x40000000000000),
(0xc400040,0x5000),
(0x2060000,0x80100000000),
(0x81000008858,0x0),
(0x41080000,0x8042000000000000),
(0x100000000001b,0x0),
(0x1100010011000000000000,0x1000000000000000000000000000000),
(0xc000e020000,0x10000000000000401),
(0x100003001000000000000,0x88000000000000000000000),
(0xd000d000100,0x10000000000000001),
(0x40000000602,0x10100000000),
(0x10800000000490800000000,0x400000000000000000000),
(0x204000000000286,0x800000000000000),
(0xa00000000004a4,0x10000000000000),
(0x820082000000,0x48000000000000),
(0x13021090009000000,0x2000000000000000000),
(0x10800000000490c00000000,0x0),
(0x200000052,0x200400000000),
(0x20000001a,0x108000000000),
(0x4000400040000000,0x4000000000000000400),
(0x800000000000000000000100000000,0x400000000000000000000000000000),
(0x48006e0,0x0),
(0x400040004000000,0x10000000000000001),
(0x40104218,0x10000),
(0x1000000212,0x12000000000),
(0x10400000186,0x4000000000000000000000000080000000000),
(0x212,0x12000000000),
(0x10000000184,0x201000000000),
(0x100000001c0,0x800800000000),
(0x100000000000184,0x2010000000000000),
(0x242000000000,0x110000000000000),
(0x4210,0x102200000000),
(0x40000000680,0x100900000000),
(0x4000602,0x1010000),
(0xd000c000908,0x10000000000010001),
(0x100010004000202,0x10000000000010101),
(0x800080008000000,0x10000000000000001),
(0x2000000024200000,0x110000000000000),
(0x20000000a4,0x280000000000),
(0x600000006,0x4000000000000000000000000000000000000),
(0x10041080000,0x140000000000),
(0x1100000001000686,0x830000002200000),
(0x200020002,0x4000000000000000000000000000000000000),
(0x60006,0x4800000000000000),
(0x4010c,0x4010000),
(0x100590059000000,0x0),
(0x4000400040000000,0x10000000000000001000),
(0x1600100000000,0x44000000000000),
(0x4100c70086000000,0x10000000000000201),
(0x160010000002c,0x240000000000000),
(0x100000000600100000000,0x804000000000000000000000),
(0x400000000002c,0x240000000000000),
(0x8000800080000000,0x1000000000000000100),
(0x70007c000c002000,0x0),
(0x2020202,0x120000000000000),
(0x1000000000005a,0x8100000000000000),
(0x10000000000052,0x4120000000000000),
(0x10000010159001f000202,0x10101),
(0x60006000000,0x10000000000000601),
(0x10c,0x4010000),
(0x602,0x10100000000),
(0x80800000838,0x10000000000),
(0x42000000000452,0x100000000000000),
(0xc000c60,0x2000000),
(0x60000000682,0x80000000000),
(0x20400000286,0x80000000000),
(0x13001000004a0,0x110000000000000),
(0x6,0x4000000000000000000000000480000000000),
(0x101700109000984,0x0),
(0x2000000c600c6000000,0x0),
(0x600000006,0x4800000000000000),
(0x20200000612,0x10000000000),
(0x120000005a,0x20000000000),
(0x1700100000286,0x800000000000000),
(0x100078006020180,0x800000008000000),
(0x110000001144,0x200000000000),
(0x90000000948,0x20000000000),
(0x286,0x2800000000000000),
(0x820000000210,0x102200000400),
(0x2000200020000000,0x8000000000000000800),
(0x200000000000212,0x120000000000000),
(0x1010b0009000286,0x40100810101),
(0x88100e0000000680,0x200000000000),
(0x1000000510051000000,0x8000000000000000000),
(0x600000000000682,0x800000000000000),
(0xe000e000000,0x10000000000000401),
(0x908,0x2010000),
(0x940,0x2200000000000000),
(0x820000000008828,0x400000000000000),
(0x184,0x2410000000000000),
(0x1940010000081a,0x4000000000000000000000000080000000000),
(0x1202100000000,0x300000000000000),
(0x1300100000968,0x200000000000000),
(0x93008000930,0x0),
(0x10c,0x8410000000000000),
(0x1200000000005a,0x200000000000000),
(0x2000200020000000,0x2000000000000000200),
(0x5000500000060006,0x4000000000008000400),
(0x90000000900,0x2200000000000000),
(0x10400000104,0x410000000000000),
(0x2000000860086000000,0x8400),
(0x10001000000000000,0xa000a00000000000000),
(0x100000001c0,0xa00000000000),
(0x850000008000000,0x20040000),
(0x2000284,0x20100000),
(0x120012d002d000000,0x100000000000800),
(0x8000000890089000000,0x4000000000000000000),
(0x8000800080000000,0x4000000000000000400),
(0x80000008d008d000000,0x0),
(0x10001c0,0x80080000),
(0x80000000818,0x140000000000),
(0x1000100010000000,0x8000000000000000800),
(0x200000000000686,0x810000000000000),
(0x400000004c0,0xa20000000000),
(0x883088000000,0x3000000000000000000000),
(0x184,0x2010000000000000),
(0x400000004a0,0x101000000000),
(0x2001702100000000,0x0),
(0x52,0x4120000000000000),
(0x2001600100000000,0xb0000000000),
(0xc001500100000000,0x8090200000000),
(0x2001900124020000,0x4800000000000000),
(0x1c0,0xa000000000000000),
(0x20000004200420002000000,0x800000000000000080000000),
(0x60000000000060206000000,0x100000000000000010000),
(0x4020402,0x8100000000000000),
(0x60000002200240006000000,0x1008000000000000),
(0x8011000000000000,0x50000000000),
(0x52,0x412000000000),
(0x100000000000000000000000000000000000000000000000000000000000010081008100000000,0x40000000000000000000000000000000000000000000000000000000000000000000000010000),
(0xe0006000c20,0x10000010000),
(0x6000682,0x80000000),
(0x1200000000025a,0x0),
(0x21000000210,0x1020000000000000),
(0x212,0x120000000000000),
(0xc21000000210,0x400),
(0x20000000008024,0x4500000000000000),
(0x200020200000202,0x4000000000000000000000000000000000000),
(0x201600100000286,0x800000000000000),
(0x1900100000000,0x408000000000000),
(0x1104100000000,0x220000000000000),
(0x8001901100000000,0x20000000000000),
(0x2101b00141080682,0x820000000000000),
(0x1018b008b000200,0x101),
(0x2021900100002428,0x0),
(0x1000100000000,0x4000000000000000000000802800000000000),
(0x1802100000212,0x2100000000000000),
(0x202000002428,0x800000000000),
(0x8210,0x2100000000000000),
(0x286,0x280000000000),
(0x800e10089000212,0x2100000000820100),
(0x10000004100410001000000,0x4000000000000000400000),
(0x20200000000040000000000,0x100000000080100000000),
(0x100018e008e000908,0x800000000000400),
(0x184,0xa8000000),
(0x200860086000000,0x100000000000000),
(0x8011820082010000,0x900000000000000),
(0x200000008100a0010000858,0x400002000000200),
(0x24002422,0x1000000),
(0x2001000070010000,0x800000000000000),
(0x10000801101c4,0x2000000000000000),
(0x20000000200c60082000442,0x100000004000000),
(0x2000a200a2000000,0x8200),
(0x40006100610000000000,0x2000000000000000000),
(0x442,0xc800000000000000),
(0x410000004100,0x84000000),
(0x302100002011001a,0x5000000),
(0x880000008830,0x10000000000),
(0x4108,0x84000000),
(0x808000000000938,0x0),
(0x100000001018e,0x80000008c000400),
(0x8000c0000000d78,0x200000000000000),
(0x3001000000010000,0xa000000),
(0x840010400000d54,0x0),
(0x900400000000,0x44000000),
(0x800000000000c40,0x8008000000000000),
(0x600000006,0x4c000000),
(0x4001000060810000,0x800000000000000),
(0x8000800080000000,0x20000000000000002000),
(0x8001000080310000,0x100000000000000),
(0x4002000240000000000,0x80008008000000000000),
(0x8000908,0x84000000),
(0x1080000410c,0x80000000000),
(0x6001200000000000,0x80400000000),
(0x2000a20482000000,0x408200),
(0x20019001240064010000,0x0),
(0x184,0x201000000000),
(0x5000500050000000,0x0),
(0x9004000000000000,0x44000000000000000000),
(0x3001428060010000,0x8000000),
(0x800000000012e,0x2800000000000000),
(0x800000000000e,0x4800000000000000),
(0x200c200c20004420000,0x0),
(0x80000000952,0x402000000000),
(0x184,0x20100000),
(0x10000000184,0x280000000000),
(0x10000000000fe,0x200),
(0x0,0x208),
(0x1006,0x48000000),
(0x118c,0x4100000),
(0x82040000,0x4048000000000000),
(0x1006,0x480000000000)
]
private def sega1_1 : List (Nat × Nat) := [
(0x948,0x20100000000),
(0x21000080a1000000000000,0x80800000),
(0x821009c4,0x2000000000000000),
(0x20042800000,0x80200000000),
(0x4000000042800000,0x2800000000000000),
(0x80000000850,0x200400000000),
(0x28400000000,0x2800000000000000),
(0x800185a,0xc0800000),
(0x2001220032010000,0x800000000000200),
(0x10021000000210000,0x80000000000000000000000000000000),
(0x4000428000000000,0x1800000000000000),
(0x8100858,0x2000000),
(0x140014e004e000000,0x800000000000400),
(0x8000850,0x41200000),
(0x10000000000de,0x200),
(0x2001020002020184,0x20000000000000000000000000008010c000203),
(0x20010100400101ac,0xa0800008c000002),
(0x200a000000020184,0x8c000000),
(0x200b000060030000,0x800000004000000),
(0x100e000000060000,0x4000000),
(0x2001200260030000,0x800000000000000),
(0x1000040810000,0x802000000000000),
(0x2201020292430000,0x800000000001201),
(0x2001000040010184,0x800000004100000),
(0x206020000000000,0x80100000000),
(0x80000000818,0x108000000000),
(0x8000958,0x6000000),
(0x202000006160000,0x0),
(0x8100858,0x80000000),
(0x1207520010030000,0x2000000a001201),
(0x9201d20014430000,0x20000000001200),
(0x68000000000,0x1008000000000000),
(0x3001000020010828,0x2000000),
(0x10000000080110000,0x20800000000000000000),
(0x3000300000000000,0x2080000000000002200),
(0x18011000000000000,0x20800000000000000000),
(0x202000006121104,0x0),
(0x1000000000001140,0x220000000000000),
(0x104018,0x14000000),
(0xa1082100858,0x0),
(0x2400ac,0x80000000),
(0x828,0x12000000),
(0x10001140,0x2200000),
(0x10e000c210900,0x20000000000000000000000100000221),
(0x244224000000,0x82000000000000008402),
(0x10000000000850,0x2200000000000000),
(0x1001101100000000403c,0x20000600000000000000),
(0x18041c4,0x0),
(0x24000000ac,0x800000000000),
(0x4018,0x140000000000),
(0x8080938,0x0),
(0x20042000000420002000000,0x100000000000000010000000),
(0x200860086004108,0x0),
(0x1a4,0x280200000000),
(0x2000000428000000000,0xa4000000000000000000),
(0x10000000000850,0x2004000000000000),
(0x8024,0x4040000000000000),
(0x200020202020000,0x4000000000000000000000000000000000000),
(0x40000000000c40,0x4004000000000000),
(0x9c8,0x80030000),
(0x19001640064004000,0x2000000000000000200),
(0x4000e000000000000,0x80800000000000000000),
(0x20200000200020200000000,0x4000000000000000000000000000000000000),
(0x10000000004018,0x1400000000000000),
(0x80019021000000000000,0x2000000000000000000),
(0x10000000000818,0x1200000000000000),
(0x60006000000,0x80028010000),
(0x1140,0x220000000000000),
(0x80019011000000000000,0x4000000000000000000),
(0x4180,0x880200000000),
(0x13021300000001000,0x2000000000000000200),
(0x20013021000000000000,0x2000000000000000000),
(0x8820000000000800,0x4002),
(0x7001200100000000,0x80000000000),
(0x215240324000000,0x4000000000001000000000000000000010203),
(0x80000000958,0x60000000000),
(0x4081000100000000,0x80200000000),
(0x4011000100000000,0x40400000000),
(0x10000000000d4,0x200),
(0x300100002001005a,0x8000000004000000),
(0x2000284,0x28000000),
(0x800030018a008a000000,0x0),
(0x410000004100,0x8002000000000000),
(0x2000bd4,0x2000000004000000),
(0x3001000002010284,0x4100000),
(0xb001000022010284,0x400000018000400),
(0x2004210,0x10200000),
(0x2021000022010214,0x400000010000002),
(0x1180000001001180,0x100000),
(0x80019031060006000000,0x0),
(0xe000000000000,0x1000000000000000d0003),
(0x80019021000000000000,0x1020),
(0x10019041000000000000,0x20000000000000000000),
(0x40130010e000e000000,0x0),
(0x4108,0x8400000000000000),
(0x3001620130020a80,0x4000080000000002),
(0x20000000284,0x280000000000),
(0x0,0x102),
(0x2001020002010ed6,0xc020101),
(0xc40,0x4004000000000000),
(0x9001080000000c40,0x20800000000),
(0x200000002100696,0x800000000000000),
(0x4c0,0x8208000000000000),
(0x8000818,0x10800000),
(0x1104000000000000,0x4100000),
(0x850,0x2004000000000000),
(0x80008a008a0000000000,0x10000000000000000000),
(0x200060080000,0x804000000000),
(0x200024082408,0x100000000),
(0x9041100100000000,0x800000000),
(0x204000000008286,0x0),
(0x4000e0000000e00,0x1000000000000000),
(0x800000000000818,0x1080000000000000),
(0x800000000000818,0x1404000000000000),
(0x90011040818,0x40100000000),
(0x680,0x100800000000),
(0x40006300630000000000,0x0),
(0xe000e0000000000,0x10000000000000001400),
(0x284,0x280000000000),
(0x88100800000001c4,0x200000000000),
(0xc210000000000210,0x400),
(0x44004c2,0x8000000),
(0x0,0x802),
(0x88100c00000006c0,0x200000000000),
(0x19001000010010000,0x8000000000000020000),
(0x680,0x1008000000000000),
(0x4000400040000000,0x8000000000000000800),
(0x40a044e,0x40000000),
(0x808000009280212,0x0),
(0x40000000442,0xc00000000000),
(0x2000206,0x48000000),
(0x8820080000000000,0x400200000000),
(0xc2104010c000000,0x10000000000000000000000000010001),
(0x9041000100000680,0x800000000),
(0x90808000000,0x2010000),
(0x80009000c000000,0x10000102010000),
(0x1c0,0xa00000000000),
(0x1c0,0xa0000000),
(0x1a001000000000104,0x8000410000000000800),
(0x1a8010900a8010000,0x8000000000000000800),
(0x41000000418800000000,0x80000000000000000000),
(0x6000682,0x8000000),
(0x40005000702,0x10000100000000),
(0x200000000000200a,0x8080000000000000),
(0x40005000702,0x8000000100000000),
(0x10000000080110000,0x5000000000000000000),
(0x10801c8,0x8802000000000000),
(0x80008000000,0x840002010000),
(0x1000100000384,0x800041000000800),
(0x5000000000007c2,0x820000000000000),
(0x10000000000018e,0xc800000000000000),
(0x40000000680,0x800900000000),
(0x20010c002c012402,0x103000001),
(0x4000442,0xc1000000),
(0x4c0,0x8008000000000000),
(0x41080500000006c2,0x800100000000),
(0x80088100000,0x50000000000),
(0x90009000000,0x10000000000000901),
(0x80018c210c000000,0x1000000000000000000000000000000000000000010000),
(0x8001801100000000,0x440200000000),
(0x16001000062004200,0x8000800000000000800),
(0x4000000000007d2,0x820000000000000),
(0x800240089108f000284,0x0),
(0x100110400000000,0x4800000000000000),
(0x80009900db000200,0x800000000000100),
(0xb0000000b0001000,0x100),
(0x2000290029000000,0x900),
(0x7001200100000000,0x40000000000),
(0x800881001c4,0x200000000000),
(0x4001e011000000000000,0x802000000000000),
(0x190010c000c000000,0x40000000000000004800),
(0x9000880098100000,0x40000000000),
(0x2001640104000682,0x80000000000),
(0x452,0xc100000000000000),
(0x800184,0x4100000),
(0xa001e,0x4000000),
(0x8001000090210000,0x4000000000000000),
(0x4c0,0xe000000000000000),
(0x0,0x1000000000000000001020000),
(0x0,0x100000000000000000000000000000001020000),
(0x0,0x4000000000000000000002080000),
(0x0,0x400000000000000000000000000000000002080000),
(0x0,0x4000000000000000000004080000),
(0x0,0x400000000000000000000000000000000004080000),
(0x0,0x1000000000000000008020000),
(0x0,0x100000000000000000000000000000008020000),
(0x0,0x80000000000000000008040000),
(0x0,0x200000000000000000000000000000000001010000),
(0x0,0x10000000000000000000000000000000000008800000),
(0x0,0x100000000000000000000008800000),
(0x0,0x100000000000000040400000000),
(0x0,0x8000000000000000040800000000),
(0x0,0x8000000000000000020800000000),
(0x0,0x2000000000000010200000000),
(0x0,0x100000000000000080400000000),
(0x0,0x200000000000404000000000000),
(0x0,0x10000000000000408000000000000),
(0x0,0x10000000000000208000000000000),
(0x0,0x4000000000102000000000000),
(0x0,0x200000000000804000000000000),
(0x0,0x4000000000802000000000000),
(0x4000000000000000000000000000100000000,0x0),
(0x0,0x1000000000000000010200000000000000000000),
(0x1000000000001,0x0),
(0x4000000000000000000000000000000000000,0x1000000000000),
(0x1000000000000000000000000,0x2),
(0x100000000000000000000000000000000000000,0x2),
(0x0,0x408),
(0x4000000000000000000000000000,0x8),
(0x400000000000000000000000000000000000000000,0x8),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000),
(0x400000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000),
(0x10000000000000000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000),
(0x100000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000),
(0x200000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000),
(0x4000000000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000),
(0x40000000000000000000000000000000000000000000000000000000,0x800000000000000000000),
(0x80000000000000000000000000000000000000000000000000000000000000000000,0x400000000000000000000),
(0x800000000000000000000000000000000000000000000000000000,0x400000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000),
(0x10000000000000000000000000000000000000000000000000000,0x200000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000),
(0x200000000000000000000000000000000000000000000000000,0x100000000000000000000),
(0x40000000000000000000000000000000000,0x80),
(0x4000000000000000000000000000000000000000000000000,0x80),
(0x800000000000000000000000000000000,0x40),
(0x80000000000000000000000000000000000000000000000,0x40),
(0x10000000000000000000000000000000,0x20),
(0x1000000000000000000000000000000000000000000000,0x20),
(0x200000000000000000000000000000,0x10),
(0x20000000000000000000000000000000000000000000,0x10),
(0x0,0x404),
(0x0,0x804),
(0x80000000000000000000000000,0x4),
(0x8000000000000000000000000000000000000000,0x4),
(0x48002c0074288c58,0x0),
(0x1004900490000000000,0x10000000000000000000),
(0x4300430020280000,0x10000000000000007100),
(0x1900100000000,0x4400000000000000),
(0x410c000001080000,0x400000),
(0x80040000000090240000,0x40000000000000000000),
(0x1900100000442,0x4800000000000000),
(0x400242006c2,0x80000000000),
(0x1042,0x4020000000000000),
(0x10000000000000000000000000000000000000,0x4000000000000000000000002000200000000),
(0x2001410830210692,0x800000000000000),
(0x1000000590059000000,0x0),
(0x1000100010000,0x8000000000000080000000000000000000000005),
(0x1000000180049000000,0x840000800000),
(0x100491040000,0x40000000000),
(0x1004000091040000,0x2000000000000000),
(0x80000000c000c58,0x300000000000000),
(0x1004100600000000,0x4000000000000000000000000000000000000),
(0x10045000d0040000,0x400000000000000),
(0x10c,0x401000000000000),
(0x1000100010000000,0x4000000000000000400),
(0x8001c0,0x2200000),
(0x286,0x801000000000000),
(0x1000004000ed8,0x2000000),
(0x400040204020000,0x4000000000000000000000000000000000000),
(0x80000000c000d58,0x200000000000000),
(0x100000000,0x8200000000000082000000000000000000050007),
(0x1000100000000,0x4000000000000000000000802080000000000),
(0x40130010e000e00,0x0),
(0x9080e000e00,0x1000000000000),
(0x6000ed8,0x0),
(0x4000ad8,0x0),
(0x12005a,0x2000000),
(0x100500003107021a,0x4000100),
(0x1001100410050850,0xa000000),
(0x1000ff0019000e5a,0x800000004000100),
(0x1001000090410000,0xa000000),
(0x1a02100000212,0x100000000000000),
(0x440000004c2,0x80000000000),
(0x910410040000,0x4000000),
(0x1000500450040c40,0x0),
(0x8000c0800000c08,0x1000000000000),
(0x4000e0000000e00,0x1000000000000),
(0x900090000000,0x4402),
(0x80010000000090310000,0x0),
(0xe009f0031020108,0x4000400),
(0x908,0x201000000000000),
(0xa00000000001e0000,0x20000000000000000000),
(0x600060200000000,0x4000000000000000000000000000000000000),
(0xe0000000e18,0x1200000000000000),
(0x2000e30082000100,0x10008400000000001000),
(0x0,0x400000000040000000000000005),
(0x2000200020000000,0x1000000000000000100),
(0x10000000040910000,0x10000000000000005000),
(0x420042000000,0x10080000000000005000),
(0x30291000028d0000,0x100000000000000000510002005),
(0x818,0x1600000000000000),
(0x20290801000c0c50,0x10000000000000000000040400010000),
(0x1000000000000000,0x410000004100000),
(0x441000100000c42,0x4000000000000000000000000080000000000),
(0x80800000808,0x1200000000000000),
(0x8201000c820d0000,0x4000000000000000c004),
(0x81000000858,0x20000000000),
(0x18081a,0x10000),
(0x9900db00c2000000,0xc100),
(0x908,0x1000000000000000004020000),
(0xad8,0x0),
(0x400050c,0x1000100000000),
(0x88009e0004002680,0x400000003020000),
(0x808480048280000,0x2000000000800),
(0x800090800000000,0x401000000000000),
(0x800090804000606,0x4000000000000000000000001000100000000),
(0x201000040110686,0x800000000000000),
(0x3001000000010184,0x4100000),
(0x10800000108,0x84000000),
(0x2001000040010000,0x40000000a000000),
(0xa421800080010400,0x100),
(0x1000080110000,0x500000000000000),
(0x100000041080000,0x8400000000000000),
(0x8001000090110000,0x400000000000000),
(0x4000000000004c0,0xa200000000000000),
(0x8101870090010600,0x6000100),
(0x16001000000000000,0x8000802000000004800),
(0x3000990099000000,0x800),
(0x21000020010000,0x100000007000000),
(0x90808000000,0x84000000),
(0x1000000000286,0x80000000a000800),
(0x410801000000,0x84000000),
(0x442,0xc00000000000),
(0x2021000000010000,0x3000000),
(0x4188000000000000,0x8000000000000000c100),
(0x4c0,0x800800000000),
(0x10001000006c0,0x8000800000000),
(0x800080001c4,0x200005000000),
(0x100000011400686,0x830000000000000),
(0x1002100000212,0x2100010000000000),
(0x900000009000000,0x10000000000000901),
(0x60000000600,0x101000000000000),
(0x602,0x101000000000000),
(0x900090000000000,0x10000000000000901),
(0x40010000000060910000,0x0),
(0x900090000000606,0x4000000000000000000000001040100000000),
(0x900090000000000,0x2010000),
(0xd000d0000000000,0x10000000000000801),
(0xe0088100680,0x200000000000),
(0x8000000881001c4,0x2000000000000000),
(0x480000006c0,0x2000000000),
(0x100100000000b0010000,0x1000000000000000000),
(0x88000000082000000000,0x1000000208000000000),
(0x480000006c0,0x200000000000),
(0x21000000010000,0x100000007000000),
(0x8001000090110000,0x20000000000000),
(0x100000000004180,0x8022000000000000),
(0x10000000000418e,0x8800000000000000),
(0x2000386,0xc100000),
(0x1800000000041c4,0x0),
(0x2d8,0x0),
(0x18200d2002421084e,0x4000800000003000601),
(0x310031000100,0x2000000000000000200),
(0x108000000000108,0x84020000),
(0x8010d000d0080110000,0x0),
(0x200000000000000000000000000000000000000000000000000000000000000001000000000000,0x100000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000000000000000000000000000000000100000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000000000000000000000800000000000000000),
(0x4000000000000000000000000000000000000000000000000000000000000001000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000000000000000001000000000000,0x40000000000000000000000000000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000000000000000010000,0x10000000000000000000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000000200000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000001000000000000,0x800000000000000000000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000000000000000000000100000000,0x400000000000000000000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000000010000000000000),
(0x400000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000100000000000000000),
(0x40000000000000000000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000080000),
(0x40000000000000000000000000000000000000000000000000000010000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000001000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000008000000000000),
(0x10000000000000000000000000000000000000000000000000000000000000100000000,0x8000000000000000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000000000010000,0x4000000000000000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000000000000080000000000000000),
(0x400000000000000000000000000000000000000000000000000000001000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000004000000000000),
(0x100000000000000000000000000000000000000000000000000000000000000010000,0x80000000000000000000000000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000000040000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000020000000000000000),
(0x400000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000001),
(0x1000000000000000000000000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000000000000000010000,0x400000000000000000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000000001000000000000,0x20000000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000100000000,0x10000000000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000000000000000010000,0x8000000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000010000000000000000,0x800000000000000000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000002000000000),
(0x200000000000000000000000000000000000000000000000000000010000,0x100000000000000000000000000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000200000000000000000),
(0x20000000000000000000000000000000000000000010000000000000000,0x10000000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000001000000000000,0x8000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000000001000000000),
(0x4000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000100000000000000000),
(0x200000000000000000000000000000000000000000001000000000000,0x100000000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000080000000000000000),
(0x4000000000000000000000000000000000000000001000000000000,0x2000000000000000000000000000000000000000000000000000000)
]
private def sega1_2 : List (Nat × Nat) := [
(0x2000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000400000000),
(0x1000000000000000000000000000000000000000000000000010000,0x800000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000040000000000000000),
(0x20000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000020000000000000000),
(0x1000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000001),
(0x80000000000000000000000000000100000000000000000000,0x40000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000010000000000000000,0x20000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000001000000000000,0x10000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000080000000000000),
(0x1000000000000000000000000000100000000000000000000,0x800000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000,0x800000000000000000000000004000000000000000000000),
(0x800000000000000000000000000000010000000000000000,0x400000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000000001000000000000,0x200000000000000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000100000000,0x100000000000000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000000000000,0x100000000000000000000000000000000040000000000000),
(0x10000000000000000000000000000010000000000000000,0x8000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000001000000000000,0x4000000000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000100000000,0x2000000000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000000000,0x2000000000000000000000000000000020000000000000),
(0x400000000000000000000000100000000000000000000,0x200000000000000000000000000000000000000000000),
(0x200000000000000000000000000010000000000000000,0x100000000000000000000000000000000000000000000),
(0x100000000000000000000000000000001000000000000,0x80000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000100000000,0x40000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000,0x40000000000000000000000000000010000000000000),
(0x8000000000000000000000100000000000000000000,0x4000000000000000000000000000000000000000000),
(0x4000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000),
(0x2000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000,0x800000000000000000000000000008000000000000),
(0x80000000000000000000000000000000000000000,0x40000000000000000000000040000000000000000),
(0x80000000000000000000000010000000000000000,0x40000000000000000000000000000000000000000),
(0x40000000000000000000000000001000000000000,0x20000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000,0x10000000000000000000000000004000000000000),
(0x10000000000000000000000000000000000010000,0x8000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000,0x8000000000000000000000000000000000040000),
(0x1000000000000000000000010000000000000000,0x800000000000000000000000000000000000000),
(0x800000000000000000000000001000000000000,0x400000000000000000000000000000000000000),
(0x200000000000000000000000000000000010000,0x100000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000,0x100000000000000000000000000000000020000),
(0x800000000000000100000000000000000000,0x400000000000000000000000000000000000),
(0x400000000000000000010000000000000000,0x200000000000000000000000000000000000),
(0x100000000000000000000000000000000000,0x80000000000000000000000008000000000),
(0x8000000000000000010000000000000000,0x4000000000000000000000000000000000),
(0x2000000000000000000000000100000000,0x1000000000000000000000000000000000),
(0x2000000000000000000000000000000000,0x1000000000000000000000004000000000),
(0x80000000000000000001000000000000,0x40000000000000000000000000000000),
(0x40000000000000000000000100000000,0x20000000000000000000000000000000),
(0x40000000000000000000000000000000,0x20000000000000000000002000000000),
(0x2000000000000010000000000000000,0x1000000000000000000000000000000),
(0x1000000000000000000000000000000,0x800000000000000010000000000000),
(0x1000000000000000001000000000000,0x800000000000000000000000000000),
(0x800000000000000000000000000000,0x400000000000000000001000000000),
(0x100000000000000000000000000002,0x80000000000000000000000000000),
(0x40000000000010000000000000000,0x20000000000000000000000000000),
(0x20000000000000001000000000000,0x10000000000000000000000000000),
(0x10000000000000000000100000000,0x8000000000000000000000000000),
(0x10000000000000000000000000000,0x8000000000000000000800000000),
(0x800000000010000000000000000,0x400000000000000000000000000),
(0x400000000000001000000000000,0x200000000000000000000000000),
(0x200000000000000000100000000,0x100000000000000000000000000),
(0x200000000000000000000000000,0x100000000000000000400000000),
(0x100000000000000000000010000,0x80000000000000000000000000),
(0x100000000000000000000000000,0x80000000000000000000040000),
(0x10000000010000000000000000,0x8000000000000000000000000),
(0x8000000000001000000000000,0x4000000000000000000000000),
(0x4000000000000000000000000,0x2000000000000000200000000),
(0x4000000000000000100000000,0x2000000000000000000000000),
(0x2000000000000000000010000,0x1000000000000000000000000),
(0x2000000000000000000000000,0x1000000000000000000020000),
(0x20000000000000000000000000100000000000000000000,0x10000000000000000000000000000000000000000000000),
(0x80000000100000000000000000000,0x40000000000000000000000000000),
(0x100010000000100000000,0x0),
(0x100000000000000000000100000000000000000000,0x80000000000000000000000000000000000000000),
(0x0,0x90000000000000008),
(0x0,0x50000000000000004),
(0x2000000000000000000000000000000000000000000000000000000000000000000100000000,0x1000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000001000000000000,0x400000000000000000000000000000000000000000000000000000000000),
(0x10000000100010000,0x0),
(0x80000000000000000000000000000010000,0x40000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000010000,0x4000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000,0x800000000000000000000000000400000),
(0x100000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000400000),
(0x20000000000000000000000000000000,0x10000000000000000000000000200000),
(0x2000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000200000),
(0x400000000000000000000000010000,0x200000000000000000000000000000),
(0x40000000000000000000000000000000000000010000,0x20000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000,0x400000000000000000000000000000000000080000),
(0x8000000000000000000000000000,0x4000000000000000000000080000),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000800000),
(0x2000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000000000000100000),
(0x2000000000000000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000000008000000000),
(0x20000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000100000),
(0x100000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000800000000),
(0x8000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000800000),
(0x100000000000000000000000000000000000000000010000,0x80000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000010000,0x1000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000100000),
(0x400000000000000000000000000000000000,0x200000000000000000800000000000000000),
(0x200000000000000000000001000000000000,0x100000000000000000000000000000000000),
(0x80000000000000000000000000000000000,0x40000000000000000000000000000800000),
(0x10000000000000100000000000000000000,0x8000000000000000000000000000000000),
(0x4000000000000000000001000000000000,0x2000000000000000000000000000000000),
(0x1000000000000000000000000000010000,0x800000000000000000000000000000000),
(0x20000000000000000000000000010000,0x10000000000000000000000000000000),
(0x400000000000000000000000000000,0x200000000000000000000000100000),
(0x0,0x900000000000000000008),
(0x8000000000000000000000000000000000000000000,0x4000000000000000000000800000000000000000000),
(0x0,0x500000000000000000004),
(0x100000000000000000000000000000000000000000,0x80000000000000000000400000000000000000000),
(0x0,0x300000000000000000002),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x80100000000000000000800),
(0x0,0x30000000000000002),
(0x8000000000000000000000010000,0x4000000000000000000000000000),
(0x800000000000000000000000000000000000010000,0x400000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000,0x4000000000000000000000002000000000000),
(0x0,0x400000000040000000000000004),
(0x40000000000000000000000000000000000000,0x10000000000000000000000004000000000000),
(0x0,0x10101010000),
(0x800100008000800100000000,0x0),
(0x400100004000400100000000,0x0),
(0x100100001000100100000000,0x0),
(0x8100000080008100000000,0x0),
(0x2100000020002100000000,0x0),
(0x88200000,0x40020000000000000000),
(0x20012000200100000000,0x0),
(0x2021000000000000,0x3000000000000000000),
(0x810080008100000000,0x0),
(0x410040004100000000,0x0),
(0x210020002100000000,0x0),
(0x110010001100000000,0x0),
(0x80018000800100000000,0x0),
(0x200100002000200100000000,0x0),
(0x6000600100000000,0x0),
(0x9000900100000000,0x0),
(0x408100000000,0x802000000000000),
(0x600100000000,0x804000000000000),
(0x50005100000000,0x0),
(0x1040104100000000,0x0),
(0xc000c100000000,0x0),
(0x2020202100000000,0x0),
(0x8020802100000000,0x0),
(0xa000a100000000,0x0),
(0x1840000,0x2010000000000000),
(0x8180000,0x108000000000),
(0x1100000010001100000000,0x0),
(0x8010801100000000,0x0),
(0x801100000000,0x500000000000000),
(0x4010401100000000,0x0),
(0x10c0000,0x40100000000),
(0x8000800180010000,0x0),
(0x40014000400100000000,0x0),
(0x40810000000000000000,0x802000000000000),
(0x2840000,0x28000000000000000000),
(0x1c000000000,0xa0000000000000000000),
(0x10011000100100000000,0x0),
(0x3001000000000000,0xa000000000000000000),
(0x60080000,0x80400000000000000000),
(0x4080408100000000,0x0),
(0x3000300100000000,0x0),
(0x300100000000,0xa00000000000000),
(0x8820000000000000,0x40020000),
(0x24200000,0x110000000000000),
(0x24020000,0x8100),
(0x602,0x1010000),
(0x90040000,0x44000000000000000000),
(0xc4000000000,0x40040000000000000000),
(0x81800000000,0x10800000),
(0x421000000000,0x102000000000000000000000),
(0x1000000000000,0xa000a00000000000000),
(0x100000000,0x4000000000000000000000802800000000000),
(0x202100000000,0x300000000000000),
(0x900100000000,0x408000000000000),
(0x850000000000000,0x20040000),
(0x820400000000,0x204000000000000000000000),
(0x6001000000000000,0x80400000000),
(0x4081000000000000,0x80200000000),
(0x20000000000,0x1800080200000000),
(0x818,0x1080000000000000),
(0x4018,0x1400000000000000),
(0x60080000,0x804000000000),
(0x818,0x108000000000),
(0x4011000000000000,0x40400000000),
(0x428000000000,0x1800000000000000),
(0x850,0x200400000000),
(0x818,0x10800000),
(0x1140,0x2200000),
(0x3001000000000000,0xa000000),
(0x8820000000000000,0x4002),
(0x40810000,0x802000000000000),
(0x284,0x28000000),
(0x4018,0x14000000),
(0x4210,0x10200000),
(0x8820000000000000,0x400200000000),
(0x90800000000,0x2010000),
(0x200a,0x8080000000000000),
(0x881000000000,0x20800000000000000000),
(0x80110000,0x5000000000000000000),
(0x100000000,0x4000000000000000000000802080000000000),
(0x80110000,0x500000000000000),
(0x410800000000,0x84000000),
(0x2021000000000000,0x3000000),
(0x9400000,0xa0040000000000000000),
(0xa10000000000000000,0x902000000000000),
(0x9004000000000000,0x44020000),
(0x1c00000,0xa80000000000),
(0x408100000000,0xa400000000000000),
(0x2000700100000000,0x400000000000000),
(0x600100000000,0x444000000000000),
(0x2000702100000000,0x0),
(0x104100000000,0x220000000000000),
(0x8000901100000000,0x20000000000000),
(0x4a0,0x101000000000),
(0x7000200100000000,0x80000000000),
(0x206000000000000,0x80100000000),
(0x9040100100000000,0x800000000),
(0x680,0x800900000000),
(0x442,0xc1000000),
(0x7000200100000000,0x40000000000),
(0x1000100010000,0x80000000000000000000000005),
(0x400050c,0x1000000000000),
(0x2001000040000000,0x40000000a000000),
(0x4180,0x8022000000000000),
(0x51000000000000,0x40000000000000054),
(0xe00000000,0x1000000000000000e),
(0xe0000,0x1000000000000000e),
(0x80040000002000000000,0x40000000440100000000),
(0x2001400100000000,0xb0000000000),
(0x40014001000000000000,0x200000000000000004002),
(0x2000000000002060000,0x4010000000000000002),
(0x21000000210000,0x2000000000000000220),
(0x20210000,0x2000000000000002220),
(0x10000000008dc,0x0),
(0x1000100030000,0x200000000000002000000000000000000000002),
(0x210021000000000000,0x200000000000000000022),
(0x19000100100000000,0x8000000000200000000),
(0x60004000000,0x80028010000),
(0x8001001100000000,0x440200000000),
(0x1001000080410000,0xa000000),
(0x1000000010000,0x840000000a020000),
(0x1000006c0,0x8000800000000),
(0x10000000100000000,0x10000000000000100000000000000000000000005),
(0x6001000000000000,0x400000000000060040004),
(0x2000602100000000,0x2000000000000),
(0x2020100000003000,0x200024000000000),
(0x4011000000000000,0x400000000000040040014),
(0x802100000212,0x2100000000000000),
(0x3001000004a0,0x110000000000000),
(0x8214820100000000,0x40000000000),
(0xa5000000810084,0x0),
(0x8108858,0x0),
(0x9040000100000680,0x800000000),
(0x4001a011000000000000,0x802000000000000),
(0x900100000442,0x4800000000000000),
(0x9001000006c0,0x8000000000000),
(0x1000300100000940,0x200000000000000),
(0xa02100000212,0x100000000000000),
(0x0,0x410000004100000),
(0x41080000,0x8400000000000000),
(0x12001000000000000,0x8000802000000004800),
(0x418004c0,0xa000000000000000),
(0x190010c2000000000,0x40020000000000000000),
(0x2020300100000828,0x200000000000000),
(0x700100000286,0x800000000000000),
(0x200600100000286,0x800000000000000),
(0x2000900124020000,0x4800000000000000),
(0x2020900100002428,0x0),
(0x421000000052,0x1210000),
(0x80000000820082108000000,0x10001),
(0x392100000900,0x200000000000000),
(0x100000011402028,0xa00000000000000),
(0x3001000000000008,0x2000200000000001201),
(0x2000320122000000,0x800000000000200),
(0x80011040818,0x40100000000),
(0x1000110111040000,0x200080000000000),
(0x2000880008002000,0x8007000000),
(0xc4080240000,0x40020000000000000000),
(0x202400102060000,0x200000000000000400000000010000),
(0x20609080000,0x1000000000000000e),
(0x2002300100000212,0x820000000000000),
(0x8810060000000682,0x200000000000),
(0x1840010000081a,0x4000000000000000000000000080000000000),
(0x200020010c000000,0x10000000000000005200000000010000),
(0x2001500100001140,0xa0000000000),
(0x108000c010c48,0x2000000),
(0x80008c210c000000,0x1000000000000000000000000000000000000000010000),
(0x2001000c20090000,0x8000000010000000000000000000000100000000),
(0x40030010e000e00,0x0),
(0x60088100682,0x200000000000),
(0x21a0002300100000000,0x500000000000000),
(0x401100000c400000,0x40000000000000054),
(0x800090804000606,0x4000000000000000000000001000000000000),
(0x20000000e0006000800,0x10000000000010003),
(0x10000080109cc,0x2800000004000000),
(0x2000400100001184,0x8400000000000000),
(0x2021438000000000,0x2000000000000400200a2),
(0x100018e008e000900,0x800000000000400),
(0x42006400640002c50000,0x80000000000004000000),
(0xc200db0099000000,0x4100),
(0x30010c0024010808,0x102000000),
(0x9900db00c2000000,0x4100),
(0x1000821092806c2,0x800000004000000),
(0x6201260024020018,0x200000000000000000000001020000102000203),
(0x0,0x300000000000000020000),
(0x10001,0x0),
(0x100000000,0x802080000000000),
(0x100000000,0x802800000000000),
(0x100210000,0x20000000000000000000000000000000),
(0x4080000000000000,0x80200000000),
(0x6000000000000000,0x80400000000),
(0x4010000000000000,0x40400000000),
(0x100600000000,0x4800000000000000),
(0x20000,0x10000000000000000000000000000080008),
(0x20002,0x800000000000000000000000000000100000),
(0x20000,0x100000000000000000000000000000000000010001),
(0x20000,0x8000000000000000000000000000000000000800080),
(0x20000,0x400000000000000000000000000000000000000040004),
(0x20000,0x20000000000000000000000000000000000000000400040),
(0x20002,0x1000000000000000000000000000000000000000000080000),
(0x20000,0x1000000000000000000000000000000000000000000080008),
(0x20002,0x400000000000000000000000000000000000000000000000020000000000000000),
(0x400000000000000000000000000000000010000,0x100000000000000000000000002000000000000),
(0x400000000000000000000000000000000000000,0x100000000000000000000000002000000020000),
(0x4000000000000000000000000000000000000000000000000000000000000010000,0x1000000000000000000000000000000000000000000000000000002000000000000),
(0x4000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000020002000000000000),
(0x10000000000000000000000002000200000000,0x4000000000000000000000000000000000000),
(0x800000000,0x1000000000000000000000000c000400000000),
(0x4000c00000000,0x10000000000000000000000008000000000000),
(0x800000000000000000000000000000000010000000000010000,0x200000000000000000000000000000000000000000000000000),
(0x20002,0x1000000000000000000000000000000000020000000000000000),
(0x100010000000000000000,0x4000000000000000000000000000000000000000000000000000004),
(0x10000000000000002,0x4000000000000000000000000000000000000000000000000000004),
(0x100010000000000000000,0x8000000000000000000000000000000000000000000000000000000000000000002),
(0x100010000000000000000,0x400000000000000000000000000000000000000000000000000000000000000000004),
(0x10000000000000002,0x400000000000000000000000000000000000000000000000000000000000000000004),
(0x200000000000000000000000000000000000000000000000000001000100000000,0x20000000000000000000000000000000000000000000000010000000000010000),
(0x2,0x800000400000000000000000000),
(0x10000000000000000000000000000200000000,0x4000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000010000,0x200000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000010000000000000000),
(0x0,0x500050000000000),
(0x0,0xa000a00000000000000),
(0x800000000,0x1000000000000000000000000c000000000000),
(0xc00000000,0x10000000000000000000000008000000000000),
(0x1000100010000,0x5),
(0x200000000000000000000000000000000000000000000000000001000100000000,0x20000000000000000000000000000000000000000000000010000000000000000),
(0x10000008100000000,0x4000000000000040000000000000000000000000000800000),
(0x100000001,0x0),
(0x100000000000000000000000000000000000000000000000000000000000010080008100000000,0x40000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x2001400000000000,0xb0000000000),
(0x8000001100000000,0x440200000000),
(0x1001000080400000,0xa000000),
(0x1000000000000,0x840000000a020000),
(0x10000000100000000,0x10000000000000100000000000000000000000006),
(0x4001a010000000000000,0x802000000000000),
(0x90c00000000,0x3000200000000),
(0x12000000000000000,0x8000802000000004800),
(0xc001100000000000,0x8090200000000),
(0x3001000000000008,0x2000200000000001200),
(0x8000001100000006,0x4000000000000000000000000440000000000),
(0x440000100000c42,0x80000000000),
(0x200020400000606,0x1000000000000),
(0x10000044304020000,0x80000000000000000000000000000000000000000000000),
(0x10000021302020000,0x20000000000000000000000000000000000000000000),
(0x1840010000081a,0x80000000000),
(0x10082000184,0x204004000000),
(0x2000500100001140,0xa0000000000),
(0x10000020306020000,0x20000000000000000000000000000000000400000000),
(0x1000000000000,0x300),
(0x240034010000,0x42000000000000002200),
(0x3801280000000000,0x2000000000008002200),
(0x1401100000000,0x8000000000000000000000000000000000154004),
(0x800090804000606,0x1000000000000),
(0x8821000100000980,0x80200000002),
(0x800080000000606,0x4000000000000000000000001040100000000),
(0x100018e008e000900,0x400),
(0x2010200020000d4,0x0),
(0x10000000002111286,0x8000000000008000800),
(0x80008500000,0x200400000000),
(0x2500250080110400,0x8000000000001000800),
(0x10000000090110000,0x4000000000000008400),
(0x206,0x801000000000000),
(0x1104,0x4100000),
(0x10000000080111004,0x4000000000044000400),
(0x10000000080110008,0x44000000000004000400),
(0x8011100c,0x4000000000004000411),
(0x100100000000b0410000,0x0),
(0x40010000000060110000,0x1000000000000000000),
(0x8800000088300000,0x100000000000000),
(0x100000000c2110200,0x4000000000000000400),
(0x10010000000030410000,0x2040),
(0x6,0x4000000000000000000000000080100000000),
(0x100000000c0010000,0x4000000000000000410),
(0x40004180,0x88020000),
(0x810000000040a10000,0x400000000000000000),
(0x100100000000f0810000,0x4000000000000000000),
(0x10e,0x1000000000800)
]
private def sega1_3 : List (Nat × Nat) := [
(0x10001000020410004,0x20004200000000002040),
(0x20017001000000000000,0x4000000000000000000),
(0x4001000060010000,0x40000000000000000000800000000000000),
(0x8204,0x204000000000),
(0x400000006800000,0x1800000000000000),
(0x10000000100000000,0x4000000000000040000000000000000000000000000800000),
(0x40006800000,0x280000000000),
(0x200000003002,0x88000000000),
(0x1000000000000000000000000000000000000000000000000000040000010440044100000000,0x0),
(0x4000400100000286,0x800080000000000),
(0x19005000000001104,0x4000400000000000400),
(0x10011001000000000000,0x2000000000000000000000000000000000),
(0x10011001000000000000,0x80000000000000000001800),
(0x1000104000c010206,0x800000000000000000000000000000000),
(0x11c011000000000000,0x4000000000000000000),
(0x8011000080010000,0x200000000000000000000000000000),
(0x411051000000000000,0x1010),
(0x40014111000041000000,0x4000000000000000000),
(0x800000000000008818080888000000,0x200000000000000000000000000000),
(0x4001c011000000000286,0x1800000000000000),
(0x801000008a100000,0x1000000000000000),
(0x8021000000010000,0x1020000),
(0x100010000,0x4000000000000040000000000000000000000000000000000),
(0x9001000000010000,0x880000),
(0x9004000000000004,0x4400),
(0x4810001040004010000,0x40000000000000000000000000000000000),
(0x4008000000006108,0x200000000000000),
(0x8800000000000000,0x4000000000000000000000102400000000000),
(0x30010000000100000000,0x9000000000),
(0x8000818000000000000,0x10800000000000000000),
(0x10018011300100000000,0x800000000000000000),
(0x850080000000184,0x220000000000),
(0x200000006008,0x24400000000),
(0x400000004280,0x180000000000),
(0x8286,0x2040000000000000),
(0x810080800000000,0x200200400000000),
(0x850080000000000,0x200400000000),
(0x4000000002004204,0x2800000000400000),
(0x8800418001800312,0x20000),
(0xb105000000000000,0x8000000000000001801),
(0x1040000110c,0x40000000000),
(0x801001010000010c,0x400040400000400),
(0x801100010000010c,0x400040000000400),
(0x10000004108,0x840000000000),
(0x100010000,0x80),
(0x811081108000000,0x801),
(0x8800418002808300,0x30000),
(0x600100001002,0x8000000080000004801),
(0x1104,0x41000000000),
(0xc0000818c01001100000000,0x10040800000000),
(0x6108,0x8240000000000000),
(0x80000810cc100010c000002,0x100008000000000000000),
(0x1000000000003002,0x880000000000000),
(0x4000400100000000,0x4000000000000040000000000000000000000000000800000),
(0x8000800080000000,0x800000000000000080),
(0x40010000601100000000,0x800000000000000000),
(0x400002800204,0x280000400000),
(0x3002,0x88000000000),
(0x10001000100000000,0x80000000000000000000000000000000000),
(0x13001000000000000,0x48000000000000002800),
(0x18021000000000000,0x40020000000000000000),
(0x3000100400003006,0x4000000000000000000000000000000000000),
(0x9000410100004108,0x40000000000),
(0xc000c001102,0x40000200c000),
(0x800000000005c00000,0x80000000000000008040),
(0x80019221820000000000,0x0),
(0x400000006008,0x804000000000),
(0x810081000000010000,0x40000000000000000000000000000000000),
(0x820400000000010c,0x404100000000),
(0x1b011000000003002,0x4000800000000000000),
(0x110011000000010000,0x200000000000000000000000000000),
(0x10481040004010000,0x4000000000000040000000000000000000000000000000000),
(0x3002,0x880000000000000),
(0x4000000,0x110000002400000),
(0x830c,0x404100000000),
(0x4000430000004300,0x20000000000000),
(0x8000920000001602,0x20000800000041002000),
(0x800000009400000,0x2200000000000000),
(0x4000000000004280,0x1800000000000000),
(0x19001000000000000,0x4080000000000000000),
(0x18021000060010180,0x8000000000008020800),
(0x10011000000010000,0x4000000000000000410),
(0x1001000010410000,0x800000000a000000),
(0xc0110010c0010010000,0x40),
(0x1000000010006,0x800000008000880),
(0x1080108,0x8400000000000000),
(0xc000d080000,0x10000000000000801),
(0x8001000000000184,0x8000410000000000801),
(0x4480000005800000,0xa000000000040000),
(0x2422000024000000,0x40000000),
(0x100010000,0x10000000000000000000000000000000),
(0x8810000008000000,0x20800000),
(0x400100001286,0x800080000000000),
(0x100410000,0x40),
(0x8000803100001104,0x2000000000000000),
(0x186,0x40000000000000000000000000c1000000000),
(0x108410c,0x8000000),
(0x10000d0111104,0x400000000000000),
(0x1000090114108,0x400000000000000),
(0x200a,0x808000000000),
(0x100009011200a,0x80000000000000),
(0x1000030010000,0x90000000000000),
(0x401042180000,0x100000000),
(0x800000000000000000000000000080010000c2110200,0x40),
(0x10c010c0000010402,0xc000000000000000),
(0x10011000000110000,0x1000000000000000000000000000000),
(0x104000001142,0x100000000),
(0x100010000,0x40),
(0x11000040518024,0x0),
(0x4001000060110184,0x0),
(0x10000004108,0x804000000000),
(0x1000090610000,0x4800000000000000),
(0x410000305104a4,0x4000000000000000),
(0x40086108,0x2000000),
(0x1000040813006,0x800000000000000),
(0x4000000000006008,0x8040000000000000),
(0x8000000000000004,0x4400000000004400),
(0x4001000070910000,0x0),
(0x10841080008410000,0x1000000000000000000000000000000000),
(0x40010c0048114184,0x402000000),
(0x4280,0x1800000000000000),
(0x1000080510184,0x2000000000000000),
(0xb0410000,0x8000000000000001801),
(0x10e,0x800),
(0x42004200,0x102000000000),
(0x82000000c200000,0x4000000040020000),
(0x4000000000004210,0x2100000000000000),
(0x18041c00000,0x800000000000),
(0x10000000000000000,0x8000802000000004880),
(0x4000000062806000,0x800000000000000),
(0x1f081000006800000,0x8000000000000000880),
(0x800000009008d200000,0x120),
(0x200000006040604,0x4000000000000000),
(0x90040000,0x4400000000000000),
(0x2800000000046840000,0x0),
(0x200000046044604,0x0),
(0x2040204,0x2800000000000000),
(0x6800000,0x1808000000000000),
(0x17001000002840000,0x8000000000000000000),
(0x2028,0x24000000000),
(0x8000800ad202602,0x100),
(0x8400d500000,0x0),
(0x800000088100000,0x500000000000000),
(0x4200000046100600,0x100000000000000),
(0x28200000ca106600,0x100000000000100),
(0x82100000,0x21000000000000000000),
(0x90809000000,0x100000000000000010900),
(0x24002400,0x810000000000),
(0x24002400,0x11000000000),
(0x801100000000,0x2080000000000000),
(0x1408100003006,0x800000000000000),
(0x80040810f003606,0x4000000000000040000000000000000000000000000820901),
(0x8000000100003002,0x40000b0000000000),
(0x2000000000002402,0x8100000000000000),
(0x8000000000088100000,0x5000000000000000000),
(0x418001000000200a,0x840000000000),
(0x10801080009008696,0x800000000000000002000000000000000),
(0x20012001094809000000,0x412900),
(0x8000000092009200,0x800000000000000),
(0x800408109000480,0xa000000000000000),
(0x18011000000000000,0x5000000000000000000),
(0x818011058005800000,0x0),
(0x18011000000000202,0x1002100000000008100),
(0x1800000000041c00000,0x80000000000000000000),
(0x80180010c000c000400,0x1000100000000000000),
(0x2000000024082408,0x8000000000000000),
(0x8000820000000280,0x1800000000000040),
(0x800000008210,0x210000000000),
(0x800000009080000,0x8400000000000000),
(0x16001000000000280,0x8000800000000002800),
(0x8200000000008696,0x800000000000000),
(0x2000090029408204,0x900),
(0x2402,0x810000000000),
(0x6000418101800000,0x880040000000),
(0x8000000000009004,0x4400000000000000),
(0x4002420,0x2400000),
(0x880000000c409024,0x4000000000000000),
(0x10001008100000000,0x8000000000000000000000000000000000000000000000000),
(0x4002402,0x80800000),
(0x8800b00188000480,0x100000000000110),
(0x10000628100000280,0x80000000000000008000),
(0x1001a00101c024002400,0x4000000000000000),
(0x1001b041000000000000,0x0),
(0x8000f080602,0x100000000),
(0x9001090109080680,0x0),
(0x8800240000002602,0x100400200000100),
(0x190011d001d000400,0x800),
(0x2402,0x8100000000000000),
(0x2000000000006008,0x8400000000000000),
(0x8800b00188000682,0x100010000000100),
(0x908000109000000,0x10901),
(0x8818a00108080202,0x100010000000000),
(0x90009000000,0x20000000000000002900),
(0x9080d000680,0x80010000),
(0x2800280108000000,0x2801),
(0x10041800000,0x800200000000),
(0x1000000000001042,0xc000000000000000),
(0x18011000000000000,0x1000000000000008110),
(0x1800000000041840000,0x8000000000000000000),
(0x2420,0x110000000000000),
(0x1140000001000000,0x2200000),
(0x18231820000000212,0x1000100000000000100),
(0x4180010000000000,0x800200000000),
(0xc011000000110000,0x20000),
(0x10081000000010000,0x8000000000000000880),
(0x8001000000110000,0x44020000),
(0x1000040012006,0x800000000000880),
(0x8001080088110686,0x400000000000000800000104000000),
(0x80000000000000000000000410041002002,0x80000000880),
(0x10001000100000000,0x20000000000000200000000000000000000000100000),
(0x1000100010000,0x20000000000000200000000000000000000000000000),
(0x10001000100000000,0x400000000000000000000000000000),
(0x10101010001012002,0x800000000000880),
(0x10001090009010000,0x800000000000000000000000000000000),
(0x2422,0x1100000),
(0x410241024,0x1000000000),
(0x1000000212612,0x100000001000000),
(0x1001000090616008,0x800000000000000),
(0xc00000000000c600000,0x60),
(0x1000000018616,0x100000001000000),
(0x616,0x1200000),
(0x800000088202612,0x100000000000000),
(0x1400100000286,0x800080000000800),
(0x100010218,0x0),
(0x2420,0x11000000000),
(0x801100002422,0x100000000000000),
(0x802100002612,0x100000000000000),
(0x882008000000,0x40020000),
(0x10001002100000000,0x1000000000000010000000000000000000000000200000),
(0x2080a10000200a,0x0),
(0x8210,0x210000000000),
(0x10041c0200a,0x800000000000),
(0x1004181240a,0x800000000000),
(0x1000080112422,0x100000000000000),
(0x2008202a,0x1000000),
(0x10001000000010000,0xc0000000000000000000000008000000000),
(0x810000018001c10000,0x40000000400000000000),
(0x4800480,0x101000000000),
(0x81000040a11042,0x0),
(0x810000000040e10000,0x0),
(0x10001000040e10000,0x8000000000000000000000000000000000000000000000000),
(0x20002402,0x81000000),
(0x12041000020410000,0x2040),
(0x1001000030418286,0x0),
(0x8692,0x19000000),
(0x100000000000e,0x900),
(0x800090006000606,0x1000100000000),
(0x480000006e0,0x0),
(0x400400026e0,0x8008000001200000800),
(0x8002d0004002606,0x1000101000000),
(0x900090800008686,0x4000000000000000000000001000000000000),
(0x2004a0,0x11100000),
(0x9000800000e,0x4000000000000000000000001000100000900),
(0x40006008,0x80400000),
(0x10000000040810000,0x8000000000000004880),
(0x100000000a0210000,0x1000000000000000120),
(0x10000000020010006,0x18000000000008002800),
(0x8,0x800),
(0x1001104000000000000,0x48000000000000000000),
(0x40010000000060810000,0x8000000000000000000),
(0x410009080d0000000c28,0x2000200000000),
(0x8210,0x21000000),
(0x2000200a,0x88800000),
(0x1104000001000000,0x48000000),
(0x101410041810000,0xc0000000000000000000000000000000101),
(0x9001000000012402,0xb000000),
(0x9001000000012606,0x48000000),
(0x1000040010206,0x802000008000000),
(0x402000000002602,0x800000000000000),
(0x4398410000000000,0x200100000000),
(0x82000000c28,0x100000000),
(0x9001000000010000,0x44000000),
(0x0,0x10000000000000000000000008040100000000),
(0x400040000002628,0x800004400000000),
(0x1140010000000000,0x22000000000),
(0xa00000000001e,0x400000000000000),
(0xa00000000200e,0x800000000000000),
(0x4281000000214210,0x1000000000000000),
(0x100090000000818,0x4800040100000000),
(0x800000000008820,0x4002000000000000),
(0x800000000000818,0x1400000000000000),
(0x1001000010418204,0x80000000a000000),
(0xb041000010010000,0x0),
(0x8000818,0x14000000),
(0x1443000010010402,0x0),
(0x4108000040000000,0x84000000),
(0x200000000061a,0x1800000000000000),
(0x800000000008810,0x500000000000000),
(0x821090000018e14,0x100000108000000),
(0x6001010043818204,0x8000000),
(0x100000081040e,0xc800000000000000),
(0x8021000000010616,0x21000000),
(0x8008810,0x21000000),
(0x82008214,0x4000000),
(0x8021000000010000,0x40020000),
(0x80008000000,0x400240020000),
(0x20200b0009008214,0x400202000000),
(0x6000420000006210,0x400000000),
(0x21f0014f8098200e10,0x1000000100a00000120),
(0x8000090089048204,0x800200000),
(0x9000810091800600,0x800000100),
(0x20200b0009048214,0x400200020100),
(0x2420060000008214,0x400200000000),
(0x80088200000,0x400200000000),
(0x9901890080010000,0x8008100),
(0x2402,0x81000000),
(0x1801000000010c00,0x8008000008000000),
(0x81000000410600,0x9008000000000000),
(0x10109000c010e22,0x40000101),
(0x9004,0x44000000),
(0x2800000000202c,0x800000000000000),
(0x80009800980000000000,0x40000000000000000000),
(0x1000000012616,0x100000001000000),
(0x4001410041010218,0x8000),
(0x3000000070082008,0x20),
(0x10411840818,0x0),
(0x8020000100000000,0x400200000000),
(0x10400000100010400000000,0x10000000000000000000000000000000000000),
(0x10000000100010400000004,0x10000000000000000100000000000000010000),
(0x1104000008000818,0x4010000),
(0x1000100010208,0x0),
(0x200a,0x80800000),
(0x1002000000003006,0x800000000000000),
(0x8000903100000000,0x0),
(0x41001001d1000600,0x1000040004810000),
(0x8000c000212,0x10040400000),
(0x4000c80100008a10,0x100008000000000),
(0x8000d90159000000,0x8101),
(0xc280d90109000818,0x4008101),
(0x9020800100000000,0x1000000000),
(0x1022890109000e16,0x900000000000100),
(0x802100000612,0x100010000000100),
(0x10000010181018101000000,0x0),
(0x119800300108100000,0x80000200000000),
(0x10000418101000204,0xa80000000000),
(0x20020000240a,0x800000000000),
(0x1002000000003006,0x10000000000000),
(0x800000000000c20,0x1010000000000000),
(0x2406,0x4000000000000000000000000089000000000),
(0x202000000000606,0x4000000000000000),
(0x800000000000c20,0x5000000000000000),
(0x421840100000,0x10000),
(0x8000c6e,0x40010000),
(0x438101000204,0x408a80000000000),
(0x3000800100008216,0x100080000000000),
(0x6000418101000206,0x800880000000000),
(0x100002080208100000000,0x2080),
(0x2000000002402,0x14000000000000),
(0x280000202c,0x80000000000),
(0x0,0x4000000000000000000008002080000000000),
(0x902408109000402,0xa000000000000000),
(0x800000008204,0x280000000000),
(0x408100000818,0x1020000000000000),
(0x902600109000c02,0x8000180000010000),
(0x18401800000,0xa80200000000),
(0x3002000000000000,0x88000000000),
(0x80e,0x100),
(0xe0000000f0c,0x1000000000000),
(0x218,0xa000),
(0x8001820080110000,0x400000000000000000000009000000),
(0x1000000112422,0x100000001000000),
(0x100000021061a,0x100000001000000),
(0x8000d0080110d00,0x0),
(0x10d0000010f06,0x400208000010),
(0x90001010f00,0x800900000000),
(0x80088010c08,0x400300000000),
(0x4000601106001704,0x800000000000000),
(0x300090150400040a,0x20000004000000000000000000000000000000360010),
(0x1040000010e,0x40000000000000000000000000c0000000010),
(0xd0010000081a,0x500080000000000),
(0x700100000206,0x800080000000000),
(0x144010f000f06,0x4000000000000000000000000090000020000),
(0x80000000908,0x20100000000),
(0x4000e000e0030010000,0x0),
(0x8011000c,0x4000000000004000411),
(0x1000000003001000e,0x400000000000f000401),
(0x42000210,0x21000400),
(0x100004011010c,0x500000004000400),
(0x9010c200001091c,0x200000004000400),
(0x5101000010015108,0x200000000000000),
(0x1100100000000011e,0x24000e00000000001400),
(0xc2100210,0x400),
(0x40110000,0x4000000000000004411),
(0xa010e003001010e,0xc000411),
(0x3001000e,0x400000000000f000401),
(0x1000000003101010c,0x400000000000e001400),
(0x411040004010000,0x411),
(0x1000040110000,0x1400000000000000),
(0x1001000010010000,0x4000000000000001401),
(0x60006000,0x4400000000),
(0x1001000010010900,0x20000000a000000),
(0x1000030010908,0x20000000a000000),
(0x5001000091410108,0x2000000000400),
(0x428106009141030c,0x1000000004000411),
(0x4001000060110104,0x800000000000000),
(0x4001000060010206,0x800000000000000),
(0x281040106000208,0x1800000000001401),
(0xc010c000908,0xa00020000000000),
(0x1000000a100a100000,0xa00000000000000),
(0x100000001104,0x201000000000)
]
private def sega1_4 : List (Nat × Nat) := [
(0x88100800200a,0x10800000),
(0x480110680010c,0x1800000000000000),
(0x6000080100000908,0x160000000000),
(0x80000000908,0x840000000000),
(0x28088100a000284,0x20000000),
(0x881008000000,0x20800000),
(0x34c19a002e00281a,0x800400),
(0x202000000000216,0x2000000000000000),
(0x1000100200001002,0x4000000000000000000000000000000000000),
(0xc400c40104000000,0x1),
(0x80000000000000000000600000006000104,0x3010000000000000),
(0xc4104010c000000,0x800000000000000000000000000000001),
(0x194066010e000304,0x400000000040450),
(0x200060010c000000,0x10000000000000001200000000010000),
(0xe0000000e000000,0x10000000000000401),
(0x40000010c,0x840000000000),
(0x600800004208,0x1c0000000000),
(0x1c0060890c00990e,0x4200000000004400),
(0xb0e,0x0),
(0x421002000000,0x14000000),
(0x206000002000000,0x48000000),
(0x6000000000006,0x48000000),
(0x8000800080000000,0x40000000000000004000),
(0x8600b70030000100,0x40000000000004004200),
(0x81088500000,0x800000000),
(0x2004600460000000000,0x10000000000000000000),
(0xc600f600b0211000,0x201),
(0xc680f600a8210808,0x6000201),
(0xe0000000d0e,0x1000100000201),
(0xc0200000c0e,0x508000000200),
(0x800000000000908,0x8400000000000000),
(0x11001100010010000,0x2000000000000000200),
(0x40a,0xc08000000200),
(0x4181000040010104,0x800000008000000),
(0x1000080010000d08,0x408300000200),
(0xc0000000d0c,0x408300000200),
(0x4281120260010104,0x800008008000000),
(0x1000000011106,0x140000000c000000),
(0x2010e0000000d0e,0x400108000201),
(0x4001880008010908,0x14000000),
(0x110010c0010010000,0x42000000400000000200),
(0x82088010c0a,0x400100000200),
(0x1000090010000,0x4400000000000000),
(0x2010e0000000d0e,0x400100000201),
(0x80002000a100a1000010000,0x0),
(0xd00100003001010c,0x4000000),
(0x500100003001010e,0x80000000e000000),
(0x2004600460090040000,0x0),
(0x2014e0000000d0e,0x10c000201),
(0x801300108000d00,0x2000a0004010000),
(0x60000,0x4000000000000000000000000480000000000),
(0x710110001900,0x2000a0080000004),
(0x500100001940,0x2000a0000000000),
(0x40010008400960000,0x4000000000000000000000000000000000092),
(0x8020200180040000,0x10000000000000004240000000000000),
(0x8020000100000000,0x70000000000),
(0x1000300101000900,0x200040008000000),
(0x40000000000000c210000042000200,0x2),
(0xc000c00,0x5000000000000000),
(0xc000c00,0x40004006),
(0x1000100000000,0x4000000000081000000000000480000000006),
(0xc021402100020000,0x4000000000000000000000000010000000002),
(0x4282401000c0c00,0x10000000000000004300000000000004),
(0x5294401010e0100,0x40000000000000000000000000a0000000000),
(0x25c00d400c00,0x80000004),
(0x206000100060000,0x10006),
(0xc210000000000210,0x2),
(0x8010000008100000,0x2004000020000000),
(0x80000000009080000,0x2010000000000000000),
(0x40000000000000801024000c000400,0x2004000000000014),
(0x1400109000900,0x40000000000000000000000020a0004000002),
(0x800,0x2004000000002004),
(0x2044001030e0d00,0x4000000000000000000001000080004000002),
(0xc000c00,0x2004006),
(0x201020109080000,0x800000000000008000000000000000000004000c),
(0xc000c00,0x4004000000000000),
(0x2002200a00000000,0x4000000000000000000000004000000000000),
(0x8200420008004f00,0x4000004000008),
(0x201420109000f00,0x4000000000000000000001002080004000002),
(0x602000000000000,0x100000000000006010002),
(0x1000300109000900,0x200000000000000),
(0xe0000010c0000,0x200000040000000),
(0x8024000000040000,0x40020000),
(0x4028502040000,0x4000000000000040000000000000000000000000000000004),
(0x9000900,0x2200000000000000),
(0x8000000000000000,0x1200000000004002),
(0x8800000009000900,0x200000000004002),
(0x80000000d080c00,0x8000000000000000),
(0x1a000a00109c40000,0x0),
(0x4000000000000000,0x40c0400000000),
(0x90400001200a0000,0x88000000000),
(0x40000002400240000000400,0x8000000000000000000080),
(0x40000,0x4400000044000000),
(0x2000400108080c00,0x200088000000000),
(0x8008820,0x40400000),
(0x60000100e0000,0x200000000000000),
(0x0,0x4002000000004002),
(0x428002000000,0x18000000),
(0x1040000110c0000,0x200000000000000),
(0x10041000100000000,0x1000000000000000000000000000000000),
(0x2000400100000c20,0x200088000000000),
(0x20012060000,0xc8001000000),
(0x800000000000000000000050201930e0900,0x4000000000000000000000200080000000002),
(0x2000240000000c00,0x4080400000004),
(0x1080000000049080000,0x10000000000000000000),
(0x20000000006020000,0x1010000000000000000),
(0x10c0004000000000000,0x8400000000000000),
(0x240088000c000c00,0x100004c),
(0x100002000200100000000,0x400000000000000040004),
(0x80008080000,0x160001000000),
(0xe30058a11090c0000,0x1000000010000040000000000),
(0xc21000000210,0x2),
(0x10001000100000000,0x400000000000004000000000000000000000080008),
(0xc00000000002e0000,0x22),
(0x8a1000000a10,0x40000000a),
(0x10001000100000000,0x2000000000000000000000002),
(0x40018a1108000200,0x240400080002),
(0x80013001803100000000,0x40000000000000000),
(0x882000000800,0x4002),
(0x4000000000000008100a0002020800,0x12000000000),
(0x88008c0000000e00,0x500200000000008),
(0x800882000000000,0x4002000000000000),
(0x2100000000,0x700010000000000),
(0x9030800100000000,0x0),
(0x40200000400040200000000,0x4000000000000000000000000000000000000),
(0x2002021022e0000,0x800024008000000),
(0xc00000000000c6000000c00,0x20),
(0x400000000000000200002102064200,0xd00000000000000),
(0x8c00882000000c00,0x200000000000008),
(0x100820003004300,0x8002000004000002),
(0x808000000000908010c0000,0x2000000000040000000000),
(0x400000000000000000000002060200,0x4000000000000000000000000052000000002),
(0x260000002e0000,0x8200000008000000),
(0x1040000010c0000,0x8200000008000000),
(0x808000024200918010c0000,0x100000000040000000000),
(0x80000000000000000000300000002064100,0x2800000000010000),
(0x2200600100060000,0x800000000010006),
(0x114001000000,0xc8000000),
(0x803106020000,0x300010001000000),
(0x60000,0x4000000000000000000000000442000000000),
(0x800890000008900,0x400000000000000),
(0x10001000100000000,0x80000000000000800000000000000000000000000400000),
(0x100000f00,0x40800000000000408100000000000000000000000f),
(0x4802400000000,0x700000000000000),
(0x6000600000000,0x100000000000000000006),
(0x100010000000000000000,0x2000200000000000000a2),
(0x8080000000009280000,0x2000000000000000000),
(0x6000600000000,0x10000000000000006),
(0x119427c696010c0000,0x40000000004020082),
(0x100012061820400000000,0x40000000000000064),
(0x10000b037200200040000,0x22020000),
(0xa03000000c080c00,0x1200000000060000),
(0x201a0000000a0000,0x40000),
(0x1202703060d084d00,0x700080000040002),
(0x6000600000000,0x10000000000000000000000000040100000000),
(0x20402040000,0x290000020000),
(0x100010021000000000000,0x80000000000000000000000000000000),
(0x40002021430043000000,0x0),
(0x60000000600,0x90000),
(0x0,0x80108010000),
(0x9000900,0x201000000000000),
(0x100003007028600000000,0x40000000000000120000c6),
(0x13001428000000000,0x8040000000000000000),
(0x801801100000d400c00,0x40000000000000004),
(0x801a031068609400900,0x40000000000000004),
(0x1b03502060d009c00,0x40002080040040006),
(0xb004100400003000,0x10000000000),
(0x1b03100000d400c00,0x4000208800000000c),
(0x400100006011000000000000,0x400000000000000000000),
(0x10001b03102040d009c00,0x400000002080040040004),
(0x1b035060609401900,0x40000090000000004),
(0x1040000000001040,0x402000000000),
(0x1b0250606090c0f00,0x4030209000200000e),
(0x1a001000009000d00,0x40302000000004006),
(0x40000000000,0x100000000080102010002),
(0x1e01100000d400c00,0x40000000000000004),
(0x7002200200006000,0x80000000000),
(0x820000000000c00,0x100000000004002),
(0x11091000000001100,0x40220000000000004),
(0x40016011000000000000,0x40000000000000000),
(0x100a1000000000000,0x1000000000000000b0),
(0x62021120609080000,0x0),
(0x2000020609000f00,0x810000000000000000000000020009010001000e),
(0x9004000400000000,0x8800000000),
(0x2400050601044700,0x80084200004),
(0x12025070609080f00,0x30008010001000e),
(0x12421000000000c00,0x40004000000004006),
(0x130230706090c0f00,0x4030408090001000e)
]
private def sega1 : List (Nat × Nat) := sega1_0 ++ sega1_1 ++ sega1_2 ++ sega1_3 ++ sega1_4
private def sega2_0 : List (Nat × Nat) := [
(0x40000000400040000,0x10000000000000000000000000000000000000),
(0x9004000000040000,0x44020000),
(0x9024000080040000,0x2000000),
(0x19001000000000000,0x44000000000000000000),
(0x9c40000,0xa0000000000000000000),
(0x1418501040000,0x4000000000000040000000000000000000800000000010005),
(0x4420000,0xc0000000000000000000),
(0x8820000008000000,0x40020000),
(0x200020002,0x4000000000000000000000000000000000000),
(0x1600100000000,0x44000000000000),
(0x8000800080000000,0x1000000000000000100),
(0x2020202,0x120000000000000),
(0x42000000000452,0x100000000000000),
(0x200000000000212,0x120000000000000),
(0x2000200020000000,0x2000000000000000200),
(0x52,0x4120000000000000),
(0x4020402,0x8100000000000000),
(0x212,0x120000000000000),
(0x20000000008024,0x4500000000000000),
(0x200020200000202,0x4000000000000000000000000000000000000),
(0x8210,0x2100000000000000),
(0x10000004100410001000000,0x4000000000000000400000),
(0x4108,0x84000000),
(0x5000500050000000,0x0),
(0x9004000000000000,0x44000000000000000000),
(0x184,0x20100000),
(0x0,0x208),
(0x82040000,0x4048000000000000),
(0x20042800000,0x80200000000),
(0x202000006160000,0x0),
(0x68000000000,0x1008000000000000),
(0x18011000000000000,0x20800000000000000000),
(0x8024,0x4040000000000000),
(0x0,0x102),
(0x1104000000000000,0x4100000),
(0x680,0x100800000000),
(0x0,0x802),
(0x680,0x1008000000000000),
(0x1c0,0xa00000000000),
(0x4000442,0xc1000000),
(0x452,0xc100000000000000),
(0x0,0x8000000000000000020800000000),
(0x0,0x408),
(0x40000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000),
(0x40000000000000000000000000000000000,0x80),
(0x4000000000000000000000000000000000000000000000000,0x80),
(0x10000000000000000000000000000000,0x20),
(0x1000000000000000000000000000000000000000000000,0x20),
(0x0,0x404),
(0x0,0x804),
(0x1900100000000,0x4400000000000000),
(0x1042,0x4020000000000000),
(0x10000000000000000000000000000000000000,0x4000000000000000000000002000200000000),
(0x1004100600000000,0x4000000000000000000000000000000000000),
(0x440000004c2,0x80000000000),
(0x2000200020000000,0x1000000000000000100),
(0x4c0,0x800800000000),
(0x602,0x101000000000000),
(0x100000000000000000000000000000000000000000000000000000000000000000000100000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000000000000000000000800000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000020000000000000000),
(0x1000000000000000000000000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000000000000000000000000),
(0x100010000000100000000,0x0),
(0x0,0x90000000000000008),
(0x0,0x50000000000000004),
(0x20000000000000000000000000000000,0x10000000000000000000000000200000),
(0x400000000000000000000000000000000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000000000000000000800000),
(0x2000000000000000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000000000000000),
(0x0,0x900000000000000000008),
(0x0,0x500000000000000000004),
(0x0,0x300000000000000000002),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x30000000000000002),
(0x10000000000000000000000000000000000000,0x4000000000000000000000002000000000000),
(0x800100008000800100000000,0x0),
(0x400100004000400100000000,0x0),
(0x100100001000100100000000,0x0),
(0x88200000,0x40020000000000000000),
(0x20012000200100000000,0x0),
(0x2021000000000000,0x3000000000000000000),
(0x810080008100000000,0x0),
(0x410040004100000000,0x0),
(0x210020002100000000,0x0),
(0x110010001100000000,0x0),
(0x80018000800100000000,0x0),
(0x6000600100000000,0x0),
(0x9000900100000000,0x0),
(0x408100000000,0x802000000000000),
(0x600100000000,0x804000000000000),
(0x50005100000000,0x0),
(0x1040104100000000,0x0),
(0xc000c100000000,0x0),
(0x2020202100000000,0x0),
(0xa000a100000000,0x0),
(0x1840000,0x2010000000000000),
(0x1100000010001100000000,0x0),
(0x4010401100000000,0x0),
(0x40014000400100000000,0x0),
(0x10011000100100000000,0x0),
(0x4080408100000000,0x0),
(0x3000300100000000,0x0),
(0x300100000000,0xa00000000000000),
(0x8820000000000000,0x40020000),
(0x24020000,0x8100),
(0x602,0x1010000),
(0x421000000000,0x102000000000000000000000),
(0x202100000000,0x300000000000000),
(0x428000000000,0x1800000000000000),
(0x8820000000000000,0x4002),
(0x2000700100000000,0x400000000000000),
(0x2000702100000000,0x0),
(0x9040100100000000,0x800000000),
(0x19000100100000000,0x8000000000200000000),
(0x1000006c0,0x8000800000000),
(0x9040000100000680,0x800000000),
(0x0,0x300000000000000020000),
(0x4010000000000000,0x40400000000),
(0x10000000000000000000000002000200000000,0x4000000000000000000000000000000000000),
(0x10000000000000000000000000000200000000,0x4000000000000000000000000000000000000),
(0x400000006800000,0x1800000000000000),
(0x801001010000010c,0x400040400000400),
(0x4000400100000000,0x4000000000000040000000000000000000000000000800000),
(0x3002,0x880000000000000),
(0x4000000,0x110000002400000),
(0x8810000008000000,0x20800000),
(0x4000000000004210,0x2100000000000000),
(0x90040000,0x4400000000000000),
(0x2028,0x24000000000),
(0x800000088100000,0x500000000000000),
(0x2000000000002402,0x8100000000000000),
(0x8000000000009004,0x4400000000000000),
(0x4002402,0x80800000),
(0x2402,0x8100000000000000),
(0x480000006e0,0x0),
(0x8210,0x21000000),
(0x2402,0x81000000),
(0x200a,0x80800000),
(0x10000010181018101000000,0x0),
(0x119800300108100000,0x80000200000000),
(0x20020000240a,0x800000000000),
(0x18401800000,0xa80200000000),
(0x218,0xa000),
(0x8000800080000000,0x40000000000000004000),
(0x8020200180040000,0x10000000000000004240000000000000),
(0x4282401000c0c00,0x10000000000000004300000000000004),
(0x25c00d400c00,0x80000004),
(0x40000000000000801024000c000400,0x2004000000000014),
(0x8024000000040000,0x40020000),
(0x8000000000000000,0x1200000000004002),
(0x40000,0x4400000044000000),
(0x2000400108080c00,0x200088000000000),
(0x0,0x4002000000004002),
(0x428002000000,0x18000000),
(0x9030800100000000,0x0),
(0x2040000828400000000,0x20000000000000000),
(0x1004000090060000,0x100000000000000),
(0x9004000000040000,0x44000000),
(0x19001000004c00000,0x800000000000000c8),
(0x2000000024020000,0x8100000000000000),
(0x20000000000000002820000024000c00,0x5000000000000000),
(0x8210000002000000,0x21000000),
(0x200000002060000,0x4800000000000000),
(0x8000901100000000,0x80000000000000),
(0x2000600000000,0x10000000000000000000010000000000000006),
(0x600000004008,0x140000000004),
(0x8200000002040000,0x2800000000020000),
(0x200100007021000000000000,0x0),
(0x9004,0x4500000000000000),
(0x300100000000,0x880000000000000),
(0x31410000090c,0x600080000000000),
(0x0,0x6),
(0x0,0xa),
(0x20042100000,0x102000000000),
(0x400000000000c20,0x4002000000000000),
(0x2009004460046000000,0x0),
(0x0,0x4040c0400000000),
(0x0,0x1010000000000000100),
(0x0,0x4010000000000000400),
(0x0,0x2010000000000000200),
(0x0,0xa00),
(0x0,0x500),
(0x0,0x300),
(0x400040004000000,0x10000000000000000),
(0x200020002000000,0x10000000000000000),
(0x24020000,0x81000000000000000000),
(0x2801700108080e80,0x0),
(0x8204,0x29000000),
(0x8204,0x20400000),
(0x6,0x0),
(0x80019031000000000000,0x0),
(0x10c0000,0x1000000000000010c),
(0x200000000000602,0x8100000000000000),
(0x2000000000000402,0xc800000000000004),
(0x402,0xc900000000000004),
(0x24420402,0x4),
(0x10000000100000000,0x80000000000000000000000000000000000),
(0x10000000100000000,0x400000000000000000000000000000),
(0x108,0x2010000),
(0x18,0x1080000000000000),
(0x18,0x10800000),
(0x10000008100000000,0x8000000000000000000000000000000000000000000000000),
(0x10000000100000000,0x2000000000000000000000002),
(0x0,0x4400000044000000),
(0x0,0x2004000000002004),
(0x100040000,0x100000000000000000000000004),
(0x108,0x20100000000),
(0x28,0x1200000000000000),
(0x808000008080008,0x0),
(0x818000000000018,0x0),
(0x9080108,0x0),
(0x8011000000000000,0x5000000000000000000),
(0x818000000000000,0x10800000000000000000),
(0x4,0x4400000000004400),
(0x9004000000000000,0x4400),
(0x9400000,0x2200000000000000),
(0x4108,0x840000000000),
(0x9080000,0x2010000000000000000),
(0x6020000,0x1010000000000000000),
(0x1140000000000000,0x22000000000),
(0x6008,0x80400000),
(0x428000000000,0x18000000),
(0x9004000000000000,0x44000000),
(0x10060000,0x4800000000000000),
(0x8210000000000000,0x21000000),
(0x8000108,0x4010000),
(0x421000000000,0x1020),
(0x10060000,0x48000000000000000000),
(0x4c000000000,0x80080000),
(0x10c0000,0x4010000000000000000),
(0x82040000,0x204000000000),
(0x421000000000,0x10200000),
(0xc400000,0x4004000000000000),
(0x2420000000000000,0x110),
(0x10000002100000000,0x1000000000000010000000000000000000000000200000),
(0x2000200100000000,0x400000000000000040004),
(0x4000400100000000,0x200000000000000020002),
(0x200000004008,0x140000000004),
(0x402000000000602,0x808000000000000),
(0x200060010c000000,0x10000000000000001200000000000000),
(0x8000000002040000,0x2800000000020000),
(0x40000000000000800024000c000400,0x2004000000000014),
(0x402000004020002,0x0),
(0x4420042,0x0),
(0x6020202,0x0),
(0x24022002,0x0),
(0x44200000042,0x0),
(0x60200000202,0x0),
(0x240200002002,0x0),
(0x602000000000202,0x0),
(0x810000008100010,0x0),
(0xc20000000000420,0x0),
(0xc40000000000440,0x0),
(0xc0000000c000400,0x0),
(0x1840084,0x0),
(0xc200420,0x0),
(0x9400140,0x0),
(0xc400440,0x0),
(0x202,0x1010000),
(0x50,0x2004000000000000),
(0x0,0x800),
(0x2000000000000000000000000,0x20002),
(0x10000,0x20002),
(0x100000000000000000000000000,0x40004),
(0x10000,0x40004),
(0x8000000000000000000000000000,0x80008),
(0x400000000000000000000000000000,0x100010),
(0x20000000000000000000000000000000,0x200020),
(0x80000000000000000000000000000000000,0x800080),
(0x10000000000000000000000000000000000000000,0x40004),
(0x800000000000000000000000000000000000000000,0x80008),
(0x100000000000000000000000000000000000000000000000,0x400040),
(0x8000000000000000000000000000000000000000000000000,0x800080),
(0x200000000000000000000000000000000000000000000000000000000000,0x2000200000000000000000),
(0x800000000000000000000000000000000000000000000000000000000000000,0x8000800000000000000000),
(0x80000000000000000000000000000000000000000000000000000000000000000000000000000,0x8000800000000000000000),
(0x400002,0x81000004),
(0x820000004000000,0x4000000040020000),
(0x2040100200000000,0x4800000000000000),
(0xe0000000e000000,0x10000000000000000),
(0x4108,0x400040c00000000),
(0x2,0x400),
(0x4,0x100),
(0x1021000000000400,0x21000100000000000100),
(0x4,0x8),
(0x2,0x4040),
(0x6020200,0x4),
(0x600,0x1040004),
(0x6020400,0x8),
(0x602,0xc800000000000000),
(0x40000000002060000,0x8010000000000000000),
(0x8820000000008020,0x0),
(0x88108010,0x0),
(0x8800000088008000,0x0),
(0x9000100,0x300000000),
(0x8810000000008010,0x0),
(0xc000460,0x2000000),
(0x440,0x4004000000000000),
(0x8200420008004500,0x4000004000008),
(0xc000400,0x5000000000000000),
(0xc000400,0x4004000000000000),
(0x8020,0x4002000000000000),
(0x420,0x5000000000000000),
(0x1000300109000100,0x200000000000000),
(0x800000000008010,0x500000000000000),
(0x9000100,0x201000000000000),
(0x8008010,0x21000000),
(0x700000000108,0x600020000000200),
(0x20054c106040008,0x2400000000080000),
(0x800000000008004,0x4500000000000020),
(0x700109000108,0x200000000010000),
(0x820000000008000,0x500000000000100),
(0x4000704,0x2),
(0x9000000100000000,0x40800000000),
(0x9024000000008004,0x200),
(0x200000006020000,0x8100000000000000),
(0x2400000024220000,0x100000000000000),
(0x10000000100000000,0x400040),
(0x82048200,0x2),
(0x8200820400000000,0x10000000000000000000000000000000000000),
(0x1000100010000000,0x2000000000000000200),
(0x820002040000,0x40021000000),
(0x4000708,0x2),
(0x4000e00000000,0x4000000000000000000000000000000000000),
(0x90e0000,0x1000000000000000c),
(0x1002000300000000,0x4000000000000000000000000040000040004),
(0x4000600,0x2),
(0x600800004000,0x8040),
(0x100000000,0x4000002),
(0x2000204,0x29000002),
(0xc000400,0x40060200),
(0x20402040000,0x10000000000000204),
(0x2005200500000000,0x40004),
(0xc210000002100000,0x20000),
(0x400040000,0x10000000000000000000000000000000000002),
(0x600060102000000,0x10000),
(0x2020600000000,0x14000000000000000000000800040000000000),
(0x100000080008100000000,0x200000000000000020002),
(0x202020300000102,0x10000),
(0x801100000000,0x2100000000000000),
(0x2442000000000002,0x4),
(0x428402800000,0x400000),
(0x828400000204,0x2),
(0x140,0x22000000),
(0x2000220422040000,0x2204),
(0x244200000002,0x4),
(0x2240309040202,0x2000000000020104),
(0x10006000109040002,0x2020000002030084),
(0x80000000000000400010001c28500040200,0x100040000000000830004),
(0x1040000010c000001040000,0x100000000000000010000),
(0x401100000000,0x404000000000000),
(0x0,0x10000000000),
(0x80000000000,0x0),
(0x8024000000000000,0x42400000),
(0x0,0x2010002),
(0x104001000000,0x2200000),
(0x9008100,0x40060200),
(0x410000004100400000000000,0x0),
(0x418000000000408000000000,0x0),
(0x110400000000100400000000,0x0),
(0x110000001100100000000000,0x0),
(0x18400000000008400000000,0x0),
(0x10c00000000000c00000000,0x0),
(0x410800000000400800000000,0x0),
(0x408000000000,0x80020000000000000000),
(0x1840000008400000000,0x0),
(0x1800000008001800000,0x0),
(0x100000001000100,0x0),
(0x1000100000001000000,0x0),
(0x4108400800000000,0x0),
(0x400800004108,0x0),
(0x408000004180,0x0),
(0x400041004100,0x0),
(0x408041800000,0x0),
(0x0,0x200400000000),
(0x0,0x208000000000),
(0x0,0x220000000000),
(0x0,0x500000000000),
(0x0,0x108000000000),
(0x0,0x120000000000),
(0x42004200,0x100000000000),
(0x0,0x20100000000),
(0x801080108,0x0),
(0xc0000001c0,0x0),
(0x8001800180,0x0),
(0x8401840000,0x0),
(0xc010c0000,0x0),
(0x0,0x300000000),
(0x0,0x500000000),
(0x4100400041000000,0x0),
(0x400841080000,0x0),
(0x0,0x2000000000000000200000000),
(0x10001000100000000000000,0x0),
(0x10401040000000400000000,0x0),
(0x41800000408000000000,0x0),
(0xc000000000,0xa0000000000000000000),
(0x11040000100400000000,0x0),
(0x1080000000801080000,0x0)
]
private def sega2_1 : List (Nat × Nat) := [
(0x1040000000401040000,0x0),
(0x10c0000000c00000000,0x0),
(0x0,0x400400000000),
(0x0,0x400200000000),
(0x104000001140,0x0),
(0x500001005100,0x8000000),
(0x100011001100,0x0),
(0x100411040000,0x0),
(0x104011400000,0x0),
(0x0,0x8200000000),
(0xc001c00000,0x0),
(0x41080000,0x140000000000),
(0x2060000,0x100000000),
(0x60000000682,0x0),
(0x20000000000,0x1800000200000000),
(0x4,0x20000000222),
(0x400000004100,0x84000000),
(0x8821000000000180,0x200000002),
(0x80000400c,0x0),
(0x2000400000001140,0x20000000000),
(0x300031000000,0x2000000000000000200),
(0x6000000000000000,0x400000000),
(0x1000100111040000,0x200000000000000),
(0x100000000,0x802000000000000),
(0x400800000000,0x84000000),
(0x4080000000000000,0x200000000),
(0x8800408001800312,0x20000),
(0x9000400100004108,0x40000000000),
(0x40000100c,0x40000000000),
(0x3002000000000000,0x8000000000),
(0x2000040000000400,0x4000400000004),
(0x104001000000,0xc8000000),
(0x40002021420043000000,0x0),
(0x42021020403040000,0x0),
(0x4000000000000000,0x40600000000),
(0x800000108,0x4010000),
(0xc00000000,0x4010000),
(0x2800000004,0x240),
(0x4000008000000000,0x40400000000),
(0xc00000000,0x100000000000000090104),
(0x8400000084,0x0),
(0x401040004,0x0),
(0x100400001004,0x0),
(0x401040000,0x10000000000000100),
(0x3000000000000000,0x20000000000),
(0x4000000000000,0x120000100000000),
(0xc000408,0x1200000000000100),
(0x0,0x100000000),
(0x0,0x1000000000000),
(0x4000000000000000000000000000000000000,0x0),
(0x10000,0x0),
(0xc00000100,0x2),
(0x6060000,0x10000000000000202),
(0x0,0x1000008),
(0x429004000420,0x10000000),
(0x240600000000,0x20000000002),
(0x408000000100,0x8002),
(0x600800000442,0x81000004),
(0x708006020500,0x4000060800000200),
(0x100000000000100,0x0),
(0x100,0x2020002),
(0x20001000100,0x100000000020002),
(0x600020000,0x2),
(0x28002840c000400,0x200000000),
(0x8400000080,0x2),
(0x100,0x2000002),
(0x2840000020c,0x40000000002),
(0x402000004020000,0x4),
(0x2020028403040000,0x84),
(0x200202840602820c,0x200080002),
(0x6840e008400,0x300000200080202),
(0x620204020100,0x100000400000002),
(0x9024421000008004,0x0),
(0x202242900c028508,0x4000100000000002),
(0x2000000000000000002040100c000008,0x1200000200000000),
(0x2002000004020000,0xc100000000040000),
(0x0,0x404000002),
(0x8204000000008200,0x2),
(0x1080100,0x2),
(0x20001000100,0x100000000000002),
(0x10000000000000000,0x40004),
(0x10000028406000008,0x1040000),
(0x20020284060a0400,0x300000001040002)
]
private def sega2 : List (Nat × Nat) := sega2_0 ++ sega2_1
private def chunks_a_0 : List Nat := [
0x190698d92e4b4b54649124400b3cf88c27655eba0423f37c3a2f8be00243b0b1b3e0695adfc0ff6e3e00019069d50dda4ed455c0090b1ad5c1955d6a5d24fb49d496e5c770ab7795a139efaf03a68c608130aa8cd80febea8549524003792cd505f371f0a86c75680018868c6a02ce98155defb12a2b30f155c0090f1adc0f855d36a8e5b78249569a78fe0511e7955c00360d90943f9ff6fdb5570030ac6a048b1f09b53600254b0ac3b76d13e000d5363ca32ed94021ce4f96cf834aa31cc001886890b1ad5b58d9473145ca7bd86b94f8ae940118d8a9d8acfa4eb30730035add8f80024290f1ad63654d87396f7634aa31cc00009e09271a3e07392aedd9c413636aa9d8a55c577cc7300243c6b65ddec93493696ea34d80090ad9c6b57d63650676bd040c04266b2636b42c900354d97773493696ea3ddc0090b594d936,
0xc50b51c906584607b843c24030924eab83f1596020b7292921090001345417c6c86b1bd88ce585c892afb04043c2d1e481b5414a21247ad2a970915509000190691aaaeab4730029dd535d2d416ba1fc1aa40af02108b0c1c800d5357b1ac2b35bf1c40061a3bc5358d73611010357edfd3c461c4721cd82244651a5e22914019400486ae1960f92aa3334650006c1baae2d4001adb66e5d690ef6bdf54576412440090f4dd500cba25e1cc0090f54d5757d9b74b7c161cf0dc9f6ccbb5d524915a97493e5b972d22cc4ecf204cdaa33603f9bd6f0e9a3ba83a000da379b2cc6a17c2c72cc001886890a43c6a02ce981244517be2fb130aa8accb4c3ab575996d6fa8cd89bc9100242c6891d66d50e8df69e058fc479e49100243c68be7525b771df2cf092466f1160537ed824400004039b0df4b9b53752d2ccb3000d8a8d36,
0xbdf14d9b71780017525c379dc17cdc244da2cc0291cd16b801003662ccb300069b4b57a26f92900090a43bdaf7c6f57d98ab37ad217cdc08cd191d2c77add84091000621a243c510651a02cea051c581998010e2a2ca80b978f00040090b14d5b57d8edfca32ed3f650080c1944e145e1cf2e5066c7af860aea06604f1a886500242a7c19a52bcb1c0487c73000cecd072003141365496ea3dd7181340090b14d6365d9865102dfd3c0c1c8de816c76a6407ef347cdb5194001a24290f14d974fd46050326637f34878720024290f14d5f65d984d782dfd3b4f03019b34de56605929a91940090b14d63651025bd3aa3c332f0944d0029ca7714d581605edfc7a61615e08397877065c9e83090240024290f14d84712d4721cc247b88210eaec2403134240006ea1f51208001521ad5357058e5814218f6c7032951340090a43,
0xd5756d983ab7f0fc48241972700403138516173ccbb5d8133710336aeb34098724ed9e0b4607cd8aafaa7035f10fe7335c0100314d45f481581a88f13ca38174f60e02d0006871242c5202cd35181581a8a863ca520980090c2637ad217c9100cdcd742dcbb09346af00c001a24290f14d4605998df71334a1ae009800c5355d5b710044e14585cf32ed7604c2f36ae8260040090a43d9b73098a418309cd040af80b4ef2b0d828cbc2600314d45f481581a88f13cb2a02ebe174383c0a400068713140082680b2aceb510200b1274497a277cc26000681c73a00800dc401cbb5d00801000022909100800c5366244de7805f2acdcdc8d0bd580a8491003669528c010b3001af92b575665d2ac00c6f57d98a4379d49705f770b3370aba84d0569de244001a31480b3ad444981471a276837e43d76660e32fcd253008005c242,
0xbf46d149600c0080ebdd5c6515b3e62aa7c28066ecd306a3117f195aed0194001a61cd5c0504d6b117196ec1a34c72002a4d5375759871c97976c0d09a9417c2411d9c7d70b644a7456aa44b041d02600203d54260905f32ca64a52a8042600310c4756dd5d6b684557cc1b864ac2c06302321047200003a7b180e8211ca940b46900c00af706c3f5719456cf98aa9f0a019bbc596f9f41a8665d011afc66bb0af2c318451c8005c754d81d696ea3c2806259f96ed489646500354d5a0d61995759d476e0b5943a00354d557d993755f9d600d7976c0d0b6030982417ccb299294aa0100c00122030993892ae1918260019caf021c302d0004712354d5c1e975af7d4c662808a9e12014d60be9809800d51f7294b15a424000698675529a94963338f80d00310c4756dd5d6b684557e8ebee4ac2c06a3632104030024290f54,
0x1ad5fa505f1bf23c126b03400d50261aec2671e3c2ca71280041d63b22f6bdf54d584a72de47c857890261a70b01b29d14a209800094b2d532d2d1151a400beb54d5f6606a54975d59c2a43a51221987cf0fd1bd1d098001a7560356ba520db9c0d00310c4754d58030984e145e1cf186a519cc2c06c3021a5e183cc2b0bc7a1a06551c0300354d55ed85ae31e800d535509865c603a0876462aa7c28061ca4f51e5c7c19ea51a1862a109800d5c1a975afc65b81c80018868d520211ded09ac3c617175a5b79aa3c287a2590a09800d535600c4e14585785ef6199c0b70bc3006086973cc2f1cb6462ad6a9dbb00c0013068d149628e266ec0948884272664947200354d5c03197180e821d918aa9f0a019bb34c1a975afc6445318030029fa9354dd5d693d87069629c0650004c1886800c26c603a084721959cc2c06a5cf3,
0x84e5bb96d011976904a0001f08a2bd5c4e39696975af6880402ccc128008704201442000621a31b80b3a11ec2b0c20c2f0c01821108e339a7e080006f61c010420022b952ac964200035700c1806e78d25af0eb28cbb180840dcb03b0800d003560e9850e80008242c2f2cd504a0182b5c6c05ddfb62aa7318465422628e1c012bb080001097b6e2f6c4354d575702417709c3c6021a8c4a5c65b95b068459ab0005af21c03400d5355d58030344e145857873c61a94ca32e6730b01a97c3021860f30bc2bcaf2cdd4651a1d65e5db29f4578ec22897500c00d500d1972c0eb2ec6021d90280ad8a9a5afc64ca95ea7cca18ccc467b80d0004c18868d500dcb03aca32ec60289a5afc644a5c6c3d1b3e0c98aa9f0a01aee824ea0340075b54d57577525b76ea331846bcc4a0004ca9354dd5d661d79b8ddbc380d12b2840c5a,
0x1a56a95da8cb87a1ac91b0406b000d00354130550870bc7406a5c2f38c6118e0724400c6f3ad2c51319fbc300908866af07a0029bc6f3ad55fc80c63944090b46b000621a31b7f602b1b3a16981b14e9a886900311c6c4a5aa571a73ad2c517ef320270c08866af04a00069b02c10186900055c2f0ccc006084c650c081b19772469001968ac631540018868c6e02ce8471084a7c343cc19c128008af0ccc0213180938e7e0b46b3984a0031bd5b570800212b2e616e908000c6f57128601a869b0c5598f4b421804e614a229a018d8975af5104a00311c6f570804a1806a1a6c37c34b98df860139852883629a01a5d6bd4408000c6f57130213941a975af146c23982b65c4e3bc6650aa396dd6573039c11e1a400c6f4b319fba9d8a14400c3317d535708a2b138e506af27595cc0e704784c0030dceac2b0c4212b0bc3006,
0xc8c7cc9ad0918252ec06c28b265115aa9d0649d809400d5072018a72ec2545646128484504a00309c2b54116a75ac5f6282411df51c800362ecd528a01b4019400d51e329cb25b826002bdd575700c1806e78d25afc62db7525b76d8e766a3c2806631b8cb02e0ee0909ac05c49643ea945f0023003000e85df5517060258ecbbb4609800696bd1ac03c632c0a02b9a5afadf19b6e5ba8f0a018bb31aee2f613012d080e9100c00a92bdd57751940318868695d661d7976c20b8de3b082600c00d53561af181d17165725b0de14e9fb62991a9c722f2f511d4f9c5d476c8377911aa9171ac0075b54d55937525b649dba8f0a1c8962f1d043dde45dc074474002a4d5375194621a1d661d7976c20455e3b084a450477d591aa912c10741ac0023890d552a1280029cb2c2c2000354d5b57058170370dc9d7ca782006e786bc4a,
0x65c36194006970cc5c251a04a362b7d1ec38f0062ec363942500060d5355d5c1a974096bedb515a97525c2cc342baee0197acbd44a86c210635c90884419b468985cc66954613b44a001a5ceac2b0c25362b7a10062ec300d8e5188e309400d535706a5d021afb6de60944e6980433025002f8d535566697014cc9545fa533c09400c6b55d5c039d019078d20e02507600696e27525b2f5db0158e766a3c298c2b700aa50f2597198f20bbe507b1bb00c00cb331d5c25d244512aa396e4f18868da425000c6c2b5401ae2738d3751db77917460b6128002f6b7cc7561d06b010050dd71655e198ec07ece0978250031ad5756d5c03d681c07600094d2b89d496ddb2b5de639d9a8f0a0198cc02a943c965c5957294f4eb20bd48343047bf88fc05ce34d182d803001a5a931ad577575a4a93e711886861d125e5db09ac21944a,
0x69012cac10ce574b173b0480004814cc44a18068396be04c27c54455ac6c73a310480068daf92e4dcc5f460637398270db151164612800ce86898d4c0d8e50b000360d96971ad1c25cac10b16d75d33b0940071a8401a8a0c036b0216a244e38c25002bdd5c0206e786bedb96c4a108250b2a31a70a018c60fec050a3a11b1d0ef2b8d2c5044020031bceb4b1446a319fbc30090f066af04a00042096a331db801b1dcf697b00308d06338c2c0030cc5c090ec3c9dabc09400696bdd5c25008651804a0b0bc06a5db6e5ba8f0a018c60feee2f40450402001afd5e690a029975743b82cce42c0030cc5c4a362b70fe0c426c3394362ec069bc4a0031bce9fcb0865001a5d5c251973acf8601a0516be6919a5d0a6142f66339425001a5b0ac3196b79a4280a63319400b0b06d535706a5d6bedb96ea3c28062eeee6e0b3c75a6,
0x809fc9103300025394e60cc6238c2c00036aac25001a5ce8601a2382f65a0b014000d8365a5c6b47b0ac3d00062edbc0c0e5188e304800c6b5700a740781206c140e04a10a76113482e804016c06905109445caed0b1410008006bf1b0946b182be04e686cdce8c4250017668c9554cf7c0c764886b0003c8b425094005aa25d52bab1e02a4c57604e1a8851001afcc56a680685b57680805606c0144d41114eb145aa88ea11000110456e2b3d5095276a396dd59f0f922113110000f22d38e92711d714400ce8511a06a6bcba5303c98ce51280036717c6c3c0527610a2d0943f12b2b023159e6c5b40140004536755c5408025afadd6a6803b1a13c1697225d51c15e712800c6f57b98621a202a4b43604e3a88250031bce8601a06a5aa4f6bce55365cc54ee1072fa86d4a6814000bc696b7c68250e0bd968040142c9dac0,
0x619e14e85400c005c64299757759d476cadbfb0023f011035f5aeca3961f0149544096c28a8ca42c001a5cc5ed180688e0bd98d71759f9394255b89609400c632c0a037c64409a6db1370a01b1608000d5c3a05817cbb2cc60210a02bc6440034420483bc2c06c5ac01357175812002c2b0f541c4e581c6165c12003547b5fb1806a198ef03400a7ea4c5355d5b7506019759875e6e3180681a9db09ac272f2e7900329c20ad81692a774930ac0cbd47b3c04c7300c00d535545516240924a003002f7d5356d5c0d67728cb803c357ca7802d681c076006941404a749d82c6c4382f404016c00cd7493e5ba8f0a68c60284e5d7abe555ce7b0a300800188682f7566772e1ac33001c7096164e84e9140f2eec00c0e30b000b0ac3c68120b0339da9417cdb3984e87c05d7a31b424692a5ba8c41c58120002b97f1b0121b39468,
0x394e6069970c84e69a9602dc901b0aa8e5b7595cc0e704780b002bdceb3ed1f55d5c601a06a199847e1836002c97678b902514aa197a9a01b09101f2094006bc2cc3022cfcefa842c00021a8ebcc280d01c2bcae1d0442c0004c086a33970a034060af2bafc1109400c5356d5d85080420966997678b36c2b0dee88c05a5ce509c20001afc5355d5c250b01b1a4ca7222d10f1d09400b0b1b1c4651813e7b843324043080b0fe9607d04c76a56202c003570941b1a4ca1b13e8b408c2c06c7440c5825002c2b0c71194604f8083270ac5c060840b396bf09400ceb57180681aa0ca3c0401663a5cc96be69974273942000314d5756d5c03ca1856760e6181605c3add41872dd6b68406faf012ee3180681a95fb086f1c2ea601641dc12976e4a84c992a5e48c03001d5a80fd04800d5b5700c126772e0835a0701d801a50942c,
0x600250c34810033394523baa1979f209400a2c300cc40c271501a8a09c3000344c2f0c01aa7c5833000e53bb1414a63a865ea680f7ca170c0006bf57ad41b0b03c394ee4eea101e9a09400af757058420966997678b36c3394270a69701b091032f058006bf570941b0b03bcac08c2806b00118d2c5094002f1cfb0ac3c53571c4651801ab6c2c7525c76cae082f89559b43d106d0250004e68b524b2a163dc1749562515808000af73acfb47d5c601a06a199f8600169a65d9e16bb2c40c2406a5c27036a13969a058006bf570801b0b03caf00705a97680303cc16000bc71ef6d5c160682c0da5a8513702229cac490c8d6080003bebc01ea168a970bcf305800c5357058170832e0944202e5d9e2cdb0ce508422c300b001afd5c0b06c2c0ec55b032b01808c280b0030bc740610316ca4080b000b0ac3c6f571c46513021,
0x189d500c0018ad500b001d3d50080024c00406002b1004050035700803a6404001b6004030024d0040200354d5756d5f6000654ac002c3f1200f275f29e02d9dcb99001b5a0701da65a50b0080406003e399dce5a30040175e102bec581300400ceb3ed1c14180668e0bd0100598ce5afb5e1001331408003570581e094420202706f481000618830018008e4111800c0f1ab01b0cc5a20012be04c06000e53bb540b853b0006cadf27cf0a0325e03000d46c50cce5cd406ce0110440014f1bd0c3f7cc5d7c4330003d1a1c780b511686c99981712a2384538a03f7cc5d7c430000bc9942c03ce50c0bb09f1510033981d69295b09c0001b09c2c40d10300005471ec0b0f5703c179176803c00d46c503c10ce01000068d466603c10ce02c001afadf576801b0b03b8b676cac08c2a920440800314ceb3ed5c601a06a629f8,
0x1db014b0000aed5cae00185d58ad00187d50ab00099004990000e0040e0009a0049a0000a0040a002b400ca80001bd5c1b0001ad5c1a00139018a7000ba00ca60031d010a50031c010a40013b008a200319010a1003180109c001f8d509800002018c625c00c4c0225800c30042540031c022500030c02248004fc0324400008034f4900000200cc92380032003230007d8042200046f551e8007d7541dc007d3541d8007cf541d0007cb541cc003d0041c8003d4041c400647541bc00637551ac00c1c041a4003900417400bd80452c55000cc00c51001ecd504d001d60144c001ebd504b001ead504a001e9d50450030501044000fb0103d001e8d50330010fd5030002480042e000fd0102c00110d50270010dd5025001e6d501d00198d541c000b0d5c16001d4d50140017fd501300180d501100181d501000188d500f,
0x263014f50031a30c66888f40022000cf20001a06cc63c40001406d0cf000231d50ef002c5018ed002c3018ec002c2018eb00270010e8003540168239000bdb54d5404884e000215008df0026e010de0025cd50dd0025bd50dc0026ad54db001cbd58da001cd004d90020ed58d8002f700c06730d70033cd50d600207d50d400208c68d3002c0018d2001b4d54d100002019b834000008066e8cf002bf018ce0000200c97cba8e334006a4023300000803698cb0019f004ca001ff004c90002e1a4c8000032b56831c0027c0127c00054010540028001280000635706000067570640005f5705c00008032fcbf000020193831800cb404314007f35430c000080650cc20016a008c1000d0008c000141008be0016b018bd000eb010bc00144008bb000cf008ba000f9010b6001fad50b5001f9d50b30011ad54b2001dd004b1,
0x3b82329c12000973c42c3a07021962189252791f35906090001f07d49413000ad31cf63607004c124ab0fc4840368e4180681a8eb090112380a462a10c6e404800d5356004050189043353b712a0000200c05080200035a04812000650186500026014260000301406108420002401424003750152900003016eb4a0000fad00f800018cb0280e310c4002a327122002d4d5121002ead512000031be83100354d5405b8d1d0035636186b68d800357012f446c00a600646800a580646000a3c0345c00a4c064580000803a4115002920191400294019120000200c06ae111000010135044000acf5a0065643c00d5c0101005d434c0510d0000200e8e43000c48c1424009575542000a000141c00b380141800bf0a42e105000053237540c00a90053f4009f0043ec0000803a2cf900240d50f800351304f7000ad3615f618f6,
0x8308e45c0e0e8001a4c8090143760b2c5781d4780e85b13426c487a18c550eca516443098001906d321111c9164845b0030fc7ce03e0bc16059d447a1845e9c8b20948116400d510c064240fcbfa849942d0a11879cf4ff09800d500100803010050181908c2404826c486516ef1180680fc8e4800a0391807c4688d0403ca5a940f0030fc536000803010051a4c840c190520b2c0b15e0751e03a3acec156f10fd6646c5b1e8619c8252044b178884bcb416c0016d114485b00024290b307c227943a000904301908c240fcbf0280e4601f24468378c83742fa84d509800d500504a9e5f01200327064240030d064230001244019cb814370b02c49c48b0008cd02850d06400bf8042d32c08c00014c70e81900019060fd40d290b84c2ad792c012ca32ec1026108eb04f260f8bd17c24c3f1247468c8c861002c06a7b28815,
0x16d31174324609a0a046a8cd01945e36cd34042800024098952e2fdaa9006b430118000642403efcce85e19867d1cbc160db10f12bfc5541443000cd3702309aa354aa9345195503424d311c85210c0082d030e8eb3b05b46d31174281204f184d4c48430e80009026118b8294282542800354008060901209a2b254210a2a365ca56c20a1200010d2c304b710c0015f1010c5e379212300a460329f8c61204300342370230901d3648927c4d14443118b8254aaa8c9410c0009026c088fbf4460004111af6010c60d14a10c0040c190933a290b307c221786619d18268dbaf0a04047b3e83a0035503d900b400cb80f09800a6ef7d50062b4c70901703c1b0983a10f12108591a02d8b80f0011508c2417c6c9888e2940e45c3e1640018868d500408c247f4910542d0b4002410c064231a03f244bf038430001908f3a18068,
0x1ab4719898044090b84c0701f3e41a0c8580bc09002670490f0c8000140608c120701f3e41a3a0b60a8f529e2a2e8a80d11a0bc004935100c6904c2409b2166c343268c038cc0a8001a4c108c242eca8468ce0d00a29ccc0541c00023090b3070580241f3e41a39ea1af8ba2a015468a70d0090030f0902607ebe32d9c054a78509507c00a840a092e44601f3396e2a01f000600b8cb330a01e8b21fc28000cd374f139e67026a1af8090001c08c28c48b52108b4042a3e42f0c44940885311080700007c23090266b02a254210342a000c1334dc08c24098bba8ca8469520d0d155028000693210308c2403c26050dc2c0b13806b1bc080a01b0c85b0e91b1605d6dc3b256a3294d03e0c3178f4266910200014c56349211c83a0035506424ce8a42cc3c198672f058af0a04715e22c32001030642303c3a3e41a2b8433acec,
0x4781c00062c4311d502304a028ac4725421398e39f81c00014370dd4a40f098b007c1cc4b511a0b534c01080660cc7c0b01a3e48200400448120982d094f9068ae0b07c1102085106324200002404826094e50842225425000ae0bc250030f36cec4a419090280040a2644b2c91809c3f2108509449551020c4e50d40100023070340a41d0041c0006800826304ae509304c88d2a52c3300ab10340006f2c529090260b41c07c2919868305122b9320bc2065d063261411095aaafd2e41c0020b090120992c139fe65c212542f00129064230902607c1d34444a8ccd0f83f250a84682f398290d8a50a4000ac06090265a40ad6c2f0005c17f570080301929090092f4eb448d60fa8982e2ba14a52b12b07c0008c0f0041d178680a2a1264c12b84b5e8833d02511c1c0008122755004062c85cac801000190900fceb3e18068,
0x100d41840c0704c3a10f56d973c80e054c003000d50b53710808c2403c26a8cd3c88d7a98c50ac272150e200fe07000336a3a9c0b3702e1301f06800d441908c2430c1314c54348a83c03f4a04e2490704c009d710c440406330254cda8cdc0b84c3a0fb2d91304c1300018064230900f09b3acf860d1c0b19898044090ec3c036bca84cb37ca86729a9d4580c8b328e7a5780d000240996e294952a2a73344035c090006a10819ce80500012024eb3b0420042e130051a0203e41a3a0b60702a00400090120982039421088950800006824048263a1242d813c0c3d0851e65c4e080001824f064240482607c0b068b604c3da9ccd0fc942a0be028ce07000d440508c240482630c1c3e41a3a0b63ed0f04d130f8a5a10a8468ce028cb65c360140093c12068e848cb604c1f00310c44120724f068e82d92404c3d0870365c4e,
0x44090f0e53baa137ca8a68030000200c070300868002000050200500069321030980801c1a050b02c4163801305c1b9d8583b40a4cdda97808001030685d14cd24847106c00090260040d0dc3b2541a00103064240373a290b3178660ec3c328171630846d33149da1065e264b22144505c00bd80440c24174524d4716a8170005019c19ce8641b52804c0006c0d0380001c0c3e40d003570041e0300005c0101c00d535508c24098080040506c0d030631b06e3b40a038601a0cc0699e3481301e5e1dc7412401000120682e130e80c858490b648c7d0680037129060e9160cfa8ce206800711c5a8b5404281060002f8c20643f04c001b01808c2409876042a23a4f30f058168cf25439a8d6d5d8dc3a0fb2752703800a6c0608c2404c601a00c14c54348a845645028ccb783e353123080c0027506024098a52543e06b12,
0x8c240680401c0100b122a121b78c51000100024048260340e0140200c0602c04348dc060e138c3c33ea3254020000c0200130468004000200b0040a3300700354d5c23090120980101c0d068050080903c040501d1d8162bd8b4d2a81e8870c27a59c8a004000102e130240482601c0c0381a0080903cfbae4b63f07c49b2121004000030186c03c0000c063b40b000120980101c0c0381a020050080b18068305093bd750182e1310f2d87c1f8440e15b3d4a601800d44b53700d06805008030256c01a629d4521cd141244a26c0600006090260381a254a5102a331521738060035108c24098010300e020050080930cf71d81011c0b254960e0a85b415ae906a891615cea02c000900d0140200e629d4d241ca82480b0001201c1a00e7602400064240480f0300d038080173acfb4702c601a098
]
private def chunks_a : List Nat := List.flatten [chunks_a_0]
private lemma autL_ok_a : autsL_a.all (checkAuto 6 3136) = true := by decide +kernel
private lemma autG_ok_a : autsG_a.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_a : specs_a.all (fun sp => decide (sp.1 < autsL_a.length) && decide (sp.2.1 < autsG_a.length)) = true := by decide +kernel
private def checkFinal_a (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF_a ++ sega2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final_a : checkFinal_a 10 10 1023 255 540 47 0x98400000000000000000000000000000003000000000130000000000040000000000000000000000000000000040000100000000000000004000010000000004100003400000000004000010000040000d04000000206728ef61204000000000000000000000000000000000000000410000000000070450014000000050370089060000050000023201004050800003820004040d00042000000000200008840000010000000000000000000042020f0483214402001a8247424400000a00009024000002400095e0006010090c0001039205a2020004cfdbfcdec6000c21280a0400000000600a0e60000c24200006c000000000100690000a020e200004207e2000a0000063000a04cc0d0c16200020840102021040c5b2994e42765feff2cf6efc36c0400830bf81003064fffb874e9dff05872bc70e9400 chunks_a = true := by
  decide +kernel
private lemma glue_all_a (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF_a, validCl a cl) → ∀ cl ∈ sega2, validCl a cl)
    (rows : Fin 6 → Fin 16 → Bool) : HasClique 6 3136 rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit 6 3136 rows
  apply hlift
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < 6 * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin 6) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < 6 * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ specs_a, sp.1 < autsL_a.length ∧ sp.2.1 < autsG_a.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp spec_ok_a sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex autL_ok_a autG_ok_a specs_a (6 * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF_a, validCl aExt cl := by
    intro cl hcl
    unfold baseF_a at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hRam cl h1).1 (hRam cl h1).2 hAgree
    · exact hSym cl h2
  have hL := hS aExt hF
  have hAll : ∀ cl ∈ filterMask 0x98400000000000000000000000000000003000000000130000000000040000000000000000000000000000000040000100000000000000004000010000000004100003400000000004000010000040000d04000000206728ef61204000000000000000000000000000000000000000410000000000070450014000000050370089060000050000023201004050800003820004040d00042000000000200008840000010000000000000000000042020f0483214402001a8247424400000a00009024000002400095e0006010090c0001039205a2020004cfdbfcdec6000c21280a0400000000600a0e60000c24200006c000000000100690000a020e200004207e2000a0000063000a04cc0d0c16200020840102021040c5b2994e42765feff2cf6efc36c0400830bf81003064fffb874e9dff05872bc70e9400 baseF_a ++ sega2, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final_a
  unfold checkFinal_a at hc
  cases hload : loadTree 10 (filterMask 0x98400000000000000000000000000000003000000000130000000000040000000000000000000000000000000040000100000000000000004000010000000004100003400000000004000010000040000d04000000206728ef61204000000000000000000000000000000000000000410000000000070450014000000050370089060000050000023201004050800003820004040d00042000000000200008840000010000000000000000000042020f0483214402001a8247424400000a00009024000002400095e0006010090c0001039205a2020004cfdbfcdec6000c21280a0400000000600a0e60000c24200006c000000000100690000a020e200004207e2000a0000063000a04cc0d0c16200020840102021040c5b2994e42765feff2cf6efc36c0400830bf81003064fffb874e9dff05872bc70e9400 baseF_a ++ sega2) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc

private def autsL_b : List (List Nat) := [
[0,1,2,3,4,5],
[0,2,1,3,4,5],
[4,1,2,3,0,5],
[4,2,1,3,0,5]
]
private def autsG_b : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]
private def specs_b : List (Nat × Nat × Nat) := [
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6),(2,0,6),
(2,1,6),(2,2,6),(2,3,6),(2,4,6),(2,5,6),(2,6,6),(2,7,6),(3,0,6),(3,1,6),(3,2,6),(3,3,6),(3,4,6),(3,5,6),(3,6,6),(3,7,6)
]
private def baseF_b : List (Nat × Nat) :=
  ramseyClauses 6 6208 ++ symClausesAux 6 autsL_b autsG_b specs_b (6 * 16)
private def segb1_0 : List (Nat × Nat) := [
(0x9000900,0x300000000),
(0x10059005900,0x0),
(0x42004200,0x180000000000),
(0x82008200,0x2100000000000000),
(0x6000600,0x10100000000),
(0x104810100648100000,0x0),
(0x110404a00000,0x1000000000000000b4),
(0xa400000000,0x1000000000000000b4),
(0x10001c00000,0xa80000000000),
(0x80000008c008c00,0x100000000000000),
(0x6000600,0x101000000000000),
(0x308420401884200000,0x0),
(0x0,0x2000000000000080200000000),
(0x100000001a00000000,0x80000000000000008a),
(0x0,0x40000000000000040400000000),
(0x2021038400000000,0x1000000000000000b4),
(0x0,0x4000000000802000000000000),
(0x1002300600000000,0x800000000000000),
(0x0,0x20000000000000000000080000000000000009),
(0x400000104200000000,0x48000000000000000000),
(0x100600000000,0x48000000000000000000),
(0x1000100600000000,0x4800000000000000),
(0x11a071000000000000,0x60),
(0x820000000008c280000,0x0),
(0x11c011044200000000,0x0),
(0x11c211020200004200,0x800000000000),
(0x100600000000,0x4800000000000000),
(0x4c000000000,0x80080000000000000000),
(0x40080000000061080000,0x80000000000000000000),
(0x4c261080000,0x80000000000000000000),
(0x80108a11000000000000,0x0),
(0x0,0x40000000000000080400000000),
(0x2000010001402000,0x880010140000),
(0x200420600004200,0x800000000000000),
(0x411441000004400000,0x80000000000000000),
(0x2008600a00000000,0x800000000000000),
(0x200000600004200,0x800180000000000),
(0x8100000000008580000,0x48),
(0x300200000000,0x8800000000000000000),
(0x300000003000,0x880000000000000),
(0x40804281000000000000,0x8000000000000000000),
(0x13001000000000000,0xa000000000000000000),
(0x3001000000000000,0xa000000000000000000),
(0x103001421200000000,0x8000000000000000000),
(0x40000000408840880000,0x88),
(0x428000000000,0x18000000000000000000),
(0x4281300600000000,0x8000000000000000000),
(0xb00010000000b000,0x10000000000),
(0x2100600000000,0x4400000000000000),
(0x9003300700000000,0x400000000000),
(0xa200e00000000,0x800000000000000),
(0x8001a000000000000,0x200000000000000032),
(0x828402040000,0x20000),
(0x103001421208580000,0x48),
(0x8011800000000000,0x50000000000),
(0x120402043200,0x800080000080000),
(0xc000c0000,0x4240000000000000),
(0x8400840000,0x100000000000000094),
(0x520210286018c0000,0x8a),
(0x1a00000000,0x80000000000000009a),
(0x2400000000002400,0x810000000000),
(0x442000000000000,0xc0000000000000000000),
(0x180810100600000000,0x1400000000000000),
(0x422048200000000,0x8208400000000000),
(0x52021030403040000,0x0),
(0x2029000001840000,0x1000000000000000bd),
(0x2021200100000000,0x200000000000000000000000000000),
(0x180000100648180000,0x0),
(0x4c0000000000000,0x80080000000000000000),
(0x2402000000000000,0x81000000000000000000),
(0x10004c2000041080000,0x80000000000000000000),
(0x1000000000001c00000,0x800000000000000c8),
(0x900400040000,0x44020000),
(0x8000206090cff00,0x4010840000401080020000000001000800040300ff),
(0x402040200000000,0x81000000000000000000),
(0x0,0x8000000020000000000000003),
(0x80108a10300100000000,0x0),
(0x602000000000000,0x1010000000000000000),
(0x80110000000100000000,0x50000000000),
(0x9000000000009000,0x44020000),
(0x9413021068049880000,0x40200000002000088),
(0x80119021821000000000,0x0),
(0x112423821000000000,0x1000000000000000000),
(0x8112423868209080000,0x10000000010000000000),
(0x100240205c6090c0000,0x80000000000000ce),
(0x206010c0000,0x1000000000000000f),
(0x100000206090cf700,0x8001800040200ff),
(0x11420102020000c200,0x500000000000000),
(0x200000000000000000000000000000000000000,0x100000000000000000000000000000000100000),
(0x206090cf700,0x840000000000020000000008000800040300ff),
(0x114001044200000000,0x500000000000000),
(0x611060000012c0000,0x2000000000000000000),
(0x0,0x1000000000000000000040000000000000005),
(0x122003200300000000,0x700100000000000),
(0x100000000008180000,0x12000000000000000000),
(0x1408100000000,0x1800000000000000),
(0x10000300100000000,0xa000000000000000000),
(0x400000000010c0000,0x2010000000000000000),
(0x1000000000000000000100000000,0x800000000000000000000000000),
(0x1300100000000,0xa00000000000000),
(0x121202300208081000,0x100000004000000),
(0x2000700000007000,0x800000000000000),
(0x202060000010c0000,0x10000000000000005),
(0x84008400000,0x40040000000000000000),
(0xc00000000012c0000,0x2000000000000000000),
(0x4000004c0912c0000,0x2000000000000000000),
(0x41040000010c4100,0x400000004000000),
(0x602010c0000,0x1000000000000000f),
(0x1142810e02090cff00,0x8004100040200ef),
(0x5100000001005100,0x4000000),
(0x23203220209400000,0x0),
(0x212062622494c0000,0x80000000000000000044),
(0x23006628200000000,0x8000000000000000000),
(0x111023821241800000,0x500000000000082),
(0x1000000000049cc0000,0xc8),
(0x1100030e02090cfb00,0x200000000000000000000000008000101040300ef),
(0x308020904ff00,0x200800000401000000000000008000101000300ff),
(0x10081000100000000,0x80000000000000000000000000000000),
(0x122003282108080000,0x4000000100000000000000000020000010009),
(0x20003000300000000,0x800000000000000000000000009),
(0x0,0x2000000000000010200000000),
(0x10000202100000000,0x3000000000000000000),
(0x100000000000520000,0x200000000000000062),
(0x4c2050a0000,0x80000000000000040000),
(0x1200000000005a0000,0x48),
(0x120000005a00000000,0x48),
(0x810000008080000,0x200000020040000),
(0x8011000100000000,0x210000000000),
(0x2811300108082000,0x400000000040000),
(0x6062d0a0000,0xc0000000000000000000),
(0x20000140214020000,0x40000000000000000000),
(0x20000140604020000,0x40000000000000000000),
(0x8001903100000000,0x0),
(0x384202100000000,0x100000000000000094),
(0x6000000000006000,0x804000000000),
(0x7000200000007000,0x80000000000),
(0x2000000000000000000000000000000000000000001c2130206040ae200,0x40000000000500080000050001),
(0x82100060d02ff00,0x1000801000500ff),
(0x100060d02ff00,0x4200840000000084400000000000000800000500ff),
(0x8000000000008280000,0x12000000000000000000),
(0x30206310508280000,0x100000000000000000000000000),
(0x1200000000000a0000,0x20040048),
(0x9200800000009200,0x80000000000),
(0x280340010d0a6d00,0x300000000050011),
(0x1000100000000,0xa000a0000000000),
(0x200030000000a0000,0x10000000000000000000000000000000000009),
(0x20020000240a0000,0x1000000000000),
(0x80000001c00000,0xa000000000000000),
(0x801000008a1100000000,0x0),
(0x81008080000,0x20020040000),
(0x2c00000000,0x40000000000000006c),
(0x3881106060d0e8200,0x100000880000054),
(0x40204020000,0x810880000000),
(0x100000000000001c00000020409400000,0x40000000000020000000000100010000),
(0x1c00000010000000000,0x800800000000),
(0x18031010401049000,0x204000808000000f6),
(0x6402490c6000,0x800000000000800000c8),
(0x61a021000009400000,0x40000000000000000),
(0x1420102020000c600,0x9020000000000b0),
(0x2000340000003400,0x8000000000000),
(0x1070010386490c7900,0x800040000c9),
(0x4000000a4,0x111000000000),
(0x80000000828,0x130000000000),
(0x800000000000908,0x201000000000000),
(0x800000000000908,0x401000000000000),
(0x4000000a4,0x500800000000),
(0x10000000000000000000000000000000000000000000,0x10000000000000001),
(0x60200000002,0x9),
(0x8021000100000000,0x424000000000),
(0x20000021200000000,0x10200000000000000000),
(0x4002c,0x2400000),
(0x4520000004200000000,0x10000000000),
(0x1040000018c,0x800000000000),
(0x900200020000000,0x22000004000000000200),
(0x10000000908,0x120000000000),
(0x10040000910400000000,0x20000000000000000),
(0x821000000000,0x21000000),
(0x80908000000000000,0x2010000000000000000),
(0x284,0x2802000000000000),
(0x8280900114000000000,0x201000000000000),
(0x26000000ae,0x800000000000),
(0x8120000200a88500000,0xa000),
(0x60000120600000006,0x200),
(0x300100000000,0xa00000000000000),
(0x142000001d2,0x200000000000),
(0x6000600,0x9000000000000),
(0x200000212,0x102000000000),
(0xa0000001a0000000a,0x20000000000000002000),
(0x200000206,0x280000000000),
(0x2400000000802c0000,0x8008),
(0x9180808,0x20),
(0x280000000028280028,0x0),
(0x940,0x220000000000),
(0x1800000000041c00000,0x200000000000000000),
(0x40080000000061180000,0x0),
(0x41184008,0x20),
(0x602,0x101000000000000),
(0x10849080000,0x400000000),
(0x600001206,0x2000000000),
(0x9080008,0x201),
(0x200000602,0x100800000000),
(0x2a000004aa,0x100000002100),
(0x108000009080206,0x1000000000000),
(0xa0000201e00000000,0x0),
(0x8500002021018404a4,0x20000000010000000000),
(0x41c000000180,0x20),
(0x880088000682,0x9000000000000),
(0x8000000680,0x100800000000),
(0x40800000438100000000,0x0),
(0x20000000000c200000,0x40000000000000004c00),
(0xc400000,0x40200000000000004c00),
(0x10001000100000,0x20000000000000002000),
(0x100010001000000,0x10000000000000001),
(0x110011040000,0x4000000000000000000000000000000000),
(0x90009080606,0x1000000000000),
(0x41080008,0x8401),
(0x100880001080686,0x1000000820000),
(0x41c00180,0x20),
(0x90009000000,0x201),
(0x680,0x100800000000),
(0x212,0x121000000000000),
(0x2800000000046800000,0x4400),
(0xc00000000000c00,0x50000000),
(0x2000000828,0x108000000000),
(0xc00000000000c00,0x500000000000),
(0x828,0x12000000),
(0x4a0,0x10100000),
(0x4420000000200000000,0xc00000000000),
(0x20600000000,0x801000000000000),
(0x20000004a0,0x800800000000),
(0x40000000011040000,0x2200000000000000000),
(0x20000000e00000000,0x1000000000000000d),
(0x60000100600000006,0x800000000000000080),
(0x24000080a400000000,0x8080),
(0x400060006,0x1000000000000000000000000000000000),
(0x600003206,0x410000000001),
(0x21000000a100000000,0x200000000000000000000000000000000),
(0x80000042800000,0x60000000000000),
(0x21000080a100000000,0x8080),
(0x10000,0x0),
(0x808000009180000,0x20000000000000),
(0x100491040000,0x40000000000),
(0x10c0000,0x401000000000000),
(0x1000100010000000,0x2000000000000000200),
(0x4000000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000004000000000),
(0x200000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000002000000000),
(0x10000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000001000000000),
(0x800000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000800000000),
(0x40000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000000400000000),
(0x2000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000200000000),
(0x400000000000000000000000000000000000000000000000000,0x200000000000000000000000000000000000000000000400000),
(0x20000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000200000),
(0x1000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000100000),
(0x80000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000080000),
(0x40000000000000000000000000000000000000000,0x20000000000000000000000000000004000000000),
(0x2000000000000000000000000000000000000000,0x1000000000000000000000000000002000000000),
(0x100000000000000000000000000000000000000,0x80000000000000000000000000001000000000),
(0x400000000000000000000000000000000000,0x200000000000000000000000000400000000),
(0x80000000000000000000000000000000,0x40000000000000000000000000800000),
(0x2000000000000000000000000,0x1000000000000000000020000),
(0x0,0x40100000000000004000000),
(0x0,0x20100000000000002000000),
(0x0,0x900000000000000080000),
(0x0,0x500000000000000040000),
(0x0,0x300000000000000020000),
(0x0,0x10100000000000001000000),
(0x0,0x80100000000000008000000),
(0x81124030c020000,0x20000000000000000000000000000000000040000),
(0x801300108080000,0x100000000000000300000000000000),
(0x8811000108080000,0x84000000000000000000000000040800000000),
(0x800000000000000000000000000000000000000000,0x400000000000000000000000000000008000000000),
(0x0,0x2080000),
(0x0,0x3000000),
(0x0,0xa000000),
(0x0,0x4040000),
(0x0,0x8040000),
(0x8000000000000000000000000000000000000,0x4000000000000000000000000000800000000),
(0x4000000000000000000000000000000,0x2000000000000000000000000400000),
(0x200000000000000000000000000000,0x100000000000000000000000200000),
(0x10000000000000000000000000000,0x8000000000000000000000100000),
(0xc019800100088000,0x80000000000000000000000000000000020000),
(0x0,0x8020000),
(0x0,0x4080000),
(0x0,0x5000000),
(0x0,0x1020000),
(0x9080000,0x201),
(0x80000008d080800,0x89),
(0x8001922100008200,0x0),
(0x800000009080000,0x8400000000000000),
(0x8011000000000000,0x50000000000),
(0x8000900400000000,0x410000000000000),
(0x10c00000008,0x401),
(0x110011000000,0x30),
(0x8001902100000000,0x200000000000000),
(0x9080800,0x401),
(0x8001d001c0000000,0x40000000000c000),
(0x10401800000000,0x1400000000000000),
(0x102a002000284,0x100080000000000),
(0x12021000000000000,0x2000000000000002220),
(0x10000000000212,0x120000000000000),
(0x428002000000,0x80020000),
(0x102a102000204,0x100080000800001),
(0x8000920000000200,0x800000000000088),
(0xc000e02,0x8100000002040004),
(0x4100000041880000,0x8000000000000000),
(0x2420000004000000,0x2440000),
(0x100200001002,0x880000000000000),
(0x21200000200,0x121),
(0x8001508000000000,0x800040800000000),
(0x421000000200,0x1020),
(0x418001000000,0x80020000),
(0x8001408000000000,0x800040800000000),
(0x1000000000003002,0x880000000000000),
(0x820400000200,0x2040),
(0x1000000000001602,0xc800000000000000),
(0x110001400000,0xa80000080000),
(0x1408100000000,0x802000000000000),
(0x40016091000000000000,0x0),
(0xe000e000000,0x10000000000000401),
(0xe000000000000,0x1000000000000000e0000),
(0x40030010e000e000000,0x0),
(0x0,0x40000000000000000000000000050000000000000001),
(0x82089080900,0x40002000000),
(0x80009080000,0x40300000000),
(0x41800100,0x1028),
(0x820400000602,0xc800000000000000),
(0x2120a100000000,0x800000000000000),
(0x602,0x100000000060100020000),
(0x100200003042,0x20000000000),
(0x42800000,0x1800000000000000),
(0x8001000000,0x840080020000),
(0x2402,0x800000000000a40200000000),
(0x400000026002600,0x800000000000000),
(0x1001b00101c00000,0x0),
(0x1000910400002402,0x4800000000000000),
(0x8100a100000000,0x200000000000000000000000000000),
(0x1001b04100000000,0x0),
(0x1001904160080000,0x0),
(0x1001b00111400000,0x0),
(0x286010001000204,0x2000000000000001),
(0x11c0000000000140,0x8),
(0x1001b00101400000,0x80000),
(0x1801300109080000,0x2200800000040000),
(0xd400840,0x1),
(0x10000000000000000000000000000000000000000008a11400840000000,0x1400000000008001),
(0x10021002100000000,0x800000000000000000000000000000),
(0x810000088500000,0x2000000000000000),
(0x4a000000000,0x1010000000000000),
(0x81024a00c200000,0x2000000000060000),
(0x1030010a100a100000,0x0),
(0x2180a9002800000000,0x0),
(0x80000041800000,0x8400000000000000),
(0x882008000000,0x40020000),
(0x20000000000000000001001920100000600,0xc800200000000001),
(0x3000300042104200,0x80020),
(0x1001320600000000,0x8000800000000000000),
(0x10c00000000,0x401),
(0x202800080000,0x2440000),
(0x80000000000000004380000041080600,0x1000000000000001),
(0x4011000100000000,0x40400000000),
(0x2200210021000210,0x400000000000100),
(0x401800000000,0x1400000000000000),
(0x184000000000080,0x401),
(0x1001300100000000,0x28800000000),
(0x1000000000000,0x2100050000000000),
(0x8800000009000000,0x200000040060000),
(0x800000009400000,0x2200000000000000),
(0x428000000000,0x1800000000000000),
(0x84009500000,0x2000000000),
(0x80009080000,0x40100000000),
(0x80009080000,0x840000000000),
(0x1000000490049000000,0x10000000000000000000),
(0x21a021000000000000,0x1000000000000000000),
(0x212,0x120000000000000),
(0x200021200000000,0x120000000000000),
(0x421200000210,0x20),
(0x2020000004280000,0x8000000000440000),
(0x2020000024280000,0x1000000000000000),
(0x5200000000,0x200000000000000072),
(0x800000028400000000,0x20400000000000000000),
(0x41080000,0x84000000000000000000),
(0x2000000421000000000,0x14000000000000000000),
(0x3001429600000000,0x8000000000000000090),
(0x800021288200000,0x500000000000000),
(0x200002402,0x810000000000),
(0x120000005a00000000,0x2000000000000000000),
(0x11c001400000,0x80000),
(0x104200000000,0x4020),
(0x1c009080900,0x8000),
(0x8d080810,0x20040001),
(0x114000000000,0x221),
(0x200a00000000,0x8080),
(0x1000114000000000,0x220000000000000),
(0x1002104600000000,0x2000000000000000),
(0x2000000028400000000,0x100000000000000094),
(0x100000000000,0xa00080400000000),
(0x6000420400004200,0x88800000040),
(0x20086008600,0x10000000000),
(0x82000000d000000,0x300000040060000),
(0x80002128c200000,0x300000000000000)
]
private def segb1_1 : List (Nat × Nat) := [
(0x100000d000800,0x60021),
(0x2001202100000000,0x200000000000000000000000000000),
(0x1485100000840,0x8000000000100001),
(0x1104000000000000,0x4401),
(0x1485100000840,0x50000100001),
(0x800030018a008a000000,0x0),
(0x30019e110e000000,0x8401),
(0x70019a104b004000,0x80000000008e8000),
(0x710088104b004200,0x800000000068001),
(0x6000000065000400,0x8000800000000000c000),
(0x9004822411400000,0x0),
(0x1003300000000000,0xa00080000000000),
(0x601840080000,0x40000),
(0x6000000040080000,0x1400000000040000),
(0x4000240044082400,0x1000000000040000),
(0x8800000009488204,0x410000000000000),
(0x4200000a424,0x90000000000),
(0x9001100000000000,0x50000000000),
(0x12005a00000000,0x200000000000000),
(0x2000690069000000,0x800000000000100),
(0x118051401800000000,0x0),
(0x1000b0000000b0000000,0x1000000000000000000),
(0x410041000000,0x8400000000000000),
(0x42143c0000006a4,0x40000804141),
(0x4001408100000000,0x80000000000000000000000000000000),
(0x4000000041080000,0x8400000000000000),
(0x10b000d000a20,0x60001),
(0x20003400401834000000,0x0),
(0x2000200020000000,0x1000000000000000100),
(0x40002021430043000000,0x0),
(0x1000110011000100,0x40000000000000004000),
(0x1000100010000000,0x40000000000000004000),
(0x1900110649000800,0x400000000200000),
(0x4810100648100800,0x1000000000000000100),
(0x3001100000000000,0x80400000000),
(0x10041080000,0x140000000000),
(0xd080c00,0x1200000000060000),
(0x400000000002420,0x300000000000000),
(0x200820041080200,0x1400000000000040),
(0x110019080900,0x80),
(0x102000d000a20,0x60001),
(0x2000200020000000,0x2000000000000000200),
(0x9006000000001004,0x80),
(0x4000400040000000,0x4000000000000000400),
(0x460046000000,0x100010280000),
(0x19001000000000000,0x44000000000000000000),
(0x2019001460046000000,0x0),
(0x1000000051000100,0x8400000000000400),
(0x8000800080000000,0x4000000000000000400),
(0x20013021000000000000,0x2000000000000000000),
(0x400000004c0000e,0xc800000000000000),
(0x9200900442100000,0x400000000000000),
(0x900400000004,0x4400),
(0x10001001100000000,0x20000000000000000000000000000),
(0x400000006008,0x804000000000),
(0x1000000011400000,0x220000000000000),
(0x80015001044200000000,0x4000500000000000000),
(0x800000009200920,0x200000000000000),
(0x8200820,0x400200000000),
(0x80000000000000004380000006004108,0x1000000000000001),
(0x1000b1000000b1000000,0x0),
(0x2040000028600000000,0x80000000000000000000),
(0xc00000000000d400800,0x40000000000000004001),
(0x1000000000000000000000000000000000,0x100000000),
(0x0,0x80000000000000000000000000000000000040800000000),
(0x0,0x800000000000000040800000000),
(0x0,0x80000000000000000000000000000000000020800000000),
(0x0,0x800000000000000020800000000),
(0x0,0x4000000000000000000000000000000000040400000000),
(0x0,0x1000000000000208000000000000),
(0x0,0x1000000000000000000000000000000000000000000208000000000000),
(0x0,0x1000000000000408000000000000),
(0x0,0x100000000000000000000000000000000408000000000000),
(0x0,0x1000000000000000000000000000000000000000000408000000000000),
(0x0,0x40000000000000000000802000000000000),
(0x0,0x40000000000000000000102000000000000),
(0x0,0x4000000000000000000000000000000000000000102000000000000),
(0x0,0x8000000000000000000000000000000804000000000000),
(0x0,0x800000000000000000000404000000000000),
(0x0,0x1000000000000000008040000000000000000),
(0x0,0x4000000800000000000000080000),
(0x0,0x4000000000000000000000000000000000000800000000000000080000),
(0x0,0x10000200000000000000020000),
(0x0,0x1000000000000000000000000200000000000000020000),
(0x2000000000000000000000000000001,0x0),
(0x8000000000000000000000000000000000000000000000000000000001,0x0),
(0x200000000000000000000000000000000000000000000000000,0x400000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000000,0x400000000000000000),
(0x100000000000000000000000000000000000000000000000000000000000,0x200000000000000000),
(0x10000000000000000000000000000000000000000000000000,0x200000000000000000),
(0x800000000000000000000000000000000000000000000000,0x100000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000,0x100000000000000000),
(0x400000000000000000000000000000000000000000000000000000000,0x80000000000000000),
(0x40000000000000000000000000000000000000000000000,0x80000000000000000),
(0x20000000000000000000000000000000000000000000000000000000,0x40000000000000000),
(0x1000000000000000000000000000000000000000000000000000000,0x20000000000000000),
(0x10000000000000000000000000000000000000000000,0x10000000000000000),
(0x40000000000000000000000000000000,0x80),
(0x400000000000000000000000000000000000000000,0x80),
(0x2000000000000000000000000000000,0x40),
(0x20000000000000000000000000000000000000000,0x40),
(0x100000000000000000000000000000,0x20),
(0x1000000000000000000000000000000000000000,0x20),
(0x8000000000000000000000000000,0x10),
(0x80000000000000000000000000000000000000,0x10),
(0x0,0x208),
(0x0,0x408),
(0x400000000000000000000000000,0x8),
(0x4000000000000000000000000000000000000,0x8),
(0x0,0x404),
(0x0,0x804),
(0x200000000000000000000000000000000000,0x4),
(0x0,0x102),
(0x0,0x802),
(0x1000000000000000000000000,0x2),
(0x10000000000000000000000000000000000,0x2),
(0x10e210e000000,0x100000000000000000000000000401),
(0x900400000000,0x44000000000000000000),
(0xd0000000d00000,0x20000000000000002040),
(0x120000005a0000,0x200000000000000),
(0x6001400000000000,0x80400000000),
(0x3401802104021104,0x4a00000000040000),
(0x1802100000000,0x102000000000000),
(0x4108,0x8400000000000000),
(0x1800000000000,0x500050000000000),
(0x6020200,0x101),
(0x11c20006000600,0x400050000000000),
(0x1001800141080000,0x400440000000000),
(0x41080000,0x8400000000000000),
(0x2400000004020000,0x100000002440000),
(0x401800124020000,0x100000000000000300000000000000),
(0x2180a100000000,0x8000000000000),
(0x2001802124020000,0x300000000000000),
(0x1202111400000,0xa00000000000000),
(0x40000010420000,0x4800000000000000),
(0x2020000000002020,0x11000000000),
(0x94260c420000,0x40000000000000000000),
(0x1041800111420000,0x400000000000000),
(0x8800000009080920,0x200000000000040),
(0x1101401100000000,0x400000000004401),
(0x2401c21104020200,0x800000000140401),
(0x26581821126024308,0x200000000040401),
(0x4001c21100000200,0x100002),
(0x821000000200,0x2100),
(0x20006020000,0x10100000000),
(0x10001002100000000,0x400000000000000000000000000000),
(0x200c600c6000000,0x0),
(0x940,0x2200000000000000),
(0x1202100001940,0x200000000000000),
(0x140000000001940,0x200000000000000),
(0x201800006020000,0x120050000000000),
(0x1000000002021,0x300000000000000),
(0x210000000020f1,0x200000000000000),
(0x4000010000000020f1,0x2000200000000000200),
(0x200821000000000,0x500000000000000),
(0x40016101000041000000,0x2000000000000000000),
(0x10041000100000000,0x2000000000000000000000000400000),
(0x10001000100000000,0x2000000000000000000000000400000),
(0x413021000009400000,0x2000000000000000000),
(0x1800024200000,0x300050000000000),
(0x828,0x1200000000000000),
(0x1202100000000,0x300000000000000),
(0x2000000000002028,0x240000000000000),
(0x201802106020000,0x100050000000000),
(0x2000000061006100000,0x410),
(0x1104000000000100,0x410),
(0x1000108000801,0x0),
(0x110a1100010000000,0x100000000000000000),
(0x9000900000000000,0x880000),
(0x20000090060c200000,0x40000000000000000000),
(0x10000004108,0x840000000000),
(0x2008110400004108,0x1600000000000020),
(0x147810e00430c,0x100000000000000100800000840401),
(0x10141810000410c,0x200800000800000),
(0x1000000000009004,0x4500000000000000),
(0x2040180c200000,0x1200000000000000),
(0x106010e000000,0x100000000000000000400200000401),
(0x1021800100000000,0x500000000000000),
(0x830008000900,0x208220000000),
(0x1101c30106024308,0x40000040000),
(0x21a02101c000000000,0x0),
(0x4200420000,0x200000000000000062),
(0x6000000000006000,0x440000),
(0x11c01190060c400000,0x0),
(0x1101910100004100,0x2000000000008),
(0x838000008080000,0x1000000),
(0xc000c00,0x5200000000000000),
(0x3002010001422000,0x880000140000),
(0x1d001400100000000,0x4000000000000000000),
(0x20000000002120000,0x21000000000000000000),
(0x0,0x100000000040000000000000005),
(0xc000c00,0x4004000000000000),
(0x20006020000,0xc00000000000),
(0x21a0a1000000000000,0x0),
(0x10001470106004108,0x100000000000),
(0x8020000000008824,0x4000000000000000),
(0x300a428022020000,0x200000),
(0x50000008520000,0x80000000000000),
(0x141850000010c,0x4800000800001),
(0x1041420002120000,0x10000000000000000000000040400240000),
(0x6000600000000000,0x440000),
(0x9001000000000000,0x40800000000),
(0x1901410400000908,0x400040000000040),
(0x103000e000a00,0x200000000040001),
(0x20000000206,0x80100000000),
(0x20002020202,0x1000000000000000000000000000000000),
(0x103000e000a00,0x40000),
(0x10000001104,0x440000000000),
(0x1040000110c,0x40000000000),
(0x1005000600000000,0x100040800000000),
(0x3001000024020000,0x100040800000000),
(0x103000e000908,0x200000000040221),
(0x10001008100000000,0x80000000000000000000000000000000),
(0x108000000004908,0x4000000000000),
(0x1141410104024108,0x20000000000000000000000000000040000000000),
(0x100103000e000928,0x200000000040601),
(0x110001400000,0x800800080000),
(0x18400000100,0x2010),
(0x8000800080000000,0x40000000000000004000),
(0x100103000e000d28,0x200000000260201),
(0x6010018460104100,0x0),
(0x100103000e020d28,0x300000000240201),
(0x10000000000010c,0x401000000000000),
(0x908,0x201000000000000),
(0x200421000000000,0x1020000000000000),
(0x200000006020000,0x101000000000000),
(0x20200000602000e,0x1000000000000),
(0x1860000030400000006,0x80000000200),
(0x41000100510c0000,0x40000000000),
(0x104110c0000,0x40000000000),
(0x21042,0x2200000),
(0x104030000006202,0x40000000000800080200000008),
(0x110e01000d080e02,0x40000000000800080a0204000c),
(0x1042000000020000,0x2200000),
(0x808000009380000,0x0),
(0x808000008080000,0x1600000001000000),
(0x110c010400000000,0x40000000000),
(0x428000000200,0x8002),
(0x30008000800,0x1000000000000),
(0x200821000000000,0x2100000000000000),
(0x2420000004000000,0x2400000),
(0x300a200200000000,0x40000000000),
(0x520000,0x200000000000000072),
(0x400000000001c00000,0x80020000000000000000),
(0x800000000000000000000000004284020400000200,0x40),
(0x100000011400000,0xc800000000000000),
(0x800000009080000,0x401000000000000),
(0x80009200920008280000,0x0),
(0x1004900100649000000,0x0),
(0x2602802100000000,0x1000000050000000000),
(0x900400040000,0x44000000),
(0x808000009080000,0x16000000),
(0x900000009000,0x44000000),
(0x200000000000000000000000000000000000000000000000001000000000000,0x100000000000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000000001000000000000,0x8000000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000000000000000000000000100000000,0x200000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000100000000,0x10000000000000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000008000000000000),
(0x100000000000000000000000000000000000000000001000000000000,0x80000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000001000000000000,0x4000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000002000000000000),
(0x4000000000000000000000000000000000000000000000100000000,0x2000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000000100000000,0x8000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000040000000000000),
(0x800000000000000000000000000000000000000000100000000,0x400000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000020000000000000),
(0x40000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000100000000,0x1000000000000000000000000000000000000000000000000),
(0x200000000000000000000000000000000000000000000000,0x100000000000000000000000000000000008000000000000),
(0x100000000000000000000000000000000000000100000000,0x80000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000001000000000000,0x400000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000,0x400000000000000000000000000000002000000000000),
(0x400000000000000000000000000000000000100000000,0x200000000000000000000000000000000000000000000),
(0x2000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000),
(0x100000000000000000000000000001000000000000,0x80000000000000000000000000000000000000000),
(0x4000000000000000000000000000000100000000,0x2000000000000000000000000000000000000000),
(0x400000000000000000000000001000000000000,0x200000000000000000000000000000000000000),
(0x200000000000000000000000000000100000000,0x100000000000000000000000000000000000000),
(0x0,0x20000000000000000000080000000000000008),
(0x10000000000000000000000000000100000000,0x8000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000,0x800000000000000000000004000000000000),
(0x1000000000000000000000001000000000000,0x800000000000000000000000000000000000),
(0x800000000000000000000000000000000000,0x400000000000000000000000000000040000),
(0x800000000000000000000000000100000000,0x400000000000000000000000000000000000),
(0x80000000000000000000000000000000000,0x40000000000000000000002000000000000),
(0x80000000000000000000001000000000000,0x40000000000000000000000000000000000),
(0x40000000000000000000000000000000000,0x20000000000000000000000000000020000),
(0x40000000000000000000000000100000000,0x20000000000000000000000000000000000),
(0x200000000000000000000000000000000,0x100000000000000000080000000000000),
(0x100000000000000000000000100000000,0x80000000000000000000000000000000),
(0x10000000000000000001000000000000,0x8000000000000000000000000000000),
(0x8000000000000000000000000000000,0x4000000000000000000004000000000),
(0x800000000000000001000000000000,0x400000000000000000000000000000),
(0x800000000000000000000000000000,0x400000000000000020000000000000),
(0x400000000000000000000000000000,0x200000000000000000002000000000),
(0x400000000000000000000100000000,0x200000000000000000000000000000),
(0x40000000000000001000000000000,0x20000000000000000000000000000),
(0x40000000000000000000000000000,0x20000000000000010000000000000),
(0x20000000000000000000100000000,0x10000000000000000000000000000),
(0x2000000000000001000000000000,0x1000000000000000000000000000),
(0x100000000000001000000000000,0x80000000000000000000000000),
(0x8000000000001000000000000,0x4000000000000000000000000),
(0x4000000000000000100000000,0x2000000000000000000000000),
(0x0,0x8010000000000000800),
(0x0,0x4010000000000000400),
(0x0,0x2010000000000000200),
(0x0,0x30000000000000002),
(0x0,0x50000000000000004),
(0x0,0x90000000000000008),
(0x4000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000010000000000000),
(0x20000000000000000000000000000000000000,0x10000000000000000000000008000000000000),
(0x8000000000000000000000100000000,0x4000000000000000000000000000000),
(0x4000000000000000000000000,0x2000000000000000200000000),
(0x400000000000000000000000000000000000000000000,0x200000000000000000000000000000000000200000000),
(0x80000000000000000100000000,0x40000000000000000000000000),
(0x80000000000000000000000000000000000000000000000100000000,0x40000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000001000000000000,0x400000000000000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000001000000000000,0x20000000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000000100000),
(0x100000000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000004000000000000),
(0x80000000000000000000000000000000000001000000000000,0x40000000000000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000001000000000000,0x2000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000100000000,0x40000000000000000000000000000000000000000),
(0x8000000000000000000000000001000000000000,0x4000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000,0x2000000000000000000000000000000000200000),
(0x20000000000000000000000001000000000000,0x10000000000000000000000000000000000000),
(0x0,0x1000000000000000000040000000000000004),
(0x0,0x80000000000000000020000000000000002),
(0x20000000000000000000000000000,0x10000000000000000001000000000),
(0x4000000000010000000000000000,0x2000000000000000000000000000),
(0x1000000000000000000000000000,0x800000000000000000800000000),
(0x10000000010000000000000000,0x8000000000000000000000000),
(0x0,0x8000000020000000000000002),
(0x0,0x1010000000000000100),
(0x4000000000000000000000000000000000,0x1000000000000000000000000200000000),
(0x0,0x100000000040000000000000004),
(0x100010001000000,0x10000000000000000),
(0x10001000100000000,0x80000000000000000000000000000000),
(0x300100000000,0xa000000000000000000),
(0x202100000000,0x3000000000000000000),
(0x8021000000008001,0x0),
(0x4420000,0xc000000000000000),
(0x2021000000002001,0x0),
(0x4081000000004001,0x0),
(0xc1000000000041,0x0),
(0x1041000000001001,0x0),
(0x100000000,0xa000a0000000000),
(0x104100001001,0x0),
(0xa100000021,0x0),
(0x202100002001,0x0),
(0x802100008001,0x0),
(0x5100000041,0x0),
(0x1c00000,0xa000000000000000),
(0x8280000,0x12000000000000000000),
(0x80110000000000000000,0x50000000000),
(0xa1000000000021,0x0),
(0x51000000000041,0x0),
(0x8011000000008001,0x0),
(0x60200000002,0x8),
(0x4420000000000000000,0xc00000000000),
(0xc20,0x500000000000),
(0x184,0x201000000000),
(0x680,0x10080000),
(0x408100000000,0x802000000000000),
(0x882000000000,0x40020000),
(0x820400000000,0x2040),
(0x114000000000,0x220000000000000),
(0x421000000000,0x1020),
(0x2001200100000000,0x200000000000000000000000000000),
(0x81008100000000,0x200000000000000000000000000000),
(0x9400000,0x2200000000000000),
(0x114000000000,0x220),
(0x418000000000,0x80020000),
(0x3002,0x880000000000000),
(0x4001400100000000,0x80000000000000000000000000000000),
(0x242000000000,0x1100000000000000000),
(0x6001000000000000,0x80400000000),
(0x421000000000,0x1020000000000000),
(0x1000000000000,0x500050000000000),
(0x2021,0x300000000000000),
(0x900400000000,0x4400),
(0x821000000000,0x2100000000000000),
(0x202100000000,0x300000000000000),
(0x900400000000,0x44000000),
(0x821000000000,0x2100),
(0x11400000,0x220000000000000),
(0x6020000,0x10100000000),
(0x6020000,0x101000000000000),
(0x6020000,0x101),
(0x2060000,0x80100000000),
(0x4108,0x840000000000),
(0x10c,0x401000000000000),
(0x1104000000000000,0x410),
(0x18400000000,0x2010),
(0x2028,0x240000000000000),
(0x206,0x80100000000)
]
private def segb1_2 : List (Nat × Nat) := [
(0x1c00000,0xa80000000000),
(0x828,0x130000000000),
(0x81000080000,0x20020040000),
(0x850,0x2004000000000000),
(0x400000001200000000,0x1200000200000000000),
(0x41080000,0x8401),
(0x21200000000,0x120000000000000),
(0x1042,0x4120000000000000),
(0x24200000,0x112000000000000),
(0x202800000000,0x2440000),
(0xa00000004,0x80000008080),
(0x20200000200,0x100000000120),
(0x21200000200,0x120),
(0x41080000,0x840200000000),
(0x4011000000000000,0x40400000000),
(0x2000000000001002,0x4800000000000010),
(0x1020800100000000,0x500000000000000),
(0x428000000000,0x800a),
(0x6008,0x804000000000),
(0x20202020000,0x10000000000000200),
(0x200000018,0x140000000020),
(0x802100000000,0x102000000000000),
(0x9004,0x4500000000000000),
(0x60007000000000000,0x1000000000000000000000000008),
(0x80000000e00000000,0x10000000000000006),
(0xe00000000,0x1000000000000000e),
(0x211020000000000,0x2000000000000050000000000),
(0x100051000000000000,0x80000000000000048),
(0x10001000002,0x200001000000000120),
(0x80200000802500000000,0x4),
(0x200001002,0x30800000004),
(0x2021000000000000,0x2000000000000002220),
(0x8800000001000000,0x200000040060000),
(0x8000920000000000,0x800000000000088),
(0x4010000000000210,0x120000000000020),
(0x3300000000000,0xa00080000000000),
(0x1602,0xc800000000000000),
(0x2000000004020000,0xc800000000040000),
(0x8000008080000,0x1600000001000000),
(0x100000000,0x1000000050000008110),
(0x60006000000,0x50000000000000200),
(0x808000008080000,0x16000000),
(0x114000044200000000,0x500000000000000),
(0x840000000001a40084,0x0),
(0x2402,0x810000000000),
(0xe000e000000,0x10000000000000400),
(0x80000000000000000200000006000420,0x1010000000000000),
(0x2000000040080000,0x1400000000040000),
(0x202111400000,0xa00000000000000),
(0x21000024200000,0x100050000000000),
(0x3000e000a00,0x40000),
(0x22048200000000,0x8208400000000000),
(0x60209400800,0x8008),
(0x60000000e00000206,0x80000000000),
(0x1000700000000,0x2000000000000000000040006),
(0x80000000d000000,0x300000040060000),
(0x40104019000000000000,0x8),
(0x910400002402,0x4800000000000000),
(0x1008100000000,0xa400800000000000),
(0x3021000100000000,0x84c0000000000),
(0x4c0000e,0xc800000000000000),
(0x180800100600000000,0x1400000000000000),
(0x1802124020000,0x300000000000000),
(0x822104020000,0x300010001000000),
(0x80029000100080000,0x1000000000000000000000020000000000000022),
(0x201002106020000,0x100050000000000),
(0x100080010000010c,0x400440000000400),
(0x1484100000840,0x50000100001),
(0x1001000100004108,0x400440000000000),
(0x2602002100000000,0x1000000050000000000),
(0x11c20006000600,0x400010000000000),
(0x1001300109080000,0x2200800000040000),
(0x800000009488204,0x410000000000000),
(0x880001080686,0x1000000820000),
(0x20000000000000000000001920100000600,0xc800200000000001),
(0x2021100124280000,0x200200000000000),
(0x1001801100000108,0x400050000000401),
(0x1001930111400602,0x40),
(0x1101801100000100,0x400040000000401),
(0x8000a8025000a0000,0x1000000000000000004),
(0x2000110400004108,0x1600000000000020),
(0x8100004001,0x0),
(0x41080000,0x840000000000),
(0x602000000020000,0x80000),
(0x2000000000000000000000000,0x20002),
(0x2000000000000000000000001,0x20000),
(0x40000000000000000000000000,0x40004),
(0x40000000000000000000000001,0x40000),
(0x800000000000000000000000000,0x80008),
(0x800000000000000000000000001,0x80000),
(0x10000000000000000000000000000,0x100010),
(0x10000000000000000000000000001,0x100000),
(0x200000000000000000000000000000,0x200020),
(0x200000000000000000000000000001,0x200000),
(0x4000000000000000000000000000000,0x400040),
(0x4000000000000000000000000000001,0x400000),
(0x80000000000000000000000000000000,0x800080),
(0x80000000000000000000000000000001,0x800000),
(0x20000000000000000000000000000000000,0x200000002),
(0x20000000000000000000000000000000001,0x200000000),
(0x400000000000000000000000000000000000,0x400000004),
(0x400000000000000000000000000000000001,0x400000000),
(0x100010000000000000000,0x1000000000000000400000000000000000000),
(0x8000000000000000000000000000000000000,0x800000008),
(0x100000000000000000000000000000000000000,0x1000000010),
(0x2000000000000000000000000000000000000000,0x2000000020),
(0x2000000000000000000000000000000000000001,0x2000000000),
(0x100010000000000000000,0x8000000000000000002000000000000000000000),
(0x40000000000000000000000000000000000000000,0x4000000040),
(0x40000000000000000000000000000000000000001,0x4000000000),
(0x800000000000000000000000000000000000000000,0x8000000080),
(0x800000000000000000000000000000000000000001,0x8000000000),
(0x200000000000000000000000000000000000000000000,0x20000000000020000),
(0x4000000000000000000000000000000000000000000001,0x40000),
(0x4000000000000000000000000000000000000000000000,0x40000000000040000),
(0x80000000000000000000000000000000000000000000001,0x80000),
(0x80000000000000000000000000000000000000000000000,0x80000000000080000),
(0x1000000000000000000000000000000000000000000000000,0x100000000000100000),
(0x20000000000000000000000000000000000000000000000000,0x200000000000200000),
(0x100010000000000000000,0x80000000000000000000000000002000000000000000000000),
(0x400000000000000000000000000000000000000000000000000,0x400000000000400000),
(0x8000000000000000000000000000000000000000000000000000,0x800000000000800000),
(0x2000000000000000000000000000000000000000000000000000000,0x20000000200000000),
(0x40000000000000000000000000000000000000000000000000000000,0x40000000400000000),
(0x800000000000000000000000000000000000000000000000000000001,0x800000000),
(0x800000000000000000000000000000000000000000000000000000000,0x80000000800000000),
(0x10000000000000000000000000000000000000000000000000000000000,0x100000001000000000),
(0x200000000000000000000000000000000000000000000000000000000000,0x200000002000000000),
(0x100010000000000000000,0x800000000000000000000000000000000000002000000000000000000000),
(0x4000000000000000000000000000000000000000000000000000000000000,0x400000004000000000),
(0x80000000000000000000000000000000000000000000000000000000000000,0x800000008000000000),
(0x20000,0x300000000),
(0x2000000000000000000000000000000000,0x300000000),
(0x10000000000000000,0x40000000000000000020002000000000000),
(0x10001000000000000,0x40000000000000000020000000000000000),
(0x100010001000000000000,0x40000000000000200000000000000000000),
(0x40000,0x700020000),
(0x200060000,0x500000000),
(0x6,0x10000000000000000000000000040000000000000000),
(0x0,0xa000a0000000000),
(0x0,0x500050000000000),
(0x2001,0x300000000000000),
(0x40000,0x700000000),
(0x60000,0x500000000),
(0x908000000000000,0x2010000000000000000),
(0x4000000000000210,0x120000000000020),
(0x2300000000000,0xa00080000000000),
(0x1001200000000000,0x28800000000),
(0x4020000,0xc100000002000000),
(0x8080000,0x1600000001000000),
(0x808,0x1600000000000100),
(0x4020000,0xc10000040000),
(0x1000000000800,0x60021),
(0x0,0x1000000050000008110),
(0x801000008a0000000000,0x50000000000),
(0x1000004000800,0x60020),
(0x1200000210,0x102000000020),
(0x30000008080000,0x1200000001000000),
(0x8280000114000000000,0x201000000000000),
(0x1000500000000,0x2000000000000000000040006),
(0x800000005000000,0x300000040060000),
(0x809000800,0x228000000020),
(0x1000006020000,0x120050000000000),
(0x20000080a03,0x80000020000),
(0x802124020000,0x300000000000000),
(0x822100020000,0x300010001000000),
(0x201002006020000,0x100050000000000),
(0x1000000001104,0x4400050000000000),
(0xe02,0x8100000002040004),
(0x80000000000000000200000041080600,0x8002000000000001),
(0x1001801100000100,0x400050000000401),
(0x100080110000010c,0x400050000000401),
(0x1000108000001c80000,0xc8),
(0x2048206000000000000,0x1000000000000000000),
(0x6000600000000000,0x44),
(0x902400008004,0x10),
(0x104100000000,0x80000000000001048),
(0x9004800000000000,0x440000000000),
(0x40004300202143000000,0x0),
(0x1140000001400000,0xa000000000080000),
(0xa001800000000,0x1400080000000000),
(0x8284000000000204,0x8),
(0x4180000000000000,0x80020000000000000000),
(0x883088000000,0x1000000),
(0x83808080000,0x1000000),
(0x4000c2000000c20000,0x82),
(0x10c900441080000,0x400000000000000),
(0x4300202143000200,0x40000000000000004),
(0x4080408000000000,0x8020000000000000000),
(0x242004000000,0x1100000),
(0x900090000000,0x88),
(0x40304202103040000,0x0),
(0x600060000c000c00,0x40004),
(0x2300200000000,0x880000000000000),
(0x10e00000000000c,0x0),
(0x244200000402,0x4),
(0xa0000000a0000,0x80000000000000008a),
(0x882000000800,0x4002),
(0x80010000902100000000,0x50000000000),
(0x48306202101040000,0x0),
(0xc000c00,0x2004006),
(0x10000600100000000,0x8040000000000000000),
(0x1000000100609480000,0x800200c8),
(0x6020602000002000,0x40),
(0x1404280000019400000,0x0),
(0x402000004020000,0x8108000002000000),
(0x4000400c400c00,0x2000000000000000200),
(0xd000c00,0x40060200),
(0x4100882001000900,0x20002),
(0x2004600900446000000,0x0),
(0x104200000002,0x220),
(0x10010000304100000000,0x80000000000000000000),
(0xc000c000c0000000,0x0),
(0x600800000000,0x8040000000000000),
(0x900090000000,0x44000000000000000000),
(0x600000000000c,0x401000000000000),
(0x8000800,0x2000401),
(0x10000184108400800,0x2000000000000000200),
(0x1002200200000000,0x8880040000000000),
(0x20002000200000,0x2000000000000000200),
(0x202100000000,0x2000000000000002220),
(0x10000401100000000,0x4040000000000000000),
(0x1000100010000000,0x4000000000000000400),
(0x4300202143000100,0x4000000000000000400),
(0x10010000304100000000,0x2000000000000000000),
(0x8400000085800000808,0x4000000000000000400),
(0x180210000000000004108,0x200000000000000000800000000000000000c10000000000),
(0x202100000000,0x300),
(0x602000004000000,0x1000000),
(0x801100000000,0x500),
(0x20230000080a,0x2000000130000000200),
(0x10000202100000000,0x2400000000000000000),
(0x10000618100000108,0x4000000840000000401),
(0x606110007001106,0x800000000080000),
(0x180518001000000,0x400000000080000),
(0x104118400000000,0x800000000000000),
(0x418000000100,0x8002),
(0x10000310111000000,0x2000000000000001200),
(0x10000300109280000,0x2000000020002000000),
(0x210c212000000000000,0x0),
(0x800484401104840000,0x4),
(0x402000000000402,0x8108000000000200),
(0x310111000100,0x2000000000000000200),
(0x60601000c000c00,0x800060000000000),
(0x104010400000000,0x2010000000000000004),
(0x808,0x160000000100),
(0x10c010000000000,0x40100000000),
(0xc000800,0x801000000000000),
(0x8a0030018a000800,0x4000000000000000400),
(0x41800100,0x8002),
(0x600000006000000,0x10000000000000600),
(0x902400008004,0x200),
(0x4000e0030010e000000,0x0),
(0xc0040000c000000,0x40000040000800a0400),
(0x1040000000000000000018c,0x880000),
(0x10000b04100008000,0x84000000000000880400),
(0x40010000903100008004,0x4000000040000000410),
(0x4002c0000002c000000,0x2000000000000000000),
(0x821002000000,0x20880000),
(0x10000902500000004,0x4000000050000000600),
(0x80010000900100000000,0x4000000050000000000),
(0xa10000000000000000,0x90200000000),
(0x10000b10100000104,0x4000000460000000401),
(0x910111000100,0x4000000000000000400),
(0x3020a3041020a0000,0x0),
(0x5080500041000000,0x8400000000080000),
(0x52000000000002,0x2004),
(0x0,0x200000902000000a2),
(0xc0040000c000000,0x400800a000000040400),
(0x100010001000000,0x4000000000000000400),
(0x200024020000,0x810000000000),
(0x200000000200a0000,0x80800000000000000000),
(0x100490060000,0x10000000000),
(0x4c0004000000000,0x800800000000),
(0x10180600100000000,0x84000004000000000000),
(0x8001000011050000010c,0x4000000040000000400),
(0xf0071018e08090c,0x400000a000000000400),
(0x580254024020000,0x4080000000000),
(0x680c28006000000,0x2000000080000),
(0x200020002000000,0x1000000000000000100),
(0x30c020002000000,0x100),
(0x1110cc01100000000,0x4000000000000000000),
(0x11940202109000000,0x2000000000000000000),
(0x800000000004c00000,0x40040000000000000000),
(0x1001900000019000000,0x40000000000000000000),
(0x20000000000000000000000000000000000000000086008240a0900,0x80200010080000008),
(0x902480040000,0x100000),
(0x80000000000000000000000000000000000000000090830060d000c0a,0x1400000000020100),
(0x120000005a,0x20000000000),
(0x242000000c02,0x110),
(0xe,0x1000000000000000e0000),
(0x4c004000000,0x800a0000),
(0x202100000000,0x1000000000000002120),
(0x80000000000000000000000000000000000000000490cb0270900800c,0x2100),
(0x421000004e000e00,0x1000002),
(0x400000004300000000004300,0x30000000000),
(0x201a000a0000,0x1000000),
(0x4c000000400,0x8008),
(0x141c0b02320020000,0x50000000000),
(0x90c000006020000,0x1000000000000000e),
(0x240006000600,0x81080010),
(0x184000000000100,0x2010),
(0x1184000000000104,0x8),
(0x818300200000000,0x800000000000000098),
(0x184242000000000,0x100000000000000094),
(0x10c000002060000,0x1000000000000000e),
(0x10000702100000000,0x80800000000000000000),
(0x4280000000000200,0x8002),
(0xc000c000000000,0x800000000000000c8),
(0x42100200,0x1022),
(0x1184000001040000,0x80000),
(0x200000442,0xc10000000000),
(0x80000200a00000000,0x81000000000000000000),
(0x40004088000040880000,0x88),
(0x4000000,0x1000101),
(0xc000800,0x1000000000000),
(0x82000000c00,0x10000004002),
(0x10042800000090c0900,0x220000c),
(0x10800000000490c0000,0x0),
(0x6060800090c0f00,0x80002000400000b),
(0x606300002040600,0x90001000400000a),
(0x682b021090c0600,0x7000600000a),
(0x2000200009000900,0x40000000002002004),
(0x6063001090c0f00,0x8000b000400000b),
(0x510041081100,0x20000000004),
(0x6863101090c0f00,0x9000a000600000a),
(0x4420602000000000000,0x1000004000000000000),
(0x140000000000000007,0x10000000001000000080100000100),
(0x1000904600109040000,0x0),
(0x18804600188040800,0x1000000000000000100),
(0x9080808,0x16000000),
(0x900302109000000,0x2000000000000000000),
(0x800000088200000,0x4002000000000000),
(0x4000400040000000,0x10000000000000001000),
(0xb500100091002400,0x0),
(0x8904600189040800,0x100),
(0xf042001090c0e0a,0xa080004000104),
(0x980000049000000,0x40000a0000000),
(0x5300300153000200,0x20000000000),
(0xf002001090c0e0a,0xe0a0004000104),
(0x221000002202,0x88000000080),
(0x4b80029108040202,0xd0004008101),
(0x10000002021492c0900,0x8000082000088),
(0x9004000000040000,0x44000000),
(0x5210500042000000,0x4000000),
(0xc00000041800d00,0x400000000000100c),
(0x1006100000000000,0x480000000000),
(0x8800000088300000,0x100000000000000),
(0x10000a02100000000,0x400000000000000060),
(0x4e00000042100e00,0x100000000000002),
(0x2c0000,0x40000000000000006c),
(0x49040980,0xa0000000),
(0x9e02300171088800,0x4000000001008),
(0x300031041100,0x10),
(0x8080c6001080c0000,0x0),
(0x5a001200000000,0x20000000000),
(0x280104102800000,0x800000000000000c8),
(0xe020001090c0f00,0x1000a000400000b),
(0xa602b21009000f00,0x100010002000008),
(0x340000001402,0xc80000000000),
(0x210000a02100000000,0x1000000000000000000),
(0x800000008a00000000008a00,0xa0000000000),
(0x8a00000008008a00,0x400000000000a0004000000),
(0xf000001090c0e02,0xa0a0004000109),
(0x8000800,0x1000000000000),
(0x8001000000008001,0x100000000000000),
(0x8001002100000000,0x100050000000000),
(0x80000000828,0x120000000000),
(0x2402000000000000,0x830000000000),
(0x3001100000000000,0x30000000000),
(0x80000000000000000300000006004108,0x1800000000000001),
(0x0,0x300030000000000),
(0x100000000000000000000008011900100004008,0x400000000000000),
(0x42000002ca000000000,0x0),
(0x800000000000000000000000004001600100000204,0x802000000000000),
(0x8001802100000000,0x1000050000000000),
(0x800000000000000000000000000081004100000104,0xa800000000000000),
(0x1000000000000000000000000000000000000000008c019800180000000,0x4000),
(0x80000200a,0x808000000000),
(0x4000c100c1000000,0x400000000000000),
(0x2442000004020000,0x40000),
(0x1001006490049000000,0x0),
(0x1a001001100000000,0x1000700000000000000),
(0x1000000590059000000,0x0),
(0x9200082882000600,0x1000000000000080108),
(0x890009008820,0x20000080000),
(0x180000481800000000,0x10000000000000000000),
(0x108000f000800,0x8000000000c0000),
(0x5280500042000000,0x80000),
(0x4211900102004108,0x400000000020000),
(0x1000100000000,0x1800080200000000),
(0x2048286000000000000,0x0),
(0x1300162020000,0x1800080000080000),
(0x200401806800000,0x1800000000000000),
(0x201903906800108,0x1800040000000400),
(0x8001902100000000,0x50000000000),
(0x20160018210010c,0x1c00000000000000),
(0x400000304000000000304,0x30000000000),
(0x802c00000024,0x40),
(0x800000088004908,0x400804000000040)
]
private def segb1_3 : List (Nat × Nat) := [
(0x80008a0030018a000000,0x0),
(0x881000000e000c00,0x82040),
(0x420000144200000000,0x40000000000000000000),
(0x5301302143000200,0x8000000000080000),
(0x2013421c704010c,0x800000000080400),
(0x8284000002040000,0x80000),
(0x8200000002040000,0x2800000000080000),
(0x900400040000,0x880000),
(0x900400000100,0x8400000000000400),
(0x201900106040000,0xa800040000080001),
(0x900400000000,0x8400000000000401),
(0x100600040000,0x40200000),
(0x9004000000040000,0x880000),
(0x1000000000000000000010000000000000000000000ca19000000000800,0x1000000000),
(0x918242000000c08,0x0),
(0x8210000002000000,0x20880000),
(0x1104401800000000,0x401),
(0x1202100000900,0x200000000000220),
(0x442000004000000,0x40200000),
(0x1202100000800,0x200000000000221),
(0x2402821000000400,0x100),
(0x1006000000040000,0x40200000),
(0x1106000010040000,0x0),
(0x1060106040000,0x2800000000080001),
(0x421002000000,0x10200000),
(0x200421000000000,0x404000000000000),
(0x10000000000000000821082040800,0x200000004000),
(0x80000000000000000201020102040000,0x2800050000080200),
(0x8a500a100000,0x80000),
(0x40000000c400c00,0x300000000000200),
(0xc21000000210,0x40),
(0x400000004c00000,0x8208000000000000),
(0x240182050e040a08,0x200000000080000),
(0x110182110e040800,0x600240000080201),
(0x2000000000006008,0x8400000000000000),
(0x10000000000008a10000002000808,0x1400000000020000),
(0x1001200100000000,0x4c80000000000),
(0x1000000000000,0x2080050000000000),
(0x20002040000,0x290000080000),
(0x10041000100000000,0x400040),
(0x20002060000,0x4c0000000000),
(0x2008202a00000000,0x100000000000000),
(0x11040100,0x4400),
(0x174812e000e000000,0x4000102010020000000),
(0x4180000041040100,0x80400),
(0x1f011000001840000,0x4000000000000000000),
(0x7000200070000c20,0x0),
(0x800,0x2004000000002004),
(0x8830000088000000,0x10000000),
(0x60406040000,0x10000000000000200),
(0x8810000008000000,0x20880000),
(0x20406040200,0x10100000000),
(0x100000c000800,0x10000080000),
(0x20124030e1a0808,0x400020001040000),
(0x242000000400,0x240),
(0x8210000006100600,0x22000),
(0x1900100000000,0x408000000000000),
(0x300200020000,0x940000),
(0x4101901100000100,0x8400040000000401),
(0x80000000d080800,0x8000000000000001),
(0x100010e080800,0x10000040001),
(0x8200000002040000,0x2800000000020000),
(0x2000000,0x1800000080020000),
(0xca1134230b0c0e00,0x1500880000020000),
(0xca10000000000a10,0x2004000000000000),
(0x40000000000000000000ca1134230b0c0e00,0x500880000020000),
(0x8a11902102020800,0x500000000000000),
(0x201242106120000,0x100010001000000),
(0x201021026020000,0x100050001000000),
(0x200242086040000,0x408810001000000),
(0x8201842106020000,0x500010001000000),
(0xe0100010c0e0808,0x201000000),
(0xc21200000210,0x0),
(0x3007ea19090c0a00,0x200010000000000),
(0x11018a310b0c0600,0xa00240000020001),
(0x18a13080c0a00,0x300340000000000),
(0x1001921302000200,0x8000240400000000),
(0x901302100000900,0x200020000000201),
(0x124210c080c08,0x200000201000201),
(0x283108080000,0xa00040001000000),
(0x100010e080800,0x10000000001),
(0x24020000,0x8100000000000000),
(0x881024020c00,0x100),
(0x1002124020000,0x100050000000000),
(0x1001a00100000000,0x20800000000),
(0x10800000000090c0000,0x10000000000000000),
(0x490c0900,0xa0001000),
(0x212242000000e00,0x100),
(0x80a4000000240000,0x20000),
(0x242004000000,0x2400000),
(0x16001010c0000,0x8c00000000000000),
(0x1401100000000,0x1400000000000000),
(0x4180000005002402,0x82400000),
(0x802400008000,0x4040),
(0x300200000002,0x90),
(0x4181000101040000,0x8000c0400000080),
(0x321200000202,0x80),
(0x883000008800,0x100),
(0x4001081108080000,0x140000000010),
(0x1081d080c0000,0x1c),
(0x800000000000e0000,0x1010000000000000004),
(0x20000000000,0x18001c0000000000),
(0x4280020000000000,0x1c0000000000),
(0x80a400240000,0x20000000),
(0x2018a1308080200,0x800140000000000),
(0x301d211010c0000,0x400000000000000),
(0x1000800100000000,0x700000000000000),
(0x1401100000000,0x404000000000000),
(0x1018213010c0200,0x40018000000000a),
(0x40000010c100000000,0x80000000000000008),
(0x100010c080800,0x10000000000),
(0x300200000000,0x880000000000000),
(0x2000000020280000,0x240000000000000),
(0x14000106000e000829,0x10000000001000000000000000100),
(0x100000c000800,0x10000000000),
(0x4018000000000008,0x1400),
(0x4210000002000000,0x10200000),
(0x510011400108,0x20000000400),
(0x1001310001400000,0x20800080000),
(0x518041000100,0x80400),
(0x100010d010c000908,0x20000000000),
(0x8200000082000000,0x400000021400000),
(0x8210000002000000,0x21000000),
(0x10000004108,0x824000000000),
(0x10000000908,0x20100000000),
(0x800000000000000000000000000000000000000000044004c1004100000000,0x0),
(0x191010000010c,0x500040000000400),
(0x1a1010000010c,0x400060800000400),
(0x111000000010c,0x1400040000000400),
(0x111010000010c,0x500040000000400),
(0x9001000088009804,0x80400000000),
(0x8000000000000001060143810e00090c,0x2000000180001000600),
(0x10000000000008,0x1400000000001400),
(0x6008000000000008,0x8040),
(0xc0130010c000908,0x200000000000000),
(0x131010000010c,0x700080000000400),
(0x101000e00090c,0x200020000000400),
(0x2021430043000100,0x4000000000000000400),
(0x30011e010e000000,0x1400),
(0x110511010000010c,0x200200000000000),
(0x30011f010e000104,0x200000000400),
(0x20006020000,0x100000401),
(0x501478106000100,0x401),
(0x101000e000800,0x80401),
(0x244204020000,0x40000),
(0x4018000000000008,0x1020),
(0x5210500002000000,0x224000),
(0x8a1071814b000800,0xa4000),
(0xc000c00,0x5000000000000000),
(0x4000000240024000400,0x2000000000000000200),
(0x8000000000000000000003840600010c,0x100000000000),
(0x60006820000,0x80000000000),
(0x1000000000000000000000000000000000000000001c011800180000000,0x4000),
(0x200204020000,0xc00000040000),
(0x510001004108,0x8000000c0000),
(0x9201200106020000,0xc80000080000),
(0x80000000000000000000438006004108,0x800000000000),
(0x11040d240c00,0x400000080200),
(0x20000000000828,0x1080000000000000),
(0x20101000f000d08,0x80001),
(0x200000004000000,0x8100000001000000),
(0x1000031050000010c,0x2000000020000000200),
(0x8000000000000000c20111050e020d0c,0x1000020001000200),
(0x4210104202120000,0x200000),
(0x430119010e020d08,0x8000020001000200),
(0x4210104102120000,0x800080000200000),
(0x9000c000d08,0x100000000000),
(0x80000000000000000380038002000100,0x0),
(0x8201920106000000,0x800040001080200),
(0x11101110100000100,0x2000000000000000200),
(0x80000000000000018201000006000400,0x2001110000000000200),
(0x100000000000908,0x1080000000000000),
(0x20101000e000d08,0x80001),
(0x800000000000000000000000000000000204000042840f000c00,0x20200),
(0xe02143818f000d08,0x300180000020200)
]
private def segb1 : List (Nat × Nat) := segb1_0 ++ segb1_1 ++ segb1_2 ++ segb1_3
private def segb2_0 : List (Nat × Nat) := [
(0x0,0x40000000000000040400000000),
(0x1000100600000000,0x4800000000000000),
(0x11a071000000000000,0x60),
(0x2008600a00000000,0x800000000000000),
(0x300200000000,0x8800000000000000000),
(0x3001000000000000,0xa000000000000000000),
(0x103001421200000000,0x8000000000000000000),
(0x4281300600000000,0x8000000000000000000),
(0x2100600000000,0x4400000000000000),
(0x8001a000000000000,0x200000000000000032),
(0x1a00000000,0x80000000000000009a),
(0x52021030403040000,0x0),
(0x2021200100000000,0x200000000000000000000000000000),
(0x114001044200000000,0x500000000000000),
(0x1408100000000,0x1800000000000000),
(0x1000000000000000000100000000,0x800000000000000000000000000),
(0x1300100000000,0xa00000000000000),
(0x20000140214020000,0x40000000000000000000),
(0x1000100000000,0xa000a0000000000),
(0x2c00000000,0x40000000000000006c),
(0x300100000000,0xa00000000000000),
(0xa0000201e00000000,0x0),
(0x40000000000000000000000000000000000000000,0x20000000000000000000000000000004000000000),
(0x2000000000000000000000000,0x1000000000000000000020000),
(0x0,0x80100000000000008000000),
(0x81124030c020000,0x20000000000000000000000000000000000040000),
(0x0,0x3000000),
(0x0,0xa000000),
(0x0,0x4040000),
(0x0,0x8040000),
(0x4000000000000000000000000000000,0x2000000000000000000000000400000),
(0x0,0x8020000),
(0x0,0x1020000),
(0x8011000000000000,0x50000000000),
(0x110011000000,0x30),
(0x8001902100000000,0x200000000000000),
(0x10401800000000,0x1400000000000000),
(0x1408100000000,0x802000000000000),
(0x1001b04100000000,0x0),
(0x80000041800000,0x8400000000000000),
(0x4011000100000000,0x40400000000),
(0x401800000000,0x1400000000000000),
(0x1001300100000000,0x28800000000),
(0x21a021000000000000,0x1000000000000000000),
(0x421200000210,0x20),
(0x5200000000,0x200000000000000072),
(0x120000005a00000000,0x2000000000000000000),
(0x104200000000,0x4020),
(0x200a00000000,0x8080),
(0x2001202100000000,0x200000000000000000000000000000),
(0x9001100000000000,0x50000000000),
(0x12005a00000000,0x200000000000000),
(0x118051401800000000,0x0),
(0x410041000000,0x8400000000000000),
(0x40002021430043000000,0x0),
(0x1000100010000000,0x40000000000000004000),
(0x4810100648100800,0x1000000000000000100),
(0x0,0x800000000000000020800000000),
(0x0,0x4000000000000000000000000000000000040400000000),
(0x0,0x1000000000000208000000000000),
(0x0,0x1000000000000408000000000000),
(0x2000000000000000000000000000000,0x40),
(0x20000000000000000000000000000000000000000,0x40),
(0x100000000000000000000000000000,0x20),
(0x0,0x208),
(0x0,0x102),
(0x1000000000000000000000000,0x2),
(0x4108,0x8400000000000000),
(0x401800124020000,0x100000000000000300000000000000),
(0x1202100000000,0x300000000000000),
(0x9001000000000000,0x40800000000),
(0x8000800080000000,0x40000000000000004000),
(0x428000000200,0x8002),
(0x400000000000000000000000000000000000000000000000000100000000,0x200000000000000000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000100000000,0x80000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000000000100000000,0x200000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000),
(0x1000000000000000000000001000000000000,0x800000000000000000000000000000000000),
(0x800000000000000000000000000100000000,0x400000000000000000000000000000000000),
(0x40000000000000000000000000100000000,0x20000000000000000000000000000000000),
(0x400000000000000000000100000000,0x200000000000000000000000000000),
(0x20000000000000000000100000000,0x10000000000000000000000000000),
(0x2000000000000001000000000000,0x1000000000000000000000000000),
(0x4000000000000000100000000,0x2000000000000000000000000),
(0x0,0x30000000000000002),
(0x0,0x50000000000000004),
(0x0,0x90000000000000008),
(0x8000000000000000000000100000000,0x4000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000100000000,0x40000000000000000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000100000000,0x40000000000000000000000000000000000000000),
(0x0,0x1000000000000000000040000000000000004),
(0x0,0x1010000000000000100),
(0x0,0x100000000040000000000000004),
(0x100010001000000,0x10000000000000000),
(0x10001000100000000,0x80000000000000000000000000000000),
(0x300100000000,0xa000000000000000000),
(0x100000000,0xa000a0000000000),
(0x1c00000,0xa000000000000000),
(0x421000000000,0x1020),
(0x2001200100000000,0x200000000000000000000000000000),
(0x9400000,0x2200000000000000),
(0x418000000000,0x80020000),
(0x242000000000,0x1100000000000000000),
(0x1000000000000,0x500050000000000),
(0x11400000,0x220000000000000),
(0x4011000000000000,0x40400000000),
(0x9004,0x4500000000000000),
(0x80000000e00000000,0x10000000000000006),
(0xe00000000,0x1000000000000000e),
(0x8000920000000000,0x800000000000088),
(0x3300000000000,0xa00080000000000),
(0x3021000100000000,0x84c0000000000),
(0x2000110400004108,0x1600000000000020),
(0x2000000000000000000000000,0x20002),
(0x40000000000000000000000000,0x40004),
(0x10000000000000000000000000000,0x100010),
(0x200000000000000000000000000000,0x200020),
(0x4000000000000000000000000000000,0x400040),
(0x20000000000000000000000000000000000,0x200000002),
(0x400000000000000000000000000000000000,0x400000004),
(0x100010000000000000000,0x1000000000000000400000000000000000000),
(0x100000000000000000000000000000000000000,0x1000000010),
(0x2000000000000000000000000000000000000000,0x2000000020),
(0x40000000000000000000000000000000000000000,0x4000000040),
(0x800000000000000000000000000000000000000000,0x8000000080),
(0x200000000000000000000000000000000000000000000,0x20000000000020000),
(0x4000000000000000000000000000000000000000000000,0x40000000000040000),
(0x1000000000000000000000000000000000000000000000000,0x100000000000100000),
(0x400000000000000000000000000000000000000000000000000,0x400000000000400000),
(0x40000000000000000000000000000000000000000000000000000000,0x40000000400000000),
(0x800000000000000000000000000000000000000000000000000000000,0x80000000800000000),
(0x200000000000000000000000000000000000000000000000000000000000,0x200000002000000000),
(0x20000,0x300000000),
(0x10001000000000000,0x40000000000000000020000000000000000),
(0x0,0xa000a0000000000),
(0x0,0x500050000000000),
(0x60000,0x500000000),
(0x1001200000000000,0x28800000000),
(0x6000600000000000,0x44),
(0xa001800000000,0x1400080000000000),
(0x4300202143000200,0x40000000000000004),
(0x900090000000,0x88),
(0xc000c000c0000000,0x0),
(0x80000000000000000000000000000000000000000090830060d000c0a,0x1400000000020100),
(0x120000005a,0x20000000000),
(0x818300200000000,0x800000000000000098),
(0x10c000002060000,0x1000000000000000e),
(0x80000200a00000000,0x81000000000000000000),
(0x18804600188040800,0x1000000000000000100),
(0x210000a02100000000,0x1000000000000000000),
(0x3001100000000000,0x30000000000),
(0x0,0x300030000000000),
(0x180000481800000000,0x10000000000000000000),
(0x1000100000000,0x1800080200000000),
(0x240182050e040a08,0x200000000080000),
(0x10000000000008a10000002000808,0x1400000000020000),
(0x1000000000000,0x2080050000000000),
(0x10041000100000000,0x400040),
(0x2008202a00000000,0x100000000000000),
(0x8830000088000000,0x10000000),
(0x1900100000000,0x408000000000000),
(0x300200020000,0x940000),
(0x8a11902102020800,0x500000000000000),
(0xc21200000210,0x0),
(0x1001a00100000000,0x20800000000),
(0x1401100000000,0x1400000000000000),
(0x300200000002,0x90),
(0x1000800100000000,0x700000000000000),
(0x1401100000000,0x404000000000000),
(0x300200000000,0x880000000000000),
(0x6008000000000008,0x8040),
(0x4018000000000008,0x1020),
(0x5210500002000000,0x224000),
(0x8a1071814b000800,0xa4000),
(0x12021000000000000,0x3000000000000000000),
(0x202143800f000d08,0x3001800000a0001),
(0x20010000702100000000,0x0),
(0x800082800000000,0x240000000000000),
(0x10000f0f100000000,0x0),
(0x10001000100000000,0x400040),
(0x1104100000000,0x208000000000000),
(0x2001700100000000,0x400000000000000),
(0x850000000000000,0x20040000000000000000),
(0x8820000008000000,0x40020000),
(0x801100000000,0x5000000000000000000),
(0x4001609100000000,0x0),
(0x80000000e,0x480000000000),
(0x1001b041000000000000,0x0),
(0x2001200100000000,0x2000b0000000000),
(0x200100000000,0xb00400000000000),
(0x10001000100000000,0x10000000000000000000000000000),
(0x8021000100000000,0x10200000000),
(0x80008000000,0x200420040000),
(0x80009400000,0x220000000000),
(0x8000000000009400000,0xa0000000000000000000),
(0x16001000000000000,0x8040000000000000000),
(0x800881000000000,0x2080000000000000),
(0x810085800000000,0x200000000000000),
(0x18011000000000000,0x21000000000000000000),
(0x0,0x2000000000080000000000000008),
(0x0,0x800),
(0x1006001090409040000,0x0),
(0x4081000100000000,0x80200000000),
(0x2101210101000000,0x2100),
(0x100000010040000,0x4800000000000000),
(0xe00000000,0x1000000000000000c),
(0x16081100600000000,0x8000000000000000000),
(0x1600100000000,0x804000000000000),
(0x16001880488040000,0x1000000000000000100),
(0x2001430443040200,0x800000000000104),
(0x1f0f1000000000000,0x0),
(0x85000000000,0x2004),
(0x0,0x30000000000000000),
(0x0,0x10000040000),
(0x840000000003a40000,0x0),
(0x1300100000028,0x300000000000000),
(0x100000011400000,0x208000000000000),
(0x12021000000000000,0x2400000000000000000),
(0x8001980100008000,0x200000000000000),
(0x100000000000108,0x1200000000000000),
(0x85000000000,0x2004000000000000),
(0x10000000000000000880002020000,0x10000004002),
(0x10000001900000000001100,0x18000000),
(0x202000006160000,0x0),
(0x200000000004210,0x1020000000000000),
(0x0,0x400),
(0x602800002008,0x2),
(0x1000000000000c218800082000008,0x2),
(0x140000000000100,0x200000000000220),
(0x1104100000008,0x200000000000240),
(0x90000000100,0x2200000000000000),
(0x1000100000108,0x200030000000200),
(0x19001000000c0,0x208000000000000),
(0x8820000000008020,0x0),
(0xc20000000000020,0x0),
(0xc40000000000040,0x0),
(0x2402000000002002,0x0),
(0x2420000000002020,0x0),
(0xc000c0000000000,0x0),
(0x900090000000100,0x0),
(0x908000000000108,0x0),
(0x940000000000140,0x0),
(0x442000000000042,0x0),
(0x850000000000050,0x0),
(0x8800880000008000,0x0),
(0x881000008010,0x0),
(0x882000008020,0x0),
(0x240200002002,0x0),
(0x800080008000000,0x0),
(0x94000000140,0x0),
(0xc4000000040,0x0),
(0xc2000000020,0x0),
(0x242000002020,0x0),
(0x82800000028,0x0),
(0x81800000018,0x0),
(0x810081000000010,0x0),
(0x90800000108,0x0),
(0x880000008800000000008000,0x0),
(0x240000002400000000002000,0x0),
(0xc0000000c00000000000000,0x0),
(0x8810000000008010,0x0),
(0x808080800000008,0x0),
(0x820082000000020,0x0),
(0x8800000088008000,0x0),
(0x818000000000018,0x0),
(0x2000340000003000,0x8000000000000),
(0x8000000,0x1000000000000),
(0x140,0x220000000000),
(0xc00000000000000,0x50000000),
(0x28,0x1200000000000000),
(0x8,0x1600000000000100),
(0x108000000004108,0x4000000000000),
(0x1000108000001,0x0),
(0x820000000008020,0x100000000000000),
(0x108,0x201000000000000),
(0x140,0x2200000000000000),
(0x400000000002020,0x300000000000000),
(0x800000008a00000000008200,0xa0000000000),
(0x881000000e000000,0x82040),
(0x82000000000,0x10000004002),
(0x882000000000,0x4002),
(0x8,0x160000000100),
(0x1000000000000000000010000000000000000000000ca19000000000000,0x1000000000),
(0x0,0x2004000000002004),
(0x10000000108,0x20100000000),
(0x10000000d000100,0x0),
(0x2002,0x8100000000000000),
(0x1000009000206,0x800000000000000),
(0x2402000000000202,0x8000000000004),
(0x2001990489040002,0x800000000000100),
(0x12001000000000202,0x1000100000000000120),
(0x101010b000202,0x800000400000005),
(0x908202100000000,0x12000000000000000000),
(0x20000000006020000,0x10080000000000000000),
(0x9b00000001000300,0x30008000088),
(0x10000000000000000000000c211000100000200,0x10200000002),
(0x7101000101001100,0x20008000002),
(0x1001300100000000,0x8000020800000000),
(0x8900080000008100,0x200000000),
(0x7021200100000000,0x0),
(0x1441900106828200,0x820000000),
(0x2401300124000000,0x200000000000000),
(0x20101010e040300,0x2440000020000000),
(0x1001304100000000,0x200000000000000),
(0x1000000000000,0x40000000000000000020000000000000000),
(0x1000100000108,0x200020000000200),
(0x881000000000,0x1082),
(0xd01100111000000,0x208000000000000),
(0x9900100000009100,0x10018000000),
(0xc00000000000000,0x200000000004006),
(0x8900082041800100,0x40001001800000a),
(0x11840104,0x8),
(0xc00018041840000,0x0),
(0x800000000008010,0x2080000000000000),
(0x2000002020,0x11000000000),
(0x10001000100000000,0x200020),
(0x6001000100000000,0x4400000000),
(0x800000008500000,0x2004000000000000),
(0x9004418000008304,0x10000000000000a),
(0x600060000,0x4800000000000000),
(0x4000400640060000,0x6),
(0x8810000000000000,0x2100),
(0xa0000,0x0),
(0x1000000000000,0x4000000020000000000000000),
(0x80140018a240202,0x500000400000000),
(0x200199050b040002,0x900200000020100),
(0x1a021021200000000,0x1000000000000000000),
(0x80000,0x0),
(0x0,0x2000000),
(0x0,0x4000000),
(0x418000000000,0x80020000000000000000),
(0x281401100840000,0x0),
(0xb00000080040140,0x2000000000000000),
(0x900000000000148,0x200000000000000),
(0x8000000090040000,0x4400000000000000),
(0x4001200100000000,0x800180000000000),
(0x100000000,0x800000000000000000000000000000000000000000000000000000000),
(0x2840000000000840000,0x0),
(0x110400a00000,0x1000000000000000b4),
(0x2060000000000060000,0x0),
(0x2040000020400040000,0x0),
(0x8200000080008200,0x0),
(0x420000,0xc000000000000000),
(0xc00000008000000,0x0),
(0x480000000800080,0x0),
(0x420000000200020,0x0),
(0x4020402000000020000,0x0),
(0x400040000000000,0x0),
(0x442000000420000,0x0),
(0x4a0000000a00000,0x0),
(0x2400000020002000,0x0),
(0x2420000020200000,0x0),
(0x2402000020020000,0x0),
(0x600000000000200,0x0),
(0x210000000100210,0x0),
(0x284000000840000,0x0),
(0x8204000080040000,0x0),
(0x206000000060000,0x0),
(0x421040100000,0x0),
(0xc0008000000,0x0),
(0x44200420000,0x0),
(0x42000200020,0x0),
(0x21000100210,0x0),
(0x0,0x10800000),
(0x8200020,0x0),
(0x8400040,0x0),
(0x20202,0x0),
(0x800280,0x0),
(0x28400840000,0x0),
(0x4a000a00000,0x0),
(0x212000000120000,0x0),
(0x21200120000,0x0),
(0x2100000021000100000,0x0),
(0x4200420000000200000,0x0),
(0x4020000040200020000,0x0),
(0x4400440000000400000,0x0),
(0x6800000000000800000,0x0),
(0x6020000000000020000,0x0),
(0x2800280000000800000,0x0),
(0x4200000040004200,0x0),
(0x4280000040800000,0x0),
(0x8210000080100000,0x0),
(0x4210000040100000,0x0),
(0x60000000200,0x0),
(0x240020002000,0x0),
(0x240220020000,0x0),
(0x20600060000,0x0),
(0x200020000000200,0x0),
(0x4200420040000000,0x0),
(0x420040004200,0x0),
(0x820480040000,0x0),
(0x820080008200,0x0),
(0x0,0x80800000),
(0x0,0x80400000),
(0x200,0x9000000000000),
(0x0,0x1000000020000),
(0x280,0x10000000),
(0x1000000000000,0x60020),
(0x1001b00101400000,0x0),
(0x0,0x60020)
]
private def segb2_1 : List (Nat × Nat) := [
(0x11c001400000,0x0),
(0x40800000,0x1800000000000000),
(0x20000000000120000,0x21000000000000000000),
(0x8000000,0x5200000000000000),
(0x8000000,0x4004000000000000),
(0x3001000020020000,0x100040800000000),
(0x110001400000,0x800800000000),
(0x20000,0x10100000000),
(0x20000,0x101),
(0x60000,0x80100000000),
(0x30000000200,0x40000),
(0x9000900000000000,0x800000),
(0x80000000000000000000000000000000000000000000000,0x80000000000000000),
(0x80008a00300188000000,0x0),
(0x40304202101040000,0x0),
(0x8000000,0x10000000000),
(0x1184000001040000,0x0),
(0x8284000000040000,0x0),
(0x200020020000,0x810000000000),
(0x800000000000000000000000000,0x8),
(0x8200000000040000,0x2800000000000000),
(0x9201200100020000,0xc80000000000),
(0x8000000,0x5000000000000000),
(0x421000000000,0x10200000),
(0x4210000000000000,0x10200000),
(0x8210000000000000,0x20800000),
(0x9004000000040000,0x800000),
(0x244200020000,0x40000),
(0x442000000000000,0x40200000),
(0x0,0x1800000080020000),
(0x20000060000,0x4c0000000000),
(0x4c000000000,0x80000000),
(0x900400040000,0x800000),
(0x200,0x900000000),
(0x0,0x101000000000000),
(0x202,0x10000000000),
(0x4812021000000c00000,0x0),
(0x30401040000,0x10000000000000004),
(0x20020000,0x8100000000000000),
(0x80009000000,0x40000),
(0x8017081610809800000,0x202000000020004),
(0x1090009000204,0x0),
(0x200000000060000,0x801000000000000),
(0x10000000000008200000000028200,0x120000000000000),
(0x20020000,0x810000000000),
(0x20000020000,0x810000000000),
(0x1000009000202,0x800000100000004),
(0x0,0x10000020000),
(0x4000000000,0x800880000000),
(0x200,0x100800000000),
(0x40800000,0x180000000000),
(0x4400000000000c20000,0x82),
(0x8200000000000200,0x28400002),
(0x0,0x1000000040000),
(0x9201100100040000,0x2000820800000000),
(0x840000,0x2800000000000000),
(0x800000040000,0x280000000000),
(0x840000,0x280000000000),
(0x40000000000,0xa00080000000),
(0x1190c09040202,0x800000000020104),
(0xb07100020000,0x80000050008000008),
(0x200000000060000,0x4800000000000000),
(0x2000000000000000000ca000800000,0x0),
(0x4001820300060200,0x40000000002),
(0x1000100000000,0x80000000000000008),
(0x60000,0x900000000),
(0x200000040100000,0x404000000000000),
(0x840000202101840000,0x0),
(0x120000,0x12000000000),
(0x301200101060000,0x800090008000000),
(0x8a01800100020000,0x1000b0000000000),
(0x201200100060000,0x900080008000000),
(0x10000000000008201700100860000,0x100000000004002),
(0x10000000000000a00110001020008,0x1500000008000000),
(0x201010909000108,0x0),
(0x201010109000108,0x0),
(0x201000108000000,0x20200),
(0x80000000000000000000010001040100,0x280000000000),
(0x200010009000108,0xa0000000000),
(0x1700100040000,0x900000000020000),
(0x9024000080040000,0x180000020000),
(0x2021430009000108,0x300180000020004),
(0x12401710609800000,0x200080100020004),
(0x200010408040108,0x20000),
(0x40008,0x200),
(0x40000,0x200),
(0x20000000200,0x40000),
(0x10000000000000000,0x2000000800000000000000000000),
(0x0,0x290000000000),
(0x800000,0x10080000000000000000),
(0x204000000040004,0x0),
(0x80009000100,0x0),
(0x80048004,0x0),
(0x8000000000040000,0x2800000000000000),
(0x40004,0x280000000000),
(0x0,0x800880000000),
(0x8010,0x2080000000000000),
(0x600100000000,0x8040000000000000000),
(0x401100000000,0x4040000000000000000),
(0x2021000000000000,0x3000000000000000000),
(0x401100000000,0x404000000000000),
(0x4180000000000000,0x80020000),
(0x8021000000000000,0x10200000000),
(0x8210000000000000,0x2100),
(0x90040000,0x440000000000),
(0x4081000000000000,0x80200000000),
(0x600100000000,0x804000000000000),
(0x10060000,0x480000000000),
(0x110400000000,0x410000000000000),
(0x10060000,0x4800000000000000),
(0x40000,0x100800000000),
(0x8284000000000004,0x8),
(0x1100000001400000,0xa000000000000000),
(0x300200000000,0x190),
(0x8001100000000000,0x70000000000),
(0x8500000,0x2004000000000000),
(0x1000200200000000,0x8880040000000000),
(0x8001102100000000,0x50000000000),
(0x400000004300000000004300,0x10000000000),
(0x0,0x20800000008),
(0x8,0x10000000200),
(0x90040000,0x4400000000000000),
(0xca11500150000000,0x400000000000000),
(0x100000000,0x800000008),
(0x20000,0x500000000),
(0x828400040000,0x0),
(0x0,0x10100000000),
(0x108,0x1000000000000),
(0x20080008000,0x10000000000),
(0x400000000000000,0x810000000000),
(0x0,0x801000000000000),
(0x60000000000,0x8),
(0x408000000000,0x80020000),
(0x2000000000,0x100050000000000),
(0x2008,0x814000000000),
(0x0,0x10000000100),
(0x0,0x40060000),
(0x0,0x1000000000100),
(0x100000000000001000100000000,0x40000000000000000000000000),
(0x1000100000000,0x40000000000004000000000000),
(0x1000100000000,0x4000000000000000000000000000000004000000000000),
(0x100000000000008,0x1200000000000000),
(0x20200000000,0x100000000120),
(0x2000a,0x10000000000),
(0x200020000040000,0x0),
(0x600000000040000,0x0),
(0x8,0x8000200),
(0x0,0x10000000200),
(0x200000002028,0x24000000000),
(0x0,0x200),
(0x1101102100025108,0x200010008000002),
(0x280800004008,0x150000000080),
(0x100920040064108,0x8200040000000000),
(0x20000000000,0x10000002050),
(0x1000000020108,0x10001000002),
(0x82c09904100060000,0x4300020000200020),
(0x10000004108,0x100000000000),
(0x201010108000108,0x2),
(0x8201150120024108,0x400020000000002),
(0x1110000024108,0x20001000022),
(0x8a00000000048010,0x2400000000000000),
(0x20,0x50000000),
(0x20108,0x1000002),
(0x9000900000008000,0x8),
(0x80018403800000000,0x2000000000030),
(0x908202800000140,0x200000000000000),
(0xdc8b03900960000,0x20000000000000fc),
(0x204200800060000,0x8042080000000000),
(0x80100000,0x21000000000000000000),
(0x180818300100120000,0x40000000000000000000),
(0x40000000010060000,0x200000000000000022),
(0xc40601110060000,0x200000000000000062),
(0x20100,0x80000000000000100000100000a),
(0x2000000000000000002c2020000000,0x0),
(0x4201600100044000,0x800000000000000),
(0x4209202990060100,0x800010008000008),
(0x60000,0x1010000000000000004),
(0x8a19000980060000,0x400000000000008),
(0x420000,0xc00000000000),
(0x8a11800140009000,0x400000000000010),
(0x8a11000100469000,0x400400008000010),
(0x9201000000020000,0x8000000000000000a),
(0x286001082c00000000,0x0),
(0x3441090600060100,0x8020004000800000a),
(0x1080000490c00000000,0x0),
(0x93021090cc0100000,0x0),
(0x80000283a00840000,0xba),
(0x80401881980060000,0x100000000000000005001000000a),
(0xb00290020000,0x8000008),
(0x210060000,0x41000000000),
(0x2008000a00000000,0x100024000000000),
(0x12021194280900100,0x80000000000000008),
(0x80108a00a80068100,0x6000d0008000008),
(0x80000090800060000,0x10000000000000004),
(0x9a0190d0900060100,0x100020000000002),
(0x40200020100,0x20008008008),
(0x19080a00000000,0x40400000000),
(0x2001090980060100,0x80000000000060004000800000a),
(0x3001200100000000,0x300020000000000),
(0x2001090900469100,0x80000000000060004000000000a),
(0x9000000000009000,0x440000000000),
(0x2001310900000000,0x600080000000008),
(0x8000000080040000,0x440000000008),
(0x2001400100000000,0x4000a0000000000),
(0x2019021000090101000,0x10080000000000000008),
(0x20017021000000000000,0x0),
(0x1f031000000000000,0x1000000000000000000),
(0xf031000000020000,0x1000000000000000000),
(0x83109090a00060100,0xe00040000000008),
(0x1000000060100,0x80000000000000000000100000a),
(0x4c0000000000000,0x80000000),
(0x1108010808000100,0x80000040100000008),
(0x5108090a08020100,0x80004000000000a),
(0x1000080008028000,0x100440001000008),
(0x401010008020100,0x80000000000000002000104000a),
(0x9100090008000100,0x44000000000a),
(0x201010008020100,0x80000000000040002000104000a),
(0xb141000000000100,0x80000000000000008),
(0x86101490a88128100,0x1000800000001004002)
]
private def segb2 : List (Nat × Nat) := segb2_0 ++ segb2_1
private def chunks_b_0 : List Nat := [
0xc03639783768b302ad7bd0c7824183441d000de45d346a257a5ebfc2f6f029779ec09525e3b5ef456ef09bc771f5160b4eb0cce631c1da941d001a16a24e982cf1e81a08c6d1c07920c89239de7b20fefa7302554556980b90440c8fec168769d118aa606800ef3b0f1c5e385691088e001bece1ecdd3b69849b22462390465a489000e83b3c5f18fa100933e489000234b889779ec55155a610423d03180e5689e640823001a8f23cc17862388e55a1da8a0bb028cdb4ed722400ce3cb08c001946952548099ec08c6d1c08306bb0f1c5e4e5bc2059306800144526a3cd02f03b5c8300182611856a1be88ed62249dd46d3bc28d4509e403c406ad42581a003cff47b008c5e5a442119396f223206003c96d2388f20cf311d1b060cdb4ee008c003ad186a00101068b501af4823bc2f1b5c0a45c4211bae206fa3184750023,
0x741d0024c20c7b9ec9d89d4f53a9200fa508ad720c00ba74c08ad700e5c27a05bc49dd51d327400b401a34f7e03f582780086ef106b5477d576f7a85612627400d33881144d9fc8ed98dfc9022b5c03af757238009974c2398966860c4b8fb5c8e0034c20f0c2262753d4ea4803e9422b5c8e002e9d3022cb2d0b5c039739803f7e2240037999d301ae9422b5f360fe66035e4a40626d15ec2083002c3d3379e27921046519c1d0cf66871ae19bcade003bd24056e506997e0cc0099b4ce48238127bf2b08de003912f43515b78c330034c08c2e77954556c4b2022bc77800ed708c00b6f4d76f3717a264e5bc0b80094f8be46c608ad700e5cde066f2823000451364fe4a0c9fe669940d44af4e385103e4a074006238db59a9e6b0be93c96163dd3b6ff3bd00682b13c505dd497bbc11e01d068006a2bf076fbf046e1c8eb,
0x740020f0c9b60c2242f20c00b0f4dde789105ffdf42ccf2ea0d20b76db98994c8f189175390e0009634c2381dc978890ee71049d0b038d9b371f4df074000a84113a7fe21ab6b838274001144dd33929fcc06ae771f234cd755085cbbd3080755e6d1e4cd81d002c3de7891047a07438d99ae238049fc2c9742e2380030390092342380099b4c0b82c9967f3000d8d024bb451e383800160e68239a134ce7660cc6882038986fe375526fddd08c00b0f66e243c194671e21c0ddae198def2832bb833002ffd31b2c103308c681a46d73ee71144d7fc83d54890bf5e53db8e9422b5c0397023000db37999d3459e9422b3462cb0e0cd83f36baa20c00526c3d3779e2441194785ddffdf42cc2eea0d02382c2300183d33920cc681a48e19483c96e782189530606e4d009051916ed0cc001144d0766320c370e8dd20c001044e,
0x7a8111b47923a4e20ee70f0da90803bd0c90c411000370ea9906a6120c7a1f2750067084cc143af403c830038abaf290de6120c7c2743c2388e000da60c1a52a4bd06f0bc4cb092f927400ca38ae6afeaf404cb39623800374df06952546fe77483002b1b0f4cd9b890f0701e0830447a9d40169dac08ad723803bbef1af8c103e701ae5db14896b54d77011000dc90b8d00de256ac7b5c2223800378df60eb1bf74c08ad722403976941d00f2fc013048300037a679a98411908831ea75c780108ad7239e256ac5579b41ade49c18a092a0044001c1ade5c899769a03cc143824e4ea0b155e7915d238000c440068c82240000c11e36c608ad704400374de37e4dbf41a089521d15177612b5ef81025d03cbf004c120c00bff4ce481d0e06d1e5cfb9c451367f7fe6320c7c2fae3092132b805ba022b5c03af4c1d566d97357,
0x10b9400652b0765c3c9d0004f1417aa66b1068235d252afd8561e95772d608801b5ec55786b6d27062a747910f0d8c82380019f8d75c23c0833198b5004dea4c4294ac1d970f0cc000d75606b4571b1d19800143be08c008f6ffc1f50dc01d08c66276e7239cf074007b9ff9609d0006519c69d339219b25822e773d89183123432a090660004f5e9857fe2493f87068dd37e7bc2822dfad700c0603d111866c19800d33881144f08c661b47973f3f9c33e0bf0a08ad7cb00fb437e08c0096392cf466000681a608d30dec2822c330db5c03cba4ae600f08c00b0f4cde789e4838106432386508f1607466c23cade0038def46c04aa6c1d002589eab1e697ca16b78d2d30932a23800e34b72e00420c0013d7a0698ead6f656de308c0037f4ce484a13c516c138bc0b8b5f2a091120381d0038de6b5361423076684d319ca6b8,
0x1bcacd50064653602822b5c08002f1f285cb10ac000e99fc1a1c4d00842444c7da78a8002cdd378806845134e99fc5a44f6e090d01b8e7104a892005ba022b2ed700c5cb30a99a49d00256de789104e72746a1ca7b0246cde3ca1a8006a01a1a8a797378bc2f1b5c0aaf91209113006521bcd5172c41a8000240b6a01a94c6fb5ef494af044b60728a70006a1ace9949e256ac708ac51a800114e76a01a3a6191c6530265d9780d44af403e462b26b2762c18708274009aac629c9d0004ff0c230da75005d808c00e3795e68b7bac4f1433f2387cd054a3689d8345223800615a98f7952dc00f0c30c4c37ed8b50034ce579acff41528d936830ba72cea89d000de37f4cc330dcb8b500404af6f094459b374052a1023800b0f8de6ac91c0780cc8ec0866c58e02747a9d401e510f9d10e32431728330002bc078dd389e000de,
0xd3b8d4fc007401a4f800bc32a4f4006741a4d0007301a4c80063c1a49c00be01a49800bd81a48000bd38d478007141a47400bcb8d470002b81a2b8003301a3300043c1a43c00bb78d46c00baf8d46000ac38dd390c43000b9f8d45c004381a438003241a32400b8f8d458007241a44c003201a32000b5b8d4480042c1a42c00b4b8d4440032c1a32c00d4c1a40c002e78d2e4002eb8d2e800b5f8d400003401a340004481a3e40044c1a3c80033c1a33c004701a398004781a384004741a360004441a350004f81a334004d01a30c002f38d3080030f8d3040030b8d30000b278d2fc00af78d2ec0049c1a2e0003601a244004981a230004801a184003a01a44f630905f0039b068081c877da0ac77708543341852c17c21c60344fe8ced02d2421a6f2e102000b001a7d4243545f3842d0c13d2308d3cd323d89117c00020ea,
0x77550cd12de8c0800009b02c57d41b4379e43400bc2f1df7ca1b2c4d6100028b4e709bb7e202e0b40002a0c034c9cb45c97bcac91880b40001a43d9f494944892500018066f144a6fba4300110f060000af8d0691261ef3981a1c98af0005e1d07d684bf1ee5a01a541d000b541a2bd872b5a92b400ac01a46c9a6789a00188c1d82d29ab00187b3da70029f069a2003735b48e002a006833001a806a8e08c00cec1a07400449a9ddc112781d30c331b479238701e02345d3f19b163821d1887ce500101279c4b2ad9799044004496061da1001f0bfd0b67400ac34d06a396680051272ac38d06a8b51000a241a664001c38dc8d8f00288e358a0001a30e3362400c741a60800ac01a8f97e00319e356d0005006a295a400c6f8b5a0009cb8d06a87580001eebf54800dff8bdb951003080694e003060694d0038d4627d50000,
0x8913bc527093b4158000a84e8136d1f761ee2f0bc5130a80015055158583509b1144fe74090180717c2fc28224000a33c8c340243c87da70550037b105efc5b5c3509b284001ac7160ce43a9fa0d872a85f98601d8788c001832846e1c47c7e8e43a8f2090361c85fa8a188788c7f7a217c00e6cd00907d3c8a1002ffc2f25dec41c594868d91340210911e00d1b01e7bca8ec1f79b26c00b0f79e244168ca10e0080200026d7a0200800183c58832b09b8dcd434024b39db899fa26c0029c9bde2f14813e0913d26c001c47a26cac00055158580231620c9b1bc7194c09de2f12b13e0913de6ca1002520040d46c2426cea2b8054d82240003de2f12b4b4e8b5a2872b26c001c8789ec09de3a3bc2f1400b44b49bb7e202e09b0002c7895a5caddd68d62d0001144fe740902071948013a8722d138d507743421d8df5312be,
0x37873020001a1917cf6308424171270840008c6d1e73e0bf0aea422bc7bb4000a9b3aa03e647e41dd65062093517c62b34594b49f08c001f18c4c54a7855963d2d27fa120800cfc1acf4560005637873c28224000a08c7d4d4775386017c23000df639201cd509658669473000681b87cac73817f63874824c4560bd7921109419ce1580000c0987500ad2f02080009310b45160045f0005608af04e2e91de32158004000a1587744ee4bc4247d456001389b14003fab990012a551158001505760da8c881ab3752535bd1586e1f0557d024d8e182661ee7eccbc2a24000100d51500a9154003414e1711e08c560007c60d91d341ad8c247d055001a3284551144f721ffce2249ec090a8560bf0a089000285fa5de356d3544e9c0a8001b8711f12d17d0a41dce17c002089206ade21d1f0901d7e4d5a845f0018b1dc7d8cae9,
0x43c020000302818640b376b82e0d2b7101800062749da77f824adc4060002d41718c76d9dda77f824adc405c00612aaac018b55a6605de9f954ba017556da05c000681f00b0ccd4de4c21d0c03614bc242c75bc5d35bd298a802003a9bc2f14000302a6c4380210d260b5e46d15ec2462641f942f10b89c74197e2600200002f0020189d2b2ecd5555e5515d779e47e4c80c41d4b0980080036590cc4e0784c8565e45755eb2f6b080000087cac31082ad4148820080007f0c87430d8d1e00fb62eef1b401f0013bac2b1ea6f0bc6d54000302a6c43a7eba01f10f170b6d007c008c2649beb0ac74d448200060aeaa1d43c1fa5ad9790d15755e76d4aacc1f00185cffa9bc2f140003028c143824eb10f004cc94459791b457acd18ae4084008f707c9f50ddb7f5a011c2c8e5dc086902a4604513c55ce05608c41139efda821,
0x2a0e2c8a22e95f6cde53bc19000191806e37b091b0190022e0652840015c30210640055b8007d6008c7d3ac300d8e5d938479b3a76cba57db3794ed07c006a2bf08415bc6d540009064602f0230026fc14a3084001b479d7c194011e057112eee556564ba01d55b8007d60c14a308452440f52981d000c31b47906500478152ef11b95595901d55b8007d60c142108052dc87c49420000da37c7ca0821000571b6b1ba305448d22952448c95240f60c12c528ef76de52e9b357c20001da77f82e0dc44ac1f002b6b30c90d8d98de820740002cbb3060e0b430df019001d9779bb50eab4a8180009e448116a70b30c571b4790087806002001475df38524184fc4f143c10600005c5019818001306b7c10684a14c3e380621f12c2348fc492105c00279182384f14177ce14908402558170610047af0c44bb01009b541931c30,
0x194675cc201084a146d8c4862673c52141d000e3326d34780a02d190166c08020000e2622b0075730a8515ae1f2681d00188ac0c9b4d1e0280b2717308207bc66c260fdc708a0a80016c5e1e988c1fc08db20080004c22e3c085220994b0423251e029061e9190740051d535df38524180837b4fc173351d8982a07435cc052394623ac170004a144eb1887d734e5dc51e02f549bd440a8005e3c108d32bc41d1f4eb0d052bb81d0006d1e079c2f38dcd77524170d730cc41514ad332442dc4d905c0013c505ebc11c8784c92e4762686c2008e5b0747d3ac300d8c947a0e080001806e3786c5382300230bd780f04c31cad44ca1b07c1d1f4eb0c03696ddb680200006ed903637a973601b10d32bc618e801f0022e4a0724ca1bbc4d276e5b074004608e0ac4f141535df38524180801d3351d8981f0647d3ac300db643251e,
0x8847d7f1605101d000de5e29708c725893286de896ca03ec19000701e0790483514330cc452b4c669d8c910b1284012000db048300d051110de8fe7665dd8048003821d128621f37cd20120002509c2b5b5174fd0c6080e30da93986018812cc331b4c5232786b50143840e000b06234c39812a0d8906469c9aa9048001b4701e079ac2ea0697303b30cc452b4cc926814b5349e180e002b0ba81a0384214573ab8cd26814b5349e180e000c9479980646519ce30766c0140e4640e0005b17a3a074004578d45c0501a70b556bbc452bbc190030b2381905c2509c2bded3f43235074c36a4e618820cc331b4c5232786b501438417001886a30b080eb38417050161a6d4c9b863251e02e6f0800014452432ee326f14780ab54062c8200006d1c0781e588ac17307730cc41514ad332442dc5913a065f14856701d00188ac01d,
0xb70c085cd048001b47962343066f5e02d4d7f8c09dea0bc3604c1300013dbc1d0bc30d0cb7d7e5f0f1ae1a07c36961b9b10458cbbc5e76bd0704c0004f6f0bc7c649aed0f5f33311ba02f00137ac2ecc1f100df72850cb5daf10e5f60bc00b4d1e660cc0b42a000138c2afac0b7d0b5f2c02d0c0b6734ccb4ee585601634ba76d9f899c3488270001bc438d2fd1e5c2ca50d428397f6a82000230ac0190dc1d0da1dd1c1f8354a80c19000dfcb81f0036f326d3d2d1e3202d6487cc42d4da5973001d001888c2afac34404836d09a9d1f5f2d8b00b5cdab0148541900187d90c9b4d1e05cc80b74b660c1da4120000e0484f141ee0778530ccd474dea5c724ca1b066f5b538c0401f96c0e000786b63f10cde874300da7665dd80740045d3f04b8530ccd475a907435cc331b4c52398d810a10048008c0191084a145cd840e6,
0x188d278666814b0410001886a3266a4c31c00e12f30cc41514ad3324421201003800621a8ac17326814b06c7071942616eb70d765ab204000621a8ac00e1084a1456b5ced8c986526814b06c70436c0041c650b9262dc905724040e002aebab12d341a19237187c526814c9899b051a00410001d63245db4d1e6ac527540e00230926b10680261ef305c0e4602b13c50ae3466a4133351d8980cbdf80b515604037048300db64080d81a07c458cb86ee676cba57db3794b17dda176b82515f8585e73b8fc2900c000e1c39f1362d333012000101a5340da2276b8339410000101806ed903677cd83082a0400004af5e02d409c1000023040370647d074360300c000501a479dbfc34d0141de9130c6e8cad4031972f80c002268ba30ac36f4a30c07e0306400048691f4eb0c0362c0e6041899c063040008bb5f048362c128,
0x30c701e1ad94a95089007895a0290e9d2c5579b40cde4040008c2afac2b1e353f0401161ebf5487a048c36a5a1512020f05239afc04c4b6358a3ac100017cd885304c001c0120d44bcc331d5866149a9b4d8d324429519a05005b1c1c44412000de622258c2499e293abeb0ac44a191cdd20746a6170480051b0bce3735dd49040c36a70061ebf6854439afc3ac5114b305e010000701e1466a0100d44bcc331d5866149a9b4f0061ebf324426365466805052c7072d2040004c17404252afd8777316449a9b1c010890046ec557a746d1e468ad877d576d5c25f893423a2040001e97889442128e05ae3717810449de6de9840b5ab081000153df3480607404000094260a42be341a27987bcd3fafd0c5487a60b266a4c303810038001c012cc33114ad332410040000485114a11bbaf1b5406457ca1941200010325abb4c12,
0x2112045a9ce36f42fb9054069ccdb9844305c00956c608aa3400c8b155e6d1e40540009829038152bda930c701e103615879a1ec42e3505c479cc09018079f2c608900320891325d5c9953fcfe0610f144c90741b31af14e05d66c6b0640e0031ae04c307800ae97e02086220f707400023b1edc19000243fc08314464f17b0789185894ae4883e0180000805c51148c547803060671e8e21765c05c0038f9b174180000805e52a750f090c5ed4463a86519fafec17d2593cc505d64c170007a5adeea9c657caa809261ed443ebfb05f7ae204170038d0690c4fc0e04d87afd036a7260540014b07432ee39864bc6d501b5d16e54050001c07a6234d020126685114aeebc6d501b33a19ae048007b2ea04c000501662307d3408b528a8c4641d0ce048000200cb0cbf03810c6b8130c08002b10404f1417aafd8561d12045a9,
0x956c616ea3d77a0b141c054001c078054310d00f61587448116a70bce3735dd496e80605c18a90199480143c24728ae018001907ad951e00c0ad52f1af8bd064000226102754bc1a20930fb051b00418001df04157ee5586d74f709054ccaa05cdb7ad656c566b056705c000c8352ae6a8ec1700272aff8d0680840da9c854403c001c18561c10448116a70bce36f5dd496e80603dadef8431ea52006610250f09354bc100028ae0180011c509cc1a02754bc2f1401a20910f0067c3284c03e5d03c0077d12041576a7b9561b5d3dc24ccaa781809ac7aefa73018ab9a8060001005d0c4fc1860815afd036a512048150018705499ba9120470bce177525de6dd557b50405400af061d6c180038d0681005ebf1e9036a71fef847c8512060170005006042118518ee54a18dc6344c06000622b032408b4cc8132ad0600061587,
0xdd01130c6d1c0781e59deee3503a5c9e66c004050341019c7ced9752606164c9f03400b0cc342c08078101c1d443c243151411af1cc91a864622b53a2616a04000127aa022f14522db4cc8131190fc1000026e341a0300f30da9448af61d0c9832603c001b4701e079e341a0300f981036a721c980f0018561c087b112045a904d0b8d40e03c67eda610265c0405203c000200b03c1005043196239b80143c24ed667015366702222d93d47b003c000222d98407ed42443c14003b6020e7987b501c2443c10000471422ded489b4c0f0005114bc2bc39b4000b02c001e9eea9fc5f18618ac85218fb194faed80e002c3e341a2fc080380630ccd475a944987afd521eb1fc840f04006000e6040640546f05c140603c384168e01000014380eb3841662aee6344c0600005c3a14681c2d773ad4905c003757811c17003c528a54,
0x818081a2710ffadec8090000201f0c0240b1a07c39fb50911e00e5c14aa801c006a70ceb40802e60ec22e3bcf6204973cd0f118c50900b000509cc092ee5cbc04c320090000201c621f2a74eacceb40bbc10032003307b0970983f44c7ec070000203868eda6101d16090c5ed45163007001a9eb40802ea830c24317b011bc6167ae4e481038000300d03917b3da761512045a9c2c8ece0c31b4781e577527ba8f3b942c0f4bc7e202bb034001e97a0660fa93be98809ccb5403c00e341a0300e30ccd475a9449879807a1ef1fc854403c0e000e60300f18a1014452362d3478c88e35d579b47900f000425f0c9b4c8903c001e079e341a0300e981031e9a9c7e0fc85121494403c0e0003c6234d0333310a104eb126f4c813012ef80f0018561c0c448116a70bdcfbdbc2f14000302bbf038005b40c03d17b3da72bd856a5ec,
0x61512045a9c2c8e30c6d1e577ce14900805d4963701e901e26eeb55ea6f040003305a2091dbce8010023c022bb1fc803d007001dfb0c0855fb903558eeb55b32cd16555bc554778e910ed00140042c02ee626eeb0cea6f0bc50000cc163ddbb6955551de3a443b40020038d0680c010c36a51261e60c7f21510050100039863016108dc42326d332040014001445202199bc7155a4de014001b479e341a03004981036a71fc85125100501000c3007015bd70c61014000ec3c6a5aec1c08c559901c00623445800cccc4214681ce210b32f1ec22e5a528014006158703112045a9c2f38dbd775240464062b35556dddeef0040010b00bb98980777954556cdb686276cc1010c0010000a02b2bda9a10c31b47940d8561decdd19d8d407eecbbbc2f1400c1028c8016d010c4798c010270c973aa43c243243fecbad1a0e700400,
0x26ea0a8000200d044e70a4000200d044e90a00000c0b00c00090020900008802088000b00109c00114010980013401094001380108400104010800001009b341f000d00101e000f901c1d000f201c1c000cf0101b0000d0440e4c0190014a01418001b8014170014f04016001b7014150015504014001b4014130015e040120000c038108bdba038004700e5241100272bcf1acb77ae051c0201e0140b0300d1a8543509d2a02c0f44545c4e39c6e3414e4782400eea9707d0d05c3c93950497040004fc0801802014070240b032eebaaf0bc5000b1de029b7556803e424b106fd78f2af8060007a7b806010050240b0300d03845135fe144db1bce017a34b12f1ecc0f0000503177c2c0e0008e0300d000110240c001680040b00327004090037f0040700376004050023d00404003070040200008078060351800404b3da7,
0x14718400320640308c3c9792c0b88503c000180f070340ac311003d09c1e09037018004fc2a01aeedd427bc02d10c7a4000a790130481d0901b0706207000020040140d04011038250980f10c7a1ed7c064510c54e5ac5b0bc15a6102214883c40f0002903c4118043000710a04200008004020100702c0c034112a0410008302c40002c303c200f800020050240d040110aadb76d4bef14c0f4000200d0400eeb83c0037a01005e983b000240b4364583a003a502038000040240be882e0000101b7903c00b0cbf0200100804014070240b0300d04011038381a87a1ec0f0183420c2e09c2f0542d052c80880a0742446c06001180b4260e40046c2d0dc0001009cd43600336020350001d098240b41c0cc00cbc040c800d70050c4007fc010c0007780b0bc000200102e7f0b4007bc010b0004000c0280a001910342b0013f,
0x6808004020100501c0902c0c034100440e0f80603c1c0741e07c030481398c3ae9ef0bc40a0c8331b8752b8c02b41b561b634d5c705df0f1e3b402f054145c4010001f0483604c00ac2b1e3408010050240d0440e0f80603c1c0741e07c030a016064170612f0e0224000a0d43f791c704c1206c620ce4876ee291c140542f5b0120003e1b4790800300c00024290181c074180a01605d8f00d000e02200c00c6b8d004040140902c0d0441c0741fd543636e06166da5668f080000f80603c1c0743007c281081605c41188380880a0cc1f000581e87b010050180f0701d72c3808900028331914e0d41204de407c000b41d078000980f074000940f0700045c0603c00080210f82c019180e425098190d80f0d03b018002fd180a439098601b82807c1e16824458190037a2fc080100503411038360e83b
]
private def chunks_b : List Nat := List.flatten [chunks_b_0]
private lemma autL_ok_b : autsL_b.all (checkAuto 6 6208) = true := by decide +kernel
private lemma autG_ok_b : autsG_b.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_b : specs_b.all (fun sp => decide (sp.1 < autsL_b.length) && decide (sp.2.1 < autsG_b.length)) = true := by decide +kernel
private def checkFinal_b (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF_b ++ segb2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final_b : checkFinal_b 10 10 1023 255 492 58 0x1840004000000200000000000000004000000040020000000200000003000240004000400000034003400000000003400340034003411001030071aef10000000000001000000008001f8102a0000010000080000a84100000084000006000000080800000000000000000a06100008000000406000000080000806000200180000000000000000000000000000000000006e0101907f0581fa020150000000de43818eb6010800040000002909005880000029000050824000000000000000002006d5c00400008006c14091000008000040100000000200000028000980000000000000e00c0008b9e28800000000000000044425fa8364f487bfdb7bcf3ffd4fbfdf7fdfd7bbe846a4ac00e960004080bc78e9c00 chunks_b = true := by
  decide +kernel
private lemma glue_all_b (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF_b, validCl a cl) → ∀ cl ∈ segb2, validCl a cl)
    (rows : Fin 6 → Fin 16 → Bool) : HasClique 6 6208 rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit 6 6208 rows
  apply hlift
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < 6 * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin 6) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < 6 * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ specs_b, sp.1 < autsL_b.length ∧ sp.2.1 < autsG_b.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp spec_ok_b sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex autL_ok_b autG_ok_b specs_b (6 * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF_b, validCl aExt cl := by
    intro cl hcl
    unfold baseF_b at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hRam cl h1).1 (hRam cl h1).2 hAgree
    · exact hSym cl h2
  have hL := hS aExt hF
  have hAll : ∀ cl ∈ filterMask 0x1840004000000200000000000000004000000040020000000200000003000240004000400000034003400000000003400340034003411001030071aef10000000000001000000008001f8102a0000010000080000a84100000084000006000000080800000000000000000a06100008000000406000000080000806000200180000000000000000000000000000000000006e0101907f0581fa020150000000de43818eb6010800040000002909005880000029000050824000000000000000002006d5c00400008006c14091000008000040100000000200000028000980000000000000e00c0008b9e28800000000000000044425fa8364f487bfdb7bcf3ffd4fbfdf7fdfd7bbe846a4ac00e960004080bc78e9c00 baseF_b ++ segb2, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final_b
  unfold checkFinal_b at hc
  cases hload : loadTree 10 (filterMask 0x1840004000000200000000000000004000000040020000000200000003000240004000400000034003400000000003400340034003411001030071aef10000000000001000000008001f8102a0000010000080000a84100000084000006000000080800000000000000000a06100008000000406000000080000806000200180000000000000000000000000000000000006e0101907f0581fa020150000000de43818eb6010800040000002909005880000029000050824000000000000000002006d5c00400008006c14091000008000040100000000200000028000980000000000000e00c0008b9e28800000000000000044425fa8364f487bfdb7bcf3ffd4fbfdf7fdfd7bbe846a4ac00e960004080bc78e9c00 baseF_b ++ segb2) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc

/-- Instance a (graph mask 3136), segment 1. -/
def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_a, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ sega1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
/-- Instance a (graph mask 3136), segment 2. -/
def H2 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_a, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    (∀ cl ∈ sega1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ sega2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
/-- Instance b (graph mask 6208), segment 1. -/
def H3 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_b, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ segb1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
/-- Instance b (graph mask 6208), segment 2. -/
def H4 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_b, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    (∀ cl ∈ segb1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ segb2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 p hp rows
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · have hc := glue_all_a (fun a hF => h2 a hF (h1 a hF)) rows
    dsimp only [HasClique, edgeBit] at hc
    exact hc
  · have hc := glue_all_b (fun a hF => h4 a hF (h3 a hF)) rows
    dsimp only [HasClique, edgeBit] at hc
    exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1_H4_R1
