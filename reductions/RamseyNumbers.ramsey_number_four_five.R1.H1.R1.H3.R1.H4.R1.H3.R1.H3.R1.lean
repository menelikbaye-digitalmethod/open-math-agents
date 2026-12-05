import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Splits one cube of a gluing instance of the R(4,5) proof into consecutive segments of a single
resolution refutation. `baseF` is the CNF of the instance (Ramsey clauses and the unit clauses of the cube);
each hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,
which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1

private def g16Mask : Nat := 0xacb96354eb266b51b2b6553699403b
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
private def units : List (Nat × Nat) := [(1,0),(0,8),(16,0)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 8 31960512 ++ units
private def seg1_0 : List (Nat × Nat) := [
(0x900,0x30000),
(0x80600,0x8010000),
(0x80f00,0x10000),
(0x900,0x300000000),
(0x50040000,0x800800000000),
(0x800000840,0x402000000000),
(0x2284260000,0x0),
(0x800000840,0x400200000000),
(0x2a0020000,0x400800000000),
(0x400000004280,0x202000000000),
(0x401400000000,0x8400000000000000),
(0x400000004280,0x82000000000),
(0x81200000000000000000,0x4000008160000000000000),
(0x4110c10000204100000000,0x0),
(0x8102814000000000000,0x2004),
(0x80a280a280000000000000000,0x0),
(0x4800000cc0,0x0),
(0x401500000000,0x4000000000000040500004),
(0x81800000000000000000,0x1000008110000000900000),
(0x4081000000000000,0x8000000000048810000),
(0x80000006a0060280,0x140000000000000),
(0xa051000000000000,0x40000000000002004),
(0x6080000000000000000,0x40000060c000000000000),
(0x1400000000481600000000,0x0),
(0x413041000000000000,0x3000),
(0x8000904000000000000,0x4000000050400000000),
(0x1100000000703100000000,0x3000),
(0x42005210000000000000,0x1000),
(0x840,0x400200000000),
(0x4000000043004300,0x40000000000000),
(0x1004180,0x8200000),
(0x4000500100000000,0xa000000000000),
(0x4008000000004980,0x442000000000000),
(0x81008100,0x240000000000000),
(0x800206328900,0x404000000000),
(0x21200000000,0x140000000000000),
(0x400000000000600,0x5000000000000),
(0xa00200000000,0x4008000000000000),
(0x8800000380,0x4000000000),
(0x21208408940,0x4400000000000000),
(0x4000000050040000,0x8008000000000000),
(0x4004000050140000,0x100000000000000),
(0x8000802100008900,0x240000000000000),
(0x1008180000000000000000,0x100000801000000090000),
(0x8011801180000000000000000,0x11000000000),
(0x6001602000000000000,0x1002),
(0x8122000000000000,0x400000000080600000),
(0x228426000000000000,0x0),
(0x1222120000000000000000,0x2200000000000000),
(0x504100000000,0x200000000000000001002),
(0x10201424000000000000,0x40400000000),
(0x400050040000,0x200800000000),
(0x7041000000000000,0x20000000000003002),
(0x4680000000000000000,0x40000040c000000600000),
(0x100400000000106400000000,0x600000),
(0x160200000000,0x400000604000000001002),
(0xa40200000000,0x100000000000000084003002),
(0x100000000040146400000040,0x404000000200000),
(0x800000f00,0xd100000000),
(0x8011801180000000000000000,0x110000000000000),
(0x2000000020120000,0x140000000000000),
(0x284000000000,0x20000002a40000000000000),
(0x284000000000,0x400000006840000000000000),
(0x802200000000,0x4040000000000000),
(0x8002a082000000000000,0x208000000000),
(0x4280,0x202000000000),
(0x0,0x102),
(0x0,0x802),
(0x0,0x204),
(0x0,0x404),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x60),
(0x0,0xa0),
(0x0,0x140),
(0x0,0x8040),
(0x0,0x480),
(0x0,0x1080),
(0x0,0x1100),
(0x0,0x8400),
(0x0,0x9000),
(0x0,0x30000000000000002),
(0x0,0x50000000000000004),
(0x0,0x1010000000000000100),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x300000000000000020),
(0x0,0x500000000000000040),
(0x0,0x900000000000000080),
(0x0,0x1100000000000000100),
(0x0,0x4100000000000000400),
(0x0,0x10100000000000001000),
(0x0,0x80100000000000008000),
(0x0,0x300000000000000000002),
(0x0,0x500000000000000000004),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x80100000000000000000800),
(0x0,0x3000000000000000000020),
(0x0,0x5000000000000000000040),
(0x0,0x9000000000000000000080),
(0x0,0x11000000000000000000100),
(0x0,0x41000000000000000000400),
(0x0,0x101000000000000000001000),
(0x0,0x801000000000000000008000),
(0x0,0x3000000000000000000000002),
(0x0,0x5000000000000000000000004),
(0x0,0x101000000000000000000000100),
(0x0,0x201000000000000000000000200),
(0x0,0x801000000000000000000000800),
(0x0,0x50000000000000000000000040),
(0x0,0x90000000000000000000000080),
(0x0,0x110000000000000000000000100),
(0x0,0x1010000000000000000000001000),
(0x0,0x8010000000000000000000008000),
(0x0,0x30000000000000000000000000002),
(0x0,0x50000000000000000000000000004),
(0x0,0x8010000000000000000000000000800),
(0x0,0x500000000000000000000000000040),
(0x0,0x900000000000000000000000000080),
(0x0,0x1100000000000000000000000000100),
(0x0,0x4100000000000000000000000000400),
(0x0,0x10100000000000000000000000001000),
(0x0,0x80100000000000000000000000008000),
(0x1280120,0x0),
(0x4280420,0x0),
(0xc800c0,0x0),
(0x4480440,0x0),
(0x8480840,0x0),
(0x1880180,0x0),
(0x2880280,0x0),
(0x9080900,0x0),
(0x6080600,0x0),
(0x12800000120,0x0),
(0x42800000420,0x0),
(0xc8000000c0,0x0),
(0x44800000440,0x0),
(0x84800000840,0x0),
(0x18800000180,0x0),
(0x28800000280,0x0),
(0x90800000900,0x0),
(0x60800000600,0x0),
(0x128000000000120,0x0),
(0x428000000000420,0x0),
(0xc80000000000c0,0x0),
(0x448000000000440,0x0),
(0x848000000000840,0x0),
(0x188000000000180,0x0),
(0x288000000000280,0x0),
(0x908000000000900,0x0),
(0x608000000000600,0x0),
(0x2800280020,0x0),
(0x4800480040,0x0),
(0x8800880080,0x0),
(0x10801080100,0x0),
(0x20802080200,0x0),
(0x40804080400,0x0),
(0x80808080800,0x0),
(0x28000000280020,0x0),
(0x48000000480040,0x0),
(0x88000000880080,0x0),
(0x108000001080100,0x0),
(0x208000002080200,0x0),
(0x408000004080400,0x0),
(0x808000008080800,0x0),
(0x28002800000020,0x0),
(0x48004800000040,0x0),
(0x88008800000080,0x0),
(0x108010800000100,0x0),
(0x208020800000200,0x0),
(0x408040800000400,0x0),
(0x808080800000800,0x0),
(0x8000800080000,0x0),
(0x8100000000008980,0x400000000000000),
(0x800c80000000000000000,0x20000000e0000000000000),
(0x10801e80000000000000000,0xe0000000000000),
(0xf00100000000,0x800000000000040090000),
(0x122016000000000000,0x2004),
(0x8014801480000000000000000,0x140000000000000),
(0x212000000000000,0x400000025200000000),
(0x28000005280000000000000000,0x500000000000000),
(0x8000005e80000000000000000,0x5e0000000000000),
(0x4001410051010000000000000000,0x1100000000000000),
(0x9520000000000000,0x100000000001101020),
(0x201420000000000000,0x80000000940000000000),
(0x209521000000000000,0x940001010000),
(0x800000000081800000000,0x8000000890000000000000),
(0x21200000000,0x4000000252000000000000),
(0x18000000004a1e00000000,0x204000000000000),
(0x4001000040910000000000000000,0x90000000000000),
(0x10000000006a1600000000,0xa06000000002004),
(0x2120000,0x140000000000000),
(0x5005d000a0020900,0x8000000000),
(0x6000600,0x800400000000),
(0x5014400400000000,0x800000000000),
(0x5005500000000000,0x40000000000),
(0x400000004180,0x41000000000),
(0x4015401000000000,0x40000000000),
(0x8000a0020000,0x110000000000),
(0x80000000a0020000,0x1100000000000000),
(0x400000000000440,0xc000000000000000),
(0x108000000000100,0x100200000000),
(0xcc0,0xc00000000000),
(0x500000000000500500000000,0x4),
(0x102816000000000000,0x80200002004),
(0x542500000000,0x10000001500000040200004),
(0x4400440,0x801000000000),
(0x8000a0010000,0x30000000000),
(0x1000020410000,0x300000000000000),
(0x480000000008c0,0x400000000000000),
(0x600,0x800400000000),
(0x810000000080c100000000,0x8040000000000000),
(0xa84000000000,0x8000008040000028800000),
(0x212000000000000,0x1000000031200000000),
(0x2040000000002c4000000000,0x100000000000000000000),
(0x12c01200000000000000000,0xc00000000),
(0x1080100,0x1002000000000000),
(0xbcc3000008c0,0x9400000028800002),
(0x218000000000000,0x80000000821800000000),
(0x40000000003c4400000000,0x100000000000000003004),
(0x8000a001000000000000,0x40000000000002004),
(0x4400440,0x11000000000),
(0x420006004680,0x400000000),
(0x4000600,0x80040000),
(0x10800000100,0x1002000000000000),
(0x40c051c00000000000000000,0x1180404000000000),
(0x4000600,0x20040000),
(0x4014000008174380,0x400000041000000),
(0x800280,0x20040000),
(0x1440000000000000,0x80000000944000000000),
(0x1440000000000000,0x1000000154000000000),
(0x4000000000004280,0x820000000000000),
(0x4014400000000000,0x840000000000),
(0x400000000000600,0x8004000000000000),
(0x4000440,0xc0000000),
(0x800000038003800000000000000000,0x300000000000000),
(0x142000000000000000000000,0x80000000000000000014a000000000),
(0x3440000000000000,0x80000000844000003000),
(0x120012c0000000000000000,0xc000000000000),
(0x38880808081000000000000,0x900000000),
(0x28100000000000000000,0x800000000000002890000000000000),
(0x800000038103810000000000000000,0x0),
(0x400000004180,0x101000000000),
(0x804000008540000,0x8000000000000000),
(0x1420402000004180,0x1000000000),
(0x408000000000640,0x8000000000000000),
(0x600,0x80040000),
(0x280,0x20040000),
(0x102000000000952000000000,0x8500000000000000),
(0x281000000000000000000000,0x800000000000000000289000000000),
(0x80000001c001c00000000000000000,0x140000000000000),
(0x325010400000000000000000,0x8000000020000010806ad000000000),
(0x8100c980,0x200000),
(0x2212001200000000,0x400000000),
(0x80008180,0x10100000),
(0x180,0x30000000),
(0x2840000000000000,0x20000002a4000000000),
(0x29202020000000000000000,0x9000000000),
(0x1045000000000000,0x100000005000001004),
(0x403c45000000000000,0x3004),
(0x4000000000004280,0x2020000000000000),
(0x1084980,0x200000),
(0x440000000000440,0x11000000000),
(0x102000000000952000000000,0x85000000),
(0x50005005000000000000,0x4),
(0x1025000000000000,0x100000000000001024),
(0x10005025000000000000,0x402000000004),
(0x9004802400008100,0x52001000000000),
(0x142000000000,0x8000000000000014a00000),
(0x280,0x200400000000),
(0x18041880000a00200000000,0x0),
(0x140000000000164000000000,0x240000000000000),
(0x9400802000008100,0x50001000000000),
(0x4001f041000000000000,0x80403000),
(0x19909080000000000000000,0x2000000110409900000000),
(0x2840000000000000,0x40000000684000000000),
(0x521042000000000000000000,0x1000),
(0xa00200000000,0x100000009000000000003002),
(0x100000000000144000000000,0x800000008440000000000000),
(0x2410040000,0x11000100000),
(0x2200000000842600000000,0x0),
(0x40004180,0x4140000),
(0x2014000440,0x11000100000),
(0xa40200000000,0x100000008400000000003002),
(0x200000000a42600000000,0x8400000000002020),
(0x40005314000000000000,0x3041000),
(0x162014000000,0x8000000),
(0x80008900,0x10020000),
(0x4008000a0018f40,0x8000402000000000),
(0x800000008900,0x441000000000),
(0x8000a0010680,0x400000000),
(0x5400000050050600,0x0),
(0x900,0x10020000),
(0x440,0xc0000000),
(0x500050040280,0x200000000000),
(0x400000004180,0x300000000000),
(0x2051200100000000,0x800000000000),
(0x400410244380,0x200000000000),
(0x900,0x100200000000),
(0x400050010900,0x200000000),
(0x40004280,0x20200000),
(0x2051000040014280,0x200000),
(0x600,0x500000000),
(0x1420000000000000,0x80000014a000000000),
(0xa00000000000a00300000000,0x2),
(0x400000000000600,0x6100000000000000),
(0x410000020130600,0x4100000000000000),
(0xc18801800000000000000000,0x0),
(0x1640000000000000,0x800000024014800000),
(0x1440000000000000,0x80000000000094400000),
(0x21200100000000000000000,0x1000000030200000000),
(0x1420000000000000,0x800000000014a00000),
(0x100000000000144000000000,0x800000000000000084400000),
(0xa00000000000a80100000000,0x801000000000000),
(0x1600000000000000,0x1000000030015000000),
(0x400204020010400,0x10080100000),
(0x200020110000,0x50000000000),
(0x80808083000000000000,0x2),
(0x408000000000640,0x100000000000000),
(0xa022000080000840,0x40000000),
(0x1001000010010900,0x200000000),
(0x80000040c040c00000000000000000,0x4040000000000000),
(0x80000002c002c00000000000000000,0x240000000000000),
(0x14a000800000000000000000,0x14a000000000),
(0x80000081c000c00000000000000000,0x814000000000),
(0x91c000800000000000000000,0x8000000091c000000000),
(0x201200000000,0x100000000000000000003002),
(0x100000000000520000000000,0x80000004a00000000000000),
(0x81000000000281400000000,0x2004),
(0xc800800000000000000000,0x80000000804800000000),
(0x200120510000,0x800000000000),
(0x1640000000000000,0x800000148002400000),
(0x440000000000440,0x801000000000),
(0x8180,0x10100000),
(0x1000000000681600000000,0x8022004),
(0x1061000010010000,0x2000000),
(0x1420000090008980,0x2400000),
(0x1620000000000000,0x80000000940002200000),
(0x1620000014000000,0x8000000),
(0x100000000000500400000000,0x8000040080000000c0000),
(0x80208122000000000000,0x1020000),
(0x81c000801420000000000000,0x8000024095c002200000),
(0x84000000840,0x2200000),
(0x281020000000,0xa00000),
(0x81800000000000000000,0x100000000000000091800000),
(0x2840,0x40200000),
(0x102450004280,0x20000000),
(0xacc0,0x400040000000),
(0x80000000a800,0x402000000000),
(0x8000000000008900,0x3000000000000),
(0x4400000050040640,0x8000000000000000),
(0x400000000002440,0x4020000000000000),
(0x802200008000a840,0x40000000),
(0x400000000000440,0x4002000000000000),
(0x420000000001422,0x0),
(0x4000000000004180,0x3000000000000000),
(0x8022000080202840,0x40000000),
(0xa022800200000000,0x400000000000),
(0x102600240900,0x0),
(0x400000000001640,0x8000000000000000),
(0x900,0x1002000000000000),
(0x840,0x40020000),
(0x8002000080020cc0,0x400000000000),
(0xa0220cc0,0x400000000000),
(0x144000000000000000000000,0x1000000154000000000),
(0x9040bc000000000000000000,0x11000200a00000000000000),
(0x28042880000000000000000,0x40080000),
(0x45124000000000000,0x110040200000),
(0x6080000000000000000,0x1000000000000000006090000),
(0x4000000000004180,0x1010000000000000),
(0x80008900,0x4010000),
(0x5001400000000900,0x200000000),
(0x108081000000000000000000,0x100000011014a000000020),
(0x81000000000000000000,0x100000011014a000901020),
(0x80001c406a1600000940,0x31894e000903020),
(0x1024000000200380,0x20000000),
(0x8002a0224280,0x0),
(0x1400000000001640,0x20000000000000),
(0x1220160280,0x0),
(0x8000000000028200000000,0x80000000a02000000000000),
(0x84000000000284400000000,0x2004),
(0x94400000000,0x8000000884000001400000),
(0xa84000000000,0x8000002880000080400000),
(0x144000000000000000000000,0x80000000000094400000),
(0x8000a00100000000,0x204000000000000),
(0x1420842000008180,0x1000000000),
(0x952000000000,0x1000000030000085001000),
(0x1440000000000000,0x1000000000015400000),
(0x12400000000,0x20000000324000000000000),
(0xf00,0x50000),
(0x4000000000004180,0x410000000000000),
(0x2000000000952000000000,0x9500000000000000),
(0xa90080000000000000000000,0x20000000a0000000000),
(0x244804400000000000000000,0x10000000000000000000),
(0x81400000000000000000000,0x800000000000000000089400000000),
(0x80800000000081830000000000000000,0x0)
]
private def seg1_1 : List (Nat × Nat) := [
(0x2cc100000000,0x20000000e0000000002020),
(0xa00000000000a80100000000,0x8010000),
(0x144000000000,0x800000009440000000000000),
(0x100000000000144000000000,0x10000000540000000000000),
(0x20102013000000000000,0x2),
(0x800000008900,0x20100000000),
(0x952001000000000000000000,0x100000000000001020),
(0x418001102810000000000000,0x68800000),
(0xa0a001002810ac4000000000,0x1000085e0000068d00020),
(0x80a000002a12bc4000000000,0x1000095e0033e68d03020),
(0x428000800000000000000000,0x20000000620000000000),
(0x80000080c080c00000000000000000,0x8040000000000000),
(0x106213000000000000,0x620000000002),
(0x60d000c00000000000000000,0x20001084406ad004108000),
(0xa0d090e00000000000000000,0x20001095e06ad000000000),
(0x81200000000000000000,0x400000000000008160000000000000),
(0x840000000000840,0x40200000),
(0x2041000100000000,0x402000000000),
(0x4015000040100f00,0x0),
(0x1440,0x80100000),
(0x2810000000000000,0xa00000),
(0xa001800000000680,0x400000000),
(0x1440,0x1120000),
(0x289000800000000000000000,0x289000000000),
(0x20c035e00000000000000000,0x15e0000000000000),
(0xc900000000000000000000,0x10000000d900000000),
(0x40104214000000000000,0x20000000000000000000),
(0x802014208dc0,0x401000100000),
(0x4000000000004fc0,0x0),
(0x8c0,0x4402000000000000),
(0x800380,0x60000000),
(0x10000000004a1e00000000,0xc00000a000000),
(0xa840000000000000,0x800000804028800000),
(0x800282000000000000,0x80000000a0200000000),
(0x8402844000000000000,0x2004),
(0x944000000000000,0x800000088401400000),
(0x2000000000952000000000,0x95000000),
(0x808082000000000000,0x400000004280400000),
(0xa840000000000000,0x800000288080400000),
(0x840000000000840,0x2200000),
(0x500440000380,0x20000000),
(0x400040005900,0x200020000),
(0x400040010900,0x200020000),
(0x800000600,0x80100000000),
(0x800000f00,0x100000000),
(0xc00000000000f00,0x6000000000000000),
(0x80808183000000000000,0x0),
(0x85c080809520000000000000,0x95e000000000),
(0x809520000000000000,0x10000000d095e004308000),
(0x10000000004a1e00000000,0xa000000000c0000),
(0x1081c0b722fc4100000000,0x48d9033a95c03022),
(0x1620000000000000,0x80000000022094000000),
(0x808000000000818300000000,0x0),
(0x80209526000000000000,0x40400000000),
(0x80208023000000000000,0x2),
(0xc900000000000000000000,0x20000000e900000000),
(0x84000000a0010600,0x84000000000000),
(0x10000000004a1e00000000,0x20c0000),
(0x4fc0,0x0),
(0x8000a0010000,0x20400000000),
(0x808000000000800,0x300000000),
(0x26000000020280,0x60000000),
(0x100000001440,0x11200000000),
(0x440,0xc000000000000000),
(0x142000000000,0x80000014a0000000000000),
(0x2012000200000000,0x110000000000),
(0x4104c000a0010000,0x20000000000),
(0x2810000000000000,0x800000289000000000),
(0x900090c000000000000,0xc0000),
(0x1025000000000000,0x100000101000000024),
(0x40104015000000000000,0x4),
(0x80000048804880000000000000000,0x4800000),
(0x281000000000,0xa000000000000000000000),
(0x1440,0x112000000000000),
(0x8121802000000000,0x20000000000),
(0x2000000000602,0x101000000000000),
(0x4014000040001640,0x80000000),
(0x8900000080000000,0x30000),
(0x1440,0x110000000000000),
(0x4000000000005200,0x2100000000000000),
(0x600,0x5000000000000),
(0x4000000000004280,0x2004000000000000),
(0xc02810000000c0,0x40200000),
(0x20602,0x1010000),
(0xa021000080010000,0x40000000),
(0xa800000080000000,0x40200000),
(0xcc0,0x4002000000000000),
(0x41240000000000000000,0x100004020000000000104),
(0x4100000000304100000000,0x30000000),
(0x401000000000421400000000,0x204000000000000),
(0x400000000000501500000000,0x1010000000000004),
(0x401000000000421400000000,0x2040000),
(0x40004280,0x8200000),
(0x400000005200,0x210000000000),
(0xa800c0004280,0x200000),
(0x1600,0x210100000000),
(0x291c00000000,0x4000000068000000000c0100),
(0x8000802100000000,0xa00000000000000),
(0x400041040000,0x220000000000),
(0x42800000000,0x400000004428000000000000),
(0x42a00000000,0x80000004a00000000a0000),
(0x2001100111642,0x100000000000000),
(0x2000000000282,0x2004000000000000),
(0x842e000000000000,0x80000004a0000a0000),
(0x4ec0,0x0),
(0x1002120000000000000000,0x80000000a02000000000000),
(0xc00000000000c0,0x300000),
(0x1024000000000380,0x60000000),
(0x1440,0x1100000),
(0x8140000000004c0,0x40020000),
(0x4c0,0x40120000),
(0x116011000000000000,0x60000000),
(0x401440104210000000000000,0x20400000000),
(0x104210000000000000,0x80000004a0000000000),
(0x200000602,0x10100000000),
(0x8140000000004c0,0x400200000000),
(0x2016001200000280,0x0),
(0x8000a8000000,0x402000000000),
(0x14001400,0x11000000000),
(0x428000800000000000000000,0x80000004a0000000000),
(0x40000008c008c00000000000000000,0x88000000000),
(0x600,0x70000),
(0x2814000008100280,0x0),
(0xc031c00100000000,0x8000000000),
(0x400000000000602,0x801000000000000),
(0x4c0,0x4006000000000000),
(0x602,0x1010000),
(0x1440,0x801000000000),
(0x8920000081000000,0x40000000),
(0x418100000000,0x20000040a0000000000100),
(0x2000000000012400000000,0x100000000000000000104),
(0x8002854000000000000,0x502004),
(0x844081400001440,0x200000000),
(0x602,0x101000000000000),
(0x401000000000401500000000,0x4),
(0x20852e000000000000,0x10a00000000),
(0x11e500000000,0x400000004040000050a00104),
(0x80208122000000000000,0x10200000000),
(0x4280,0x820000000000000),
(0x4c0,0x400600000000),
(0x602,0x801000000000000),
(0x8021800000000602,0x480000000000),
(0x600,0x6101000000000000),
(0x602,0x8010000),
(0x602,0x80100000000),
(0x602,0x10100000000),
(0x40005200,0x21000000),
(0x401140001642,0x1000000),
(0xa8010000a0000602,0x0),
(0x8000914000016c2,0x6000000000000000),
(0x1000000000681700000000,0x6000000000000004),
(0x1440,0x11000000000),
(0xa021800100004280,0x0),
(0x120111440,0x30000000000),
(0x80409141600,0x200000000000),
(0x440,0xc00000000000),
(0x529042000000000000000000,0x0),
(0x422000000000000,0x40000000442200000000),
(0x2800000008100000,0x9000000040000000),
(0x800000008082,0x180000000000),
(0x600,0x8004000000000000),
(0x144000000000,0x10000001540000000000000),
(0x808080c2,0x40000000),
(0x8000142085c0,0x9000100000),
(0x4001000020114180,0x9000000000000000),
(0x14200000,0x88000000000),
(0x4001000010214280,0x2100000000000000),
(0x3c0,0x980000000000),
(0x4004400414200000,0x9000808000000000),
(0x4004400400000440,0x8000800001100000),
(0x8100000080008780,0x4000002000000),
(0x100014200000,0x9000000000),
(0x854080400000000,0x800000000000),
(0x281000000000,0xa00000),
(0x400120280,0x110000000000),
(0x81400100000,0x4800000),
(0x102400200380,0x20000000),
(0x40804000004c0,0x4002800000000000),
(0x14200000,0x90000000000000),
(0x14200000,0x880000000000000),
(0x4102400000000,0x6100000000000000),
(0x904000000040602,0x10000),
(0x900090c000000000000,0xc00000000),
(0x80000000004c0,0x4012000000000000),
(0x4000010240180,0x6000000000000000),
(0xa000a80100000602,0x0),
(0x142000000000,0x90000000000000),
(0x209522000000000000,0x940001020000),
(0xa000a003000000000000,0x300000000),
(0x12000000000012c00000000,0xc000000000000),
(0x4000440,0x40020000),
(0x4004142050040640,0x8000000000800000),
(0x281000000000,0x10800000),
(0x602,0x50000),
(0x8000000000008082,0x1800000000000000),
(0x4c0,0x401200000000),
(0xe001a80450048682,0x0),
(0x46c0,0x0),
(0x438100000000,0x20000000a0000000004020),
(0x1000000000001440,0x8010000000000000),
(0x504500000000,0x8000001080000040400004),
(0x100000001420,0x9000000000),
(0x346800000000000000000000,0x100000043000500000),
(0x102011000000000000,0x80000000020090000),
(0x500140000900,0x20000),
(0x122212000000000000,0x220000000000),
(0x102a1a000000000000,0x2200080a0000),
(0x480400000000590400000000,0x1100000000000000),
(0x100212000000000000,0x800000008020a000000),
(0x42200000000000000000000,0x80000000c2200000000),
(0x810081c000000000000,0xc00000000),
(0x20800000680,0x400000000),
(0x1045000000000000,0x100000105000000004),
(0x90000000000890800000000,0x8008000000000000),
(0x140000001640,0x10000000000),
(0x200000282,0x82000000000),
(0x281000000000,0x2000002830000000000000),
(0x808180000000000000,0x100000000000008100),
(0x104100000000,0x10000001140000000000100),
(0x81a2000000000000,0x100000010200008100),
(0x800081a2000000000000,0x10200a00000),
(0x4000002c4c00000000000000000000,0x2c0800002004),
(0x201200000000000000000000,0x1000000210200000100),
(0x100c924000000000000,0x8200000c004),
(0xa00000000000a80200000000,0x802000000000000),
(0x800000000000890000000000,0x200000902000000000000),
(0x1041000000000000,0x20000104300000000),
(0x12800000000,0x200000002128000000000000),
(0x80000000000089a200000000,0x902000000a00000),
(0x4004c00080001ec2,0xc000),
(0x800100000000a08100000000,0x2080000000000000),
(0x20802980000000000000000,0x90000000000000),
(0x80008cd80000a18100000000,0x422d9041001408000),
(0x4004c00000001ec2,0xc000),
(0x40904000000000000,0x40000000d0000000000),
(0x410000000010c100000000,0x10800000),
(0x810081a00000000000000000,0xa0000000000000),
(0x410000000010c100000000,0x1080000000000000),
(0x528500000000,0x4000001080000042400004),
(0x14200000000000000000,0x80000014a0000000000000),
(0x106a1f000000000000,0x200848000002),
(0x4000000000104400000000,0x8000001080000000840000),
(0x814011c00000104400000000,0x1015c0000000840000),
(0x4100600020380,0x100000020000000),
(0x40057001800685c0,0x100010000004000),
(0x10000000004a1600000000,0x2044002),
(0x80000001c001c00000000000000000,0x14000000000),
(0x15c081800000000000000000,0x4000000095c048c00000),
(0x1440000010000000,0x1100000),
(0x2810810081a0,0x0),
(0x1440000000000000,0x1100000),
(0x5000500500000600,0x0),
(0x4010401500000600,0x0),
(0x810081a00000500400000000,0x1080000000844020),
(0x410000000000418400000000,0x840000),
(0x810090e0000051c400000000,0x1095c0000048c44020),
(0x2016000000120280,0x0),
(0x80000080c080c00000000000000000,0x804000000000),
(0x89e00000000000000000,0x100000803095c008d01000),
(0x8100000000008980,0x1000000000000000),
(0x100000000008980,0x1000000000000000),
(0x800000008180,0x101000000000),
(0x800000008022,0x404000000000),
(0xa01280028d20,0x40000000),
(0x800080000f80,0x400040000),
(0x8100000081a0,0x1000000000),
(0x440,0x8010011000000000),
(0x4004501400000000,0x100000000000000),
(0x2640,0x114000000000000),
(0x200000002840,0x820100000000),
(0x280,0x2004000000000000),
(0x201600120280,0x0),
(0x810081a0,0x100000),
(0xa001000080000f80,0x40000),
(0x2800a840000000000000,0x804000000000),
(0x800000008900,0x40100000000),
(0x6a1fd606a002adc0,0x95c0201842141002),
(0x4000000080000640,0x40001000),
(0x8000000095e0,0x1000000000),
(0x10000000000410400000000,0x80000000000000000000c004),
(0x10000000000c98400000000,0x880c004),
(0x4000000000104100000000,0x10000001101000000000000),
(0x422,0x480000000000),
(0x180c180000000000000,0xc000),
(0x4000000c400c400000000000000000,0xc00000000000000),
(0x1440,0x8010000000000000),
(0xa84000000000000000000000,0x800000804028800000),
(0x1000120,0x60000000),
(0x1420,0x90000000000000),
(0x100000000000180,0x9800000000000000),
(0x1640,0x810100000000),
(0x1041000000000000,0x1000000114100000000),
(0x1420,0x9000000000),
(0x1400000000001660,0x0),
(0x1000010001001180,0x800060000000),
(0x500000000000520400000000,0x204000000000000),
(0x201021000000000000,0x8000000000018010000),
(0xc00000000000c0,0x3000000000),
(0x8000a00100000680,0x4000000000000),
(0xc0000000c0,0x30000000000000),
(0x800080022840,0x400040000000),
(0x400000000000418000000000,0x100000001180000000000000),
(0x2800a810000000000000,0x8000),
(0x400100000000509100000000,0x0),
(0x84c08400000000000000000,0xc00000000),
(0x10005004000000000000,0x20000000000000006004),
(0x100000000000980,0x9000000000000000),
(0x1640,0x8101000000000000),
(0x100000000a0c100000000,0x8040000020800000),
(0x810081001420,0x1000100000),
(0x8140000080017e0,0x60000000),
(0x80800000000091800000000,0x100),
(0x80000000000091c00000000,0xc000000000100),
(0x8080800,0x908000000000),
(0x8180000080000000,0x4100000),
(0x201120001642,0x1000000),
(0x1a081000000000000000000,0x100000000014a000000000),
(0xec0,0xb00000000000),
(0x282,0x202100000000),
(0x8180800000001460,0x1000000000),
(0x4000000000104400000000,0x8000001084000000000000),
(0x400020602,0x100010000),
(0x812c01200000000000000000,0x0),
(0x10401045000000000000,0x4),
(0x8181081488000000,0x4000000),
(0x102000000000102500000000,0x4),
(0x4081400000001622,0x80000000000),
(0x201100000000000000000000,0x1000000210000000100),
(0x100000081108110000000000000000,0x800),
(0x104500000000,0x1000001050000000000004),
(0x100000221022100000000000000000,0x2200000000000000),
(0x2012a2,0x900610000000000),
(0x1240100000001240,0x10000000000),
(0x1400000000081600000000,0x802000000000000),
(0x201028120000000000000000,0x802000000000000),
(0x100000081208120000000000000000,0x802000000000000),
(0x100000221022100000000000000000,0x220000000000),
(0x4000000260026000000000000000000,0x220000000000),
(0x201000000000281100000000,0x800),
(0x42a00000000000000000000,0x40000000442000000000),
(0x81a00000000000000000,0x1000000000000000008100),
(0x810080001460,0x1000100000),
(0x4090400000602,0x1000000000000),
(0x90400000000,0x100000000000000000904),
(0x4015000000000000,0x400000405000000004),
(0x2000000000802200000000,0x14000008040000000000000),
(0x20402c400000000000000000,0xc00000000000000),
(0x4000000000004220000000000000000,0x8000000000000000822000000000000),
(0x240024420000000000000000,0x10000000000000000000000),
(0x10201025000000000000,0x4),
(0x200000000000a81200000000,0x802000000008000),
(0x804280000000000000,0x200000422000000000),
(0x800080000682,0x400040000),
(0xa00100000680,0x4000000000000),
(0x428000000000,0x200000000000000062800000),
(0x81c000000000000,0x200000083c00000000),
(0x800091c000000000000,0xc00000100),
(0x200100000000a04100000000,0x8040000000000000),
(0x1422,0x880000000000000),
(0x818000000000000000000000,0x100000000000000000000000008180),
(0x818000000000000000000000,0x10000000000000000000008180),
(0x24400000000000000000,0x100000000000000254000000000),
(0x400000000000429500000000,0x201000002040080),
(0x20800000000029800000000,0x80),
(0x840084c000000000000,0xc0000),
(0x204000000000000000000000,0x1000401254000000100),
(0x100880800000000000000000000,0x1000000000800800000980),
(0x244804400000000000000000,0x200800000000),
(0x1008120000000000000,0x400000806000000000),
(0x120000001200,0x21040000),
(0x44004400000000000000000,0x100000000000000450000000000000),
(0x20200000000029200000000,0x80),
(0x4000000340034000000000000000000,0x3000000000000000),
(0x9008908000000000000,0x800800000000),
(0x80000000000081400000000,0x100001003010210000000104),
(0x8984201580001662,0x10810040000080),
(0x422,0x48000000),
(0x4002462,0x40000000),
(0xb9600000000,0x400000000304000040024880),
(0x100000000000120,0x3200000000000000),
(0x2104218000000000000,0x40080000),
(0x1004000400001200,0x800610000000000),
(0x12000000000012c00000000,0xc0000),
(0x201100114011000000000000,0x6000),
(0x4000400001220,0x8800610000000000),
(0x14a000000000000000000000,0x14a000000000),
(0x4280000000000000,0x20000042a000000000),
(0x142804200000000000000000,0x100800000000),
(0x140004200000000000000000,0x200000002028100800000000),
(0x400242024200000000000000000,0x2020000000000000),
(0x400000004480000000000000000,0x8000000000008048000000000000),
(0x800088a088a00000000000000000,0x0),
(0x800000001460,0x10001000000000),
(0x818000000000,0x1000000000000000008180),
(0x10001025002000000020,0x40000000000040000004),
(0x44004400000000000000000,0x100000000000000000045000000000),
(0x100000021102110000000000000000,0x20100000000),
(0xc18800000000,0x1000000000000000000180),
(0x120216000000000000,0x2040000),
(0x12c00000000,0x40000001600000000c0000)
]
private def seg1_2 : List (Nat × Nat) := [
(0x2000000008380020,0x9200000040000000),
(0x84800000000,0x20000084a000000000000),
(0x8082808280000000000000000,0x820000000000000),
(0x408000006280000000000000000,0x2200000),
(0xd040000000000000000,0x10000000c00000005040000),
(0x1640,0x98000000000),
(0x102500000000,0x1000001030000000000004),
(0x1420,0x88000000000),
(0x201320100000000000000000,0x2),
(0x40004280000000000000,0x20000000228000000000),
(0x288000000000000,0x20000000228800000000),
(0x102400000000,0x200000003024000000000000),
(0x1600,0x880100000000),
(0x40000000002840,0x221000000000000),
(0x8180000080001460,0x10000000100000),
(0x4800000c40,0x100000000),
(0x8100000,0x9080000040000000),
(0x818300000000,0x1000000000000000008080),
(0x10001600000f00,0x1000000000000),
(0x10400000924,0x400000000000),
(0x8002a0a20000,0x0),
(0x29200000000,0x100000203000000000080),
(0x100000000808100000000,0x1000000000000000008080),
(0x200020222,0x80061000000),
(0x900180011200,0x80061000000),
(0x529800000000,0x200000002200000000000080),
(0x20422,0x900000),
(0x918000008081440,0x0),
(0x808180000000,0x4040000),
(0x914000008041440,0x0),
(0x28800000000,0x200000002288000000000000),
(0x1044924000000000000,0x0),
(0x1660,0x880000000000000),
(0x8800000000038800000000,0x3000000),
(0x800680060,0x400000000000),
(0x20026,0x20800000),
(0x40004291000000000000,0x2010080),
(0x120012c0000000000000000,0x200000000000000000000000),
(0x2020292000000000000,0x80),
(0x12c0000000000000000,0x200000002120000000000000),
(0x40000000440,0x400200000000),
(0x200000000000ac4100000000,0x8040000000000800),
(0x8080808300000000,0x800000000000000),
(0x1024,0x20800000),
(0x4000000000000640,0x40000000),
(0x4001420,0x8800000),
(0x4001000040010000,0x2104000000100000),
(0x1420,0x8800000),
(0xa001000000000000,0x80000a00900000000),
(0x81c081000000000000,0xc000),
(0x10201820180000000000000000,0x200800000000),
(0x1420,0x900000),
(0x808080800602,0x80008000000),
(0x40015081000000000000,0x10800000),
(0x160000000000000000000000,0x1000000130005000000),
(0x800180010000,0x40000a040000),
(0x280000000000a81000000000,0x8000),
(0x1024000000000000,0x80000010a000000084),
(0x8180000000000000,0x100000000000008180),
(0x2400000000883700000000,0x3000008028000),
(0x11000100000000000000000,0x200400000000000000008184),
(0x200000000000a81100000000,0x8800),
(0x410440000,0x10200000000),
(0x10201200000900,0x1080000000000000),
(0x1640,0x8801000000000000),
(0x4181000040800602,0x0),
(0x1600100f00,0x10000),
(0x812180200000000000000000,0x100),
(0x102180218081000000000000,0x108000000000),
(0x8090800600001620,0x801000000000000),
(0x4011001640100f00,0x0),
(0xc180c011c0001660,0x10080000000000),
(0x40005201000000000000,0x1000000110000000000),
(0xc180000000000000,0x1000000011800000c000),
(0x520450000000000000000000,0x20400000000),
(0x124000000000000,0x2000000032400000000),
(0x4180000040001460,0x100000),
(0x4090c001c0001660,0x400000000),
(0x4290000042001420,0x0),
(0x4015000040100600,0x0),
(0x216000000000000,0x10000000020410120000),
(0x280000000000000000,0x200002002120030400000000),
(0x10005025000000240020,0x402000000000),
(0x2000292000000000000,0x10000000000030080),
(0x20200000000061200000000,0x4100000),
(0x200120110000808100000000,0x8080),
(0xac03818080001622,0x10080),
(0xa810000000000000,0x200000282000008000),
(0x8100000000c08100000000,0xc000),
(0x600,0x50000),
(0x1200000000001200,0x210400000000),
(0x42200000000,0x8000000000000000c220000),
(0x10045964000000000000,0x14000000000),
(0x40141640,0x800000000000),
(0x121802101200,0x80000000),
(0x1400141220,0x618088000000),
(0x2000000000883700000000,0x3000008028004),
(0x4180000040800602,0x800000000000000),
(0x1600,0x88010000),
(0x1600,0x21010000),
(0x104510400000000000000000,0x4),
(0x2013000000000000,0x10000000301000000002),
(0x818300000000,0x400000084000000008004),
(0x18800000000,0x100000001188000000000000),
(0x208022000000000000,0x4000000000000000c002),
(0x8012a800001220,0x2000000000000000),
(0x8084881100141260,0x10610481000080),
(0x808100000000,0x200400000000000000008004),
(0x808000000000808300000000,0x3000000000000),
(0x200000000808200000000,0x1000000000000000008080),
(0x100000021402140000000000000000,0x20400000000),
(0x80000000000c800000000,0x1000000050000000000080),
(0x80000000088d900000000,0x50000080400880),
(0x200000000000a8d300000000,0x3000080400880),
(0xc00000000800c800000000,0x200000000000000020000000),
(0x4924000000000000,0x2000000030400000000),
(0x908000000000000,0x2),
(0x522002000000000000000000,0x1000401532005000100),
(0x201200100000,0x11000000),
(0x8000000000600,0x801000000000000),
(0x160806000000000000000000,0x100800000000),
(0x8001801100101660,0x600480000000),
(0x802000000000802300000000,0x2),
(0x1048000000401040,0x80000000),
(0x12800000000,0x200000000000000020282100),
(0x80000000000081a100000000,0xa0000000000100),
(0x4000000040000640,0x80),
(0x201000000000681700000000,0x4),
(0x95206a1f00000000,0x2d495e024388004),
(0x2000000000002600000000,0x100000000000000000006),
(0xc900c00000000000000000,0x90000),
(0x209520000000000000,0x950000000000),
(0x81800000000000000000,0x400000000000000858000000000),
(0x40000000400016c0,0x800000004000),
(0x428200000000,0x200000002280000000004002),
(0x4000c014401016c0,0x4000),
(0x4000e005c0000680,0x0),
(0xc1802400e0001440,0x104000),
(0x3400240000001640,0x4000),
(0x428200000000,0x200000000000000022804002),
(0x201000000000621600000000,0x204000000004002),
(0x4000c014400016c0,0x4000),
(0x4000c105401016c0,0x1000004000),
(0x952000000000,0x1000000410000000008020),
(0x1041000000000000,0x1000000000011410000),
(0x2001f0c1000000000000,0x10800000),
(0x602000000000000,0x1000000000007020000),
(0x812200000000,0x1000000000000001028020),
(0x800000000000890000000000,0x200000000000009020000),
(0x80000000000089a200000000,0xa0000009020000),
(0xc016c186c0d10fc0,0x110020100102c000),
(0xc0500100aa12510400000000,0x20200000010122d90802c002),
(0xe11201000000c90400000000,0x20000000002090000c0006),
(0xea92000000000000,0x22900a02c002),
(0x401100102212000000000000,0x220000004002),
(0x100000a292590400000000,0x200000196022d00a0ec026),
(0x802000000000892200000000,0x9020000),
(0x510400000000,0x80000000110000000000c004),
(0x1120010000,0x30001000000),
(0x282105512310000,0x20044000000),
(0x2840000088008022,0x51000000),
(0x80008022,0x40400000),
(0x2400a000ac00,0x40000000),
(0x904000000000602,0x10000),
(0x4014601188000722,0x40000000),
(0x8441620,0x8010000000000000),
(0x8020000000009522,0x10000000000000),
(0x10000000006a1700000000,0x6800),
(0x8000000000008120,0x50000000000000),
(0x200024400000,0x11000000000),
(0x4000410400000602,0x1000000000000),
(0x4200422,0x40000000),
(0x4280400000000000,0x202000000000),
(0x240120208481202,0x2000000000000000),
(0x4004511400000000,0x0),
(0x8081000000000000,0x4000000848100000000),
(0x8140000000000000000,0x4000000000000000c14000000000000),
(0x481600000000,0x40000000414000000000000),
(0x40004000000000000000000,0x800c14000000840880),
(0x4081400000000f00,0x300000000000),
(0x828282000000000000,0x820000000000),
(0x1620,0xa01000000000),
(0x90408000602,0x10000),
(0x4010400400000000,0x2080800000000000),
(0x281008100814000000000000,0x200400000000),
(0x81cb00000000,0x10000080080000000000c0),
(0x4000000242024200000000000000000,0x202000000000),
(0x201024200000000000000000,0x80000004802c3400a00884),
(0x8000000000838b00000000,0x8008000003000000),
(0x281000104814000000000000,0x80000004802c3400a04884),
(0x438000000000,0x200000000000000000006080),
(0x8000000000438800000000,0x43080000),
(0xa000a8010602,0x0),
(0x4011431428400622,0x100000000000000),
(0x4014600424400000,0x800000000000),
(0x401061042c449722,0x80),
(0x4014601128440602,0x8000002000000000),
(0x2000000024400000,0x110000000000000),
(0x20410000,0x300000000000000),
(0x8180,0x1010000000000000),
(0x1000000028401620,0x8010000000000000),
(0xc00000008820caa0,0x0),
(0x480008622,0x10610000000000),
(0x10080480009620,0x610000000000),
(0x84008401622,0x8010000000000000),
(0x8022,0x404000000000),
(0x80008400420,0xc00040000000),
(0x88008800,0x440000000000),
(0x40000000420,0x600000000000),
(0x240008400420,0xc00040000000),
(0x80208420,0x600000000000),
(0x284000000000,0x220000000000000),
(0x8080c20,0x600000000000),
(0x200008400420,0xc00040000000),
(0x8001a08100000000,0x20000000000000),
(0x80008c20,0x600040000000),
(0x4104400000000,0x8010000000000000),
(0x4105400140000,0x8000000000000000),
(0xc000a0002c40cfa0,0x400000000000),
(0x4000000000904,0x201000000000000),
(0x904,0x201000000000000),
(0x124,0x220000000000),
(0x1024,0x208000000000),
(0x80000000a0010924,0x200000000000000),
(0x808080830900,0x0),
(0x808080020900,0x4040000),
(0x8060866,0x40000000),
(0x1000000000001044,0x8200000000000000),
(0x200420,0x50000),
(0x1460,0x10001000000000),
(0x0,0x3000000000002),
(0x1024,0x2080000000000000),
(0x904,0x20100000000),
(0x4080438100000000,0x0),
(0x10000002120904,0x1000000000002),
(0x4011401002120904,0x0),
(0x4000438000001024,0x2000000000000000),
(0x40844,0x40200000),
(0x8240824,0x820000000000),
(0x602000000020000,0x1010000),
(0x200028101420,0x8000000000),
(0x1420,0x880000000000000),
(0x8100000000008920,0x200000000000000),
(0x104214000000000000,0x20000000000000006000),
(0x106a16000000000000,0x80200006000),
(0x104000000000104500000000,0x50000),
(0x100000000000524500000000,0x54240),
(0xa80200000000,0x4000000008020000c0006000),
(0x10401045000000000000,0x50000),
(0x8080000080011924,0x200000000000000),
(0x100010410000,0x10200000000),
(0x8000000020418920,0x200000000000000),
(0x20418924,0x20000000000),
(0x900,0x3000000000000),
(0x800000000000904,0x401000000000000),
(0x8008900,0x4100000),
(0x2800000024020904,0x1000000000000),
(0x12000008124,0x20000000000),
(0x2000001420,0x11000000000),
(0x20008924,0x20003000000),
(0x8008900,0x10100000),
(0x14001400,0x8010000000000000),
(0x1000020111424,0x80000000000000),
(0x1000020410124,0x8200000000000000),
(0x80000002c020c20,0x400000000000),
(0x800000000000c800000000,0x400000000000000040480000),
(0xc00000000000c900000000,0x90000),
(0x202120000000000000000,0x4000000000000000000240),
(0x200100000000000000000,0x4000010000000000000242),
(0x120010c299000000000000,0x4000002004c002408c2242),
(0x8200000000828200000000,0x82000000),
(0x81c081000000000000,0xc0000000),
(0x4008480000000000000000,0x20000080a000000000000),
(0x2104218000000000000,0x400800000000),
(0x21200000000,0x4000000042000000000240),
(0x4000420,0x60000000),
(0x4000000000005004,0x8008000000000000),
(0x20410924,0x8200000000000000),
(0x200024020000,0x480000000000),
(0x4804501000001d44,0x800000000000),
(0x80021201c0,0x200400000000),
(0xa080a8020904,0x4000000),
(0x8000904,0x4010000),
(0x8000a0230900,0x8000000000),
(0x80000000a0230900,0x80000000000000),
(0xc0004092a03309c4,0x800000000000),
(0x100000001044,0x820000000000),
(0x4080428100000904,0x0),
(0x4200521000000000,0x80000000000000),
(0xc0014280a0210000,0x0),
(0x8000904,0x2010000),
(0x2000006020904,0x1000000000000),
(0x80000010c4,0x820000000000),
(0x80000000a0020980,0x1000000000000000),
(0x6020904,0x1000000000000),
(0x40804280000010c4,0x8000000000000000),
(0x8000000180,0x300000000000),
(0x5000520000001044,0x8000000000000000),
(0x8001a8200904,0x20002000000),
(0x10000002120904,0x1000000000000),
(0xa1209c0,0x9000000040000000),
(0x4010408000001cc4,0x8000800000000000),
(0x8000a0210904,0x20000000000),
(0x28002800,0x1080000000000000),
(0x4080400,0x800400000000),
(0x21600120000,0x20000000),
(0x2000000000002840,0x220000000000000),
(0x200000002840,0x22000000000),
(0x904,0x401000000000000),
(0x5000520100000904,0x0),
(0x20202020904,0x1000000000000),
(0x1cc4,0x820000000000),
(0x2840,0x224000000000000),
(0x106217000000000000,0x60000002),
(0x800000000000818000000000,0x40000000580000000000000),
(0x216000000120000,0x20000000),
(0x4000000000001400,0x40000000),
(0x4000000041801460,0x10000000000000),
(0x408041810602,0x0),
(0x4000c000400116e0,0x10000000004000),
(0xc0108810e02016a2,0x400000000000),
(0x40005015000000000000,0x10100004),
(0x10081400000602,0x1000000000000),
(0xa800a0000682,0x400000000),
(0x500400000000000000000000,0x8000000000000500c00000000),
(0x4011081440140602,0x0),
(0xc0118814c94416a2,0x4400000000000),
(0x40140814400016e2,0x200000),
(0x40108000c0100682,0x400000000),
(0x4000c000401416e0,0x80000000),
(0x8188000000000000,0x10000000118000000000),
(0x4000c000c00016e2,0x4000),
(0x4011081440100602,0x0),
(0x40110814c08016a2,0x40000),
(0x400000026,0x404000000000),
(0xc1018000c1001662,0x100000),
(0x4000c004c00016c0,0x10000000004000),
(0xc180000000000000,0x1000000000001180c000),
(0x40008000c0003ec2,0x10000000004000),
(0x4001c105400016c0,0x1000004000),
(0x4011090440100602,0x0),
(0x6a14000040100280,0x200000),
(0x2810000000000000,0x10800000000000000000),
(0x428000000000000000000000,0x80000004a8000000000),
(0x800091c000000000000,0xc0100),
(0x48d000c00000000000000000,0x20000000006ad000000000),
(0x25102700000000,0x100000000000000),
(0xc02ec2,0x290000),
(0x2ec2,0x310000),
(0x80000002840,0x402000000000),
(0x2000000000952400000000,0x1500000000008004),
(0xa00180000682,0x40000),
(0x12001200000000000000000,0x100000000000c00090004),
(0x284000005200000000000000,0x8000006ac010800000),
(0x10005200000000000000,0x400000424000000000),
(0x804280000000000000,0x400000424000000000),
(0x48d000804280000000000000,0x20000000006ad000000000),
(0x4010080440141642,0x0),
(0x5004080040042800,0x400080800000),
(0x92401040000,0x800000),
(0x808180000000000000,0x400000000081400000),
(0x480400000000590400000000,0x11000000),
(0xc900808180000000000000,0x981400000),
(0x200200000402,0x480000004000),
(0x280200002ec2,0x10400000000),
(0x408000000000428100000000,0x201000000000000),
(0x8000000000818000000000,0x4000000000000081400000),
(0x144000009d26000000000000,0xc2495600000),
(0x4000000040001400,0x100),
(0x4010952fc0003fc2,0x6ac000044020),
(0x4110912ec0003fc2,0x480000000000)
]
private def seg1 : List (Nat × Nat) := seg1_0 ++ seg1_1 ++ seg1_2
private def seg2_0 : List (Nat × Nat) := [
(0x900,0x30000),
(0x900,0x300000000),
(0x800000840,0x402000000000),
(0x2284260000,0x0),
(0x800000840,0x400200000000),
(0x2a0020000,0x400800000000),
(0x401400000000,0x8400000000000000),
(0x81200000000000000000,0x4000008160000000000000),
(0x80a280a280000000000000000,0x0),
(0x4081000000000000,0x8000000000048810000),
(0x42005210000000000000,0x1000),
(0x840,0x400200000000),
(0x21200000000,0x140000000000000),
(0x8000802100008900,0x240000000000000),
(0x8011801180000000000000000,0x11000000000),
(0x228426000000000000,0x0),
(0x400050040000,0x200800000000),
(0x4680000000000000000,0x40000040c000000600000),
(0x2000000020120000,0x140000000000000),
(0x284000000000,0x20000002a40000000000000),
(0x284000000000,0x400000006840000000000000),
(0x0,0x102),
(0x0,0x802),
(0x0,0x204),
(0x0,0x404),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x60),
(0x0,0xa0),
(0x0,0x140),
(0x0,0x8040),
(0x0,0x480),
(0x0,0x1080),
(0x0,0x8400),
(0x0,0x9000),
(0x0,0x30000000000000002),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x300000000000000020),
(0x0,0x500000000000000040),
(0x0,0x900000000000000080),
(0x0,0x4100000000000000400),
(0x0,0x10100000000000001000),
(0x0,0x300000000000000000002),
(0x0,0x500000000000000000004),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x3000000000000000000020),
(0x0,0x5000000000000000000040),
(0x0,0x9000000000000000000080),
(0x0,0x41000000000000000000400),
(0x0,0x101000000000000000001000),
(0x0,0x3000000000000000000000002),
(0x0,0x201000000000000000000000200),
(0x0,0x1010000000000000000000001000),
(0x0,0x50000000000000000000000000004),
(0x0,0x500000000000000000000000000040),
(0x1280120,0x0),
(0x4280420,0x0),
(0xc800c0,0x0),
(0x8480840,0x0),
(0x1880180,0x0),
(0x2880280,0x0),
(0x9080900,0x0),
(0x6080600,0x0),
(0x12800000120,0x0),
(0x42800000420,0x0),
(0xc8000000c0,0x0),
(0x84800000840,0x0),
(0x18800000180,0x0),
(0x28800000280,0x0),
(0x90800000900,0x0),
(0x60800000600,0x0),
(0x128000000000120,0x0),
(0x428000000000420,0x0),
(0xc80000000000c0,0x0),
(0x848000000000840,0x0),
(0x188000000000180,0x0),
(0x288000000000280,0x0),
(0x908000000000900,0x0),
(0x608000000000600,0x0),
(0x2800280020,0x0),
(0x4800480040,0x0),
(0x8800880080,0x0),
(0x10801080100,0x0),
(0x20802080200,0x0),
(0x80808080800,0x0),
(0x28000000280020,0x0),
(0x88000000880080,0x0),
(0x108000001080100,0x0),
(0x208000002080200,0x0),
(0x408000004080400,0x0),
(0x808000008080800,0x0),
(0x28002800000020,0x0),
(0x48004800000040,0x0),
(0x88008800000080,0x0),
(0x108010800000100,0x0),
(0x208020800000200,0x0),
(0x408040800000400,0x0),
(0x808080800000800,0x0),
(0x8000800080000,0x0),
(0x8100000000008980,0x400000000000000),
(0xf00100000000,0x800000000000040090000),
(0x212000000000000,0x400000025200000000),
(0x28000005280000000000000000,0x500000000000000),
(0x8000005e80000000000000000,0x5e0000000000000),
(0x4001410051010000000000000000,0x1100000000000000),
(0x18000000004a1e00000000,0x204000000000000),
(0x4001000040910000000000000000,0x90000000000000),
(0x2120000,0x140000000000000),
(0x108000000000100,0x100200000000),
(0x1000020410000,0x300000000000000),
(0x480000000008c0,0x400000000000000),
(0x600,0x800400000000),
(0x810000000080c100000000,0x8040000000000000),
(0xa84000000000,0x8000008040000028800000),
(0x212000000000000,0x1000000031200000000),
(0x12c01200000000000000000,0xc00000000),
(0xbcc3000008c0,0x9400000028800002),
(0x40c051c00000000000000000,0x1180404000000000),
(0x4014000008174380,0x400000041000000),
(0x1440000000000000,0x80000000944000000000),
(0x1440000000000000,0x1000000154000000000),
(0x4000000000004280,0x820000000000000),
(0x400000000000600,0x8004000000000000),
(0x800000038003800000000000000000,0x300000000000000),
(0x600,0x80040000),
(0x280,0x20040000),
(0x102000000000952000000000,0x8500000000000000),
(0x80000001c001c00000000000000000,0x140000000000000),
(0x2212001200000000,0x400000000),
(0x80008180,0x10100000),
(0x180,0x30000000),
(0x2840000000000000,0x20000002a4000000000),
(0x29202020000000000000000,0x9000000000),
(0x4000000000004280,0x2020000000000000),
(0x142000000000,0x8000000000000014a00000),
(0x280,0x200400000000),
(0x9400802000008100,0x50001000000000),
(0x19909080000000000000000,0x2000000110409900000000),
(0x2840000000000000,0x40000000684000000000),
(0xa00200000000,0x100000009000000000003002),
(0x100000000000144000000000,0x800000008440000000000000),
(0x2200000000842600000000,0x0),
(0xa40200000000,0x100000008400000000003002),
(0x200000000a42600000000,0x8400000000002020),
(0x40005314000000000000,0x3041000),
(0x162014000000,0x8000000),
(0x900,0x10020000),
(0x900,0x100200000000),
(0x600,0x500000000),
(0x1420000000000000,0x80000014a000000000),
(0xa00000000000a00300000000,0x2),
(0xc18801800000000000000000,0x0),
(0x1640000000000000,0x800000024014800000),
(0x1440000000000000,0x80000000000094400000),
(0x1420000000000000,0x800000000014a00000),
(0x100000000000144000000000,0x800000000000000084400000),
(0x1600000000000000,0x1000000030015000000),
(0x80808083000000000000,0x2),
(0xa022000080000840,0x40000000),
(0x80000081c000c00000000000000000,0x814000000000),
(0x1640000000000000,0x800000148002400000),
(0x8180,0x10100000),
(0x1061000010010000,0x2000000),
(0x1420000090008980,0x2400000),
(0x1620000000000000,0x80000000940002200000),
(0x80208122000000000000,0x1020000),
(0x81800000000000000000,0x100000000000000091800000),
(0x2840,0x40200000),
(0x8000000000008900,0x3000000000000),
(0x420000000001422,0x0),
(0xa022800200000000,0x400000000000),
(0x102600240900,0x0),
(0x900,0x1002000000000000),
(0x840,0x40020000),
(0x6080000000000000000,0x1000000000000000006090000),
(0x108081000000000000000000,0x100000011014a000000020),
(0xa84000000000,0x8000002880000080400000),
(0x8000a00100000000,0x204000000000000),
(0x1440000000000000,0x1000000000015400000),
(0x12400000000,0x20000000324000000000000),
(0x2000000000952000000000,0x9500000000000000),
(0x244804400000000000000000,0x10000000000000000000),
(0x2cc100000000,0x20000000e0000000002020),
(0x144000000000,0x800000009440000000000000),
(0x20102013000000000000,0x2),
(0x800000008900,0x20100000000),
(0x952001000000000000000000,0x100000000000001020),
(0x418001102810000000000000,0x68800000),
(0xa0a001002810ac4000000000,0x1000085e0000068d00020),
(0x428000800000000000000000,0x20000000620000000000),
(0x106213000000000000,0x620000000002),
(0x840000000000840,0x40200000),
(0x2810000000000000,0xa00000),
(0x289000800000000000000000,0x289000000000),
(0xc900000000000000000000,0x10000000d900000000),
(0x40104214000000000000,0x20000000000000000000),
(0x800380,0x60000000),
(0x10000000004a1e00000000,0xc00000a000000),
(0xa840000000000000,0x800000804028800000),
(0x800282000000000000,0x80000000a0200000000),
(0x2000000000952000000000,0x95000000),
(0xa840000000000000,0x800000288080400000),
(0x400040005900,0x200020000),
(0x400040010900,0x200020000),
(0x85c080809520000000000000,0x95e000000000),
(0x10000000004a1e00000000,0xa000000000c0000),
(0x1620000000000000,0x80000000022094000000),
(0x808000000000818300000000,0x0),
(0x80208023000000000000,0x2),
(0x10000000004a1e00000000,0x20c0000),
(0x808000000000800,0x300000000),
(0x142000000000,0x80000014a0000000000000),
(0x2810000000000000,0x800000289000000000),
(0x1440,0x110000000000000),
(0x600,0x5000000000000),
(0xa800000080000000,0x40200000),
(0x401000000000421400000000,0x204000000000000),
(0x400000005200,0x210000000000),
(0x1600,0x210100000000),
(0x8000802100000000,0xa00000000000000),
(0x42800000000,0x400000004428000000000000),
(0x104210000000000000,0x80000004a0000000000),
(0x8000a8000000,0x402000000000),
(0x602,0x1010000),
(0x1440,0x801000000000),
(0x602,0x101000000000000),
(0x20852e000000000000,0x10a00000000),
(0x80208122000000000000,0x10200000000),
(0x602,0x8010000),
(0x602,0x80100000000),
(0x602,0x10100000000),
(0x40005200,0x21000000),
(0xa8010000a0000602,0x0),
(0x2800000008100000,0x9000000040000000),
(0x800000008082,0x180000000000),
(0x600,0x8004000000000000),
(0x144000000000,0x10000001540000000000000),
(0x3c0,0x980000000000),
(0x100014200000,0x9000000000),
(0x281000000000,0xa00000),
(0x14200000,0x90000000000000),
(0x14200000,0x880000000000000),
(0x142000000000,0x90000000000000),
(0x209522000000000000,0x940001020000),
(0xa000a003000000000000,0x300000000),
(0x281000000000,0x10800000),
(0x8000000000008082,0x1800000000000000),
(0x500140000900,0x20000),
(0x100212000000000000,0x800000008020a000000),
(0x42200000000000000000000,0x80000000c2200000000),
(0xa00000000000a80200000000,0x802000000000000),
(0x12800000000,0x200000002128000000000000),
(0x410000000010c100000000,0x10800000),
(0x410000000010c100000000,0x1080000000000000),
(0x106a1f000000000000,0x200848000002),
(0x814011c00000104400000000,0x1015c0000000840000),
(0x80000001c001c00000000000000000,0x14000000000),
(0x1440000000000000,0x1100000),
(0x410000000000418400000000,0x840000),
(0x8100000000008980,0x1000000000000000),
(0x100000000008980,0x1000000000000000),
(0x800000008022,0x404000000000),
(0x280,0x2004000000000000),
(0x2800a840000000000000,0x804000000000),
(0x800000008900,0x40100000000),
(0x422,0x480000000000),
(0xa84000000000000000000000,0x800000804028800000),
(0x1000120,0x60000000),
(0x1420,0x90000000000000),
(0x1420,0x9000000000),
(0x1000010001001180,0x800060000000),
(0x500000000000520400000000,0x204000000000000),
(0x400000000000418000000000,0x100000001180000000000000),
(0x400100000000509100000000,0x0),
(0x100000000a0c100000000,0x8040000020800000),
(0x8080800,0x908000000000),
(0x1a081000000000000000000,0x100000000014a000000000),
(0x4000000000104400000000,0x8000001084000000000000),
(0x812c01200000000000000000,0x0),
(0x1400000000081600000000,0x802000000000000),
(0x201028120000000000000000,0x802000000000000),
(0x20402c400000000000000000,0xc00000000000000),
(0x4000000000004220000000000000000,0x8000000000000000822000000000000),
(0x428000000000,0x200000000000000062800000),
(0x200100000000a04100000000,0x8040000000000000),
(0x20800000000029800000000,0x80),
(0x840084c000000000000,0xc0000),
(0x20200000000029200000000,0x80),
(0x422,0x48000000),
(0x2104218000000000000,0x40080000),
(0x14a000000000000000000000,0x14a000000000),
(0x4280000000000000,0x20000042a000000000),
(0x142804200000000000000000,0x100800000000),
(0x400000004480000000000000000,0x8000000000008048000000000000),
(0x800088a088a00000000000000000,0x0),
(0x120216000000000000,0x2040000),
(0x84800000000,0x20000084a000000000000),
(0x8082808280000000000000000,0x820000000000000),
(0xd040000000000000000,0x10000000c00000005040000),
(0x1420,0x88000000000),
(0x201320100000000000000000,0x2),
(0x8100000,0x9080000040000000),
(0x10400000924,0x400000000000),
(0x8800000000038800000000,0x3000000),
(0x800680060,0x400000000000),
(0x2020292000000000000,0x80),
(0x12c0000000000000000,0x200000002120000000000000),
(0x1024,0x20800000),
(0x1420,0x8800000),
(0xa001000000000000,0x80000a00900000000),
(0x1420,0x900000),
(0x40015081000000000000,0x10800000),
(0x1600100f00,0x10000),
(0x40005201000000000000,0x1000000110000000000),
(0x124000000000000,0x2000000032400000000),
(0x280000000000000000,0x200002002120030400000000),
(0x600,0x50000),
(0x42200000000,0x8000000000000000c220000),
(0x1600,0x21010000),
(0x18800000000,0x100000001188000000000000),
(0x802000000000802300000000,0x2),
(0x1041000000000000,0x1000000000011410000),
(0x2001f0c1000000000000,0x10800000),
(0x2840000088008022,0x51000000),
(0x80008022,0x40400000),
(0x904000000000602,0x10000),
(0x8441620,0x8010000000000000),
(0x10000000006a1700000000,0x6800),
(0x8000000000008120,0x50000000000000),
(0x828282000000000000,0x820000000000),
(0x1620,0xa01000000000),
(0x281008100814000000000000,0x200400000000),
(0x20410000,0x300000000000000),
(0x8180,0x1010000000000000),
(0x8022,0x404000000000),
(0x40000000420,0x600000000000),
(0x284000000000,0x220000000000000),
(0x4104400000000,0x8010000000000000),
(0x904,0x201000000000000),
(0x124,0x220000000000),
(0x1024,0x208000000000),
(0x808080830900,0x0),
(0x1000000000001044,0x8200000000000000),
(0x1024,0x2080000000000000),
(0x904,0x20100000000),
(0x40844,0x40200000),
(0x1420,0x880000000000000),
(0x8100000000008920,0x200000000000000),
(0x104000000000104500000000,0x50000),
(0x100000000000524500000000,0x54240),
(0xa80200000000,0x4000000008020000c0006000),
(0x10401045000000000000,0x50000),
(0x100010410000,0x10200000000),
(0x20418924,0x20000000000),
(0x900,0x3000000000000),
(0x800000000000904,0x401000000000000),
(0x8008900,0x4100000),
(0x2800000024020904,0x1000000000000),
(0x2000001420,0x11000000000),
(0x14001400,0x8010000000000000),
(0x800000000000c800000000,0x400000000000000040480000),
(0xc00000000000c900000000,0x90000),
(0x202120000000000000000,0x4000000000000000000240),
(0x8200000000828200000000,0x82000000),
(0x81c081000000000000,0xc0000000),
(0x4000420,0x60000000),
(0x100000001044,0x820000000000),
(0x80000010c4,0x820000000000),
(0x80000000a0020980,0x1000000000000000),
(0x6020904,0x1000000000000),
(0x5000520000001044,0x8000000000000000),
(0x10000002120904,0x1000000000000),
(0x8000a0210904,0x20000000000),
(0x21600120000,0x20000000),
(0x2000000000002840,0x220000000000000),
(0x200000002840,0x22000000000),
(0x904,0x401000000000000),
(0x20202020904,0x1000000000000),
(0x106217000000000000,0x60000002),
(0x408041810602,0x0),
(0x400000026,0x404000000000),
(0x2810000000000000,0x10800000000000000000),
(0x180,0x3000000000000000),
(0x8120,0x50000000000000),
(0x8000000000008180,0x410000000000000),
(0x1440800081a0,0x100000),
(0x8180,0x410000000000000),
(0x1440000000000000,0x80100000),
(0x810000008920,0x400000000000),
(0x4000000000,0x11080100000),
(0xb44600000000,0x200000a460000004041002),
(0x2000000000102600000000,0x40000000000000004041002),
(0x2000000000942600000000,0x4041002),
(0x2217000000000000,0x10000000000000001002),
(0x4210000000000000,0x400000425000000000)
]
private def seg2_1 : List (Nat × Nat) := [
(0x56c5b52340090940,0xa028424094000002),
(0x4808c0,0x10000000),
(0x2804282000000000000,0x4002),
(0x2840,0x402000000000),
(0x2219000000000000,0x400000025020090000),
(0x814000000000000,0x800000089400000000),
(0x102a19000000000000,0xa0020090000),
(0x104100000000,0x10000001141000000000000),
(0x8000a023000000000000,0x202000000002),
(0xa000a8020000000000000000,0x802000000000000),
(0x601011e00006500100000000,0xa0001095c00a9621095002),
(0x600100000000f00100000000,0x9000000000000000),
(0x164400000000,0x8000001480000002c40000),
(0x14001460000000000000,0x600000),
(0x8000000000408100000000,0x200000000000000004002),
(0x180,0x300000000000),
(0xa00000000000a80200000000,0x8020000),
(0x106217000000000000,0x2044002),
(0x142400000000,0x80000010a0000000000000),
(0x818001000000000000000000,0x100000809000000000),
(0x800200008082,0x1400000200),
(0x2000000008082,0x404000000000000),
(0x8000808300008980,0x4100000000000),
(0x904,0x4010000),
(0xa003800089c0,0x20002100200),
(0x810000008980,0x100000000000),
(0xa00100008000a940,0x200000002000000),
(0x81c0000000000000000,0x800000000c000008900000),
(0x2012001000000980,0x100000000000),
(0x500100000000,0x200000000000000005002),
(0x800000900,0x40100000000),
(0x40045104000000000000,0x11000000),
(0x81008980,0x10000000),
(0x8180,0x4100000),
(0x201a0012000008c0,0x8500000000000000),
(0x2012000000100980,0x10000000),
(0x100010018900,0x400202000000),
(0x100010008904,0x400202000000),
(0x14000000000081a0,0x10000000100000),
(0x904,0x2010000),
(0x10000000000081a0,0x10000000100000),
(0x124,0x2200000000000000),
(0x100110010800,0x400002000220),
(0x2212001200000124,0x0),
(0x8120,0x2400000),
(0x8c0,0x92000000),
(0x80222002a8c0,0x12000000),
(0x1002120000,0x14000000000),
(0x602000000020904,0x10000),
(0x1440100081a0,0x100000),
(0x848084800000000000000000,0x8480000000000000),
(0xa40a84c00000000000000000,0x20000085c00a0220080000),
(0x4214000000000000,0x200000020400004020),
(0x420000000000528000000000,0x10800000),
(0x401042140000000000000000,0x204000000000000),
(0x404000c00000000000000000,0x20000000a06ad008200020),
(0x421000000000000000000000,0x400000000000000000425000000000),
(0x812200000000,0x4000008060000000000000),
(0x2400000000012600000000,0x1020000),
(0x812200000000,0x4000000000000080600000),
(0x2000000020904,0x8004000000010000),
(0x60200000904,0x1000000000000),
(0x10001044,0x82000000),
(0x602000200000904,0x100000000),
(0x404000804210000000000000,0x20000000a06ad008200020),
(0x106217000000000000,0x600000000002),
(0x4000000000844,0x220000000000000),
(0x2216001200000000,0x0),
(0x420042a000000000000,0xa00000000),
(0x812000000000,0x4000008160000000000000),
(0x400000000000410400000000,0x100000105000000000000),
(0x10201200000980,0x1000000000000000),
(0x60200000904,0x10000),
(0x40104015000000000000,0x500000000),
(0x904,0x40100000000),
(0x10201025000000000000,0x500000000),
(0x40200000000260200000000,0x22000000),
(0x400001044,0x10200000000),
(0x201200100980,0x10000000),
(0x2810001000001424,0x8000000000),
(0x800000000000844,0x8200000000000000),
(0xa00188010904,0x2000000),
(0x602000000000904,0x100000000),
(0x90000000904,0x800000000000),
(0x21000000000021a00000000,0xa000000000000),
(0x20800000000068800000000,0x480000000000000),
(0x20000000000068a00000000,0x4800000000a0000),
(0x480000000004c800000000,0x480000000000000),
(0x1000001424,0x80008000000000),
(0x892081000000000000000000,0x40000000000000000000),
(0x60000000000060a00000000,0xa000000000000),
(0x818000000000,0x40000000000000085800000),
(0x8000a800000000000000,0x200000282000000000),
(0x8920,0x424000000000),
(0x1204100008124,0x200000000000000),
(0x18924,0x20002000000),
(0x8900,0x441000000000),
(0x124,0x22000000),
(0x28800800000,0x80040000),
(0x40041404,0x80100002),
(0x8920,0x405000000000),
(0x204100018124,0x2000000),
(0x20000000000068a00000000,0xa000004800000),
(0x240000003620,0x80100000),
(0x40000000602,0x14000000000),
(0x60000001600,0x200000000000),
(0x28101424,0x80000000000000),
(0x21200000282000000000000,0x1000000030200000080),
(0xa001000000000000,0x800000000a0090000),
(0x80818000000000000,0x40000000c1000000000),
(0x1440000000000000,0x100000141000000040),
(0x805e80000000000000000,0x5e0000000000000),
(0x48000000000c4800000000,0xc00000000000000),
(0x2c001622,0x8010000001000000),
(0x40804380000000000000,0x3000000),
(0x10000000120,0x600000000000),
(0x80800000000085800000000,0x40),
(0x428000800000000000000000,0x200000422000000000),
(0x81a0,0x5000000000),
(0x810089a0,0x0),
(0x812000200000000000000000,0x100000811000000000),
(0xa0020000000000000000,0x80000a00a000000000000),
(0x8180,0x101000000000),
(0x8022,0x40400000),
(0x10081a0,0x40000002),
(0x2080288020,0x400000000000),
(0x8c20,0x400060000000),
(0x205120010000,0x1000000),
(0x21200000000,0x10000000000000003120000),
(0x10000020120980,0x1000000000000000),
(0x10809a80000000000000000,0x0),
(0xa00200000000,0x80000a00a000000000000),
(0x140016202840,0x0),
(0x1620a9c0,0x1000000000),
(0x6020904,0x100000000),
(0x201200008980,0x1000000000000000),
(0x2840,0x220000000000000),
(0x8180,0x41000000000),
(0x1440000081a0,0x100000),
(0x1201100008180,0x1000000000000000),
(0x200000000000a01300000000,0x80100002),
(0x1002120904,0x100000000),
(0x2000000088388820,0x1200000040000000),
(0x8980,0x124000000000),
(0x88288820,0x120000000000),
(0x1020110924,0x20000000000),
(0x1020120980,0x100000000000),
(0x52102211304189a4,0x400000000040),
(0x4000000000000400,0x0),
(0x800000000000a800,0x4020000000000000),
(0x2840,0x22000000000),
(0x602400050000904,0x200000000),
(0x420050000904,0x200000000),
(0x520150000904,0x0),
(0x12504052108924,0x0),
(0x244100000904,0x4020000000000000),
(0x12204102128924,0x2),
(0x8820800000008820,0x20000000000),
(0x8838001000008820,0x120000000000),
(0x41004184,0x20000000),
(0x800000000000a02300000000,0x20200002),
(0x880000008800,0x4400000000000000),
(0x2000a013000000000000,0x801000000002),
(0x40816000000000000,0x80000000801008020000),
(0x14100d1210000000000000000,0x1100c02000000000),
(0xa80100000000,0x8000008010000a0080000),
(0x1041000000000000,0x20000000000001042),
(0x500050050000000000000000,0x4),
(0x802300000000,0x1000008030000000000002),
(0x802300000000,0x40000000c020000000000002),
(0x8000000000008022,0x4040000000000000),
(0x28102800000081a2,0x4000000000000000),
(0x16001000000f00,0x100000000),
(0x80000212000081c0,0x2004000000000000),
(0x28480000000000000000,0x400000004840000000000000),
(0x8028900000000000000000,0x2890000000000000),
(0x8080000000008080,0x4040000),
(0x20128980,0x1000000000000000),
(0x21201c0,0x200400000000),
(0x2402000020000904,0x10000),
(0x14400000000081a0,0x100000),
(0x808000000000c20,0x60000000),
(0x808000000000800,0x40020000),
(0x2402201020028984,0x0),
(0x2400000020028980,0x1000000000000000),
(0x14401000000081a0,0x1000000000),
(0x34415010201289a4,0x200040000040),
(0x104000000000104500000000,0x5000000000000),
(0x2800201000008980,0x1000400000000000),
(0x2002201000000900,0x500000000000000),
(0x2010244020100900,0x4500000000000000),
(0x8820000080008820,0x2000000),
(0x8a3a001000008920,0x100000000000),
(0x81a0,0x1000100000),
(0x808000000000800,0x400200000000),
(0x1241120010018120,0x0),
(0x24402000000081a0,0x1000000000),
(0x8820000000008820,0x24000000000),
(0x8828000000008820,0x12000000),
(0x2012001220100900,0x108000000000000),
(0x2841000020008120,0x2000000),
(0x24400000200081a0,0x100000),
(0x8020000000008420,0x60000000),
(0x12801208426000000000000,0xa00000000),
(0x2443200020008d00,0x40000000),
(0x8800000000008800,0x44000000),
(0x8020000000008020,0x40400000),
(0x2000244081a0,0x1000000000),
(0x808000000000c20,0x40050000),
(0x8020000004208420,0x40000000),
(0x20212000000000000,0x80000000000082100000),
(0xa00200000000000000000000,0x8000000000000a00a00000000),
(0x244800000000000000000000,0x80000000a44800000000),
(0x800a858000000000000,0xa04800000040),
(0x1041101002120980,0x200400000000),
(0xa051200100000000,0x0),
(0x2840200000008422,0x400000000000),
(0xa800401460100602,0x0),
(0xa003a00000000900,0x0),
(0x8021000010001944,0x22000000),
(0x602500150000904,0x0),
(0x281000000000,0x8000002890000000000000),
(0x20002840,0x2200000),
(0x8026000000220600,0x0),
(0x208c0,0x140000090000000),
(0x500000000000520100000000,0x200),
(0x80220000200228c0,0x12000000),
(0x440,0x8000000000000000),
(0x422,0x800000000000000),
(0x8580,0x0),
(0xa0020000,0x400800000000),
(0x4280,0x82000000000),
(0x201200000000,0x11000000),
(0x4280000000000000,0x202000000000),
(0x284000000000,0x40200000),
(0xa00100000000,0x2040000),
(0x8022,0x4040000000000000),
(0x4014000000000000,0x84000000),
(0x8120,0x24000000000),
(0x2840,0x2200000),
(0x500100000000,0xa000000000000),
(0x81400000000,0x4800000),
(0x100000000000000000,0x4000010000000000000242),
(0x400000000000420,0x2000000000000000),
(0x8c20,0x600000000000),
(0x204000000420,0x8000400000000000),
(0x244000000420,0x8000000000000000),
(0xa0010000,0x20400000000),
(0x10410000,0x10200000000),
(0x808000020900,0x4040000),
(0x602000000000904,0x10000),
(0x2000000000904,0x8004000000010000),
(0x1000000081a0,0x10001000000000),
(0x8924,0x20002000000),
(0x808100000000,0x4040000),
(0x14400000000081a0,0x1000000000),
(0x1440000081a0,0x10000000000000),
(0x2012000000008980,0x10000000),
(0x800000008400420,0x8000000040000000),
(0x408a00100000400,0x840000),
(0x21200028900,0x64000000),
(0x204035e00000000000000000,0x15e0000000000000),
(0x80a000002a12bcc100000000,0x95e0033e68d03020),
(0x818000000000000000000000,0x4000000858000000000),
(0x602,0x100010000),
(0x81a0,0x10001000000000),
(0x2000009504,0x21000000000),
(0x2840200000000400,0x400000004040),
(0x1424,0x8000800000),
(0x81c000801400000000000000,0x8000020095c002200000),
(0x4000000000000000,0x4),
(0x4000000000000000,0x80),
(0x124010001240,0x200000),
(0x1220100000001220,0x80000000000),
(0x2013201000000900,0x0),
(0x500100000000,0x800005009000000000000),
(0x8083000000001d60,0x100000),
(0x9293000010101d64,0x0),
(0x100042000000000000000000,0x20200042a0000000000000),
(0x20102812000000000000,0x8020000),
(0xa000a802000000000000,0x80200000000),
(0x4280000000000000000,0x400000004428000000000000),
(0x400100000000508100000000,0x1080000000000000),
(0x100000000000502500000000,0x4020000000000004),
(0x408100001622,0x8000000),
(0x8000882088200000000000000000,0x82000000000),
(0x808081000000000000,0x4000000840004010000),
(0x808081000000000000,0x4000000040184000000),
(0xa802000000000000,0x10080000),
(0x2001a051000000000000,0x0),
(0x818000000000,0x101000000000000000000000),
(0x100016000000000000,0x80000000e00000000),
(0x20202920000000000000000,0x90000000000000),
(0x4210400008c0,0x90000000),
(0x500550000600,0x0),
(0x802200000000000000000000,0x400000000000000000806200000000),
(0x100016000000000000,0x800000000000e0000),
(0xa000a0000000000000000000,0x80000000000000000a00800000000),
(0x80000a00aa0000000000000000000,0xa00a00000000),
(0x502110010000000000000000,0x402000000000),
(0x28000000000020,0x60000000),
(0x80008022000000000000,0x8000000082200000000),
(0x480,0x4000000000000000),
(0x2216000000120000,0x0),
(0x282000000020000,0x20200000),
(0xa0a2800200000000,0x0),
(0x840,0x4002000000000000),
(0x428040001124,0x20000000),
(0x20000000000420,0x5000000000000),
(0x9a33800000001d60,0x2000000000000080),
(0x100904,0x140000000010000),
(0x8000000000001460,0x4000000000000082),
(0x8001800100000600,0x40000),
(0x401040150000000000000000,0x4),
(0x20102813000000000000,0x0),
(0x140816000000000000,0x80200000000),
(0x602,0x1000100000000),
(0x2000a851000000000000,0x800),
(0x80808083000000000000,0x300000000),
(0xa802102000241024,0x200000000000),
(0x428000000000,0x20200000),
(0x8091001100011460,0x0),
(0x400000000000501500000000,0x10100004),
(0xa800000000001462,0x4000000000000080),
(0x1220000010001220,0x8000000),
(0x80c1000000000000,0x8000000804000000880),
(0x8082808280000000000000000,0x82000000000),
(0x800094c000000000000,0x140000c0000),
(0x68000000080060,0x40000000),
(0x281808100000000000000000,0x200800000000),
(0x800094c000000000000,0xc01400000),
(0x8828000000001662,0x6400000000000080),
(0x2c56000000009f00,0x10000),
(0x400808100019520,0x1000100000),
(0x8120,0x5000000000),
(0x844004000001620,0x8000000100000000),
(0x814000000001420,0x208000000000),
(0x1061000000018180,0x100000),
(0x3011100100110180,0x0),
(0x4280000000000000,0x800000000004a800000),
(0x40804281000000000000,0x200),
(0x60a00000000,0x10000000a000000000600),
(0x28400000000000000000,0x2000000000000002a400000),
(0x20000000000061a00000000,0xa000000000400),
(0x8000000000000000000,0x2004000000000006a400000),
(0x802600000000,0x80000000822000080040000),
(0x5001000000000940,0x200000000),
(0x201200008980,0x10000000),
(0x904,0x1000100000000),
(0x2041000100008980,0x120000000000),
(0x200000000006e1a00000000,0x68000000000a0400),
(0x8120000000000000,0x400000816000000000),
(0x8426000000000000,0x8000000000008220000),
(0x24028400000528000000000,0x6800000010800000),
(0x1201120110000904,0x0),
(0x1c4808400000060800000000,0x20000002a40000000000400),
(0x60110000000000000000,0x4000000000000006000000000000400),
(0x110000000060110000000000000000,0x6000000000000000),
(0x204020400000000000000000,0x40000000000000006040000000000000),
(0x8000844,0x82200000),
(0x500100000940,0x20000),
(0x44000000000344000000000,0x3000),
(0x80020000000089c6,0x4600000000000000),
(0x140010000840,0x200c0000000),
(0x146010008180,0x100000),
(0x5001000000000940,0x20000),
(0x4000000000004104,0x2200000000000000),
(0x2000281000000000,0xa0000000000000),
(0x256401000000000000000000,0x10000006500002420),
(0x5201000050000904,0x0),
(0x20128980,0x100000000000),
(0x1600100000000904,0x100000000),
(0xa0010000200009c4,0x12000000),
(0x2000000000852e00000000,0x10e000000000000),
(0x40015081000000000000,0x108000000000),
(0x284040c04280000000000000,0x2a8000000000),
(0x240220028980,0x100000000000),
(0x8000a083000000000000,0x208000000002),
(0x50010940,0x200000000),
(0x20050000944,0x200000000),
(0x500000000000520400000000,0x2040000),
(0x208000000000ac0,0x90000000),
(0x844,0x4021000000000000),
(0x8422000200002840,0x400000000000),
(0x942f10002212a9c4,0x6000000010000400),
(0x8002000002128980,0x2400000000000000),
(0x2048000028c0,0x100000000000),
(0x4120c1000000000000,0x208000000000),
(0xd4231000201209c4,0x2000000010000020),
(0xd0230000000089c4,0x2000000000000020),
(0xd6220001100189c4,0x2000100000000020),
(0xd0220000000089c4,0x2000000000000020),
(0x80,0x2020000000002020),
(0x20000000a800,0x440000000000),
(0x2000a800,0x44000000),
(0x5000500110012944,0x0),
(0xb803000000028bc0,0x120100000000002),
(0x1400100089c0,0xc01000100000),
(0x80210000000128c0,0x12000000),
(0xd0210000000289c4,0x2002000000000020)
]
private def seg2_2 : List (Nat × Nat) := [
(0x1600000010000904,0x10000),
(0xf0210000000289c4,0x2000000002020),
(0x80050c12a1a00000000,0x11a91c16a400400),
(0x20000000000160000000000,0x1000000000000000001400),
(0xa022000000000840,0x40400000),
(0x4211000040100904,0x0),
(0x282000000022840,0x300000),
(0x142110200904,0x0),
(0x102014210904,0x0),
(0xa453200000008980,0x0),
(0x212000002028984,0x1000000000000),
(0x2612000000028984,0x1001000000200000),
(0xe21000004000a840,0x1000000000200000),
(0x8000000000008984,0x1420),
(0x4011000100000000,0x840000000000),
(0x160010000904,0x10000),
(0x8000000000018924,0x200000002000000),
(0x8800020200008904,0x400000010000),
(0xe0131000100089e4,0x1300000000000000),
(0x42110000001009c4,0x1000000000200000),
(0xe0131000100089e4,0x1100000000000000),
(0x20121000000089e4,0x1001000000000000),
(0x400000000089c0,0x1000000040200000),
(0x8000002000008820,0x4000440000000000),
(0x801200000000000000000,0x20020000324000000000000),
(0x104000000000144100000000,0x400),
(0x2000a851000000000000,0x804008010000),
(0x2000a013000000000000,0x80100002),
(0x400041800000520100000000,0x1180000000000200),
(0x8022802280000000000000000,0x220000000000000),
(0xa002000000008840,0x4000000044000000),
(0x410401000000000000000000,0x80000000c00400000000),
(0xa800000000000840,0x40200000),
(0x100016600000520100000000,0x4400000000000200),
(0x12000000124,0x200000000000),
(0xa2133600102089e4,0x4000000000000000),
(0x5041000010010000,0x200000),
(0x240800280000000000000000,0x400080000000a44800000000),
(0x401400000000000000000000,0x80000000c01400000000),
(0x8000000000008924,0x200000002000000),
(0x5001021002100940,0x0),
(0x1041100000008924,0x20000000000),
(0x26123001020089c4,0x1000000000000),
(0x284100000000,0x2000000801000020600000),
(0x200000000000a84100000000,0x801000080400000),
(0x216000000000000,0x10000000000002041002),
(0x210021a000000000000,0xa00000000),
(0x5210000000000000,0x200000000042201000),
(0x2005298000000000000,0x9040081000),
(0x204820410000044800000000,0x400),
(0x146500000000,0x8000000600000100c0400),
(0x80000000004088c4,0x400000044000000),
(0x8000000000008820,0x6400000012000000),
(0x1020102c00000020,0x2000000000000000),
(0x106400000000,0x8000000600000100c0000),
(0x81000000000089a0,0x0),
(0x10401045000000000000,0x500000000),
(0x40000008c008c00000000000000000,0x880000000000000),
(0x8002201000008920,0x4500120000000000),
(0x42a000200000000000000000,0x42a000000000),
(0x21200028120,0x400000),
(0x4014000000000000,0x800000000000c0140000),
(0x8083000000000000,0x40000808400000002),
(0x1240000000000000000,0x200000002124000000000000),
(0x40014091000000000000,0x9000000000),
(0x20002c500000042200000000,0xc60000000000042),
(0x241026000000000000,0x1002),
(0x2005292000000000000,0x9040021000),
(0x280028a000000000000,0xa00000000),
(0x92021200020089a4,0x100200000000040),
(0x800280a2000000000000,0xa00000),
(0x8000001000108020,0x640012000000),
(0x648000000000000,0x80000000840800000000),
(0x21200008120,0x40400000),
(0x2840000000400000,0x40200000),
(0x2813000000000000,0x10000000000000003000),
(0x410000004184,0x200000000000),
(0x10000008180,0x40400000000),
(0x280000000000000000,0x4000080044200c2200000000),
(0x408042810000000000000000,0x200),
(0x200000000000244000000000,0x400000004400000000004040),
(0x9641121020128924,0x2000010000040),
(0x4000000000144000000000,0x1000000000000000001400),
(0x1045000000000000,0x100000000500001040),
(0x120120000144800000000,0x20000000c0a000100003640),
(0x92501242001288a0,0x6402001110000000),
(0x10c1000000000000,0x2000000000010800240),
(0x200052d5164a02108020,0xc02001554c03640),
(0x2002a180000160a00000000,0x2c0a000000001400),
(0x200021a0000160000000000,0xa000000001400),
(0x52d9020800000080,0x1050801040),
(0x88008081000000000000,0x40010000d00000511800000),
(0x44800000000,0xd0000000),
(0xb0411210020089a4,0x12000000000040),
(0x2000a851000000000000,0x80180400000),
(0x20006020000000000000000,0x100000000000000000402),
(0x8080858000000000000,0x40),
(0x8820,0x120064000000),
(0x1602001012108924,0x120040000000),
(0x92030011121089a4,0x2000120040000000),
(0x42a000004280000000000000,0x42a000000000),
(0x2020292000000000000,0x900000),
(0x4011004104480000,0x900000000000),
(0x212000000000000,0x1000000030001120000),
(0x102014210000000000000000,0x400),
(0x8000021002108000,0x100064000000),
(0x96432212101089a4,0x40),
(0x9640005112108924,0x2002120000000000),
(0x8010001000008820,0x6002120000000000),
(0x1ac0000000000000000,0x200000002108000000000000),
(0x10c1000000000000,0x2000000108000000240),
(0x2040000000002c4100000000,0x0),
(0x200020000000a85300000000,0x40000802408080040440),
(0x81600000000,0x800000000802000080140000),
(0x8800800000008882,0x100000000000),
(0x92412213100089a4,0x6002100000000040),
(0x2000298000002080000,0x40000000400000100000),
(0x6000000081600080020,0x200040002c0a400060042640),
(0x1041021210008924,0xc00040000000),
(0x880000000002c800000000,0x240),
(0xb0412212100089a4,0x4002100000000040),
(0x1041021212108920,0x40000000),
(0x1041000010008924,0x2000000),
(0xb0412213120089a0,0x0),
(0x2101211100189a0,0x400200000000),
(0x410000004184,0x40000000000),
(0x2020612000000000000,0x400),
(0xa844000000000000,0x20000884220040000),
(0x210161012008180,0x0),
(0xa0123010100089a4,0x1100000000000440),
(0xa0130003000089a0,0x200640000000000),
(0x800000000000808200000000,0x100000001080000000001002),
(0x2000ac53000000000000,0x804000000400),
(0x2042200000000,0x4a00000000000000),
(0x2000000000802200000000,0x8000000000000800a0000),
(0x2000ac53000000000000,0x440),
(0x8040854000000000000,0x40),
(0x4280000000000000000,0x4000000000004028000000004400),
(0x4000510051000000000000000000,0x1100000000000000),
(0x82131211100089a4,0x1000600200000000),
(0xa2535001160189a4,0x400000005000240240100640),
(0x200856104010400000,0x4000200044002c2a20000040),
(0x816000000000000,0x80000000080280140000),
(0x2000a853000000000800,0x280110000),
(0x2041000000008924,0x2000000),
(0xa820000080008020,0x40000000),
(0x80111211100089a4,0x200600200000000),
(0x2853280000000000000000,0x5328000000000000),
(0x24002000a853000000000000,0x400000000000080200000440),
(0x2002000004020000,0x4800000040000000),
(0x800000041025100480000,0x1000250600100240),
(0x500000000000520500000000,0x0),
(0x8c2080080854008000008180,0x4000200040002c2a01050040),
(0xa0113440101089a4,0x100820000000040),
(0xa0113441121189a4,0x100000020000040),
(0x60000000000160200000000,0x1002),
(0x40000000000364200000000,0x3242),
(0x2000a851000000000000,0x881100000000),
(0x410001000852000000120000,0x40020000480488020000040),
(0x418001000000000000000000,0x20200000000000000000),
(0x160000000000,0x10000001700000000000000),
(0x418040800000042a00000000,0x20000220010100000400),
(0x240000000000364a00000000,0x240),
(0x618051000854000000100000,0x40020001100c90104006040),
(0x40000000000364a00000000,0x3240),
(0x20123441101089a4,0x1000000000040),
(0x2c800000000,0x100000001088000000000240),
(0x8002166b008081a6,0x1400200000400040),
(0x20c35548080014ea00000800,0x80810552061110c220000),
(0x2000a852000000000000,0x801008020040),
(0x84121641121189a4,0x1001200204400440),
(0x16e900000000,0x1088000000600640),
(0x40800000000064800000000,0x240),
(0x8000000000008984,0x1400),
(0x810000000080c100000000,0x80400000),
(0x4212201100110964,0x0),
(0x200000000000ac4300000000,0x8040000000000002),
(0x8120,0x500000),
(0x100000000000120,0x6000000000000000),
(0x52022010000089e4,0x8010000000000000),
(0x40104214000000000000,0x20400000000),
(0x200000000000ac4300000000,0x8842000000000000),
(0x2800104214800300000000,0x8c40460c48000402),
(0x40104211000000000000,0x200),
(0x50005201000000000000,0x200),
(0x4000c0,0x20040000),
(0x4a837004200c4,0x2822000000100002),
(0x42800080,0x2020),
(0x4000010000180,0x6000000020002020),
(0x42220020000a840,0x400000000000),
(0x400000000000c0,0x2004000000000000),
(0x5216201310110840,0x0),
(0x40200000000242200000000,0x2020000000000000),
(0x42040000000009c4,0x402000000002020),
(0x401120130022a9c4,0x0),
(0x40140000000000000000,0x80000000c014000000000000),
(0x100000000000000000,0x80000400c014440400000000),
(0x808000000000808300000000,0x2),
(0x500400000000000000000000,0x80000500c00000000),
(0x8801c0,0x20000),
(0x8802000088e6,0x440000000000),
(0x72022012000089e4,0x8000000000000000),
(0x21200028924,0x160000000),
(0x32026011000289e4,0x8000000000000000),
(0x26000000020080,0x20002020),
(0x24222013000389c4,0x2000020),
(0x80,0x820000000002020),
(0x14622013500189c4,0x2000020),
(0x1021000100008980,0x24000000000),
(0x5061000010010000,0x0),
(0x2010000089c4,0x8000000000001400),
(0x29200000000,0x100000090000000000202),
(0x81400000000000000000000,0x40000000c0400000400),
(0x208120110010000,0x600002000020),
(0x12261002100008c0,0x200000200020),
(0x2000000000042800000000,0x800000008408000000000000),
(0x2400000080102280828080,0x200000001000),
(0x1601100110000904,0x0),
(0x20000000528181262001a840,0x8226ac010240000),
(0x80,0x202000002020),
(0x401100000904,0x8400000000000000),
(0x160200000000,0x400000000000006041002),
(0xa80080000000000000000000,0x200000282000000000),
(0x888180000000000000000000,0x400c815000044040400),
(0x2000000000102100000000,0x200000000000000001002),
(0x281800000000000000000000,0x40000002c0800000400),
(0x412000000184,0x200000002000),
(0x7201142320120984,0x20020000002020),
(0x428000002200a800,0x4040000),
(0x401100000000000000000000,0x4000000000000004400),
(0x5081000000000000,0x4000000000010804400),
(0x4001440000000000000,0x1000000000011400000),
(0x4280000000000000,0x20000000628000000000),
(0x5280000000000000,0x400000424010800000),
(0x760114232013a8c0,0x8000628010040400),
(0x3061000000110180,0x8400000000000000),
(0x30610000000189c0,0x2000000),
(0x8000000000840,0x4020000000000000),
(0x480000000008c0,0x1000000000000000),
(0x62100000401008c0,0x20000000200020),
(0x600060a000000000000,0xa0000),
(0x4081600000000000000000,0x8160000000000000),
(0x4010440000000000000000,0x800000009004000000000000),
(0x42000000408008c0,0x820000000200020),
(0x10401808184,0x80000),
(0x802000000000812200000000,0x1020000),
(0x4000002e1a812200000000,0x91642a40093a1400),
(0x106a1a000000000000,0x6a00000a0000),
(0x4000001240000000000000000,0x40000000000160000000000000),
(0x4204031640000000000000000,0x160000000003000),
(0x10000089c4,0x8000000000001400),
(0x802200000000000000000000,0x40000000000000806200000000),
(0x205f1212120089a4,0x9000200000000440),
(0x8000000000820,0x200600200000000),
(0x459001100008980,0x40020000),
(0x200000000001600000000,0x8000000094000000000000),
(0x892081000000000000000000,0x82000000000),
(0x400062a000000000000,0xa02200000),
(0x890409000000000000000000,0x4000000000000000000),
(0x880409110000000000000000,0x4008911000000000000),
(0x32011213000089a4,0x8000000000000000),
(0x211021100100904,0x0),
(0x8820,0x640012000000),
(0x1642121100138820,0x8000640210000000),
(0x440166a000000000020,0xa12000000),
(0xa1008100042a410400020924,0x400002000000242a02000040),
(0x448000000400000,0xd0000000),
(0x400166a000000020020,0xa12000240),
(0x802110210000808100000000,0x10800000),
(0x2001240000000000000000,0x100000105000000000000),
(0x204100000000000000000000,0x2000000000000002240),
(0x6001608000000000000,0x10080000),
(0x868000000480020,0x2000000),
(0x1c49000000000800,0x2000000040010080240),
(0x2011ae9008000000880,0x4000000046010080000),
(0x1211121100008984,0x0),
(0x5214042a204289a4,0x2000000844a610152001040),
(0x1000102a000002a4,0x2000200000000040),
(0x2041241000551408a8418800,0x2004000040a400510001640),
(0x4120100055142a20538800,0x2004000a42a410552001640),
(0x1441000010400904,0x0),
(0x5041021210018120,0x0),
(0x10000089a4,0x8000200000001440),
(0x202000002100000,0x8040000000400000),
(0x200000000000a81100000000,0x8811000000000000),
(0x200000000000a01300000000,0x8010000000000002),
(0x4100000000004184,0x2000000000000000),
(0x200000000000a84100000000,0x8040000008010000),
(0x81408108800,0x440004000000),
(0x102000000000000000000000,0x8000000088014a00c000000),
(0x280028a000000000000,0xa0000),
(0x418801802402000000000000,0x4400000a0000),
(0x402000800000000000000000,0x20040000000042a000000000),
(0x2000000000002c5300000000,0x40),
(0x80400000000085400000000,0x40),
(0x2ca000000000000,0x100000001088000a0240),
(0x51000000167a8853521189a4,0x200000006001532824002440),
(0x28a000000000000,0x20000002a0000a0000),
(0x51000000166a8857021000a4,0x20000000a010532824202040),
(0x3000000016faa85300108880,0xc1055700242a0240),
(0x201000000000281300000000,0x0),
(0xc000016aa085200108880,0x2000000060005600242a2640),
(0x200000000000a45300008080,0x100000000440),
(0x282000000000280,0x2020000000000040),
(0x5004000000000000,0x80000500c00000000),
(0x5081000000000000,0x4000000108000004400),
(0x1000000004081600000004,0x200000000802000020000000),
(0x200000000000205304028800,0x420040110040),
(0x500c00080000000000000000,0x500c00000000),
(0x802000000000802300008020,0x0),
(0x102004200000000000000000,0x1000000110001010400),
(0x2001201100008980,0x8000120000000000),
(0x200000000448205300008080,0x8010500000000440),
(0x18800000000000000000000,0x10000000118800000000),
(0x14001640000000000000,0x240),
(0x10001461000000000000,0x600400),
(0x4080468000000000000,0x600000),
(0x2010000089a4,0x8000020000001440),
(0x2002211000089a4,0x8000000002000040),
(0x5200021312108800,0x8010140024000200),
(0x20040110000021200000000,0x80000000c010000000000002),
(0x1220000000280a1802100020,0x200000000890140020000400),
(0x80c340818180,0x20040),
(0x122841c300000a5800000000,0x8c90114a000000440),
(0x85400000000,0x100000805000000000040),
(0x1640000000000000,0x1000000150000000240),
(0x51000100166a8853421189a4,0x20000000e101540024220240),
(0x128000000480002000089a2,0x200010002000500800600000),
(0x16412213021089a4,0xa010000000000640),
(0x10412213021089a4,0x4000000040),
(0x24406111201089a4,0x40000040),
(0x61102410204081a4,0x8000400000000040),
(0x802100205210000000000000,0x1000000c10103001000),
(0x812001204104000000000000,0xc00400000000),
(0x12112612120189a4,0x8000100100000640),
(0x1000008984,0x8000000000001400),
(0x204024410000000000000000,0x400),
(0x6021401000189c4,0x9001021002001420),
(0x2001000189c0,0x12000000),
(0x1400140000000844,0xc001001000000000),
(0x56021403000189c4,0x8001021002001420),
(0x56125401000389c4,0x8001020002001420)
]
private def seg2 : List (Nat × Nat) := seg2_0 ++ seg2_1 ++ seg2_2
private def chunks_g0_0 : List Nat := [
0x2942bd05d7385de5de00028e09c73828f68e27473a3d20000890944d15295a382e09f6b15e842b7183d24df3d101e03403d71b26705a05b0686460060074710a126a02348722e23524205424a0cc0886df4dc29a4964db6b60cc00006907226778c00769f4df00066802303403d23523626748703f05a05b06806964600726a2bf0a129d24205424a4975374514964db7191ea1ed15a4e044944c4df10130f0cc34417f32d1863540cd34c0cc0005e808878b3d101e03403d26705a05b06826a4060380544dc22e23523d8054965e80000530690722673b540601f02f0332442c45ae69f75300600726a05d4713bd23624b4d94524e344944c4f81545af5e90f918e11e4e60e06b54e278b0002cc0530690722672c702f03303469f75300624426a66805d4717180a171722c24b45f5af78b2365c25e94f983744c83011e1a21a111432010d35613f1444b24521540f934f1f434e4a41c50e04025e85e800058759d89189389442b71889508f2df05a2de51746e0792d305389225873b80e73b,
0x3b800006907226778c0074cc3b80005e83b84205c76aa6ab6e64055ae49a3d95b464600600747d0233ae3ae00027471c02502605c05d6e00a06501ed1fb1fe24c45e5b45b644c3615b400005306928640600e02502645e49a00049a2cc3d10883b864600600747d0233ae3b800026703203675326e71c02505d7f97fb3b84065ae5af3a36501ed1fb1fe36144c7f40f13b80000530690722672447535d171c02502605d24b45e8345e70883b54062c44d94527f95e901b5ae0e126e78c0074cc49a0004e35af11b11e18e44c49a2394cc1552b41e55f00e14e60e10000060f97fb1573aa1e56b51ab49a49a0002a12c70145e97182b45af7fb0a14f983744c8301a23205e722c01a2335e700007b74a2cc4d27180530690722af5d17470582c72ae73d24471c0250264685af2b47fb0a15e98344f983744c8301a23205e722c01a2335e800005e05f10d8363b54455c28903565de13f4b25e70000e15e75de0005d773b0cc3d04a74b74c65dd8920692ba5d00375de70a08b82d0cc0003d208c,
0x81a5cd00028e28f7384cc73a2745bb00058759659859d2df4055c705a05c05d2de51746e07924c29f03b25825901c4bd80e65873a40605322e3d96a73a34ed5b21981a11e71861e84bb1de32444d35e3530b75ba00008f09f4905982af28e85e0076464cc73a2744e900048a4205c77400880930a559d2b62c14e92bd05a7470364cc27980149a29b49a0005b627903627451363400605a0684228010594054e94b34b17f015f8054e900005307249a6e63ba5b60003d058759d2b58932b64d274a08f2df05a26757e01c51729f48a0000890944d15295a382e09f6b13ae42b71829b74a5d12a10883b849a48a05a05b06864600600747147d0a139c4102875113bd0545ae46640d24a4975b448985f0f910175915a6ca4513546d344c3603ae0000eb4494dd5b400028671c02502604b05d48a29f0a024b24c45e4d900e45239a40657e5ae41000740f0fa5cd5e41565b55b644c5bb45113b5b45e311f2355ba48a00011e13c5ba4bc5ba0001ed1fe3615b400026e3b83d102303647d635006,
0x48a0001011e82fe2e74513ae00039f0e90f344d5027f71ac53d7921ed5b939f0007f80ea0f10f41271a81ac3354465b97711ed39f0002742790363850004d10fa09f29b2af4d22d300043d0cc09e5776000fa0992bd05a2ba0cc00008982e0fa0000cc3ae38542b71849a0fa08b0a52df05a82d2de0cc0002c158759659d2df5c704b05a05d74a48a4a72de24c51746e08325829f2d305301c03a80e6a70404bd41039f39a22e40f4ec4be4d74ed4525b21e71980fa1861e832444d4cb2ec1cc35e3530b70fa00008f09f70a5965985d149a00049a4a74b74c63855c75962790530690722742ba2444e92bd05d24b4e45200a56e26aa3850002af2c105808d0932b446e6aa0310838282583ba40600e80e5b18292395845eb12b7093134473325203631a87275200004cc4e480e4e400008c0962af4cc7388234e90004e938508b0a52df05a82d2de3850005ba2bd2c105a05c05d81024b24c5bb09351746e08325880e5cd2793d126f02238573a5b03850000520583ba40682482a2742a1520,
0x19024b52418f2770002cb66854051d11c44c27727700005a05c26778c00769f5cd00058759d5ed2e342b0895a36aa7182db6b174a72b66874b01e03d74702305a05b2e20a126a22e4605405b052245130804f24251d44c5201267be17f32d5ba00015915a30c30e1f05b000052227745152000051d76e13132f51d00036213118b32d27700057d0cc5786266716ac6ad39f2773d05020a559d2af4e97690cc0002df2e05a350200009f4e42af4e94ec4903d04a75025c728862b00125b85e0883e33d000028e58662b85e0015020003d08190885c725b28700162b3d00004204b73d04ec0000894d129b2a80144e90005875984204b785b26a4e400009e5775d92be39f0002d32772bd2df59d27700009f2af4d229b49059849a2c139f05b06859c24205423d27704071b4a727927700027727a7f010175915f1ed8052770002ba3850405c73d07024a785e09847073a08326b27a42503005425a46646762b62d40601c3aa7723ae39f48a42a78044639f0000ea0f41271331a81ac53e5b91ed,
0x87553d0003007597921621f953d18f35b53d00076d5e327427501c73a81d3ae8181e43007590f61fb5cd0c24457805bb0c00c200054c0ba19031d3490c20c20004cc76f3ae5cd1e41ed2fe4515652e71620ac3181ac33b5e30003007591621fb4510ac3185bb1ab0c53415cd00044554c18e18f31d0a90ac32511a6320ac0003187711ab5bb00043d2770fa2e30930a559d2e47124ec4a74c62bd42b05a5f82ba5bb27700008f09f5ba27740b0065232e442b7124ec4a74c674527873a2770004d15a36b128c5d12af29b4d25230005d72772c170a71271d4a74c689206b2ba3d22770000894d15295a36b12773d101e03403d26705a05b26a03822e23546651d5204992bf5405b052245130827700004a05906a6932cb40544149949900022f26e0075b35200004d271822f5b300751d00081526e7185cd26a02f03703826705b69981b0a123523646604f2425b07591f41fe52245127728e6df0882cb54051d44c5201267be17f32d2770003072770841f040601d39d5235ae11c11d44c5e2,
0x5b162d0305ac0007047f718e0c20000894d14e929b2af0a551c2cb2db04a0ba0005d75dc61161526a4b76312e30880a559d28e3ce2e474505806b6232ba79c6270980c20ba07e25a25b47000122722803376f2e704e47939854d1691ed1e442442a5cf55c0a90a90001831ac34542400023a8550527055211d11e40fb2e715e2f42e700029986f42404e5ac18f44d7f81ab1835cd22738d47400125b1691e41ed1900f51ea4270ba3496093650e40e33060ba0007595bb14a40d30116916900003376f28139840d1905bb1e41ed6283450d05cd00062075914a5bb00054c7f71835ac0002c940500105276d47525b7f81ab4241e88202f24512ef81d2740332392e71014240004242742754741ac7727ec1fb5ac1e47590f67714453494240001244240f50fb1e44537db4514b21ac42755118f42400042428013389044544654c18e31d4240000e844a54c4750007725cd42400042446646747505238823a7720c207e25a25b4b51ab11a1a80ea53d3ae4cc73a2740c200053d1e41ed5b91ac,
0x44c11c5bc11d3a318f3651907c352415972c7db0ff03800024b30a0ff1905e23a300005a05c05d24b4d92834d26df5d133d0342862830006315d12864b668e0060074847173c669633d00028f5d12864b602f03415469f0060070262953a33b64104840435ae2c445f1e47db4510581e53d94b04b413f4e74dd54c44533d1994e82830000a908709e5772770890944d15a30fa43d6266711692be6b174f28c3ce28e2830a52d805864903f03074705b2bc55227700028f69d02303003f63e2830002bd05a6262ba43d0992582770005a30fa43d7d01690002776266716ac0a940b0ba2e30880a559d3e24a74b72af2e42bd29b49025a2560a025b4703ae5c75f804a04e42b79c00128322822703b54d1691ed1e43984247f744d7f80a900028e3ae00162b26b05806b79c2272280352e704e54d4793985bb1e41ed4247f77f844d3ae00012442442400042b27804073a5d06964224664670c25ac0f446453d26b62b26f0ea1ac6293ae48a3ae0000f411a1a866223a4060ea7723ae53d53d000,
0xf04274462fc7191011fb4513413380001ab2358181541e41e82fc7437db0f61fb45116155118e18f0bc4453490c531d11436353e25a0de8391714a41c541c20f48b28300033833e3410bc0bc00043d71d2832971042581744c780e1040004a74c65dd28f4254223d22cf1b180169f73a2742830002993d640576f5fb76d1b10002971740060078014051042610a073829003357e76f40d76d06a2cf5fb1040004cc5b374803f04073a03d2361740004056df5ae73d10471c06b4220433d901e3d410400005a05c40559d5d124b2744b63850254cc57e76f00600701f11c19925b5f139344c81645f18e26111a11e10448c61f14c1741441713774524564a310400032533611411c0001b141f45910436f1040000890944d15295a316909e09f2cb6b108803861167128e03800043d2834dc5110384d24056df5ae11c0380005d171c05b2870270282c946604324240606a2353bd5b05c144c11c5bc11d5243a318f11c0007455d171c05b2870370382c94660432423b54065ae06a2354105c1,
0x1a847021b05227a21f1ac5b92161011e80c034d7a817b2240002fa1e41e71e82fc0f653e0c53481fb36821b00076d11c11a1331a80bb2c41b10c40000982242751ac21b05221f0c40b10c054c18e18f0bb25a31d11454f3676281e70bb00011c21647047177011412d2830c44463721ea3673857db80044e0fe3410c40000e31f93655b538500034f8901013720003722fa1e41e821f2fc0f63850b10c021b25b0f434921b0002163384847700f03850002ef2fa0f62fa0001ab8181e41e82fc0f63380b13483491fb3720003628901fb44534933800012422405227a21f1ac0bb25a25b0ea54c18e18f5b211454f6283671e722400001a05f4446442830b143c54c18e0bb73a4277191613673650e30bb00036f21612d77028300028327a21f1ac21b25a25b0ea54c18e18f5b211454f6283671e72240003382160b154c18e0bb4272fc7190f61613673470e321b00021621b41e2160001ed1fb71921f00021b21f22437221b00021654a2160003e93f91ae37700042783136f00048477012d,
0x2527837e40f044645133b1e83410ce0004084d21745b15dd6274254224664674640c422c38803f2880520c400031d0ce01c73a81d0c407e25625a25b4b509811a1a81334700ea0f422444d21b05227a21f1ac6295b91e82fe4551f93530c40002742790524cc76f2cf0987760c50e911844d76d07e0f325a25b4b51a80f121b1467437db1f93530ce00011c11a1a81ab0ac07e25a25b0ea0f121b1463037431f90d435318e18f35b1624e61e854e17341b1793ff22353f0c50000c52fa1e43007921fb2fc4511620ac0bc0ac0001463037430ce0d40d73482830b10c554c18e18f6321f325a4701f93681e854b54e2080c50000ca44733b3411e83480003481ac2162834702830003484450ac54c18e3561e42f30d03480000bc2f333a0f63480001e41e80bc0bc00022823a01c05227931d00028717403f04022c38e42545f62706a46601c22846481d0c407e25625a25b0984b513311a1a84700f40ea22444d21b05221f27a1ac6295b91e82fe4551f935317400007e11c0ea0f10f411a,
0x1ab0ac2c90982cf1b10a90000522c40987760ac0c50b33981ac54c18f36f0ac00001a03723a23b40543b4645bf14105207e09885a25b4b511a1ac2da0a90ed0f185460a1fb2160a90000140170192392870bc04305805940650323a2cf5ad5ab0bc00047948706a46447476f0d72a44060a00ce00125b07e2612c905221f78312d7e40c21111614514551a81f90f04463670b51ac7824b331944d0bc33a0bc00023b1410ce23c2c940907e25b6161548171015f944d7f80ce00005221f0ce07e25b1015f918e6220ce00025025607e1410000f41111a81ac6295b91e83451412fe45188d88c1010002520ce1ac0c20ce00001c4760d700181d25b07e76d47511c11154c18f1010525fb0984aa7831147e416136f1ac4b334c1e434f0d70007752fa0981544aa1e41e87837db45184e10100023a23b05221f0d70f344d5f91111a81ac54c07e25625a5b91e83451411d171945135f88c0d700001401c43d5fb11c0981111331a81ac4644600ce07e25a25b0f45b91011e83451417a817d35f0d7,
0xb21a840d7997941010000a040d1a87c817b3403411f10f60000982d77967050bb3480d70b17990fb8570d700077812b12f31317b5570ce0b31a840d7997940d700032353e7980fb0ce00001f02404028840628004f0bc0006270bc4250ac4640a940629907e25625a25b00109822722822938676f4700ce0d70f65f944d31832517b0a90000ed0f10f41ac69a21f1a82160af6295b91e82fe16145188c35f0f60000524ac6167050bb15416088c88d0d70002792802878268550bb0c542a55c4460ce0000ed11a1ac2160c50001de1fb7ec0bb00006a06b27903f2890ac0004640a901c03f73a22800125b07e81d76d47511c1330ac0a900002b0ac2c90982c41b10ac00002b0ac05227a2891b121f1ac0bb0ac0000bb4744871242160af36f18f54c0bb0002c42fa4aa1e41e82fc7920f60ac0bb4744871547db1fb45184e0c527a1ac3380b92160ac0001a81ab8903634450de4a90c500011a1a80bb0bb0002fb3bb1e70ac0002742792802875a603376f8550a900125b07e76d47511c11a,
0x3003030e20e200045179f1542fe1010000521ab4ac0b90ce4800982d70df00029211c0984800b900002b22722823b40501c1241ac2a54ab0a079a0ce2891a80b12565fb0f312f12b0b949b0bb7e41613650b10000ed0b91021dc1f54bc1fb81760a0df0b90001011d31f92f70b90000d70b114125b0ed77812f1011dc1e88173671612fe0b10000b90f30f449e7780b10f07e40bb4553531d07991543450b10001410ed49e7057e40bb1613681e836717d33b14100077810112f1e81f581736714100035e3634531010001d31f98000d70000521ab4ac6167051410ce00027427928003305211a1241ab4ac23910100165625b1110d748070511c0ce0ca1ac3981a81417997960a00b53220ca0000fb0fe85614100029257a1ac6296056070fb11c0000980d72920d700029954c11100022722823b4051ac0ce25625a25b0980ed2d777812f7960bb70510179816015435f1010000d74805fb12b12f7050bb0f67961011110b13134470ce0ce00062979916063211100031317b7ad0ce0ce000,
0x22722838656901c4700ac4064647050bb8260bc7f77f844d0c40000ed0f41241ac0c54791a82160af6297ec1615b91e833b17d88d0bc0004224664675ac0022582d14084810300a056966227a4070c21a811a1271ac0d77780f312f0e962935815835b00200007e25625a25b0980c211a1331a84700f400222c40657e05227521f1271ac21600200000e01c09509746446531d0020ea2353aa83a0bc05227a6a721f0d71ac6295b91e80fe2fe74316135335b18f00200077621b1472fe3001e40bc00052343d67128f4e90b10006027234d10a90000380a908709e0b943d6000990b10a52df05a2de0380005d97d00b90005f271d4c782c5d95dd71e5d000703740869f05a05d2750b10002e30880930a52e41045dc61162667128f28e0bc6270c40a96734b72d10430ac4647935f90ca03f73a1330b10016561110df27a1ac2891a80b901c3a10a02617e44514551fb1611f936717d3771b23ef1ae3e50a90002920980a02a54074807c81241145fb0f36290e21010f65b54690b90b90001fb,
0x36b0380007ed88f62a6390cc27742170c5f803800208709e0c40ce0a56af43d0ca6000990020004210ce43d5d96266696716ac2d104328f28e82b0994a728c29376402301603f3a147405b01d2760ce0005f271d6367018110ca0934a728f82b5d971e73a0070ce0002de2df05a0ca0000890944d15a30fa43d6266716b128c28e0ac28d28f0a52cc2d80580c400003f08950e6dc0990ac00040b0a90880930a50b13e24a74b74c62782e43d728f69d28e03f5d073a0066264250020c42d17937f71330ca05b06a27640d0a00ac1277780f379700200002b4640ca0301275692754076567780980f312f1ac0ce7972760520df0ca0007dc0d71611fb3676091a81e83490f53090df0003a140d01c1a827632317b3131850ce0000ca6560df27a2897e41611a81ac1fb4514550ce29201c2a51f936717d3771b23ef1ae3e50ca0000a01ee2a57c801c17b2763401850ce00022823b01c1ac2a50a079a7050bb0ce2897e41611a84551f936717d3771b23ef1ae3e50ca00007e25625a25b001098,
0x42b74a7180df00024b24c06f0ce0000895d76ad43d5930fa09d0ca69b22d02f2670686460062dd0a14710ca0000724df07424c0ca00003840e4a74b74c60ca0ce43d57869e6415c75966b07693d00380000cc2593c106408308846e46f2de0970ce00008f83a49a5985fe0533cd2703bc0832a800e0cc0005d76ad26543d0530695935dd3bc0830885992de68e00600782d2630ca0000890944d15295a36b10380ca43d57869e63b59d63a5024e403800059382e09f0ca42b71874a2b90ca0002c64a55d25db5f32d306907224338a5d124c7472a12ae2c70250264d271801a01b5e93932b40a17fb23383744c44983011e1a21981a132010d36f0be0b58328354520ca1553580ca0005d76ad43d5935ee82e09f0385d54df69b22d02f7470686460064710a12dd0380002c64a55d25f306907224338a4df01e24c2673935da0330582c747169f0a14876685e92b083744944c8301a211419811e32010d36f0be8328354520f90ca0383ed21120b36c03800013f1442ee0ca0001718383f40e6,
0x6f80e944c1a412e1015364503041e130c0e600010214c1fd2003671e26f91010005f484f0f01913320e90005d75dd0df2592653c15d00370835b17fe46e46f2b23a90062940975875798462e426629c3bf03f46c22c01c2286a90552460e604b4686037880f620014c1fd1020e912e1a48211e23670e60005365f60f60003413681cf0f30005f48481910e90008135360f71021fd20083f0e61a681f0e600084f0f044633219a3410e600008f09f2e485342b5872c50df00009359d8530cc0000890944d15a32c52d44216b104a2dc09f0a50fa43d6480ca3dc5d16790232ae0ca0000895dc61187e04f5796682b238a6660a101c4090ca00057d03809e5770ca57b43d76903800063b0fa43d5780ca0000380ca40e4a74b74c60cc43d5786ad6415c759676908f09f4903de57c2c107451a4700833bc0514090380005936930ce06c0722653c15d70cc0cc0000890944d15295a36b10ca0df43d57869e63b59d6aa26a7f14e92a83de55868c66c0a101a38a0514090ca0005930ce0725f763b,
0x2001fd81e3671cd33b18500027227377c5795d726684a1790815872bd84409c57c3bf4098501744477968521790000082c940544100108d57c2462572a263903f04f0554878131742b33985362008051fd1e11d681417900084f87a0ec11832a17400014104c2bd5875e02658471730002725fe8461410003dc8455875d75dc87e29c2c557957c8462dc08b2662d440903b09c7f204f2573bf24600184a5d017123939b84b44c0f176e12d12217304b5214501cd5e52001571410b635f0b600024b0f61ff20078884e1cd8491730000fb0fc4533041710001cb1cd84d15735114100008f09f3dc2dc87e8460e90000e64215fa63d70c7230880930a52735dd2592e43bc5d00432c525c42c05206b2d425a0a046606e40903b2390060e925739882610411c1011997f870412b0e60001d11e41ed2f311c0000fe70710400053e89017e1010001881ab5cf0e90000cc0df2592e33c10837fe0e62723dc46e46f42b2e45df6e25e078d0ce08d2652842a17bd24406f04073a0065d046824146c788,
0x24612200087a17447f48704f09b2415f41953203320ec0ae32d0f30005d75dc26684a5d00b00815872bd7d009c57c3bf4098501744477968520b00000b02942bd04b09c57c24a2da40900122784b44779678412212b3110b00000f326903b1d109c57c7f22572da3bf04f24600117122752145084b5e52001cd1cb1ff66b1221570b01cf1ae2ab88414c1a453b19e24b78836818b6cd1b06f60b000040d47f14a1a453b19e0ce1a619818b32b0b03450d16cd1b06f60b00001211227841220002a22b309b25746c1ae04f0553983db17412e1871a41b15215360fb45314c2fd1d10001cb1cd1cf3501b10002466a100117122752166b1621cb1cf45018512e5e51a42008421ae00084148784f12232833011818500004b24a24b46876278d0013bc22722822924403378818509c57c7f284b4470f61a42001571021ae1fd81e0f318b0f07841292ab14c6cd1b06f60f300047f14c19818b19532b1803450d26cd1b06f61ae0003686d90d26da1980002a278a09b46c8411a44470f610212e157,
0x1790b026587e5c75e05872bd28408104b78d2412ae17444724406f88a57c09c8518520b00005790b02840de0815872bd04b76266a09c57c40903b47f1744477968520b00002a15e003f04073a5d00de66a68609c24657c00129f2da2277964bf7840de0000de09c57c7f229f2da04f2460f30011712276a14bf7840ec0f044684e4504511cd5e589012e13344c1a471147f71414c10641c21540245b4172197150de0001061bd37d1060000fe1ff5e50f30000f312212e1332573bf44744c46c0de11804f2460011712272286a11a419804b5214501cb1cf5e52008430de00024b0f61021571fd20078881e8401cd33b1980000774684824874a604b5ec2661180551873988031a41b15361fd14c7b71d684311800024600117122866b14a7b715e1180000692b340d47f5686390011a424624a04b04f05518726d48280312919832b3331951180de4505e514c58d1e12fd0de0002eb52184c1581d60de3500de0000e80ec1985210f558f19800044e4506d419800008d09b2b32da04f62b001,
0x46763c1e838e8701020e90de1dc0038051450e487400300000100301b01d01f02802a04304904f06106c1491514356446be6bf00b8740e545f26b6376aa2b659d42935311d35b5b219d0030004700e619d1f55601935651490de0de00013e15d4950e900032632c11d0e60001865600c13500de00000757d4cc8020cc0007400b92653cd5873d54d27ef7ff2b652b5ee03400659c2680ca0005d16952b543c5ee69b3a252b5c80b90000545940702420b00002b85cc5870a90000380a908709e5770b040e4a74b74c657b3bc43d5d90b963d2bd6865df3de09378d2655c73e30380000890944d15a30fa16943d6b16c257983c42183d28d81c83e6685584090a102348704f24600162b47f03f2ab0b00000ca3c540e4a74b74c60e643d0b04215fa70c0a90880930a52e43bc70b3dc5d75792c504325c06b0016232d474528e57c57323d3827077050fb79c5d00bb22915416010484e0b61ab0ed1ac12433e17d35f0a900032340d17e0bd00032e3343360bd0b60000cc2e30e90b61732e408b,
0x13cd40d5384795c924f23b8715480ca6335830cc0518651e80fe7a400b0ca0007b151f0fe1e887245577b5490e40cc0002c37a705186e1481631dc1e84980ca0000b05c90032593a80830887407fe46e46f4818770a95873c22e008d0ca40585d0cc6ad2b58093a503080b0742420516ae2301020de8050e65bd87c18a00300044c8040e60000d50e41e180687c1871a544c34b0de00000680d3ad0cc0000150160783a546c5d67f326562726607424255864f85c05180723d76b10214b00b7ee1cb1cf1cd8050ca83044c8040ca00018619d4980c13500ca0000d50e400b80600b00000680f3ad07800008f09f0a90ca08859d81c3a225c69b71d7213ad0cc57c25700307e25a47063307827301d7f90360398024090702424672750518707f51e816c0fe00b7a400300006107808c0950974c65d164469b7f17f927a72801b07426b3902422b546738e45e80805162c87058363c1e84290e900b7f649511e13c35b0780000d50e487400b00029b29f2c340501d7f127a72807473905126b,
0x2d81060002e62e94531040002d88650e90e90002d53dd0e986586c5c086b0dc0f30000fe1561f51ff8680e477b0e90002be0a90935875d82b52e07402655587a22b608b2660740757392e15c988587809b2573a546c0fe1560cc40500129f23001a4876ae0511488848661fd1ef0e687a18a32a32d0ec0cc00019b1a544733f0e60008820510e68608661420cc2ad01a14b23000123b2ee1e21e386953b0cc0001481da2308751024ba8640e60008661421ef1fd2ef4ba77b6250cc00008f09f2b60a957c0ca0de2b508859d81c2573a225c00162b40507e47025a0cc0757280237a60ca00023b23d24038650f6338715485830af0cc2733cd0e605186e1e80fe7a400b0cc0000e651f54186c13a4518660dc1e75490e60000fe1e887245577b0e45490e60000cc26b2790518730fe1e877b0d50e453c4555490cc0000cc0518650fe1e800b77b0cc00054d6241e71f93553440a60af7260af0005d17a17220de00001401601942026b4620365587a122b2b53a54090700882ad59d81c25c640,
0x830887407fe46e0ca08d0cc0784d20393d74c800a0005876e28110cc00080f0782b57fd2665d10780002b82c55870ca00008f09f42c0df2c55870a971d72185e0074cc80200a00057d63f00357b43d39f00300000343d6ad3ad0ca0cc57c0e90f30880930a559d81c3a22572b62bc0700de25c00169a4057ae62b2930b622738200e87145c5487a65c924f0f411827355847b63300a0513bb7b07b500300000500800a00f03e09328086e0fe1021631e887d77b0e40ca7ae8760b618c35400a0004d177d8730fe1021e87ae0b60ed58477b19c19f0d531310910605127916334c1180002d053c7b114f35f1060002b56646420de2b655808a09c29f4090703a55878580817ae48687b19c18a32c0f30004200e90a559d2b60162930e90002b56642655584097a10702b608a09c2667f22573a52ad01a1065c923000124f23b0e98781ff1f51d915614b0fe0f35872930812d987b8870e900086986d2d877b0e400b86a0f300024024c3cd0778690f30e905188410414b1d986d0e9000059075,
0x27e8810d80e40e58630df00023023401a14816327e8661421ef1fd2ef0e687a8610d88790de00006552a00185d0fe2306500201e36ae0513981482f01422f90af00008f09f42c2b62c53dc0a92dc57c5875d17892b508847085e0012573a225a57307827807407523b23d63387138605177d0bf7b10af0de7f870419c0780000ed18c2160de00001401942026b7a623b23d24046250f6338712813980bf77d0ca1e80fe16307818a18c7f807800051f86c1510ca0001921967040bf00035435511e1fb4552160ec35207800000a0782593a80830885dc74077c7897f13ad7fe46e0a90152652b66e255808d2662cb3a580764f0740757390bf44744c8080f185d0fe1028806500652420518138251e180500a00087c10d1193200bf00008f09f42c2c50a92dc57c58747071d72184585e0835d177c22d25725a7f972807407573969b3ad6332b527a02445e02680855558363c1e80fe07824205100b2f444e4950780000655657fa11c1511fb8702f044e82535535c3570bf07800000a2593a8,
0x190a96113ad88e0a900088b57c85e0014700835732882893a207040901c0a90000782590830882cb46e46f0cc09707800009f42c69371d7218127280236b427801e03d3a208347c07800000a09e57757b43d5d939f0a97ba5d888900a00000a43d87e3ad0780af5870df7892938580880930a54205f881c3a20a97b925757c7b65c900e07425c73900157323d23b3860517ae69a45c3bb0b677d0ed0bf0e558463319f19c0ca1e80fe7b135f10614f0d560418c35a00a0007b40b60e50002b63ad0a56643dc8892be8880df0002c53d70934205d82b52cb26555887f08b0e50af0363a566609b0af0002660740757395c98850af2ad2c947001a05122b23000157386023b8780de0fe14b1561024ba8620ec4460f07ae32910d0df1d91f58661422f01e34bc8860e40af0002573a201a08d2ad0e50002e13200f18840e60e46db18a8830df00009b09c2e10de00008508d3a50af8788820510fe2be2e18601560e58840de00123b1024ba0e687a0df18a32a32d0ec0af0001d61ef8660e5000,
0x2ee0a600001501c02f04c06f15335a3660a60e03461d22784a01c41c538017a1c04174182130a60005ee71b2380cc0000380a90cc40e4a74b74c62655c75d75960df43d7776e676903800070a6e229b2a15a50df0004d15285725a363b59d6b10af43d7c10cc00042b5934116477185ee0402a10af00063770b40e0a900005306907257843d59324341124b3c40ce03842b71882207840e4c60225dd5b10392665c75962bb64570a0380004d15725a32640a16b174769f29b74607800000a3bc40e02202e4b75dd5b16900392700207fe5960380915173d86e22c12b48288297334473320380002af5d36e20380004d14de5725a32c86b15ee71b74700a09b6454e57fb00a0002af74c0267fb00a0000384b85bf63770b00300a5fa70c5f807808709e57b43d3a22935d98590a577c01562701b0204603e355800300007843d0a92937ba85908b0a53ad77c7897f10152b52db62705728402022b23000123d5732e057c09c87b18a7ae19c32c07800008f09f42c2972dc0a972880a0a9000016,
0x25325551b60365a66667d3b201f3943dc7c02b30df7cc7d75350df0000795887bf7ce6c80f07be0df00042b72b2dc4d275e7d50a62645797557608450ce3947c02a122b38c7f138f04b78c24b46804f7f92a302460345c45e45f0e982e2580845c50e629475b1950f018b7a51801824453135a211d1135cb5be0f35b81a60df4505361fa16a3583550dd0ce0000f31a611c13c45030a1061020f30002ea16d1e933b11c00030c16a16d1e96834281060006c97611f45270f300005a09665a47a75b0f018b5b80e611f19a1a60df4505361ec1fa3570e90001db1dd7d70e600035235c4550df0005ee6115950ce0007d526476000681b3945d77480a600057d0385770a663b40e4a74c62655d70ce43d69e60e0380005932c241102209a5d92ba06859c51a0064610ce00005306907257843d24459324341124b2bb3c442d5000ce09a5f263800600782205846f42b4d84a80cc4a74b74c64af0225dd4775b12700204616614ee03b2742b05a508d5eb3d86e27254520f93164478270a61d51d0,
0x552433bc5fd2d46036920060855797777fe0333ab3b218544c1a61a476e0f60f078618017f65e0ce0000226d50395b10e90002725dd4110ce65d2593bc42c4882e30550ce0005a52e30553bc0857fe08e2600df0002a37245870ce0004d15285725a32c54216b10ce43d5790df0e940b3dc5d17c07f174a7cb2dc6482a11060a42640240f378a22b38c45c0b70552460012532515c53bb7ce60c11c55847612e5366914501f030c0b700016c1fa7d411618b78e7c812e0002942b36c812e04b1a011c11c00046812216a16d18b1e91fa7d812e0005357d712200024b2c03ca04b0845857cf0f01957ce1a00b724617152245011c2b301d4765821f030c7cd0b700004f1882d46eb7c844a44c6dd7e66917610b76c90b70002460015821711f01f425152213e45030c16d1e984011c00039e41100105524610600009657965a0017d124605575b3ca3c03c30841885b811f6eb0f30005d55d75dc6112dc66858559d7d078c00169c0e90004207bc2dc51c01601926a58524b46804f24a38a001,
0xf011912310713214110e10341d21a1c93ff1db7c66c60ce0001031b920741a1763ee13f41310300014141d1c11c921a3731410001b61b920736d1410007c941d10721a21d3711070000f70ff1e92f213e0005ee7502985ca01e0072300f60003cd71806b26702522d4927f90ce0000b70a94210ce40e4a74b74c613e2656aa4cd0df43d7776e67910b70006e270a0df0004d15285725a363b6b10ce43d7c10ce00042b69572b2dc4d27ed72e74a4c35ee0ce0000b73c540e4a74b74c60ce43d5797770df42113e2e30f657c3c31010012534cd07e7910b700059d5a785313e0000550752461010004320f60778450917910f600029c2a37850915d72a22e30407872660f600027242c5d70df57c2c93c34090777910917967742e405806b14124184506e2da08274525c0010b63827071ac0ed79c5d015412416077812b31712f17b35f0d634c0df0001a81010fb79b60a0f30005dc7d04cd59d5ed70c2a37872b22660400df0000ce42142b2e40e94116e22a308a09c0df3dc84559d2e329e,
0x28c0dd29c5586622435305fd2467f903974441139e0e64094683b208413e2440ff15a1e916a7c40f71950f013811618b13051e7583581807d35a23421d635a0a60007f138f3a77f904b2a366808424a24b4685c578d4090e613e16a24475b16d1951fa10218b0f76837655b84c21e912a3ec3ee1b40dd0000ce3d54055d10dd5fa5f828c5ee0f67565ca1510ce0000dd1492b96490a677c22d7f90dd00027427876781b15100006b1030740752c80993ca1490002742780341030002a22a30285ee75b22d27829438f3943a901b00645e45f5797520260f00a42587c264908438c1952c00551010e613e1fa16d16a0f71021035b811719a1a60dd18b4681a01411f21d735010c12a3130dd0002fd30214e14100035535735c0dd0dd0001e910318b35576544733b4502f02f414e1030004fd5345364500db30c13e0004681a07582fd30214e10300040e4204d20ce5fa0f639428d05806b28c5d167728f27e7c525f00601a57922d01523038c46655806e3b94114cf22e3ca4095624af13e79e,
0x1a03ca0f04877c812a1361a475c16d8051451dd1f01411f234c1e95b811f3190e80b27610420004200ce4215fa28c5d128e5584090a126467d28d05806b62324138c28f27e01a23000125123d5730087e61050f70423a10847c70f01ab1231196c63064511078250080002530420f00f41191236c61073068254510420000ff1dd7ec1050004534553070f70000180420522532554ac6c76d17c717d44a4b65017e003a3331103214761ac0be6060fb0fe7ca1051ba41c1c84172143f30420000080130142d52d80844f85d16067e07ed0fe1e64507b713f0dd2306d11a01ab2f21fa33f5a27e300800017b17e7c80dd0003cd5d17f126a28c2945583cf0ce0a17d226e2b901958524b46876204f1010016662513b240d1711221430e616c0ff16d1e97d41956846d783b4161803450ce0007c27f126e2942b90145583cf6f00a126753047604f6662c324600125108413e7c70e614319513018b1e97583542f014f0ce00082e0ce42142b72b4d27562b975e7d50a625825f57976739422b38c,
0x3940080424215fa28c5d13d50080000420ce7d228d2b91060240390407d578a22b38c45c0d229c3cd55840927e04f24600125117111c19513818b10c1161300e612a04b24b12216d0ff1e935413c3554471a633b0420006ea7c708444a3333bb19412e6916ca1f045030c11c0000802ab2ac43d0845923bb4414a210c6d119512e6ca7d71f045030c10c00010910c7c810c0007d526478a22b38c45c11f11c55840947604f2460011712510e60d27cf0f019513818b11613012a04b1220ff1e93541f214f35544c3520d200052258113a1f43541e935112a00026a58524424b1220ff10216d1e968460c6c80f013018b35535f14f1f28210d275d6830d200066811c00124624a04b7d61db1dd69111c00001b2512535c511c04f78d04b7e66911dd7d611c0002ce7ce11c11c0002ab47a48704f2460012535c52ce7ce60c11c12e5366914501f030c11f00028c74f3cd5d10ce00027227640577c0015585d10262782a366822b38c7c228d2b975b10124624a2c001b04f0a12640841952b3188,
0x34f00d00000d0144402ad55858664300d0002b870d5a40a90004cd57759d2b57405d17a226603857c2530016602300420002cc2cd0750380000b04115ee00b2c20384d63a201b02060e09a0a24882bb06859c0062b146151400b0003ad0380420280392b609c6e22bb59c0067777312b50203a27fe49003800022d7f939072800657c3c307024205104200042071d08a09c2bb06859c00657c6510b93cd46e56d0380004cd57759d2cd3ad2b574002002d04022d3a20792b65c607072e0852422492653ca4677fe2602c800626622b08e74a76c1ff2a80fe76b65586900b77b00b0000380b75770080a942163b40e4a74b74c62655d704243d7775d909d2b85a566779d00800026542b7ed0df2840e904208609a4113bc29e05027e57e00e04200000840e4a74b74c60ce43d5795805d976709d63d6863bc24106b2842c166a5a508440903b0a42b00080000a67240426e27680ce00008609a5d93bc4ac6625d700673e0a60002a37242720e942b0420004d15285725a309d6b10a643d579767,
0x57759d5ed70c2c57400420a93ad2b55d12657a92660757394113b900602057c00d23000100d0000a926501e6113a243d65d0a90005d15d643d5ee00d08d41105751569f73608a0064840a90002cd0380550570422b53d75d126627e01404200004243d5d66112650420005ee00d08d4c34c822d2663a801e08e56d5d13d940f3ac5150334c900645f4694845120792c46305184f61e10eb45232110f53904200026042c25946e07900d00057d63f00b43d6ad7770420a960e57c3ad00d0b007e2bc0707ae7ab5a53cd4205c77ac2735582b63ab69a22b3a52b90235300390b62a808225c0011388713820ed7a624f3ca54858419c59110910b7b07b505128018c55700b0002537a30012b677a2302b56600b00005d15d87f12b500d07e2bc7ac0702932b62b94207ae69a22b3a500e7a64115c945c24f0e508225c00138254811800d00025377a7f10012b62b925c62c08200d29f02655822b3a526b28874e0742c04115c90240e50ec4468730511d919d1e859119c11386677f5482ef0f50d1,
0x3a22900f622d2352363ac5ca42c4d200609902346903f07048753346771f06e2dd5a54234eb0ab0a96e20ce4470b87071651591641d71e61f23054550a85fc1d00b714e59a72004200005149c4ea59a1e245214e5390b80007071591651d71e61f286c4555fc1d00b70db0b83170b94da19134c3540a80a80003133161270ce0003603611910b900019a1aa3610b800019719f3143310ab0ab0003590b73174470a834c0eb1913320b70000b819a3143314470b70002532cc49c4c20a90000425fa0a90420007777d042c0b00005ee29841101e03d05768b22d2352363ac42c0a96e229771d02303a4875331034222dc5a508d2e07032e20707420a90002cb66d0a90002b82c23d101e03403d0575a56112903a243d5ee08c08d22e22d2602be23506e03a46e0426e229771d5332bf0704237030a905559a0b00420000a905149c49d4c54ea14e1e24d43650dc0b000070715916416570855e72686c1e24555fc1d035b0a83500d652f3341261317060a90002532c92cb49c4c54c20420004cd,
0x19f0e71be37c17737a0b90003fd4014020e70e70001be1c237e0e60001bf1c737f0d20003743fe17722037b0ce0001891aa34f0b90003624da0eb3300b80006e274d71d73f09826007e7fe2590b70007777ba42c0b00002c565d6957ed25908c56d29069f73508a0064840a80000420a80b043d77742c7bb5fa5f80b78597b80420002cd66d7bb0572cc5ce0b70000b76e271d7685d12786362b82c20575a55d80550750b00b809509959b5f22623a80250270282be0060073b351246947860346f23500e49c0b92710ab0ce1e214e5390b000048e4fd14c0ce0001e64526040b90002b174140f0a90b80002c62cd0575a52cc0385fa0b70b058009d7bb0b70004205c76632724050a95d62b151509926059b00673c0b70003d10a929059b0060074780232380b000003628402522d7f90a90000a843d77742c7bb5fa5f80a98597b80a80002c566d5d87aa0a90000a86e271d7685d12b55a52b82785fa0a80002c53d74d25a52b50385d12840a80005d70b043d5ee41104205729801e03403d,
0x1f61f771030545245514f2f713f35811210d42f19271334e0d60db7791bf0e60b90003ad0b00b843d57c77742c0b94205f87402725a55fa7b32b62dc7510740754115c93c37ae0510240b61390e50820ca3a22571f525c00123b0ed0bf1e87b158419f35f0b000029385907d0817897b37f13dc5fa5a52b56602300012db0577b20b900065d7ed0b777707e2590b80002c53d74205a52b52cb5ef5d12657a92840753b94110203a265d2300010b00005d70b043d5ee65d3a24110b701e05725942c2602624880982903ac0330a869f00673508a46907048760346706e2855d10b968d0b80552c44f645545214f1e04ba5470dc6bd4f10a800002c2c73d82b163070e70f1461eb1f61f71543054552f713f0b844744c0c935610d42f0eb0c60dc4c42214021bf0e60b800019219c3110c90007130c60c933c35610d11244e34f3b542f0eb19f5257140d21bc3fc0c60002c30512c73d863070f70e1461541eb1f61f73054552f713f0b844744c6d83580c60c93560db0b94ca0eb7167140d20ce,
0x44e0421ed15a4e044c44911d34417f4bc0cd32d18634c00d0007597af16c1fe0d84e011d4bc0420001cb43c48600d15a4e044944c84d18618432d00d0007597af16c1fe0d84e044953b00d00005306907257826738a43d24459374b82e09f24324b4d27180584872d642b01a01b5af3935f582f0268334f983744c4498301a21a111e32010d36f0be0b50087fb2b45c223935614413f4b234e15500b00005e10f5da69f4715c235614434f5ea1f40f94a41c540241c1b721e3f22114170080000030084b85bf63770b00b00d0420a80b008609a0a25d943d2602624883a20b825973708a0664205c727200e51602503100300029074d0b95fa06605741101b0310252657fc72f0a906600045e45f03103100043e48348701a01b2653ac3d30260550752c32c462f70f0664690064cc26c0660000664ba4f268d14f1e04524555470dc6b74c41c34001bf0e60660002c70b905741101b02027847c80701503145f0b900042248348701a01b3ac4117284d22840267fb28b73206623970f70e1eb
]
private def chunks_g0_1 : List Nat := [
0x43d62605f0004935930474205d73d96e667100d74759c00600747d0232380470003d100d26705a05b23d26a4dc4bb80515f26d71b28f02804700075302522d7f900d00005306907257838a43d74724459382e09d09f24324b04700842b82272a4cc00800000800d0080005c76ab5b60470002672d35d10250263b80587f948701b39300d0884d92c43b54525e904700d0004e35af0e111b11e0be8310470000892c76680145e97182955af7fb0a12334f95c283744c8301a11a232010d35613f4b21555de36300d00000f01e01f74739369f7534df0060585af4714870a14f90080884d92c43b54521545e90f94e35b444c5c211e4e636f0e00be4e26b500800002502603304705f2c743843d4724c666800c5e983711b44c83422c83011e1a232011410d36f0be00800800007a07b6aa00b2cc00d76a43d6266716744e400b00042b71805e0005d460f26e43d5935ee82e69b71838a66874b03d26705a05b06822d60102348759c03f23500624b5b74714970a129d5374514964db00d6df39a,
0x68e59902500002500b29c5873d15c72793e30880a50df43d25c76909e67f00174562b00b00008f0930946ac43d2e005a25908300b00b0000530690725783bc43d0830882de00b29c5876e22c105848343246e46f09702500008f51746e00b00040e0890944d15295a300b00805f09e09f04702543d6716ad7454e900800042b59305e02505a05b06859c24338f24b2bf0660880a14664974dc5116df40d6710060070283993910315d747d39c85f0f95b448935453b6d304275911d15a0d54bc0250000d80e435449517f44e4516d344c3440420003d16df72a0285e126d80c01d49653739a4514db59f5b444c04211d15a35f0be4e14bc3600d803100074700d6e602522d03100e0250002673d100d00d00064766871b00d02374705a05b06848759c24324b2bf38f0a149739139803f5582a129d5374964db0661ea15a4e044c18d0a817f7be13132006600032d3540cd18634c0a80007597af16c1f41fe0d84e044944c4bc12c35417f3200660002cc04743d6716ad7454e90470002be0fa,
0x5f91110ea08300026b6150c20f111a1ac4901274702160e21de05f00004f05200b05c46804700040e74f0890944d15295a300d43d62667104742170c28e55861128c05f2cc0a528f0b10ac00d0005792764090a166628d28f05809f0a52d805f00026a5dc28c0ba09e57739f28e0ac26e0c483d04700082e09d09f5230475ee00d42170c60208806662605f00d00024338f02f03704323523646651303a06600005a05c05d24b24c39303703d22d28e3d940f0060075d13b64714840430a04b62c424e45f5e94b44f844e13f4e74dd6d84e81a832705f0005ba5233d15ee00d05a05b01e03d24326a61123523646605051d5205374514992e25403085b000d00052300b05a05c05d62624b05238a01e33d4d272a5ed28e5d128669f00648405882204700024304f05246600b00057d0084a74b74c666100b02504743d6266ac6ad5d95987693d000800057b59303104208f09f49a27927a2af0400470002597fe0420005d78920310000535783bc43d08208552b5930067fe4704906e6690,
0x2e43bc04f06b62325c74500179c5d062b22722822903b05f42104e2bd09740d0a04792da3988260c57f812b70405f00009e5775d962628e2bd5f842108900023b4055f828e0982da8260bb70505f0837960b60ed0f41241ac77812b12f31317b0891620bd0936160fb16130705f00027828011a16060a1f90931dc1e80a80d03450a754e2083f120e3f90930003013581a80a80003680a717e3496290d030109300035f36515308900007e25a0830c52800bc08300055c5cf17b0830002bd2e705f00057b2e33c50880930a559d2593bc59742b0475f825c27974528e69d5d003f73a00669662625742227a57c4664670974645ac0c20f10f41ac1a811a05f04429b49025a4702160c07050d73680fe1e860a16133b17d3670440000370440c20f10f411a1a81ac22c31d08307e25a4700d77052160c03680fe1e860a16136717d33b0440000c20830ea0f418e1905b24460891e80a816116230608300018e18f6285b25c30e40c13063670e30a80001ed1fb4b10d930009700034134944e089,
0x39405055829b7634d246672a05b2cb01562728d0a480726402064f22e05e4555621fa0052580845c56520f41d876677e4c218e34b00500005e14b1562fe05e0002f730814005e0000050090630962cc43b44165a0a44806520f01191237ed4f512813419024131b11018965343134a34e1401524552f20050000444216022cd05e05d5ee0660440003945230060a426405e00040e04405d24326a05046605b2676c000602f03026472a2cb5230a40440002c22cd4115ee05e74a04400000b04705d38a4115ee28c02000d00057d59341100a57768a0695785002640060070cc00a00000d05306957800a00a0002c22cd59d0af00d00000a42b05e24607800700a00000800d4a74b74c666104443d6266ac0892e33c50880a559d3bc2572e425c05f00174562b67f5c728e57c69d5d003f73a69622822726b42169a40506a5c401c8263a14640d70837960b60ed0f41a81ac77812f12b0930bb3683671617ec1dc00800032948711a09300007e4707050bb0830830002e33c55790880a559d257,
0x33200d0002a102000d02504208c4ad64600672d73708a00d0000222c22cc3cc00600742b7fb03a22f39c72d07926325908c08e4ad05a0682602623c44c129a4794f34bf76c0f95084490eb4cb3214454c075915817f1e01ec2ec1cc1cf60942e20120748f02500005306900b2de3bc51708c25329f4be46e4bd0794c200d00059800a00d6e20df28f5c72790695780252ba5006382b003b00646100a00029c08609a0a25d97310a60422602622992ba3bc3c481002005b0686467352797fb03b08a46629d46243355f4d57ee4515074491216d335a0cb0cd34618100d15816275900d00000d1173654cb15b30700d00000d1c64181b83eb3f517200d0003fc40317800d00029b2af6e200a0004d15285725a36b100a74f00d00557709d82e68a05d24338f6877493c20507e004428c39446605b0067540a438c71a2587564646520846600f023077e0f405e05f1db3073061520050002fe30015205f0001d81fa4553515e618f05e0005ee06604400004462667175524338f68a75428e5dc28c,
0x747805824600b0005d90b70310000255a56ac03108609a0a20a62602623bc2de05a05b73508a4660430504110225dd5b173000600724e42b6974d50440250002a22a36630225b10312cc3d142103100000b05a05c05d2de51708c25324b4be72903100029c08609a0a25d90a62993bc4882de73505a05b08a4660504115dd02027942b73000600724e0250002e33c548859d5a500d6e22e407e42b5f804228e00d00029b29c5dd4115d005d03700b03142127939000677474577300d00057d5934110225dd5b103900a5a56ac00d5770256e20df2c10b72c205306907200b3bc24b24c3c46902de5006380064610584874a84ee4d84af7254520f905e15327402027100a0003664e60e005e0000252c24d609a0a22593bc2602622ba3c481005b0686467347fb08a46643355f4d54340445074490eb05e12129d02029a02500036665f0c305e0003d840580516b4c00440000690720a624b2a22de51708c2534be72902500000d4cd6e20b72c12c206907200b24b4ad5172b4828829567447,
0x1a2300f404478f0c75b56060fe7e21f37e305c00033f3643660cf04700010279004400009665a0013a66522301231166534f50420005793e10840a026467d28d28f05806b62324138c28201a2300012512a465a4f87b713f14b00d14d02542126a6727eb0310002f42f50fb4507e91191881a01ab7c81101322e865331944a3475a27e80250004116270157e90f41191231881a026a5852f47c80fb11013245065331944a7e85a23470da33c0dd2d910700d0002cb52860226a0150167da28d46057901a3e104a22b2db06b7eb00b00059d5ed70c26a7e55dc28c7ea00a00057857d7e568a7d900700000540e4a74b74c600a00d5770256e20df5f803172429802228e5a56ac2785b102000b40f3d10060073cb7410950992623c105a05c05d46103b47808d4624be04346f3ca24b4d74d04ed4520f94ab1e604255c17c17e0470440050002f630d16216b0d13670470001611684512f81d04ae0440001990424cb30d16116836504200012912b3310420003c700b05a43a2de047638006,
0x3bc25c0012250ed69a1a877879b7ec7e21dc0070002d74870b654611a18e32c03b00005806b5790310822413bf3c340979c03b25c5d07960010b61ab3823b28261ac0ed12477812b12f31717b05b7b71d01dc0f34792f40fb11a3621f353e0b305f48b20f41c2224172053ea0310002042063ea05f00015315e3060d41f334c05b00025329b0015d75dc7742e474525c62c0820312886154212c903f04005b67d73a2412a03bf4110c26964872891331ac4c21a877e18e5460ec12d0f07967811f51d90fe3501f97ec14a30d04200005857948203100028e4322bd5f842100b0006ad49059876900a00040e0800a300774f00a28e55861129b28c39400b03168a7da42104202004038a74564a0a42640502300012512535c565a2a465b04406a4647e94f80f00f40dd78f5b50b44767c811031b18f05c0070002353ab0150840a02643b267d28d2af0590422e17e906a13024138c0f04641230dd05e05f2510012301166533120420004f805c27f2a85015b578f05f0000f41a82307c811605e,
0x6716b97770075775d976709d00a00b40e4a72bd42128e5f80020000805d328c39474f28e55800d28d28f00b0252be2e042168a7e00590a426440500127623064f66001a2e165208448711613003105e7de7e235114800b0001dd1fa7ec03100057900d27628d40905806b42126a38c83d7eb02500000b00d28d28f2be2e068a4217e00590a42642e106a24138c4647dd0f012302525366000123000b0000840dd05e0250b45b52827c801a2300012a42514f811005c18f31902500002502023000104425078f4f80250003b26271300252300010442504f836402500001a1164877c811031a4f85017e10250000360400ac67d0993a600d0005794090a126467d28d28f05806b62324138c28201a23000125100b0842a44f87b713f14b03142100d02514d00b0002697e77eb83d03100006b2d87c70f00f41191237e61050f76c610730645182500b00057857d2be00a0000074a74b763100a2e33c507b00b57c04207e2bd4217952e474503127966004067d4116273ab7960590b61ac03b082,
0x800b00d5586652923cf0442724b726606552a6bb85d0fd6586592387ae0fe06605f0ef36618c32907800019900a35d44a0660003153323330ad05f00000800b00d7f10440002b82dd46f00200500700800b00d04307004205b27228e3dc0870ef6664b740628406504405c52a6bb5a90ab1167c81a723817e0f032444a0470fd4543392f144e0420000031d41e92002f305c00000a05b44a31533317e05b00031032f17e05b00018c1991a832b04400002900800b00d2764b77f129304200000200300700800d09f24d3c70942484374d15c75ff04203b0582e006503b00004104300d6020872c304200003126603f50e03b00002900b00d26c03f58903100000200700800b00d69e6a605606924802500043f00a00d00044000a00b0000020030050070086936e76946f308a09c6a36fb43743943b6e257c7f24fa46f0a20a307b6c46e55056e66c54b74054f76f100a00043e0050080004420050070000020036de00500064400200300043843a43c44144300200362a63900800543d6fe,
0x4375fa5785796aa05c0562d408d2da05c00046f00200700800b03b04203126603f66529c08d2da6b204f24600162b05c00000800d58a59661104200066600d51c03b00000200500800b00d40c48502503b4b80560572e03c80045c72cc0770807d004208d02927266607828404308905c02500003f02928406600006519946f00200700800b00d02927244a5a105c5536666bb1974b729301523023801c02008638d2365620823e10873bb0664501e61f21f808c3f720a21336e05c0001b90032102183791ad37508c0000030050661df1e21e354444e08c1b92102183791ad3750660003f73f821308c00000505f0ef31332917c0890000f044600a0ec31508600007046f3bb7ae08708887a13208908c12044a08208608200031432b17c08c00018c19932b08900018a19c32c08800000600933533600b11524780330f0fe35d1df1e22f344e0832103f01ad3e60860003e83f845808300017c00332d0aa8035c00fe35d1df1e23510d33540820000290442920290003d146f002003005007,
0xa169e55924e00101203f0a009367803e5a00890003b147f0210a100000200700800b00d61906f70040d01203a5310662925dc0a00000023b047e02109a0002bd2d12df04504500009400200700800b00d4d16c265c6fc6a47003cd04455b29466526c09700046f00200300500700800b00d5fa57857903b7d008947e09366508208040e0242bd2b23b004477c03062b00124610104f48624e5df7622310981e92001d414c5424500fe2eb45409708d2da0871f209a26d00e56609e44a3a119116a35410a0a03e63e520908900016e16f1703780a000000505f0ef31332910a09e0000020070085593a114509a12519153b09a00054305f18218819434209a00028e2b03dc00a08716a1f256609719144a53b0d457051e09700053669100514a45054209800005f18832332413509700028428b00200700855b09300028e04408c00046f00200700800b00d5c70312663cd03f08d6653cf01c2943a108762b00124604f2da0890002a200200700800d5926e308200007707a00200700800d473,
0x700800d40d3bb0872446bc04b2ad0885c706606600000200758c0130212722b204408800007707a00200700800d4736aa07808955b08803104266626c07800026526600200866508900005106f43946f00200700800b2dd2e13c940d4860940892446086bc03f04b26604402b02d2aa2310333d703b86787a19b1328620ec0f033308800000200700800b00d07804469e2e155b55026907800026600200800d64166507800007407546f67200200300500700800b00d2dd2e13c940d48671f0650926bb68855960d85d6590fd0a17d00a60880784202760650000510023bb08749f0fe08608833519b1a536608800000700800d4ec2412760510a600007707a00700d08901203f2c90510a12ad59e01823002026f01a0a100003369b0083870a100000200700d0424b758c08900000200700800b00d6a405c0890560710734874b84640690a05dc6787d043749f66501a03d2a555928a05c00000200700809366627227655b0a000046f00200500700800b00d08943700449f09740e04509a,
0x1d5592a407800006907200800b00d24706600000200700800b00d46d57805c0650600625fa0337d02bc08d06606f4204b85c72b204461a55927606500028e00200700800b00d08c6fe55b26906f0002bd00d03b4d129c66329404406600007707a00200700800b00d46d4736636fd0330562d708d61a29c66655926c03300007b43946f00200700800b03b29c04209224c6ae2df40e5312c92d704f24500139d22502f3e103a47f1741a41297840ec0f033303300002f0332b302f00000200700a00d40c48504f0565c73c70942464d10013b74f703b03129c06500000200700800d6656e305c00000200500800b00d02505c06543700447349f07a3c940f04806f0746650972be69e6f00935dc01e03d45c0212a602500046f00200300500700800b00d5fa0650782b82be08d0927d069e0660930a04b866540f04b3d140e5c747e67c6802b203062b00109e44a10124e18022a0860892001d40884540fd2ed45034306500053669116245030430a0db0890002eb30b13c08800005106f002,
0x68210f1605541d634c09e00000200700800b00d08876709367d0824b701623278a09700000200700800d6aa0650824b72326f02b204426601608800000200300700800a00b00d05c46d0960786fe0334f75fa48504f0563c70802460013b703300000200700800b00d0330770802bc46d2bd05606308d48741106f5c70223af03300000200800b00d66346d0880600626fe03306f2bc08d03300000200740c48505603103b3c709229c08800000800b00d0784f770c0a067807800046f00200700800b00d0785876780930a04b867d2b240c03941162b00105524607800000d6630652a22b266604426607800000b03126667d06500000200300700800b00d08b09f0a56a346d09b4720255326fe0656a56a60de0600620482472be58707a47343706805c3e00446aa26f03926c55947f2b05310222c964802500000200500700800b46d6a406543700447349f07a56f0666ff6190602bc08d07856108866556328a55955b2a40650003b10020123b008800000200700800b00d06f66526c6fd,
0x6c367e4115420550fe3a64500fb5361fd3be26a23615416084e0a84450e809e0a70090000060092dc00200500a00b08240c0553a44b74f02c00140160193c06c35420fe26a4500fb5361fd46215784e0a84450e80a709e1603dc3e10260160005560050a800033e3e71951b33e60a700020120220337809e00000200300500700800b00d2642620045785790a103307d66309e6fe0a64215fa70c60257108c0925313c72ca06303300000200700800b00d03066309f67d03126c01c03a61a2bc3a10790a600000200700800b00d6e367d5920a10002a22b200200a00b00d40c6630150160600624f03920013b909f00008e09d00200300700800b00d0966aa03067d03126c6e35592b003000000200800b00d3a44e56fe26c03026903000000200800b00d09e5fa60240c67d76709309e00000200300500700800a00b00d09708e09d42c0964b86aa65a06508200125e40c4b73a451c6f024624e04f4e567e7d10140191013c06a82b04626122823a10793cf5b875b1885641956911dd542157,
0xb000000200b3c87390ac00000600200a0ab0ad3be0ac0fe0fb7af0ab00000300a1dd1fd6240af0000050fd4542e63051cf0ad00077b1926250ac00000605107500300500a00b41175776c0fe1480fd8661fd77b1926250ab00026526b0440aa00006a07400200300800d64b3be0a90002dd2e100800b00d5a403600000200300500700800a00b00d6a403308109b69457f00146d25d25e0920094370044fe03624e4b86e156f0a967a39250c00900000200b00d3b03b467702d0a900005306900200700800b06640703656f3b03b44a102d04027b03600003600700d39250c03600043500700800b5785790166630096fe0a702a60270c57108c00900006300d2ca4b80a700000200700800b00d02a67e26926a4b729c55b02a00026c26e00d51c02a29c02a00043500960270c57108c00900043500200700800b02667e5712c54b824624e04f0093b073a00900026626c00200700855b02600000200700800b00d67a6e30160000060092dc00200500a00b01603126628e29c3dc03f0404b7,
0xfb0b356e1834450e80b51cc1cf35b09e0ae48d2122173f621436909e00033918d1900b42022034574583761b23700b50003e63e81b50b400000500a0ef0f544b35e1cf5510b300000a0af1520fb4530b036456e1830b000000500a0ef44b6a231c1830b11cc1cf35d1931a309e3540ae6540b00002e82ff1cc0af00029b29f00200700855b0ad0002e540d43500500700800b03a03f0540622622693bb07904429b3d16520ab0183cf0ef2300200f00ad3a61161234f51ac0af0fd7af1ea1d63510ab0000af4f518d19631b0474450af0001901ac31b0474450af0000031dd1ec53a2ff0ad00043500700800b0442384b764c0ab00000200300700800a00b00d03608109b69403804a57f00146d4b825d25e46a0af0922b807c0ad6e46aa0aa55862e29f4b726a23023801a47901545c76b0a80754110ab7ee1cf1cc6240a80000062e000200500a00b0b00fe14840c5b70203be4110548661421cf1fc2fc45361b0b142f0a81930a800018344500536433944b0b10007af00a1041cf453305,
0x2e007f09603804a04e56d65a42146d4b800125d25e3be46b09d46a61500657f3e155801c0ad4b726b67e2300060000062e540d42200300500700b03a03f2692823e16d004429b7e623002001a3a63d10795b73bb71008306e1dd1ec7af7b70fd00600018118f32f0c831b08300000500a06e0fd4547af1520fb30d14716775f3370f035011211535b1cc31f18344535d18d0831b50b42023f006e00000a0af7b71441cc45375f0b142f7df32106e00000200300700800b00d06e08109b03804a04c04e57f42125d25e46a0926c207c6aa0aa6113dc0440ad4b76a804c00000200300700800a00b00d0a803807f4d15876bb0a95fa7d040c67d2e006e4115a80202724b723006e0002be2c206e0a900004c04e0360a800000200300700800a00b00d57d60d6ad0a90a861053240c6ba5c72e007f09603804a56d65a46d4b800125d25e46a09d4970ab57f0ae0ad4b726a67e01523023801c0204113a63cf6e45b723671009e09e0000031dd1ec1fd3010ae00000300500a0b00fd4547af1520f5,
0x300500700800b00d2642620040200144215fa42c2cc07d4d14853c701f5502e50570140000020070080140365500a103307707e2be01400000d0336630aa03300000200300700800b00d01407707e08007d2b82c201f5315506bc48660304b05740e03b0195c747e77c0212b201400005c07801f00000200700800b00d0142b82c208e0920975315506bc7d06030194202a05df5a80140002922965a803926601900007a00700a00d6aa0142dd2e509260304b2cc0553bb07948605740e4b710100140501400000200300700800a00b00d5500650880a102608e26542c04204b04d09640c65a46d55b6e400125e0140193b23a424524e3a14621016c33c001f6123e17ce6c80f00381ec16d15704e1cd04c10f11e6eb18731f0140002eb2ed0050fd04e00030b35f84011b1910e36d36eb18735704c00053569103800000200700800b00d57d26269e0365500204205c70422b808e2be0200000020080650260aa59202000000200300500700800a00b00d0ac00409e04c61053261440c5c7,
0x5d72a309302428203600028e29800200700800b06502655b3cf6810846120353a103800000200800d0334205c75d729c2a309304402478a45d03600029408c03300000300800b00d26225d09b03000000200300700800d03009b01657f6630a725e09202a01600000b00d0300a12e00a606266309f2cd67d26c6486d003a47f03000000200300700800a00b00d57d6ad6ba0680390600612e040c0965c765a00125d24603105441104051c49003100000200b3c83cc06201f00000200300700800a00b00d01408109b69457f00146d25d25e0922c66c24214b807c6e46c301f6aa24603324e0360aa67a4ef0ad61101400004b2dc43900200500700800b03955001602626540f0360441fd03140c0553a44113c00820350242b215716d1ec46204e1cd45054203842f10f67b03600000b00d60324c03900011b1911946d33580380005366911f445030430a0db03600000200700800b00d6aa25d25e69e6ad0aa09267a51c0ad03300043743800500800b00d00440f67a51c68f6e001f000002,
0x200700800d02a24604f4205d76e62a355b02e39928202402a0002bc00200300700800d06f0844205d703808007d2bd0564b848727600e3a155903800000200700800d0334205c729c2a304455b02e28b78a23203800000200300700800b0360a20a308a09c6a30910a40382d405640e3bf0677743c543757c3dc55b3e103600006900700800b64e3bf03800000300500700800b00d00907b0910a42640045785790a10364215fa42c0335f80360002b900200700800a00b00d03607e08007d0334205c75d70930a04b840e6802bd04200104b03924604f4870244117d103803a03600000200800b22662b78a0420000842b900500700800d05c24524e5d704f7620a02d44870224fc2b775a22a0ef0981881951d41e914c5421d775810b34218031303a0002582b93a14066a000200500700800b00d03504f76248754502222a00141124e75a1881957c81820891351d41e914c54232419a3420d63450380002b900200700800a00b00d03609d42c0964b884565a00155b24604f038420,
0x5407e09d6ad6ba06840d3bb5590843cf0ad42003800000200300800b0380360a208a09c6a30912d40593c006a65103600000200300500700800a00b00d00603607b0910a442166d07e08007d2642dd00406a0745506bb7514657d005924805b4110330ef3c062e55803a2764b729323023808611604c08405e04203600004c31331712804c00017c17e00a7a004c00000500a7c817e1a732478f44a45435d4503390420000031d41e91fa2f203a00000300500b00d0380060360a457d00426403800000200300800b08a09c6a30a464d05948006848603800000607b0912b803600000200300700800b00d6a403602a5326fe0090a20a308a09c6a30a403857c4373c54840560090002da00200700800b05640e6763e155947f3b202203800000200700800d06657843756f02a00000200300500700800a00b00d00907b0910a42640045780a102a4215fa5f829828e08c03355b65a0015aa24504f27f61202461300900000300800a00b00d06f03807e09d0964205d765a0013d74b802a02a,
0x61703a00000200700800d0393dc5fa57c0445f855b29203a00000300800b00d7747ba03900000200700800b00d00e43740b3c504905742c6763ca5dc6e85500360842a600e00000200700800a00b00d03084557c04403603555b55003904b3ca05005703b2922aa24600100e38100e0002c000200700800b00d0573c540e4376768453e155b03600007e08e42c00700800b00d4b803b40e0ad67603500000200700800a00b00d64d64e67505440e3bf0684b740d6762ce5590850ad07e2ad2bd7690464374f70223a669803529650900139202000000200300500700800b00d01407b0910a466d07e07d2642b82dd0044215500207d00a001400000200300700800b00d03661053261404206a00608a6a30a465105948600600000200300500700800a00b00d00607b0910a42e12e53c940d05906307e00409646a55965a00103803a2826d039601203f23061201a29800600000200700800b00d46505958b24704200000300800b00d61166f5aa66e03a00009100200700800b00d57d2be2c2,
0x6a30a407b09101643700401240b5dc3c54b80610634117743a54a16f447f6f024000102439201029307f26b0a708552d6172a400100000200700800b00d47307b64d67505406206340e6c140d4b767647d55902102239767d01229608526c0462d149002c28a01200000200700800a00b00d57c0162da01f4f75fa0432c907e0393e15f855947f3b201b02240e06124500122e2933810150160002bc2bf2c000700800a00b05005765a24600101f00000300700800a00b00d57d2bc2c005406365a0012460160000030050160a401f01400401400000300500b00d26400401407b0910380a10164215fa66e0445f829828802d0160002be2c23d100d0625c76e604428801600000d0310144215fa2e007e2cc01400001607707e2be01400000200300700800b00d0140a20a308a09c6a307b0910a40202d403a00e03508557c43740b3c55dc77466f67007e4a12a600e00000b0350362bd0570703ca03500004104300200300500700800b00d42c03a43700440b3c505766f3ca7740484c755d,
0xe01046d47307a03128b2bc08d55b2a42b001d03500000800b00d00e0105dc67801e2a503100000200700800d00e01428b6e32b055b03000000200700600900e00f56a01f4b94ff50a2d202900026600500700800b00d02600607126e57902c02e00447c01302122901f00000200500800b00d00600900e01046d47307a01b00425408001f00f4b950a6b82ce08d0290935dc29302000f00007100701040e09a02028402902900000800b00d00e01003009302600f0115dc2a500f00005206707100200700800600900e0102ba40e55009a70008d0202840295615093da03000000800b00d00e0105dc67802103c2aa02000006907200800d06601006d04505646401f00000700800d01457857909301b00000200800b00600e54562b6b201600000800b00d00e01061167801400005800200800b00600e0105740745732d901200000300800b00669c01000000200800669400e00043b00100900043600100600000200300500700800a00b00d02503000900600e5326fe01408a09c0a20a3,
0xe0102d905e00047d00905c00048400905b0000020094730540000070093ad05000000200625404e0003a200704c0003b400b04800000b00639e04600006d06604500032a01004300033101004200000400500400031401003f0000f800503b00045400503a0001d40030390001e900303800010000103100007c09526600200500700800b00d0250260060090445505752dd09469e5265a840a47c04b61805123102f39538301326e2a601a40f0042b326f6f74480ee3b556c4541e349c1103401ca34702500003400e01002f02f00009500200800b00d0060090206fe5752be50a02000009900200500800b00d00600903150a57571f2dd09469e03828401400440f0200200002b800200800b00d0060090102be46d08d69e03826650903128403100008f00200700804400600955b29256150956b03800001e00800b00d0100202a65dc02000000200700800b00d00600900e01001202902a5326fe6190606ff6cc03556a40a48304f05626c55b26e57603e2b0036000002007008009,
0xbb0000a50030a500044a00a0ba0004480010b90000f20010b80004be0100b70000ef0050b60000020094a10b50002920100b40002940100b300000e0102a50b100000e0102b30b00002930100af00000e0102ac0ae0003ce0100ad00047c00d0ac00000b00d3ac0ab00039200d0a90000020070082320a80000020070092370a70000020073af0a600000700838c0a400000800b00d2310a10000020094b90a000038100609f00038900d09e00000800d46409d00000800b00d24709c00000800d38b09b00000200700824809800000600938309700000700939409600000200600923e08f00000200700924d08e00048300d08c0002ce00e08b0002dd00e08a00000e0102e10890002d200e08800040a00d0860002d500e0830003e400e0820003dd00e08100041100b07f00000e0103df07e00040e00707d0000070093c507c00000200949407a0003b500607900000b0063b90780002a400e07700039a00607400007d00307000008a00306f00008b00306e00009c00306a0002aa010065,
0xed00006206302a08e0ec00000800d5780eb0000020095610ea0005a80100e90000b10bb0e80000020085920e70002652850d50e60000070085790e500000806a06f4800e400000700857c0e300000200900e0d20d55612a70e200000200700855b0e100000800b0065730e000000200800652e0df0005260100de0000020070085590dd0000020080065450dc00000800d5300db0000020070085500da00008d0900cb0d900000e01052c0d80005440050d70005420050d60000020060095090d50000020070085320d400000700950c0d30000020060095040d200000200600900e50d0d100000200600950b0d000000200600950a0cf0000070094fe0ce0000020060095060cd0000020094fb0cc0000020070080064ce0cb0004d70100ca0000050010ee0c90000fc00a0c80004780090c70000020094630c60002be0100c50002bc0100c40002e00100c300049100d0c200000b0062400c10002bd0100c00002a900e0bf0002b000e0be00000b00d3c40bd0003ba00d0bc000002009510,
0x26b26f40f0f501501c00460b0970bc04904c0f60c90740ca0b74cb10b03803951e04c0002ec30e1ce10b00003703d0103e00370000be0bf0cc07701a10a0000330100330000190100190000b00f210900086600a10700000a00e0107a01060000f90fa28b10500007a0a02c21040000a50ef06a0cb10300027b0770a00d526610200006909d10100007f0b51000006a100e2e507a0ff0000ed0b00b301101100000200600900e6890050000050010106f50010000850d908b0fe0000020096d60fd0000d50dc0dd26c0fc0000020060096ec0fb00000b00600425500b00000e0106fa0f600000100e0106ed05d00005a05d0f605a0000070085580fa00000800d6110f90000020086a606d00006406d0f606400000a01061e0f80000020060096b80f700000800b00609c04b23b0f60000020070080060096210f500006a0cb0f400000200908e05646b0f300000800b00662b0f20000a00d027c0f10000810d90f000004b06c08f06c0000df0e00890ef00061d00e0ee00000800b00d5dc,
0x3e55a27c0a909b0b529608d05d1a21061370b90c91230b803f0ba05503803110744f03b05821c41520d4181bb3fa0550003fb4041bb05800035d36603a0550000160480050e903700009509900300a00901b01600404e0800250f30372840930520670713950440da0e10de0e907d0c007f0d109a0a10214876cb0ae6f203803906508d05d01803115009704b13712327c6850b92f913203f14718034400a0000dc0f21090230ae04c00000800d02902f05401101601e03d0a10e926645c02127b04f05105507d0a60730a961c2c008d28a05d1310831881a904d1060b90b81a403f0ba4d30360390d71d713d59015c41245a1754141af4190370006576e96d20360000720450c01010560250000cc0cd0fb0e201f0dc0f21090ae02302000005806b00200700800d00e01201607057462307207307500b1006ef02f0c70966d001200000201606e0a50bb0cb0f40540361030200cd0fb0e20250d405a06d0890fc26c0e106006208608c10a0940376b309c0e80680150970c226e03c04c016,
0x3f0b80360380390c800309700c0ad10e3423441d61684f400300012c1310030c40ed0ad58e15c4d31e535513b3e620c21036a00300003d0d20970ad01500f00002901602001b00404e00a00f0a00cf0d00f708608c0560bd01801e55a03d0d34300b501d0a702b28d06904529608d05d0a41060b90c91301160b81a20f01231320430ba03a0380311071d744f03b05821c41520d3fa4181bb00a0000160480050b527d02e01800001f02901600f01a0730ce0d20f30180ac01e0ab03704f05207a07d28d02f2c061c08d0a405d1a00831881311060b90c90b81951a40430ba03a0380390c80470d613b0d704b52200f00013d1661d73420b22eb1f033a0470006e904703a03a0000fd01a07303700002103e0ac01e0000860160bd0d201f0ec01a0000020110162843b004802d01800007204e07008601f0d200f00008000f00a0a00cf0d00f703701805500a00001848709d01a0670930f103d01800004105607d02103e0f101e2840440970180ae0180000690870660451010564d807d03c,
0x2407004e0190ea04627c06c0b600c0c60c70570fd1376ce04219a31731e1080010000b50e927b0260000a10160320342842960440ea27c04b06509700c0240000d20de2660230000160d10050e901b0000cc0cd0fb0160e200f0dc0f204c07604e0041090b10b510007a0ab0bc03e0796a800f00026601600f01a02c02e0ab00f0000160140ab02d0a70a803401a00002b03d0a70140000440100162b202b02d0ab00f00001601200307004e0040e50eb0f300a0ec07f0780600bd0cd01400f0240400c600300028b1050160dd0300920b00d92c00410c702228d0a700f0b61a96ee1286cf04200f00000e01001651912805f00f00000a01401b0dc1090230db0c705603e09600a0000cc0cd0fb0160fc0e20260f21090f90b10b510007a0ab0bc07303e09600a00005401604c00a02a0d40ec05a0f307f10006009c0bd0cd0030cf05e0f143004101703e0110970030000c40fc01608d03503005d19500404e0800c00e905648705e0220be1a90f804d0a61191060b900f27c28a0a91880ee,
0xf110501603e43000b05e07000f0000c40fc0840770b102800a0000a500300400b07002004c00a0a00cf0d00f701400f01108808401e27d0b501d29600300008009142608308b03305608407d03c03e27c0b52960140000a500a01f00f0110e208401e03705207a2c000a00001101805205309301100005607308c00f0000800910a502500a01400f2660ea27b05207a1020842c000a0000e100f04f05248702128a07307d00f00000f02e0b527c07d07300f0000a16f00710da08b0c008402400f0000110332840d50440b000a0000e50eb00a0030000cb0160030ef00105a0890c30cf0600620c50cd0bd00100001600f1040010dc0f204c07004e0041090db0d20fa0b408d71f0cf2b80010000010190cf0d00f708908606400503d03e28401a0010000b30160270050050000160190140ab0b527b01a02e01900003e0d22660140140003d10160d50050440b00190000cb0160010cf0f708a09271f01b0262960e127b01d0010002b80c50160922c20d906401b0230260a100102f0320d8,
0xc006401900000100300d00a0e405b0830680180000070080090df0e001600300500b00d01105e04a0591000c10040140120a00d009e6980500ed6f407e0070000f900300b00d05005c0210140000110aa0e60440d507e01200001101206901100000700800100500b0e40563bf01200000300b00d05b07c05601100000500a0910cb00a0000cd00a00f00000100a0a200d00000100a0a300b00000800d00300546c00a00006a00100500006f0010030000160010030ef00505a0890cf00a0c50cd0bd06206308e09806800100006006108e09806800a0000a500f10400b0cf0d00f708908a09009106408600a0050dc0f20820b40ff0e700500028400503d0050002b84260900910190dc0f204c07000b1090db0d20fa0b400b0000cc0cd0fb0160e200f0dc0f204c07600b1090b10b510007a0ab0bc03e0796a800f00026600d01600a0ab0b502e01a3a040f00400f00002b02c0a70a802f00a0000a501200302a0d40ec05a0f307f1000600bd07b09100a0cf0f703300f0dc0f207e003000,
0x1600300d00f00c0010080020b42960ed02205c0010000020060dd0e100300a0110050090140070080620bf01323f00438401c09f00200000b01200707d05700800001600b00f01100800900c0140d01000c100409f09e0150170af00700000e0100010070080090850cf2d00010000080120410140000030070080cf05e0120000f700800c0000a000800900000100300f0110190050070d40630c40e30040c104904d05e00800005a00500700000100f00a0070180080a00cf0f70fe0050b50090dc0f20810e10b400500027b0f10fb00b04402c0af00900001600500f01129629151400500000800900e01001600100300500b00d00f01101904905707f1000c10040140e32c00da0120e606404440b08f02e05109f0af85000c00800000b00d00f07c
]
private def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1]
private lemma units_ok (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = false) (c2 : rows 0 4 = true)
    (a : Nat → Bool) (ha : ∀ (i : Fin 8) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) :
    ∀ cl ∈ units, validCl a cl := by
  intro cl hcl
  unfold units at hcl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨by decide, 0, Or.inl ⟨by decide, by have h := ha 0 0; simp at h; exact h.trans c0⟩⟩
  · exact ⟨by decide, 3, Or.inr ⟨by decide, by have h := ha 0 3; simp at h; exact h.trans c1⟩⟩
  · exact ⟨by decide, 4, Or.inl ⟨by decide, by have h := ha 0 4; simp at h; exact h.trans c2⟩⟩
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal 12 12 4095 255 1312 69 0x4ff67ffe60000000000000000000000000000000003d004a08000a2231cc9430840c71902a03821077fdff48c700078f100ff4ae70007cd5006f68e68002ef50000000000000000015204110000001001000080200802003400000000104422080000a09fffffbff7b5ffe9eebdcc7e7bfdefeebc8e7fffd5e9eebdde7fffffe9aeb99c7fffff6beeb8e0bfffffdd30007f371000f730007e3f1000f730007f2590000288a98806000088a0d05fc4f002cceffffffe7fff7df080dbf040104010480184a61410048ffff5ffe6bff7ce00000100008642000000000028604ceeffffff67ff7dedfafffde7bff7cf012000000000000000004008001000592086c000059005920a640000190000000001000000000000010000002ab9620bdb906ddb3ce2e7d1bfbdf7fffdfeff79cfffffffffffbf7bffffffffffff5bd068000031a000 chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl)
    (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = false) (c2 : rows 0 4 = true) : HasClique 8 31960512 rows := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < 8 * 16 then rows ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin 8) (j : Fin 16), a0 (i.val * 16 + j.val) = rows i j := by
    intro i j
    have hlt : i.val * 16 + j.val < 8 * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF, validCl a0 cl := by
    intro cl hcl
    unfold baseF at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact (hRam cl h1).1
    · exact units_ok rows c0 c1 c2 a0 ha0 cl h2
  have hL := hS a0 hF
  have hAll : ∀ cl ∈ filterMask 0x4ff67ffe60000000000000000000000000000000003d004a08000a2231cc9430840c71902a03821077fdff48c700078f100ff4ae70007cd5006f68e68002ef50000000000000000015204110000001001000080200802003400000000104422080000a09fffffbff7b5ffe9eebdcc7e7bfdefeebc8e7fffd5e9eebdde7fffffe9aeb99c7fffff6beeb8e0bfffffdd30007f371000f730007e3f1000f730007f2590000288a98806000088a0d05fc4f002cceffffffe7fff7df080dbf040104010480184a61410048ffff5ffe6bff7ce00000100008642000000000028604ceeffffff67ff7dedfafffde7bff7cf012000000000000000004008001000592086c000059005920a640000190000000001000000000000010000002ab9620bdb906ddb3ce2e7d1bfbdf7fffdfeff79cfffffffffffbf7bffffffffffff5bd068000031a000 baseF ++ seg2, validCl a0 cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree 12 (filterMask 0x4ff67ffe60000000000000000000000000000000003d004a08000a2231cc9430840c71902a03821077fdff48c700078f100ff4ae70007cd5006f68e68002ef50000000000000000015204110000001001000080200802003400000000104422080000a09fffffbff7b5ffe9eebdcc7e7bfdefeebc8e7fffd5e9eebdde7fffffe9aeb99c7fffff6beeb8e0bfffffdd30007f371000f730007e3f1000f730007f2590000288a98806000088a0d05fc4f002cceffffffe7fff7df080dbf040104010480184a61410048ffff5ffe6bff7ce00000100008642000000000028604ceeffffff67ff7dedfafffde7bff7cf012000000000000000004008001000592086c000059005920a640000190000000001000000000000010000002ab9620bdb906ddb3ce2e7d1bfbdf7fffdfeff79cfffffffffffbf7bffffffffffff5bd068000031a000 baseF ++ seg2) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc

/-- Segment 1: the clauses of `seg1` are consequences of the instance CNF. -/
def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ seg1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
/-- Segment 2: the clauses of `seg2` are consequences of the instance CNF and of `seg1`. -/
def H2 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    (∀ cl ∈ seg1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ∀ cl ∈ seg2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 rows c0 c1 c2
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl := by
    intro a hF
    have l1 := h1 a hF
    have l2 := h2 a hF l1
    exact l2
  have hc := glue_all hS rows c0 c1 c2
  dsimp only [HasClique, edgeBit] at hc
  exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
