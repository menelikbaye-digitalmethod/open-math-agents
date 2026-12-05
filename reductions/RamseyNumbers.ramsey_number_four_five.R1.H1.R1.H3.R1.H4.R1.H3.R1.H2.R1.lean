import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Splits one cube of a gluing instance of the R(4,5) proof into consecutive segments of a single
resolution refutation. `baseF` is the CNF of the instance (Ramsey clauses and the unit clauses of the cube);
each hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,
which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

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
private def units : List (Nat × Nat) := [(1,0),(8,0),(0,16)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 8 31960512 ++ units
private def seg1_0 : List (Nat × Nat) := [
(0x9080000,0x300000000),
(0x1200002200,0x0),
(0x804480000,0x801000000000),
(0x4000,0x8400000000000000),
(0x4480000,0xc000000000000000),
(0x8480000,0x4002000000000000),
(0x180c180000000000000,0xc0000000),
(0x10015041000000000000,0x404000000000),
(0x480cc80000,0x0),
(0x14400000,0x801000000000),
(0x8041804180000000000000000,0x410000000000000),
(0x6080000000000000000,0x40000060c000000000000),
(0x2400000000112400000000,0x1100),
(0xa08100000000,0x400000000000080050000),
(0x8041804180000000000000000,0x41000000000),
(0x800000000948aa00,0x4400000000000000),
(0xa00000000000a800,0x4000000000000000),
(0x2800,0xa000000000),
(0x504100000000,0x800004040000000001000),
(0x8000000000c18100000000,0xc0000100),
(0x408140000000000000000,0x8000000890000000000000),
(0x400000000596400000000,0x1160),
(0x140000000000146000000000,0x60),
(0x4000,0x840000000000),
(0x800,0x48000000000),
(0x4000000000004000,0x480000000000000),
(0x400000000500400000000,0x200000000000050020000),
(0x809080000000000000000,0x200000902000000000000),
(0x400400000000510400000000,0x1100),
(0x944000000000000,0x800000088400000140),
(0x80020000000080a200000000,0xa0),
(0x428200000000,0x400000284000040020000),
(0x8001880000,0x100200000000),
(0x500100000000,0x200000000000050030000),
(0x9008904000000000000,0x80040000),
(0x8002880000,0x200400000000),
(0x9040000,0x40100000000),
(0x9040000,0x401000000000000),
(0x10005200000000000000,0x400000424000000000),
(0x40809080600,0x100000000),
(0x90c0e00,0x100000000),
(0x8484200,0x908000000000),
(0x400000000000600,0x801000000000000),
(0x800000000000a800,0x1080000000000000),
(0x8081000100004800,0x40000000000),
(0x100100000000504100000000,0x4040000000000000),
(0x2800,0x1080000000000000),
(0x2200,0x14000000000),
(0x408000001882c00,0x1000000000000000),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x3000),
(0x0,0x9000),
(0x0,0x6000),
(0x0,0xc000),
(0x0,0x90000000000000000),
(0x0,0x1010000000000000100),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x10080000000000001000),
(0x0,0x20080000000000002000),
(0x0,0x40080000000000004000),
(0x0,0x80080000000000008000),
(0x0,0x900000000000000000000),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x80100000000000000000800),
(0x0,0x100800000000000000001000),
(0x0,0x200800000000000000002000),
(0x0,0x400800000000000000004000),
(0x0,0x800800000000000000008000),
(0x0,0x9000000000000000000000000),
(0x0,0x401000000000000000000000400),
(0x0,0x2008000000000000000000002000),
(0x0,0x4008000000000000000000004000),
(0x0,0x90000000000000000000000000000),
(0x0,0x1010000000000000000000000000100),
(0x0,0x4010000000000000000000000000400),
(0x0,0x8010000000000000000000000000800),
(0x0,0x10080000000000000000000000001000),
(0x0,0x20080000000000000000000000002000),
(0x0,0x40080000000000000000000000004000),
(0x160000,0x0),
(0x260020,0x0),
(0x2120200,0x0),
(0x20122000,0x0),
(0x4220420,0x0),
(0x80228020,0x0),
(0x2820280,0x0),
(0x80828080,0x0),
(0x6020600,0x0),
(0x24022400,0x0),
(0xa002a000,0x0),
(0x8140800,0x0),
(0x40144000,0x0),
(0x1240120,0x0),
(0x10241020,0x0),
(0x8440840,0x0),
(0x10441040,0x0),
(0x9040900,0x0),
(0x41044100,0x0),
(0x50045000,0x0),
(0x42104200,0x0),
(0x28102800,0x0),
(0x1600000000,0x0),
(0x2600000020,0x0),
(0x21200000200,0x0),
(0x201200002000,0x0),
(0x42200000420,0x0),
(0x802200008020,0x0),
(0x28200000280,0x0),
(0x808200008080,0x0),
(0x60200000600,0x0),
(0x240200002400,0x0),
(0xa0020000a000,0x0),
(0x81400000800,0x0),
(0x401400004000,0x0),
(0x12400000120,0x0),
(0x102400001020,0x0),
(0x84400000840,0x0),
(0x104400001040,0x0),
(0x90400000900,0x0),
(0x410400004100,0x0),
(0x500400005000,0x0),
(0x421000004200,0x0),
(0x281000002800,0x0),
(0x16000000000000,0x0),
(0x26000000000020,0x0),
(0x212000000000200,0x0),
(0x2012000000002000,0x0),
(0x422000000000420,0x0),
(0x8022000000008020,0x0),
(0x282000000000280,0x0),
(0x8082000000008080,0x0),
(0x602000000000600,0x0),
(0x2402000000002400,0x0),
(0xa00200000000a000,0x0),
(0x814000000000800,0x0),
(0x4014000000004000,0x0),
(0x124000000000120,0x0),
(0x1024000000001020,0x0),
(0x844000000000840,0x0),
(0x1044000000001040,0x0),
(0x904000000000900,0x0),
(0x4104000000004100,0x0),
(0x5004000000005000,0x0),
(0x4210000000004200,0x0),
(0x2810000000002800,0x0),
(0x600060000,0x0),
(0x1200120000,0x0),
(0x2200220020,0x0),
(0x8200820080,0x0),
(0x20202020200,0x0),
(0x40204020400,0x0),
(0x200220022000,0x0),
(0x800280028000,0x0),
(0x1400140000,0x0),
(0x2400240020,0x0),
(0x4400440040,0x0),
(0x10401040100,0x0),
(0x80408040800,0x0),
(0x100410041000,0x0),
(0x400440044000,0x0),
(0x21002100200,0x0),
(0x81008100800,0x0),
(0x201020102000,0x0),
(0x401040104000,0x0),
(0x6000000060000,0x0),
(0x12000000120000,0x0),
(0x22000000220020,0x0),
(0x82000000820080,0x0),
(0x202000002020200,0x0),
(0x402000004020400,0x0),
(0x2002000020022000,0x0),
(0x8002000080028000,0x0),
(0x14000000140000,0x0),
(0x24000000240020,0x0),
(0x44000000440040,0x0),
(0x104000001040100,0x0),
(0x804000008040800,0x0),
(0x1004000010041000,0x0),
(0x4004000040044000,0x0),
(0x210000002100200,0x0),
(0x810000008100800,0x0),
(0x2010000020102000,0x0),
(0x4010000040104000,0x0),
(0x6000600000000,0x0),
(0x12001200000000,0x0),
(0x22002200000020,0x0),
(0x82008200000080,0x0),
(0x202020200000200,0x0),
(0x402040200000400,0x0),
(0x2002200200002000,0x0),
(0x8002800200008000,0x0),
(0x14001400000000,0x0),
(0x24002400000020,0x0),
(0x44004400000040,0x0),
(0x104010400000100,0x0),
(0x804080400000800,0x0),
(0x1004100400001000,0x0),
(0x4004400400004000,0x0),
(0x210021000000200,0x0),
(0x810081000000800,0x0),
(0x2010201000002000,0x0),
(0x4010401000004000,0x0),
(0x2000200020000,0x0),
(0x4000400040000,0x0),
(0x10001000100000,0x0),
(0x402000000000400,0x480000000000),
(0x20600,0x50000),
(0x40200060600,0x800000000000),
(0x4000000090c0e00,0x1000000000000),
(0x402000000060600,0x8000000000000000),
(0x20600,0x8010000),
(0x2a000,0x40080000),
(0x800000000044800000000,0x10000000500000000000140),
(0x600,0x80100000000),
(0x48000000000c4800000000,0xc00000000000000),
(0xa08280020000000000000000,0x20800000),
(0x2048604860000000000000000,0x0),
(0x8803c800000000,0x0),
(0x2220622060000000000000000,0x0),
(0x500100000000000000000000,0x2000000000000500300000000),
(0x500100000000000000000000,0x20000000000000000500300000000),
(0x2040000000002c4000000000,0xc00000000000000),
(0x3600000000000000000000,0x10000003700000000),
(0xa00200020000000000000000,0x40000000e00000000000),
(0x2800680060000000000000000,0x800400000000),
(0x800000000090800000000,0x200000902000000000000),
(0x20800000000069800000000,0x0),
(0x1f001000000000000,0xf00000000000),
(0x10000000000c100000000,0x20000000000000000000e0),
(0x500100000000,0x200005003000000000000),
(0x1a8000000000000,0x100000000000001a0),
(0x10010000000010e100000000,0xe0),
(0x188000000000000,0x10000000000000001180),
(0x8100000000c0c100000000,0x0),
(0x10081a8000000000000,0x800800a0),
(0x10801a8000000000000,0xa0),
(0x281020000000000000000000,0x800000089000000000),
(0x18800000000000000000000,0x1000000000000000000000001180),
(0x118810000000000000000000,0x1180),
(0x80820000000000000000,0x1000000000009002000000001080),
(0x2a0020000000000000000,0x40000000e000000000000000),
(0x500000000000520100000000,0x2010000),
(0x80908000000000000,0x40000000d0000000000),
(0x4080648000000000000,0x2400000),
(0x30403c40000000000000,0xc0000000000),
(0x508100000000,0x200004003000000001080),
(0x8100000000c08100000000,0xc000000000000000),
(0x50010000000000000000,0x2000000005003000000000000),
(0x230070000a00100000000,0x40000008f007000000000000),
(0x80f48000000000000,0xf0000000140),
(0xee00,0x111e0),
(0x20c1000000410000,0x40000),
(0x4000000000004200,0x60000000000000),
(0x481000004a00,0x100000000),
(0x4000000000004200,0x140000000000000),
(0x8000000a800,0x400800000000),
(0x1420000000000000,0x88000000000),
(0x2800a800,0x400000),
(0x400000004200,0x6000000000),
(0x802100010000a800,0x440000000000),
(0x2800,0xa0000000000000),
(0x8022000014402200,0x480000000000),
(0xc8000000480000,0xc000000000040000),
(0x20600,0x80040000),
(0x5081400100002800,0x0),
(0x800180a12800,0x0),
(0x400000004200,0x804000000000),
(0x8040800,0x401000000000000),
(0x8480818100000600,0x0),
(0x440000000080000,0x8000000080100000),
(0x110212800,0x8000000000),
(0x80000000009c800000000,0x880000000000140),
(0x808380800000000000000000,0x300000000),
(0x100000000802100000000,0x1000008010000000300000),
(0x2600,0x48040000),
(0x440000004080000,0x8000000001100000),
(0x808081810000,0x40000000000),
(0x90800000000,0x2000000000000090a0000),
(0x8000000000f9800000000,0xb000000),
(0x180c180000000000000,0xc00000000000),
(0x14200c0000002800,0x8400000000),
(0x10041064000000000000,0x60),
(0x10001464000000000000,0x4040060),
(0x20410000000000000000,0x20000002241000000000000),
(0x88000002c80000000000000000,0x240000000000000),
(0x100110010000000000000000,0x8000000000000000000001000),
(0x81008920000000000000,0x8200000),
(0x400000000000600,0x101000000000000),
(0x120202920000160000000000,0x0),
(0x1420004000c10600,0x80000000000),
(0x80808182000000000000,0x1020000),
(0x800081a2000000000000,0x10200a0),
(0x4110e12800,0x0),
(0x69800000000,0x100000201000000000000),
(0x220120000000000000000,0x8000002090000000000000),
(0x80a180010000,0x8000000),
(0x400090c00000e00,0x1000000000000),
(0x81200000c0004200,0x420000),
(0x140110000000000000000,0x4000004050000000000000),
(0x100000000000144000000000,0x1000000050000004100000),
(0x421000000000000000000000,0x200000423000000000),
(0x608000000000000,0x400000000060c0000),
(0xc100010000000000000000,0x2000000000000000e0),
(0x448040000000000,0xc00000000000),
(0x8000c80000,0x400200000000),
(0x4288c000000a800,0x400000000000),
(0x42884000000ac00,0x400000000000),
(0x8120c0004200,0x420000),
(0x440040812e00,0x2800000000),
(0x40004200,0x600000),
(0x8120c0004200,0x400000),
(0xc0c100810000000000000000,0x0),
(0x80a200000000,0x40000000c0020000000000a0),
(0x400000000512400000000,0x4020000000001100),
(0x402000000002600,0x100000000000000),
(0x448000000004600,0x80040000),
(0x4090c090812800,0x40002000000),
(0x428200000000,0x400004002000002840000),
(0x24112600000000,0x0),
(0x400d9a680000600,0xc0040000080611a0),
(0x40000004001ee00,0x40000000080411e0),
(0x2000000000200,0x140000000000000),
(0x44800004600,0x80040000),
(0x2200,0x110000000000),
(0x40000002400,0x400800000000),
(0x8020000080010000,0x404000008000000),
(0x402000000002600,0x4000000000000),
(0xac00,0x400800000000),
(0x8021800000000600,0x480000000000),
(0x8001a081000000000000,0x20800000),
(0x5001000010614200,0x0),
(0x400010614200,0xa00000000),
(0x842080000000ae00,0x4000440000000000),
(0x0,0x801001100000),
(0x800000000000800,0x480000000000000),
(0x448000040044200,0x800000000000),
(0x1c8008800002200,0x0),
(0x448c0004001ee00,0xc000000480100000),
(0xc00081206200,0x4000000000),
(0x504100000000,0x800000000000040401000),
(0x100000000000520000000000,0x4000000000000042400000),
(0x18000000000c18000000000,0xc000000000000000),
(0x6e00,0x11e0),
(0x600,0x8010000),
(0x804480000,0xc00000000000),
(0x440804684200,0x0),
(0x44000002808a800,0x8000000000000000),
(0x4480000,0xc00000000000),
(0x8000000000008120,0x50000000000000),
(0x800000008020,0x480000000000),
(0xa000,0x40080000),
(0x8020000000008120,0x1000000000000000),
(0x844000001448a000,0x0),
(0x1000002800,0x108000000000),
(0x8020000000008120,0x40000000000000),
(0x1400000800,0x400000000000),
(0x80000000a920,0x8100000000),
(0x800000008120,0x5000000000),
(0x800088008820,0x400000000000),
(0x4000000000004100,0x401000000000000),
(0x808100480c484800,0x0),
(0x80000000a000,0x100800000000),
(0x800000008900,0x40100000000),
(0x8803c80000,0x0),
(0x8020,0x40400000),
(0x40020,0x48000000),
(0xc00000000218c120,0x41000000000000),
(0x4004000000004100,0x400000000000000),
(0x4081000000000000,0xc000000),
(0x8120,0x500000),
(0x2800,0x108000000000),
(0x8120,0x2440000),
(0x4000000000004100,0x201000000000000),
(0x2620,0x48000000),
(0x600000014002800,0x80000008000000),
(0x400000000000e820,0x0),
(0x800000008120,0x24000000000),
(0x800,0x480000000000000),
(0x60016080000,0x800000000000),
(0xc000c00000008120,0x40004000000000),
(0x8040800,0x201000000000000),
(0x800000008900,0x20100000000),
(0x900,0x401000000000000),
(0x8081800000008900,0x40000000000),
(0x802000008120,0x4000000000),
(0x8000000000008900,0x201000000000000),
(0x84001440a920,0x8000000000),
(0x40000,0x98000000),
(0x800000001440a920,0x80000000000000),
(0x1420040000002800,0x8000000000),
(0x800a800,0x2040000),
(0x2800a800,0x10000000),
(0x40014202800,0x8000000000)
]
private def seg1_1 : List (Nat × Nat) := [
(0x2a000,0xc0000),
(0x1440040000000000,0x801000000000),
(0x1420000000002800,0x8000000000),
(0x400000800,0x900000000000),
(0x900,0x20100000000),
(0x800000000000a800,0x220000000000000),
(0x600,0x801000000000000),
(0xa800,0x2240000),
(0x4100000000304100000000,0x30000000),
(0x400000020,0x480000000000),
(0x480000000008c800000000,0x8800000),
(0x800000000000a000,0x1100000000000000),
(0x4000600,0x1010000),
(0x4080400000040800,0x840000800000),
(0x40000000600,0x10100000000),
(0x400c480000000000000000,0x400000000000000000004000),
(0x28000000000428800000000,0x4000),
(0x428800000280a000,0x0),
(0x988000000000000,0x10000088000000100),
(0x40000000420,0x480000000000),
(0x800000000000900,0x201000000000000),
(0x4081060840800000,0x8040000),
(0x900,0x201000000000000),
(0x60800000000,0x80040000),
(0x164808000800,0x80000000),
(0x808100800000,0x2040000),
(0x828900800000,0x40000),
(0x800,0x4800000),
(0x4000000050040000,0x8008000000000000),
(0x14202800,0x80000000000000),
(0x4000500400000000,0x8008000000000000),
(0x42880280a000,0x0),
(0x400262000002620,0x0),
(0x4000421000000000,0x8040000000000000),
(0x420060800000920,0x1000000000000),
(0x8102800,0x800000),
(0x1400000800,0x100000000),
(0x4000000000800,0x9000000000000000),
(0x8000006080000,0x8004000000000000),
(0x80000000a800,0x22400000000),
(0xa0000000a800,0x100000000000),
(0x144010000000,0xc0000000),
(0x9080000,0x3000000000000),
(0x80000000a800,0x22000000000),
(0x14000000000800,0x1000000000000),
(0x800a800,0x11000000),
(0x418140800000,0x2000000),
(0x142000002800,0x80000000000000),
(0x20000,0x8010100),
(0x6080800,0x9000000000000000),
(0x94001620a800,0x0),
(0x200020,0x90000),
(0x160000001000,0x100),
(0x40000002800,0x80008000000000),
(0x4004000000004100,0x1000000000000000),
(0x1000002800,0x402000000000),
(0x1000002000,0x110000000000),
(0x28800800000,0x20040000),
(0x1000104100000000,0x102000000000000),
(0x80000002880000,0x2004000000000000),
(0xa000a00309080000,0x0),
(0x4004000000005100,0x0),
(0x8180000000800000,0x4100000),
(0x2000000000002000,0x140000000000000),
(0x8001880000,0x300000000000),
(0x2000,0x110000000000),
(0x10005000,0x20080000),
(0x12005000,0x80000100),
(0x2000,0x1100000000000000),
(0x818000800000,0x10100000),
(0xc180144011800000,0x0),
(0x140010007800,0x402080008000),
(0x18000880800,0x900020000000),
(0x20002000,0x1400000),
(0x28002800,0x402000000000),
(0x28002800,0x224000000000000),
(0x2840,0x402000000000),
(0x5000000000005200,0x8000000000000000),
(0x80000001882000,0x9000000000000000),
(0x1600100000000000,0x800400000000),
(0x288808180800000,0x40000),
(0x1600100000000000,0x10100000000),
(0x200020022840,0x400000000000),
(0x288102000001020,0x200000000000),
(0x288000010807000,0x9000000020000000),
(0x4280000000800000,0x8200000),
(0x2800,0x10800000),
(0x10001020,0x20800000),
(0x8180000000800000,0x10100000),
(0x8002880000,0x800400000000),
(0x4180400000002800,0x100000000000),
(0x4080408000006800,0x24900000008000),
(0x2800,0xa00000),
(0x6080000,0x500000000),
(0x4080408006080000,0x4000400000000),
(0x5280408000007800,0x2400008000),
(0x80000000a0010000,0x300000000000000),
(0x4080408004000000,0x4000400050000),
(0x80000000a0010000,0x204000000000000),
(0xc0804080a0010000,0x4000400000000),
(0x2840,0x40200000),
(0x4000000000005a00,0x8000000000000000),
(0x4000000000002820,0x0),
(0x284020000000,0x2200000),
(0x4000000000284000000000,0x20000002a00000000000000),
(0xc00000000000c900000000,0x0),
(0x284000000000,0x2a0000000000000),
(0x420,0x480000000000),
(0x80008480000,0xc00000000000),
(0xa000,0x100800000000),
(0x90800000000,0x10020000),
(0x828280,0x10000000),
(0x2a280,0x10000000),
(0x8020,0x404000000000),
(0xa000,0x400800000000),
(0x9080000,0x1002000000000000),
(0x200128000000000000,0x10000000000000100),
(0x608000000000000,0x10000000006010000),
(0x2080698000000000000,0x0),
(0x2080298000000000000,0x9000000000),
(0x102000000000142100000000,0x4010000),
(0x42005210000000000000,0x10100000),
(0x2000000000102100000000,0x80000000000000000001800),
(0x890080000000000000000000,0x10000000000000900),
(0x2000000000102100000000,0x10000000000000000001100),
(0x210000000000200,0x600000),
(0x908000000000000,0x10000000000000900),
(0x90800000000,0x3000000000000),
(0x200,0x1400000),
(0x4010412600,0x10000000000),
(0x40015091000000000000,0x0),
(0x698000000000000,0x10000000002010000),
(0x200000000a680,0x4000000000000),
(0x94808080200,0x0),
(0x600,0x10100000000),
(0x40004210000000000000,0x1000000031000000000),
(0xa6a0,0x90000),
(0x200000000a6a0,0x0),
(0x90800080600,0x10000),
(0x21800100000000000000000,0x10000020100000000),
(0x60800000000000000000000,0x10000060100000000),
(0x4808c80000000000000000,0x880000000000000),
(0x42000000000142800000000,0x1000),
(0x698000000000000,0x10000020100000000),
(0x200028400000000000000000,0x2000000860000000000000),
(0x1a8000000000000,0x1000000a000000100),
(0x40015081000000000000,0x108000000000),
(0x42005210000000000000,0x101000000000),
(0x600060a0000000000000000,0xa000000000000),
(0x40806680000000000000000,0x0),
(0x812000000000,0x24000000000000000000000),
(0x408000000000438000000000,0x3000000),
(0x204028410000000000000000,0x800),
(0x90800000000a6a0,0x10000),
(0xa280,0x180000000000),
(0x221000000000221900000000,0x0),
(0x29802080000,0x200000),
(0x500100000000,0x800000000000000005000),
(0x908000000000000,0x10000000000000001900),
(0x2800000000112900000000,0x1100),
(0x108010800000000,0x1050080000000000),
(0x8800000000038800000000,0x3000000),
(0x400100000000501100000000,0x1010000000000000),
(0x18081000000000000,0x4000000848000000000),
(0x14400000000000000000,0x1000001450000000000000),
(0x1100000000601100000000,0x60000000),
(0x244804400000000000000000,0x200800000000),
(0x388000000000000,0x20000000208800000000),
(0x1802100000000,0x50000000000000),
(0x8020000000008020,0x5000000000),
(0x90400000000,0x100000005000000000900),
(0xa6a0,0x900000000),
(0x40015011000000000000,0x10100000),
(0xa000,0x10080000),
(0x1000000000001020,0x2080000000000000),
(0x1020000000001420,0x1000000000000),
(0xa000,0x1008000000000000),
(0x12000000002200,0x0),
(0x1000000000001420,0x90000000000000),
(0x102000001420,0x100000000),
(0x200,0x140000000000000),
(0x600,0x101000000000000),
(0x600,0x1010000),
(0x1400000000001620,0x800000000000000),
(0x940094008000200,0x0),
(0x108010800082000,0x10000000),
(0x4181000040800600,0x0),
(0x104110000600,0x1000000),
(0x2000,0x11000000),
(0x228420,0x0),
(0x100000001420,0x9000000000),
(0x1041004000002600,0x10000000000),
(0x100000001420,0x88000000000),
(0x10001420,0x900000),
(0x800000000000a80000000000,0x2000002820000000000000),
(0x1000000010410600,0x100000000000000),
(0x14001620,0x8000000),
(0x100110011200,0x4061000000),
(0x9080000a280,0x10000000),
(0x80808080000a280,0x10000000),
(0x128000041084200,0x400000),
(0x928410800004280,0x0),
(0x4000000000004200,0x9000000000000000),
(0x8180000001002000,0x10080000),
(0x400001020,0x208000000000),
(0x8188000001800000,0x40000000),
(0x84808000000,0x40020000),
(0x10023420,0x800000),
(0x4000a80000004200,0x1080000000000000),
(0x1020,0x208800000000),
(0x1420,0x9000000000),
(0x8001a0810000000000000000,0x2080000000000000),
(0x44800000000,0xc00000000000000000000000),
(0x2150016600,0xc81000000000),
(0x1041000000002600,0x10000000000),
(0x28080,0x4100000),
(0x2600,0x480000090000),
(0x81008920000000000000,0x820),
(0x8120000001000000,0x500000),
(0x40004200,0x80400000),
(0xa08080000000a080,0x400000000),
(0x14245000c600,0x1000800000),
(0x1460000054004200,0x0),
(0x6020000000000000000,0x8000000000000000e020000),
(0x40004280,0x20040000),
(0x2840080000000000,0x402000000000),
(0x14001460000000000000,0x60),
(0x400346009c800001400,0x1088ef00640088120),
(0x400451140000000000000000,0x0),
(0x408b0200fe881801680,0x10a06f00644198020),
(0x8021000000002600,0x58000000),
(0xa800090809000000,0x40000000),
(0x9021002100000000,0x1000000000),
(0xa840000028000000,0x40000000),
(0x12801000000,0x70000000),
(0x40000028400000,0x220000000000000),
(0x4000000028404280,0x20000000000000),
(0x800200000000a0a200000000,0x0),
(0x890400000000,0x200000902000080040000),
(0x1f041000000000000,0x4040b0000000),
(0x20800001460000000000000,0x800000010000161100000060),
(0x10011061000000000000,0x60),
(0x20200000000028200000200,0x2000000000000000000020),
(0x120c0000b461000400001400,0x8000000000000611b0008020),
(0xf021a9a600c01600,0xa024411b0048020),
(0x80400000000094400000000,0x140),
(0x800000000000808200000000,0x80000000882000000000000),
(0x800000000000a9c600000000,0x882000020040140),
(0x420800001420000000000000,0x800000010000563100000000),
(0x800000008100a9c601000000,0x802000020040040),
(0x800000008000a9c601c00000,0x802000020040140),
(0x5000000000005200,0x1000000000000),
(0x80000080000,0xc00040200000),
(0x5000000000005200,0x2000000000000000),
(0x80000,0xc000c0000000),
(0x2600,0x490000000000),
(0x2600,0x410800000000),
(0x4001420000000000000,0x100000000010300000),
(0x1008120000000000000,0x400000000000008060),
(0x90070518b52000c140804200,0x800010a8ef00604318160),
(0x20600,0x90000000),
(0x22000,0x10800000),
(0x40030610dc900001400,0x802b00200008120),
(0x40614600fd800001400,0xa06f00700008120),
(0xa8010000a0000600,0x0),
(0x40004200,0x90000000),
(0x5001106100004200,0x0),
(0x5000000000006600,0x400000000020),
(0x42005280000000000000,0x1080),
(0x10412600,0xc80000000000),
(0x80800480000,0xc00040000000),
(0x1000000000002600,0x100010000000000),
(0x8000020000008200,0x450000400000),
(0x800000000000840,0x8200000000000000),
(0x1280108a800,0x50000000),
(0x400000004280,0x202000000000),
(0x500400000000,0x8000000000000000d0040000),
(0xb421a9a600001400,0xa0e0611b0048020),
(0x90800000000000000000000,0x10000000000000900),
(0x219021000000000000,0x90000000),
(0x20020000e400,0x0),
(0x4000000000004280,0x2004000000000000),
(0x6000000002600,0x48000000),
(0x2600,0x948000000),
(0x400000004200,0x900000000000),
(0x2600,0x49000000),
(0x418040002800,0x10000000),
(0x410440005091000000000000,0x500000100),
(0x20000000000469800000000,0x904000),
(0x219021000000000000,0x900000000000),
(0x8402840,0x800000),
(0x1420000010002800,0x800000),
(0x1d0b1000000000000,0x90004020),
(0x90400000000,0x20000000b04000000000000),
(0x2000204220420000000000000000,0x420000),
(0x280428a0000000000000000,0x0),
(0x304100000000,0x20000000241000030000000),
(0x4080608060000000000000000,0x80200000000),
(0x20020000a4120000000000000000,0x0),
(0x84800000000000000000000,0x2000000000000080a00420000),
(0x10002800,0x80000000800000),
(0x422000000000000,0x80000000c2200000000),
(0x5001000000000000,0x20000000050030000),
(0x20002041000000000000,0x2000000024100000000),
(0x820202120000802200000000,0x30000000000000),
(0x80c181000000000000,0xc0000100),
(0x8904000000000000,0x20000090280040000),
(0x5004000000000000,0x800000000000d0040000),
(0x14202800,0x8000000000),
(0x1460540000004200,0x0),
(0x80809480000000000000000,0x140),
(0x1440400000004200,0x800000000000),
(0x4000000000004280,0x2020000000000000),
(0x8402844000000000000,0x200400000000),
(0x2200620060000000000000000,0x200400000000),
(0x800a944000000000000,0x200400008140),
(0x152030000000000000000,0x8000012095002000a0000),
(0x40005000,0x80080000),
(0x5000,0x20080000),
(0xc0000000a0014200,0x1080000000000000),
(0x24282400,0xc00000000000),
(0x106400000000,0x80000100c000000000060),
(0x40804181000000000000,0x100),
(0x800081a1000000000000,0xa00100),
(0xa00280000cc80000,0x402000000000),
(0x10419041000,0x8000000000),
(0x80208121000000000000,0x100),
(0x452000000094400000000,0x800001a08000048000140),
(0x10002800,0x8000800000),
(0xa0000000a8010600,0x0),
(0x10000c182000000000000,0x808001009d0020b8a0100),
(0x8800a9a2000000000000,0x1020000),
(0x10412600,0x10000000000),
(0x400000005000,0x800800000000),
(0xa001800000000000,0xc00000000),
(0x400400005000,0x8000000000),
(0xf01100000000,0x800001010000000008000),
(0x100000000f01100000000,0x10100000e0000000),
(0x50000000000b56000000000,0xb0000060),
(0x808082000000000000,0x80000000a00008000),
(0x800c80000000000000000,0x20000000000000000000e0),
(0x52000000000952000000000,0x90000000),
(0x2100000000902100000000,0x90000000),
(0xc9c6f52100004200,0x14390a8ed0008160),
(0x228026000000000000,0x80040000),
(0x2400,0x41080000),
(0x808180000,0x108000000000),
(0x500010017600,0x8041000000),
(0x928010800000000,0x8000000000),
(0x2100000000902100000000,0x9000000000000000),
(0x100000000d0a100000000,0x90000000000040a0),
(0x2004698000000000000,0x904000),
(0x160200000000000000000000,0x4000000001002060400000000),
(0x1804188000000000000,0x4000),
(0x2400000000102600000000,0x1002000000000000),
(0x2000000000142600000000,0x1002000004040000),
(0x400000000000410400000000,0x100000005000000000100),
(0x2800,0x8000800000),
(0x8081000000004800,0x50000000000),
(0x160010000000,0x1010000),
(0x8180012000282800,0x500001000000),
(0x288000010282800,0x8041000000),
(0x840,0x8220000000000000),
(0x1008900,0x44000000),
(0x60800000000,0x50000),
(0x40000002440,0x30000000000),
(0x10000008900,0x440000000000),
(0x1044124000000000000,0x4020),
(0x1000900,0x94000000),
(0x1602000000000000,0x40000100206040000),
(0x41804080a800,0x140400000000),
(0x800,0x920000000000),
(0x5000500000000000,0x8000),
(0x5180500040002800,0x0),
(0x518051001020a940,0x1000000),
(0x1000000010210940,0x8200000000000000),
(0x1880080a000,0x10000000),
(0x82890000a900,0x10000000),
(0x1880000a800,0x10000000),
(0x1000900,0x4090000),
(0x41880180a000,0x0),
(0x602000000000000,0x1000000000007020000),
(0x10000000900,0x40100000000),
(0x400000000002440,0x300000000000000),
(0x80000a800,0x100010000000),
(0xa800,0x100010000000),
(0x602000000000000,0x80000000e0200000000),
(0x90c09001600000000000000,0x60400001000),
(0x602000000000000,0x1000000070200000000),
(0x2020602060000000000000000,0x204000000000000),
(0xa00100000000000000000000,0x4000000000000a00500000000),
(0x800,0x940000000000),
(0x160041881100a900,0x120000000000),
(0x1041000000000000,0x20000104300000000),
(0xa081000000000000,0x40000800520800000),
(0x814000400c8000000000000,0x1010000000008910000),
(0x1d0b1000000000000,0x900000004020),
(0x1000900,0x2010000),
(0x10806080900,0x100000000),
(0xa840,0x220000000000000)
]
private def seg1_2 : List (Nat × Nat) := [
(0xf0b1438800000900,0xb04900129914020),
(0x8081000000800000,0x4040000),
(0x4081000001008900,0x14000000),
(0x10400000000412400000000,0x4020),
(0x160200000000,0x400000604000010020000),
(0x130011008900,0x140010000),
(0x60200000000,0x80000000e02000000000000),
(0x60200000000,0x10000000702000000000000),
(0x400000000002400,0x1008000000000000),
(0xc081000000000800,0x5000000),
(0x468804081081a940,0x8001000000),
(0x412400000000,0x40000000000000005044020),
(0x60000000000160200000000,0x1002000000000000),
(0x900000000008940,0x200000000000000),
(0x80000000004800,0x204050000000000),
(0x80000000006800,0x4450000000000),
(0x18800000000a800,0x10000000),
(0x418800000180a000,0x0),
(0x8810281000a900,0x1000410000800000),
(0x408900001081a840,0x1000008001000000),
(0x200000000a000,0x204000000000000),
(0xa00100000000,0x40000a005000000000000),
(0xc900000000,0x1000000000000000d00000),
(0x1448140000902100000000,0x9000000008014020),
(0x500110012840,0x8000000000),
(0x90400040000000000000000,0x200000000000b000000),
(0x160200000000,0x400001002000006040000),
(0x4000000000002400,0x20),
(0x4000000000002400,0x0),
(0x5209520000000000000,0x900000000000),
(0x18000000000a1800000000,0xa00000000000000),
(0x69800000000,0x40000020c000000000000),
(0xa00200000000,0x4000000000000000e0020000),
(0x400000000104400000000,0x11000000000000000000000),
(0x5209520000000000000,0x90000000),
(0x400441140000104400000000,0x0),
(0x1021100000002800,0x450000000000),
(0x4b00410040000000000000000,0xb00400000000),
(0x400441140000000000000000,0x1100000),
(0x890409000000000000000000,0x800400000000),
(0xa00200000000000000000000,0x40000000e00200000000),
(0x20000000aa00,0x100000000000),
(0x2800,0x80000000800000),
(0x5440000010005200,0x1000000),
(0x200000000a6a200000000,0x8600),
(0x1440100000000000,0x11000000000),
(0xa800,0x120400000000),
(0x4003462000000000000,0x300200000060),
(0x8000000000f9800000000,0x11000000a000000),
(0x41044000000000000,0x20000100200420000),
(0x2000,0x1c0000000000000),
(0x1080000000001a800000000,0xa0),
(0xa800,0x502000000000),
(0x1460140000000000,0x400000000000),
(0x420042000000000,0x48000000),
(0xa001018809800900,0x40000000),
(0x400100000000409100000000,0x90000000000000),
(0x8000000000f9800000000,0xb00000000000000),
(0x408000000000438000000000,0x300000000000000),
(0x7420418811807900,0x100000040000020),
(0x818801800000,0x40000000),
(0x1400000800,0x100000000000),
(0x144000001000a800,0x43000000),
(0x800,0x92000000),
(0x12000000108a900,0x12000000),
(0x2041000000000000,0x1000000214100000000),
(0xa00100000000000000000000,0x40000a00500000000),
(0x812001000000000000000000,0x400000806000000000),
(0x1001044520000000000,0x800008308a0653a405220),
(0x801001044069800000000,0x8300a0653a001220),
(0x284000441044000000000000,0x38000000),
(0x20402441000000000000,0x400),
(0x546050980589a900,0x100010012000420),
(0x5461500000000900,0x800000000),
(0x452c09001644000000000000,0x100000101060c00001000),
(0x1662000000000000,0x40000060410020060),
(0x241026000000000000,0x10020000),
(0x100000000d0a100000000,0xd00000a0),
(0x18000000000c18000000000,0xc0000000),
(0x15001000000000000,0x800000000000d0000000),
(0x1f001000000000000,0xf0000000),
(0x5000000000002900,0x80000000000420),
(0x5400000010005200,0x100000001000000),
(0x0,0xc000c0000000),
(0x288200200802840,0x8000000041000000),
(0x5400000010005000,0x200000c0000020),
(0x18800882800,0xd00001000000),
(0x4282000000000000,0x40000400202840000),
(0xa800,0x224000000000000),
(0x100005688000000002000,0x10000000140224000005080),
(0x4804c8000000000000,0x480),
(0x4000000000000,0x140000000000000),
(0x600000f9800000000,0xb0ef00740088000),
(0x8081010000004900,0x40000000000),
(0x90800000000000000000000,0x2010000000000000000),
(0x4480448040000000000000000,0x480000000000),
(0x2a00200000000000000000000,0x4000000000000a00400000000),
(0x1041020210401000,0x1000020),
(0x1a801082800,0x0),
(0x110110010900,0x820002000000),
(0x1400144000001000,0x100800000000020),
(0x140014002800,0x400041400020),
(0x2900000000842900000000,0x8400),
(0x2840000000000000,0x20000002a4000000000),
(0x1f041000000000000,0x404030008040),
(0x2400000000012600000000,0x102000000000000),
(0x4403440000000000000,0x30000000),
(0x448140000012600000000,0x132000000000000),
(0x2804280000812200000000,0x102000000008400),
(0x220200000000a60200000000,0x8400),
(0x808100000000000000000000,0x400000000000000000000008480),
(0x8011801180000000000000000,0x110000000000000),
(0x95408040000000000000000,0x0),
(0x4081000000000000,0x8000000488100000000),
(0x408101080180a900,0x110000000),
(0x42204000000,0x40400000),
(0x400001040b44600401000,0x2000000000000030028420),
(0x6080000000000000000,0x400000000060c000000000000),
(0x42004290000000000000,0x9000000000),
(0x100114201000a900,0x300008041000020),
(0xc1008000000000,0x30000000000),
(0xa800,0x50200000),
(0xc081000001800900,0x4000000),
(0x4004000000000100,0x8000),
(0x4281000041800900,0x0),
(0x4281000040800000,0x1000000),
(0x200200002000,0x40080000),
(0x1400140000002800,0x800000),
(0x106110010000,0x2000000),
(0x1001106100000000,0x200000000000000),
(0x8081060205800900,0x40080000),
(0x2400000000102600000000,0x10020000),
(0x2800,0x41c000000000),
(0x4081800101a02900,0x14000000),
(0x5080000000002900,0x400000000420),
(0xd00700001441000000000000,0x10000900750500400),
(0x500400001441000000000000,0x80000000900440400400),
(0x70c147c001802900,0x300100100000420),
(0x5080408010006800,0x104900000808000),
(0x812801200000,0x40000000),
(0x3441000000000000,0x80000000300000008440),
(0x8c800000000,0x400000000000000048c80000),
(0x348000a001000000000000,0x80000000a203700008000)
]
private def seg1 : List (Nat × Nat) := seg1_0 ++ seg1_1 ++ seg1_2
private def seg2_0 : List (Nat × Nat) := [
(0x4000,0x8400000000000000),
(0x8480000,0x4002000000000000),
(0x2400000000112400000000,0x1100),
(0xa00000000000a800,0x4000000000000000),
(0x2800,0xa000000000),
(0x504100000000,0x800004040000000001000),
(0x4000,0x840000000000),
(0x800,0x48000000000),
(0x400400000000510400000000,0x1100),
(0x80020000000080a200000000,0xa0),
(0x400000000000600,0x801000000000000),
(0x800000000000a800,0x1080000000000000),
(0x100100000000504100000000,0x4040000000000000),
(0x2800,0x1080000000000000),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x3000),
(0x0,0x9000),
(0x0,0x6000),
(0x0,0xc000),
(0x0,0x90000000000000000),
(0x0,0x1010000000000000100),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x10080000000000001000),
(0x0,0x20080000000000002000),
(0x0,0x40080000000000004000),
(0x0,0x80080000000000008000),
(0x0,0x900000000000000000000),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x80100000000000000000800),
(0x0,0x100800000000000000001000),
(0x0,0x200800000000000000002000),
(0x0,0x400800000000000000004000),
(0x0,0x800800000000000000008000),
(0x0,0x2008000000000000000000002000),
(0x0,0x4008000000000000000000004000),
(0x0,0x90000000000000000000000000000),
(0x0,0x1010000000000000000000000000100),
(0x0,0x4010000000000000000000000000400),
(0x0,0x8010000000000000000000000000800),
(0x0,0x10080000000000000000000000001000),
(0x0,0x40080000000000000000000000004000),
(0x160000,0x0),
(0x260020,0x0),
(0x80228020,0x0),
(0x2820280,0x0),
(0x80828080,0x0),
(0x24022400,0x0),
(0xa002a000,0x0),
(0x8140800,0x0),
(0x40144000,0x0),
(0x1240120,0x0),
(0x10241020,0x0),
(0x8440840,0x0),
(0x10441040,0x0),
(0x9040900,0x0),
(0x41044100,0x0),
(0x50045000,0x0),
(0x1600000000,0x0),
(0x2600000020,0x0),
(0x21200000200,0x0),
(0x201200002000,0x0),
(0x42200000420,0x0),
(0x802200008020,0x0),
(0x28200000280,0x0),
(0x808200008080,0x0),
(0x60200000600,0x0),
(0x240200002400,0x0),
(0xa0020000a000,0x0),
(0x81400000800,0x0),
(0x401400004000,0x0),
(0x12400000120,0x0),
(0x102400001020,0x0),
(0x84400000840,0x0),
(0x104400001040,0x0),
(0x90400000900,0x0),
(0x410400004100,0x0),
(0x421000004200,0x0),
(0x281000002800,0x0),
(0x16000000000000,0x0),
(0x26000000000020,0x0),
(0x212000000000200,0x0),
(0x422000000000420,0x0),
(0x8022000000008020,0x0),
(0x8082000000008080,0x0),
(0x602000000000600,0x0),
(0x2402000000002400,0x0),
(0xa00200000000a000,0x0),
(0x814000000000800,0x0),
(0x1024000000001020,0x0),
(0x844000000000840,0x0),
(0x1044000000001040,0x0),
(0x904000000000900,0x0),
(0x2810000000002800,0x0),
(0x600060000,0x0),
(0x2200220020,0x0),
(0x800280028000,0x0),
(0x1400140000,0x0),
(0x2400240020,0x0),
(0x4400440040,0x0),
(0x100410041000,0x0),
(0x400440044000,0x0),
(0x21002100200,0x0),
(0x81008100800,0x0),
(0x201020102000,0x0),
(0x401040104000,0x0),
(0x6000000060000,0x0),
(0x12000000120000,0x0),
(0x202000002020200,0x0),
(0x402000004020400,0x0),
(0x2002000020022000,0x0),
(0x8002000080028000,0x0),
(0x14000000140000,0x0),
(0x24000000240020,0x0),
(0x44000000440040,0x0),
(0x804000008040800,0x0),
(0x1004000010041000,0x0),
(0x210000002100200,0x0),
(0x810000008100800,0x0),
(0x2010000020102000,0x0),
(0x4010000040104000,0x0),
(0x6000600000000,0x0),
(0x12001200000000,0x0),
(0x22002200000020,0x0),
(0x202020200000200,0x0),
(0x402040200000400,0x0),
(0x8002800200008000,0x0),
(0x14001400000000,0x0),
(0x24002400000020,0x0),
(0x44004400000040,0x0),
(0x104010400000100,0x0),
(0x804080400000800,0x0),
(0x1004100400001000,0x0),
(0x210021000000200,0x0),
(0x810081000000800,0x0),
(0x2010201000002000,0x0),
(0x4010401000004000,0x0),
(0x2000200020000,0x0),
(0x4000400040000,0x0),
(0x10001000100000,0x0),
(0x20600,0x50000),
(0x600,0x80100000000),
(0x48000000000c4800000000,0xc00000000000000),
(0x8803c800000000,0x0),
(0x2040000000002c4000000000,0xc00000000000000),
(0x20800000000069800000000,0x0),
(0x500100000000,0x200005003000000000000),
(0x1a8000000000000,0x100000000000001a0),
(0x188000000000000,0x10000000000000001180),
(0x10081a8000000000000,0x800800a0),
(0x10801a8000000000000,0xa0),
(0x18800000000000000000000,0x1000000000000000000000001180),
(0x2a0020000000000000000,0x40000000e000000000000000),
(0x500000000000520100000000,0x2010000),
(0x4080648000000000000,0x2400000),
(0x508100000000,0x200004003000000001080),
(0x8100000000c08100000000,0xc000000000000000),
(0x20c1000000410000,0x40000),
(0x2800a800,0x400000),
(0x2800,0xa0000000000000),
(0x20600,0x80040000),
(0x8040800,0x401000000000000),
(0x8480818100000600,0x0),
(0x440000000080000,0x8000000080100000),
(0x808081810000,0x40000000000),
(0x8000000000f9800000000,0xb000000),
(0x20410000000000000000,0x20000002241000000000000),
(0x100110010000000000000000,0x8000000000000000000001000),
(0x81008920000000000000,0x8200000),
(0x400000000000600,0x101000000000000),
(0x120202920000160000000000,0x0),
(0x80808182000000000000,0x1020000),
(0x800081a2000000000000,0x10200a0),
(0x140110000000000000000,0x4000004050000000000000),
(0x448040000000000,0xc00000000000),
(0xc0c100810000000000000000,0x0),
(0x80a200000000,0x40000000c0020000000000a0),
(0x400000000512400000000,0x4020000000001100),
(0x402000000002600,0x100000000000000),
(0x4090c090812800,0x40002000000),
(0x428200000000,0x400004002000002840000),
(0x24112600000000,0x0),
(0x400d9a680000600,0xc0040000080611a0),
(0x2000000000200,0x140000000000000),
(0x2200,0x110000000000),
(0x8020000080010000,0x404000008000000),
(0x402000000002600,0x4000000000000),
(0x8001a081000000000000,0x20800000),
(0x842080000000ae00,0x4000440000000000),
(0x0,0x801001100000),
(0x800000000000800,0x480000000000000),
(0x1c8008800002200,0x0),
(0x18000000000c18000000000,0xc000000000000000),
(0x600,0x8010000),
(0x44000002808a800,0x8000000000000000),
(0x4480000,0xc00000000000),
(0x8000000000008120,0x50000000000000),
(0x800000008020,0x480000000000),
(0xa000,0x40080000),
(0x8020000000008120,0x1000000000000000),
(0x1000002800,0x108000000000),
(0x8020000000008120,0x40000000000000),
(0x80000000a000,0x100800000000),
(0x8020,0x40400000),
(0x40020,0x48000000),
(0x8120,0x500000),
(0x2800,0x108000000000),
(0x8120,0x2440000),
(0x2620,0x48000000),
(0x600000014002800,0x80000008000000),
(0x800000008120,0x24000000000),
(0x800,0x480000000000000),
(0x8040800,0x201000000000000),
(0x900,0x401000000000000),
(0x802000008120,0x4000000000),
(0x8000000000008900,0x201000000000000),
(0x40000,0x98000000),
(0x800000001440a920,0x80000000000000),
(0x1420040000002800,0x8000000000),
(0x800a800,0x2040000),
(0x2a000,0xc0000),
(0x1440040000000000,0x801000000000),
(0x1420000000002800,0x8000000000),
(0x400000800,0x900000000000),
(0x900,0x20100000000),
(0x600,0x801000000000000),
(0xa800,0x2240000),
(0x4100000000304100000000,0x30000000),
(0x400000020,0x480000000000),
(0x800000000000a000,0x1100000000000000),
(0x40000000600,0x10100000000),
(0x400c480000000000000000,0x400000000000000000004000),
(0x28000000000428800000000,0x4000),
(0x800000000000900,0x201000000000000),
(0x900,0x201000000000000),
(0x60800000000,0x80040000),
(0x164808000800,0x80000000),
(0x828900800000,0x40000),
(0x800,0x4800000),
(0x42880280a000,0x0),
(0x400262000002620,0x0),
(0x420060800000920,0x1000000000000),
(0x8102800,0x800000),
(0x1400000800,0x100000000),
(0x4000000000800,0x9000000000000000),
(0xa0000000a800,0x100000000000),
(0x144010000000,0xc0000000),
(0x80000000a800,0x22000000000),
(0x14000000000800,0x1000000000000),
(0x418140800000,0x2000000),
(0x142000002800,0x80000000000000),
(0x6080800,0x9000000000000000),
(0x200020,0x90000),
(0x160000001000,0x100),
(0x40000002800,0x80008000000000),
(0x4004000000004100,0x1000000000000000),
(0x1000002000,0x110000000000),
(0x80000002880000,0x2004000000000000),
(0x8180000000800000,0x4100000),
(0x2000000000002000,0x140000000000000),
(0x2000,0x110000000000),
(0x2000,0x1100000000000000),
(0x20002000,0x1400000),
(0x2840,0x402000000000),
(0x1600100000000000,0x800400000000),
(0x2800,0x10800000),
(0x10001020,0x20800000),
(0x8180000000800000,0x10100000),
(0x8002880000,0x800400000000),
(0x2800,0xa00000),
(0x80000000a0010000,0x204000000000000),
(0x2840,0x40200000),
(0xc00000000000c900000000,0x0),
(0xa000,0x100800000000),
(0x90800000000,0x10020000),
(0x828280,0x10000000),
(0x2a280,0x10000000),
(0x8020,0x404000000000),
(0xa000,0x400800000000),
(0x608000000000000,0x10000000006010000),
(0x2080698000000000000,0x0),
(0x2000000000102100000000,0x80000000000000000001800),
(0x890080000000000000000000,0x10000000000000900),
(0x2000000000102100000000,0x10000000000000000001100),
(0x210000000000200,0x600000),
(0x90800000000,0x3000000000000),
(0x200,0x1400000),
(0x600,0x10100000000),
(0xa6a0,0x90000),
(0x200000000a6a0,0x0),
(0x90800080600,0x10000),
(0x42000000000142800000000,0x1000),
(0x698000000000000,0x10000020100000000),
(0x812000000000,0x24000000000000000000000),
(0x408000000000438000000000,0x3000000),
(0x90800000000a6a0,0x10000),
(0xa280,0x180000000000),
(0x500100000000,0x800000000000000005000),
(0x2800000000112900000000,0x1100),
(0x400100000000501100000000,0x1010000000000000),
(0x18081000000000000,0x4000000848000000000),
(0x244804400000000000000000,0x200800000000),
(0x8020000000008020,0x5000000000),
(0xa6a0,0x900000000),
(0xa000,0x10080000),
(0xa000,0x1008000000000000),
(0x1000000000001420,0x90000000000000),
(0x200,0x140000000000000),
(0x600,0x1010000),
(0x940094008000200,0x0),
(0x108010800082000,0x10000000),
(0x104110000600,0x1000000),
(0x2000,0x11000000),
(0x228420,0x0),
(0x100000001420,0x9000000000),
(0x1000000010410600,0x100000000000000),
(0x14001620,0x8000000),
(0x9080000a280,0x10000000),
(0x80808080000a280,0x10000000),
(0x8188000001800000,0x40000000),
(0x10023420,0x800000),
(0x1020,0x208800000000),
(0x1420,0x9000000000),
(0x1041000000002600,0x10000000000),
(0x28080,0x4100000),
(0xa08080000000a080,0x400000000),
(0x12801000000,0x70000000),
(0x80000080000,0xc00040200000),
(0x22000,0x10800000),
(0xa8010000a0000600,0x0),
(0x8000020000008200,0x450000400000),
(0x800000000000840,0x8200000000000000),
(0x90800000000000000000000,0x10000000000000900),
(0x2600,0x49000000),
(0x418040002800,0x10000000),
(0x8402840,0x800000),
(0x1420000010002800,0x800000),
(0x84800000000000000000000,0x2000000000000080a00420000),
(0x10002800,0x80000000800000),
(0x20002041000000000000,0x2000000024100000000),
(0x80809480000000000000000,0x140),
(0x8402844000000000000,0x200400000000),
(0x5000,0x20080000),
(0x10002800,0x8000800000),
(0x10412600,0x10000000000),
(0x400000005000,0x800800000000),
(0x400400005000,0x8000000000),
(0x2100000000902100000000,0x90000000),
(0x228026000000000000,0x80040000),
(0x808180000,0x108000000000),
(0x928010800000000,0x8000000000),
(0x100000000d0a100000000,0x90000000000040a0),
(0x2000000000142600000000,0x1002000004040000),
(0x400000000000410400000000,0x100000005000000000100),
(0x2800,0x8000800000),
(0x160010000000,0x1010000),
(0x1008900,0x44000000),
(0x60800000000,0x50000),
(0x40000002440,0x30000000000),
(0x10000008900,0x440000000000),
(0x41804080a800,0x140400000000),
(0x800,0x920000000000),
(0x1880080a000,0x10000000),
(0x82890000a900,0x10000000),
(0x1880000a800,0x10000000),
(0x41880180a000,0x0),
(0x10000000900,0x40100000000),
(0x400000000002440,0x300000000000000),
(0x80000a800,0x100010000000),
(0xa800,0x100010000000),
(0x602000000000000,0x1000000070200000000),
(0x800,0x940000000000),
(0x1041000000000000,0x20000104300000000),
(0xa081000000000000,0x40000800520800000),
(0x60000000000160200000000,0x1002000000000000),
(0x900000000008940,0x200000000000000),
(0x18800000000a800,0x10000000),
(0x200000000a000,0x204000000000000),
(0xa00100000000,0x40000a005000000000000),
(0x160200000000,0x400001002000006040000),
(0x4000000000002400,0x0),
(0x890409000000000000000000,0x800400000000),
(0x20000000aa00,0x100000000000),
(0x2800,0x80000000800000),
(0x41044000000000000,0x20000100200420000),
(0x1080000000001a800000000,0xa0),
(0xa800,0x502000000000),
(0x400100000000409100000000,0x90000000000000),
(0x408000000000438000000000,0x300000000000000),
(0x1400000800,0x100000000000),
(0x800,0x92000000),
(0x812001000000000000000000,0x400000806000000000),
(0x20402441000000000000,0x400),
(0x0,0xc000c0000000)
]
private def seg2_1 : List (Nat × Nat) := [
(0xa800,0x224000000000000),
(0x4000000000000,0x140000000000000),
(0x1a801082800,0x0),
(0x2840000000000000,0x20000002a4000000000),
(0x4403440000000000000,0x30000000),
(0x8011801180000000000000000,0x110000000000000),
(0xc1008000000000,0x30000000000),
(0x1400140000002800,0x800000),
(0x106110010000,0x2000000),
(0x413041000000000000,0x300000000000),
(0x808100000800,0x45000000),
(0x204100000000,0x3000000),
(0x281000000000000000000000,0x800000289000000000),
(0x4100000000304100000000,0x3000000000000000),
(0x800100000000a08100000000,0x20800000),
(0xa001000000000000,0x20400000000),
(0x69a00000000,0x40000002500000000a0000),
(0x4000000000344100000000,0x3000000000000400),
(0x4000000000002800,0x0),
(0x44800000000,0xc0000000),
(0x81000000800,0x10800000),
(0x69202020000000000000000,0x0),
(0x3041000000410000,0x800000),
(0x8000480000,0xc00000040000),
(0x4022422000000000000,0x20200000),
(0xa001060800000000,0x840000),
(0xa001060820000000,0x40000),
(0x208060000000000,0x100900000000000),
(0x288020000000000,0x200400000000),
(0x226160000000000000000,0x414000000002200),
(0x281000000000,0x2000002830000000000000),
(0xc000c9000000000000,0x0),
(0x8081000000000000,0x4040000),
(0x288000000000000,0x20040000),
(0x608040000000000,0x200400000000),
(0x403441000000000000,0x30000400),
(0x810000000000892000000000,0x8200000),
(0x8000000000000,0x8004000000050000),
(0x608040000000000,0x500000000),
(0x608040000000000,0x800400000000),
(0x608000000000000,0x50000),
(0x608000000000000,0x80040000),
(0x81c0810000044800000000,0x0),
(0x2840000000000000,0x40200000),
(0x2c48812001000000,0x40000000),
(0x0,0x200420040000),
(0x810089200000000000000000,0x8200000),
(0x20022412000000000000,0x4100000),
(0x8000000020000000,0x204000004040000),
(0x100000001020,0x220000000000),
(0x900,0x40100000000),
(0x1044920,0x0),
(0xa001040820000000,0x400040000),
(0x102010240000142000000000,0x404000000000000),
(0x80c1c9000000000000,0xc00001400000),
(0x608000000000000,0x10000000000000600),
(0x284000000000,0x2000000060000028200000),
(0x810000000000898000000000,0x8800000),
(0x1441000010000200,0x1000000),
(0x20012051000000000000,0x500000),
(0x2001a051000000000000,0x0),
(0x1600000010000000,0x50000),
(0x18081880000000000000000,0x8000),
(0x288000000000000,0x200400000000),
(0x122212000000000000,0x2200),
(0x140000001400,0x8800000),
(0x8121000080200600,0x0),
(0x8900000080000600,0x10000),
(0x84800000000,0x4002000000000000),
(0x409140010000000000000000,0x9000000000),
(0x812c012000000000,0x0),
(0x80000000000285800000000,0x50000000002000),
(0x1008988000000000000,0x88000008000),
(0xa800000080000000,0x40200000),
(0x200,0x14000000000),
(0x41304100000000,0x100000000000000),
(0x284120400600,0x0),
(0x1420,0x900000),
(0x890080000600,0x10000),
(0x600,0x98000000),
(0x1020,0x208000000000),
(0x281100001620,0x800000),
(0x4080668000000000000,0x0),
(0x80f68000000000000,0xd000000),
(0x4080648000000000000,0x24000000000),
(0x400000000001600,0x2100000000000000),
(0x400340030000000000000000,0x4003000000000000),
(0x422000000000000,0x48000000),
(0x3441000000000200,0x1000000),
(0x400000005200,0x800000000000),
(0x400000005000,0x208000000000),
(0x800200000000a280,0x400000000000000),
(0x81800000000a000,0x10800000),
(0x40104100002600,0x100000000000000),
(0x896850418000a680,0x4002000000000000),
(0x8000400000004600,0x4400000000000800),
(0x8900000080000000,0x10020000),
(0x8922504180008600,0x0),
(0x400000000002400,0x4008000000000000),
(0x8000400000004600,0x800),
(0x80ff8000000000000,0xa0000000000),
(0x100000000f00100000000,0xf000000000000000),
(0x61200020000000000000000,0x21000000000000000000),
(0x848000000002600,0x41000000),
(0x80f68000000000000,0xd0000000000),
(0x250030000000000000000,0x5003000000000000),
(0x420000000001420,0x100000000000000),
(0x90800000000000000000000,0x2000000000000090a00000000),
(0x100000000e09100000000,0xc000000020900000),
(0x10001600000000000000,0x80000000e0000000000),
(0x848000000000000,0x40020000),
(0x500140000000,0xa0000),
(0x520400000000000000000000,0x2000000005002020400000000),
(0x112d01200000a000,0x0),
(0x94800000000a600,0x44000000),
(0x908500140010000,0x20000),
(0x8102818000000000000,0x200800000000),
(0x890808000848000000000000,0x4020a00800000140),
(0x4000,0x800),
(0x52000000000952000000000,0x9000000000000000),
(0x410051410000000000000000,0x2000000005002004200000000),
(0x890400000000,0x200008004000009020000),
(0x1400000000003c00,0x800000),
(0x30060010048f0c100000000,0x8f006030600000000),
(0x20206920000000000000000,0x0),
(0x804000000020e00,0x10000),
(0x400c00000005e00,0x4000000000000000),
(0x80a1800100002800,0x0),
(0x900000001080000,0x6000000040000000),
(0x418140800600,0x0),
(0x400410140002e00,0x80000000000000),
(0x698000000000000,0x20000000220800000000),
(0x510400000000,0x80000000c004000000001100),
(0x400000004e00,0x0),
(0x400400005100,0x0),
(0x4190c0040000000000000000,0x30000b0060a8001100000),
(0x411440040000000000000000,0x1100000),
(0x807e8000000000000,0x4a0),
(0x3600000000000000000000,0x80000003e00000000),
(0x900000000000900,0x100200000000),
(0x80f08000000000000,0xf0000000000),
(0x1420000000002800,0x800000),
(0x400441140000000000000000,0x110000000000000),
(0xc18000000000,0x100000c190000000000000),
(0x480c48000000000000,0xc0000000000),
(0x288429000000000000,0x8400),
(0x12000000000200,0x1000000000000),
(0x89a0000081000000,0x0),
(0x80208122000000000000,0x10200000000),
(0x44000000000344000000000,0x30000000),
(0x1208128000000000000,0x8000),
(0x2440000004000000,0x40200000),
(0x60800000000000000000000,0x4000000000000060c00000000),
(0x2598300600c9000000000000,0x210808f0060ace093000a0),
(0x280028000000000000000000,0x20000000000000000028200000),
(0x598900600c9000000000000,0x210808f0060ace093000a0),
(0x2440004000000000,0x8400000000),
(0x408140000000,0x4040000),
(0x2000000000002800,0x9000000000000000),
(0xa0020000000000000000,0x10000000b002000000000000),
(0x2200620060000000000000000,0x2004000000000000),
(0x7e856469121a900,0xf0062098020e1420),
(0x4c004c000400800,0x0),
(0x168200000000,0x4000001002000002420480),
(0x808200000000,0x100000009002000000001080),
(0x44800000000,0xc000000000000000),
(0x8881000080808800,0x2000000),
(0x2800680060000000000000000,0x8004000000000000),
(0x7e856469121a900,0xf00680980a0e1420),
(0x448006000012c600000000,0x900600000a4a1080),
(0x400000004a00,0x0),
(0x8120800000000200,0x404000000000),
(0x8181808000000600,0x0),
(0x1440000000002200,0x1010000),
(0x46880080000ab00,0xc000400400000000),
(0x2000000000200,0x9000000000000000),
(0x89a081000000,0x0),
(0x81a0810000002800,0x0),
(0x81a0000081002800,0x0),
(0x8182808000000000,0x100000000),
(0x422040000000000,0x480000000000),
(0x428040000000000,0x600000000000),
(0x81000000800,0x1080000000000000),
(0x8000010000004800,0x3000040000000000),
(0x8022800000000000,0x404000000000),
(0x2000000000142000000000,0x80000001c00000000000000),
(0x244804405000,0x0),
(0x330012000000200,0x400000),
(0xc1808080810200,0x40000000000),
(0xa800000000000800,0x1000),
(0x910000008000900,0x4000000),
(0x2c41000020400000,0x0),
(0x66804080000,0x0),
(0x429042000000000000000000,0x9000000000),
(0x8081000080000900,0x4000000),
(0x0,0x800004008f007000e8000),
(0xa001000000000000,0x8000000000000a000),
(0x144000000000,0x1000000050000014100000),
(0x400040000000000,0x2004800400000000),
(0x420040800000000,0x4000480000000000),
(0x20102811000000000000,0x20000000000000000),
(0x40800000000064800000000,0x240000000000000),
(0x2000ac13000000000000,0x801004100000),
(0x51140000304100000000,0x40000004040000034040400),
(0x80400000800,0x201000000000000),
(0x420040800000000,0x1000480000000000),
(0x401100010000000000000000,0x80000000c01000000000),
(0x100000000102100000000,0x200000003020000000000000),
(0x21802080288000000000000,0x9000000000),
(0xc180000000000000,0x100000c19000000000),
(0x80808182000000000000,0x10200000000),
(0xa000a0000000000000000000,0x4000000002004800400000000),
(0xb01480108182000000000000,0x3014818610802080),
(0x20000000000060800000000,0x800000000000000000008400),
(0x4a00,0x0),
(0x200000002000,0x14000000000),
(0x448000000000000,0xc0000000),
(0x2010000000002800,0x4000000000000000),
(0x20000000000421000000000,0x80000000c010000000000000),
(0x21000000000421200000000,0x4002000000000000),
(0x448000000000000,0xc0000000000000000000),
(0x20000000000120,0x2200000000000000),
(0x8020000000000100,0x40000000000240),
(0x288000000002000,0x1400000),
(0x1620140000000000,0x80000000000),
(0x208126000000000000,0x10280040000),
(0x20806880000000000000000,0x480),
(0xc9000000000000,0x20000000e000000000),
(0x240220000000,0x48000000),
(0x2840000000000800,0x220),
(0x144110400000,0x1000000),
(0xd9098070000000000000000,0x10008f0060ac201100000),
(0x400140100002900,0x8200000001000000),
(0x54410000e900,0xc000000000000000),
(0x608564400004800,0x80000000),
(0xfe8d6469000a900,0xf006201800001200),
(0x218000000000800,0x90000000),
(0x1240124010000000,0x80000000),
(0xc40000004900,0x4000000800000200),
(0x28c146180100c920,0x0),
(0x144542080000a900,0xa200000000000200),
(0x1008900,0x12020000),
(0x346142080000e900,0xc200004000000200),
(0x144156881000a800,0x1000000),
(0x1041000000000000,0x1020000),
(0xa021000080010000,0x20200000000000000000),
(0x8080948000000000000,0x14000000000),
(0xac09460880015800,0x20000001000000),
(0x448040800005000,0x80000000),
(0xa051000000000000,0x40000000520040000),
(0x10001240000000000000000,0x20000000224000000000000),
(0x1240000521200000000,0x200004326000010100000),
(0x3441000000000000,0x1000000014030000400),
(0x4100010c0818000000000000,0x600084000000000000),
(0x8122808000002900,0x3200000000000000),
(0x61802080000,0x1000000),
(0x0,0x820),
(0x4200,0x0),
(0x0,0x48000000000000000800),
(0x0,0x480000000000000000000800),
(0x0,0x8010100),
(0x1020,0x2080000000000000),
(0x1020,0x20800000),
(0x5000,0x800800000000),
(0x900,0x2010000),
(0x5000,0x80080000),
(0xa00000000000a800,0x0),
(0x500400000000,0x8008000000000000),
(0x6080000,0x8004000000000000),
(0x8120,0x50000000000000),
(0x8120,0x24000000000),
(0x1420,0x90000000000000),
(0x1420,0x88000000000),
(0x818000000000,0x10100000),
(0x8180000000000000,0x10100000),
(0x8180000000000000,0x4100000),
(0x2600,0x100010000000000),
(0xa001000000000000,0x2040000),
(0x2041000000000000,0x3000000),
(0x8000000000000000,0x204000002040000),
(0x1044120,0x0),
(0x0,0x8004000000050000),
(0x2840,0x220000000000000),
(0x0,0x8004000080040000),
(0x20200000680,0x0),
(0x400000900,0x440000000000),
(0x848000000000000,0x400200000000),
(0x120,0x2200000000000000),
(0xa00100000000,0x204000000000000),
(0x8020000000000000,0x40000000000240),
(0x602000000000000,0x1010000),
(0x2840000000000000,0x220),
(0x2880000,0x2004000000000000),
(0x28800000000,0x20040000),
(0xa001000000000000,0xc00000000),
(0x8120000000000000,0x500000),
(0x8000000000000000,0x2040000000c0000),
(0x142000002800,0x800000),
(0x8120000000000200,0x40400000),
(0x188000000000000,0x300000000000),
(0x500100000000,0xa0000),
(0x10412600,0x100000000000000),
(0x122212000000000000,0x200),
(0xa003000000005000,0x80000),
(0xa900,0x1204000000000000),
(0x104100002600,0x100000000000000),
(0xc0000000480000,0xc000000000040000),
(0x104100000000,0x102000000000000),
(0x848000000002600,0x410000000000),
(0x420000004080000,0xc000000040000000),
(0x20002a0060000000000000000,0xa004000000000000),
(0x8028000800002600,0x2000480000000000),
(0x1200000200,0x0),
(0x1400004000,0x0),
(0x12000000000200,0x0),
(0x14000000004000,0x0),
(0x120200,0x0),
(0x144000,0x0),
(0x410400004000,0x0),
(0x41044000,0x0),
(0x418000004080,0x0),
(0x4100410000004000,0x0),
(0x410041004000,0x0),
(0x41804080,0x0),
(0x900000000000000,0x50800),
(0x0,0x8040),
(0x0,0x60),
(0x926000000000000,0x100000000),
(0x5000000000000800,0x0),
(0x4000000000006000,0x0),
(0x10400000000412400000000,0x20),
(0xc081000000000900,0x4000000),
(0x4120400000,0xc02000000000),
(0x412400000000,0x40000000000000005040020),
(0xa00,0x2000),
(0x200,0x8400),
(0x0,0x480000000000020),
(0x420042000000000,0x8800000),
(0x401000000000421100000000,0x200),
(0x1440000000000000,0x1100000),
(0x820,0x4900000000),
(0x608000800000900,0x100000000),
(0x4900000001004900,0x4000000),
(0x120,0x220000000000),
(0x2840428081008920,0x0),
(0x3c41429080008920,0x0),
(0x400400004000,0x4000000000),
(0x60e000000000900,0x10000),
(0x800000004900,0x8000000000000200),
(0x40000000002840,0x4020000000000000),
(0x8000802200000000,0x4040000000000000),
(0x45160,0x0),
(0x0,0x404000000040),
(0x8123000080200000,0x0),
(0x428000002840,0x200000),
(0x408040800005000,0x80000000),
(0x8062404080207040,0x400000),
(0xa022060000005920,0x8200400000000),
(0x8120800000000000,0x24000000000),
(0xa000000000002800,0x220000000000000),
(0x8022000000000000,0x40),
(0x60800005160,0x80000000),
(0xa242028800007840,0x808000000600000),
(0xa031000000000000,0x4000000000024308400),
(0x2602040200000000,0x400000000),
(0x800000000000900,0x2200000000000000),
(0x448000000080000,0x80100000),
(0x2800a840000000000000,0x80400000),
(0x422000001044900,0x0),
(0x41040,0x1100000),
(0x422000000045940,0x0),
(0xa00100010000000000000000,0x8000000000000a000),
(0xa05120010000000000000000,0x0),
(0x504010005040,0x20000),
(0x800000000000900,0x40000090020000),
(0xa081000080010000,0x40000),
(0x2c8000000880000,0x80000000),
(0x8000800000005900,0x4000000000000200),
(0x400000800000900,0x2004000100000000),
(0x688a00100000000,0x40000),
(0xa8010000a0000000,0x20000),
(0x8802800000008800,0x100000000),
(0x908000000080000,0x30000),
(0x400120010000502100000000,0x1003030010000000000),
(0x4100000000004000,0x420000),
(0x8900800000000000,0x300000000),
(0x20000008b88060a04081020,0x140208810280a080),
(0x240024000000000000000000,0x4000000002404000000000000),
(0x8081c9000000000000,0x1408000),
(0x40000003400340000000000000000,0x30000000000000),
(0x20200000000061200000000,0x410000000000000),
(0x388204100880000,0x0),
(0x8081c9000000000000,0x14000008000),
(0x200120010000000000000000,0x40000000000002004000500000000),
(0x40000082408240000000000000000,0x820000000000000),
(0x20000004102560200004000,0x1400004000020000),
(0x20800000000061800000000,0x410000000000000),
(0x8000800000005900,0x200),
(0x428140800900,0x0),
(0x8428000000002800,0xc0000200)
]
private def seg2_2 : List (Nat × Nat) := [
(0x802980000000e900,0x6000000080000200),
(0x42880000000e900,0x4000008000000200),
(0x62884000000e900,0x4000000000000200),
(0x878850014000e900,0x4000000000000000),
(0x86a880814000e900,0x6001000800000000)
]
private def seg2 : List (Nat × Nat) := seg2_0 ++ seg2_1 ++ seg2_2
private def chunks_g0_0 : List Nat := [
0x86f8ee1a35e897172bf89f47f72e6790a7600028453a6bf59dc18004d0015b1cb0ace165255080c022e25dd9c39801d9007760278495d0bab8d1e0383a189a0005986c89a2bfc3473a1542cd0849574c4f3f6c7c006e85f7c68f020ede04d00004fdd10aa16ee539d86f8ee1a0441462962588a99e8fee590a4d000257583b80755344458c8839a01cf445077139fa603409c3c0bad45a2c210a20b62885000640cf6e00323aa89e0e9cf3f540b13b0270f5a8b4584214416c513599a3d5342823309a00005e95ce4b13b02679700eaa2783a7e907d02a0ce1c1958995c00050a486bf6183324f11512ee8dd10001542ddcac77728004b0ace16525508bb218045c4b76400403e00760279fb63a84ad0a47dd0b300031ee6e6c6d9279b45bd623c4fe7185910738672a15878158300639ce89d988510c000b8c8600028567549ae2418031b315b918de93e21d6ff1e0a41660000a56af6603a45b3c19d03ad98,
0x6b80002a85b73ae8f1db5185cd73383bca14d44004ec4b4d721e1e85ee2160a61e47e116575023ad4e1ae0000941d25741d9d894ee0dbf3b73b00035c878bde76668455116760006a2228525bec9c00442be1c38e81e83d8088d5a5867004009012b40b8439111d3a41f33e2ae436a2000350741148d1e845175638e791a235f6ccb416e5854e8002f778d90a3348f01e7ce580000aad47385cb95c129a8800b179ce843bca13428f9c6091e7c57bc318792b8004ae4b50f1a88453d02151fb510001283a3514a7706df9db95c001ae41e8787a313884ce990a333510012c2b3b830b3107221f000201daa6003e00002e4051369230145e4d0002fda486ab90d094bcca620842e4e3ca7c0003514d13cf1480511c265b1c4b1177a284436c34181c1a4fc6cec31c5fa73ee840385e8167c256cf811c0021142479f02c005f9c3d051d800012028602a688834230d060b0ce0db1b647609a0000550b77282239d,
0x13892830092c387eeec23348c1a0395f1bb411920268684d449f5dd2b69a53395b0016f09f13f5084f8000050160b0170771062204488b1f06a8d93616c6d95c8a5072b7e72d511bf182631872685412ef1984cc99c9f2670000a0882265344648c800bb885ade13e4d29a4001b2bb685800072461412a0dd72b65d5db11942d6f09f13f50856c0049dc46d4400083460cf82120fbae56ea092676ca74ba91942d336de13e4d00007c9aa6e4aa50b000424922df216b4b7db2c01fa1d8181cb170bc1a1e05e005165cf12e5ae5758f824a104901710450a2ba919d282a369b19d763607c00004f2de9026f8823e0001341f06c8d504fb51490d55ae24f88222852600c9c00442e1cc8790b38442ca323d0f35e22c458001e749910a67b8971eef1e0c5b0560c107b1701ef260a3ec806458b31f341011483925b70564ba97a51e38e78ba37d06d1b92ac22c00097b706eaab0da4017460003306a0d692b011db,
0x13c3013e8b4cfa4795b780ba817425c865391613e000d78adaea7800a81705283ec8703621c86860e94031da3b8b31817f867cd02958fa41c7a9085a04d4a614e57e53800466a708600c81abc0100e915b000ecb29c5c67c4f9e060805cbc59082327c0023321803206978de00804f800212cb0d7b21c352320008b0056c77a3221190e10144109b49165adfda874f901d0059a11107000a0978902fc60962f196d1e060bcd46cbe08bc0b899f0450a28cda15282a36a9b8376b4c9708b000acee0c2cc41c0056d3389b13c928301e85f6d46121f0b412b58bda34d024b0e01705d450e7a464d213f1cd31428f4519872be2466ed5dd27c8588c800c3d3eefb1fb03ed44001cf5cb4a934800106261e33dd03a079e88525d49a0002485daeaa0f420b7c214f124a0c0bec1c1f07810931a5149793ed0a5042ea5bd4db6a51299c003676daa31471753e000003e00b4b9025e4fbbed2b58bd0eb47818f809a,
0xc952f2d2cfa9f77d901a12c0d9601c93e4a802c5000829a1942f252010000480a06c2f025682ec4611428df4c108cd752ff0d1155005a6a518ccd05aa2a2534000961455b1750413a6b96a08457848ccf8008010000a68624b4ba82089614588f120453e0021e101d79a02c000080160c11e64c9f36ac750ec2bd68ee1b726bb0e8d88de58a0200019f340dc1321f0000f001762308a14519c5f12c5340004f0c0f031182e27c001aa3ad00ed92f415bca64643845eb2a8f4edba00b310a5e057a1c5383cbc5882e9c9f45a3e135a288658b71a59f45d5c53e1709ee851691f40f19b09d0a691900143ac9a1c91f175714f8c64b8d900510ca7bad23fc3e00002a50ea2a538001e567992d092180f2069d945c4564f8005670b310a5e1190f3105d3e4d27c7c22d14e0cb17daf59391ebaa33218cac4640009bc7c56c0014e86390d15c8f2b6f011602e29c001af59391e56ca70515d45380033cafb90f229f0,
0x9a8420002764ee544a680003a105e1624b579307610d2344a27c95e2c35d47516eb86dca1d5ac4e835c5a8005fa548f819933e68171b706ecde014200784534d71404fc54455cf9a4249a6a0b5156000841572c335055aae156001402812a28000001d082548cc99f340f0b105abc984a27c96121ab04f800029c9cd3c9432a4000d72764ee544a700027c67db825e4c0500a680027c9e8a8a774f26b89f0001f0dc8498de4c24f8005c31266b93b2772a236c002734f236c498003f765ef002840002c5033e08a14519b42a50544a957635ea10058004b41459f0934679327c9602aea90760ed51c02c005670b20204d89e01601cf413e0f3105d364d1310d22f8510a4d04a6c42a2987b1a008000f193481ec68f00a6800c204fa21514c3d7dc1820327c0017dbc6cba0400e81ebce855753900ca24afb4637ba1c89f00076390325079978539202540c1960493dd08c8cc05800752eaa24646c9290308640,
0xa037d30f0b500016437d57980e845580010402d26b5584b2e45580dc4d89cf40835fe034000600e09169d897b712d455800608cf22e5c044e8bef500d00016437cc0a4a1a9d0e2773e02c0011610023c8c8056c77a00407001626c4f254c714c43680d8821e70e09276201ec1c24c3d09990c4564002000610b4311500df6bef4500680074eea5d5595c921e7203a0c20166d2df6c952f28ae464809527d203c0c84a80c9e0161942f25212c289a080d140bf4229f0156436eb5753043ba7c95e16a681b837633267d0025e576344058005216a4558001561146980d33267cd03706ec8012f1405c6075e15abc984367c961250b040680029c534d800d784075719404e83ec9b1512113e7079262d6b180680001a0b81c5abc9846a7c95e2c388086ac41ae9e89b2c001a000f85212bc586d490d2342d4cc99f340dc1bb2004bcaec688d30002d4a69b05c65013a2c426c34d5d8b50005acb73ff3e00008415e,
0xd48d08c800102324844fc48a934303559734951a0eec3d0502311671f0772c9080008557dd87b46040fa9160001be1bcc046e420000550b61730d06046e1121b8c9c4ee49aa8d38c1192e72ed1920018e0d31a60019e0c9c8634e30322bd2844648006400eec38d30012e4648d30419646480042b61c08a281a6001da81a036e3c64800bd0034028d3c922ad26ba775590280d02a6392a5e0ee425041a08290d01caf8bd279a25c23053acf2d57fd74a5213ecd9eb064c590715e22c3b5b796b23659a791235265008c17721068a8b13919203400274586671582bd192324002925284608b000a00460bba9eaeadbc8400010402d268d3a4a1a03933b5fe20e0f626c819287733cae94a73291b2ee4614f3676dea24698000c01c298a4512e7865a8b509f89b2064a979408772123ed53c14bc01a600006e4915693612cb91dd87869c5cca4d09c7031434074068008852f10a8ee00187a3165272125869800,
0x67db848a874978688d71b0a107ad266d3688b5800bf387b203b01302131302a05c0bf0838b721069efd788360bc000790f493c84000aaf7e70f640761898179e872026211bdf5f73804c0000b21be1bcc0c702aeb3e1ac4c951cfbb00bd7ba05e2d95b3e00680010c224455a7cb70dab3e1a0c093dd839f80a2af1350283702f1680b0000205342a8580344d89fb3d7a2e30b50163270f610a297dc1720301000037c37c708e05a80001b67af40b500a02f248ab1939000680010402c64d14c3c0bdc5b90a1802c004fa1dc324001ea76825f131e51562d4416104077db0f5f3c10e345a80011f93806b636c87a04b8a5211924b5cfc192935aacb948a1811a0eec3c6660a0467c0e3c085cd8ccc6c068003b6e802b99900016437cc0232e80b58000aa16c2e0c9c34181d01192468f82264329b181915e9422324003116417a4a68006ab2e724a34088f808b6576440901dbba2460010aafb0200400004c,
0xbe6034423c20c400103a0e0640bc0002d07cf34068000b21be605b7c702af0d62611ce7f1605eb3692605dee0160000580d2100be214bcbed3ea7d8c912c28a569a0c0d4c50194e1502692787f48001cf440b5f6109a23cf05cf1829d970ca17a4c9f039e7500edab1d8584f7d191d4115509572dc549b819f4fc3d68580700001e98da525214da0bdd0841783149979e0b8f86372c36ac761d327ca847516e2281e4229573fb4646d99f6e09f87ad0b00e0016fae30504f80007912226e2e16b3ea6a0d713e2bc9d07a95158ab185496a50e1e4003447bf4c41c8420bc18a4cb4179b67c170463e16ac761295beb74af2a12d45b8fa9a835d47cd8a7e6e6978948008755d9b99f5001442908ec228a54f80000c01c1ef9a00014c52a0600e0f7ca700042507a988070736950834405c1c2d7028682f771b85e0c420d2a4993a6921200a0c996ac765d65c73e4751615425b9448a815255cb594eb863e6878a8,
0xcd83a07c13529836c9f0682e07f27f91257856735348cc8695530db0007f88c1425785673534837ed3ce4b3527c002015002ea4a400669216488394b40525e27fd2e2247f8745c42524fb33e6d26431d3d9a5596488000f81f24d55e9a62119989f00025399f36b764b831cd2acb2520007c1354b8af4d31290019b07c0f926a36c843483126fcc22d9244001b8372cda46c0018d32471d6d908000d9f2a0ec0009724113234a9a86d800424f481486877c2a00061ec817cf1338b83684c1489a0007a2988988852f2810ee0f366f309f6ad82682f49905e0f97ab41a5211829b086880cd090919e446f328ea28c5dd4f367cc0dc1b93734f41e400531b6e82737008134245258680e5984fb04605e0b4f589a0012d6ba6080347acfb04513400030070a62c21a204f3ed7140ca3068353c340914074a5090292e67ade915924598c7c0f96e5951500ea558688caa660f200122d31340178313b0b363bb3082f,
0x592e045ce6638ed3dbc95669237c0021248e1148c4eeaef5d4769402bc6092f13934d3f864274338aec6f0006896871103308b0899dcee12251ad826434c6dc9c8c7b6c3b0540ea2d56c5b4aa61b60006b8df4e83b0ce0a81d442cb52c3173998ab1c7692de5a78c7000a714faa017a2a0003706e4dcd3d09a0014c70d11bb36072214bca05984773e003c14e7a89a67c114289eb41d3b89e145cdadd92e01e0000681503a6ca7ad01a0541cf180f03408b040489d09ff45c8591f2f03a04d0f87ce3e4a20722105c05419c2669e4dbacb1340015ee6b36e2a0005b6cda4cdbb108690610c49bf5b2268000f81f2f9c6f1084e64cda41843126fd6c872000d13116613ec11428c829dc5180f000b377e70f02a03800030070a62c21a24b123613df066103207901de9135108770a81224897b81c2523a8b18db0e4ef814d2e3fd3fee21781d044b36e6726431d3d9a5596064000f826aaf4d31b74f8448002e9,
0x71a0440c8006ca01c058006cc01c04000aaf789afc306ae2380462a6c78a402de88ac01e1542cc5802c0c8c9c3d7e7206261302130802a4077dcff9a0bdc01c0006fc598e0558b5c4d06ecdc0b0320004308a14b8b0f300b49b4c431079108066cd81ccc310a5e0ee7c00783285e932269cf82f06602c005a1cc236c29bc60662450924708b3bad91a2280978dc1394e86707d8ec0e43a885918aef5d4c115e5663215d833000a82d98ed0e4000392f667c0cc22db24253b8a35b018f6d8760a81d442c8925e1a2a10ce2bb3056d4198001ae97acd13934c31c63800a2e3a07510b2405a86f0d808a1cadb0df6ecf94a21ac4e61c8000ec2104494219c6906fd9b34f39a37c000f80e435df38720013bad81441bf6d8760f9224978d08d850867160982b6a3600013934ca99613692240007c8d11b06ad3c933272aecc15b4652705950f9000979399391f20000c08811825c6b8df4bd6687613934d7cd3a19c,
0xc4e02005c4e99e56f050791335fc3c0780009472384a5c71d704227c3b8343c80089f5cf178780f42083cb6086e23903c668e6e36849f30f0002cf8170847cc470003b2ba6afe2f0101bb23d9c448bc1c6d5383140a851f308811e19c378f6baeb24b71e418a5c0728df4ccba12653c1e40010500edba9b9974e0679572af1601c80019d3709c0310000160a80c8a36bcd8af0d1261a0cc0030c01002db036289c9484da532b789e1482a00002005c5c9100644cb45039449cd84403cd89a031013e0c021e1d75421306d54cbe06400008016d522709f600078005e1c4e02005c4e2b68d52884a0380030d80b1042140cd120396e9b130d0320004fd1201002c0e3623b0d01cd8440cc1aaa9a36922f8a9702e44f21f06c903e70601431e038001d7e2f01022a271d84a4cec52b60c150a639a1363b67c0b81c00178713808016ebdda09f89d33c4560a0331d639d9c0941b9039d96c0bd4f681703200109a24,
0x150b08b4d002d42d4001a13546b4542c75845a6800b4156001b3b6c00edb945ac82d22a0005e1c4e02005c4e2b6948420006c6d922e4880380cc04b626811e2430821091faa99f38d75500e000c5e0200f09914312ec808489d33ebf88b13ee58222fe676d8214c7311cc74198006c6d92f0de2c4e0704c8a1b2021225c4e99f5fcad88bc142460e8336c10de4060dc3a7ce831fa0a8239cd9e040f7a639b3ca8a1b979b676d8db97854667cdccb115c25c4b2ac0f21e04ee0bd6933a261c390fb915f00e00021c01ebd5c85935ec881135983a059d595a86fda79ce6a03f96a8980018be5ed9c426bc20c03300002c1503303228daf362bc34498681900002005c5c9101e28939b088065b13406b67603306a61a27dd4882aa61e448de7a454b63aa29032001122278ea2440055001002f0ec879207ce0c02863c1e400512c5e0200f01913228625d9010913a6787a3b0e6c223605bf0a63988e63a064005e1,
0x6c90de2087210428528e470e8d16269f3cd17a706a190e4001b1b64b1624706c1d3e70cef4af3ad4865b3b6c6dcfa4fd054736572a5072000d01add66c5e0203c4bd4a226450c4bb201e848c1db38bb9784183e61102384c86ee68fd47bac90cdf5d6596e3c8314b855f6f4395346334147baae0c4001b1b640382d4638096c5785a05438f1218410854a61983725213e24986854a73434fc81304ac4a43c6b5c0075a922105007000008017146270c7000258513636c8d7a2e61b0121fc41362bc2d024347eaa67ce35d5416a001b1b64bc4070420b5012d89a05438f12184108590094c3306e4a427e14b0d0a94e60450d3f204c10825a02cf5894875c11ac9b21303a0a01920d9c8bccf62211571c93e8ce37669c542c22d3400b501c000d8db258b03c24050ce84a713837252c6a2784fc296c1201a05baa72c342a50d810828fc81304a84d7031290e4da1c828c3a8a00eb413d939055c724fa6ecd38ce,
0xc5e0203c44e0549204d89f81f095fb44c2b692b13e38c82d81a0445c19002625390540004789001002daa07800094b178080542106389b13c27e7401e12094c375ba8531b1b034061aeb42c4080f100267c740982460e9fa0267cc15000a73434fc81304a4d909c7a3426b5030280658743104c894d05ed08b33c50d14133a0a3ddb8872a6a4994f1695861e0003676d801db72ae0e4000f61f3aa001d14469901206720ab0c40000400b8b92200e362bc2d0019a48136279cb24a0dd1b12704caa6148ec0098fc7ce43c8d0380003306a0d602d86d2513eea419800c5e0222724813f5fdaa01c00002005c218da0640e033108189b1340a86025adc008f12184147eaa67ce35d540320031780803c31c480a19d094e27252c6a27e14b60800c366785412307706c333f4188003636c82d62e488066025b15e1680d6e3c4861051faa99f38d7550198006c6d9019e2789d33cade0a0e52f6c957f0c40cc00360,
0x16a001c939f01002c220b50c4d8804afe68027a3f5533e7552358780018bc0460a99e2440e0620002084d8a1010ea819800bc389c0400b0f0e802606a2b7147052528b933c0e2278eb71c15000c1a02005c1d3f50cc0e00001002c0c81c054d8af0b40a860cdcb2481362784fb0d75a1603a24ac711b0f20620a41ce3a539a1b310109f9032000ec626016026040620ef1d0235538fc7ce35d540c400006364a7355e869f9026084129368f46b503345414e14310923522ac2307a9288350a2468e66a8641692d436db72ce0c4000f9d5003a8851302815600109828064bccd506208c1e906a4e286344d08c21569c831000184329bad57506658390db1ceb206c0c2000a754f1261b60005995daae39d688d71deca0aa3311b0000e21c566035c00246192320688002866a8d68c86e0dd43929a1de499680c80005a4b55001920013c8f76e21c963926534a78b48c80005f25507a0007cea806203a88431000,
0xc3a0746f80001002c63c7e3da7ce860d100002005c8f4531ac0e8c70000200581c90e21000008016065afb6186f138422480f10a4ade270320000400b8431b70508418e9484da531080000400b18f172678d1c4f8e00f44bc239733460d83a7cc4c208848e046380001630af495b1bc070688a14511051a8d1000150615e913081d040d11428d414441cd03206f0006782618d0281908a220c5246a3440000e022e04640003da7cc05c661840000981502ee384c0000dd73c0400b18f0a4009de109170adb3e612286478998975fee4dc04498357741d038150f9b9b02ad018d65ca8cdc1b960310b461c638171b515b712c6e6588ae12e6d9560790f027705eb499d9a2261c390fad1720bdcf61080012424a1361e00005b0b80200582a06694e2e4880f01a835a5413e28c5ab62680e68223a910b54c6102a0001e44883d63c8a63a8c2000e700400b0bd33ec1c223f42d4224376c0e685a8003e68da84dad,
0x6808a22080fc22f85ec082142d511ebd90e8e99e34f236068ae10e4a7520895a6b1d40000400b03229853b451d41983506b89cd85b139bbc20ceffa4b8421130902689b2383c9f38308a40c80004c0c405c8fc3a07514826000020058ea03cd85b15e1066c01cb09f620eb82c074bff8e07684ccc41f44ba4b8b89183d0f90e63ec7f105631310fe8341d4000100273f2414004759168507f00001002e60d3d1f6000ec008016026044941dcc623cc27c1c0ac1d9fa04ab789c3cca0a6cdb88f78f46b4d90721f0a694f1691f200077de35a23e00002004e7e8770001d814839c74474221f082004afdd6f54f6315881a0ed000760420091a21dc418971bec4a0c2260568847600001002c0f30fc4e130f509f46a1f61636048f2f40f00001002e10c6d1d007987e270987a84fa350fb0b1b025197a3a8003616c57840400b066761803950121104fb100a82106887d12f1706fb1283089815a211d000018a21,
0x542985aa4b06778713ba00320002d85c0162d5b0b62bc20cd212557341103d88813e213092360bc2469900918f23914a220682d40039c740f6a0a80b0bc1ef1383346d39c223a26c0e685a80005492819de1c4ee80150000b61700582a6c2e83138334a7171af0b50540000400b1d42985390803cd7db0c366a827e1bc2c3d11711a01e0000200581e6c5785c90334961321d85273e0270908462908a3f0c73e607800415c5e0200f4363d427c8584c496e831383303c00317e0a1f242c3e8a546842c00247c5e020f4360c312f692e492160002d85c01002c8435f6c27a84fc2c86e7a22e2342100000400b210d8af0b9273e11004884c2431e3f48e4527ce1390800105717808c147a84f8f9088131c93a0c4e420000841da1f452a341f200113e2f0107a1b048f91c3b40000b0f016c2e02a6bed861bc51c14210750334a78e22e254cd18007500000201403808740e862895b4a52022e22791e30af4898,
0x67cc244ccceb808920ea0f3f42d58d43900c002cf8423f52df170f199a2d40001c18489e5d09d0014af178088a20182263573389db015b4a51711e88281933d9f09183b8459f9fa872c6b174cd9a58aca600600162f178081083aa28c8a16b1712925a13c27c3e2242b71d6dd6276a8e49cf39f6c0d02404e17c3089ed408026095052066240a30e93603a7b1fa8c926e01a3927e2629f4da9a721042c704eda003988bac400c0000300c0300680e828064274a01a1354d8003a841ee4c6699ad452ef44b90875a42c6cca89db400731061cf399a3b7a38cd400300021042cae95f53c42c002b32f351d6290b000570b3ab321000317c510c426c50a511d40002385401002e28db816b33c1535f85b89d9f0c29740a80002a10a27928a52b200a80000801717279a524b429186b602b789ceb8b50018bc0401e4a227cf502a000287178088a224667c1d3e683ef4b6061511e5162703c0000c8590de0783506b,
0x88bf98509e13e76223854012eb4f24801083462e02aa570b60053981007a869f9026095a2ae06251ac9b57e5083f07b81d44c0a2518ab124834989ec1923793e9bb1ac2a1618ef5163988bac400c000ae36c00e2a145b6e1702f4751bd37cd40e334b390ccc5400064ac98e00ea0012a05ab4716a000a01a19502d5a395c2beb0c6f00031c63cc82dc16a000618ce35497c0f00001002e28e0a00c0a80f4cf0be111cb39bc4e56d2944a7428f441085604cf1b03d83ca7a267099b803785a80600089db1b641dd7306f00067ed8db24738eb62c178910767e1795e93e92de690f24e1616c10b5000020058848a289e6789dc4f2eae39f384417c0000b8b894d2d0a00540002385401002e2885f4a51726781e6be0ab13b008978073441d41e7cef481e00026c4fa540be0012962f0111466782ac4ec000f085b200780000b1bc769b002a0000200582a8a2019afc2dc4e56d2945c99e2742244a0be8f441085,
0x168691590bea004788c2b42200005c0be56a2f8001692db4005a2a2168000ec0080160264a20f1e215cfc81304a8190a0321e4002c88300768523c8c81e2002ab8ab0a41cd274741074e686d62afc0b01ed91c3ac62349f919024e1fcf72907b13d37027497c78bf93522ac001aa36424c9d27d12600045d5717af1de5c3f2909e89793a6e0dd52f9a11b2369418f31922a559965300a648e8de310d38c89936663c4003256507086f0002ba582560a95562a4002b05665946b0002d25b6562ab6d6324001aa3646d53e8bd000762ab80b0132005407c8b9204d51ad4f54e6868ab0af0209b1f915600141008016522620ab00002068e0dc3b26c5400001002cf2bf6c9022f13e41afee5a1684f6bed81a030d88a078233da49c1f02bd399880780039903c1cc29562084d040f0003bf5980f07cb3c22e40539a1b206b10573550213d3e126c0780024c0c415c0f00000e02005c218da019b0b62bc2d0019b96,
0x1002d0a2208f22207749c17c001b25401d815e4048135ac1cd4a786e29885580082a020059ea13ec031381e6be7a04bc5cc9c935ac442b9ac6d9103b7180d80f00001002e10c6d1d1055879ea13f829806271562f9afc2c3d025f272350898fd9e03b0797350783c0002f8223e46c18fd9e64e076cfc5f00046b8bc7c854858d80ed0be0010540400b03cc3dafc2c8db938f423508811c4be3f09b737050eecb22ac0052b4a229052c8a67e0ee6eaf06360d80f00000e0200580649093c3c09b13c27c0f3616c5785a0396a570b63630d75a7905584649d1703e539a1a3c839cc40420b01ee1d9976458c4873f2320498f187f3ddde9484f4dc1bb92f27444004b750e444c493c73529f47999a230a69b5cea1f02f8030002d25b555abe2b046000626168c1c45bc72249f4d22b217ca714e91e2260001583b078160400851a436959dff2ca6010229923a378c434e322cccc9912000e2e3080b2829f5e7092,
0x811385f0c00ac404c559f38e47b09b0289209f80ebf526e4fc988ba1c03c47a27b4ba30c3100016a3a0ae15f5863c4000071749ec858e81e82e8000c319c01d2e8baa003d0bb8e8210a785d0002ba5d55aab75742e85d000222452420e8000684d51ad4f62ac0000b109144ada528b827513c8f0780000400b00c29853b4507807a7a0e88b62aef083372c92c2901e000020058e86c2d8af0833496e58ec00983811b090268fc7cc7400082b10a21808016c3f051ea85e27d806271d0d7cf445cc9cc6c1b3221d0000740467c8d831fb3cc9c0ed9f8e80018beb007d858d80130ed041861fc1f3bca3a00000801607a2d8ab6c2d8af0833600e5a3609f0a4c4039a4e0fa25e2e0fb1fc3a044307013312f3d2e79c078000be5ce094183c71d00001203b4402f80042a01002e12deb498934520ab0000200581e6c2d8af0d2b066c01cb42d8d827cec009620eb855846cc41f62e49517cb9c21a0f03c0001203b,
0xb60011231562e0202db60844262121ec0b6000ec39500e02c27b0d0af201cf4810b60002a85b0b801c0400b078d85b15e16800cdc904473ebf98509e13e21004c479007905445c05418295c0073d4e6040628d753c0ea263f204c9b57e3d817c493d63362e9420f7335555b58efa3859d458e62f2b141e000624020098173f489a11062000031b239d8d6076a79f944c04c10936a0222d9ebd61571c2391ec4fc4c65193f0bf6ed3d8f4aac3bd458cd1981882f8001cc574baab556eb3c5c8cd0004448a1155442e8000e8210b09618ef5163985dac40c4000618cd19c01d2e8f41d195484179514398ae9759cc6146f05f00002f0506210a2792945c47a1101e6275fcd802f84f73c0f00006205417c5d0447241880062701002c2f84474312a2895b4a533d1e882604cf1d89e56c07a2675c044e3b8850ba0001831d808016e45ce44a8a213c4203cc4ee7c19b9e6bed8240340448bf84fbb4844c2831447,
0xb0e16c0000701002c1e24849e1e0300701362784f85b6c2d8af0b40a56e4d86bad3c805c2907348c24855a4e8b81f02f8210580f69ce1d77b53d8c4871913dcf6032996b75c58091509d1b837725edd4390b12ea39c7411c1cc51479a7b1a83e16898054a35d941bd65e05c000e868e60cc31885b03a00018c31e6456d0e80006d6dd8b2000a714e91e162000588b2a00188001d801002c048177c8919270921571ea4a0a80aee783150ca9f2400b80067b884a44db87e6c9bba78150000fd35326c1880000b1501f22e5390c4c480b8cd3fb4311320f06405c0000e0103224d8cd00002005c6b90e074fea260500c9de862000020059e5768fdb2408bc4e2aebf85b83f15d2607c0bf115a04646c18ea212ddbaae082d80001002e234c4bee17c000080173a02dc4a0be15d8ac4690e2f8313936bf102fbe390b6000228080169303e4c4ba81880000b61ce502305f0000200585bc1b07643c337947cd07816,
0x20058d18fd076439f31a20012380b0fa25d2345c7c88d06b80082a02005e0a3d427c2e24b0f02743e8978b82905435f6c0f906a00046e92c0404622d736e70a800091c041e86bed823b09d0001e03e8a54681e0000080167a1afccf1db8370ec59c108203c0000c01704b8a448a170002470107a295b5f0b80002a85c01002c3c05b82b828f509f05e2084e8447a01ec453d36be8f8f445c2460bc003616c57840400b724e7c0484410984a3f0c73de7ce1105b0010540400b033828f509f13a111c9627678ec43d85b83b21c17d013f40bc000081f2d7e161e84682944e8000c002005b9108813c4207813627cf53ae6c2d8af0b9f0123b0688977acf88442fc5e80a4113b90f00000400b0f0208198a80f6222f0e2775d82b0289d0f0002715271500011a00801761e2e4dd13a2740000b0f0d86f0b3b7ae1ec442348b82441a2268ea8a43c00082a02005e0a3d48902dbafa4e25c3c0000f71600403b,
0xf2002470080a61e20c31e4530883c8790007bcf98088441e00003e01614e47c9f0308a40c0001477980400b0a60242e31f8fd088f98700000200585318e0623585c0000bc4289e75215c000080160bc4008f120eb82980001734e79b6205e000178570e0041b15e10677fdca8100010540400bc147a84f8781040cf13bab0b81f62e0a449a66429be002110c0eb1b6440d80800000691c0409d3d0d7db03ea8a933c2e341c36665ccde53da7be74e08622ef45447a36c694ca5afaeb6cc7185c0003c0a0467150001258080b90b3271e812e29454078000d7db000bc301700000801615c4109b06778713e3175d8282e07813a1f44b8a08b8934cc8467c004221dcd636c881b057000020058d46c2d8af09d872a0269e057496f929f47e1a227c6bd3f0ae0027a0263e635c0004f0c035c4f85708c919270970ae000058d10ee25df13de1da17c760880aef582b8000520b016a071da0019e8080aebd0760ec,
0x16a3b40015c2ba14eb88ec0002901789f60c2251003243c35c0000801614e1141d44c3500002d07e02c29bbd93eefea78543d8ee0090d10002a063d621a2158f9e253f42a00000801614c2e00991e82a4389193179af83de1a20000c0a318e0000405313b432a7c90150000f980801614e0c48b8fc02514d5092e28c000080160bc29c1da915844e80001002c298908b94fafa84408ee4efe8090bc90e9b1e968523c45df268b876a79f941579d7d0251200000400b0f01102384b09ae4efe8090bc9092cc8c84e22d9f9e906d2404c81d77724c1e8234151d41731cbccf384800001002c2988011e1c04848e0f10623f009453834420545d1241a18370f00000400b0a617004c8f90e8a60c4273e21c52ac981200000400b0a6247068840ad8758e4870f114c1408f000020058530312383c4188fc02514d2ec1b874400000cc1a8358080160bc29c4e6c2d89cdde106615d25a55bfe1130907990e1c00c091,
0x790450899107c40b1f9afa27a9c4d914b354976f2198946420b7911a385946b2962fc32d5a1100004b5b89104e29e0691100008ec558b2220fcc89a71364976f21989464207316f56a2cc7515337ad19be34b226000ae95f958450000d5348992f24a3210398b7aa86d8b10898002544b5b8b749464207311c2de42cdeb4b396cb8e1b4c2200000623305ed0c789a434e9e2b83061173bc9512d6e8f20694a32103988311c2de42cdeb4b396cb9a61c31e20019332738642c0028b0a6db2b89080009c49694f4b83c4000080171b44805da56e4c220a88010262e0f191f21c68d620d03c8f60311f34d804c6b03a83448000414020058f20ac1a0349ec0627e5a1a0d03a08d9fc6a013805ed8f900002c6a4271e80020c0531a88282b068a5e7e72781277a3c80023b624d09d200801614c04c18900351078128ee7e9130560640ecee3459214bc760d73c83b5f80f782e3552ea7b25a3c400557bc80bc7a198,
0x1f20003a8080a71b1258f20000200585322123e438f118f23514d2b83092c341f11e20020000801614e04c5ca7d7d42eb931e27b016df20d1254048f9a6c3c40023b8311e40400b0a63c81683f0d07ed133e293e048fcbbf0640ed7334522a3c45209f49af20448f10008ec059e45f43c4f11e991222c5911415644c78800012e92400f11e2001b800705edddf83f32944540023922698ca414a4c9790cc1159585c4bf2b42260007316f568ad4599042fcaa0582c4348b0c8a8002544b5b8b740a728c89d71516a30579130000384e0e62385bc2990bcbe6f5a5b2e386d30e59130007cd0780801614e0c48b0247e82b1108fc02514c168a60c81bde645c44000400aae020058d48131729f5f50bad0804a0a7272023b8d73b8790789100008edb24790a68981903b704d147891060cf70492ec7915c13892d7e71b88415d2df36af2198376669440ef6d8fc4b22c3167620c395368cdf9a68f100003045a3b,
0x1fa000780f605eac5608e3375604de1be5a63f5690fd00000c43258adc265ee5460ba18db8a369a2fa60b8f027b5aeb891c8de4600062f8b97d62856e22c0000400b05e14c19913220d808ac2283a3502122522000004053220d7c8a8d4a9f2401c1100019bc05c603e683ef49150018bc040531e83c4880308c123e439f18308a48800001002c7946d226000f9a0fc5e02029c1891604914b88aa114c1b9d670c0c0180008018bc0402f0a71729f5f50bb589c9c4594b58cf9a0f8c88ea0c341685242b70f90a827d16c49bd23b17d54d25adc49541727a442b8b6721044000111238ac888000c5e020298f182cd7a6b5633e283295c189168a6a84879200c98f8f10018bc040538b97d6b14a5ac67cd07a4d8315b8094e17943c4003616c57840400b05e14c198f41203c8788490961352745c8003e643b1892a02585bdba60d14458900007e907b23a3602005c9a02408c12214064bac34a1113e82810afa,
0x3a0e2c1086d0000200582f0f22407e88513cd6090360a264603606d3c01b0000080160bc299152314e01ce43c92284eb5b9230001d480bc4f17b219200921362505d7404800000801614c8c35f8130448f91083a88d114eb2400000400b0a723e43a2223e000f9a0f0240510e910000d8af08571fa0000400b05e241ac0fd09212c26d13682d7db030f3c01b450c4a0baf6af288b74189d9f83684f294fd5fc04702a22aec13e44048000c5ebeabfb1f88afee3a91000100005c5c1f23e4000080160bc29910c4f178ade43230d7db00fd142d1645026237075118431fa000f9a0f0480ee0c38c236001d880801614c8c1e46be2244524d1fb6e60ea23a9027622df54163f40000801614c8ac1d4473ae5d9180002192c00701002c8ab5f60ccfdd611699e7cdf55e55e0d064583b68a88aa80840a9875cdbf523158831d2b46cf72a4b6e13278e403eb2c5344ae10e7e43f5f9b7125aa08dd3eeb026f8de2d3,
0x4b6d0c0f823408cfe3c8796302ac593f45060a1ba5e49211a4982b5b7a2cd7c951568568bb500222ab4702a72783a0598001f80bc298721d04f05b95a53a2cc751be6a0718e533416600153aae16e2dc000080160bc299261494d80489f67e93444c947c248c090324284a40053901617cfce06042be89300001002c298fb0ac1783406949d0012345c24c2929b00967f2528d9f9046091758fb0008f29c80b05e7e5a182367e1e4592836e979137a6526e498005620a63ec9324c49c149cb809bcd7c0900fb000ea60054b01002c298091071fd2585d92848c148346307b23b92600084629c792460001785313e3ed2624e0a4249cb8092403ec0040001614c8c49f1f624a3485246c175c98fb000832281220014baf380b79c48000400ac402c4802906b680193ce1248d82ea04230000178530da025cb852496175230927f29343c8b282ea0e8d374bc8c62299ec27a974480003486c803a714f6ddc3c800,
0x8b70840d0fd10a279ac44e9913647dcc488c2cf13e430280e8201d2a712fc915136bed826e05d7cc28908b5b028000058539ad5b92645c1f6001d3ba901002c178536c0ea819cc511693654c462457a6dc9f21660000400b0a62cdac0f289d31e6c838c4e069b04c53bc1487dd4fb72edc0d000cde0200585388b2a524a4c0bb17116c243d8812f48fb00002017882142c3c293d51e4001d880b0a67944488a49a0e00000805e14c1981a1a953e480380340000400b0a63c9afcc5245116324a94989364845cc008b57d606034e280d0000a63cab104909b3702ea4b1e400222e2f0100bc29c649ac9252624d5d81744fb930a4d05da1ea0f22ca8d0f2000d85b15e105e14c198f21e82cc3306a4962cc0000801614c7d84909a92d2705d800e4e04c5c48c4a434ccb16752c04c94a367e491930686bac5233f0482cc0001f04602d02479051838980000440a405bbf16e000490080160bc2985713f4e6e21f9,
0x4681015c245e830c458b219e340808002b857429a9ba005d87100056aae89b8dd6b23400010d250a5c678004760200585313e8cc493430468111233fb880c45582884924056a15116f6c590c356a576801769ca2b40013105e661aca6450a30c6180047650080ab5164340569025624ad2ea6427e2b40028d51d20d5a0ad19eac4568001a038af20535685da41b676d740088ca3348b0c68000202424aea8b2020009513105e661321400005a0ba97f0a6a749f00001002c29a464974ad274008b84ec9f4878d325404e1d9217c014224276000fd20f64602c09023924d0c1909f2464f80000b2771a64f93b0007e907b230160885b81268627d0893b00002c598442644e427df50f02cc000d12444e4001f33f483c0913200002c2983a08a13efa88418ec523a9f18308a45980001614c0d04d49d0022e129074002b100b05e14c63c008b84984f8a467e93444be1afcbb0090293d8068000080160bc2986c,
0x5e2dd7634313e33c0046901002e47e1d05a7e64a0093c42cc608001240200582f0a627daadc468607c11a0467f1e43ca1315793e12215164b29b42a96e0dd13c8b30005d4bf9815442b40000b0a62043306a0d6909258444aa2129f08918e244408000162cc340692761104213291e20427df50f0204001f901002c298a81a300204c5ca7c3749f0ada960263501d44c3704095c2ba4254f36b5162040023b6c6d90608812e0cfc090230480c8f642668630d768d2bc86e8ddab73469f0408000ee20441895148d89b1b64c280bc42a3468633c11a040500acb7aec5da22e7290c5323bd4c0810008edb20cf67e048120323d909861aed1a46ed5a8c11820005223b6c6d91a18234080a015c24186bb4458b219e340678000a7710710dc1b800119bd67b82286e800476d9080af3024090f64265e830c691bb56a3046e0006b24d53da8527e348000dc1baae93e0d2348ade38a88182304000a4476d8db2343,
0x16c4108f5001ccb10582a81aa3a8a99bd68cdf1a581b0000200582f0a60502d0640ece4440b58994e722506a1082cc4289e19f89f21a2388a3429c0433ac10450deb78c06dc60138658150907e9c447d9035e644050000416bed806a04100010c0400b13014e5d82e080105f10dd6bc8900d899430104002116451046e800148295910dc000d6c0585381247d11523b2146c6a0004199bc9935f6c047c8b0d0000e9dd48080160bc29b607540cc8a88ba7108b0b4458332ee47a24144101910cf0000200582f0a62cc60e27c8656d11c4508410d7d9d614328aa7bb13ca899c2889c0a1011145c976d7db030b80184988c6e210470b7a886d83a5500b3000020178538440cc6a04244a3040000b0a64549935f6c118247ca53e3796faa291660008ab5f6c03c4568006c2d8af080b05e14c7e8331e8204270510a49192586649d172000ad2521a460d1b3f233c59923260d0ddf8a4a13838140810000841100b
]
private def chunks_g0_1 : List Nat := [
0xbe1e41083da36c6066e0e0640ec91892156e280d8c05f82c4b79759bd33209367578b10650b600014e800b1242d9d460b100022c1785316537a5650017230165166532300000e61d6da14581b000118eeb636c80bc29d62afc0681603d0ab201023e2c3a31c3b8831487b00acc6aa0c35f42263642cc1903b25a9e0a438a103790cc4a3036f2045aed02a0004902f0a62ac0da328245d545b6c16206c0008b05e2c88a2a903606c003636c814c710d0034111274941f23400001a2644e40d00008c775b1b6405e14cee562afc0b01ec45900811f161d3d87dea80c70ee290154c661a8981903b0a8d1445be81642ccd912d79024855c172904504099856a06c7100001002c150534941702247e3e63740000801614c5b04408b1d1274951062910785f07b46d8c0cdc1c8341d8d00000200585316c7c6b15f58fc2d80002c07a02c638a4c3b541868543f82d80016f2e25c9518b3000975320d51020015a053,
0xafe17e22c6445b8ea214244097ddc503d000e4f178080a61492707c1491702fc45a36d0232360c75109c50790000200585307ad7c8a8790ba94c1524a6bc11ec1ccf41e7ea1303d0011280400b0a611e83c40c007a845d7f9d08331d5f7884f29c50360f2003178080a60f42ea53054929af5838eb33d0783207673db03990880c01e8007278bc2983d738e942a50315a11652a4e8b93a03e20aa360f400046c5e455b030a681116bf1f124413d29de56bc8da1583d000020058c183a068003616c57840400b05e14c7eb40614e64198f4bfe0562dc680a49282ea4e8b9000524c648cc3434879a7217c1082c07aef58c48724c320f660e0640edc512341a1b4490ab0363017e0b12de5d66f4cc824d9d5e2c4194054001df01002c298091ba13c2ec7802a1a034b0d1481723f24e0887cc0a8006c6d90298d002a2d80d0448e8938524943f40842f815000155b1b6405e14c5b47448c938418a492883e6330d,
0x88a7586a3603ab1d59e05d0821040004408f8bc0423f7a134047000c5e455b040982247c8808c0018bc0405349493c3f52b1f730e6205f1490585151b0fe001d3ba901002c29b6075422d1fa4f8d01106791583a1e40006701002c178538bd1b71383349419c000080160bc2983dc4f90cad879104284f507f8b71a1278a0c9cd81ea05249c0f4000080fed7f271e84b42943f80081d8bc0411f3d0d81a0411c504429c2fb0861fc003b100e020058530707944488a8d096a2e11f15ad7cf409911c110238b60bac099e23f6037011141da30e86b536e6d81e43c8000141fc4588c3f483db03647220bc1d8826bd5fc11b87b081e6c290a0f20000400b11c14c8aa2383a238000478942d80025860cc299fd8bc5e020299e56c07a2b50996cf641b73dc0bacf23a83b4450748a84408ee85b61fa86761085079b0a2b40027f00edcc7d2ae0f20000400b05e14c0d03307b16e344c849e9282e8796bf103001ea,
0x4fedd4460001ea01c7d2ad0fe001f40076eaa15bb8410000282e9739e36e0bd2aa1ea3d9561b45080280040ec5e0208f84111c23013b3fa7182dc643204e0003f08a0a79082388c04e10d1182700011023bd008e002c5e2f01014d2787e11590a2121743a87851475498eae95b8ca7083c4620888a102ca04587ae4d8ac035c8495f612720e564b717a52238c2092fb543d61f9af4ea1040055d00e540d79b45723d5b98fa80c1040000801614c1545b8d13203fa4f6be1f87dc46bd217c522111449301500001002c298416be2b41523f4b428a2e04422b07511c454457011202a0001f80400b0a60a88fcd018083907898b728472144b054000520080160a82985d16d7ac8ac1d4477265d82a0000140405349493c3f0ad23e3022344541c2b4005e901002d08cd08979081203b7923000000100a2900402f8b97184e64310b3a02f84f88d7a6fbbe042374856800c5e020298790ff89c4708ca716e60ea23,
0xa4f92b16190bb1fc04a49241798338000a69192585d0540000401505411d07867092110fd3930c8d14120150001e051d2bac419c0000b0a606247826a48828f8c7608e00007053cbe0f40000b05e14c53c161100a863a0c3e306312d2407687c1500009212c26a440540003e89701002c17c5cbea09d0781514827dee06468a092429faa7c1240a80001002c29c8f4154f41380041e022fb1fa092169a28be1108e80a80001002c178530280640ab550ce0f44289e0f389f2182a1437ac0545b8d13212787e9a02832124c6bd1090f00a0000200585304e1fdaf80a08e8fd2d0a20884569c41dce088efa1d6711408050000fc22805853c8411c8ae7008e0005000b4b51703f80000a02029a4f0fc228503a623f90a2167022a85df0a0f43a878513ab4980eeef8457a8e344d4032cc1fd11a087d841caca8f1c60280500012849e2280705e14c33b1521efb0aca9b1c63940507f1186bc2096e8081fc00276,
0x46e13587845000d85b15e101002c178530663d0250197337fc1505e0d01a4230410ff1a0ef8090b81141500012e02dee0a47bc1180002a08e1042284e0a41fc150003be7cc0400b0a60263f045000110228460a6938208000fa25c05c5cbeb86c138fe414104270520540a8001df41e024208440f0174993dc14981c208003bac8db1b640a60a8231f346e4c8090160bb201ee3e21ae10414c7725a6c9c53de44c0eda2a78940bb45993d29e6a840de433128e8e9650ce2208a2b119c1c075aa92eaa2c20800588db1459119bc3386b070001048baa8a5184843380001002c299130ce1983506b4969563404aa7c1e02205ec321280004a0e02004784a00011025259c321902500012e02005c5cbeb84813c86012d083c00001002c3385e0d01a5c98790ff1a022078a562a0338000a692d2752b0fe0004ba507b82903c80001002c2981581f1a033c1612a9382685272e026b15e624019c0009701002c2982a,
0x1a00018067c4e0c00007d12e2905280801614d26c6801ad7c234601a61745b14d01a0006e5e942285019046000cfdee62f0101751b0441a6e6406b608c97a50880d000020058450d41ad8786474a114000080160bc29846c4f17b21845104eac239e86bed8267bea0bd3287904500000c040530bc1a305c1d44522e5234109abee57a5771810ce94a63a32382033f114fde01b112fe5a1f697524841e599717fa1a5412851ec1780000705e6c21f069000020338b60c9978340003e646e920670000200585349893445476a572388822283a1780007d1402960700b0a68f9afa4d088138a6c604237a46e047000ec40400b0701ec4546808a47cf435f6c0cfc4ed23b1a168121fa08a0004b8a50161151f044750d7ca6c601b8846f48450000200582f0a6ea81991308a785afb6099f0587a46806013587864082e4c230000ee20c4b8a401002c29a4d8d0115ee84d7b8d7ca6c601b8c4af484500017432008,
0x2744bd2f8721b411caea652241a000083aae0bc2983e1ee658d23711681c82395d1ce1186cac21703a8df350394cb4e034a0ce0000382f01a6b4ddb7707cdc52f85e0004e9b84ef0ba00029a9c53aa785f847000118b4845586dac2300095614d4e29d17e1180016900e39d538450009e4068d94e60f8005e405e6ed430300000200582f0a60500b02791e82a4383e07e898150a413ecfd9d832054003118080160bc298145f4d0c109f90921682a23412475cfecfd17b0fca514150a6ed2f3714fa0a80020f646d0a8d814012829cb81613ec6c6b8120648500b0006c6d9029814054110f993202c1682a4776860d51303b40c058003636c815c930140927ce3b9fd0640d6d002a0000200582f0a6028530a7054d56155eb13e1140c80d1040cf13c5ec8611cf435f6c133dcc84106116e3424c01a0031780805e19f05c1dac32917d8433a4838200300000200585301a7a1afb6099f059cc89d8d11b420830,
0xf6000f980b0f20d57d343042160fc87b00114c069fd0f20000400b05e14c0a0680ac18438b9e48c1c03987891f1a643e1d3f32424a0099120a30986800146c0582f3f21e1a1bbf14827c91d1e4280a03c00003e4c0069fd0f00000400b05e029cf8099287e907d1b0248501933b8107f49a9334e2690d0a730e0000150520d04a42d469c3b7c834000010035c905a72c1ac0051b05e051050681494d80489f67ecec1922d1ae0843400001002c299260281242d1e43aee582924bb221a0f133b0520d01ada06868081db3f1161a5e72049b6504351966e23cc7b9b234897c9d0721523256106b5663315816453aa6c8b8680002b85e18052e1ac0000d4e69f49d06a00155ef202f01a6edbba796e2fcca0a5f0d2002ab80b2301a01483406a80ad0020076cfc45bce1248105ec3f0bc505e581b0cedc09d25f0d0002abe2605e14c368903fb2400d8208a68501583b67e22c5e9ec87e179e389216819db8375,
0x6e21b6f23774e41e400270c3e1c82999aa6a36cad1761ceab4368000cc249ce82f5e70205e8481ee658d23710ce9c9bb8ca0e411c831745643603480028755ef202f0e411c831172e839c859be6a0729981c369419c0000da0a3293c9434e61200000d3fa8188283e000020298210a492c37def0531a70edf20520003351b01002c178534156441f0a4a6c0244f9230520d01ad0ac3a7e5010480b02023ba140d25041da3177f1cc351966e23dcd225f2741ca9a96423c5b02e8899aeac0672c22e8a79b5de354e0a40005308e5d15005d00002cf203e0680d50134320a1601f0000cc02c369230f27f50a01b0400ac1d905090160403433d81782e83e6e23de778720cef1de608b07c000495570a611c338ce2d26c873d352c95bc3380005efce0bb711000000582f10123d0503f93f1a48c89f5f4d0c2c0213f208400323a3614c0520a0f62904f9194681212586f3f542ac888000002c3d8483f2084112fa,
0x24000278971388edaf85301a2ac594708e44e41e2ca9461c5678621de2e45da8b20cb34662ba0d08103695537a1a5a59002ce9f06ab4e078001943471bc4f0c518b31c63d9d06d000614deb2c0d2000119350160a4c29bd68659d96068000c9d941c40520001203177a07c000080160bc298140d00a42b0610e292dcf06f48c0443981f91f21e34e1d3f32424a0099120a30981100019a8d8080160bc299f907c07c5209f7af42975889a0407c0039ca3602c2985716e7912db0d68607d054794048501404832c691b88f33d932c740e11ee7a57cc890606c93e26b2863809b4f62e92a88d5002ecad00f80001a121371434d812000066bd80200582f73e0264a1faa360f8088a413e9068520d1121a4088000680d979869000030333236c8e743d9e40f20440f8200388350a0325f50cc34a4111759579d051ee691b886dbc8ddd3901100019991b9d8f346cf9a024280c9c206948222eb2ded5e74147b9a4,
0x461582a5626862001ac905c0fe81d94b442248150ec1da0fc149a70600f05eaf816239c672c02c858a9a81100019932d57254dd25190823a5d05a8e78f8ae9678ef2fd5395c0c45800a4348ac052000a39a74ba4a9ba0b5060002ab8530600a8d383f0620f0671b55f02c473ac02c45929a82a0003ddb8a6407e0001e2641f928c2336c08aa2c1e000254dd029ca307940090a8c078000ae9692e8ac81e0004b89f1ba03100099543374054000061f94761b009dfa810be89582241418438a0d7ac4e12f9ad3429741180001002e4381d0ac1610503f686074001f901002c1780d73e0260446b03a08d05080268074000610e20bc2980d41a0c46f9ec2572c8d69a14ba08c0023baaf898058530280a82b0610e27e44213273ce7c04c8003607e35c0803a89861a0d27c049ee08b7ac0480000c12425d1db6001a0f19f8120464d4f6343b76be8695e435b1c85d4a359e3bd6528b20c2e5668cc0da1a4b3aba,
0x1002c178530280482924b02cd14ebb0013f4e52d8732521240f85f03721d1d09248c08c900c879d3dc1db3f1270fcd486a6e23dd2f93a03a0480002b0588b4118009d414db3b6b53c07c0011d2d214c0eb676d6a680e80051c438c03fe692dedbfb3203a0010100d0687f40d8000b41900400b0a64a439a460f11a647e1d90f2424a0093f32241450144a0580000805e0500934560027e9c81b0921580b23a04e248090003f24142992604818727a040360002d0640a6051cf03a0e2918380120001102754401002c178530288dd1a09fa7381cf239e73e21004c803f37d80dc080181bda2e4f04abe8115620c21c49c1ec25697cd683f4c83f14180c00003107b3f6c8049a282503e1857d022414030000606c80bc9f0144083449c81f5e824919bd633604af219a35b1ca51a8e2ce5e5628120009ed4293f024002ab8080160bc298140221102723746827e9c9e40241bef781d684024f9c1890006e3ba26,
0x60e2223be0e056f1c0880005e1280881f04e0547f20a0381251a4f013e044000080a60702601b4963b837b45038000f981c0a60360c1fd4428981401c0001843885348c07c000440100bc2984a46827f03b9f1080240f81168a37cf9c18442898158110000202993202a185eb3e21be22016af403e000178530ae0287a01d0320180b81d000020058532261ac060410301fc3885218e04804c1602d0601ee1d92158831de6be00a1ef22ea240dd0601d00002c0686b09c31c0900973e1502b5620c74ac47de6be0f780c0003e27cc0c016000020058530b87ce3f0120001543785301a16c088008000200582f0a605204c5cbea0440601202c1492586f68ac004fd399e0c403990541406c06000a880200582f0a6050108560c21c525b9e73e02437a4668ac004fc94a36790fd0924b60f8770257ef022854796308b4f984832cdc4d20f70f46c833a726ee1c82395d23a3e32817951a5695b0cb57005800544,
0xa360700000801614c8981a0d60240636002412e9585122b8e00dbb33d00584c08b07b8761201544b14d8fc646bc23c06000a5802c0487c8b8054f9de91308c40d80001002c0ac8702a0004205302a7ccfd50903000005853013180f8de91308a80a800010035cf05a3ae0480000c082044270520fe0300000801614c0b00983122c1ee1d9208a632028ac521e95b1c63ed78088008000200582f0a6050064098b97d652d1b415116324d6677242ad89f3c88b5da1ea5babe8111f90921691b2e00460ee24c185f1384401f309c14a6ace317a7b0a48b40bc045b837525e4e92f87208e4188900c0009e47b9a46e21c82396908ab09618aa022001b0b62bc20200582f0a60341981d14c29c7a009032e540f0108d01483287f12e9180480001002c179130941ac088410301fc388520240240ab9f0b4c004fd126200240007d12e0200582f0a612a2e5f50221382901f04e3f92306468ac004fa0a2400240d820,
0x3d105a340180b44540b520bd22601ee1d03e18e95b0167986581c7546d5a97ab676dcf0d15231056588ae3879a3519b83737d24b88754a160fbf0b9bea98316bcb2b03e00043a5660acf9b15e20160523acc53e75a80c055bf4dbac716271adb25b12c82e3c07b27d33c6ed6081f00002c04c5ca26056b71f1bd22611881d000219d65e101002c0a01c0ea1daffb036831b70ac1849b05852b0f7310029b1e097d482b74c362ac46cea11090659ad01d038000010030cc4eb1382f0a66ed264d81eedc62e63e0e4174718e9a6a5694401d00021af08080160bc0a01c82d33e3401dc3218c3239873695e901faa134280b04da26d05dbc07b2207ead35a33c9c0dc81c000959a1360bf8020053b781a07c0004410d7880400b05e050049f383122c1ed09c3a7e9783410a815514af50518218dbf563213c31a36a92264ae3676dc589f4d466e0f7087371a942c2ae61718d5300e80080002c04c5cbeb296b720a,
0xd840400b05e14c0a012038007024a513eec72708903acf923c683e77004c2ef03e002628090380000400b05e14c0a0090182144f01c03ed82dcc1da70758ea8398eb23d12c456271a1120a2636030000080160bc298fd038d800f8750ed1b6ff4bea567802c58fc92cf25081f00002c298fd03f44c0bd2b81e08313b3c8ea08451590c11876a82228c82440f80046e02c7e80a0fd5b80a9f16360c84c231042001d380801602804b3b75564045c6402a7c6f489863f0930ed50bda0800033e01002c2981401331523c8f8d07cf01c419a005c0b8000160500481d0f82922e513add4e51a40f41407c0035b017026088178ed4ae4d0a246c0700000801614c05527b215480b80005e14c0501900c05c0300001002c17853028025ac00cc4eec4f2e3e1122280e54f83b87633223627116340426820b8268918b92edb023480003000086bc20200e36003f7ff0c86397c070000866c578b1800b05e07689815,
0x1fa052b71f141403f0187e7c08d2651de0a4048000a400c075afb6075801c0036101002c1785304001c0d001a9f6e70241d13eec6333874471165d840c0a0040036100e0200582f0a607e898120c716c8a81b0dc1d1d99e8728059d2de913022c1ed1802a0602d56d6dc08d0db5e9cf5fd2495c2c5519b83726e7345f4d4a15e2c2bcb2437cfbd95807000d84038080160bc2981402407000e0494a27dd8e4e1120759f1e848ec16341f3b800602d098a135a9b722d71a589b64b625905c780f64fa6eccf2c10240003a87601002c89809bfd89e369e0070160100006c201c0400b05e14c0f84b0c716c101150361b83a3b33d0e500b3a5bd22604583d02a0602d3c470d525b3ded6dc08daf4e7afe9248715c2c4fa6a33729a3528585807df85ea881f0008c404898046000248098940880000922a1b83a01b03600025b6101002c1785313efdb021150dceb4f54e7881852bf81502d7a44c31f8488a864020,
0x80187e114236f163005e8e84c059742211f0cb06ac88e325c21c6396d997d2fe89d8ac755c85a1f695e23440ee19af3693b9b992b02a9b47b01c7006396b0ff6727316b815000cdd9c0ff038001bdb7d6700540000b1fa0291a07eadc7c40ade90460280043801002c2980d0128d11a85a14421267c8e4451911381b00002c2981402ed8293c1102e0000400b0a60500480c3d0d8208e28a4f4ae07d4204c3081ed5e0340003a8760100258780c0000200582f0a60500480c6bf44c0088513c06c0d5b983b4e0eb1d591e0e511b138d0260f68010001d43b0080160bc298fd10b44eff46d97c18e2d9e00b13080d8a2492142ccbd113206c000630ea020058fd0d80311a31b6be1fa36ca76440da223bec68e380d80001002c298fd02412e2d9150361b80d0a29ce1fa679f3bd22610da2aaa0068002370421f98f8150340000400b0a63f40a01c0252962e33e48f1a0f9e039a0e984cd270240000400b,
0x1602401deb00a000048018540100002f00229c0180005e004530020000200582f012019ac00110426c50833c4f7ac09b5f006008061e800e0040000400a020298140041d43b513bfcd1636cbeb328d62d87e3c01629008914535a6163c3dc0ed91002000d869c00801614c0a51383b19b383453aa88e6548f1307b4018000080140405300e048258638b6028511150dc1d1ca4cf3e600c0100200002c29809130f100700f44689e320030000100288d1440208a9e700533c0c05a3e7325a2de9130fb1150020000080187e1142340402f474169d08847c32c1ab57e447708718e4b67190bfb152d170cd7b729dc0080040ebc386c0400b0a60500d01702b4e305c1d8cc47dc62236271a021b450c8088098c20260003a87601002c1785301a02453358b1894425ba03b68d43f4136c01d250b3fa4135af49ee02e002f080801614c0b84b0c74ae07e19036d800509622a1d1d5ccf3e77a44c01578754115015,
0x582f0a60340480100400c0281903c04002425002000048056b0d7c025130240140000801200801b580180100700509a0883230f00a000068010040140301200ed804e87d14a8d00280001002c298090020080180400a0283e8a48d09366030f4741300200001a018078126c001c3b88346801c0000202c0471380700e0000400d0120040100300a01a161e846829409000c360200480100400c03097c92058f436000e03c0048a01002c1785301a024010030080181980ac4e7a1b04cf00e308258220c89440700001002c2980d00d16e342470140020c00900400c0303d7c7875c660800e0001780513e01800008
]
private def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1]
private lemma units_ok (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = true) (c2 : rows 0 4 = false)
    (a : Nat → Bool) (ha : ∀ (i : Fin 8) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) :
    ∀ cl ∈ units, validCl a cl := by
  intro cl hcl
  unfold units at hcl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨by decide, 0, Or.inl ⟨by decide, by have h := ha 0 0; simp at h; exact h.trans c0⟩⟩
  · exact ⟨by decide, 3, Or.inl ⟨by decide, by have h := ha 0 3; simp at h; exact h.trans c1⟩⟩
  · exact ⟨by decide, 4, Or.inr ⟨by decide, by have h := ha 0 4; simp at h; exact h.trans c2⟩⟩
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal 11 11 2047 255 957 76 0x7b2fffe0000000002000000000000000000000080000024220610224000c0861970041827b877000018bdeb7f800000000acfbbd000000000c5e0ef80000000000000000000000000020000004200000000000042000000000080080000000000092807e3f43fbbffeffa144fd0e4fd57ef9ff7ff99ac7efbffbff9e1a87fdb573ff0f2f153e7effb7e29903f7b7f00000000000bdf0000000000097700000000000502100c04021000804000130821201f56347fffaffb20000000010040d83000008000440d83b2f8fb6ff577feb000000000002000000000000000c0104f3ff3dbcffcdb52cdfb6ffd36fab0004100000000000100400000000000764559800000000664d59800000000000000000000000000000000000a4f7e2f8fca5780ecf75b3324106fd7ceffffffdfedffff7fafff7fffffffffaffffffbecf4000000000 chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl)
    (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = true) (c2 : rows 0 4 = false) : HasClique 8 31960512 rows := by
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
  have hAll : ∀ cl ∈ filterMask 0x7b2fffe0000000002000000000000000000000080000024220610224000c0861970041827b877000018bdeb7f800000000acfbbd000000000c5e0ef80000000000000000000000000020000004200000000000042000000000080080000000000092807e3f43fbbffeffa144fd0e4fd57ef9ff7ff99ac7efbffbff9e1a87fdb573ff0f2f153e7effb7e29903f7b7f00000000000bdf0000000000097700000000000502100c04021000804000130821201f56347fffaffb20000000010040d83000008000440d83b2f8fb6ff577feb000000000002000000000000000c0104f3ff3dbcffcdb52cdfb6ffd36fab0004100000000000100400000000000764559800000000664d59800000000000000000000000000000000000a4f7e2f8fca5780ecf75b3324106fd7ceffffffdfedffff7fafff7fffffffffaffffffbecf4000000000 baseF ++ seg2, validCl a0 cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree 11 (filterMask 0x7b2fffe0000000002000000000000000000000080000024220610224000c0861970041827b877000018bdeb7f800000000acfbbd000000000c5e0ef80000000000000000000000000020000004200000000000042000000000080080000000000092807e3f43fbbffeffa144fd0e4fd57ef9ff7ff99ac7efbffbff9e1a87fdb573ff0f2f153e7effb7e29903f7b7f00000000000bdf0000000000097700000000000502100c04021000804000130821201f56347fffaffb20000000010040d83000008000440d83b2f8fb6ff577feb000000000002000000000000000c0104f3ff3dbcffcdb52cdfb6ffd36fab0004100000000000100400000000000764559800000000664d59800000000000000000000000000000000000a4f7e2f8fca5780ecf75b3324106fd7ceffffffdfedffff7fafff7fffffffffaffffffbecf4000000000 baseF ++ seg2) with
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
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 rows c0 c1 c2
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl := by
    intro a hF
    have l1 := h1 a hF
    have l2 := h2 a hF l1
    exact l2
  have hc := glue_all hS rows c0 c1 c2
  dsimp only [HasClique, edgeBit] at hc
  exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
