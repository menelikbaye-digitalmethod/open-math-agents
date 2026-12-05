import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Proves the all-blue-block cube of a gluing instance directly and splits the other cube of the R(4,5) proof into consecutive segments of a single
resolution refutation. `baseF` is the CNF of the instance (Ramsey clauses and the unit clauses of the cube);
each hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,
which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1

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
private def units : List (Nat × Nat) := [(1,0),(8,0),(16,0)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 8 31960512 ++ units
private def seg1_0 : List (Nat × Nat) := [
(0x9080000,0x300000000),
(0x10809080600,0x100000000),
(0x200000600,0x10100000000),
(0x5000,0x800800000000),
(0x9080000,0x1002000000000000),
(0x1004000000005040,0x2000000000000),
(0x10801a80000000000000000,0xa0000000000000),
(0x10410000000000000000,0x10000001140000000000100),
(0xa00100000000,0x80000000000000000a000),
(0x90800000000000000000000,0x1000000000000000000000900),
(0x110410000000000000000,0x800000009040000000000000),
(0x110410000a02100000000,0x9040000000002020),
(0x140000001640,0x10000000000),
(0x81200000,0x240000000000000),
(0x11601700000000,0x240000000000000),
(0x1209520000000000000,0x940000000000),
(0x1004000600005040,0x0),
(0x1004104000000000000,0x20000000000060040000),
(0x6000000000000,0x900000000),
(0xc000c0,0x3000000000),
(0x104000c010c0,0x40000000000),
(0x100000005200,0x6000000000),
(0x810081a0000000000000,0xa000000000),
(0x116011000000000000,0x60000000),
(0x100000001040,0x820000000000),
(0x20806180000,0x800000000000),
(0x81008920000000000000,0x820),
(0x902100000000,0x80000000000000090000820),
(0x4000000005000,0x2008000000000000),
(0x80028400000,0x22000000000),
(0x100000005200,0x82000000000),
(0x1208128000000000000,0x8000),
(0x219021000000000000,0x90000000),
(0x80000000000890000000000,0x1000000000000000008100),
(0x280000000004280,0x40000000000000),
(0x100000000201100000000,0x10000000000000000002100),
(0x80808180000012800000000,0x120),
(0x2000008229180080,0x1000000000000000),
(0x400000000012400000000,0x1000000000000000000120),
(0x10809880000000000000000,0x880000000000000),
(0x40000000001040,0x8008000000000000),
(0x800c8000000000000,0x10000000d000000000),
(0x80428000000000000,0x100000041000000020),
(0x8001800100000000,0x1a00200000000000),
(0x10801a8000000000000,0xa00000),
(0x124000000000000,0x220000000000),
(0x1e70001000042c0,0x200000000000),
(0x1640,0x11000000000),
(0xc122012e104680,0x0),
(0x10001ff000005181640,0x8000020000a00020),
(0x20130000000000000000,0x2000000000000000032020),
(0x802000000000812100000000,0x100),
(0xc1004100001440,0x1000000000),
(0xa006800200000000,0x20000000000),
(0xf00100000000,0x100000000000000d0002100),
(0xa000a802000000000000,0x80200000000),
(0xa9c6812100005600,0x22000009044a920),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x3000),
(0x0,0x9000),
(0x0,0x6000),
(0x0,0xc000),
(0x0,0x60),
(0x0,0xa0),
(0x0,0x140),
(0x0,0x8040),
(0x0,0x480),
(0x0,0x1080),
(0x0,0x1100),
(0x0,0x8400),
(0x0,0x90000000000000000),
(0x0,0x1010000000000000100),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x10080000000000001000),
(0x0,0x20080000000000002000),
(0x0,0x40080000000000004000),
(0x0,0x80080000000000008000),
(0x0,0x300000000000000020),
(0x0,0x500000000000000040),
(0x0,0x900000000000000080),
(0x0,0x1100000000000000100),
(0x0,0x4100000000000000400),
(0x0,0x10100000000000001000),
(0x0,0x80100000000000008000),
(0x0,0x900000000000000000000),
(0x0,0x10100000000000000000100),
(0x0,0x20100000000000000000200),
(0x0,0x40100000000000000000400),
(0x0,0x80100000000000000000800),
(0x0,0x100800000000000000001000),
(0x0,0x200800000000000000002000),
(0x0,0x400800000000000000004000),
(0x0,0x800800000000000000008000),
(0x0,0x3000000000000000000020),
(0x0,0x5000000000000000000040),
(0x0,0x9000000000000000000080),
(0x0,0x11000000000000000000100),
(0x0,0x41000000000000000000400),
(0x0,0x101000000000000000001000),
(0x0,0x801000000000000000008000),
(0x0,0x9000000000000000000000000),
(0x0,0x101000000000000000000000100),
(0x0,0x201000000000000000000000200),
(0x0,0x401000000000000000000000400),
(0x0,0x801000000000000000000000800),
(0x0,0x2008000000000000000000002000),
(0x0,0x4008000000000000000000004000),
(0x0,0x8008000000000000000000008000),
(0x0,0x30000000000000000000000020),
(0x0,0x50000000000000000000000040),
(0x0,0x110000000000000000000000100),
(0x0,0x410000000000000000000000400),
(0x0,0x8010000000000000000000008000),
(0x0,0x90000000000000000000000000000),
(0x0,0x1010000000000000000000000000100),
(0x0,0x2010000000000000000000000000200),
(0x0,0x4010000000000000000000000000400),
(0x0,0x8010000000000000000000000000800),
(0x0,0x20080000000000000000000000002000),
(0x0,0x40080000000000000000000000004000),
(0x0,0x300000000000000000000000000020),
(0x0,0x1100000000000000000000000000100),
(0x0,0x4100000000000000000000000000400),
(0x260020,0x0),
(0x4220420,0x0),
(0x80228020,0x0),
(0x2820280,0x0),
(0x80828080,0x0),
(0x6020600,0x0),
(0x24022400,0x0),
(0xa002a000,0x0),
(0x1240120,0x0),
(0x10241020,0x0),
(0x8440840,0x0),
(0x10441040,0x0),
(0x9040900,0x0),
(0x41044100,0x0),
(0x50045000,0x0),
(0x2600000020,0x0),
(0x802200008020,0x0),
(0x28200000280,0x0),
(0x808200008080,0x0),
(0x60200000600,0x0),
(0x240200002400,0x0),
(0xa0020000a000,0x0),
(0x12400000120,0x0),
(0x102400001020,0x0),
(0x84400000840,0x0),
(0x104400001040,0x0),
(0x90400000900,0x0),
(0x410400004100,0x0),
(0x500400005000,0x0),
(0x26000000000020,0x0),
(0x422000000000420,0x0),
(0x8022000000008020,0x0),
(0x282000000000280,0x0),
(0x8082000000008080,0x0),
(0x602000000000600,0x0),
(0x2402000000002400,0x0),
(0xa00200000000a000,0x0),
(0x124000000000120,0x0),
(0x1024000000001020,0x0),
(0x844000000000840,0x0),
(0x1044000000001040,0x0),
(0x904000000000900,0x0),
(0x4104000000004100,0x0),
(0x5004000000005000,0x0),
(0x600060000,0x0),
(0x2200220020,0x0),
(0x8200820080,0x0),
(0x20202020200,0x0),
(0x40204020400,0x0),
(0x200220022000,0x0),
(0x800280028000,0x0),
(0x2400240020,0x0),
(0x4400440040,0x0),
(0x10401040100,0x0),
(0x80408040800,0x0),
(0x100410041000,0x0),
(0x400440044000,0x0),
(0x6000000060000,0x0),
(0x82000000820080,0x0),
(0x202000002020200,0x0),
(0x402000004020400,0x0),
(0x2002000020022000,0x0),
(0x8002000080028000,0x0),
(0x24000000240020,0x0),
(0x44000000440040,0x0),
(0x104000001040100,0x0),
(0x804000008040800,0x0),
(0x1004000010041000,0x0),
(0x4004000040044000,0x0),
(0x6000600000000,0x0),
(0x82008200000080,0x0),
(0x202020200000200,0x0),
(0x402040200000400,0x0),
(0x2002200200002000,0x0),
(0x8002800200008000,0x0),
(0x24002400000020,0x0),
(0x44004400000040,0x0),
(0x104010400000100,0x0),
(0x804080400000800,0x0),
(0x1004100400001000,0x0),
(0x4004400400004000,0x0),
(0x2000200020000,0x0),
(0x4000400040000,0x0),
(0xa0a1800100000000,0x0),
(0x81008980000000000000,0x88000000000),
(0x10045040,0x20000),
(0x202000000004680,0x44000000000000),
(0x9080600,0x500000000),
(0xa021800100004280,0x0),
(0x4000008140000,0x1080000000000000),
(0x202000000000680,0x4000000000000),
(0x90c0600,0x100000000),
(0x102100000000,0x80000001800000000000820),
(0x17e000001181640,0x80000020a00000020),
(0x10009080000,0x100200000000),
(0x8000004280,0x6000000000),
(0xc0008042c0,0x220000),
(0x5280,0x82000000000),
(0x42800000000000000000,0x200000006280000000000000),
(0x80c100000000,0x80000000880000080400800),
(0x9081600,0x800400000000),
(0x1640,0x888000000000),
(0x100400005040,0x800000000000),
(0x8000000081800000,0x1010000000000000),
(0x6001f001000000000000,0x900000000000),
(0x2048200000480,0x4000000000000),
(0x13600000000,0x80000000e000000000120),
(0x1021000000000000,0x8000000180000000820),
(0x8120000000000000,0x100000000000008120),
(0x20600,0x50000),
(0x60016020000000000000000,0x1002000000000000),
(0x1080f18000000000000,0xa0004100000),
(0x812011045040,0x80000),
(0xc00000000000c0,0x300000),
(0xc00000008202c0,0x200000),
(0x20110000000000000000,0x10000000000000000002100),
(0x42000000000952100000000,0x9000000000000100),
(0x108098800000000000000000000,0x88000000000),
(0x120110000000000000000,0x2000000000000000002020),
(0x100c1000000000000,0x10000000d000000000),
(0x2000000000952100000000,0x9000000004010100),
(0x1281020010000000000000000,0x100000000000000000000002920),
(0x18000000000c18000000000,0xc000000000000000),
(0xc18100000000,0x200000c000000000a00100),
(0x2000000400952100000400,0x9000000000010100),
(0xf188181090656c0,0x9004000400098920),
(0x218001000000000,0x200400000000),
(0x60106a10000000000000,0xa0000000000),
(0x200100000000f00100000000,0xd000000000000000),
(0x201200000000000000000000,0x1000000000000000000010200002100),
(0x20d1610000a02100000000,0x9045060402012120),
(0x80f18000000000000,0xe0000000100),
(0x20402c40000000000000,0xc0000000000),
(0x20130000000000000000,0x2000000003000000002020),
(0x45000,0x20080000),
(0x45000,0x80080000),
(0x600,0x80500000000),
(0x20600,0x1010000),
(0x281000000000,0x2000000000000000002820),
(0x9021000000000000,0x8000000900000000820),
(0x809180000060800000000,0xe00000000000100),
(0x219021000000000000,0x900000000000),
(0x802081220000000000000000,0x102000000000000),
(0x1100000000000000000,0x10302000302010100),
(0x2020680,0x100000),
(0x5209520000000000000,0x900000000000),
(0xa000a8020000000000000000,0x802000000000000),
(0x104000c0000014c0,0x4000000000000),
(0x5000000010045040,0x200000),
(0xc0008202c0,0x200000),
(0x201100000000000000000000,0x1000000000000000000000000002100),
(0x1209521000000000000,0x900004010000),
(0x2001f001000000000000,0xd00000000000),
(0x56c0,0x1a920),
(0x6100400005000,0x80000000000),
(0x818140008001400,0x80040000),
(0x1044904000000000000,0x480000000000),
(0x2001a0410000000000000000,0x8040000000000000),
(0x804480000000000000000,0x800000008440000000000000),
(0x200000000000280,0x1800000000000000),
(0x818000008001600,0x80040000),
(0x900180011040,0x70000040000),
(0x280000000c042c0,0x0),
(0x800080210000,0xa0000000000),
(0x800090400000000,0x401000000000000),
(0x2000000000912600000000,0x9004000001020000),
(0x60200000000000000000000,0x800000000000e020000),
(0x8080918000000000000,0x100),
(0x202000600000680,0x0),
(0x2104218000000000000,0x400800000000),
(0x106a18000000000000,0x40080a002000),
(0x12081240000000000000000,0x8004000000000000),
(0x90000000000890400000000,0x8004000000000000),
(0x100000001600,0x80100000000),
(0x2020680,0x40000),
(0x800080235280,0x80000000000),
(0x8180000000000000,0x100000009000008100),
(0x1008988000000000000,0x88000008000),
(0x8900880028101640,0x20000000000),
(0x202000000060680,0x0),
(0x818000008045040,0x82000000),
(0x90089040000000000000000,0x8004000000000000),
(0x8002958000000000000,0x5000002100),
(0x6a10000000000000,0x10000000a0048002100),
(0x18000000000c18000000000,0xc0000000),
(0x820080,0x180000000000),
(0x120000005600,0x80000000000),
(0x800000000012800000000,0x200000000000000000002120),
(0x800000000b12900280000,0xa00800d0002100),
(0x40804080,0xc0000000000),
(0x908000000000000,0x10000000000000900),
(0x20110000a40000000000,0x2000400003004084002020),
(0x2000000000952100000000,0x9000000084000100),
(0x200000012b18a42140004000,0x90430a509c002120),
(0x100000c016c0,0x30000000000),
(0x100400065000,0x80000000000),
(0x4000040444040,0x2000000000000),
(0x160000000000000000000000,0x80000000a001c000000),
(0x800a918000000000000,0xa100),
(0x16000000000000000000,0x800000000000000096000000),
(0x802081230000,0x0),
(0x280000000000a84000000000,0x8040000000000000),
(0xa04100000000,0x10000008040000000002100),
(0x5000,0x200800000000),
(0x200000000004280,0x2020000000000000),
(0x880000000000a92100000000,0x2120),
(0x100400065040,0x0),
(0x820080,0x101800000000),
(0x918080800001640,0x0),
(0x600,0x80100000000),
(0x2008000000156c0,0xa920),
(0x2005200,0xa0000),
(0xa180000020056c0,0x1000880000040000),
(0x2020004000056c0,0x880000000000),
(0x200000000000244000000000,0x800000008440000000000000),
(0x40800000000046800000000,0x60000000000000),
(0x201000000000201300000000,0x3000000000000),
(0x90900010000000000000000,0x900),
(0x200800000000247b00000000,0x63000004100000),
(0x80000000000c800000000,0x1000000000000000d00000),
(0x42014220000000000000000,0x1002000000000000),
(0x1000000000001600000000,0x100000007000000000000),
(0x28000c0000042c0,0x0),
(0x205300000000,0x800000003000000502000),
(0x400400004000,0x8400000000000000),
(0x4600045040,0x1002000000000000),
(0x4c100410440,0x40000),
(0x1080000000001a800000000,0xa0000000000000),
(0x13600000000,0x8000000000000000e0120),
(0x10000000000000000,0x10001000000000000002100),
(0x800000000044800000000,0x800000008440000000000000),
(0x1202120210000000000000000,0x2020),
(0x80000000000c800000000,0x20000000e0000000000000),
(0x4404400004040,0x2000000000000),
(0x3600000000,0x100000007000000000020),
(0x219021000040c100000000,0x1080000000000000),
(0x28000005680,0x80000000000),
(0x1440,0x801000000000),
(0x28200000000000000000000,0x800000000000a820000),
(0x142a04200000000000000000,0x0),
(0x1440,0x1100000),
(0x848400600044000,0x0),
(0x10000201100000000,0x800001010114000502100),
(0x8800a900000000000000,0x2100),
(0x2804200000081800000000,0x100001413000000000800),
(0x12800005000,0x22000000),
(0x90800000000,0x100000000000000000900),
(0x8000000000bb800000000,0xa000000a000100),
(0x920092001000000,0x2000000),
(0x2000000000156c0,0xa920),
(0x1440,0x80100000),
(0x2812000022105200,0x0),
(0x8012800000000,0x2200000000000000),
(0x5000,0x80080000),
(0x2001680,0x88040000),
(0x2840000020000000,0x2200000),
(0x8000812000000000,0x240000000000000),
(0x2000280,0x18000000),
(0x8180000020056c0,0x80000000),
(0xa8120000220056c0,0x0),
(0x12005600,0x80000000),
(0x108029000156c0,0x12000a0000000000),
(0x8c8000000480000,0x10000000),
(0x1000000000001040,0x8200000000000000),
(0x5000,0x2008000000000000),
(0x241120,0x0),
(0x800000000002840,0x4020000000000000),
(0x200000000005680,0x800000000000000),
(0x120,0x22000000),
(0x20000004280,0x202000000000),
(0x201420,0x8800000),
(0x120,0x2200000000000000)
]
private def seg1_1 : List (Nat × Nat) := [
(0x600,0x10100000000),
(0x2005680,0x8000000),
(0x20012000000520,0x10000100000000),
(0x120,0x220000000000),
(0x2800a85000000000,0x0),
(0x2001600,0x1100000),
(0x80400000808000c0,0x1030000002000000),
(0x12000000000056c0,0x11000000000000),
(0x82000000808056c0,0x11000002000000),
(0x20000005680,0x80000000000),
(0x2000001420,0x88000000000),
(0xa08180010000,0xa0000000000),
(0x600,0x1010000),
(0x600,0x8010000),
(0xc0000000c0,0x30000000000000),
(0x2000a00100000000,0x204000000000000),
(0x200000000001600,0x110000000000000),
(0x2000000420,0x480000000000),
(0x1440,0x110000000000000),
(0x2800890028001440,0x200000000000000),
(0x1120,0x8a000000),
(0x1000040810000,0xc00000000000000),
(0x8102818000000000000,0x2000),
(0x80000000000890000000000,0x100000000000000091000000),
(0x800094c000000000000,0xc01400000),
(0x2a00090820110600,0x9000000000000000),
(0x40804380000000000000,0x3000000),
(0x40810000,0xc00000000000000),
(0x600000000001600,0x800000000000000),
(0x8021000000000000,0x2000000822100000000),
(0x528042000000000000000000,0x108000000000),
(0x800a9c6000000000000,0x804401022080),
(0x20800000000069800000000,0x0),
(0x20000000000469800000000,0x4008000000000080),
(0x500550000000000000000000,0x500000000),
(0x50251000a840000000000000,0x200500000800),
(0xa002000000000000,0x10000000b00200000000),
(0x81808005440,0x80000000),
(0x1120,0x20800000),
(0x5000,0x20080000),
(0x120205120010120,0x0),
(0x202000002005200,0x80000),
(0x40014091000000000000,0x80),
(0x80800000000094800000000,0x140000000000000),
(0x2020292000000000000,0x80),
(0x4091000000000000,0x20000400300000080),
(0x1420,0x900000),
(0x20202020000000000000000,0x100000000000302000000000000),
(0x1060,0x8a00000000000000),
(0x4091000000000000,0x20000000040030080),
(0x800000000000808100000000,0x80000000000000000000880),
(0x90400000000,0x20000000b04000000000000),
(0x9000000890c0000000000000000,0x0),
(0x60200000000000000000000,0x800000000000e02000000000000),
(0x60200000000000000000000,0x100000000000702000000000000),
(0x6020000000000000000,0x8000000000000000e02000000000000),
(0x8000e020000000000000000,0xe02000000000000),
(0xd040000000000000000,0x80000000f06000000000000),
(0x242204020000000000000000,0x2000000000000000000),
(0x8000f0009000000000000000000,0xf00000000000000),
(0x120000005640,0x800000000000),
(0xa00000008005640,0x8000000080000000),
(0x80809005640,0x1000000000),
(0x1420,0x88000000000),
(0x420,0x480000000000),
(0x408100000000,0xc00000000000000),
(0x408100001620,0x800000000000000),
(0x80c100000000,0x80000000000000080400880),
(0x954000000000000,0x10000000000050800),
(0x8040954000000000000,0x0),
(0xa802000000000000,0x400000802a0040000),
(0x409100000000,0x40000004401000000000000),
(0x60016020000000000000000,0x10020000),
(0x902100000000,0x20000000221000090000000),
(0x800a956201000100000,0x80280040000),
(0x104100000000,0x200000000000010430000),
(0x100010c010c0000000000000000,0xc00000000),
(0x6020000000000000000,0x100000000000000070200000000),
(0x6000000160a0000000000000000,0x0),
(0x100090400000000000000000000,0x2000000000000000a0400000000),
(0x5600,0xa1000000),
(0x2020800a946609100100000,0x50010f0690462080),
(0x146014000000000000000000,0x6000000000),
(0x8021000000000000,0x2000000000082210000),
(0x8900000080000600,0x10000),
(0x1060,0x8a0000000000),
(0x420,0x48000000),
(0x409140011420,0x0),
(0x28800081120,0x20000000),
(0x1420,0x90000000000000),
(0x28800005120,0x20000000),
(0x8801c8000000000000,0x14000000000),
(0x100000000802100000000,0x24000000000000000000000),
(0x2800680060000000000000000,0x80040000),
(0x10410000000000000000,0x2000000000000000010430000),
(0x4021487a002e0e100000000,0x200001040a0040410432000),
(0x904000000000000,0x40000000d0400000000),
(0xa882000000000000,0x400000080280422080),
(0x282000000000000,0x80000000a0200000880),
(0x200000000000600,0x101000000000000),
(0x8002810000000000000,0x800000000000002080),
(0x104100000000,0x200001043000000000000),
(0x902100000000,0x20000009000000002210000),
(0x100150010000106100000000,0x0),
(0x15001000090e100000000,0x9080000000000000),
(0xc080f08000000000000,0x30000000000),
(0x800a8000000000000000000,0x110000009000000000000000),
(0x80408040000000000000000,0x2000000000000000a0400000000),
(0x8040b040000000000000000,0x1000000000a0400000000),
(0x1a00df000000000000000000,0x100000000000000000000),
(0x600260824000000000000000000,0x2000),
(0x224220000000000020600,0x20100000000000000010000),
(0x150010000b06100000000,0xb000000000000000),
(0x42004290000000000000,0x80),
(0x2820000000000000000,0x80000000a82000000000000),
(0x50005461000000000000,0x6000000400),
(0x81000000000281400000000,0x20040000),
(0x61200000000,0x80000000a02000000000400),
(0x1020000000001020,0x9000000000),
(0x21800080000,0x600000),
(0x8000000000008020,0x4800000000000000),
(0x808000008180,0x100000000),
(0x1040000000001040,0x801000000000),
(0x104100000000000000000000,0x100000000000000000011410000),
(0x14001460000000000000,0x600000),
(0x1b061000000000000,0xb00000600000),
(0x202000000000200,0x10100000000),
(0x608000800000000,0x800400000000),
(0x2041000100000120,0x820000000000),
(0x5040,0xa08000000000),
(0x2440204000000840,0x8000000000),
(0x202000000000200,0x14000000000),
(0x1860,0x820000000000),
(0x5040100000005040,0x800000000000),
(0xa001000000001120,0xa000000),
(0x28000004280,0x80000000000),
(0x1040000000009160,0xa000000),
(0x20000004280,0x180000000000),
(0xa50004000080840,0x1000080000000),
(0xa00100000000,0x4000000000000a0050000),
(0x500100000000,0x200000000000050030000),
(0x100450640000000000000000,0x0),
(0x10449240000000000000000,0x0),
(0x62616000000000000,0x200000000000000400),
(0xa802000000000000,0x100000000802b0000000),
(0x104100000000,0x10000001141000000000000),
(0xa802000000000000,0x400000000802e0000000),
(0x10450042e16946100000000,0x11e90b0af0020400),
(0x42a04200000000000000000,0xa00000000),
(0xa002000000000000,0x40000000e00200000000),
(0x28200000000000000000000,0x80000000000000000000a820000),
(0xa00100000000000000000000,0x4000000000000a00500000000),
(0x1a800000000,0x1000000011a8000000000000),
(0x94800000000,0x2000001400000080a0000),
(0x69800000000,0x4000000000000020c0000),
(0xa802000000000000,0x40000a00408020000),
(0xa40124000000000000000000,0x4000000000000a00400000000),
(0xa0010000000000000000,0x400000000a005000000000000),
(0x500400000000000000000000,0x2000000000007004000000000000),
(0x500400000000000000000000,0x20000000000000007004000000000000),
(0xa80200000000,0x40000a004000008020000),
(0x450040000000000000000,0x200000007000000000000000),
(0xa00100001120,0xa000000),
(0x140000000000146000000000,0x600000),
(0x100000000000146100000000,0x600400),
(0x12600240000000000000000,0x10200000000),
(0x1a800000000000000000000,0x2000000000000010a00a00000),
(0x288000000000000,0x40000028c00000000),
(0x2200240040000000000000000,0x87004000a10082000),
(0x802000008020,0x40400000),
(0x2910000008000900,0x10000000),
(0x21a00000200db80,0x10000000),
(0x80020000a0a0,0x0),
(0x4200000000004200,0x80400000),
(0x20c00042000020e0,0x0),
(0x30c10040000027e0,0x0),
(0x444004000000440,0x800000000000),
(0x2200000420,0x800000000000),
(0x8100e9002000680,0x0),
(0xa00000000000a120,0x2400000),
(0x2811201000000600,0x0),
(0x8020000000008020,0x2400000),
(0x200000000004280,0xc00000000000000),
(0xa0000000a120,0x2400000),
(0x2811a0400000a7c0,0x0),
(0x8120,0x2400000),
(0x2800680060000000000000000,0x800400000000),
(0x69800000000,0x40000020c000000000000),
(0x90800000000,0x20000090a000000000000),
(0x8000000000f9800000000,0xb00000000000000),
(0xa04000002000a040,0x40000000),
(0xa24000000000a360,0x0),
(0x80000000a9a0,0x4000000000),
(0xa00000000000a920,0xc0000000000000),
(0x200000006080000,0x8004000000000000),
(0x120216000000000000,0x20400000000),
(0x27616000000000000,0x20460041400),
(0x200060800000000,0x8004000000000000),
(0x27416000000000000,0x600400001400),
(0x1a8000000000000,0x20000010a00a00000),
(0x2800680060000000000000000,0x8004000000000000),
(0x200000000761600000000,0x6000000002041400),
(0x42005280,0x20000000),
(0x90000000000890400000000,0x80040000),
(0x10400000100,0x22000000),
(0x38c00040000010c0,0x0),
(0xa801a00000000600,0x0),
(0x890809005000,0x0),
(0xa8008808020056c0,0x200000000000000),
(0x295802005680,0x0),
(0x9180a005600,0x20000000),
(0x2120010f031000000000000,0x900302010000),
(0x40000000002c4800000000,0xc00000000002000),
(0x284800000000,0x20000000a00000002402000),
(0x208000000000f0800000000,0xd00000000000000),
(0xa00100000000000000000000,0x800000000000000000000a000),
(0x1f031000000000000,0x900000000020),
(0xb8c00818000056c0,0x1000000),
(0x8900081809005440,0x0),
(0x100000000004180,0xc00000000000000),
(0x8900800000000600,0x100000000),
(0x10c100000000,0x20000000241000010800000),
(0x104000000000100,0x22000000),
(0x1000020056c0,0x30030000000),
(0xa010a01020001440,0x0),
(0x60000,0x900000000),
(0x818000000000,0x40000000000000085800000),
(0x5001000000000000,0x20000500300000000),
(0x69202020000000000000000,0x0),
(0x440040,0x22100000000),
(0x890000000000,0x100000000000000099000000),
(0x4280,0x202000000000),
(0x8900810000005280,0x240000000000000),
(0x4022422000000000000,0x2020),
(0x20510000000000000000,0x800000050000000002000),
(0x10000004100,0x840000000000),
(0x440040,0x820000000000),
(0x18000c041c0,0x800000000000),
(0x1006000000001000,0x83000000),
(0x8000904000000000000,0x4000000000005040000),
(0x904000000000000,0x400000000000d040000),
(0x262204020000000000000000,0x0),
(0x242204020000000000000000,0x2020),
(0x5680,0x8200000),
(0x285008005680,0x200000),
(0x66804080000000000000000,0x0),
(0x4209520000000000000,0x910000000000),
(0xc800080000000000000000,0x20000000e000000000),
(0x138842180000000000000000,0x4000020005011c000000000),
(0x14400000000000000000,0x100000000000000154000000000),
(0x1004100,0x84000000),
(0x80028042c0,0x10080000000),
(0x209520000000000000,0x950000000000),
(0x80000000000ea00004080,0x1000000050800000000020),
(0x1400000000401600000000,0x40020000),
(0x16000000000000000000,0x1000000000000000000170000000000),
(0x180008200004180,0x40000000000000),
(0x600004140,0x820084000000),
(0x80a280020000000000000000,0xa00000),
(0x5001000000000000,0x20000000050030000),
(0xa021000080004680,0x1000000),
(0x1021000000014280,0x21000000),
(0xa01120011440,0x0),
(0x1006000000041000,0x1000000),
(0x908000001001680,0x80040000),
(0x5600,0x81040000),
(0x1004000400005040,0x10000000000),
(0xa023800009005680,0x0),
(0x108028000156c0,0x1200080000000000),
(0x2011000000011440,0x3000000),
(0xa003800000005000,0x800000000),
(0x2041000000010000,0x3000000),
(0xa031000156c0,0x1000000),
(0x4808c8000000000000,0x88000000000),
(0xa02200000000,0x100000001002000090002020),
(0x44a00100010040,0x3000000),
(0x6000002005600,0x81000000),
(0x100000005640,0x800000000000),
(0x1080988000000000000,0x8800000),
(0x1008988000000000000,0x8808000),
(0xa948281381000600,0x500391000800a820),
(0x44000000000040,0x820000000000),
(0x104000000000700,0x900000000),
(0x281808105000,0x0),
(0x8800881808005440,0x0),
(0x6000000441040,0x1000000),
(0x10c00000000051c0,0xb00000000000),
(0x2002000000002000,0x110000000000),
(0x180000000004180,0x40180000000000),
(0xa0110128000056c0,0x8000000),
(0x8810881008001440,0x0),
(0x90e1000000005680,0x8000000),
(0x818000008005440,0x80000000),
(0x8021800000005680,0x80000000000),
(0x8818880008005440,0x0),
(0x9a008000000056c0,0x4500000000008000),
(0x8900a08180000600,0xa0000000000),
(0x12000000000056c0,0x980000000000),
(0xab008801000056c0,0x1000000000000000),
(0x818000008081440,0x1002000000000000),
(0x2818000008105000,0x0),
(0x402c48000000000000,0xc002000),
(0x80f08000000000000,0xf000000),
(0x4210000000000000,0x400000425000000000),
(0x800100000000a02100000000,0x2020),
(0x800000000000a02300000000,0x3000000002020),
(0x204100400000000000000000,0x80000000000002000),
(0x800000005680,0xa0021000000),
(0x128000001005000,0x20800000),
(0x1a8000001005180,0x20000000),
(0x1804180,0x180000400000),
(0x4210000000000000,0x400000000042500000),
(0x4402448000000000000,0x2000),
(0x2104002e1840e700000000,0x40000040108618000ad0a000),
(0x1000000000005640,0x8000000000000000),
(0x26000000245040,0x8000000),
(0x83000000810080,0xc00000000400000),
(0x21200000000000000000000,0x40000000000000000002520000),
(0xa00100000000000000000000,0x8000000000000a000),
(0x260000000056c0,0x28000000),
(0x40104015000000000000,0x50000),
(0x80000000000890000000000,0x20000008300000000000000),
(0x41004180,0x20000000),
(0x4000009025640,0x10000),
(0x200160000000000000000000000,0x100000000001500000000000000),
(0x802180000142000000000,0x80000001e00000000000020),
(0x280220000000000000000,0x1000000000000000008020),
(0x400140214020000000000000000,0x10020000),
(0x6000000060a0000000000000000,0xa00000000),
(0x1008904060a0000000000000000,0x8c000a0e00000000),
(0x6000000005680,0x68000000),
(0x818890009005440,0x0),
(0x2818081000005000,0x0),
(0x818000000001640,0x1002000000050000),
(0x46000400000040,0x10000000000),
(0x908000001000600,0x50000),
(0x40104015000000000000,0x500000000),
(0x800c8000000000000,0x100000000000d00000),
(0x8000000000f0800000000,0xf00000000000000),
(0x408000004680000000000000000,0x6000000000),
(0xa18a80008005640,0x9002000000000000),
(0x40200000000242200000000,0x2020),
(0x8402848000000000000,0x2000),
(0x402c48000000000000,0xc0000002000),
(0xa08100005680,0xa0008400000),
(0x401440,0x8800000),
(0x8080f08000000000000,0x70000000000),
(0x212000000000000,0x400000000002520000),
(0x810281c000000000000,0x0),
(0x44000000000244800000000,0x2000),
(0x818000000000,0x40000008580000000000000),
(0x818000000000,0x100000009180000000000000),
(0xaf0888080000000000000000,0x100000000000000000),
(0x8440000000000000000,0x2000000000000000a4400000000),
(0x210421a000000000000,0x0),
(0x144000000000000000000000,0x1000000000000001540000000000000),
(0x28190000000056c0,0x1000000),
(0x6210601000004680,0x400000000000440000),
(0x800084089400000000000000000,0x804019004a400000),
(0x20c100410000,0x40000),
(0x43c0,0x8020),
(0x80208a220000000000000000,0x10f02000000000000),
(0x30310000000056c0,0x1000000),
(0x180a180000000000000000,0xa00000000000000),
(0x401000000000401500000000,0x50000),
(0x16000000000000000000,0x100000000000000170000000000),
(0x28200000000000000000000,0x8000000000008820a0000000000),
(0x10212011000056c0,0x1000000),
(0x1408140000001600000000,0x400000000000000000000000),
(0x900000000000d7c0,0x20),
(0x2012001000000000,0x110000000000),
(0x908000000005680,0x80040000),
(0x800000000000d7c0,0x20),
(0x2018201800105000,0x0),
(0x104100400f08000000000000,0x800000009f0000000000),
(0x84400400908000000000000,0x100000001900000c0000),
(0x80f08000000000000,0xf0000000000),
(0x808200000000000000000000,0x1000000000001082900000000000),
(0x1020002c10001600000000,0x60000000d0829f0002500000),
(0x800000008080,0x180000000000),
(0x20012810b0e900000000,0x409003080202d12020),
(0x100000000b06100000000,0x9040000000002020),
(0x120470600000a02100000000,0x800030f0600002020),
(0xa0c1000056c0,0xa0008000000),
(0x2100000000902100000000,0x9000000000000000),
(0xc502810000056c0,0x1000000001000000),
(0x2801000000056c0,0xb0000000000),
(0x160000000000000000000000,0x100000000001700000000000000),
(0x421000000000,0x4000000000000042500000),
(0xc61000000016c0,0x10000000000),
(0x100100000000f02100000000,0xc0002020),
(0x282920000000000000000,0x2000008200000000a00020),
(0x200000000a42200000000,0x8400000000002020),
(0x100000000f02100000000,0x90000000c0002020),
(0x46010400004140,0x0),
(0x814001800c8000000000000,0x40020000008400000000),
(0xd7c0,0x20),
(0x1021002000000600,0x210000000000),
(0xf5210000000066c0,0x810000000000),
(0x406000200000400,0x800000000000)
]
private def seg1_2 : List (Nat × Nat) := [
(0x205120010000,0x1000000),
(0x440000000000440,0x1100000),
(0x4c1000106c0,0x1040000),
(0x4908000001004100,0x20000),
(0x600000000000640,0x8200c0000000),
(0x848400400004040,0x10082000000),
(0x50018000a000,0xc0000),
(0x100000000004100,0x2008000000000000),
(0xc00000800080c0,0x5040000),
(0x100000000004100,0x8400000000000000),
(0x400000000002440,0x4020000000000000),
(0x600040040,0x820001000000),
(0x128000001004180,0x22000000),
(0x80000000a000,0x400800000000),
(0xe03100110000,0x4000000),
(0xad8500100110000,0x85000000),
(0xc4004000c0,0x20000000),
(0x10000000000e7c0,0x1000),
(0x2400000000002440,0x100000000000000),
(0x2c00080000002c0,0x800000000000),
(0x640040000000640,0x800000000000),
(0x1041000100000000,0x10200000000),
(0x600000000000600,0x80040000),
(0x40000000000e7c0,0x100000000000000),
(0x4006084800044000,0x0),
(0x800000008180,0x41000000000),
(0x142000200000,0x80140000),
(0x812180200600,0x0),
(0xc00000000046c0,0x20040000),
(0x6000000020680,0x20000000),
(0x4011000000004100,0x840000000000),
(0x1849104800000600,0x0),
(0x2851000020002640,0x80000000),
(0x28000000280,0x20040000),
(0x201100000000e7c0,0x500000000000000),
(0x81404c0004404c0,0x0),
(0x4200000000004200,0x804000000000),
(0x200200000006640,0x8400800000000000),
(0x4c0004004c0,0x40000),
(0x1a1100000000e7c0,0x2500800000000000),
(0x814000000000000,0x48000000000),
(0x401100004100,0x84000000),
(0x1834a0000040a1c0,0x40200000000),
(0x1a11a0000000e7c0,0x2500000000000000),
(0x120180200000c780,0x2040200000000000),
(0x1041010600040700,0x0),
(0x209521000000000000,0x910000000400),
(0x18000000000a1800000000,0xa00000000000000),
(0x14400000000000000000,0x1000000000000000000154000000000),
(0x1000000818000000000000000000000,0x10000000000000000000908000000000),
(0x11800000818850010000000000000000,0x0),
(0x20600020200,0x80000000),
(0x44800080000,0xc0000000),
(0x81000000000281800000000,0x2000),
(0x50005200,0x80000000),
(0x80800000000094800000000,0x1400000),
(0x100000000008120,0x50000000000000),
(0x2441204000000000,0x10000000000),
(0x100000000008120,0x240000000000000),
(0x2808280808005000,0x0),
(0xa181000080009720,0x0),
(0x200000000005620,0xc00000008000000),
(0x900000000008900,0x200000000000000),
(0x28006a180800d720,0x0),
(0x42020000c320,0x400000),
(0x120000000008120,0x200000000000000),
(0x9020000000209020,0x100000),
(0x601004180,0x2a000000),
(0x9021420600004200,0x8000000),
(0x2001200100000000,0x2040000),
(0x2000201200000000,0x1100000000000000),
(0x2041000008008900,0x2040000),
(0x200020000005280,0x800010000000000),
(0x8120,0x240000000000000),
(0x2040204000008120,0x2000000),
(0xc900,0x14020000),
(0x2041000000000000,0x3000000),
(0xc00000004410c0,0x8000000),
(0x42800200000000000000000,0x10000000000000400),
(0x18000000000a1800000000,0xa000000),
(0x41004100008120,0xa000000),
(0x2001600700005680,0x8000000),
(0x2800281808005640,0x0),
(0x421000000000,0x80400000),
(0x2001a041000000000000,0x804000000000),
(0x29802005620,0x20000),
(0x114101000000000000000000,0x114000000100),
(0x10101000000000000000000,0x1000000050114010100100),
(0x8900281808005440,0x0),
(0x81408300000080,0x40000000000000),
(0xa900000000000000,0x20000008a0000002100),
(0x80a1000080010000,0x8000000),
(0x4c0004004c0,0x820000000000),
(0x209521040000000400,0x900000010100),
(0x480000000004c800000000,0x4800000),
(0x4081000100001420,0x80000000000),
(0x8120,0x50000000000000),
(0x180600041800,0x0),
(0x4111000000004100,0xc000000),
(0x4290000042001420,0x0),
(0x22000000000420,0x8000000000000000),
(0x2000201200000000,0x140000000000000),
(0x60800000000,0x50000),
(0x60a00000d00,0x10000),
(0xc800800000,0x40020000),
(0x20800000000068800000000,0x480000000000000),
(0x60800000000,0x80040000),
(0x60800000000,0x8004000000000000),
(0x421202100000,0x400000),
(0x44000000001840,0x2000000000000),
(0x4000000005100,0x8402000000000000),
(0x2440421024000000,0x80000000),
(0x800000000021800000000,0x4000000000000000000240),
(0xc8000000c1000000000000,0x20000000e000000000),
(0x8180000000000000,0x4000000858000000000),
(0x900,0x4010000),
(0x80008200004180,0x40000000000000),
(0x8000000000008020,0x4040000000000000),
(0x4210044802000000,0x80040000),
(0x20c180008180,0x4040000),
(0x244804405000,0x0),
(0x8180,0x410000000000000),
(0x2400260804005120,0x0),
(0x8000000000008180,0x1010000000000000),
(0x2440000004008120,0x2000000),
(0x421a02100000,0x0),
(0x21880088120,0x400000),
(0x8020,0x4040000000000000),
(0x4210000080008120,0x400000),
(0x208020800005120,0x20000000),
(0x60800000900,0x30000),
(0x854000000000000,0x10000080500000040),
(0x20012051000000000000,0x40),
(0x80008180,0x4100000),
(0x20110000a0008980,0x4000000),
(0x40144000008180,0x10000000000000),
(0x100000005000,0x840000000000),
(0x2040000000002c4000000000,0xc000000),
(0x2010000000006a1000000000,0x4a000000),
(0x1a8000000000000,0x1000000a000000100),
(0x10400000000490400000000,0x48000000),
(0x8000000000f1800000400,0x1000000a000100),
(0x1200000c1a0000000000000,0x80001000480a4c0000100),
(0x100090800000000,0x1002000000000000),
(0x8012800000a1800000000,0xa000120),
(0xc8000000000a1800000000,0x1000000e00a000120),
(0x820080,0x1800000000000000),
(0xc14a1800005640,0x80000000),
(0x10000000000490400040000,0x800000008000048000000),
(0x8010800000b1800000000,0xa00a800120),
(0x201100000000000000000000,0x100000000000000000000002100),
(0x2005680,0x180000),
(0x4000000000006a1800000000,0x2000000000000000002020),
(0x20800000000060800000400,0x81000000800000000100000),
(0x12801200124000000000000,0xc0000),
(0x4000009045040,0x80000),
(0x280428040000000400,0x40000000000040000),
(0x40000000001440,0x880000000000000),
(0x100490049000000000000000000,0x4800000000000000),
(0x10400000014491400000000,0x800000000000000),
(0x12401208120000000000000,0x800400000000),
(0x290429400000000000000000,0x1000000000800400000000),
(0x102401208120000000000000,0x900400000000),
(0x28200000000000000000000,0x800000000000a82000000000000),
(0x80000000840,0x820000000000),
(0x12001e0000056c0,0x8000000),
(0x52000000000000000000,0x8000000000000005a0000000000),
(0x1000106010600000000000000000,0x600000),
(0x80000000000c800000000,0x2000000000000000e00000),
(0x600000680,0x140000000000000),
(0x1000000000001600000000,0x8000000000000000e0000),
(0x1ac00000000,0x10000000a00000000c0120),
(0x900000001080000000000000000,0x2010000820000000000),
(0x121012100200600,0x0),
(0x80208142004c800000400,0x40000000240000010a00000),
(0xa8110938000056c0,0x0),
(0x4000c0000014c0,0x800000000000000),
(0x285000005680,0x200000),
(0xa021000080204680,0x240000000000000),
(0xc1000000010000,0x300000),
(0x146b1c00004000,0x800000a000000000c2100),
(0x200109fc000056c0,0x800000000000000),
(0x40,0x820082000000),
(0x8000000000fd800000000,0xa00000001400000),
(0x8c0004008c0,0x200000),
(0x5280,0x8840000000000000),
(0xa021000080010000,0x800000),
(0x2000281000004280,0x60000000000000),
(0x2000281000005280,0x8040000000000000),
(0x8000000000008080,0x1800000000000000),
(0x4280,0x820000000000000),
(0x4001440000000000000,0x20000104200000000),
(0x8180,0x4100000),
(0x3600000000,0x80000000e000000000020),
(0x8005800580000000000000000,0x50000000000000),
(0x11001100008980,0x4000000),
(0x421042100200900,0x0),
(0x40044800000040,0x8000820000000000),
(0xf08000000000000,0x10000000000000400),
(0x3600000000,0x8000000000000000e0020),
(0x184d00400608000000000000,0x1800000c0400),
(0x80a3808280000000000000000,0xa0000000020),
(0x186508240000000000000000,0x80000000000601800000c0000),
(0x187d00000608000000000000,0x100004100603a00000c2420),
(0x8000000000bc800000000,0xa80000001400000),
(0x142084208080,0x8000000),
(0x36000000000000,0x10000000700000020),
(0x80008180,0x10100000),
(0x818000000000000000000000,0x400000000008580000000000000),
(0x8000000000fc800000000,0x5c000000a000000),
(0x2001010800005000,0x800000002020),
(0x180c180000000000000,0xc00000000000),
(0x8000000000bf800000000,0xa00000000e00100),
(0x1420,0x880000000000000),
(0x4081000000001620,0x8000000),
(0x420,0x4800000000000000),
(0x90c08000600,0x10000),
(0xa800091808005440,0x0),
(0x1420,0x8800000),
(0x244800000000,0x1000000450000000002000),
(0xa810000028001440,0x0),
(0x44800080000000000000000,0x80000000844000000000),
(0x400100000000409100000000,0x80),
(0xa021000080010000,0x2000000),
(0xa0020000000000000000,0x1000000000000000b00200000000),
(0xa011000020011440,0x0),
(0xa012000020021440,0x0),
(0x104100000000000000000000,0x1000000000000000000000011410000),
(0x41d60,0x40000000),
(0x8020,0x40400000),
(0x2000244000000000,0x8010000000000000),
(0x4000000005000,0x8008000000000000),
(0x1f0f1000000000000,0x900000000040),
(0x60c060000000000000000,0x10f06000000000000),
(0x2028b0e0000000000000000,0xb02000000000000),
(0x409040000000000000000,0x20000000b00000000000000),
(0x80820c10f4820400600,0x10f06000600010000),
(0x420000000000429000000000,0x80),
(0x206008060000000000000000,0x1800010f02904004110000),
(0xe020000000000000000,0xe02000000000000),
(0xa020a020000000000000000,0xa02000000000000),
(0x206020000000000000000,0x80000000e00000000000000),
(0x6080000000000000000,0x400000000060c000000000000),
(0x4060c0000000000000000,0x60c000000000000),
(0x30800c10fd800000000,0x10f06000600000000),
(0x3060000000000000000,0x20000010f06000000000000),
(0x10007020000000000000000,0x702000000000000),
(0x10003000b020000000000000000,0xb02000000000000),
(0x14081000000000000,0xc000000000000000000),
(0x100409040000160000000000,0xf00000000000000),
(0xa051000020010000,0x0),
(0x2051060800005920,0x800080000000),
(0x858080800000000,0x800000000000),
(0x20042801420,0x80000000000),
(0x2001a041000000000000,0x80400000),
(0x10400004920,0x0),
(0x4000000000020,0x4800000000000000),
(0x6040e0000000000000000,0x10f0e000000000000),
(0x170d1000000000000,0x600000000040),
(0x2005280000000000000,0x20000000600000000000),
(0x1440040000000000,0x801000000000),
(0x82000000000080,0x180000000000),
(0x4011001000000000,0x80200000000),
(0x2051012020010120,0x0),
(0x800280a0,0x8000000),
(0x2001000000005000,0x800000002000),
(0x400001020,0xa0000000000),
(0x40000001420,0xa0000000000),
(0xa081000080011020,0x0),
(0x18020800001460,0x8800040000000000),
(0x1020,0x208000000000),
(0x1420,0x9000000000),
(0x5000,0x8008000000000000),
(0x818080001460,0x100000),
(0x1e0d1000000000000,0x600000000080),
(0x60804080900,0x10000),
(0x1420,0x8a00000000000000),
(0x2011000000001420,0xb0000000000),
(0x20800000500,0x10100010000),
(0xa001800000000000,0x30000000000),
(0x421000009520,0x80000400000),
(0x890000001520,0x910000000000000),
(0x2441000000000000,0x30000000000),
(0x8100000089a0,0x0),
(0x8802c800000000,0x8000000000000000),
(0x18020800000000,0x8004010000000000),
(0x20515211200089a0,0x8000000000000000),
(0x1041808000008180,0x10000000000),
(0x28118180a0001660,0x0),
(0x4011818000001660,0x8000000),
(0x408100001620,0x8000000),
(0x8480000000000000000,0x20000084a000000000000),
(0x60c0000000000000000,0x60c000000000000),
(0x80000000000a91400000000,0xa0040100),
(0x70201000000000000000000,0x702000000000000),
(0x4081008000000000,0xa00000000),
(0x500000000000520100000000,0x200),
(0x204100000000,0x20000000000000000002240),
(0x281c000000000000,0x200000083000000000),
(0xa00100000000,0x400800000000000000000000),
(0x2840200000000000,0x402000000000),
(0x2848000008405000,0x0),
(0x810000000120,0x400),
(0xc028c008401120,0x0),
(0xa00200000000,0x1000000000000000b0020000),
(0xa80200000000,0x4000008020000a0040000),
(0x17051000000000000,0x70000040),
(0x80400000000085400000000,0x40),
(0x2001200000005400,0x8000010000000100),
(0x4210020000000000,0x6000000000),
(0x4011000000000900,0x84000000),
(0xa0030000d000,0x80000),
(0x400000000001440,0x102000000000000),
(0x2918000008005900,0x4000000),
(0x298000002081420,0x0),
(0x60200000000,0x80000000e02000000000000),
(0x5000000000005000,0x8020000),
(0x281000001520,0x800000),
(0x1f0f1000000000000,0xf0000080),
(0x2010201000001520,0x800000),
(0x10801a8000001080000,0x200000),
(0x50005000,0x802000000000000),
(0x880280008800,0x40000000),
(0x40804080000000000000000,0x1000000000006000300040),
(0x4810000000004a1400000000,0x204000000000000),
(0x80000000000081400000000,0x40000000404000000000400),
(0x60604020000,0x80000000),
(0x1b061000000000000,0x60b0000000),
(0x40000000000060200000000,0x10000000302000000000000),
(0x448880200008820,0x40000000),
(0x16414210400081a0,0x8020000),
(0x5040,0x208200000000),
(0x892801005680,0x0),
(0x200189a8000056c0,0x200200000000),
(0x890000000000,0x400),
(0x600001040,0x8a00000000000000),
(0x20018928000052c0,0x200000000000),
(0x400005000,0x80200000000),
(0x281081a001005680,0x80000),
(0x812800005680,0xa0020000000),
(0x280181af200056c0,0x0),
(0x1014b18852700000000,0x480e04ac0062e0120),
(0x2800000000912900000000,0x9000000000000100),
(0x284000000000000000000000,0x2000000000000002a4000000000),
(0x200228020000000000000000000,0x80000002a8000000000),
(0x820000000912900000000,0x90a0228002202120),
(0x28800000918000000000000,0x400000880020c0100),
(0x428040000000000000000000,0x80000000a8000000000),
(0x4b18002600000000,0x8000000e04ac0022e2120),
(0x22c020000000000000000000,0x20080000006ac000000000),
(0x1004b18912f00401440,0x90e06ac0023e2120),
(0x1000000012400000000,0x8000000000000000ca120),
(0x20056000000000000000000,0x800000009000000000000000),
(0xa8110128200056c0,0x0),
(0x8901800180000600,0x0),
(0xa001000620105600,0x20000001000000),
(0x2800000000912900000000,0x90000100),
(0x14069c0000000000000,0x688000000000),
(0x428000000000000000000000,0x8000000000000004a8000000000),
(0x21200000000000000000000,0x100000000000000000003120000),
(0x28800080000000000000000,0x80000000a8000000000),
(0x600004100,0x9400000000000000),
(0x6a1891270000db00,0x90e06ac000082420),
(0x2811000020100280,0x10000000),
(0x2800000000952900000000,0x90000000),
(0x80800005640,0x8080010000000000),
(0x44000400001840,0x10000000000),
(0xf00100000000,0x80000d000000000002000),
(0x281881a029005440,0x0),
(0x818000000080,0x400),
(0x520000000000000000000000,0x800000000005a000000),
(0x1200120000000000000000,0x40000000000000005200000000),
(0x810000c0810000000000000000,0xc000000000000000),
(0x2818000000005000,0xa00000),
(0x2000000000812600000000,0x102000080040000),
(0x142080008080,0x8800000),
(0x14e0000080c0,0x48000000),
(0x420080c00080c2c0,0x0),
(0x2001a0a0000052c0,0x2020),
(0x6000056c0,0x8800000000000000),
(0xf02100000000,0x800000000000000002020),
(0xc800080000000000000000,0x10000000d000000000),
(0x106a1e000000000000,0xa0000000000),
(0x8801880000000000000000,0x10014000d000000000),
(0x560012000000000000000000,0x8000000000000000000),
(0x57c0,0x20),
(0x4054000000140040,0x20000),
(0x10401440,0x10000),
(0x4280,0x20200000),
(0x2858812009005440,0x0),
(0x2096142004020080,0x0),
(0x100000001280000000000000000,0x2000000000000000000000002020),
(0x2800285000000000000000000000,0x5000000000),
(0x44004400000000000000000,0x100000000000540000000000000),
(0x1a0410000902100000000,0x9040000000002020),
(0x42a04200000042000000000,0x200000000),
(0x4011000000100000,0xc000000),
(0x40000000000244000000000,0x2000000060000000002020),
(0x42000000000952000000000,0x9100000000000000),
(0x200000000005200,0x802000000000000)
]
private def seg1_3 : List (Nat × Nat) := [
(0x2d18240008005900,0x2000000),
(0x4011000000008180,0xc000000),
(0x106a19000000000000,0x60000000),
(0x2420242004004280,0x0),
(0x1040000000001040,0x80100000),
(0x1040000000001040,0x11000000000),
(0xc00000010049c0,0x20020000),
(0x2001a020000052c0,0x2020),
(0x20088c0000156c0,0x900002120),
(0x44000000000040,0x22100000000),
(0x890000000000,0x100000009900000000000000),
(0x4202000000044680,0x8000000),
(0x4004040200044400,0x8000000),
(0x100100000000504100000000,0x40400000),
(0x1a80000000000000000,0x1000000a0000000000100),
(0x128000081c1010014c0,0x80090a0000a4a000100),
(0x1004b1ca1c1010414c0,0x90e000380a002100),
(0x100000000d0c100000000,0x9080000040400000),
(0x4000a9c1010054c0,0x90c0000a2a000100),
(0x1080f18000000000000,0x4100a000000),
(0x100000000808100000000,0x100000009080000000000000),
(0xc0090856c0,0x1a0000000),
(0x84000000000284800000000,0x2000),
(0x200000000a00200000000,0x4000000000000000e0000000),
(0x209521000000000000,0x40190000100),
(0x2001f001000000000000,0xd0000000),
(0xa121810080004680,0x0),
(0xe1808080840,0x80000000),
(0x42800209021000000000000,0x90000400),
(0x2001000000005000,0x2000),
(0x1600,0x801000000000000),
(0x400000000001440,0x8010000000000000),
(0x1040000000001040,0x1020000),
(0x10400000800091e0,0x8000000),
(0x2440421020000000,0x80040000),
(0x94008000940,0x20000),
(0x2000a002000000000000,0x40000000c00200000000),
(0x2004292000000000000,0x400200000080),
(0x402040000001440,0x10000000000),
(0x40044114000000000000,0x100),
(0x1204000000005240,0x20000000000000),
(0x904000000000000,0x200000000000b040000),
(0x8082000000000000,0x10000000908200000000),
(0x4380201140811440,0x0),
(0x451440000000000000000,0x800001148a00500002000),
(0x8000000000fd800000000,0x14000000a000000),
(0x500400000ff800810120,0x1148a0040a042000),
(0x200060800000000,0x5000000000000),
(0x6020200000600,0x800000000000),
(0x6000200000600,0x800000000000),
(0x8800000000008800,0x44000000),
(0x240824580000d180,0x8000000000000000),
(0x36404011000081a0,0x8020000),
(0x201120008980,0x4000000),
(0x8180281808805440,0x0),
(0x1020,0x2a00000000000000),
(0x188000800001020,0x220000000000),
(0x291808005d40,0x0),
(0x1440,0x11000000000),
(0x8044800008020,0x4800000000000000),
(0x1020,0x20800000),
(0x388000000005020,0x20000000),
(0xa81028001440,0x0),
(0x4281000000001420,0x80000000000),
(0xc08080000080c0,0x10000000000),
(0x602000200000000,0x10100000000),
(0x1608000006000000,0x20000),
(0x1440,0x8010000000000000),
(0x608000004005120,0x88000000),
(0x188000800000000,0x300000000000),
(0x988010800001640,0x800000000000),
(0x80a1201100000000,0x2040000),
(0x288000800001120,0x200000000000),
(0x60820002d00,0x10000),
(0x1f001000000000000,0xf00000000000),
(0x4040e0000090800000000,0x10f0e000000000000),
(0x1000000001620,0x800080000000000),
(0xa800000000002000,0x400),
(0x218000008105840,0x80000000),
(0x21888400800d840,0x0),
(0x1040000000001040,0x10200000000),
(0xc290808000001520,0x8000000),
(0x1080000000001a800000000,0xa00000),
(0x2c8008800000000,0x10000000000),
(0x82000000000080,0x18000000),
(0x988010800001420,0x0),
(0xa800800000001420,0x8000000000),
(0x4100,0x8401000000000000),
(0x818000800001420,0x8000000000),
(0x904000000000000,0x200),
(0x8900a01020001640,0x8000000),
(0x8900000008001440,0x100000),
(0x908000000000600,0x50000),
(0x5600,0x290000000000),
(0x100080000000d020,0x2000088000000000),
(0x428000800000000,0x88000000000),
(0x2408240804005000,0x0),
(0x602000000000000,0x800000000000e020000),
(0x2800a810000000000000,0x8000),
(0x80000000005e800000000,0xe0000005000000),
(0x2040000000002040,0x3000000),
(0x60204000000000000000000,0x80000000a0200000000),
(0x8900808180800600,0x0),
(0xa001a0000000d000,0x0),
(0x288000000005120,0x20000000),
(0x4210818100001560,0x8000000),
(0x608000000000000,0x50000),
(0x4290a00100001520,0x8000000),
(0x448a8102c005000,0x0),
(0x600000000001000,0x800000000000100),
(0x292000000000000,0x80000000a0200000080),
(0x2004292000000000000,0x40020080),
(0x100000000000102100000000,0x80000000821000000000000),
(0x4104010081a0000000000000,0xa0c0040000),
(0x2001200020005000,0x0),
(0x21880020000d000,0x1400000),
(0x200000000a00200000000,0x10000000b000000000000000),
(0x500100010000000400001040,0x80000402800000000),
(0x80000000000a91400000000,0xa004000000000100),
(0x1200000000201600000000,0x2004000000000000),
(0xe00120001660,0x8000000),
(0x601100000000,0x10000006000000000000100),
(0x50040000000000000000,0x200000007004000000000000),
(0x100000000f00100000000,0xf000000000000000),
(0x81000000000081a000000000,0xa00000),
(0xc00000808081c0,0x20000),
(0xa00000000000a80200000000,0x8020000),
(0x809c8000000000000,0x14008800000),
(0x200020000000a80200000000,0xf004000008020000),
(0xa801a00000005400,0x800000000),
(0x70180f1a181045040,0x8b007000000280100),
(0x90800000000000000000000,0x10000000000000000000000000900),
(0x10001500420010000000000000000,0x7004000000000000),
(0x1000050010000000000000000,0x2000000005002000000000000),
(0x500630070000000000000000,0x8b007000000000000),
(0x60200020000000000000000,0x1000000070000000000),
(0xa00630070000000000000000,0x87007000000000000),
(0x500100000000,0x200005003000000000000),
(0x940080000000940,0x200000000),
(0x630070000000000000000,0x10000008f007000000000000),
(0x8008900,0x10100000),
(0x8002000080a0,0x80000000000),
(0xc00000000081c0,0x4040000),
(0x10400000000091c0,0x4040000),
(0x812100000000,0x4000000040200000c0000100),
(0x400451040000408100000000,0x1080000000000100),
(0x8040914000000000000,0x100),
(0x16020000000000000000,0x400001002000006040000),
(0x8000818000001460,0x10000000000000),
(0x402818180800d00,0x0),
(0xee16f18100a01d20,0x1161080260040000),
(0x1000000ee96a0c102800000,0xf0e60042200),
(0x2000602000000000000,0x1000000050200000000),
(0x1045184ac02b02100000000,0x1011a00f0e00002200),
(0x4000602000000000000,0x1000000030200000000),
(0xa00a00000005060,0x800000000),
(0x818a80008005440,0x1002000000000000),
(0x10000000000890000000000,0x100000009000000018000000),
(0x4a00188005640,0x80000),
(0x8908a81008005640,0x0),
(0x5060,0x0),
(0x8000800001520,0x8800200000000000),
(0x20000001600,0x11000000000),
(0xc800005420,0x80100000),
(0x800000000d520,0x8000200000000000),
(0x4280000000808120,0x400000),
(0x4280a80020c01520,0x30000000000),
(0x4282028000000000,0x800000000),
(0x1020,0x8a0000000000),
(0x600060a000000000000,0xa0000),
(0x200068a000200000000,0x48000080000),
(0x800000008120,0x24000000000),
(0x1220160000000000000000,0x2004000000000000),
(0xc900000000,0x10000000000000000000c0),
(0x1100000000f03100000000,0x9000000000000000),
(0x60220410000000000000000,0x4000000002047060400000000),
(0x1020,0x2080000000000000),
(0x90400040000000000000000,0x20000000b0000000000),
(0x90400000000000000000000,0x20000000000000000000b0400000000),
(0x4080608060000000000000000,0x80200000000),
(0xc0e00060000000000000000,0x1020000000f0e00000000),
(0x80e00060000000000000000,0x1020000000f0e00000000),
(0xa0606020000000000000000,0x1000000000f0600000000),
(0xa0602060000000000000000,0x1000000000f0600000000),
(0xb06120000000,0x20000009000000002200000),
(0x40664070000000000000000,0x8f007000000000000),
(0xa05120010000,0x0),
(0x400100000000509100000000,0x0),
(0x2c002c000808120,0x0),
(0x800000008120,0x5000000000),
(0x100492049200000000000000000,0x0),
(0x284800000000d420,0x40000000),
(0x2818000000005420,0x800000),
(0x2080688000000000000,0x4800000),
(0x2020682000000000000,0x4800000),
(0x420000000000528000000000,0x10800000),
(0xa00200000000,0x40000000e002000000000000),
(0x2080298000000000000,0x80),
(0x290029002001420,0x0),
(0x20000000000429200000000,0x4002000000000080),
(0x800000008020,0x404000000000),
(0x5100,0xa40000000000),
(0x4000000001020,0x90000000000000),
(0x800000000d9a0,0x8000200000000040),
(0x285028008120,0x0),
(0x61800000000d1a0,0x20000000),
(0x880408008800,0x4000000),
(0x400140910000000000000000,0x90000000000000),
(0x85400000000,0x100000805000000000040),
(0x60aa05122008980,0x0),
(0x218a0012200d980,0x4000000),
(0x648a8412000d9a0,0x800010000000000),
(0x5100,0xa400000000000000),
(0x24000000001120,0x0),
(0x16004210040081a0,0x400000),
(0x688a0002000d9a0,0x800010100000000),
(0x200000000060200000000,0x10000000000000007000000),
(0x600260000001600000000,0x30000000000000),
(0x2c40204000000000,0x8000000000),
(0x640064004008120,0x0),
(0x2080698000000000000,0x0),
(0x80f98000000000000,0xb000000),
(0x2041a0000000a9a0,0x0),
(0x200000005020,0x8000000000000000),
(0xa00520000000900,0xa400000000000000),
(0x288520000001120,0x20000000),
(0xb0400040000000000000000,0xb0400000000),
(0xa42a000000c1042000000000,0x80000000a80680000),
(0xa42a00040be8042002000180,0x1000000040b8e88690000),
(0xc00600020000000000000000,0x8c006000c80084000),
(0xa006c0070000000000000000,0x8d007000000000000),
(0x2006c0070000000000000000,0x8f007000000000000),
(0x4210000000000000,0x80400000),
(0x4818401000000000,0x80a00000),
(0x288500100001120,0x800000020000000),
(0x808100000000,0x400008085000000000000),
(0x200224020000f00100000000,0xd000000000000400),
(0x2002a4120000000000000000,0x0),
(0x22600220000000000000000,0x1000000000f0600000000),
(0x2081200000000000000000,0x300000009000000000000000),
(0x6c0200000902100000000,0x2000000890000f0620280200),
(0x2206e0620900000000000900,0x1000080400f0600010000),
(0x1001000050610000000000000000,0x0),
(0x1808250610000000000000000,0x9082000000000000),
(0x2606fd610000000000040900,0x1000090c3020400010240),
(0x4f9640900000000000900,0x100009000000000010000),
(0x4618144006000120,0x20000000),
(0x4218000002100000,0x20000000),
(0x144004000000,0x80100000),
(0x208a0000000b9a0,0x8000000000004040),
(0x2618264002008180,0x8000000020000000),
(0x200421000000000,0x8040000000000000),
(0x200000020,0x8a0000000000),
(0x6209601802000000,0x8000010020000000),
(0x220820000280b9a0,0x8000810020000000),
(0x208524002008180,0x8400800020000000),
(0x220831000280b9a0,0x8000880020000000)
]
private def seg1 : List (Nat × Nat) := seg1_0 ++ seg1_1 ++ seg1_2 ++ seg1_3
private def seg2_0 : List (Nat × Nat) := [
(0x9080000,0x300000000),
(0x5000,0x800800000000),
(0x9080000,0x1002000000000000),
(0x1004000000005040,0x2000000000000),
(0xa00100000000,0x80000000000000000a000),
(0x81200000,0x240000000000000),
(0x1209520000000000000,0x940000000000),
(0x1004000600005040,0x0),
(0x6000000000000,0x900000000),
(0xc000c0,0x3000000000),
(0x104000c010c0,0x40000000000),
(0x100000005200,0x6000000000),
(0x810081a0000000000000,0xa000000000),
(0x100000001040,0x820000000000),
(0x81008920000000000000,0x820),
(0x1208128000000000000,0x8000),
(0x219021000000000000,0x90000000),
(0x80000000000890000000000,0x1000000000000000008100),
(0x280000000004280,0x40000000000000),
(0x80808180000012800000000,0x120),
(0x2000008229180080,0x1000000000000000),
(0x400000000012400000000,0x1000000000000000000120),
(0x10809880000000000000000,0x880000000000000),
(0x8001800100000000,0x1a00200000000000),
(0x124000000000000,0x220000000000),
(0x20130000000000000000,0x2000000000000000032020),
(0x802000000000812100000000,0x100),
(0xa006800200000000,0x20000000000),
(0xf00100000000,0x100000000000000d0002100),
(0xa9c6812100005600,0x22000009044a920),
(0x0,0x300),
(0x0,0x500),
(0x0,0xa00),
(0x0,0xc00),
(0x0,0x3000),
(0x0,0x9000),
(0x0,0x6000),
(0x0,0xc000),
(0x0,0x8040),
(0x0,0x480),
(0x0,0x1100),
(0x0,0x8400),
(0x0,0x90000000000000000),
(0x0,0x1010000000000000100),
(0x0,0x2010000000000000200),
(0x0,0x4010000000000000400),
(0x0,0x8010000000000000800),
(0x0,0x20080000000000002000),
(0x0,0x40080000000000004000),
(0x0,0x80080000000000008000),
(0x0,0x300000000000000020),
(0x0,0x1100000000000000100),
(0x0,0x80100000000000008000),
(0x0,0x900000000000000000000),
(0x0,0x10100000000000000000100),
(0x0,0x80100000000000000000800),
(0x0,0x100800000000000000001000),
(0x0,0x200800000000000000002000),
(0x0,0x400800000000000000004000),
(0x0,0x800800000000000000008000),
(0x0,0x3000000000000000000020),
(0x0,0x11000000000000000000100),
(0x0,0x41000000000000000000400),
(0x0,0x101000000000000000001000),
(0x0,0x801000000000000000008000),
(0x0,0x9000000000000000000000000),
(0x0,0x4008000000000000000000004000),
(0x0,0x8008000000000000000000008000),
(0x0,0x30000000000000000000000020),
(0x0,0x110000000000000000000000100),
(0x0,0x20080000000000000000000000002000),
(0x260020,0x0),
(0x2820280,0x0),
(0x80828080,0x0),
(0x6020600,0x0),
(0x24022400,0x0),
(0xa002a000,0x0),
(0x8440840,0x0),
(0x10441040,0x0),
(0x9040900,0x0),
(0x50045000,0x0),
(0x2600000020,0x0),
(0x28200000280,0x0),
(0x60200000600,0x0),
(0x240200002400,0x0),
(0x84400000840,0x0),
(0x104400001040,0x0),
(0x90400000900,0x0),
(0x410400004100,0x0),
(0x500400005000,0x0),
(0x26000000000020,0x0),
(0x282000000000280,0x0),
(0x8082000000008080,0x0),
(0x2402000000002400,0x0),
(0xa00200000000a000,0x0),
(0x844000000000840,0x0),
(0x1044000000001040,0x0),
(0x904000000000900,0x0),
(0x4104000000004100,0x0),
(0x5004000000005000,0x0),
(0x600060000,0x0),
(0x8200820080,0x0),
(0x20202020200,0x0),
(0x40204020400,0x0),
(0x200220022000,0x0),
(0x4400440040,0x0),
(0x10401040100,0x0),
(0x80408040800,0x0),
(0x100410041000,0x0),
(0x6000000060000,0x0),
(0x402000004020400,0x0),
(0x2002000020022000,0x0),
(0x8002000080028000,0x0),
(0x44000000440040,0x0),
(0x104000001040100,0x0),
(0x804000008040800,0x0),
(0x1004000010041000,0x0),
(0x6000600000000,0x0),
(0x82008200000080,0x0),
(0x202020200000200,0x0),
(0x402040200000400,0x0),
(0x2002200200002000,0x0),
(0x8002800200008000,0x0),
(0x44004400000040,0x0),
(0x804080400000800,0x0),
(0x1004100400001000,0x0),
(0x4004400400004000,0x0),
(0x2000200020000,0x0),
(0x4000400040000,0x0),
(0xa0a1800100000000,0x0),
(0x10045040,0x20000),
(0xa021800100004280,0x0),
(0x4000008140000,0x1080000000000000),
(0x90c0600,0x100000000),
(0x8000004280,0x6000000000),
(0x42800000000000000000,0x200000006280000000000000),
(0x100400005040,0x800000000000),
(0x6001f001000000000000,0x900000000000),
(0x1021000000000000,0x8000000180000000820),
(0x8120000000000000,0x100000000000008120),
(0x20600,0x50000),
(0xc00000000000c0,0x300000),
(0x120110000000000000000,0x2000000000000000002020),
(0x20130000000000000000,0x2000000003000000002020),
(0x281000000000,0x2000000000000000002820),
(0x9021000000000000,0x8000000900000000820),
(0x809180000060800000000,0xe00000000000100),
(0x219021000000000000,0x900000000000),
(0x802081220000000000000000,0x102000000000000),
(0x1100000000000000000,0x10302000302010100),
(0x5000000010045040,0x200000),
(0xc0008202c0,0x200000),
(0x1209521000000000000,0x900004010000),
(0x6100400005000,0x80000000000),
(0x1044904000000000000,0x480000000000),
(0x200000000000280,0x1800000000000000),
(0x280000000c042c0,0x0),
(0x8080918000000000000,0x100),
(0x202000600000680,0x0),
(0x2020680,0x40000),
(0x8180000000000000,0x100000009000008100),
(0x1008988000000000000,0x88000008000),
(0x202000000060680,0x0),
(0x6a10000000000000,0x10000000a0048002100),
(0x18000000000c18000000000,0xc0000000),
(0x40804080,0xc0000000000),
(0x4000040444040,0x2000000000000),
(0x160000000000000000000000,0x80000000a001c000000),
(0x800a918000000000000,0xa100),
(0x5000,0x200800000000),
(0x100400065040,0x0),
(0x600,0x80100000000),
(0x2005200,0xa0000),
(0x2020004000056c0,0x880000000000),
(0x40800000000046800000000,0x60000000000000),
(0x201000000000201300000000,0x3000000000000),
(0x80000000000c800000000,0x1000000000000000d00000),
(0x28000c0000042c0,0x0),
(0x4600045040,0x1002000000000000),
(0x80000000000c800000000,0x20000000e0000000000000),
(0x4404400004040,0x2000000000000),
(0x219021000040c100000000,0x1080000000000000),
(0x1440,0x801000000000),
(0x142a04200000000000000000,0x0),
(0x1440,0x1100000),
(0x848400600044000,0x0),
(0x10000201100000000,0x800001010114000502100),
(0x8800a900000000000000,0x2100),
(0x12800005000,0x22000000),
(0x90800000000,0x100000000000000000900),
(0x920092001000000,0x2000000),
(0x1440,0x80100000),
(0x8012800000000,0x2200000000000000),
(0x5000,0x80080000),
(0x8000812000000000,0x240000000000000),
(0x2000280,0x18000000),
(0x8180000020056c0,0x80000000),
(0x12005600,0x80000000),
(0x5000,0x2008000000000000),
(0x800000000002840,0x4020000000000000),
(0x200000000005680,0x800000000000000),
(0x20000004280,0x202000000000),
(0x600,0x10100000000),
(0x2005680,0x8000000),
(0x12000000000056c0,0x11000000000000),
(0x20000005680,0x80000000000),
(0xa08180010000,0xa0000000000),
(0x600,0x1010000),
(0x600,0x8010000),
(0xc0000000c0,0x30000000000000),
(0x1440,0x110000000000000),
(0x1000040810000,0xc00000000000000),
(0x40810000,0xc00000000000000),
(0x528042000000000000000000,0x108000000000),
(0x20800000000069800000000,0x0),
(0x500550000000000000000000,0x500000000),
(0xa002000000000000,0x10000000b00200000000),
(0x81808005440,0x80000000),
(0x5000,0x20080000),
(0x20202020000000000000000,0x100000000000302000000000000),
(0x8000e020000000000000000,0xe02000000000000),
(0xd040000000000000000,0x80000000f06000000000000),
(0x242204020000000000000000,0x2000000000000000000),
(0x8000f0009000000000000000000,0xf00000000000000),
(0x120000005640,0x800000000000),
(0x408100000000,0xc00000000000000),
(0xa802000000000000,0x400000802a0040000),
(0x409100000000,0x40000004401000000000000),
(0x5600,0xa1000000),
(0x146014000000000000000000,0x6000000000),
(0x8900000080000600,0x10000),
(0x904000000000000,0x40000000d0400000000),
(0x2820000000000000000,0x80000000a82000000000000),
(0x21800080000,0x600000),
(0x1040000000001040,0x801000000000),
(0x5040,0xa08000000000),
(0x20000004280,0x180000000000),
(0x100450640000000000000000,0x0),
(0xa802000000000000,0x100000000802b0000000),
(0xa802000000000000,0x400000000802e0000000),
(0xa002000000000000,0x40000000e00200000000),
(0xa00100000000000000000000,0x4000000000000a00500000000),
(0x1a800000000,0x1000000011a8000000000000),
(0x69800000000,0x4000000000000020c0000),
(0xa802000000000000,0x40000a00408020000),
(0x8100e9002000680,0x0),
(0x69800000000,0x40000020c000000000000),
(0x90800000000,0x20000090a000000000000),
(0xa04000002000a040,0x40000000),
(0x42005280,0x20000000),
(0x38c00040000010c0,0x0),
(0x890809005000,0x0),
(0xa8008808020056c0,0x200000000000000),
(0xa00100000000000000000000,0x800000000000000000000a000),
(0x1f031000000000000,0x900000000020),
(0xb8c00818000056c0,0x1000000),
(0x8900081809005440,0x0),
(0x100000000004180,0xc00000000000000),
(0x8900800000000600,0x100000000),
(0x10c100000000,0x20000000241000010800000),
(0x104000000000100,0x22000000),
(0x60000,0x900000000),
(0x5001000000000000,0x20000500300000000),
(0x440040,0x22100000000),
(0x4280,0x202000000000),
(0x4022422000000000000,0x2020),
(0x20510000000000000000,0x800000050000000002000),
(0x10000004100,0x840000000000),
(0x18000c041c0,0x800000000000),
(0x904000000000000,0x400000000000d040000),
(0x242204020000000000000000,0x2020),
(0x5680,0x8200000),
(0x285008005680,0x200000),
(0xc800080000000000000000,0x20000000e000000000),
(0x14400000000000000000,0x100000000000000154000000000),
(0x80028042c0,0x10080000000),
(0x209520000000000000,0x950000000000),
(0x180008200004180,0x40000000000000),
(0x1021000000014280,0x21000000),
(0xa01120011440,0x0),
(0x1006000000041000,0x1000000),
(0x1004000400005040,0x10000000000),
(0xa023800009005680,0x0),
(0x2011000000011440,0x3000000),
(0x2041000000010000,0x3000000),
(0xa031000156c0,0x1000000),
(0xa02200000000,0x100000001002000090002020),
(0x100000005640,0x800000000000),
(0x1008988000000000000,0x8808000),
(0xa948281381000600,0x500391000800a820),
(0x44000000000040,0x820000000000),
(0x281808105000,0x0),
(0x8800881808005440,0x0),
(0x10c00000000051c0,0xb00000000000),
(0x2002000000002000,0x110000000000),
(0x180000000004180,0x40180000000000),
(0xa0110128000056c0,0x8000000),
(0x90e1000000005680,0x8000000),
(0x818000008005440,0x80000000),
(0x8021800000005680,0x80000000000),
(0x8818880008005440,0x0),
(0x9a008000000056c0,0x4500000000008000),
(0x8900a08180000600,0xa0000000000),
(0x12000000000056c0,0x980000000000),
(0xab008801000056c0,0x1000000000000000),
(0x2818000008105000,0x0),
(0x800000000000a02300000000,0x3000000002020),
(0x800000005680,0xa0021000000),
(0x4402448000000000000,0x2000),
(0x2104002e1840e700000000,0x40000040108618000ad0a000),
(0x26000000245040,0x8000000),
(0xa00100000000000000000000,0x8000000000000a000),
(0x41004180,0x20000000),
(0x2818081000005000,0x0),
(0x800c8000000000000,0x100000000000d00000),
(0x8000000000f0800000000,0xf00000000000000),
(0x40200000000242200000000,0x2020),
(0x8402848000000000000,0x2000),
(0x402c48000000000000,0xc0000002000),
(0xa08100005680,0xa0008400000),
(0x401440,0x8800000),
(0x20c100410000,0x40000),
(0x80208a220000000000000000,0x10f02000000000000),
(0x30310000000056c0,0x1000000),
(0x180a180000000000000000,0xa00000000000000),
(0x2012001000000000,0x110000000000),
(0x908000000005680,0x80040000),
(0x2018201800105000,0x0),
(0x800000008080,0x180000000000),
(0xa0c1000056c0,0xa0008000000),
(0xf5210000000066c0,0x810000000000),
(0x406000200000400,0x800000000000),
(0x205120010000,0x1000000),
(0x100000000004100,0x2008000000000000),
(0x400000000002440,0x4020000000000000),
(0x600040040,0x820001000000),
(0x128000001004180,0x22000000),
(0xe03100110000,0x4000000),
(0xc4004000c0,0x20000000),
(0x2400000000002440,0x100000000000000),
(0xc00000000046c0,0x20040000),
(0x6000000020680,0x20000000),
(0x4011000000004100,0x840000000000),
(0x4c0004004c0,0x40000),
(0x401100004100,0x84000000),
(0x18000000000a1800000000,0xa00000000000000),
(0x14400000000000000000,0x1000000000000000000154000000000),
(0x1000000818000000000000000000000,0x10000000000000000000908000000000),
(0x20600020200,0x80000000),
(0x81000000000281800000000,0x2000),
(0x50005200,0x80000000),
(0x2808280808005000,0x0),
(0x9021420600004200,0x8000000),
(0x200020000005280,0x800010000000000),
(0x2041000000000000,0x3000000),
(0x42800200000000000000000,0x10000000000000400),
(0x18000000000a1800000000,0xa000000),
(0x2001600700005680,0x8000000),
(0x2800281808005640,0x0),
(0x421000000000,0x80400000),
(0x114101000000000000000000,0x114000000100),
(0x10101000000000000000000,0x1000000050114010100100),
(0x8900281808005440,0x0),
(0xa900000000000000,0x20000008a0000002100),
(0x80a1000080010000,0x8000000),
(0x4c0004004c0,0x820000000000),
(0x209521040000000400,0x900000010100),
(0x480000000004c800000000,0x4800000),
(0x180600041800,0x0),
(0x4111000000004100,0xc000000),
(0x60800000000,0x50000),
(0x60a00000d00,0x10000),
(0x60800000000,0x80040000),
(0x421202100000,0x400000),
(0x8180000000000000,0x4000000858000000000),
(0x900,0x4010000),
(0x80008200004180,0x40000000000000),
(0x8180,0x410000000000000),
(0x421a02100000,0x0),
(0x8020,0x4040000000000000),
(0x60800000900,0x30000),
(0x100000005000,0x840000000000),
(0x10400000000490400000000,0x48000000),
(0x1200000c1a0000000000000,0x80001000480a4c0000100),
(0x100090800000000,0x1002000000000000),
(0x8012800000a1800000000,0xa000120),
(0xc8000000000a1800000000,0x1000000e00a000120),
(0xc14a1800005640,0x80000000),
(0x10000000000490400040000,0x800000008000048000000),
(0x8010800000b1800000000,0xa00a800120),
(0x2005680,0x180000),
(0x4000009045040,0x80000),
(0x40000000001440,0x880000000000000),
(0x10400000014491400000000,0x800000000000000),
(0x12401208120000000000000,0x800400000000),
(0x290429400000000000000000,0x1000000000800400000000),
(0x102401208120000000000000,0x900400000000),
(0x28200000000000000000000,0x800000000000a82000000000000),
(0x80000000840,0x820000000000),
(0x12001e0000056c0,0x8000000)
]
private def seg2_1 : List (Nat × Nat) := [
(0x52000000000000000000,0x8000000000000005a0000000000),
(0x80000000000c800000000,0x2000000000000000e00000),
(0x600000680,0x140000000000000),
(0x1000000000001600000000,0x8000000000000000e0000),
(0x1ac00000000,0x10000000a00000000c0120),
(0x121012100200600,0x0),
(0x80208142004c800000400,0x40000000240000010a00000),
(0xa8110938000056c0,0x0),
(0x4000c0000014c0,0x800000000000000),
(0x285000005680,0x200000),
(0xa021000080204680,0x240000000000000),
(0x200109fc000056c0,0x800000000000000),
(0x40,0x820082000000),
(0x8000000000008080,0x1800000000000000),
(0x4280,0x820000000000000),
(0x4001440000000000000,0x20000104200000000),
(0x8180,0x4100000),
(0x8000000000bc800000000,0xa80000001400000),
(0x180c180000000000000,0xc00000000000),
(0x8000000000bf800000000,0xa00000000e00100),
(0xa800091808005440,0x0),
(0x244800000000,0x1000000450000000002000),
(0x44800080000000000000000,0x80000000844000000000),
(0xa021000080010000,0x2000000),
(0xa011000020011440,0x0),
(0xa012000020021440,0x0),
(0x409040000000000000000,0x20000000b00000000000000),
(0xe020000000000000000,0xe02000000000000),
(0x4060c0000000000000000,0x60c000000000000),
(0x3060000000000000000,0x20000010f06000000000000),
(0x10003000b020000000000000000,0xb02000000000000),
(0xa051000020010000,0x0),
(0x2001a041000000000000,0x80400000),
(0x82000000000080,0x180000000000),
(0x4011001000000000,0x80200000000),
(0x2001000000005000,0x800000002000),
(0x20800000500,0x10100010000),
(0xa001800000000000,0x30000000000),
(0x60c0000000000000000,0x60c000000000000),
(0x80000000000a91400000000,0xa0040100),
(0xa00200000000,0x1000000000000000b0020000),
(0xa80200000000,0x4000008020000a0040000),
(0x4210020000000000,0x6000000000),
(0x4011000000000900,0x84000000),
(0x400000000001440,0x102000000000000),
(0x2918000008005900,0x4000000),
(0x60200000000,0x80000000e02000000000000),
(0x5000000000005000,0x8020000),
(0x50005000,0x802000000000000),
(0x1b061000000000000,0x60b0000000),
(0x40000000000060200000000,0x10000000302000000000000),
(0x5040,0x208200000000),
(0x890000000000,0x400),
(0x400005000,0x80200000000),
(0x812800005680,0xa0020000000),
(0x280181af200056c0,0x0),
(0xa8110128200056c0,0x0),
(0xa001000620105600,0x20000001000000),
(0x2800000000912900000000,0x90000100),
(0x520000000000000000000000,0x800000000005a000000),
(0xc800080000000000000000,0x10000000d000000000),
(0x10401440,0x10000),
(0x4280,0x20200000),
(0x4011000000100000,0xc000000),
(0x1040000000001040,0x11000000000),
(0x1a80000000000000000,0x1000000a0000000000100),
(0xc0090856c0,0x1a0000000),
(0x200000000a00200000000,0x4000000000000000e0000000),
(0x209521000000000000,0x40190000100),
(0xa121810080004680,0x0),
(0x42800209021000000000000,0x90000400),
(0x2001000000005000,0x2000),
(0x94008000940,0x20000),
(0x402040000001440,0x10000000000),
(0x40044114000000000000,0x100),
(0x904000000000000,0x200000000000b040000),
(0x8082000000000000,0x10000000908200000000),
(0x4380201140811440,0x0),
(0x8000000000fd800000000,0x14000000a000000),
(0x200060800000000,0x5000000000000),
(0x6020200000600,0x800000000000),
(0x6000200000600,0x800000000000),
(0x8180281808805440,0x0),
(0x291808005d40,0x0),
(0x1440,0x11000000000),
(0xa81028001440,0x0),
(0x1608000006000000,0x20000),
(0x188000800000000,0x300000000000),
(0x80a1201100000000,0x2040000),
(0x60820002d00,0x10000),
(0x1f001000000000000,0xf00000000000),
(0x1080000000001a800000000,0xa00000),
(0x82000000000080,0x18000000),
(0x904000000000000,0x200),
(0x8900a01020001640,0x8000000),
(0x428000800000000,0x88000000000),
(0x2800a810000000000000,0x8000),
(0x60204000000000000000000,0x80000000a0200000000),
(0x608000000000000,0x50000),
(0x4104010081a0000000000000,0xa0c0040000),
(0x2001200020005000,0x0),
(0x601100000000,0x10000006000000000000100),
(0x809c8000000000000,0x14008800000),
(0xa801a00000005400,0x800000000),
(0x940080000000940,0x200000000),
(0x812100000000,0x4000000040200000c0000100),
(0x400451040000408100000000,0x1080000000000100),
(0x8040914000000000000,0x100),
(0x402818180800d00,0x0),
(0x8908a81008005640,0x0),
(0xa05120010000,0x0),
(0x420000000000528000000000,0x10800000),
(0x5100,0xa40000000000),
(0x400140910000000000000000,0x90000000000000),
(0x4210000000000000,0x80400000),
(0x900,0x2010000),
(0x200000002400,0x80100000000),
(0x4218021000000000,0x800000000000),
(0x100000000500100000000,0x200000000000000070000000),
(0x4403440000000000000,0x30000000),
(0x606000002020000,0x800000),
(0x40015081000000000000,0x108000000000),
(0x280000002800,0xa0000000000000),
(0x1602000000000000,0x40000100206040000),
(0x218020000000000,0x900000000000),
(0x418801800000,0x20000000),
(0x20002440,0xc0000000),
(0x44000000000040,0x82000000),
(0x100c1000000000000,0x20000000e000000000),
(0x10000000000090400000000,0x4000000000000000c040000),
(0x1004000000001000,0x20080000),
(0x8001880000,0x100200000000),
(0xc0c100810000,0x0),
(0x411440040000000000000000,0x100),
(0x2840284020000000000000000,0x84000000),
(0x400100000000409100000000,0x900000),
(0xc00000004014c0,0x8000000),
(0x608000020002d00,0x10000),
(0x400000000002440,0x1100000000000000),
(0x100400001000,0x20800000),
(0x8200000080,0x1800000000000000),
(0x542100001400,0x21000000),
(0x118011800081440,0x0),
(0x10000000004a1900000000,0xa00000000004000),
(0x8480000000000000000,0x20000000000000042080a0000),
(0x60800000000,0x4000000000000060c0000),
(0x6010000000006a1000000000,0xa00000000000000),
(0x408000000000438000000000,0x300000000000000),
(0x4000000000806b9000000080,0xb00000020100000),
(0x102400000000000000000000,0x8000000000000010a400000000),
(0x980142001000980,0x0),
(0x210021000000000,0x1400000),
(0x288000000000000,0x20040000),
(0x180a18000000000000,0xa0000000000),
(0x212000002041040,0x21000000),
(0x2051200100000000,0x800000000000),
(0x1c00080000001c0,0x200000000),
(0x10000000006a1800000000,0xa00000022004000),
(0x4091000000000000,0x80000009000004000),
(0x508000000000f0800000000,0xa00000000000000),
(0x418041800088180,0x0),
(0x4010000000006a1000000000,0x2a00000000000000),
(0x4402040000024c0,0x4080000000000),
(0x408000000000418100000000,0x100),
(0x82004414c0,0x8000000),
(0xc100411440,0x8000000),
(0x142000000000,0x80000014a0000000000000),
(0x44914000000000000,0x48000100),
(0x4a00108005640,0x80000),
(0x46a00120005640,0x1000000),
(0xc00000000000c0,0x3000000000),
(0xf0800000000,0x100000a00000000000100),
(0x10000000006a1000000000,0x6a00000000000000),
(0x1420000000000000,0x88000000000),
(0x428800000000,0x20040000),
(0xc00000000010c0,0x8a0000000000),
(0x5001000000000000,0x8020000),
(0x288200600022000,0x0),
(0x288000008000900,0x30000000),
(0x288280408002800,0x0),
(0x600160a000000000000,0x0),
(0x5200020000000000,0x80200000000),
(0x2100000000902100000000,0x90000000),
(0x180000000000180,0x30000000),
(0x6000000001040,0x8a0000000000),
(0x100000000f03100000000,0xf0000020),
(0x1104028800001100,0x20000000),
(0x2840,0x4020000000000000),
(0x5000000000005000,0x80200000000),
(0x56182000000079c0,0x44080000000000),
(0x5400280000005dc0,0x4200000000),
(0x42000000000142200000000,0x1002000000000000),
(0x95c2000000056c0,0xa0000000000),
(0xc800804080,0x1c0000000000),
(0x5000,0x300000000002000),
(0xa00120000000,0x4040000),
(0xc00000000010c0,0x8a000000),
(0x4080000000004080,0xc0000000000),
(0x4000001440,0x88000000000),
(0x12400040000000000000000,0x100000000000000120),
(0xa00100015000,0x80000),
(0x4914000000000000,0x800004800000c0100),
(0x800004b1c20d900000000,0xc04a00000c2120),
(0x4806000000044800,0x0),
(0x2848000000000000,0x20000084200002000),
(0x144510400000000000000000,0x0),
(0x8180,0x41000000000),
(0x428002000000,0xc000000),
(0x500100000000,0x8020000),
(0x4a8040000000000000000000,0x4a8000000000),
(0x288110400001100,0x20000000),
(0x2804000008002800,0x2000000),
(0x900000000000900,0x10020000),
(0x2006000000022000,0x2000000),
(0x40118120000055c0,0x8020000),
(0x4010400005900,0x1000000000000000),
(0x106a10000000000000,0x6a0000000000),
(0x8600020080,0x4000000),
(0x2080608040000000400,0x40000000000040000),
(0x20022480,0x180000040000),
(0x20480,0x580000040000),
(0x2800000000002800,0xa00000),
(0x20200000680,0x80000000000),
(0x58040000be00,0x1400a000000),
(0x1004000000001000,0x200800000000),
(0xa000,0x10080000),
(0x40104214000000000000,0x2040000),
(0x5600000002000080,0x180008000000),
(0x228020,0x2000000),
(0x401400002002a440,0x2000000),
(0x408000000000438000000000,0x3000000),
(0x1c0008001c0,0x2000000),
(0x1004000000001000,0x208000000000),
(0x501401880004b440,0xa000000),
(0x1000,0x8000000000000000),
(0xc180018000000000,0x800000000),
(0x20000000a000,0x100800000000),
(0xa810280000000000,0x100000000000),
(0x104010005240,0x80000000),
(0xa880a00000006dc0,0x4020000000000),
(0x900,0x20100000000),
(0x528102100005000,0x20800000),
(0x83a8300100007dc0,0x4020000000000),
(0x81a08000000041c0,0x1a0000000000),
(0x8010200000001100,0x1004020000000000),
(0x600,0x101000000000000),
(0x600000000000000,0x800000000000100),
(0x900,0x401000000000000),
(0x1600000000000000,0x100),
(0xa000,0x100800000000),
(0xa00100000000,0x204000000000000),
(0x812000000000,0x240000000000000),
(0x4280,0x2020000000000000),
(0xa000,0x400800000000),
(0x1041000000000000,0x10200000000),
(0x8180,0x1010000000000000),
(0x90800000000,0x1002000000000000),
(0x60800000000,0x5000000000000),
(0x4280000000000000,0x82000000000),
(0x421000000000,0x600000),
(0x201100000000,0x10000000000000000002100),
(0x8180,0x10100000),
(0x90c000000000400,0x10000),
(0x102100000000,0xa020000),
(0x1680,0x88040000),
(0xc740,0x20),
(0x60800080900,0x10000),
(0x90c00000600,0x10000),
(0x86000000022480,0x0),
(0x104000c0000014c0,0x0),
(0x3600000000,0x100000007000000000000),
(0xc0008042c0,0x200000),
(0x2011000000001440,0x3000000),
(0x480004004c0,0x820000000000),
(0x2011000020011440,0x0),
(0x2810000028001440,0x0),
(0x3600000000,0x80000000e000000000000),
(0x8901800080000600,0x0),
(0x900000008001440,0x100000),
(0x36000000000000,0x80000000e00000000),
(0x4800804080,0x1c0000000000),
(0x142000000000,0x8800000),
(0x2010a01020001440,0x0),
(0x188000000000000,0x300000000000),
(0x8900808080800600,0x0),
(0x718000000000000,0x10000000000000100),
(0x21a500100000000,0x80400000),
(0x80718000000000000,0xe0000000100),
(0x81404c0004004c0,0x0),
(0x8000000000f1800000000,0x1000000a000100),
(0x100000000f03100110000,0x10000020),
(0x2004200000081800000000,0x100001413000000000800),
(0x4618290200007dc0,0x44000000000000),
(0x1800000818850010000000000000000,0x0),
(0x205100000000,0x800000000000000502000),
(0x8000000000bb800000000,0xa000100),
(0x600,0x801000000000000),
(0x2001000000000000,0x2000),
(0x0,0x300000000002000),
(0x4300,0x8020),
(0x2003000000005000,0x800000000),
(0x808000c0,0x1030000002000000),
(0x2801800000005400,0x800000000),
(0x10000008081440,0x1002000000000000),
(0x14c0,0x1a920),
(0x20018900000052c0,0x200000000000),
(0x80000000004091c00000000,0x80100),
(0x0,0x8000000000000100),
(0x0,0x8000000000002000),
(0x0,0x8000000000008000),
(0x806500100040800,0x0),
(0x800000000000a000,0x1008000000000000),
(0x8180000000008000,0x400),
(0x5000,0xc000000002000),
(0x810080400000000,0x2000900000000000),
(0x2c8000000880000,0x80000000),
(0x8081000000000000,0x60400000000),
(0x5289280600002800,0x0),
(0x5001280220002800,0x0),
(0x8000000000009020,0x20000000000),
(0x40000000002c4800000000,0xc002000),
(0x4212021000000000,0x80000000000),
(0x8080000000008000,0x1000000000000400),
(0x8900a81020001640,0x0),
(0x8010020000009020,0x1000000000000000),
(0x2000000000600,0x1814000000000),
(0x8182000000000000,0x40000808401020000),
(0x10000000006a1800000000,0x400800000a002000),
(0x8008900000000000000,0x400000814000000000),
(0x200000002440,0xc00000000000),
(0x8180008000001440,0x1000000000),
(0x1000000000681600000000,0x2004000008020000),
(0x188000000800000,0x30000000),
(0x1f001000000000000,0xf0000000),
(0xa000b020000000000000000,0xb02000000000000),
(0x280000002d00,0x900000000),
(0x80000000900,0x40100000000),
(0x80809180000060200000000,0x302000000000000),
(0x61802088180,0x0),
(0x900,0x40100000000),
(0x8180000000801440,0x100000),
(0x5001000000000000,0xa0000),
(0x500500002000b000,0x80000),
(0x68800000000,0x40000020c000000000000),
(0x2040604060000000000000000,0x404000000000000),
(0x10000000000c100000000,0x2000000000000000e00000),
(0x408440000000000000000,0x20000000a40000000000000),
(0x800a016094c0000000000000000,0x4aa00400000100),
(0x8000000000009020,0x0),
(0x8000000000001020,0x0),
(0x1840,0x828000000000),
(0x2000000000680,0x5000000000000),
(0x2010b000000056c0,0x30080000000),
(0x106a18000000000000,0x4a0000002000),
(0x200001a900043600000400,0x40000101007180000042120),
(0xa800000000008000,0x4020),
(0xa95001fc000056c0,0x1001120000002120),
(0x291041ff000054c0,0x10430a0000002120),
(0x40044000000440,0x1820000000000),
(0xa900000000000000,0x10000000980000002100),
(0x1000291005fe000054c0,0x10456a0000000120),
(0xa910f529201856c0,0x10010a4080002120),
(0x2958f121001856c0,0x10a4080002120),
(0x2000000000952100000000,0x94000100),
(0x8c0000000401cc0,0x0),
(0x4101410140000600,0x0),
(0x8920810000000000,0x20000000000),
(0x80000000000090c0,0x1000020000000020),
(0x98000000000091c0,0x20000000020),
(0x1000000000005440,0x4082000000000000),
(0xa921000088004680,0x0),
(0x2000204a00006480,0x180010000000),
(0x818000056c0,0x820080000000),
(0xe0d100010000,0x10000000),
(0x20c0004020c0,0x10000000),
(0x200200022680,0x40000),
(0x3600000000,0x100000000000000070020),
(0x600000000003600000000,0x20),
(0x1041000000000000,0x20000000010430000),
(0x100e9c0000000000000,0x688080400000),
(0xa8008800000056c0,0x20000000000),
(0xa800285c802056c0,0x20000000000),
(0x98000000000090c0,0x20000000020),
(0x4280000000000000,0x20200000),
(0x1044124000000000000,0x4020),
(0x80000000000c800000000,0x10000000d0000000000000),
(0x1106000000041100,0x0),
(0x8120000000000000,0x2400000000000000000),
(0x1040010600041140,0x0),
(0x1006000000005600,0x81000000),
(0x100000000a0c100000000,0x2080000080400000),
(0x290000000000a94000000000,0x80400000),
(0x152eb841001016c0,0x6880000280000120),
(0x110e010800005600,0x80000000),
(0x20c01004004030c0,0x0),
(0x28400000000000000000,0x2000000000000002a40000000000000),
(0x2002a400000000000000000,0x2a40000000000000),
(0x80022c00000a84000000000,0x206ac0000080400000),
(0x90008000000090c0,0x800020000000020),
(0x5001000600000000,0x20080000)
]
private def seg2_2 : List (Nat × Nat) := [
(0xf021000000000000,0x80000900020204000),
(0x50010000a000a800,0x0),
(0x1000000000001040,0x2802000000002020),
(0x900000ff800090c0,0x8009a0000000020),
(0xb000000602008040,0x801820080000000),
(0x5001000600040940,0x820000000000),
(0x900020ff020090c0,0x8009a0080000020),
(0x500101ee000000c0,0x820020000000),
(0x800021901180000000000000000,0x40000010000e20000000100),
(0x4000000042100000,0x60000000000000),
(0xf00101fe220430c0,0x802ba0080000020),
(0xf10101ff260834c0,0x802b80080040020),
(0x200028800000000,0x2004000000000000),
(0x1200121800000000,0x80040000),
(0x481400140000,0x4000000),
(0x5004000000000000,0x20080000),
(0x608a05120002d00,0x0),
(0x5001000000000000,0x80000000000005000),
(0x110210000000000000000,0x80000010a0000000000000),
(0x10401100000000,0x802000000000000),
(0x1000000000281600000000,0x802000020040000),
(0x60200000000,0x800),
(0x481400048180,0x4000000),
(0x8000000000008180,0x3000000000000000),
(0xa000,0x40080000),
(0x42180202a680,0x0),
(0x40014a9900000000,0x8000000a10000000004000),
(0x20,0x0),
(0x0,0x40),
(0x0,0x80),
(0x100,0x800),
(0x8402800,0x800000),
(0x100450240000000000000000,0x4000),
(0x4210142000008100,0x8400000),
(0x142110200900,0x0),
(0x6500100040900,0x400000),
(0x1600108100402900,0x30000000000),
(0x804000000000900,0x2000000000000),
(0x1804188000000000000,0x4000),
(0x8000000a900,0x20000000000),
(0x42d014210000a900,0x0),
(0x4210000000808100,0x400000),
(0x608102500000000,0x8800000),
(0x420042000000000,0x8800000),
(0xc0142000402800,0x0),
(0x4011000000008100,0xc0000000000),
(0x810089800000000000000000,0x8800000),
(0x840000000002800,0x80000000000000),
(0x9008900,0x2000000),
(0x10c1008000008100,0x400000000000),
(0x500112000200a900,0x100080000),
(0x506500000000a900,0x2000000),
(0x520006180200a100,0x0),
(0x521104220000a900,0x2000000),
(0xc0000000808100,0x2000000),
(0x80400000900,0x200000000),
(0x80000008900,0x101000000000),
(0x80000008900,0x140200000000),
(0x88000000a900,0x100000000000),
(0x1602000000000000,0x1000000100207000000),
(0x10000000006a1800000000,0x200800000a004000),
(0x10000000006a1000000000,0x6a000000),
(0x508000000000f0800000000,0xa000000),
(0x8000000056c46f189422a000,0x93890c60a800400),
(0x1441000000000000,0x1000000114000000000),
(0x8120010052c5000000000000,0x90e44a800000),
(0x802100010000,0x2400000),
(0x521112080200a900,0x0),
(0x80000002800,0x402000000000),
(0x52111a280000a900,0x0),
(0x6080400000900,0x0),
(0x8000000a800,0xc00000000),
(0xc0000000808100,0x100000),
(0x8800a900,0x2800000),
(0x800a900,0x900000),
(0x50f552000200a900,0x800000000000000),
(0x102108200000a900,0x440000000000),
(0xa900,0x8000000000000000),
(0x800000000000a900,0x1000000000000000),
(0x80400000800a800,0x2000000),
(0x1021000000010000,0x8800000),
(0x980000000000a900,0x0),
(0xa00000000000a000,0x2040000),
(0x8080008000008100,0x20000000000),
(0x42800209021000000000000,0x900000000400),
(0x940000000000a900,0x800020000000000),
(0x1400120000000000,0x820080000000000),
(0x42252c102402800,0x0),
(0x428000000000,0x80000004a80000000000000),
(0x80800089529528000000000,0x4240082090600000),
(0x428000000000,0x200000006280000000000000),
(0x209529000000000000,0x90000000),
(0x5001468202000000,0x8000000),
(0xc008402800,0x0),
(0x6001f001000000000000,0x90000000),
(0x102100c000412800,0x0),
(0x902100c000012800,0x2000000),
(0x402800,0x2200000),
(0xd021008200412800,0x2000000),
(0xd021008200002900,0x2000000),
(0x209520000000000000,0x95000000),
(0x428800000000,0x200000002280000000000000),
(0x800200060000a000,0x0),
(0x940002000000a900,0x800080000000000),
(0x5021000010010000,0x400000),
(0x209521000000000000,0x91000400),
(0x56180200a100,0x0),
(0x8000000000f0800000000,0xf000000),
(0x8021000000010000,0x2400000),
(0x1f001400000000000,0x2000000000b0000000),
(0x200000000261200000000,0x22000400),
(0x80008100,0x30000000),
(0x94001a000000a900,0x800000000000000),
(0x1026000000002800,0x82000000),
(0x94000a180000a900,0x801900000000000),
(0x4001480700000900,0x22000000),
(0x40045104000000000000,0x110000000000),
(0x2820000000000000000,0x800000000000a82000000000000),
(0x800084400000000000000000000,0x200000000000244000000000000),
(0x4200000042900000000000000000,0x90000000000000),
(0x94010a180000a900,0x800940000000000),
(0x8100000281c0000000000000000,0x0),
(0x140206000000000000000000,0x4000000240100200000000),
(0xd00160810000000000000000,0x2080900000000000),
(0x120410000000000000000,0x400000006040000000000000),
(0x20952b000000000000,0x9000010a0400),
(0x8042800000000000000000,0x4000004240000000000000),
(0xc000000000,0x300000),
(0x8c000400800,0x200000),
(0x160206000000000000000000,0x100200000000),
(0x801409500000000000000000,0x20000000a40a00400000000),
(0x1608140000000000000000,0x40000000000400200000000),
(0x94010e180200a900,0x800900000000000),
(0x400140115001000000000000,0x90108000000000),
(0x902200000000a800,0x200000082000000),
(0x94014e180001a900,0xa00900002000000)
]
private def seg2 : List (Nat × Nat) := seg2_0 ++ seg2_1 ++ seg2_2
private def chunks_g0_0 : List Nat := [
0xafccda94e591cc4141b2dac3e71c5ae6c0ce64555ad9cee54a26b252bec9d09e5dcecc4d8b1209e054dfd0b5000117121030953f202876ce8c7991e6d194c6eaf95f4742d49b0ac4702d4002ab5b38941999136840c8180036a6dd6b55d2079ac33ac0cee54a26b2564f2fc90676626c5a781534b241400043c8040e7e05d5a81d96cbe0954c5a444f024082a26e465b4c8d0c10420a8648180064f8912332541400019c4bc481d96c84a5516c73931b24832b338b589ac9ddf903c8e40c0015263cc8eaf95f4144448924549a2d45a8000f6cc313369c781da1b19d3a2fb55e8353479b58d8ca1cd9b0339aa1cc0001c67463cc8f2284aabe57d1d1124588b4730e6000af56b624c4d9c86531bd266a82534e57a00022e9389ac9d0b903c8fa4c001522b6c7991e45094492af95f4148e922911d2600014885345914af9c3abfa388922c45a39b2280068f3b31334511e1fb3ae6acf4713490000ea20da3e91,
0x3222d8002d9c498987b50ba1a3e5928b116e2c40037c1a6444890e651ac564a0a192d71caaa4316d0ac58bc477c2fe4b8b1000c5993c94414280599544c24dd270b66fa39800078c4832a790d32224485ba8d18f25050c9677c2cc5fbc492e2dc0031664f250503c678e551299587905f171981308b485b800c4b89b2f670cf35cb20e43cf7a0746cecd242d4321910cf9a44799d0eca7c5a800c4989713690d241e8ff1ff16a23cce87640c19cc8e3f16f0f202ad9c720a418031393884e364664a6d5938e062c39a26152cef221050b50013c8700eb444380001202433e58b2321582b91b0e60001ef12b499f182b2901604e0c018d2938c7256b6186d3918ae96036ac9c736772a4f8324a171ff928818b78993c87024e23a8805b8002413e589b164b240c00043650f8323e4817856d8f0e6206c5a790e04764ad100e600091a4410300048090cf962c98c560ae46c39800624c4b89b3ae6a3867100c55a,
0x8c13b0e055aafd60ebb1ea07329c7fe543594a46980507403cc65f35b5178508a0c3545d533d314000191e251cd2e5089582b287459a0f1420007b2f922a970500a178a2800016d9563fc00624194c6d0f915b9428050bc51ec00190b23424874ac0e60018971362852434c000460cd5cb13431c7416569a061239b332c63ca62fc00626163726a39e4aed93435e43caa247270b1001897130b1ae55db28340c80cf9040911341485bc609d8702bf2bb7c3179490321620024c0b60500c8e18b70001cdde9c53900bc5b000c4b898588b6a478d45be3f05b64b1c8b1001930488953ca8084be3b37760e5260ac6b9e3388b70002da7663f16e244ffe4ec9a2d800659ceb8a05b800c4d8f739891b979371d9e516c00320e4316c7fc4889a1633b31fc4bc73964588003c9893133e7b9756ae7621378b6b28c8939316cd665308b9021211122474d918d316219e860f9430562498a0143250588000c98971d067,
0x9f7ec52baa031176a39b21420002104f6c613c002996b2040528006202c5eae41c9e2872104d6c6284001f93fcc41a1e2512aecafdc5b8bab6dac8b35327133a8298192255ba870b6dbe92b2764ba1864b1b1ba480908a52bc57c50a172dc5bd320ad17e5e5661772eda00508005925d8bba7517e00164acd27c2d400395c4d72c59800082139b18b1000660fcb108b717712a995b6d668c9c401ce5414e8681832490b1b1f4a1c6e92014285cb396e2de3ca8c26362c99052a251ae47dfd0bea1c2cc58a6b654b7997ae62f69c452800284515368c518ca04598002784fd3f8b1000278528d41aa9605f50e4a247c58acb27c4fd3832a4d62940014228a9d05880012a2587731263cc8850db1d0a8fc5e167c0a2b7438bed082840031649698c4f167c0a28400626cad95f2d0b5ae11884b89c33ad143b0a0ad38c32e6360bc198f2891c62280000b1c6c2fc5052eaf6822bb64cc7c28000091135897130b7,
0x618d1d92c018a000232d718a31400310bab8945099fa76682f4aa97aaab5756410da31ab8462980ebe7a8a10002384a625c4d27036b48b647d9a20850da0029de265aaf556bcec18a1b43b62e9819643f63f18c00156d3bc4b8996ab60052117210a53fd6c9a408683e062b30677658d0c502d7ea3140009a75e7f852800620296438a1138681f553b142002b4db8c4b89b0384c0c6ba97b477bae17b2e05995cbc03f4c0c19217068a5000c43128a10dc1c8d02a95ab129b03d5163904ca642af47f9a4baf16605c0c35914a21862bb20ce64c224c1ac18d050800574b031348918a001ab35d802a30088b30006616a3107db3b2fde250300b4528b3088a1c149df02a08a7a6447ea19f3a31e6450d5148c9636aeadc95e472c59f911114a000cc31032419d600229e9910deaba4523258ddc064f9d19115eb722cc8b9284502cc002637e6c5859800621302eae2575f82da287e698d2450996552b629dd7e,
0x18d7247303e3ccaa3268e60000f8349eb07c000268580d73a6e4e255b2b6b203c30599f0d93a175077873000556b58338698c0aa16a0c5c9a089008590c99a4d90c6000ea9e19ca18a0003fb0f75f899a587abf628423066a66d861a5cc0d46482b869151002760bb00118f12ba1750ac8039b93bc07854000c4d93c50dc9092134f364d3d22629399208a1a5b4290a780454d0a10007e56b3618b717712e2608b934e22d40446482a867af99aa6603537828400624c4b8985030b61b6b400d821435e243620b4467eb85e8b476ec3c2d56c01b45884f32c1b400625c4c3143699608811d56ad78cd3215008ea8805c0c359022a2319030c54ec96006d000114235bdc4b89956ad7acd90320e4205219cfb4c876464da43c10da112a20187b2d65edd60060f7663b1e6446d6adb1b7b89512796417658deb0a8416f696e94958c5157406d001897130c532c11023aad5ae0a63357a83e05c0c359022a201698a,
0x75f73312e261f4795b3049bf6456998a80d46482b10530f18159019150003268ff0ac2a082843cc02a0004eccf4ac88a8008a15f0e71de01c414006261761d84309568cebc52dcc3ed3d42a857c2ad30471920d593459cdb3dc1107367a57d92f448bb000ad80a1a702b3c6678e600000f130bb126415a306e0ee318730460cc1a9540570d2b65e1e6cab949cd93a16702ec002ab5acd1b12e260ce1a4ccc605a83143b82218c118c9061402167361b218c001d7e261f47fae60c708c19b0a86a6d17ee6dc343241a47b2b6206414005c9c4b898500c71fe1142b069624da07b2b69d900019c3918e001f6e7a35040c001f81e59347f80011e24f1319c1260003d625c4cbb03f19c1f4000025411ec001a06260926487900009a139fa624c4aff63be4f0fc31e96e158be31c0007211a2eda30771cc1183366c1e41a9540570d2b65e19b93640c94d02017600155ad68b81a462aa85a8180113ab0b26c879000,
0x84d08249920ac10c82def15000312991284da09f13e00010c220f22840032013c6d04f00004161f8999edcc27e3d83b08612a7b02a8578c223cf71920d464428103000ebee60fa126da0f70f627c194f807ebf736c81ccf02a064d38f60007ada306e27e002e493c0927bc3f5fb9b640e6781503269c9f0006818972787e99b4b0030116d70028893c0018972787ea58018091a38aaea08b8000e41fd87dccc4cd2daf5fb1ec124f8136534040ebad40ac45c3010530e0b2108f60000200cab226c00187e4d3239873185043d4959491700000f130bb554b62e64661501d84309568cebcfb4cd0a9855a608e3241a859cdb1cd9ea72831518041ab815176002e609315045da306e0f4ab8351e5c9a2a0003afb998987d1360ca1a88b85632445c005c91fe1588be4d3dd90021849c2b7ee6de1657da247364b26c001a162520a1270adfb9b785a9998806269c8b8000e5730541e568c1e8f5aae0c22a00007f,
0x821600062614b7301f07610c255a33af3ec1502b058c2ad30471920d4b5c59cdb1cd9ea72830062a681f000695897130c668c1dc1f2d88cd5355706a54eb5c2b2ac0639349f9542b6211a70443ee1bd79c5a536f0e759b99d869c1f0003ca5503615b3720a55a15b000ea9e19a7a0456c000495b189656393c2c6ac1482b53008cd49540001c0469e627e000638460ca1a9542da0ac1a56cbc305949c8184d07c1b0381ff108ad8199d607c001a6e25a9adac8180054eab0348c70001ec3f07fc4d8543299c0ee2396bcd55b031c63000554b5a300c60ec295a30a5000d2b12d7a176aada30670d21dd53ad418a31811046108aa030c5a949010dc9b20b355b1400e3563180007b0fe7f85d800c4c2ed75392206aa96c5cc27eebc5407610c254a488e11f97d57042278126308a8001897130f60ca1a8c90563d810ef7e19064e3af74606ae03ca4800c4a644a11ec3dc15b268f21ec00187e261f424c540f6,
0x2b6ab96c18f088cf62e0b6065244b01490001843d87fc4a5530a84a3ed8d65cceb390084e15fd01ed400a960001897131542b62445416067b17033c985a703830df802c0c949ceb6d66acad800089897132a20cea7cb0000c4a664cd8b79a560de195b0001ec3fe150aa7d8aa0000ec256b1e25c4c295d793e55cb60c7cd5089171b458b0200c99c45d3905240040fc4c2a24d64d27c110f61ef0aa4f8006251404f98935874af0efc1cc368e849f000a538966093e0000c41928c6b0040730003fe8182a8a80007d8fe625c4c1442accd410b60c7cd5088da295dce56c040c4025368294000033322a01f2ea724162e60a57770f25289575e318208425b0aba1b94907c000f66260a8158f78903dc6483564d18c001a5625c4d5cc529eb412b65a30650d41dde186fa6aaa16d0560594d8421d63af181d08330680d8d38168bccdc528000f61fb12e263381dc4713e0ca816080565b14c28140014a0015533d,
0xa958712e263cae7e76ad716604418c5d57c0a4159cc04662459800c4b898c09843361d84ac0f2da1f569c9aaacb5c9f3b0cb33b0031ce7507309f00069989713184324ec0b6bf4b981ab269e62da00312e262da164321ec08cb5ecc8b38b744144e592da000330675586100009a75f898aa34cc5c250fb4f50aa15cc916db98318231e6c9a6040016d3dccf43096d00011023625c4cb5f268b38b7176cce6957d96544e8801c730b680061ed2b1307d338ec063ad8a9b4c19a4602b666c3ba9c9aa56c0007b0fec3eeb6265534c30a95b0021dd9a5e5ceaad80d9c88aab5c2e1f802ae4ebb84a6a256c00368c4d3556b85c072794ad800c4b898ad8c7337040638000f61fe686150aa19953ad708acf6e60492074a8034557553455b15b00025c4e625c4cd31f508a2937329f43f3d256d6c2ae09215326e403cc244fb3af8b27b03b6165653b301ab9042a59bb00f3565240043f2a87a4339eb2b600312949,
0xc9a3d8c8b3d32410c7b0000a2173132b95ae04410823048738c482b04600020e2567b7306362e0fa7a42a8665ae12695006564ea1580c600025c4e626292d30adaae084cf6e61eb3d2ebc4d53e0936d8ad8000838999edcc3d27ae9f5730f6126db15b001897133ea6953803ebaf3381fe9a13e5b1536983346a20de301e93cc1460014900010712b3db987a42a8665ae12695103a2201a0013e00000f131492b62289f2d814a66c3b1600fb3556ba9c7860c81a2d3670196c1c5d3902940034cc4aec0b016d5395300d03237258000011062d62a701a3725b400561558d882e1e50725800009a75f897131f673f33452876c5c1f550e150a0152f296d128ab82233d8b8580528003cb894b68399da12a2e67556c0300ddfd6a07200a96d000b5c188b38ab34ac181a2da001d55b4166003130b33f81442a4d55ae2944a1e53dc0e4528000fc24312e26166648b698fb987943564d166000220503dc5b400051,
0xb8610882e2885208c000c60cb3b4598b3000d1ae40b30924f0630005accf712e2608463e304c24021442d400a234c082b37166000529e93e00dc528000c1720f3051c9ad0824ad68c0aca208a50001042762667b268f85c8092d783f93c142000118723f87fa6c5cc0921532036807c176749ee04600296625c4c01808991688c1da036ba22188d1400b9b70a1490507c0018782307c7ee615cc8cc7a4118009b00f85d8498cd731a164d3cc0f800625c4d93c2484ab0a7e428cc2c9ab50084cc5220481f00061f3431349a0467f0ff055b983fc228496d04f2e11170460003fb0fc4c286c2b5b6d60401180007d5c052aea724524ad88ab4eebc4d0c65b008c0d1e9b980dd9e81a0013800d09455c1099e8490cab5c08d2a034003130605ae04418cd50ec2ce2ac609d87699a01a0340002e4ed3cc1800007e121897136380ecd981d1e522a08c7b060325334f62b904209021a8bbdfa20079ce04600312e26,
0x88a7c4a82087f725b503e001894c7c0f1cc2cdac028786e94da82039808000465c4adac0b58b1660002ee257a92b0f7040000b65b1625c4c645e18430885096d02cb067125202f3760cd464d530c0f80030fc4d40c11b4a07cba9c90403390dc59b463341dc118000f61ff12e261661def28bba3631ae1d1567a1aa2857c3bce8416c5e1660002e065402cf4218c600081d6be25c4d3859eccdb9207c24ad304e0c0ebbc3a055045d800a5440c0351103e07c00346c4b898508b33de10969dc320b8a2148b30001f844e38556ab1a307708010000625c4c318ce3b007cd18cd07707c0003d87fc4b8985ddccc2a1242a0655af90081cdba220f83bde503f3402ee3352b7340702d3520f8001a26a20380e81f3bc07c00368c4a0f82e9ee7a80f80007e1138e1a30740ee294202d6af529a2d0c6000100352a80ac7fc381e4080000fb9fdc4b334528000f226187e26126d18408235d4e48508a50e42ce82ad3,
0xc4b8983e99c0ee23ad28c70a418151bfe072daa3304331e1480005c0cb898202d96c53b423d0fa0c180002a7559897130406be0e021b6a31f198290001022644de25c4cd283f99c12807d753920a4a9c9f191b907a4f304367b935a104903e002768603d2148001fcc4b898638c60ef7940f85c0ca7e29fccd08743dd080e05a6a40f8003f47f56be259c21480f85d7a879a4ee7556d155d501f000cf424dcc03e07c006250803182e0653f14fd9e84318c00153aacc4b898c884367ad7e335c90924f0630000f225c4e625c4cfa84509bb4a0f8488209356e9cfccd18d4155284707c0002e0650f38945d9f18b812862c9174b410dd9c89483180003995c128f58bb0018985d9ef40cb4f268440410fee49e9040003128bb3d8d882534099a2ec00625c80124252d9322f0efc04394760dd29b59486d0e4016a262ec0062607c2ed52b5f08e0f800065c4a1003033d73f26c5d800c4b8981f04054ab4dafe4d,
0xc334c00f87e00c0002d06240208000569c4b8980301a0bd360fc1f90d13343501f0fc1fe4d2d85ed4c30c8060017ef12d313cc7b8230725b136ef701f001894c8b3e0960680005a0c47e0030000078980d023ae00f80f99b0a41e045da512a0183e8209341023083908e648f4c6631e10c018000b8197128603d8d882545c08133462c91a69411d29c8377290200000732bb128bb094e7cf1860000ab16be25c4c081d84d50807bd69e40aad0a4638b36b0058e733905e08000625c4c018630e63d8da2669920d4180b6a9c020a24190060000e423047b5f49d4e358a9239800066c4ae08253629da2edcf9e318c001562d76cb8942516d0c1724268c77615109b1869d6aca760066b0f0c0b1b900c00312e260c0318f645c18b334dca89b121800003c09ad1ad29e63d39343e8f281ea44093586ad49c63800c4a1806304308a63c63000c4b898c9289088e86c4a8601c730630009802cdab0166b01800034a,
0x5b0648314cdc320c96987e03e018001f9c4c1a8c90620d01580f87e6bf2b826619786ad159e880c000048094c4d4d5b0d3e0a400312d313dc1156c5af9b77b80f80003407c0305a0c6b5dc9058284da25408e3dc0180034aad38971307e0fe6704702382149951868ad610000569c4b898033460dc1d83b89304617a9ad263ca798260635d58381c8685a8aa0352d6b155480703e000aad6ce2602d6441c80003418c10023000ebeb4e25c4c0183b08612a08d753920b00e42f0650d4648314cdc320f850ad85a60c8030000c41f8479ee082b63168329fb36f1603e0004f00d0490b4508f71f011e0e400569c4b8980f85e047269552d85ec194352d368412cc94cd0420ca812b3a8208c0007e11f897131f99b01aa989ee08d2b825992c5b65f164db76e08c00625c4c0682d0620c6d002581f11cd329bd9d03e000f71f928407c00569c4b8987d09300cba9c90200341782c526402798f706a0e533420ad8,
0x991857807d14200023535c4a7969a0600015a71281a0b418831b40096799d80399e60e40034aad38971301f0bc1f4ce3b03ca79a085280a40004b89cad38971334c7d42281c85ea6a0f99e84b0d0e48200520ed4a0f49e60cc2456c5fdc6a4d9a84eb5653b007a96042770108006d18971349a951738f2ad8122040da5f89233b0c400f52c084ee0520001ec3fe25c4c1003b5fda507a43363526cd4275dce5653b0dab763a81000033d6d18971304b9352a2e72d802152cda18801ea58108253a8100000650d4f281f000ad20683106368012cf4db567a111571e40aa0e40030fad3898cc83e00cd1a1e2ec0ee07c2f535080aad6cbc30d4b681caea0584fcf586ca6c2115f0363ae0180004b0d1897132d4206d04352aa5ac19a300150335540758a34e100002abc4c194352a855cb6831039bd840c2629a8c00d9db839000a9c0d06203e001d7d69c4b8982007610c2540305e0a5498302ea7247b823047,
0xdac3187312b5d69000803ad20180e81f7761e04dd03ae066c0d0950bc085c904b0d12b9a0b68aa01f43549a5ec79a9a54f538f0efc62b0206d0008003c67af12b9f042001a5569c4b8980f85e04212c343925a92b9d0b410d440c1c87d338ec151dd7bce07c002d66c3897130080321d0fc3b03382244ce388340d70902d052696ebd8a072002b6e25c4c224ce3b0042bdab9d680f75ac1080008d897130b3ad8084000791315a712e2604222c4dd030e62700d05eb4b2697b03e93c7ac25b6a1232b9b454f03af0efc62b020d4c9b1b503a00312988b1601007c609d86d4ee01d03a002b481a0c418da004b3d606800569c4b89849bea046179a33af934bd8102010d079a9f87299ab4eb561904200187d6900d5c0108521140e42f06014212c343925e01f5a08b30d479a9a1e90ccb602019b0ec255b44a8b9c0414e1b4bf001800625c4d75e944611660019ee25c4c2803286a00c648310563c961a9a1e6,
0xa30c8c78a1103ec51be1202428f42c00056a024111b306a68c290003c9873120a000c20e92c349bc10d92852072794271f807200312e610020180d05209ad9827507b561480062500c0696b058a0f56b10b5d010054d3052000d0f128a00060180d01d072125b4c726cc10683d5ab093ed48014534d6478dab2d45c4799c30803c18a31c6f8480908ca1bc1806ca251a8fe85e5090a49ec9e8ce59c0e4006240c035d92a58a122f0292e3296b849ea7b0c000090a25c4835192a59a122f0292e3296b849ea7b0c0000a01434fa1480062403abbc908ca4ca10000343c4a2800301a03ab5955058a4941ead4fb520d7404019560d647dd18386c8c78c7203ec51be120242329200be2d89045823f179a101c80008210c2304909825f1200103b1cc6f1202435bc652531ae3648fa6517c5aa8c0eea129a05e3ce234b70882c321eb900f800b580040e8006220040d0006100040300060e00401800c4989713627,
0x3881cc0062500c0680eba1750778368001be0040ee096e4fe991b140800e4001f500200c0301db097980e02c8fc70c190343886e95ac679ed71989b145de559fd0130001fc4b624c4b8985000603414a8432564c021a28770b010d9e84d6d36de68c6302cea14b80800025b12625c4c280018060340e4af15f0267a82c04367a1359db69b6f7c1fe81719518dd0ba8cfabb8162b1010a687e0d04484dc9792b8a57c5330c00da0200012016a4f4a01415061b4001f5c4a00c0301a09b7996b62106a6ccdd3a10b00003b88300d0d0219f80268550d323026002b9650034d98290000060180d058092da5b3584026ad4293575340400980002605043b406875680301a0c070d0b2902dc5c59aa9a080c518e4fa1e0df090121194fe86f0d44ce2bf0206d5c051cbf2d1296a14098002745d4bbace2f29b0368001e2c8d0886000057f128a000c0680ead6a48aa9a48522bd56b10cfb520d762dc5d6b268ce18fb,
0x14000c03072088184359e53f0b599f47e9a6c53448257a55680e28a7be0a3056718ae3286931b918c8ca90db1b922c7b88764c9348f09f4bc30f4589e48a21c002534ca4048f96a4d027a7f93b5ce520a7acf10e000f250800388d9351c646854390000ba19cf28390001ff1300300c0682956167604c0e0390d2aa9b304d026000018060b011326c7e7a5a241c800c3006ae781c0001e841e2600c0680eb450261a5b304d55404c000720f423dd4e25c4c2800180603407726d08cc2c9882a16647470afd07ab53ecc44b6852a2b352b00da04c0009632f8945000603464429864010b6555b460ee134109eaacb4219315e0262f4afe2303810f040730500aae6c63010000fa8010060180ed84bcc0701606d8fc70c1a1c4366ad633dc6626c50ab2f591e07000624c4b8985000300c0680e813086ff7040ca6761cc1502caf8ac46fc6369eee5aa3726292d81c8fc8a37c409800006074369b23674a405445,
0xc4c28001806034148099f50380f16b01f555491dcd290600d7112bf742cc8e4cb838f9d191d1acda3298d95fabfa398a112bf204c001b33758940301a74207c0007710625a32525c4c280018060347e192b2686841458345ab588450cfb520b61aea9a6b2ee4e1e6a3783eea40130796acb71712d418078040628df0651201bc485338af03e1c886a82500500098003f0ad71280300c0680ee4d770415d09b2cf59a8e20b00009f13f1400e4000bb17a2f69cc0f800a318900081d1e2c799186003ec51be120242329200be2d8f005823f179a100980012d8971300300c0680403967604cf32dbc9aea05a87f68c1dc499eaae5798178369eea68390325e40200000300c148508b31261c8285e605f99b343b916a0003d62500c0680ee7ad226c8dcccd10ead45980002806c0d35d142000018060350040ab3302063443800c4a0180d39f026d183b89310e104211ea026000349e53d41844980012d89312e26,
0x4744485d95749a33800621006018202bf77031c0004a0ba19f1300300c0680ea025b01aead01f75996c1486d5780d14d83535e3180007f12d893128a000c068295610e55d030adb142815d466e1667d41e2d6a480641b35d176be58d9243a08e4af0b52408fc3900022589000b14bf22ec0015fbf400591b264342d400624c4b8985000300c0680eb9f0e40700fbb9a5396569a8a3700a4306690c87d41e2d6a4870ec0d62ce8c8f368ca63757cafa3a6297e4890720001e841e260060180d01d3f19345855a6ba4154d00702a70d4566a0e40004b197c49897130a00060180d1910a619009ad9556d181e0773ea1c81bd655b0cec1a2bf0591655e2eec3ac9a5e8cab8cc4d8a1214682bd32b234b604c001572d484057800c498980080300c076b7d8408007e94e59c440a819abfa2c70d9349056b3d95e46797a32ae331362855890a342ae96c39000c4c074e233204e1800055ac42724200000fe25b12625,
0x3f4a41ab34066ad43db49108024058000fe24712e260060180d01d0a4070048393d0b4f26dc38fc07c1380b00065f1280300c074c88230a6190fa81f09b799dc82b06a1b62a9b251f174e883301200312e2614000c0301a03b5bc48999010ecc0987268c1e804d72aed9416c03767617500b9f8b396da7810578afc05a9e058020000180320900180688a040de29b5780b00580012d8931280300c06804d740ba1856da057503380585067c0f16b03657eee3341c93842d645323cda3298d924cce449269582ae87004800cd2074630003eb8900301a03a0f05dad6032d757c92419599c05800c4b8985000300c0680eb9f18c338308640d67e16b33e55534d8a1121777400481f7720c334a8a012002e7624c4b8980080303a10001009016af1c08ca637999c048c64694d9324d01200102624c4b8980080300c0680e8c703f4a5dce22cb396c149b80da180e18335376270b83ca499b46531bb34c8eaf95f,
0xc49897130a00060180d01d6d4e7c118393d0b4eb264d3ca19035c7e67c7ecf3827051493054d3626c531401f03922c12a8d1b9742e9230918c8c9c8e223e548708f78e6c9a3ac9f1442e6e9dd42e65e8be27a65ab7c67ae76569b80e0005b3893128a00060180e9910c87a0f50c709d798165080da07c04b2564d1f9dc9b206670ce22b5b8cc4d8a2f51d88d090a562ad19e340230018971300300c06805bb3046b55522a9ae415433997322190638a803eee41482b108d243dab505b40405800a53964030400261ece38353ac0cd9a02b0001fc48e25c4c00c0301a03a1480e013ac2b4ee181f7739641180032f8931280300c0680e9910c87d50203c176655be0ca9e404c00625c4c00c0301a01733409ad5548aa4228696796dc24817b6c1edb480b0001fc48e25c4c00c0301a03a1480e09332e64421b3cb6e135b4cd102c6c94bba802600312e260060180d00b5aaa9154d720aa19ccb9910c831ef30a8,
0x26e4e59a0e292a2880e48cbf854991a431ef8a47e8b94a05c1ed5d1276b1c0e00040800c0301a18e1282e8675b06542a07206f1644983457eaf0160720018940301d53c066281871260031300300c07c08831b08eb0149c73680d01ab340e4000cbad9c49897130a0034074099910a6191020c70560dc1d5655b00c81a29757e0b2e2abc8b371989b14c3ac95930274acc8cab2110560004030ec498980080300c07e94bb98ab88815033a2cad55fb2564c70cda5c6626c5013c6a2ad19e3402b0018971300300c0680e82199a0ac48ad5548aa72d845678125aa52969a084006250060180d01d12665d6c991086190f533cae4137040730500aae6c6305600312625c4c280018060340740e2d5548aa6b965b0aa19ccbad93237e0108330c831ef301f772ad4da64664ac98118846934045b0e0626c5013c6e2ad1b52711d23e8d4108002438906523404e000e180103a712e33145ea4dc740ec47008c00091,
0x3740119ee217cec4d8a2bb84844b1151664ac99bf4232ad5001080003adaa8a0393cef283201c00026b12e2614000c0d01dade25d54d7268a1d8aa34901600312625c4c00c0301a03a021ca55708c11d6c2a9ab4244ca86507c7a83d199d22d1cf2b450fed9826adb75198731e8f758a2b320ca63648c59e28ab2414438503ac3706ddff63d98ac801c9d05a1320ac016084bd17dd00020002c85945d41080016459d2d5d3238070004e82d0969320acb2057c5f9785c8609651765c402c00624c4b8985000300c0680e80812e271a280b042ecc0e2d55535c95265b0aa19ccb9915b20a81986418e2a15f81f772ad4da64664ac98118846934045b0e0626c5013c6e2ad1b48924e01000048e25c4c2800180603407415872aed935009f873e19035b3e678654252d39a6c4d8a3ef22522c5ddd003807ddce590380002687c0fb56ae7621c49897130010060180d04000ecee9229d770af0010281b8cdd1829e,
0x7bd665d382d0100034406d0460015dabfc4a0180d3a1044000090350060180eb59667a3c108009ad897130065ac0c01a80b089934c884a514a19d382d0160015fb43034088d19bc5770045dbf6ce8c7991821194c6c05a3a2bf57c0580044e8c48d0210018906531b9d447495a2d01600153cd6a5389312e26cb20180d01d0c117598b5d05274419b3406a71eaf59a63cc8c4466d194c6c04044322128630080000042c0bb475a38afb2643402000625c4c00c0301a03b21ad080877602c03b94aaf0f02319507c01c00625c4c00c0301a03a02da38760f50f04bb4900eaa55206732e2a0c886400e00040091c49897130a00060180d01c16eecddc3b91a601d69a9f54ccec1bbd3b08ba6ad5cec420f16c0447cec52123232224495de22a183447ca1892c01c00080c4c00c0301a042128339b100e6e8cad760a9140c729702c01c0008032ea3148624c4b89801806034644298648a0a5c0b0323620e81e2d8,
0x57e0b6148270001383388cc49897130010060180d1fd086ece9501267a09ee2162346ac592b260da212635019bec4d8c8f91f004d8f1502a361c10ba01800a06b5c114910e2259e5a05281080048691c530280004a49762f04e0009002725c4bd313fb886302222e5282515420210000062892625e8f8098000ef89713006034075d853da020b4ef00b0001202680300c068feb3c32a11404800c4b8985000300c0680e8085ab5c414aa909c02c04d6e1147dc3db48a527fc321910ce1d952090388061c58080018971300300c068058090c9934c88670d2a90482bc05b0a5430090007ff12e26006018442060ced10048846901c43d9fd08acf026db6012000018060da02422b3d766124d11a36ca0cc3de213ac024001fd0d81ec200130120240008312827712e26006068fb8886881dda40713894f4058000fe2484d625c4c00c0301a03ad942904d678654229fd1060203602168a02c440220c9934c884a,
0x5b20b0369b2366ee4199c338875b2332564d71989b140421159e04d0e6090002bc00c0283eaab09319cab25615e4852d8210001f000af51d88d090a562ad19e3400a0001fc4d6250060180d3af0a4bb004196c9aea5d99e50100031300301065c349f876402000059c4c00c0301a03b324228b0ab4285e1b59008639fc1c301000186e24c4c00c0301a03a00803ddc010e52ab84608e6543280a552265520070001fc4909ac4b8980d01d6900284caa668a1343bb3f0868100500012d35b13006034b61b304dab4b6c1202105015aba050014d732c02705eafc0838801400018e260073f4053ac0140022862500c09c0c658cd4028d19d10693dc14000c4c00d453acc5009c0007710735b1367a514eb0ed8870420016be25c4c00c0301a03aab5dcb9f0102044c89b68a025b287f67cb543202954802e77021ab009c04000c4a0180d01d04ed5408831b8b7370bb3404e0000b818c4b8980301a03acd409297,
0x3f569aea9a81949436b2564ce5641028b565a8b7171053428161201ba0a85702b0600000081d5dedf18a02c00037490a67056001082112e20a40004912d42814b7c1ba4809082a15c0a015a3d2d090014000c0a59cb716f4c80a8000290541282805c62789400806034c51170dd2404866702c15d814b716f8e80a400028056997439715c82fcbc02c0002f8b52e4a1c5e8bea75056000bf98230a9e014000c4c00c0301a03aee4e23f80160031300300c0680e808b612196b9a155a2644dbb47f0d1404b650fe678058080018971300300c0680e8085ae68556aea75f5d5cf9f7776025b287e0feed57dc1201000312e260060180d01d90f685d880868e1e97602879265db63b3b5402000080ae58971300300c0681405904e2561e07d777049e160a038f0dd981f050000cbe25c4c00c0d069b540a000059c4b898018060340903264d32219c34c78785829e181f04e0016d624c4c0040180603b884c9867,
0x370e956d352b8d918afb262bd19cab46b08000312e260060180d01d7857ac1f0000ea1df12e260060180d01d3fa1a6f54488240e400625c4c00401806034075d7d750601f83fd715535c838aa45f61543395477704a2983000189401806034075763490602696a8865535c8fbb9f5b62840c35d570d580883000135b13006034074182d86cc65aad009aecb6d5c42f6ac044180009ad5c80301d3fa115b1cca06000184b0ac4b8980d01d90f685d883068e1e976024792abdb63b3b5409000080ae58971300300c068138590482561e07d777049e101c53cecde181f04800312e260060680eaaf0d36a8138000b38971300300c0680e82704819035dc2c3c114338618f0f094f01f7860900007f134c2585625c4c0680ebaf6981e84e34968a0c16c196ab55d9e4adbbfc75b014cd7f0f081800012cc25855720340c16db6308b808180000b225984b0a687897136270350d022b7a3f0e99d9602016d66e1193,
0xc4c0680ed7504e658cad76792b6d533aa092ae1fc33f5e8ad018000612c2ab9625c4c0680e9fd0ae1a5d9c53772ed1fc06d344f0c199d604e00184b0ac4b89c0d01d0480c1a3aec0a55c4d02a9ae5a443b8710fa09dcfc227760e4120000e020184b0ac4b8980d0525b0658cad76792825f2daacb6ece66b6c11a6683ec0d022a9824b930a4000403096155cb12e2603409c2c8520ed0f03ebbbacc19cc98647c614800080612c2b12e26c4e0680508d3341f41c8757c6191f41930ceb65f4ada8d94054b8e062ec511b9284663ac72a340a4003128060340764683e0007e8feb0961534312e26012114322d97450f41c800612c2b12e26c4e0680e83907c02e94baa772ed1fc6593861016986752cb66e13cd3ad71989b140141170f04d88a028002a8c499180d3a564ac980500a0000b83ee25c4c00c0301a03a680cd08d8667f42006736c190c98400000601707c400b67126250020180d0335561343599a,
0xcebeba8305b06595487f134f256daec75413e17ab8022d58180006176b712e2600200c030245b6ea813da35ab5c5dd81805d0559bc29022e143eaec7160c000625c4c00c0301a03a81d6d8570d36f25b9d679a09c0004e0b38971300300c0680e9f7776024fe8450d2cf035c028a7125da87004800185dadc498971300300d21ed0da2762ebed1e0b0fed144bb4c692030cb3c95b6ea827dfe3ad80a66bf87840300009661600c030b1018b6db1845c040300005912cc2da1e2600200c0343408a7e1d9602016d640fc0c0da031aeb9553520832193a4ac95930fb048134160c9b565a8b7171240374150ad05603000096a15463120ee63cc8814828048df0901211922b742a3f1789005f6840480004f0a3c48fdc12000c4b8980180603407404024b61218183470f009ccb195aecf256dbaa14a22617ab8768a981704966ee4c08808000c2ab901a03a09cfe86914a2250488407209c00099136c2585625,
0xe2d95bc8c874713409d9c0260007c16202604c005ad0b88d49413383a1800012625d0742e00084d6b6e0858001897130010060180d01d04ed1444dd83ee8021706707d325d91933e4ed1e0bd974b24ad031e2b4f76724c311cd20ae31748209c000270d87dc180890ac00027625c4c00c0301a03ad1444a0085c19c1f3b23261923c0270002044c89bc4b89801806034076ba82732af256da0754cea9d44cd85e125aab9335cfe0eb0100200000d01d06009d6dbaa04e00027059b298971300300c0680e9fd76714ddcbb47f01b4d13c3066758180006176b712e2600601806030b4414827d6e5d81596c2a9792b6d04b9240f335f2bc2030045ab00c0016b45885640ed8c2285600016585dadc498971300300c0902906c68b324229f407c135da3f883f175ac8113bc0b41c9867ecfc8442000ce64c324400ac000380710035c429000c4a069a608e69213c000d51ad6b51591f46e0e40030bb5b89713003,
0x6068046020200002280c02009c060006bd89801806676cf0248280001382c896616c3d89343c4c004018273f0325d960201607e0606d9041923792032607890d256523766582a15adc01452409b6acb71712d40ac138001542ac903e6841890648132f2b98c018365e9dc14000b5c0057c37c62809c0026f4e25d80980012cd0f12e2600200c0301a0181382c9f876580805dc203e64de190581949436b2564ce85481876f4e9a4146f03d1c265828b565b8b88292d5428161201ba0a85702b02000256e260060680ea01764023010416bcd859d84901800256e26006074059bf382ee25b9c401000312e260060180d01d00eed80400c90c042d156e026654cb3c95b6825c93eb40f3360c870784ed2c082e6d30a424b3b088bcc03800b5a04d03a090d204c0004e0b2c2ed6e24c4b8980080300c1581386c8d2024228693ee225d9b3b6781ac424487727eabebb48bee8a8085885e05d4b9a21c737d89860,
0x1a404d1813727247e2bc951457f1bd8f57ac04c0007c1b80064581364d1087a9526480ac4f0a24844782b0c348a04c000010580ac4f8a94849308d96a8ec9345d5d40560012268a237a308f25e1743112f82b0013501589e1443d4a93176498a06dbd1cfc158b38130b04dd2881300047c09858000921251010ac0012485620204c87683cfe9c8098002e4cb162056000bfc0082b13e2b0a92522d45ba3b68265cb14ba2cd056000619582dc9312f91e0580017f8f52a4c901596e4a447d3402b001a2880a484cc46c8fa52188994158000f8b6712625c4c00401806034f0ee12da96e07c3680b326ee4d93cd38791992b26b8cc4d8a0210420000334612e27014b58a537380f82900189801806034f0e5b86d367355dc9c3052000fc6260060180d3f15b2f0d5abb87fe09c0007f134c3187b12b5d89313001006ebda607a138d241400c32cd98cabc90841101e0493caec8119e90213360600bc02030004ad,
0x32af25b63b30796aa6eb3f96e0d17a5748e26c21e80c000c3187b12c4c00c0989587825ddd821858071d9827b54b65e1c3d6dc04c0004e0b38971300303407de1ad90ce64d4f86404e00312e260060180d00b7694f410800618c4ad7624c4c00401b74026db1d9a017652f96cbaa96ef34eb0210836943d33b6781541d445a52db80c3ae7c528a50155c3aca5935c66292f108cdc12f2f4b512124a94c6d266026000dd2d4618c3d895aec4989801bb93860c9da5810220b8dc0510521d41083c88ad482dabfb8cc4d8a1142239197d3262dc55636c6a24296c5e96a5ea3a125021000c3d895ae002aac4b99077816ee3314c8cbe8821095ea3a07510a1d89a81080009c1658630f6256bb1300302611434ad967970826cb70db03224813000c3187b12b5d8980080304e0a43d2ec04219dd919367619035cd3626c5240bdf8f007dd50130260003e30c61ec4b1300100602c0fdce78720c62c5b908cd2c437f,
0x2404867c8c8628090ae2331d68d01480000209c8f9284429398a0290008f13000162809c001202433e712627190c51198aec6e47d29824000c3187b12b5c00c1200a08a1a59e04d0d713e010528920280030c61ec4ad76260060f9dcbb47f002ab73bb400eca4000a000c3187b12b5d8900080a0d81bcfa04d6e8d260f817030778169ce0230a40d86730c802cd2d97ec0e5913f21116fd130c9450072230f048a0280015e2c32389426303800312e2600664d43064036000e1da2c4b89b2c81a0160600d81c0eabb0051845a610005000023898031cb68d3543e81c0018971300300c0680ebafaea04c0e0275b065903aa90fe655764cd6cc0a02484281a0c414d950260026b625c4c0180d3aa5710bdfc41f05200312e260060180d01d03881c2b8699cd6f1e1cb77680cceb02700026b12e2600200c0301a03a01eb89a082c0700000300c0681246632a04c0030c61ec4ad762600721ed0bb101968809ad8
]
private def chunks_g0_1 : List Nat := [
0x3e011d51ca00800312e260060180d3c303e02e6abb402e0b99b81e0001fc4089ac4c00c0e8280260f00f034018ec9803a90700300004108400c0d1960780031280603407666dc30a28041a000c4a00c0301a5d4e7e0459401807800625c4c00c0301a016fe2c0c1f026003128060340760606d99607806000618c3d895aec4c00c06013014825c93b2052ece668695b0654163b9768fe00883134b92ec0af372610c2533b0140031280603407560bc205800256e25c4c00c0d01d40f5bad5029000c3187b12c4c00d7539f79202827852b440a5d98450d2cf02686b89f13805000618c3d895aec4c00c1f3b9768fe06282c764801dd9fd0520a4001b4c4a0180d405109010160000f8801562d9618c3d8962600200c0b88410a80dd2ba6b84668c9d3d3900c59ce46652575931610560a49b92b04f3e58a2350520010b6472040ac13b1a26695c158002433e400b1362896c158000ba55ad1624c4f19d6c829,
0x39e059ab01c00058994e27476c998b82723e4a1150270016b71262719032519ba4250090002d9a9d8940d0176d608400082618c4ad1001558b65b101668ce95d34c567203ea76462ba58994b262c20acab46d03809d2791f038000900242015180e0006256b8018040ce06c1682eceb5b8ef0040018940301a0370a40d80040189312e260020180d01d11222c180740093543782808b07c0b8185b2778169ce853405699f409a61acd4c5988569913f60736fdf92261928a00e44620841d3480400168802004001894018060340f834c4f03c000408991378971300300c0680ed75012fac1a0127256f2733c396eed0199d60120031300300c0680e82c772ed1fc0127e2ad15f3aa0240000d06d345504199d60240031281a0120c1b88090001e44c625c4c00c0301a03ae1243da101968ad28046d4eced54dd03c0201a09504300de680c0018971300300c069cfc0881e079ac004017354094470080000d01d,
0x99a145a4808c0edd2ff1d696e6fac402f88f7fd8fe6424436c6e01c322324150adc0c5b8b5171436ca52f010000c830060615cdc00e000c4b89801806034076673f93acee1e69c40360031280603406c1a09802133408000c4c00c0301a8181b5fc81b0001e71281a5d80300062500c068020635d4e7c04d310f2bb005000c4b898018060340124106dbdb030058090018971300300c0680e80761ced80500c01201104b927640a5d9ccd0d2654163b9768fe0d2e4bb010a6c0b935e61299d8430080018630f6256bb13001006ba9cfbc903cee5da3f8008071d93d40d264d9d8640d75e40d82d05ce95dd422783680da1caadcf64e7811af4568f936b7baf726195c4a801000200618c3d895aec498980188410a22d018643274f68082db4c0c40e045766cf02682102eb666edbe0e90242e071690d9e0501c000d371281a6d60840002e1187f587c69c480040e06f3e8d201402174d3141237904f7016d00f,
0xc0680229b63ec980ab5204a09a3d2da0d534d89b148b054cb3df22ae84f09a9e6e91db088100018980334693425c058005b38980333dbd94e81081601200312e260060180d01d008020258687256aac239f18b7b40581f0100016ce25c4c00c0301a03a010049eb78727a5b83b010f340801306ecf42a01b12aa8a1e0970b46c00b2d301000312e260060680e8080080821d82e05ef880d80095b89713003034075e1d84388f35f21b40a0145da67587604c004adc4c00c0d01006ed883c87a67a04dda0177dd4a40800095b82312625c4c0040181a03a020023a879a6b80be1d944c9a501552dd7c1f13ae5fc1695107667f2f250dc6226c525da119b825cb54bd24aef809800c4b8980180603407c0200b768f340b9b405cfc008000c4a0180d0040c6ba95139f12a024048000fe26b1300300c0680e80475e031808130140820a010014001a1e25c4c00401806034074020105e279a9081b06825c4c34c,
0xbef5c4d041601800312625c4c00401806034074020080162684dd713417de0b00b0018971300300c0680e804010082735bc904f0dda1d606602c00624c4b8980080300c0680e80401002a669fd13426efbd7134105805000c4a0180d0040107dddd9fd0240f405000c498940301a008020264775ec008273afb66eecfe8300fc2660100200189312e260060180d01d0096840430d61c00a4360709818d7b39f8ef75c1f85eae411a40e6f0f51ef06485c1e1a30800b01584c0a019c280200062500c06a7bba8c2402c001f33f01ec05000c49897130010060180d01d00921dd880ab440201f85e82813031aea5ece7e570660161e43d00c902254048688fd2dcfc588b1b35193010a7ca96c502504d34d89b149531e909c8b1b8391181312731fcacdf21691e409a4f1b184d4f37402a0200022e468956168a318230cac16e46327f3f8a75cc510a327602a000a694e0085313c8130001f44033a9a989713001,
0x18406c0062600c009af87d68c05400625c4c00c0301a04601005813028055d54857680161d82f7c4014001aac4c008081a25fa01402800c4b8980180603a0100400b020f3cd143b96e77a1c00e02cd380a800c4a0682900b5e0050000040160080504c0cd688048130000100505e0240000200a07e04000625c4c00c0301a03a0100400b0057d4260635d4bd9cfded03cee5da3f8bec17c343a53955b8fa1fd0de02800625c4c00c0301a03a0100400b75f5d40103f0bc02a0a56e04179c344cda7f05dd5432018265cd07fafe76e0e40000400312e260060180d05201002ebfce7a832de031d601800312e260060180d00401002c2605e0c6ba97b39f08c198050991367e169868046e683fb69afe058d100a0018971300300c0680200b5e0bd83fc180140000100b0140080030e00e02c00624c4b8980d01d00e022f45f700e0000d00c75e02805b9201400312625c4c004018060340740200899a81c4d09b,
0x1604ad101411ae1c3a41103741dd501e0018940300400502c3e99a02800312e260020180d00b03813c3ed8611b5c40980011e24312625c4c0040180603407402007016028080120267b40a06c0135f5cdc30d117822a58f722ee5da42ab3e0783e870b0f6580fddf0d74e89939973033613d0083c0240006e0ee1f8fb30d7396b71200100e0280801f0d4e46cc2da6343a517b9e63607c0006e3ecc36d6e240020180100a02484d6b0355b576aed81f0001b84830dc4989400804014040093640ee235ce39d0d6e5eed31b63950cda8f34ad7c8a83132a68530d81e00189713003016a7c46b9a03800312e2603a010040023c278a1c43b01c059a701b0000143481b00a00312e260060180d002add1eed1364b0c1e00a81500189312e2600200c0301a03a01004007016008050100247ccfc06f6e968a3c47e02a1d03acb7b11636c3418bd6a726a3269eedcd6d06b8ad34d89b148f4bdc98afc426954b3a14,
0x1905c44baa568e68384b73455fc0600007011712625c4c004018060340740200800e02c0100a00a11c0a98f02905d76c3275559ef73b8b5276c3606f7a0749a40186eaff004bf2110a95cd3ec79804dd231a01a4b52e8090018971300300c0680e80401600809005b272deecabe02a00312e260060680e80b004028090055b32dd5f5670657bdc702f02800312004014040090052324c26d0ed4bac4d8c52f60404c0001d0108ac6d23701a0008c01d0100288ca2b1b48dc04800c49897130010060180d01d008020058020140400904c0c6ba97b39f08c1980a80503804ddd0090d00780fb960e8e6e83baa786f3c0dc7da3c0340a5dd00a000370771207da34e24c4b8980080603402c0801201b552aadde01a0000686e1207da34c7cc498971300100c0680e807016049ce0220d4e5ea8b1b638c751b8d62684c2f0d4270754cb4a141de8385c24701a0003808dc4a0120581f00024312e260060180d01d,
0x360002900b01213c0a80007412312625c4c004018060340100400b0040280900910b64e5b80d75104ddc9a43470e96b07109f4e44688eb36c798fd1fa404708ed1263896c0a00006f8971300300c0680400b024026ec04f026d1046b4802941a1f54987a7480980006ec2b12625c4d89c0d0070040156cc00b520500008913026712625c4c004018060340740580a02004802809b270fa5bd0601b524e9017032b594751f7c4f2e72119254f6112b1ca64c7e61ce24ca04c0000300c07404010024014d2bcf01a00312625c4c004018060340740200800e02c0100a0200480280995eb6561400b26ea8423b8b52ad437b4801800312625c4c004018060340740200800e02c05010024014f356e402081ba06899b4fc11c177550c8060093dc1b0edbb8839000048000838931280103407403b3f6e802404800c4a0680e81200a030f7045012cfc060000d81bb12e260060180d01d00802c0100a02004802c30,
0x2204be250020280801200a02661d1f9c82388c92a44ad227131c62e9958fa4003600312625c4c00401806034074040070160080801200a0256c98f58410dd4013108215a23489f1489da3ae3c0749830140000200101039a776a481300189312e260060180d01d0080200380b0040280801200a030f886c026f0e5b80d8390bd75bb405ccdc08d1d0ca1999ec1b652e61a80cd2114e006000c4a00c0301a03a020058020200156140075535ddc1db02600312625c4c004018060340740200800e02c0100a02004802809018104214ae02681444c17b26ea25b8140d904dd6bb9346692cdb1f71a5acb2303652418864b49b2e188e0eb9c85467f00c0002604ce24c4c004018060340740580a02004802809bb10faa4b6d02c05d45bcb75d3908cd3263e895c69646063d2a0014000124018060340740400b0180540986c02806ddc3b979eea9758130018971300300c0680400b02004802d4180c764edd92,
0x60180d01d00802c050100137620bba80270faa4b6d03005945bae7973908cbd87ae8958e4c39c5470b23031e938c0980009214029e24c4b8980080300c0680200801600805010012050360197872dc06d067512be17aeb773649da1a405c7644481b0e2b59558365b423af18140000e8240500f38931280100c0100380b014025ad07771e0d446ad6a3f4808e11da24c6d8e4baa5f3bcb1cb56488340d8000a014c37625c4c004018060340740380b004028080095b2b0976baa750065c4b8a62806ec93b405d4f446b850320002206e5d6c2d86dadc498940080300c01c0100a02004802809b50e28420cb3b00b81780ea8aa45bc333bc806c000500a62244c099616c36d6e24c4b8980080300c0100380a020024eabb97224a9fc5e33497884688e5b40d960071a3ec15c652023896c0c800c4b898018060340740400b004028080120137600a4b7a0c0361f5493a405c0cad67c4f2dec01b6882361e814,
0xc0680e80401002c0100a020014049eb02a030099f10d801d0288582f0be09c28a3a01c000500a61502a86ec498980080300c0680e80400e02c0100a020cf60d8147872dc06c1c5d6ee6c93b4348418ec88980f601a8391210e40038000a014c3730b61b6b712e2600601803802014025613aa7510bc0a38a031649da02ea7a235c28140001b975e24002048048cb3aac518e0843b0038d6908a71094a83770300002806e11226585b0db5b8971300100601802007014040eab9175a0b883337217600d6908720050000440a014f12e2600200c0301a03a010040070160080501001211a5701440a2260b8130d90be0981975b2be14337852a2c0c16b2c8c0d94906a5e430a84b49b2e198d1161ce8dd8e2440260004c099c4b8980080300c0680e80400e02c0501002401404ad9585631c8bb975afe2141a4852a2c0c16b2c8c0c8310c96806400001020015c6d1c218c7d060180001402989813389713001,
0xc4b89801806034074020080160080501200a006b73bb93d69e57cb100200312e260060180d01d00802005802014048028090034fc0381c10b63ec641a01927ad3caf0020003606fc4b8980180603402c0ab6d02c05e1f2867c403c06000c4b8980180603402c0801200aee5da51ec9601c00625c4c00c0301a00802005802014048028090c401c25b9295d2bc063aa01a00408d8c1081b0f042f56ad34070010018980180603a01001005bb0c1008800c4c00c0301a017605a6811042034006260060180d01d01002c0100d3c4fe006000c498971300300c0680e80401002c0100a02004802809b45639d53a89633de58067108215a129496466e2382e56a6d00618b026330008fe0eae1cb3165a940040000103a0200100abe8c511192c9320040000102004802d2f63d2cc0980024e4e0040020144d51980c00189713003
]
private def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1]
private lemma units_ok (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = true) (c2 : rows 0 4 = true)
    (a : Nat → Bool) (ha : ∀ (i : Fin 8) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) :
    ∀ cl ∈ units, validCl a cl := by
  intro cl hcl
  unfold units at hcl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨by decide, 0, Or.inl ⟨by decide, by have h := ha 0 0; simp at h; exact h.trans c0⟩⟩
  · exact ⟨by decide, 3, Or.inl ⟨by decide, by have h := ha 0 3; simp at h; exact h.trans c1⟩⟩
  · exact ⟨by decide, 4, Or.inl ⟨by decide, by have h := ha 0 4; simp at h; exact h.trans c2⟩⟩
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal 11 11 2047 255 748 71 0xfeeeff800000000000000000000000000000000014020000080000005e810068a000a82005ef98000c1fd3fe8000000000dc6dc80000000005c97680000000000000000000000000000000080000042380080ea000480080000000004d02cc000441007fff7effdffaff5fb40275209af2ce0f4c70080d12df3fe7b167679f913de7d1a177beb10fdf91d9658fdfd00000000000fbc00000000000bfc0000000000008b2a400000000008b0a600100448008b2f69dfb9e783d02010080041100720459080041100fed7fdfc0067ff3000000000000400008010000000080aef1360df5da581e864fc7c00566f2000000800000000000000800000000000000600000000000800f00000000000000000000000000000000840052401b8dc64410b03d40801487d4feffeff77fff3ffffffffafdffffffffefb7ffffaf00980000000000 chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl)
    (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = true) (c1 : rows 0 3 = true) (c2 : rows 0 4 = true) : HasClique 8 31960512 rows := by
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
  have hAll : ∀ cl ∈ filterMask 0xfeeeff800000000000000000000000000000000014020000080000005e810068a000a82005ef98000c1fd3fe8000000000dc6dc80000000005c97680000000000000000000000000000000080000042380080ea000480080000000004d02cc000441007fff7effdffaff5fb40275209af2ce0f4c70080d12df3fe7b167679f913de7d1a177beb10fdf91d9658fdfd00000000000fbc00000000000bfc0000000000008b2a400000000008b0a600100448008b2f69dfb9e783d02010080041100720459080041100fed7fdfc0067ff3000000000000400008010000000080aef1360df5da581e864fc7c00566f2000000800000000000000800000000000000600000000000800f00000000000000000000000000000000840052401b8dc64410b03d40801487d4feffeff77fff3ffffffffafdffffffffefb7ffffaf00980000000000 baseF ++ seg2, validCl a0 cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree 11 (filterMask 0xfeeeff800000000000000000000000000000000014020000080000005e810068a000a82005ef98000c1fd3fe8000000000dc6dc80000000005c97680000000000000000000000000000000080000042380080ea000480080000000004d02cc000441007fff7effdffaff5fb40275209af2ce0f4c70080d12df3fe7b167679f913de7d1a177beb10fdf91d9658fdfd00000000000fbc00000000000bfc0000000000008b2a400000000008b0a600100448008b2f69dfb9e783d02010080041100720459080041100fed7fdfc0067ff3000000000000400008010000000080aef1360df5da581e864fc7c00566f2000000800000000000000800000000000000600000000000800f00000000000000000000000000000000840052401b8dc64410b03d40801487d4feffeff77fff3ffffffffafdffffffffefb7ffffaf00980000000000 baseF ++ seg2) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound _ t _ _ (loadTree_all hAll hload) hc

private def unitsA : List (Nat × Nat) := [(0,1),(0,8),(0,16),(0,32),(0,65536),(0,524288),(0,1048576),(0,2097152),(0,79228162514264337593543950336),(0,633825300114114700748351602688),(0,1267650600228229401496703205376),(0,2535301200456458802993406410752),(0,5192296858534827628530496329220096),(0,41538374868278621028243970633760768),(0,83076749736557242056487941267521536),(0,166153499473114484112975882535043072)]
private def baseFA : List (Nat × Nat) :=
  ramseyClauses 8 31960512 ++ unitsA
private def chunks_gA_0 : List Nat := [
0xbbdeaf68a4c81836002a156e976bc5ea8824c0029103b64a894653c00007ec97d118b8ca648008ac96514d9200ba5d6ed79bd26077805128ca780005fd92cb22e00005229b2a2646bf802e975bb5def179bd5ed3206450f1100a4c0aafd44005d2eb76bbde2f37abda6c7a3e45a640c0b4526044351dd7a882779dfa6cba213c97400ba5def17b9b8fc84f379800a855bec06284dbf000c46465df40175bb5def37abdd0684542aafe1262af002e975bb5def179bd5ee0d44b84d974f528149844731dc4f0797bd2aa6663459a3e8043d7a8800ba5def17ba24dc7ef7289718b4400150ab78758fdf25364b2c8b44005d6ed77bcdeaf744a0d08ab06000fc8041baddef37a84aea0c545d0001009ba5d6ed77bc5e6f57b4426c783d452640d7c,
0x2a156e89f1fe0df182005d2eb76bbde2f37abda6c198145e0840354c029103c65444b45c6232800542add13e3fc1be8b45c65328004731b230600ba5def17b460e44cc99b90a018200165758100090683dba5d6ed77bc5e6f57c4d8311637460e44d81a0d0a8654be002e976bc5eb01361f909e58100098502aba5d6ed78bd221300a13002e977bc5ed93371fbd8b45c6260000542aaea245a2e32992002896d94ba005d2eb76bbde2f37abda26f81b5d03116371f07e8342a19503e0001812e975bb5def179bd5ed129abe06d740c458dc7c1fa0d08a8555f420b42d000b6e975bb5def17abd87ee1361f909e42a4c029e8881e1148e8a0330ca0cc31dc4f0793359cfc807487c0174bbde2f780798aa6e3f7b324b01f0006c3e22125d2eb76,
0x2931a2a46650018ec82432000221e5d2eb77bc5e6f68e0482918394e81c3e8b062704ef3bf07c0144133cc3e00baddaef79bd5ed341f03a66f802a0d08a855a18d57a625d8213638858080174baddaef78bcdeaf6cab84d87e42010806a980502d10e5793d08a471430cc771661e4cd5942a1e5c02005d2eb76bbde2f37abd8093838460251c3b1e235300b72d26a48b0a8acd7243ab9cdee8010000408065d6ef78bcdeaf6e5b92307349a922cd6267f17ee279921f900e901000f07a3ddddcae5005d2eb76bbde2f37abdb2810094426c703b1e260168b15b10a855c20830aa1293b994001fe0df185005d2ef78bdcdc85002896d88c400150ab787590b07022845cc8c8c2002e975bb5def179bd5ed9438460806a980502d162b79e099400,
0x2e319ce00118e6e975bb5def179bd5ee892e4481dcef3b8cdc7ec50622c6c98050adec58b99e50684723900175bbde6f69b15bdca25c62b1400542add2eb78bca7c7ee70623c6d8205279ce00190dc7b74baddef17945a6c1944005d6ed77bcdeaf69b1eb9c14981b3e4a25c6339c000804dd2eb76bbde2f37abda21363d4481dcef3148ad169805cb800542ab8d90ca73802e8a050941c600ba5d6ed77bc5e6f57b0fb9d3a0744ba5183a13238157eb8cdc84ff2b5c8f0814138c3e0013dd2eb77bc5e6f62645a6c1826000201374baddaef78bcdeaf68e4e0e87c8b05a6052e99b909fe5a2db15d2002a156f0eb2140490c663941d200118e6e975bb5def179bd5ed180804a39383d4481dcef3148ad169805b9c00542ade1d6c86539c0050,
0xbb5def179bd5ed32231cd11e4e44f03116364c029e8476198ee2783cd2aa6688f2150ce84f002e975bb5def179bd5ee762d4d8ad1e0b4f0a46af528149cf713c1e695533447cfe8073278006131b362a46738001009ba5d6ed77bc5e6f57b4426c522b45a6016e4005d2eb76bbde2f37abdb153a074499d183a13239fa0a23b08c9713c1e6935235c8d0a877519c000804dd2eb76bbde2f37abda39383a1f22c169814bf48e486114cc8cdb89e0f267b49fd00e6338004639ba5d6ed77bc5e6f57b79230100947270522b45a6016c5005d2eb76bc5e6f41f628f06a88052603e00ba5d6ed77bc5e6f57b722640e89108dd160b06261ce09be4dc7ef362b1400542adf65d182d16d8d7c00144b8c697002e976bc5e910291d3cca855718fdf251,
0xdd6ed77bc5e6f57b614dc7e424c05d685028964b73f440e879101ba240e2b4c88d36f8238699ec200006eb76bc5e6f467460e4748e4e81c2e9861150ab38212d8a17d8a30c0174bbde2f7371f90968512dcfc54f7114418400ba5d6ef78bcdeccf719b8fc84b428964b73f610e53a144e09cce00ba5d6ed78bcde83e2b4e0513a234f51ea06835d7d06dc61000f079bc5e6bf1c931a13c002a156e975bc5e6703f212da80512d8b4729d0a09d38670010aeb76bbde6f57b7207c542b4d8516a474c88df02d003e62c220f802e975bb5def179bd5ec5a0202a283f41a1150aabb04025103a1e2f0b50a01002e975bb5def179bd5ec3f709b0fc84674f01d12211ba2c169879099c8297a940a4c231dc4f0797bd2aa66634569011f0f802e975,
0x780dc7a8b4dc64b41a5c3080174baddaef78bcdeaf6c24d0887888338d5b8064c8e42ce6b8cdc7e42599588ae8a3d40d06bab206c067001e0f374bad59a2e135ba000542add13e3f212d5f06273002e975bb5def179bd5ed86542ab72d8a024940a25b788dd12074c8e5f06266069362b73b9aa26ba7b700175bb5e6f54e35d41ce003c1e6b35f35398003f215d2eb76bc5e6f4b628145f8374481d6a474cbe072dc005d2eb78bc99c0c16462747267005d2f0676195118399c1096d402809e28488999c0174bbde2f737212cd685b618000205baddaf179bd30d84542ab71c61750140a2981b3bc74f161000023f215d6ed78bcde96c502896db8391d22132070ba2530211b3f1b8000090aeb76bc5e6f4020f8d86e8903ad48e9911be1b800,
0xbb5def179bd5ed34351e3a932070a2f088462417112375c19636ea000e6e975bb5def179bd5ee164523b000e1444a6c7aea005d2eb76bbde2f37abda80b65db61a0d6dc73428729903851129b108de184b13b9e9e78b09d9bcdc000b86a3cba5d6ed78bca21301773002e975bb5def179bd5ee8a201a8f1b8394c81c28894d8dc4ee7a79e1bc753b485b800ba5d6ed78bcde9df0b1b989800744b700174baddaef78bcdeaf667450140c994d371cd719b90966562d16ee47840a0a22381ea302c881dca504002a156e9789c1096b403119090e61c0a2245089b98003fa35d2f016470a62e247c39800201add2ef78bdb09e7371f909665a2d915ec3d15bdca71a6e000a855610fc84b531121f0387d3080174baddef179bda7c2ca126940a463,
0xbcdec6806442642c391ea3e6e3f212ccb4f647800a855ba5e2e6eb1f9096e5a89948c6f8658491e2a739f2cae54780186542abc87e421a48170b92d8d000523245240001a0e47b74baddaef78bcdea40b85b94d36f90a5fc2498155b9ce9ea4544d63400118b6b98994a40005bae0c8b7001148eb78a802e97876940a4a4790005c321a8dee975bb5def17945a602432005d2eb76bbde2f37abda0adf422a15686bb752280a064ca697a16100d4c488858e050e786922d86835d3cf0dd371be40ea005d2eb76bbde2f37abdb700a164426878ea005d6ed79bd371d4e67926428bc2d12218dc0008c7374baddaef78bcdeaf70a201148c5b5e05216365e991161a6705d102973bca906ba7bc80174bb5e2f4e7a3b9c00783cd6abe7079002e975,
0xbcdeaf6b322a6840357a2cc0174baddaef78bcdeaf62e4d2dd320759148a664448846ef514bd08b18170000223bb5def17abdadcbc5f5901de829152c490f52822116170d3356e0000adaeb76bbde2f37abd940a2f514bd08eb503a246e3d4d851d148a89a0d7563dd856e00100b86a3c7a3d4c62e005d2eb76bbde2f37abdba8060444a68363247dbe84542ac1d6e064c8f6105a2e0e57cc00b2207698090a1ce48b61adcb243b1faba8f005d2eb76bbde2f37abda2873093119132b7244207c8b0957828c15b802e975bbde2f37b51290284b2edb0d06b4d8fac2763bb816e00ba5d6ed77bc5e6f57b47a280c991eade6e3f212ccb4f647800a8cb212dcb45b892dc0174baddaf179bd3b0a051768ed3012c00594acb000c47974baddaef78,
0x5914836f5148f114065891de801005d2eb76bbde2f37b028040cb1239213a07325c4f149a91a0d6dd429be5e01005daf4b203bd21c24038003829155d2eb77bcded1c164586918274e01c0174baddef179bda345c9a00ad0a051b89e29352341adbc803acc0020000dd6ed78bcded3c234e81d645fb91e0f47b900a118144e0ae560100006eb76bc5e6f57b4f2c40eb22917ee4783d1edea2846051382b95a78004724192e976bbde2f57b593d0522a7a941108b0b8699a9e00088623cba5d6ed77bc5e6f6f52814964b403a7472614f522a26835d5cfb5f17002eb76bbde6f57b170140cb123a6840357a0140174baddaef78bcdeaf68a172cd685028adc42234481d322e00006eb76bc5e6f57b013d5ee291bbd2824223a240eb15b802eb77,
0xbd5ed1e8a0101022981b22c2605448852029030fc84fc2894d7204005d2f0f12894d480600134a0525c8140174baddaef78bcdeaf6c34795534201a8f0649044a60248b15a6c32991c811dc428bc54080025148a664663ecb404005d2eb76bbde2f37abd99c04e6020fc84a72a1556c502896c0a990308512194d81c4e2b8b0080103821900e00ba5daef78bd5ec02900324c28199e8e9f83744818002715be40c00118e484019d4f45a05005d2eb76bbde2f37abdcdca8557185d405028a606cef1d3c40800ba5d6ed77bc5e6f57b6199ca89a100f120021f9096c5028bf06e8915a6df6480cad40400ba5d6ed77bc5eaf60150124a051b64dada59788acd0693527d2614710080174baddaef78bcdeaf60247dc26d411f90a7c0101811129a,
0x14cf42ab523be0ce00ba5d6ed77bc5e6f57b412686a670acf44e284986512370e148c6fa232e0ce00baddaf37a61264ce00b75d2eb77bc5e6f68273ce84021169916a1574522a26b2f80209052d8b40174baddaef78bcdeaf61b16880422344a653418440e852194d8ac5cc72918e2e1b00168b91617002ed7a338b43092140a67a155a91df02d005d2eb76bbde2f37abda3d34351e2482d3d138e526990ca246e1c2918df4465c0b400fb7e1703800b75d2eb76bbde2f37abdb9c029011a542ae8a4544d61b005d2eb76bbde2f37abda0ad9372a1553e150b22132a126940a4630bbc04237480f450297797232170008c5839baddaf401480a42f4ca81a02e00baddef37b03544f079ab1b25017001a0d77700d58f0d603002e975bb5def179,
0x28145da2873a40d21344891321551190d9513c1e6aa6ab3038006835ddef601aa9e69e6c005d146a50b1a400301c8eae975bb5def179bd80640884c854309a5108920270ca6cce00ba5d6ed77bc5e6f57b00a2a6d371c8e9e41376934a0524ca2cc6194d89d20221f26822cd2d4101c00ba5d6ed77bc5e6f57b478102e03070fc849a100d464904c22424a72aa2c569b0cc55f0287d1711016568100174baddaef78bcdeaf68f4d4dc40352a8c920894c049165f15a6c50880b06533815194c72f007000060e08862e975bbde2f37abda2130364584c529010a240600ba5e1dc5229ce42ca52f802e975bb5def179bd5ed04171f9094e542a86cbe6710085129a0c220502934865362b172bca4638b85c00b5c19922e69005daf482338612428,
0x122642aac23c041e00baddaef79bd5ed1e8281140a20f4b8ed30125d059600f005d2ed78bd2202cba0783c0174baddaef78bcdeaf68f3d8a052980922c56c90a85a2a991245ca453582080174bb5def17abda202c0f458ad927b0003c2413ba5e2f401565f4c689124501e00bb5e91f3a0e0443091490a438004787050299e855f1150e002ed7a00a482d3d13b242491152b0c61c0e002e975bb5def179bd5ec027a1108d329a0885430884c2b08f01149e80176bd006747a088612292149e80175bb5def37abd805343c4905a7a271ca4d33200cae08a4656049282a7d1e80172ba5d6f1790099cd338a19a0d63faa1a80174bb5def17abdd1e907834802eb76bbde6f57ba8544f067005d2eb76bbde2f37abda3ed9372a15670eb0719dd849,
0xba5d6ed77bc5e5d4bba183ad86835b55ac063c1e420a02d975bc763f4d00c000a85ae8dd42a1d424e32cd42000ba5d6ed77bc5e6f57b0703d14101008d32145e118910c07002eb76bbdeaf6dcb6905214ca6af428bc221e0f293138aeac738f8400068385d0d2d20780020150b5d2eb77bc5e6f57b00af7064844265780548085121a458da170d1c0380025140a61605005d2eb76bbde2f37abda3c080e1f9094e542a9a81e8a0e08846994d0453034808a4548b0981628040011c9001560515c34005d6ed77bcdeaf68f9d07078294d045221c005daef7abda3c3811488a9281302bf0a2535c8700175bb5def37abda3c38134a0a856930cc5532397c0700174bb5e2f434448700174baddaf179bd23cf41c0784430884c0a6045028ac02689,
0x458d80a00ba5d6ed77bcdeaf68fb7a40d44e08b9922364a04cd8144c8e61440b69a0e071699380175bbde6f69b138ba1445609b00175bb5def37abd804d49a1aa44249415a4c284e4c8e61647601380174baddaef78bcdeaf706138e5329b0ca24649a08afc8a47861a80175bb5def37abd8060e398490490998409d20221a045341c005d2eb76bbde2f37abda3c38034d0806a32482253012458ad364e0caf82c880291d8005001008a467d1380174baddaf179bd23e0e0e73a4038150b264710822092dc6b391cd12136a0700174baddaef78bcdeaf6100e046bc241c2fc8708b7170d6734b04e9079ae0700174baddef17b47af8805b361a69167381e6aa1c000784423baddef75e08a682000138a2e975bb5e2f37a8416910160c2f81c00,
0x25be84542a8180b6c341adaad63c1e41c0345050402144a68221345a606c03005daef7abd806976d0e0c42811488d928138f9d8eee00a0004e301cdd6ed77bcded329b0a0500175bb5def37abd805343548849282b4985132398f1b4dcdf18802e774baddaef78bcdeaf601138e44cd64ca6c32a22619512324d045b26e434cc380035dd2eb76bbde2f37abda3c069a100d4654b44a60248b15a6c32990e0c42c8814478da6e6f80c017400a8db45c2e9d8ff6b1880062391e5d2ed7883059101c00592e975bb5def179bd5ec1c8a1cc24c4644c87020144d89e468543cd41c00ba5daef7abd806da4b4809d4819498700176bd23c1c1c1ca412a15080380124bc1d8fcec2d976681c005d2eb76bbde2f37abd815141c27088429a08a242698,
0x4c26c6cc72301c5c380b8004a2814dd6ef7b008101c1c0eb90429b0c86b06ad29c5c3400baddaf37a0b8705815042659050295120a2c005daef7abd8040a279e82c18ac2291d22931a8e2062c005d2ef78bd8055a5129a2c6f0513800583a1e5d2eb76bbde2f57b0086c4e2111a2532150ca6c3a0722919580b458d98e528b86c001d128a45774baddaef7abd8151698058740177bd8042f3d0a82307851b0b9280b5709c000d0c5daef79bd5ec0a0a4d0d5301e000040a26724f43800b95d2f00102838ce699c0fc8468b681a0450288502a16043202800a051aeb7900ab4160c5611d39011c0500174bc0144ce446038001e1108ee975bbde2f69d0aa68308c1d2380c00ba5d6ed78bcde802039b5047e42530140174baddaef78bcdeaf68f,
0xba5d6ed78bcde802021283eda201088d12990ccb95a0b561153036038983e07005d6ed77bcdeaf667ac542a27912802e977bc5ec080e0b83c28f3115c66e3f213fcad7201a30343a0523828002a156e975bc5e402049c0fc856d1108d3b01240d0148e1d23010e96316c0e14005d2eb76bbde2f37abd80429719b8fc853c03079101b10085120312dccb059550653223800762206005def60101821c8ff2d2a80600140cc74ff2dc004a003ca12e975bb5e6f40168362a0680d802e977bc5ec0204030382f0028145560b0d524d06b921d4ed3003000f081bb004d2686b8680175bc99ea41700150ab74baddaef78bcdeaf6040a07910174f85410a12926537441c3b828001f90ae975bb5def179bd5ec02170d8b04021448685a5229ac0160c,
0xbc5e91214005d2ed78bd2201800060141600058141400050141200048141000040140e001f90ae975bb5def179bd5ec0204038542c0872221329b1ea24260d28148c7021e26822ae23410080000abd605c06802e976bc5e802070a03604515684826ac23a24490103802e975bb5e2f37a06a20521d4c04424c9068001a18bb5e6f404051ec529806802ef7b0081439029e9455a12062b0c493808e02800ba5d6ed77bc5e6f57b0081844234d04430ac23a2131011481c0176bd0040a1c9e8e4750123a49580a03002e975bb5def179bd5ec02040322828029b8fe78221188532890caa8b45c5582d30368800800542add00407718253e02000fee976bc5e80407040265c881d0f04a1f2316d8c07000bc6c37baddaf20102b29600b4c0940042,
0xba5e292a6005d2ef78bdd214a00bbdec033c51802ed7a00ced4400ba5e272a1005d2ef78bdcdd4000ba5daf17a9b27c0126bca780122bda74011cbc2700111bda6c0110bda68010fbd264010ebd260010cbca5c010bbca58010abca540109bca500108bca4c0107bca480100bda4400ffbda4000febd23c00fdbd23800efbc23400edbc23000ecbc22c00ebbc22800e1baa2400db00a2000da00a1c00d900a0800d1ba20400c1ba9f800bfba9ec00beba9e800af009b000ae009a800ad009a400ac00958017700aac9c00bb805544c005d802a925802ec01540cc00a5ba0c800a3ba0c400a2ba0c00175bbde6f69b17802eb77bcded342d005d6ed79bd2645800baddaf37a4c0a00174bc2304a00ba5def17b4587c0174bbde2f68a0b002e976,
0xd83074a75506ac46b338009a22338a0ac471da0d225028938260b0a0bc483e8d934002abd09ae61f099e50684058505e3d9520c001109024377362098ce0016844505622a40541f05930b89a26800a855020589a8a1c8e8182c04025185031bc82619189719a04000fc8406038200a0c178f05a111a0f4281306948c66a234109a00808b068340001844231684450562398e02298a0180004452b04c4d0a81c582f1c010004d45940a25b18a30241305850502f180e0c83b1f4609a001c8e8188c0c134a463048b460131119cd06bb12a1ca4d005e4cea993a0d0b5b33801c805028018a05580028805578004c0513002ef7bb8ab80176bd5c15a00ba5e2d8ac0055402ab005d6f35355002eb77bcdeea2a9005daf401a62a00174bc5294e00,
0xf8f806001280c2c0d30184968e048e0665e17862e40b7280c000d529a0d6ab3ea741a003c1e54cab3403400391d0311c62048cc06000100c1aa01fa8c40210a0b422130f8a06c02001541a1c03820182f138582a2c5785026382f834003aba5e008272492850360f84ddcaf1605548270028438161707850351b07c260b0a0c09452299915e6c2d4603800095e03e311b944a6f0170007578020a06c1f098c0a45378870003f210700e08028304e160a8b15e1409834a05282834003a1e0105036171b0c66a138009a11090105a200e09c3800141586a362291c3e130a0855e1c819340011048305a3c0200008a0570fc84a32681c100c26170064e090a0760300134b0592602c3e4e2995cce914d8ac9a001108c582d08864502a481159c18,
0xfa1c56763fcb41e001108d5c04140cc8a47470980a2a0f84c28214d29d5466345990a82070001a160703c50332291cbc63258211c1812408a2141684c76e5b1332d019178e0e47455034001109024181f1692ca05231a3c483b470f89119078004c05070245033148a88e630f84c28244c838017b0612cc21db99e4f87d960380023020a0664731a3852990680006ae3c1e41c20108501e230b0789650290345e070587c9c3640a253068359990e809880c002c570645e4c231201a1e04025028907a090a6db503c000e0ba98d06b0e2c122502892c9c08058945e3807002468e23920dc6f9787000031085038230b0789652318cc141f1b2600600160645e0d048cc8e6347075321c0003096520ea3c1a000705c0607040bc9652318cc148f,
0xe044181f168ee1a961f050702c0a9a4ba19361963422000483822140746c1f26854262c0a2bc3a000103c241d058bd24261c0d03a00bc00414030e0443e1d168dc416d341c0e31d11000040d07849242681174d215038b05e380e800040f0e0105006201042e0c0441872944b8d40c000901886442b01cd4060004838062681c100c0b9148c6a03000040e0784838921d018100c03002eb79010341c0f092ee8607040305ebc2d05c2c15162f4c4384a8d52c1c000e87802092542e0006838aa12000341c5407802eb77bcdec054207002eb76bcde8054106802eb79015bc06000127d5a3f21288060d10084282d0884c3e281b008000d571e0f20e07a44a051258249c131991c282447034002602a713c683583c664523a08da6e9903c000a,
0x207842010d06c4601000081a0f090600805af0e1162f2e82c6204000a00a08000241402018341c120e0603a1902018220c168ec1007028545e2c1c258c46319088b64fb19d4ec88028003e02018341e120c0743204831e84c5b458806e010da1cec77928200016020180002018341e120e0183a19020a0200154068f22303820183a0b968b68a1b1f91b1f3b4c49e04000081c0f090750485431ecc4639988c000207848380610840108a1d0302000108d838140f84c420001864d6190000c32680e80158180c8000403068381e120e0182c1d2010444110c0a018291da552e381781c161f1b1ec8663499719e190a090021a0dd88e75c0c002ef7b00a955268a6804017501049807a0a88800120e90c88222b01cd41d005e4120a010341c12,
0x1e120e0600c080081c2a2f160e07a140987d1436008000403030141106
]
private def chunks_gA : List Nat := List.flatten [chunks_gA_0]
private lemma unitsA_ok (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = false) (c1 : rows 0 3 = false) (c2 : rows 0 4 = false) (c3 : rows 0 5 = false) (c4 : rows 1 0 = false) (c5 : rows 1 3 = false) (c6 : rows 1 4 = false) (c7 : rows 1 5 = false) (c8 : rows 6 0 = false) (c9 : rows 6 3 = false) (c10 : rows 6 4 = false) (c11 : rows 6 5 = false) (c12 : rows 7 0 = false) (c13 : rows 7 3 = false) (c14 : rows 7 4 = false) (c15 : rows 7 5 = false)
    (a : Nat → Bool) (ha : ∀ (i : Fin 8) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) :
    ∀ cl ∈ unitsA, validCl a cl := by
  intro cl hcl
  unfold unitsA at hcl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, 0, Or.inr ⟨by decide, by have h := ha 0 0; simp at h; exact h.trans c0⟩⟩
  · exact ⟨by decide, 3, Or.inr ⟨by decide, by have h := ha 0 3; simp at h; exact h.trans c1⟩⟩
  · exact ⟨by decide, 4, Or.inr ⟨by decide, by have h := ha 0 4; simp at h; exact h.trans c2⟩⟩
  · exact ⟨by decide, 5, Or.inr ⟨by decide, by have h := ha 0 5; simp at h; exact h.trans c3⟩⟩
  · exact ⟨by decide, 16, Or.inr ⟨by decide, by have h := ha 1 0; simp at h; exact h.trans c4⟩⟩
  · exact ⟨by decide, 19, Or.inr ⟨by decide, by have h := ha 1 3; simp at h; exact h.trans c5⟩⟩
  · exact ⟨by decide, 20, Or.inr ⟨by decide, by have h := ha 1 4; simp at h; exact h.trans c6⟩⟩
  · exact ⟨by decide, 21, Or.inr ⟨by decide, by have h := ha 1 5; simp at h; exact h.trans c7⟩⟩
  · exact ⟨by decide, 96, Or.inr ⟨by decide, by have h := ha 6 0; simp at h; exact h.trans c8⟩⟩
  · exact ⟨by decide, 99, Or.inr ⟨by decide, by have h := ha 6 3; simp at h; exact h.trans c9⟩⟩
  · exact ⟨by decide, 100, Or.inr ⟨by decide, by have h := ha 6 4; simp at h; exact h.trans c10⟩⟩
  · exact ⟨by decide, 101, Or.inr ⟨by decide, by have h := ha 6 5; simp at h; exact h.trans c11⟩⟩
  · exact ⟨by decide, 112, Or.inr ⟨by decide, by have h := ha 7 0; simp at h; exact h.trans c12⟩⟩
  · exact ⟨by decide, 115, Or.inr ⟨by decide, by have h := ha 7 3; simp at h; exact h.trans c13⟩⟩
  · exact ⟨by decide, 116, Or.inr ⟨by decide, by have h := ha 7 4; simp at h; exact h.trans c14⟩⟩
  · exact ⟨by decide, 117, Or.inr ⟨by decide, by have h := ha 7 5; simp at h; exact h.trans c15⟩⟩
private def checkFinalA (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseFA) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_finalA : checkFinalA 9 9 511 255 437 48 0xff000000ff0000000000000000000000000000000000000000000000000000000000000418f8000249800404a6800024090000000000783070f00000800f870f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000018280000087ca84e2e0210fffff97ffffff00ddd085c667e31fffffa7ffffff00000b781c1e97f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbfb160f5f04bfffff638fffffd28ac9fffc32ffc002c1f9f022 chunks_gA = true := by
  decide +kernel
private lemma glue_allA (rows : Fin 8 → Fin 16 → Bool) (c0 : rows 0 0 = false) (c1 : rows 0 3 = false) (c2 : rows 0 4 = false) (c3 : rows 0 5 = false) (c4 : rows 1 0 = false) (c5 : rows 1 3 = false) (c6 : rows 1 4 = false) (c7 : rows 1 5 = false) (c8 : rows 6 0 = false) (c9 : rows 6 3 = false) (c10 : rows 6 4 = false) (c11 : rows 6 5 = false) (c12 : rows 7 0 = false) (c13 : rows 7 3 = false) (c14 : rows 7 4 = false) (c15 : rows 7 5 = false) : HasClique 8 31960512 rows := by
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
  have hF : ∀ cl ∈ baseFA, validCl a0 cl := by
    intro cl hcl
    unfold baseFA at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact (hRam cl h1).1
    · exact unitsA_ok rows c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 a0 ha0 cl h2
  have hAll : ∀ cl ∈ filterMask 0xff000000ff0000000000000000000000000000000000000000000000000000000000000418f8000249800404a6800024090000000000783070f00000800f870f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000018280000087ca84e2e0210fffff97ffffff00ddd085c667e31fffffa7ffffff00000b781c1e97f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbfb160f5f04bfffff638fffffd28ac9fffc32ffc002c1f9f022 baseFA, validCl a0 cl := fun cl hcl => hF cl (mem_filterMask hcl)
  have hc := chk_finalA
  unfold checkFinalA at hc
  cases hload : loadTree 9 (filterMask 0xff000000ff0000000000000000000000000000000000000000000000000000000000000418f8000249800404a6800024090000000000783070f00000800f870f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000018280000087ca84e2e0210fffff97ffffff00ddd085c667e31fffffa7ffffff00000b781c1e97f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbfb160f5f04bfffff638fffffd28ac9fffc32ffc002c1f9f022 baseFA) with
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
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro rows hb
    have hc := glue_allA rows (hb 0 (by decide) 0 (by decide)) (hb 0 (by decide) 3 (by decide)) (hb 0 (by decide) 4 (by decide)) (hb 0 (by decide) 5 (by decide)) (hb 1 (by decide) 0 (by decide)) (hb 1 (by decide) 3 (by decide)) (hb 1 (by decide) 4 (by decide)) (hb 1 (by decide) 5 (by decide)) (hb 6 (by decide) 0 (by decide)) (hb 6 (by decide) 3 (by decide)) (hb 6 (by decide) 4 (by decide)) (hb 6 (by decide) 5 (by decide)) (hb 7 (by decide) 0 (by decide)) (hb 7 (by decide) 3 (by decide)) (hb 7 (by decide) 4 (by decide)) (hb 7 (by decide) 5 (by decide))
    dsimp only [HasClique, edgeBit] at hc
    exact hc
  · intro rows c0 c1 c2
    have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl := by
      intro a hF
      have l1 := h1 a hF
      have l2 := h2 a hF l1
      exact l2
    have hc := glue_all hS rows c0 c1 c2
    dsimp only [HasClique, edgeBit] at hc
    exact hc
end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
