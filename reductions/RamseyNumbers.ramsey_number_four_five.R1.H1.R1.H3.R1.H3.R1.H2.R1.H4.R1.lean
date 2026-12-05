import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Splits one gluing instance of the R(4,5) proof into consecutive segments of a single resolution
refutation. The clause list `baseF` is the CNF of the instance (Ramsey clauses and lex-leader symmetry clauses);
each hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,
which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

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
private def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6],
[3,1,2,0,4,6,5]
]
private def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[0,2,1,3,4,5,7,6,10,11,8,9,15,14,13,12],
[3,1,2,0,5,4,6,7,14,15,13,12,11,10,8,9],
[3,2,1,0,5,4,7,6,13,12,14,15,9,8,10,11],
[4,6,7,5,0,3,1,2,8,12,10,15,9,13,14,11],
[4,7,6,5,0,3,2,1,10,15,8,12,11,14,13,9],
[5,6,7,4,3,0,1,2,14,11,13,9,15,10,8,12],
[5,7,6,4,3,0,2,1,13,9,14,11,12,8,10,15]
]
private def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,10),(0,2,10),(0,3,10),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(1,0,10),(1,1,10),(1,2,10),(1,3,10),(1,4,10),(1,5,10),(1,6,10),(1,7,10)
]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 466056 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)
private def seg1_0 : List (Nat × Nat) := [
(0x908,0x30000),
(0x80608,0x8010000),
(0x80f08,0x10000),
(0x908,0x300000000),
(0x800000848,0x22000000000),
(0x10240000,0x2000000000003024),
(0x2001201100000000,0x100000000000000000000000000000000000),
(0x20000011a4020000,0x100000000000000000000000022000000003),
(0x2000006020000,0x801000000000000),
(0x818000000000948,0x10000000008090000),
(0x800000000000000c8,0x100000000000d00000),
(0x8800000000000003c8,0x0),
(0x80c0000080c0,0x100000000000900000),
(0x1008180,0x10100000),
(0x450040000,0x80200000000),
(0x2411240000,0x200000000),
(0x4280,0x202000000000),
(0x2001200100000000,0x100000000000000000000000000000000000),
(0x81c0c1000000000000,0x0),
(0x281400000000,0x800000000008900000),
(0x1004000050440000,0x2000000000000),
(0x14200000,0x8010000000000030),
(0x1500100000000,0x42000000001002),
(0x2002a4020000,0x1000000000),
(0x6000600,0x10100000000),
(0x1008180,0x18080000),
(0xf060000,0x1000000000007),
(0x48000004c8,0x400000000),
(0x41004100,0x4200000000),
(0x400c400c40,0x100000000),
(0x288,0x20000000000022880000),
(0x4000000448,0x800400000000),
(0x42100000,0x8040000000000000),
(0x450040000,0x800800000000),
(0x2001a04142100000,0x0),
(0x2000000068000000680,0x4800000),
(0x4000009040000,0x401000000000000),
(0x4000000848,0x100200000000),
(0x20120000,0x1000000000003012),
(0x8180,0x101000000000),
(0x1001102100000000,0x800000000000000000000000000000000000000000),
(0xf000f00,0x100000000),
(0x908,0x100200000000),
(0x3001300100000000,0x1000000000001010000),
(0x908,0x10000000000019080000),
(0x908,0x10000000009090000),
(0x10011001000000000908,0x200000000),
(0x100000281000000000,0x10800000000000000000),
(0x2004280,0x20280000),
(0x2004280,0x8200000),
(0x10000008900,0x41100000000),
(0x200000006a100000,0x20000000000030),
(0x509100004080,0x80000000040090000),
(0x10000a00100000000,0x10080000000000000000),
(0xf00100000000,0x80000000000090000),
(0x10000a00100000000,0x40080000000000000000),
(0x848,0x400200000000),
(0x10010000502100000000,0x40200000),
(0x6000600,0x80100000000),
(0x1002100210000,0x1000000000000000000000000000000000000000000),
(0x6003600000000,0x30),
(0x288,0x200400000000),
(0x80908,0x10020000),
(0x80188,0x30000000),
(0x608,0x500000000),
(0xa000a00000000000,0x800000000a0080000),
(0x4000010240000,0x10000000001030),
(0x6000600000000,0x800000000000e0000),
(0x804080400000000,0x800000000008840000),
(0x1004100400000000,0x20800000000000000000),
(0x8900,0x41100000000),
(0x102400000000,0x20800000000000000000),
(0x142000000000,0x8800000000000000000),
(0x80848,0x40020000),
(0x2840000000000000,0x200000000002a400000),
(0x410240188,0x600000000000),
(0x2012001650340188,0x0),
(0x1000010210000,0x2000000000003020),
(0x40004280,0x20040000),
(0x801c8,0x4060000),
(0x80000002c0000002c0,0x2400000),
(0x1500100000000,0x2000000005002),
(0x12000000160000,0x40000000000000000000000000000),
(0x8000008180,0x41000000000),
(0x800a800,0x40080000),
(0xa800,0x40280000),
(0xa0000000a840,0x10800000000080400000),
(0x1001100100000000,0x800000000000000000000000000000000000000000),
(0x40000002440,0x403000000000),
(0x2840,0x40200000000000000000),
(0x8180,0x10100000),
(0x2000a400a400,0x400000000),
(0x22000000260000,0x40000000000000000000000000000),
(0x20000000a800,0x22400000000),
(0x1004000050440000,0x20000000000000),
(0x2840,0x402000000000),
(0x8008900,0x4110000),
(0x2010201000000000,0x800000000020900000),
(0x8080016000000000948,0x80000000000000000000000000000),
(0x608,0x800400000000),
(0x100450242840,0x0),
(0x80000000000000948,0x20000000008020000),
(0x10001600,0x8010000),
(0x1000000095c0,0x3000000000),
(0x2400240000,0x2000000000002024),
(0x848,0x40000000000048480000),
(0x80088408840,0x1000000000),
(0x100000001440,0x801000000000),
(0x810000028140000,0x2004),
(0x10001600,0x1010000),
(0x80220000,0x400000000000c022),
(0x4001401100000000,0x40000000000000000000000000000000000000),
(0x10000401100000000,0x200000000040300000),
(0x140000001640,0x800000000000),
(0x14500408160000,0x0),
(0x12000022120000,0x20000000000000),
(0x10000042100000,0x2020000000000000),
(0x11401100000280,0x20002000000020),
(0x284400000000,0x4002000000002004),
(0x80428000000000000,0x800000000004a00000),
(0x1024000000000000,0x20800000000000000000),
(0x600000b860000,0x1011000000000000),
(0x10001002100000000,0x1000000000000000000000000000000000000000000),
(0x80000102100000608,0x8800000000000000000),
(0x11500151001440,0x2000200000002),
(0x1500151001440,0x12000600000002),
(0x700000805fc8,0x800000002648080000),
(0x700024801fc8,0x40800000002648080020),
(0x80000000000000608,0x1010000000000000000),
(0xf08,0x10000000000090000),
(0x10001002700060000,0x400000000000000000000000000000000000010000),
(0xa00200020000,0x40080000),
(0x1a00100000000,0x400000000a004),
(0x100000001600,0x10100000000),
(0x490401040000,0x200000),
(0x100000001600,0x80100000000),
(0x10000000500400000000,0x20080000000000000000),
(0x11021000000000000,0x20800000000000000000),
(0x188,0x300000000000),
(0x10800000988,0x100000000000),
(0xa00200020000,0x10080000),
(0x200000002c0000002c00,0x800000000000000000),
(0x800880488040000,0x8004),
(0x3c8,0x10000000000010880000),
(0x281000000000,0x10800000000000000000),
(0x1000050111200,0x20000001000030),
(0x80408540000,0x2000000000),
(0x948,0x200000000080a0000),
(0x2a00200000000,0x400000000a004),
(0x22842600000000,0x0),
(0x4003400340000,0x30),
(0x21042084210000,0x4000000000000),
(0x240000002400,0x800000000024800000),
(0x14001640,0x80000000),
(0x4001000040910000,0x1000000000000000),
(0x890400000900,0x1002000000000004),
(0x90408140000,0x2000020000),
(0x4280,0x82000000000),
(0x1440,0x801000000000),
(0x2000600060000,0x10000000000000000000000000000),
(0x8080948,0x20000),
(0x4804c8,0x8000000),
(0x807c8,0x18000000),
(0x21000011290000,0x2000000000000),
(0x210000b1390000,0x0),
(0x1600,0x11100000000),
(0x10001001100000000,0x200000000000000000000000000000000000),
(0x2000080820000,0x30000000008010),
(0x10000408100000000,0x200000000040a00000),
(0x200000000000000428,0x40000000000044080000),
(0x10000500510041fe8,0x200290000),
(0x200000112000001120,0x11000000),
(0x10000500500161fe8,0x200290007),
(0x4510419160000,0x0),
(0x500510361fe0,0x200090007),
(0x10010000506100000000,0x0),
(0x820000a6820000,0x30000000000000),
(0x400440040000,0x800000000000c004),
(0x10000501502141fe8,0x2011080000),
(0x988,0x10000000000011080000),
(0x8180,0x41000000000),
(0x10000000104100000000,0x1000000000001410000),
(0x1000000000000008900,0x44000000000000000000),
(0x80800000808,0x40000000000048080000),
(0xa812000003c8,0x10000000000000000000),
(0x400000000000000848,0x40000000000048080000),
(0x810089a0,0x0),
(0x40010000501100008180,0x0),
(0x3305102160000,0x1050),
(0x9a8,0x10000000001090000),
(0x8800000088,0x20000000000020880000),
(0xc0800000c08,0x10000000000090000),
(0x12000002160000,0x2000000000000000),
(0x1104100000000,0x10000000001050),
(0x100510068fa8,0x80000000000000000000000000200091017),
(0x22160000,0x1000000000001012),
(0x8120,0x5000000000),
(0x12011000000000000,0x10800000000000000000),
(0x10015021000000000000,0x40200000),
(0x8900c1000000000388,0x0),
(0x8180c1000000000000,0x80400000),
(0x1004504400000000,0x2000000000000),
(0x1000144042100000,0x8004000000000000),
(0x12000000120,0x40400000000001400000),
(0x400060fa8,0x10080000030000000000000000000000090017),
(0x65004a8061200,0x4020002000008000),
(0x20402c40,0x10000),
(0x10000501100000948,0x58480000),
(0x4080000000000000668,0x0),
(0x10000b00100020fa8,0x600098017),
(0x802000008020,0x40400000000000000000),
(0x4c0004004c0,0x4800000000000000000),
(0x10000b00100068fe8,0x40000000000000000000600090017),
(0x10000201100000000,0xa00000000000000000),
(0x160000,0x40000000000000040000000000052),
(0x890000204100000388,0x0),
(0x4090000204100000628,0x800000000000000000),
(0x10000a00100000000,0xc0000000000000000),
(0x8120,0x2400000000000000000),
(0x10000000000060fa8,0x10080000030000000000000000000000090017),
(0x100000001420,0x9000000000),
(0x800000a2800000a28,0x0),
(0x90000201100000908,0x10000000000018000000),
(0x10000000500063f28,0x80000000000000000000000000200090097),
(0x810000c08100000000,0x4000000000000000000),
(0x10000c08100000000,0x4000000000004800000),
(0x80000034800000348,0x0),
(0xa08280020000,0x200000),
(0x220022,0x0),
(0x21000080210021,0x400000000000400),
(0x10b01,0x0),
(0x104400040000,0x1100000),
(0x400000124,0x5000000000),
(0x104400040924,0x100002),
(0x80000000000000bd8,0x8900000),
(0x40014091000000000000,0x900000),
(0x8080000000000000918,0x1100000),
(0x23042680810000,0x0),
(0x10401100000000,0x400000000004401),
(0x1000000218,0x500000000),
(0x10101114290238,0x4000000001),
(0x10091009100000000,0x900000),
(0x81000000810,0x800000000008900000),
(0x12221200000000,0x20000000000000),
(0x2814,0x800000000008900000),
(0x10000000502000005020,0x40200000),
(0x8020802000000000,0x100000000080300000),
(0x88000003c80000,0x0),
(0x2010201300000000,0x3),
(0x281103c90818,0x2000000000000081),
(0x3c80000,0x3000000000000000),
(0x810281c000000000000,0x0),
(0x102000001020,0x100000000010300000),
(0x801480148,0x200000000),
(0x1400140000000000,0x800000000001c000000),
(0xa00100000814,0x880000000008900000),
(0x2000200320030000,0x3),
(0x80808100000000,0x400000000008401),
(0x408000006480000,0x20000000000000),
(0x20002300230000,0x3),
(0x100110610000,0x1000000000),
(0x80008300830000,0x3),
(0x1420000000000000,0x8800000000000000000),
(0x101420000000002814,0x800000000000000000),
(0x100000000000004210,0x800000000000c2000000),
(0x8020802000004210,0xc2300000),
(0x4800000c480000,0x80000000000000),
(0x180810000,0x101000000000),
(0x8102818000000000814,0x0),
(0x18102000000834,0x1080000018300080),
(0x810000000000000281c,0x0),
(0x8100000a0010000081c,0x0),
(0x2010000020130000,0x3),
(0x11201d001c,0x0),
(0x602000000000000,0x880000000000a020000),
(0x10021200000000281c,0xa020000),
(0x420000014280000,0x2000000000000000),
(0x1800280238,0x200000000000),
(0x100012081200000810,0x8020000),
(0xc08100000000,0x400000000000481),
(0x1000004210,0x6000000000),
(0x110610000,0x9000000000),
(0x904,0x40100000000),
(0x12021600000000,0x2000000000000000),
(0xa1a106690128,0x401),
(0x20092009200000000,0x900000),
(0x28012801200000000,0x80100000),
(0x180a18,0x200000),
(0x21902100000000,0x9000),
(0x4800000cc80000,0x0),
(0x3800000338,0x4000000000),
(0x4120c10000,0x100000000000),
(0x1000004014,0x800800000000),
(0x12c,0x5100000000),
(0x48000004c80000,0x480),
(0x4110c10000,0x1000000000),
(0x12221600000000,0x0),
(0x11004460d50000,0x2000000000000),
(0x81000040c10000,0x2000000000000),
(0x60ff0f08,0x10000000000000000001000000007),
(0x1160110000,0x800000000),
(0x60ff0f18,0x10000000000000000000000000007),
(0x1600,0x1100000000003000000),
(0x90000000900,0x20000000009020000),
(0x20a0c610640000,0x4001000000000007),
(0x100410640000,0x1000000000),
(0xa00210cd0000,0x30000000000007),
(0x28006800600000608,0x0),
(0x2020692000000000000,0x0),
(0x12000000120,0x2000000000003200000),
(0x1000004210,0x804000000000),
(0x22802600000000,0x8004),
(0x4000041040000,0x42000000000000),
(0x20036000000000000,0x80000000000000000000000300000),
(0x2100000000000004218,0x20000000000000000),
(0x1020102000000000,0x100000000010300000),
(0x1000002810,0x108000000000),
(0x82000083ca0000,0x1000000000000000),
(0x81800000,0x101000000000),
(0x1800000a18,0x100000000),
(0xd0b38,0x3),
(0x212,0x1000000000003120000),
(0x1200000012,0x1000000000001120000),
(0x210000000000000421a,0x0),
(0x1200000016,0x20000000000000000000000000000),
(0x1004100c10000008100,0xc0000000),
(0x100000081200000812,0x8020000),
(0x1000000000000008120,0x100000000080300000),
(0x120000000000000812c,0x0),
(0x200060006,0x20000000000000000000000000000),
(0x2810,0x200000000028300000),
(0xcd073e,0x1001300000),
(0x120004033e,0x10000000000000000004003300040),
(0x1200002216,0x0),
(0x104000440444,0x8000000080),
(0x20343103c90c38,0x8038300081),
(0xd0b38,0x1),
(0x8028800000000,0x2020000000000000),
(0x8a82ca00000000,0x0),
(0x122a1a000000000814,0xa000000),
(0x20000010210000,0x2000000001003),
(0x32000004340000,0x40080000),
(0x12a04142160000,0x0),
(0x8002a08200000000,0x1000000000000000),
(0x1020000014250000,0x0),
(0x2a08200000000,0x1000000000009000),
(0x280820000,0x101000000000),
(0x1400164000000000,0x20000000000000),
(0x1000520000000000,0x60000000000000),
(0x100c10000,0x3000000000),
(0x2a060880260000,0x0),
(0x1400000016400000,0x20000000000000),
(0xa08100000000,0x420000000008401),
(0xa08200000000,0x1000000000009002),
(0x1000000052000000,0x2020000000000000),
(0x10000000904,0x20100000000),
(0x1200000012c,0x100000000),
(0x50410000,0x2000000001003),
(0x81a000000120,0x100000000081100000),
(0x8002a08200000000,0x20000000000000),
(0x904,0x20100000000),
(0x180210000,0x5000000000),
(0x1104100000808,0x2000200001002),
(0x1001104100000808,0x2000200000002),
(0x1000000218,0x200400000000),
(0x100110610000,0x400000000000),
(0x2002a40200000000,0x10000000000000),
(0x1150010218,0x804000000000),
(0x918,0x40020000000001100000),
(0x40004090409000000000,0x900000),
(0xa00200000000,0x40080000),
(0x2000200060000,0x10000000000000000000000000000),
(0x1020000010250000,0x5),
(0x3a0c300000000,0x5000000000000000),
(0x8044800000000,0xc000000000000000),
(0x284000000000,0x200000000002a400000),
(0x20692284100000000,0x22400000),
(0x602000000000000,0x800000000000e020000),
(0x22812600000120,0x4),
(0x2a04200000000,0x4020000100000000),
(0x284000000000,0x4020000000000000),
(0x181a610250000,0x10000001000000),
(0x818000000000,0x1010000000000000),
(0x10000a0010000,0x204000000000000),
(0x0,0x101004100000),
(0x22000080260000,0x8004),
(0x8000000280800002808,0x20080000),
(0x622000000000000,0x800000000000c020000),
(0x1004504400000000,0x20000000000000),
(0x5000000050050000,0x5),
(0x2000600250f28,0x10000000000000000001100180007),
(0x2000000428,0xd00000000000),
(0x2000000128,0x300000000000),
(0x668,0x80000000000084080000),
(0x20020000a41200000000,0x0),
(0x1000000218,0x302000000000),
(0x12a03640150120,0x100000005),
(0x400844000000000000,0x2010000000000000000),
(0x4130c1000000000000,0x0),
(0x1800000a18,0x2000000000)
]
private def seg1_1 : List (Nat × Nat) := [
(0x210421000000210,0x2000000000002),
(0x2200260000,0x10000000000000000000000000000),
(0x2080210608,0x400000000),
(0x2000000061000000610,0x4100000),
(0x4038c5000000000000,0x2000000000000000000),
(0x802200000000,0x2400000000000420000),
(0x1000000818,0x400200000000),
(0x401000004010,0x400000000040500000),
(0x500100010000,0x80080000),
(0x144010000000,0x80300000),
(0x144000400000,0x1100000),
(0x50441004,0x2),
(0x50450004,0x2000000000003),
(0x8000000885000008850,0x0),
(0x5000000052050000,0x0),
(0x1000000814,0x48000000000),
(0x120410000,0x30000000000),
(0x8140c10000,0x2000000000),
(0x11c0810814,0x40000000000),
(0x81c0c10000,0x0),
(0x810000c0810000,0x400000000000000),
(0x110c1012c,0x201000000000),
(0x10000040140000,0x8400000000000000),
(0x4010000042150000,0x0),
(0x40140000,0x8400000000000000),
(0x2002a41200000000,0x0),
(0x22842240140000,0x0),
(0x1040000014440000,0x8000000000000000),
(0x4120450044,0x8000000000),
(0x200a200a200000000,0xa00000),
(0x10440608,0x801000000000),
(0x18441840940,0x2000000004),
(0x10449040000,0x2000000000),
(0x1000050110210,0x2000008200002),
(0x1001000050410000,0x2000000000000),
(0x1004000050440000,0x8000000000000000),
(0x448,0xc00000000000),
(0x4130c10000,0x0),
(0x800200800000,0x2040080000),
(0x450040000,0x200800000000),
(0x42800000,0x82000000000),
(0x1a0810608,0x400000000),
(0x2001a0410000,0x1000000000),
(0x1020102500000000,0x5),
(0x102180811420,0x1000000000),
(0x2004482c60000,0x3000000000000000),
(0x10000000122000001220,0x2200000),
(0x510410040000,0x2000000000006004),
(0x1000500100000000,0x2000000004003),
(0x8000000050b38,0x80003),
(0x100000a0010000081e,0x2000000000008020000),
(0x200000012200000122,0x1020000),
(0x52000000,0x2020000000003000),
(0x10800000000000009a8,0x0),
(0x8060800000000,0x5000000000000),
(0x408064800000000,0x20000000000000),
(0x806c800000000,0x20000000000480),
(0x8000818200000202,0x1002002000001000),
(0x20000000000000422,0x900000000000000000),
(0x80800000808,0x200000000080a0000),
(0x40814,0xa00000),
(0x50441004,0x8000),
(0x2800a85000000000,0x0),
(0x284000000000,0x300000000028200000),
(0xa41200000000,0x1000000000021020000),
(0x44800000008,0xc000),
(0x4011a0014214,0x4000000000),
(0x50b38,0x1),
(0x83ca00000000,0x1000000000001088),
(0x431065a936,0x4000000000000000000001000001009),
(0x408066800000000,0x0),
(0x0,0x8000000000000000008000000000009),
(0x80034081a022,0x1000000000),
(0x40904,0x10020000),
(0x110618900,0x1200000000),
(0x40814,0x4800000),
(0x401100150814,0x20000),
(0x18401108480000,0x700000000000000),
(0x8018800000000,0x410000000000000),
(0x80f9824490000,0x0),
(0x80668407d0000,0x0),
(0x50010000,0x8000000005009),
(0x110c18120,0x1000000000),
(0x80149018c0104,0x200000000000000),
(0x8084802882804,0x4400000000004000),
(0x28036802480000,0x0),
(0x218001c0814,0x200000),
(0x8120,0x100000000081300000),
(0x280000002800,0x10000000000038000000),
(0x50b30,0x1),
(0x80218,0x1400000),
(0x2008002c20a00004208,0x0),
(0x904,0x2010000000000000000),
(0x1800280a38,0x0),
(0x812c,0x22000000000000000000),
(0x2000000029000000290,0x900000),
(0x41000030410000,0x8000000000000),
(0x20802080200020,0x400000000000400),
(0x8180000000000000,0x100000000081900000),
(0x42000000528000000000,0x100000000000000000),
(0x400064006400000,0x20000000000000),
(0x6c006c00000,0x20000000000480),
(0x8040c040c00000,0x20000000000000),
(0x904,0x200000000000b040000),
(0x104070c10000,0x2000000000003),
(0x904,0x400000000000d040000),
(0x18011801100000000,0x80100000),
(0x908,0x30000000000000000),
(0x20482048200000000,0x100000000000000000),
(0x200068006800000,0x480),
(0x908,0x10020000000000000000),
(0xa91c,0x44000000000000000000),
(0x400000124,0x220000000000),
(0x421000000000,0x60000000000000),
(0x200100410000,0x1002040000),
(0x208000006880000,0x480),
(0x1800000b38,0x4000000000),
(0x20802200000000,0x40000000008042),
(0x20042200000000,0x1000000000403),
(0x10001404140400000000,0x4040000),
(0x20000200600002006,0x2000000000000000000),
(0x38142003c8083c,0x80000018300080),
(0x30041103cb083c,0x8818300083),
(0x420042000000000,0x100000000004300000),
(0x90b3c,0x40001),
(0x110690428,0x1000040000),
(0x20006000600000000,0x40000000000000000000000000000),
(0x11000060d10000,0x20000000000000),
(0x20000000600000000,0x40000000000000001000000000007),
(0x81800000,0x41000000000),
(0x180c1800000,0x800000000),
(0x1000060d10000,0x20000000000000),
(0x20002600000000,0x1000000000007),
(0x12001600000000,0x40000000000000000000000000000),
(0x90b38,0x40001),
(0x8000000000000,0x2020200400000000),
(0x924,0x2000000000003040000),
(0x190610000,0x4000000000000000000000000000000000000000000000001000000000),
(0x124,0x220000000000),
(0x2000202020a00000208,0xa0000),
(0x2818000000000814,0x800000000008900000),
(0x80000082cb00000904,0xa0000),
(0x82cb00001934,0x9e0000),
(0x404140410000,0x2000000000003),
(0x12c,0x205000000000),
(0x2010e00000108,0x400000000000000000000010e0000),
(0x2000000020a0000020a,0xa0000),
(0x40000010600000106,0x1020000),
(0x2000000120800001208,0x10080000),
(0x8018800000000,0x3000000000000000),
(0x1021142480810000,0x0),
(0x524010401200,0x2),
(0x1000520000000000,0x8040000000000000),
(0x904244000000000,0x2200000000005040000),
(0x42000000000000004290,0x200000000000000000),
(0xc0810000,0x404000000000000),
(0x1a0010000,0x100800000000),
(0x1a0410124,0x20000000000),
(0x4000000000000000000000000000000000000000000000000000010000,0x2000000000000000000000000000000000000000000000000000000000),
(0x3800000428200000908,0x0),
(0x14000000146000000000,0x100000000000000000),
(0x144016000000000000,0x80000000000000000),
(0x10045064000000000000,0x0),
(0x1200000012c,0x200000000000),
(0x88038800000000,0x2000000000000000),
(0x8028000000000,0x2020000200000000),
(0x8100410000,0x20c000000),
(0x80128,0x22000000),
(0x4000050440000,0x8010000000000000),
(0x28000000280,0x8200000000000000000),
(0x1020142400000000,0x1000000000000),
(0x1000000016000000,0x5000000000000),
(0x150410908,0x200000000),
(0x40124,0x22000000),
(0x80000000848,0xc00000000000),
(0x1000000050650000,0x5),
(0x848000000000000,0x200000000084a0000),
(0x24000011240000,0x10000000000000),
(0x20000000608,0xc00000000000),
(0x24201311350000,0x7),
(0x4004000051040000,0x10000000000000),
(0x8000000884000008840,0x80400000),
(0x812c,0x20000000000021200000),
(0x20010000201100000000,0x80000000000000000000000000000000000000),
(0x280028a000000004280,0x0),
(0x208000002880208,0x10000000000010),
(0x80000080c0000080c0,0x80400000),
(0x800180010000,0x2000000000000000000000000000000000000000000000000000000000),
(0x4012400000000,0x50000000000000),
(0x80008120,0x2400000),
(0x418000000000,0x4000000000045800000),
(0x1800000a180000,0x1000000000000),
(0x28022800000208,0x1c00000000001),
(0x22000004260000,0x1000000000000),
(0x8480000,0x400200000000),
(0x2200008026,0x20000000000),
(0x20020000a402,0x400000000000),
(0x88000003880000,0x1000000000000),
(0x20000000000000026,0x22000000000000000000),
(0x20000281000000026,0x4800000000000000000),
(0x20410000892c,0x2000000000000000000),
(0x20602a6,0x20000000),
(0x800085008500000,0x50),
(0x808085800000000,0x50),
(0x50440004,0x8010),
(0x804000008540000,0x50),
(0x808000008580000,0x50),
(0x8001b001d0926,0x10000000000000011000080000018),
(0x84000002844,0x20000000000),
(0x800000c5c0804,0x11000000000010),
(0x200000422,0x480000000000),
(0x8000003880000,0x11000000000090),
(0x52044204,0x20280010),
(0x8002880088a2,0x0),
(0x180a380028,0x0),
(0x810081c0000,0x200000000000),
(0x85800000000,0x3000000000050),
(0x8001803980000,0x1000000000090),
(0x812c,0x2000000000003200000),
(0x10021402140000,0x1000000000000),
(0x40000008440000,0x201000000000000),
(0x2000000128000001280,0x10800000),
(0x8001a081c0926,0x400000020010),
(0x8001a401c0926,0x10000000000000011400000000019),
(0x8120,0x24200000000),
(0x100050b20,0x1),
(0x50004200,0x20040010),
(0x6000000a00200001f08,0x0),
(0x180000041880000,0x8000000000000000),
(0x20000c38a0000,0x11000000000090),
(0x22000084220000,0x10000000000000),
(0x4080438000000000,0x1000000000000),
(0x4010421400000000,0x1000000000000),
(0x200520000000000,0x801000000000c000),
(0x2080608000000000298,0x0),
(0x8044800000000,0x8000000000008440),
(0x8001000080a10000,0x2000000000000000),
(0x4400000044,0x2000000000002440000),
(0x206500000924,0x2000000000002440000),
(0x144400000000,0x8001000000009040),
(0x1104100000000,0x8000000000009040),
(0x8000000080c0000080c,0xc0000),
(0x480c4800000000,0x1000000000000),
(0x6003602c300000904,0x0),
(0x4000460046000000000,0x600000),
(0x1a001012c,0x5000000000),
(0x4001508100000000,0x2000000000000000),
(0x150c100000000,0xa000000000000000),
(0x8000000c80000,0x100000000000d0),
(0x8081402d80000,0x10000000000d0),
(0x8081403980000,0x1000000000090),
(0x26,0x20000000000000000404000000000),
(0x208029000000208,0x200400000010),
(0xa0020002000000000000,0x4008000000000000),
(0x20002000600000000,0x40000000000000000000000000000),
(0x201142110a10,0x200000008),
(0xa0000000a802,0x400000000000),
(0x8000808280c00002804,0x0),
(0x20000000000000422,0x800000000000c200000),
(0x82c6800002800,0x4000000000004000),
(0x2200000026,0x20000000000000000000000000000),
(0x80008900,0x10020000),
(0x282c4c0108aa36,0x201000008020000),
(0x10000020110000,0x300000000000000),
(0xa8000800,0x4008),
(0x8420800004200,0x11202000000010),
(0x100110b20,0x40001),
(0x508140010000,0x100000),
(0x146000000000,0x100000000014100000),
(0x10421500000000,0x800000000000c000),
(0x8020000080230000,0x3),
(0x4010421500000000,0x0),
(0x20000a1220120,0x4000000000004000),
(0x1020142500000000,0x0),
(0x504400001004,0x2),
(0x5000520500000000,0x0),
(0x524500000104,0x8000001000009000),
(0x80020000a0a20000,0x0),
(0x80000000a0a30000,0x3),
(0x410000004100,0x2400000000040400000),
(0x8064800000000,0x8000000000008400),
(0x81249a1010928,0x201000300001),
(0x10203520230018,0x980000140003),
(0x1f0010000,0x800000000),
(0x80000005800000058,0x500000),
(0x5c0000005c,0x5c0000),
(0x480cc800000000,0x0),
(0x1800000e38,0x400000000000),
(0x10000100010b38,0x140001),
(0x5804c80814,0x0),
(0x21806880814,0x0),
(0x90800080000,0x10020000),
(0x1001d2010320,0x200100008),
(0x104000001040,0x20000000010420000),
(0x104000001056,0x80000000000000000000010520000),
(0x144100000904,0x20000000014420000),
(0x144000000000,0x100000000014500000),
(0x104100000000,0x8020000000000420000),
(0x144100000904,0x100000000010500000),
(0x18001124690000,0x800002200000001),
(0x8000006080000,0x8040000000008400),
(0x4100c1200120,0x8),
(0x0,0x101010100000),
(0x100010b20,0x1),
(0xa04142100000,0x200000000002201),
(0x50910000,0x2000000004003),
(0x800310050026,0x2000000000000000000000000000000000000000000000000000000010),
(0x8040944,0x20000),
(0x4200000052800000,0x10000000000000),
(0x800a01000000840,0x4000402000004000),
(0x908,0x200000000090a0000),
(0x12201242150000,0x6000),
(0x20000010050024,0x10000008800010),
(0x100110010000,0x2000000000000000000000000000000000000000000000000000000000),
(0x81ac,0x20000000000021080000),
(0x2000000024020000090c,0x10000000000000000),
(0x2808200000000,0x410000000000000),
(0x1000020110000c1ac,0x80000000000000000000000000000021000000),
(0x800a80000000000,0x400000000000e000),
(0x2a00200000000,0x4008000000000000),
(0x4200000052140024,0x20000010),
(0x1a00142100120,0x200020000002201),
(0x2000200124030000090c,0x0),
(0x4100410040004,0x10000000000010),
(0xa98200000900,0x1001000000001000),
(0x140810000,0x203000000000),
(0x8044800000808,0x4000400200004000),
(0x20402c4000000000,0x1000000000000),
(0x142000000000,0x800000000001c200000),
(0xa84000002800,0x200),
(0x4200528000000000,0x10000000000000),
(0x208438000004104,0x10200000000010),
(0x240024,0x208000000000),
(0x2010000028120000,0x1000000000000),
(0x10015061000000000000,0x0),
(0xa02100000904,0x2000000000082000000),
(0x12c012c000008120,0x10800000),
(0x20001008140024,0x11208000000010),
(0x500100000908,0x20000000040020000),
(0x10800000928,0x20000000000),
(0x102100000908,0x10000000000000000000000000000000000000000020000000000000000),
(0x2020292142000000000,0x0),
(0x100110250124,0x1000020000),
(0x10c100410000,0x8000000),
(0x10015092c,0x201),
(0x80020000a0a200000818,0x80080000),
(0x80000000a0a300000918,0x80080000),
(0x20802100000000,0x200000000008201),
(0xa0010000081c,0x200000000008300000),
(0x40004c004c,0x800000000000),
(0x1200000012c,0x800000000000),
(0xa02100000000,0x200000000008201),
(0x4110010000,0x1000300000),
(0x80808200000000,0x1008000000000000),
(0x1000010005093c,0x1000100201),
(0x10021022110000892c,0x0),
(0x2000290029000000000,0x900000),
(0x8480000,0x4002000000000000),
(0x3040113c690000,0x200000000000241),
(0x812c,0x100000000001300000),
(0x2010281300000000,0x0),
(0x80800000808300000908,0x0),
(0x80a300000908,0x100000000080100000),
(0x21022b32469092c,0x20100000100001),
(0x10c19100000100,0x400000000000401),
(0x10201100000000,0x200000000002201),
(0x4480008,0xc200),
(0x81008100,0x24000000000),
(0x10201100000000,0x220000000000201),
(0x600002106290028,0x1),
(0x10005092c,0x201),
(0x2004218106100000908,0x20000000000000000),
(0x80000000000000908,0x10000000000019000000),
(0x20002100000120,0x200005000000201),
(0x40006080000,0x800400000000),
(0x20002114210000812c,0x11000000),
(0x908,0x10020000),
(0x4200528000000000,0x2000000000000000),
(0x208438000004104,0x2000200000002000),
(0x104500000944,0x8000003000008000),
(0x4110c100000000,0x2000000000000000),
(0x8000000081800000,0x3000000000000000),
(0x144000000000,0x1100000000000000000),
(0x1880000,0x3200000000000000),
(0x400000000000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000000000001,0x0),
(0x10000000000000000000000000000000000001,0x0),
(0x80000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000001,0x0),
(0x2000000000000000000000000000001,0x0),
(0x100000000000000000000000000000000000000000001,0x0),
(0x20000000000000000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000000000000001,0x0),
(0x10000000000000000000000000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000000000000000000000000000000,0x20000000000000),
(0x400000000000000000000000000000000000000000000000000000000000,0x20000000000000),
(0x80000000000000000000000000000000000000000000000000000,0x10000000000000),
(0x10000000000000000000000000000000000000000000000000000000,0x10000000000000)
]
private def seg1_2 : List (Nat × Nat) := [
(0x2000000000000000000000000000000000000000000000000,0x8000000000000),
(0x400000000000000000000000000000000000000000000000000,0x8000000000000),
(0x100000000000000000000000000000000000000000000,0x1000000000000),
(0x20000000000000000000000000000000000000000000000,0x1000000000000),
(0x2000000000000000000000000000000000000000,0x20),
(0x400000000000000000000000000000000000000000,0x20),
(0x80000000000000000000000000000000000,0x10),
(0x10000000000000000000000000000000000000,0x10),
(0x0,0xa),
(0x2000000000000000000000000000000,0x8),
(0x400000000000000000000000000000000,0x8),
(0x10000000000000000000000000002,0x0),
(0x10000000000000000000000000000,0x4),
(0x164000000000,0x8010000000000000),
(0x200069a50010000a91c,0x0),
(0x200069a502100000908,0x0),
(0x120110000,0xa000000000),
(0x20000a0020000,0x4008000000000000),
(0x20020000a4020000,0x10000000000000),
(0x202000000420048,0x1000080040001),
(0x2001208120800000000,0x10080000),
(0x100818,0x40020000),
(0x20010000a0410000,0x4000000000000000),
(0x10012011090c,0x201),
(0x102000000024,0x8000000090),
(0x2400000024,0x20000000000020240000),
(0x1244d00000808,0x4200400200000200),
(0x900890000000000090c,0x0),
(0x44800000000,0xc000000000000000),
(0x500100000948,0x20000000000000000),
(0x10010011090c,0x201),
(0x8140904,0x2000020),
(0x202000002920000,0x20000000000000),
(0x200102122370a0c,0x21000010000021),
(0x4002120350208,0x30),
(0x106100004b18,0x20000000000000000),
(0x106100000b18,0x20000000200000002),
(0x22401484220000,0x8001000000000000),
(0x50010000a91c,0x4000000000018000000),
(0x10010011090c,0x1),
(0x208020800000000,0x400000000020c0000),
(0x8040000000000000954,0x0),
(0x410000004908,0x20000000009020000),
(0x218000000100000,0x80040000),
(0x28000004280028,0x1000000000001),
(0x1204100c1200120,0x4000),
(0x2800000428a00000000,0x0),
(0x804000002800,0x22000000200),
(0x8180c100000000,0x200000000000000),
(0x800000c2cb0000090c,0x0),
(0x20812100000120,0x200000000000201),
(0x2000210418000000948,0x2021000000000000),
(0x2840,0x2200000000000000000),
(0x210001200000000,0x1200400000000),
(0x288008000000000,0x200400000000),
(0x210001200000000,0x1904000000000),
(0x200002100290028,0x1100000040001),
(0x210001202180848,0x1000000000000),
(0x10201200000810,0x21108000000020),
(0x20000050054384,0x10000028000010),
(0x14000040140014,0x20000000000020),
(0x100218,0x20040000),
(0x100218,0x80040000),
(0x10011090c,0x1),
(0x102600240904,0x0),
(0x60800000000,0x5000000000000),
(0x280028a00000000,0x1000000000000),
(0x420042a00000000,0x1000000000000),
(0x200160000000000,0x90000000000000),
(0x2220222020000812c,0x0),
(0x428000000000,0x8200000),
(0x421000100000,0x8200000),
(0x100400240000,0x1001020000),
(0x81000040c10000,0x20000000000000),
(0x200020a020a00000000,0xa0000),
(0x8004800480008,0x2000000000002),
(0x288000000080000,0x8200000),
(0x104400040000,0x1020000),
(0x900000000000000890c,0x0),
(0x200060006,0x0),
(0x210421800000000,0x2000000000000),
(0x1800100108,0x30000020),
(0x8001000000a10000,0x10080000),
(0x420142a00000000,0x0),
(0x20012011000000000000,0x400000000000000000000000000000000000),
(0xc800400000,0x98000000),
(0x8804a80028,0x10),
(0x400cc808010808,0x0),
(0x8180,0x4000000000085800000),
(0x400040a040a00000000,0xa0000),
(0x15001000000000000,0x20000000050020000),
(0xa00228402802,0x10),
(0x20010000a0410000,0x200000000000000),
(0x280428208480000,0x0),
(0x20000040600000406,0x4040000),
(0x201020100000,0x80000000002090),
(0x20010000a0510000,0x0),
(0x2080208000000000000,0x100000000000000000209),
(0x908000000080000,0x10020000),
(0x400000844,0x402000000000),
(0x28800080000,0x8200000),
(0x4180000001000000,0x20200000),
(0x30c1000000000000,0x20000000000430000),
(0x5061000000000000,0x20000000010030000),
(0x20000840600008406,0x0),
(0x20000800600008006,0x80040000),
(0x4000401400000000,0x480000000000000),
(0x14401000,0x8010),
(0x200421000000000,0x8400000000000000),
(0x401400000000,0x8400000000000000),
(0x10000a8610800,0x200000000000200),
(0x408000006680000,0x0),
(0xa85000000000,0x220000000000000),
(0x8000800,0x2044008),
(0x10000f0f10000,0x0),
(0x9008908000000000904,0x0),
(0x80010000a0210000,0x200000000000000),
(0x408000004680000,0x60),
(0x208000006980000,0x0),
(0x12400000000,0x2200000000000000),
(0x1818010610000,0x10000000000000),
(0x19012422190000,0x0),
(0x40000000600000956,0x8020000),
(0x8021812210210000,0x0),
(0x4280,0x20240000),
(0x81400000000,0x480000000000000),
(0x1041000000000000,0x20000000010430000),
(0x20000200600002006,0x20040000),
(0x104011000000000000,0x20000000040030000),
(0x22106a100000,0x2000000000),
(0x400260026000000,0x2200),
(0x4091000000000000,0x20000000040930000),
(0x20000220600002206,0x0),
(0xa8000800,0x1008),
(0x10000000120400001204,0x2040000),
(0x20000020600000206,0x2040000),
(0x42000000000000004290,0x10000000000000000000),
(0x9000048190000,0x200000000000000000000400000000000000),
(0x40810001000000000000,0xc00000000000000),
(0x808000009180000,0x400000000000000),
(0x60006000000,0x1000000000601),
(0x5004a8000804,0x8),
(0x2081200000,0x5000000000),
(0x8006800680000,0x60),
(0x21a02090006,0x20000000000000000000000000000),
(0x408240026280000,0x0),
(0x500400000004,0x2008),
(0x9012422190000,0x200000000000000000000000000000000000),
(0x100400000804,0x2000008018),
(0x21000090210000,0x10000000000000),
(0x8000008480000,0x220000000000000),
(0x500400000004,0x8008),
(0x49000018c90000,0x0),
(0x9000098e90000,0x200000000000000),
(0x2000002060000a206,0x0),
(0x800000f980000,0x60020000),
(0x42104000,0x8040),
(0x2900004d390000,0x0),
(0x21000090210000,0x8000000000000),
(0x10000b1390000,0x8000000000000000000000000000000000000000),
(0x90210000,0x8000000000000000000000000008000000000009),
(0x108000001a80000,0xa0),
(0xc0810000,0x400000000000481),
(0x400340035880000,0x0),
(0x29401484290000,0x0),
(0x408421004680000,0x0),
(0x120012000000,0x8048),
(0x80400000804,0x400000000000c040000),
(0x10000f0a10000,0x5020000),
(0x1080000c1a80100,0x28),
(0x8000002880000,0x2000000000002280),
(0x284000000000,0x220000000000000),
(0x80000000c2000000c2,0x420000),
(0xc6000000c6,0xc60000),
(0x20852800f180000,0x0),
(0x40000500600000006,0x50020000),
(0x2000a400a4000000,0x8400),
(0x5001000000000000,0x20000000050030000),
(0x80c10081000000000000,0x200000000000000),
(0x400342024000000,0x80000000000000),
(0x20000a002,0x400800000000),
(0x428142209080000,0x0),
(0x0,0xc),
(0x2000000000000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000000000000000000010000,0x400000000000000000000000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000200000),
(0x10000000000000000000000000000000000000000000001000000000000,0x8000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000000002000000000),
(0x4000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000200000),
(0x40000000000000000000000000000000000000000000000100000000,0x20000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000100000),
(0x200000000000000000000000000000000000000000000100000000,0x100000000000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000000000000010000,0x80000000000000000000000000000000000000000000000000000),
(0x100000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000100000),
(0x800000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000080000),
(0x8000000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000080000),
(0x4000000000000000000000000000000000000000000010000,0x2000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000000,0x1000000000000000000000000000020000000000000),
(0x1000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000,0x800000000000000000000000000000002000000000),
(0x800000000000000000000000000000000000010000,0x400000000000000000000000000000000000000000),
(0x800000000000000000000000000000000000000000,0x400000000000000000000000000000000000200000),
(0x8000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000),
(0x8000000000000000000000000000000000000000,0x4000000000000000000000000000002000000000),
(0x4000000000000000000000000000000000010000,0x2000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000,0x2000000000000000000000000000000000200000),
(0x80000000000000000000000000000000000000,0x40000000000000000000000010000000000000),
(0x40000000000000000000000000000100000000,0x20000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000,0x20000000000000000000000000001000000000),
(0x20000000000000000000000000000000000000,0x10000000000000000000000000000000100000),
(0x20000000000000000000000000000000010000,0x10000000000000000000000000000000000000),
(0x400000000000000000000001000000000000,0x200000000000000000000000000000000000),
(0x400000000000000000000000000000000000,0x200000000000000000000010000000000000),
(0x200000000000000000000000000100000000,0x100000000000000000000000000000000000),
(0x200000000000000000000000000000000000,0x100000000000000000000000001000000000),
(0x100000000000000000000000000000000000,0x80000000000000000000000000000100000),
(0x100000000000000000000000000000010000,0x80000000000000000000000000000000000),
(0x800000000000000000000000000000000,0x400000000000000000000000000080000),
(0x800000000000000000000000000010000,0x400000000000000000000000000000000),
(0x10000000000000000001000000000000,0x8000000000000000000000000000000),
(0x8000000000000000000000100000000,0x4000000000000000000000000000000),
(0x8000000000000000000000000000000,0x4000000000000000000000800000000),
(0x4000000000000000000000000000000,0x2000000000000000000000000080000),
(0x4000000000000000000000000010000,0x2000000000000000000000000000000),
(0x80000000000000002000000000000,0x40000000000000000000000000000),
(0x80000000000000000000000000000,0x40000000000000004000000000000),
(0x200000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000010000000000000000000000000),
(0x0,0x900000000000000000008),
(0x100000000000020000000000000000,0x80000000000000000000000000000),
(0x10000000000000000000000000001000000000000,0x8000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000001000000000000,0x40000000000000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000000000000001000000000000,0x200000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000020000,0x10000000000000000000000000000),
(0x4000000000000000000000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000020),
(0x10000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000020),
(0x100000000000000000000000000000000000000010000000000000000,0x80000000000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000001000000000),
(0x200000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000001000000000),
(0x4000000000000000000000000000000000000000000,0x2000000000000000000000000200000000000000000),
(0x4000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000000,0x8000000000000000000000000020000000000000),
(0x40000000000000000000200000000,0x20000000000000000000000000000),
(0x40000000000000000000000000000,0x20000000000000000000400000000),
(0x8000000000000000000000000000000000000000100000000000000000000,0x4000000000000000000000000000000000000000000000000000000000000),
(0x400000000000000000000000000000001000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000),
(0x10000000000000000000000000000000000001000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000000000),
(0x0,0x5000000000004),
(0x0,0x3000000000002),
(0x0,0x9000000000008),
(0x0,0x101000000000100),
(0x0,0x201000000000200),
(0x0,0x401000000000400),
(0x0,0x801000000000800),
(0x20000000000000000000000000000,0x10000000000000000000000040000),
(0x0,0x8000000000000000008000000000008),
(0x2000200020000,0x10000000000000000000000000000),
(0x200060002,0x0),
(0x80210000000000008001,0x0),
(0x11000000110000000000000001,0x0),
(0x20110000000000002001,0x0),
(0x160000000000000012,0x0),
(0x260000000000000022,0x0),
(0x60000000600000002,0x0),
(0x401100004001,0x0),
(0x201100002001,0x0),
(0xa00200000000,0x10080000),
(0x102100001001,0x0),
(0x1600000012,0x0),
(0x2600000022,0x0),
(0x2100210001,0x0),
(0x848,0x40020000),
(0x188,0x30000000),
(0x10211001,0x0),
(0x40114001,0x0),
(0x160012,0x0),
(0x500400000000,0x20080000000000000000),
(0x210000002100000001,0x0),
(0x6020000,0x801000000000000),
(0x9040000,0x401000000000000),
(0x802100008001,0x0),
(0x4280,0x8200000),
(0x1200000012,0x20000000000000000000000000000),
(0x4210,0x804000000000),
(0x4210,0x6000000000),
(0x2810,0x108000000000),
(0x1420,0x9000000000),
(0x4280000000000000,0x202000000000),
(0x18800000000,0x3000000000000000),
(0x814,0x48000000000),
(0x144000000000,0x1100000),
(0x814,0x4800000),
(0x20410000,0x30000000000),
(0x1200120000,0x10000000000000000000000000000),
(0x44800000000,0xc000),
(0x2200000022,0x20000000000000000000000000000),
(0x8120,0x2400000),
(0x8022,0x404000000000),
(0xa0020000000000000000,0x4008000000000000),
(0xa00200000000,0x4008000000000000),
(0x124,0x22000000),
(0x288000000000000,0x20040000000000000000),
(0x818000000000,0x410000000000000),
(0x14400000,0x8010),
(0xa0020000,0x4008000000000000),
(0x428000000000,0x2020000000000000),
(0x6080000,0x800400000000),
(0x40810000000000000000,0xc00000000000000),
(0x500400000000,0x2008),
(0x500400000000,0x8008),
(0x81200000,0x5000000000),
(0xa002,0x400800000000),
(0x50040000,0x800800000000),
(0xa800,0x22400000000),
(0x4280,0x20280000),
(0x8900,0x4110000),
(0xa00100000000,0xc0000000000000000),
(0xa0010000,0x204000000000000),
(0x4014,0x804800000000),
(0x1200002212,0x0),
(0x144000000000,0x80300000),
(0x42800000,0x202800000000),
(0x100010b20,0x0),
(0x2200008022,0x20000000000),
(0x90800000000,0x10020000),
(0x288000000000000,0x200400000000),
(0x102000000004,0x8000000090),
(0x1200100012,0x40000),
(0x14200000,0x881000000000000),
(0x500100000000,0x42000000001002),
(0x500100000000,0x2000000005002),
(0xf08,0x10000000000010000),
(0xa00100000000,0x400000000a004),
(0x818000000000,0x3000000000009000),
(0x40204020000,0x1000000000402),
(0x20000004220000,0x1000000000402),
(0x908,0x40020000000001020000),
(0x20000200600002002,0x2000000000000000000),
(0x20000000600000000,0x40000000000000001000000000006),
(0x200100010000,0x1002240000),
(0x50b30,0x0),
(0x50010000,0x8000000005008),
(0x20042200000000,0x1000000000402),
(0x500100000000,0xc000000000018000000),
(0x20000000000000022,0x22000000000000000000),
(0x2080208000000000000,0x100000000000000000208),
(0x208020000000000,0x10a00400000000),
(0x60006000000,0x1000000000600),
(0xc0810000,0x400000000000480),
(0x90210000,0x8000000000000000000000000008000000000008),
(0x890400000900,0x1002000000000000),
(0x20002300230000,0x2),
(0xa08100000000,0x420000000008400),
(0xa0810608,0x400000000),
(0x40000010600000102,0x1020000),
(0x422,0x480000000000),
(0x20000200600002002,0x20040000),
(0x20000800600008002,0x80040000),
(0x8004000000048,0x8000800400008000),
(0x1000000095200000,0x10000000000030),
(0x10210001000052000000,0x802000000000000),
(0x28002104290000,0x400),
(0x4110c12810,0x0),
(0x8000006c80000,0x20000000000480),
(0x21200000202,0x801080000000010),
(0x28002000000208,0x1800400000001),
(0x2080218000000000048,0x80000001000000000000),
(0x20812100000020,0x200000000000201),
(0x202000000420048,0x1000080040000),
(0x208000006c80048,0x0),
(0x100000007ac0,0x2200000000),
(0x56450000,0x8000000000009000),
(0x12201600000810,0x100000004),
(0x52850200,0x2000000000003000),
(0x104400000900,0x8010001100000004),
(0x8000003880208,0x11000000000010),
(0x430201214280000,0x0),
(0x38c100000800,0x2200000000000200),
(0x800000f900000,0x60020000),
(0x10000e0a10000,0x5020000),
(0x10508128100000,0x2000000004002),
(0x800000c5c0804,0x11000000000000),
(0x28042800000048,0x1001000000000),
(0x802120c580000,0x1000000000050),
(0x210001c0c10420,0x2001000000002),
(0x408000016285000,0x20020),
(0x408000006384010,0x20020),
(0x200020002,0x0),
(0x10011001,0x0),
(0x20012001,0x0),
(0x40014001,0x0),
(0x80018001,0x0),
(0x120012,0x0),
(0x2000002820000,0x2020000000000000),
(0x1880000,0x3000000000000000)
]
private def seg1_3 : List (Nat × Nat) := [
(0x8036802480000,0x0),
(0x100110001,0x0),
(0x0,0x400810080000),
(0x20002000200000000,0x20000000000000000000000000000),
(0x80810000,0x404000000000000),
(0x14400000,0x8010000000000000),
(0x42800000,0x202000000000),
(0x400000000000000000000000100000000000000000000,0x100000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000,0x20000000000000000000001000000000000000000000000),
(0x80000000000000000000000000100000000000000000000,0x20000000000000000000000000000000000000000000000),
(0x208000000000000,0x10a00400000000),
(0x80210021,0x400000000000400),
(0x1200000012,0x1000000000001100000),
(0x4200108000000000,0x2000202000000000),
(0x320000,0x10000000000000001000000000034),
(0x2000000020a0000020a,0x80000),
(0x21200000202,0x801080000000000),
(0x28002000000208,0x1800400000000),
(0x8000007900000,0x60020000),
(0x10000e0a00000,0x5020000),
(0x801041040840,0x201402000004000),
(0x60200000002,0x101),
(0x440140000,0x6000000000),
(0xa00200000002,0x4008),
(0x50040004,0x2008),
(0x100410450104,0x5000000000),
(0x102610050002,0x0),
(0x50440004,0x8008),
(0x18830410000,0x200000000000240),
(0x0,0x4000000000000000000000c00000000),
(0x409a409a00000000,0x900000),
(0x8041804180000,0x410),
(0x50610000,0x8000000001008),
(0x8000000c80000,0x30000000000000),
(0x1020060810250000,0x0),
(0x60810650000,0x10000000001010),
(0x618507d0004,0x38),
(0x40804680000,0x1000000000),
(0x618505d0004,0x8000018),
(0x801280000,0x5000000000),
(0x210448d0310000,0x0),
(0x21818cd0914,0x200000000300200),
(0x210421a00000000,0x0),
(0x5000500600002846,0x40000000000000000000030060000),
(0x8000007100000,0x70020000),
(0x28502800,0x20),
(0xa0010001000000000000,0x4008000000000000),
(0x20000000600000002,0x80000000000000000000000000000),
(0x22002600000000,0x40000000000000000000000000000),
(0x1008542609182846,0x40000000000000000000030064020),
(0x8000009080000,0x1002000000000000),
(0x8002609180000,0x40000000000001200000000000000),
(0x42100000,0x60),
(0x60200000000,0x8),
(0xc80008,0x30),
(0x100000000000000892c,0x2000000000000000000),
(0x140014000000,0x8010),
(0x880108,0x20030),
(0x1000000818000000000,0x4040000000000000000),
(0xa40200002002,0x4000),
(0x818000000000,0x4140000000000000000),
(0x8100000081a000000000,0x100000000080100000),
(0x4002400240004000000,0x40000000000040000),
(0x20000228600002002,0x0),
(0x8000000a80400000804,0x2000000000000000000),
(0x1028100000,0x108000000000),
(0x2106a100000,0x2000000000),
(0x20000808200000000,0x4040000000000000000),
(0x20000848600000002,0x10),
(0x1028100000,0x402000000000),
(0x104400000004,0x8010),
(0x4028400000,0x402000000000),
(0x14000000166000000000,0x0),
(0x11000040110001,0x800000000000800),
(0x19000000190019,0x100000000040100),
(0x21002100000,0x40000000000250),
(0xcc80048000000000000,0x0),
(0x1000040810000,0xc00000000000000),
(0x290044103d001d,0x20100),
(0x9a8,0x200000000010a0000),
(0x8042800000000,0x10000000000430),
(0x8042800000000,0x4000000000004420),
(0x10011090c,0x0),
(0x80210000000000000000,0x200000000008220),
(0x182000041880000a002,0x0),
(0x1001000050610000,0x0),
(0x20000808200000012,0x4000000000000000000),
(0x10005093c,0x1),
(0x10800000108,0x200000000010a0000),
(0x6020001000a,0x0),
(0x20020000041200000000,0x100800000000),
(0x402c4000000000,0x80000000002080),
(0x1001421010610000,0x0),
(0xa0410000,0x200000000002200),
(0x1028100000,0xa000000000),
(0x10400000000000001444,0x4040000),
(0x208069800000000,0x0),
(0x52004200,0x8200010),
(0x14200020,0x90),
(0x400400004004,0x4000000000044040000),
(0x10000040110000,0x2000000004002),
(0x428000000080,0x2020),
(0x10210000,0x1000000000000000000000000000002000000001003),
(0x80010000a0a10000,0x0),
(0x208061800000000,0x410),
(0x4c800000048,0x10),
(0x4c800480000,0x40000),
(0xa8402800,0x10),
(0x428000000000,0x2030),
(0x2a0020000,0x100800000000),
(0x81008920,0x2000000),
(0x81a08100,0x10),
(0x8000008100,0x5000000010),
(0x44800000008,0x8010),
(0x14001460,0x2000000),
(0x8100000081c,0x100000000),
(0x10421400000000,0x800000000000c000),
(0x8001000080210000,0x1000000000000000000000000000000000000000000),
(0x428802800000,0x20000),
(0x1000090210000,0x1000000000000000000000000000010000000000000),
(0x428000000000,0x2020),
(0x104c8f8110808,0x402002000000),
(0x8040000144000000914,0x0),
(0x21000090210000,0x9000),
(0xc548c1000100,0x0),
(0x11000060110000,0x6000),
(0xa0010000,0xc00000000),
(0x500050000000,0x2000000000007000),
(0x80000000000000848,0x40020000000000000000),
(0x14001460,0x100000),
(0x10010041000000000000,0x40020002000000000000),
(0x20000002600000000,0x22000000000000000000),
(0x50000000000050005200,0x40000000000040000),
(0x166014000000,0x0),
(0x42000200420c0810020,0x80),
(0x4000000000008095c,0x20000000000020000),
(0x241300c809ac,0x20300200),
(0x42800080000,0x940000),
(0x2080000068800000000,0x40000000000000000),
(0x102400000004,0x2080),
(0x208029800000000,0x400000000000000),
(0x40000000000004114,0xc000000000000000000),
(0x40000000000004914,0x4000000000000000000),
(0x164014000000,0x200000),
(0x80010011c01100000000,0x400000000000000),
(0x80818,0xa00000),
(0x40000003400000034,0x300000),
(0x4000000000000490c,0x20000000001020000),
(0x10001002100000000,0x800000000000000000000000000000000000000000),
(0x6020001091c,0x60002),
(0x1080928,0x2000000),
(0x6216a0030014,0x2),
(0x8080918,0x10000000),
(0x281c,0x10000000000018100000),
(0x954,0x400000000000c040000),
(0x10281203c9081c,0x81),
(0x800000818,0x108000000000),
(0x200000000,0x100810080000),
(0x4914,0x4000000000004040000),
(0x4000000244000000000,0x3000000000000000000),
(0x1444a0a20000,0x1000000009042),
(0x80238020000000000000,0x2),
(0xa0000000a0030000,0x2),
(0x104216a0010014,0x2),
(0x144000000914,0x200000000000a040000),
(0x8080000144000000918,0x0),
(0x2a0020000,0x400800000000),
(0x280220000,0x5000000000),
(0x8080918,0x4000000),
(0x914,0x400000000000c040002),
(0x80004280a0230000,0x3),
(0x188b8410800,0x200000000000200),
(0x100212a0030014,0x800000002),
(0x800000014400000091c,0xc0000),
(0x6020001091c,0x40002),
(0x20110000,0x40000000000000000000000200000000002200),
(0x4000500400000000,0x2008000000000000),
(0x280822810,0x100800000000),
(0x450040944,0x3000020000),
(0x281c,0x400000000000c100000),
(0x2008a008a0008,0x20000000000020),
(0x68800000208,0x10),
(0x1448140000,0x2000000000),
(0x100012001a00000018,0xa0000),
(0x6020001000c,0x2),
(0x10004200,0x20240010),
(0x21610190f08,0x40000000000000000000000260017),
(0x40010000f0210000,0x10000000002020),
(0x10000040110001,0x2000000000002),
(0x18490808,0x2000000000002),
(0x90b18,0x200003),
(0x18090908,0x2000000020002),
(0x2081200000,0x101800000000),
(0x110000f1390000,0x0),
(0x30000000190819,0x60006),
(0x5012670610000,0x2062),
(0x14001660,0x0),
(0x1000050c10000,0x2002000000000000),
(0x41800100,0x2024),
(0x20000000241000002410,0x4100000),
(0x1240000000400000000,0x5000000000),
(0x50110200,0x2000008200013),
(0x108000001a80108,0x20),
(0x1040000010450000,0x4),
(0x22a082543d0000,0x0),
(0x8400000284400000000,0x80000000000000000),
(0x8000904a81000000918,0x81100000),
(0x602000d0908,0x20006),
(0x4c404cc0408,0x2000000000002),
(0x90909,0x10000004),
(0x8000000094000000940,0x1400000),
(0x1000010010001,0x2000000000002),
(0x602000d0808,0x10000000000000000000000000006),
(0xf08,0x35),
(0x1800451250f00,0x800000000000000000000000000002003000000007),
(0x28002a08600000608,0x0),
(0x4000051240000,0x2010000000000000),
(0xac4000002c00,0x10),
(0x4002a08250150000,0x5),
(0x60200010008,0x0),
(0x600000002,0x10000000000070000),
(0x28000005280028,0x100),
(0x4404440440000,0x4040),
(0x400144000000000,0x102000000000000),
(0x800c80000,0x3000000000),
(0x18021200000012,0x100000400000100),
(0x1800000a180018,0x800),
(0x68200000202,0x800),
(0x8000008480000,0x200000000000a40),
(0x6020800000a,0x10000),
(0x20412041200000000,0x4100000),
(0x20000000208,0x800000000000000000000000000000003400000800),
(0x4400440000,0x8200000000000000),
(0x808000009480000,0x200000000000000),
(0x8000009c80000,0x200000000000880),
(0x912d,0x2000000000000000000000000020000000000030000),
(0x40000081068,0x1000300800),
(0x609040000,0x103800080000),
(0x8001a021000000000000,0x20200000),
(0x15001000000000000,0x80080000000000000000),
(0x100450440000,0x2000000000),
(0x400040000,0x200880080000),
(0x10001220122000000000,0x2200000),
(0x1b0f1000028400000,0x2000000000000),
(0x1000520000000000,0x2020000000000000),
(0x81000000810,0x2200000000000300000),
(0x10011261120000000000,0x0),
(0x400040000,0x200820080000),
(0x1004104400040000,0x2000800080000),
(0x408440000,0x402000000000),
(0x4000428000000000,0x820000000000000),
(0x2080000000000000698,0x0),
(0x4000428000000000,0x2004000000000000),
(0x60000000600,0x80000000000086000000),
(0x60209060808,0x90003),
(0x8040854,0x200000),
(0x14000048160000,0x0),
(0x104100419040000,0x2000000000000),
(0x802000008020,0x2000000000082200000),
(0x2000000121000001210,0x10100000),
(0xc000c0,0x3000000000),
(0x800a800,0x10080000),
(0x24000011240000,0x2000000000000),
(0x2800a840,0x100000),
(0x28609140a18,0x103000080004),
(0x810000008148800,0x10080004),
(0x608000000000298,0x10000000002090000),
(0x60209020808,0x10002),
(0x100408445024,0x0),
(0x804000009440000,0x2000000000000),
(0x45004,0x20080000),
(0x804000009440000,0x200000000000000),
(0x4c800000048,0x800),
(0x208020800000000,0x10000000002090000),
(0x45004,0x80080000),
(0x2800000028,0x40000000000040280000),
(0x818000009080028,0x2000000000802),
(0x2080698000000000000,0x0),
(0x2001210121000000000,0x10100000),
(0x180a18000000000000,0x10000000000000000),
(0x100400040000,0x2080180000),
(0x808000008080,0x100000000080900000),
(0x5200,0x20280000),
(0x60200000000,0x0),
(0x200000000000000000000000000000000000000000000008180000,0x100000000000000000000000000000000000000000000200000000),
(0x0,0x800000000000000000000000a00000000),
(0x1400004814,0x200000000),
(0x809080000,0x300000000),
(0x8060908190814,0x20000000000000000000000000000000000000000000000200060008),
(0x28052800000000,0x10000000000000),
(0x20812000000000,0x50000000000000),
(0x21812010410000,0x18000000000000),
(0x1500100000000,0x800000000005800),
(0x8000009480000,0x201000000000000),
(0x8060800000000,0x801000000000000),
(0x602,0x1000000000007020000),
(0x1040924028000000280,0x0),
(0x60808090006,0x804000000000000000010000200020009),
(0x40800480000,0x3000040000),
(0x208068800000000,0x800000000000000),
(0x1408100000000,0xc00000000000000),
(0x9060908480600,0x800001200000800),
(0x39472800190000,0x800001000000000),
(0x890000000800,0x50),
(0x11000028510840,0x8000000000008),
(0x11000028110810,0x8000000000008),
(0x1880008010800,0x28000004040008),
(0x11460818590804,0x4000000000000000000001201020008),
(0x19460808590600,0x1200000800),
(0x428800000000,0x20060000),
(0x1004920492000000000,0x0),
(0x1040000492400000000,0x0),
(0x1800000c18800000000,0x0),
(0x42000000420,0x800000000004a00000),
(0x818000000000,0x1018),
(0x0,0x5000000050),
(0xc28080800200,0x808000000008808),
(0x4090438020110000,0x0),
(0x808000008080,0x4040000),
(0x1000120c1a800000000,0xa00000),
(0x1600000000000212,0x1000000000003020000),
(0x1004120412000000000,0x40200000),
(0x818010440004,0x5000000018),
(0x428000000000,0x820000000000000),
(0x11ca8808110200,0x28000005020008),
(0x11060808190006,0x804000000000000000000000200020009),
(0x10060808190006,0x804000000000000000000000200020009),
(0x8901c90000,0x200000000),
(0x80cc801280000,0x200000000000000),
(0x10809280000,0x8000000000),
(0x100019001900000012,0x0),
(0x115459c0290000,0x100000008000500000),
(0x11061809090816,0x800000000000000000000000200120000),
(0x80f1824492814,0x0),
(0x210021000008120,0x83300000),
(0x231421038410814,0x8000003100009),
(0x1008120021000000210,0x83300000),
(0x11061808090816,0x800000000000000000000000200120009),
(0x11061808090016,0x800000000000000000000000200120009),
(0x9440909490004,0x5200100000),
(0x20015001a8010804,0x8000000008),
(0x108000009880000,0x400000000000000),
(0x94449c9290004,0x1000100008),
(0xd800a8000804,0x8000000008),
(0x20,0x8140005000000040),
(0x400401040000,0x1020080000),
(0x958000000000000,0x10000000008090000),
(0x900a9c443900000,0x0),
(0x52104200,0x8200000),
(0x808640060000,0x200808080000),
(0x890052104a00,0x2),
(0x40204020000,0x20048080000),
(0x142042104200,0x8200000),
(0x200060004,0x800080802),
(0x4200818052100000,0x0),
(0x1a00100000000,0x204000000000000),
(0x4001a18152140000,0x0),
(0x4200000052900000,0x0),
(0x4004000051140000,0x0),
(0x1a00152140104,0x2041400000002),
(0x1001b04152040000,0x2000000000000),
(0x202818006120000,0x0),
(0x1a18152140104,0x2000000000002),
(0x180c142100000,0x2004000000000000),
(0x818050144104,0x0),
(0x2a08200000000,0x1010000000000000),
(0x480cc8000000000000,0x0),
(0x1c800000088,0x2),
(0x14200400,0x102),
(0x81c0c100000000,0x0),
(0x928010800000000,0x20000000000),
(0x104100000000,0x102),
(0x1102100000001,0x2000000000002),
(0x10240004,0x802),
(0x1020000014240000,0x80000000000000),
(0x50040004,0x802),
(0x924010400000000,0x20000000000),
(0x6080008,0x5),
(0x810000008920,0x20000000000),
(0x10240004,0x102),
(0x200818002180000,0x1002000000000000),
(0x1021808114240000,0x0),
(0x16001600100000000,0x60000000),
(0x4680d08,0x10000),
(0x900890400000000,0x200000000000000),
(0x120812400000000,0x200000000000000),
(0x16021602100000000,0x0),
(0x8801a90100000000,0x200000000000000),
(0x6180208,0x8000),
(0x1c08100000000,0x400000000000480),
(0x420000014280000,0x2000000000000),
(0x1c18100000100,0x400000000000400),
(0x890c,0x10000000009010000),
(0x954,0x10000000008050000),
(0x80908,0x601000000010000),
(0x4400000044,0x80000000000080440000),
(0x80008003800300000908,0x0),
(0x2041,0x30000000000),
(0x90000000900,0x10000000009010000),
(0x81401180c100000000,0x0)
]
private def seg1_4 : List (Nat × Nat) := [
(0x2001a04100000000,0x10000000000000),
(0x10000a00100000908,0x10000000000019000000),
(0x210000042180000,0x2000000000000),
(0x15001000000000000,0x8000000000058000000),
(0x16001e02100000000,0xc0000000),
(0x800000000000028092c,0x10000000000010000),
(0x6180008,0x8200000000008000),
(0x201808102180000,0x1002000000000000),
(0x209808106180000,0x40000000000000),
(0x15011b0c100000000,0x0),
(0x2001a04100000000,0x200000000000000),
(0x500400000004,0x802),
(0x504500000004,0x2000000004002),
(0x138c100000800,0x200000000000240),
(0x12021202100000000,0x20200000),
(0x10000204100000000,0xc0000000000060000000),
(0x5100510000892c,0x9010000),
(0x2880008,0x2020),
(0x6180208,0x410000000000000),
(0xa85000002800,0x0),
(0x600000016080000,0x2000000000000),
(0x90c,0x10000000009010000),
(0x20000004280000,0xc002000000000000),
(0x21002100000000,0x8000000000008210000),
(0x11001100000000,0x5000000000000000000),
(0x4000460046004000000,0x200000),
(0x11021281100000000,0x800000000000000000),
(0x220000061a0208,0x10000008000000),
(0x1a00100000800,0x210022000000200),
(0x81000080c100000000,0x80400000),
(0x202000006820000,0x10000000000000),
(0x18804280008,0x1000000802),
(0x10001404100140000,0x8600000000400000),
(0x4800000048,0xc0000000000000000000),
(0x1002900000129,0x2001000000002),
(0x1000900000908,0x2023000000002),
(0x11401900180000,0x2000000000000),
(0x280000042880000,0x2000000000000),
(0xc0000000c0,0x300000),
(0x600000844,0x3100000000),
(0x80000000000000818,0x800000000008900000),
(0x8180c1000000004210,0x80000000000000000),
(0x1000284052000000,0x20000000000000),
(0x414400040104,0x100002),
(0x2000006020000,0x101000000000000),
(0x800000908,0x40100000000),
(0x200000904,0x100000000),
(0x50040000,0x8008000000000000),
(0x810081000000000,0x200000000008300000),
(0x80000000000000218,0x600000000000000000),
(0x220000002600000000,0x80000000000000000000000000000),
(0x810281000000810,0x4000000000004),
(0x200000000,0x10100000000),
(0x200000000,0x80100000000),
(0x120000081240000,0x8004),
(0x481400000a10,0x4002002000000006),
(0x202820000,0x202000000000),
(0x281000000000,0xa0000000000000),
(0x8001a0a1000000000000,0x0),
(0x1000000016000000,0x8004000000000000),
(0x81000000810,0x200000000008300000),
(0x9021002100000000,0x800000000),
(0x41240104,0x2000),
(0x1001900000818,0x2002000000006),
(0x1001700060808,0x10016),
(0x1003f00060019,0x390000),
(0x8140c100000000,0x2000000000000),
(0x20200020814,0x8200000),
(0x1401100000001,0x2000000000002),
(0x22000084260000,0x0),
(0x120000080c,0x100000002),
(0xa002000000020000,0x40080000),
(0x12081208100000000,0x20800000),
(0x2000004260104,0x200000000500200),
(0x100013001300000908,0x0),
(0x14200000,0x90),
(0x10000201100000000,0x200000000020300000),
(0x804094400000000,0x2000000000000),
(0x4c80048,0x4),
(0x2c0004,0x2000000100102),
(0x800200220000,0x1010100000),
(0x200000000,0x500000000),
(0x85800000808,0x20),
(0x204100c100000008,0x20000400000020),
(0x1041808114440000,0x400000000000000),
(0x202820000,0x82000000000),
(0x218021152c0000,0x2000000000000),
(0x2001a01114400000,0x0),
(0x40040104,0x100802),
(0x1201103c80008,0x102),
(0xa84000000800,0x220),
(0x400000016480000,0x8020000000000000),
(0x4000000000,0x11001100000),
(0x1000000056440000,0x8000000000000000),
(0x8000003c80108,0x1000000000001000),
(0x2000004260004,0x100102),
(0x2000006020000,0x8004000000000000),
(0x1001500000814,0x20002000000020),
(0x11000040110000281c,0x48000000),
(0x1408100000000,0x404000000004400),
(0x400000004,0x801000000102),
(0x900890400000000,0x400000000000000),
(0x1800714620904,0x400001000000400),
(0x400000016680000,0x2000000000000),
(0x1001500000814,0x22040000000002),
(0x28400000000000000000,0x402000000000),
(0x10011c05100000000,0x402000000000000),
(0x1808100000000,0x410000000000000),
(0x20002500000124,0x2001000000002),
(0x400000016480000,0x8002000000000000),
(0x210000a00100000128,0x10100000000000000000),
(0x210031a0110088012c,0x100000),
(0x200000000000000128,0x30000000000000000000),
(0x28000005280028,0x0),
(0x908000200000004,0x400000100000802),
(0x20000084c,0x2100000002),
(0x1800704620904,0x400001000100400),
(0x402000026020000,0x20000000000000),
(0x1408100000000,0x2020000000000000),
(0x20024014a4020000,0x0),
(0x2000201aa090c,0x20040000000000),
(0x4c80048,0x800),
(0x10000000000003129,0x2000080000000000000000000000000000000000000000000000000000000),
(0x804080400000000,0x10000000008050000),
(0x4000000000,0x11080300000),
(0x23a0230000091c,0x8300000),
(0x802000880128,0x8480001000100400),
(0x804085400000000,0x50),
(0x2000006020000,0x5000000000000),
(0x804085400000804,0x0),
(0x200000000,0x8010000),
(0x100a18000000000000,0x10000000000090000),
(0x900000209000000,0x100000000),
(0x209040000,0x100000000),
(0x810000028140810,0x4),
(0x84000000840,0x2200000000000000000),
(0x40000018c0000018c0,0x0),
(0x100000005200,0x82000000000),
(0x11000b08160918,0x2003000080006),
(0x1002900000109,0x2001000000002),
(0x9060a144910,0x3800080004),
(0x11021000000000000,0x8800000000000000000),
(0x80000003c0000003c0,0x0),
(0x10001000f00160f08,0x2003000090016),
(0x2800000528,0x1000000000),
(0x4210,0x81400000000000000000),
(0x8100918,0x10000000000011080004),
(0x10001002f00060508,0x1000010000),
(0xc1008100000120,0x10001000000010),
(0x600004104,0x83000000000),
(0x10018828100000,0x1002000000000000),
(0x1001504100000000,0x2000000000000),
(0x10000028160000,0x4082000000000000),
(0x10428028100000,0x20000000000000),
(0x10800000108,0x10000000001090000),
(0x5001a00152040000,0x0),
(0x4001a02140140000,0x1200000000000000),
(0x4608040000,0x100100000),
(0x89040900,0x1002000000000004),
(0x1002109440900,0x2001810180004),
(0x1000004210,0x82000000000),
(0x5000a00310040000,0x8a004),
(0x1001004100000000,0x2800800000000),
(0x1001708044918,0x2002000180006),
(0x1201100000000,0x1080000000000000),
(0x10001607900000028,0x2000040380000),
(0x5001a00312040000,0x80000),
(0xc1000100000000,0x3000000000),
(0x1001608060804,0x2080000000102),
(0x200000000,0x800400000000),
(0x20c060808,0x2000000090002),
(0x10000004180,0xc1000000000),
(0x804000008540804,0x10),
(0x10000200,0x1018010),
(0x10000200,0x1010090),
(0x0,0x11001100000),
(0x3a03316420908,0x400100000),
(0x20c020008,0x90002),
(0x20c0e0008,0x10802),
(0x80808,0x10007),
(0x4280008,0x90),
(0x1902108180000,0x800000000000000000000000000002000000000000),
(0x208000006880000,0x10000000000000),
(0x812000008100,0x41000000010),
(0x20002020a0008,0x1200400000000),
(0x400040000,0x801001100000),
(0x10240004,0x2080),
(0x2880000,0x200400000000),
(0x100000000000004210,0x80400000000000000000),
(0x28000000280000,0x600000000000),
(0x802100000000,0x200000000008221),
(0x80400000944,0x20000000000),
(0x4001409514200000,0x0),
(0x10400000104,0x10000000001050000),
(0x812c,0x400000000001600000),
(0x1002100000104,0x220001250000),
(0x20400000204500000044,0x50000),
(0x200000056980000,0x2000000000000),
(0x1005100510000812c,0x0),
(0x4924,0x10000000001050000),
(0x8080808,0x2000000100102),
(0x4001801300000814,0x400006000000000),
(0x1006284814,0x800000000000),
(0x2000002120000,0x60000000000000),
(0x41102100c100000000,0x8000000000000000000),
(0x220000012c,0x201000000000),
(0xc080808,0x100102),
(0x402000026220000,0x0),
(0x382130622091c,0x140000),
(0x10400004904,0x40000000000),
(0x4020000062a0088,0x1000000040000),
(0x20202820814,0x0),
(0x20000066a0908,0x1000000050010),
(0x4020082062a0008,0x1000000040020),
(0x20c020008,0x10002),
(0x28000900001001,0x800000000000000000000000000000000000006001000000106),
(0x188000800000000,0x101000000000),
(0x200040000,0x2000000080802),
(0x50144004,0x100),
(0x4009018050150000,0x2000000000000),
(0x14000620,0x110),
(0x14041624,0x8000000),
(0x284000000000,0x4002000000006000),
(0x1000100110000,0x100000000000000000000000000000000000),
(0x608000000000298,0x20000000000022080000),
(0x90000000f08a123550126da,0x8000000000400080ad000),
(0x900a1a3000503fe,0x40020000000ac000),
(0x2810000000000000,0xa00000000000000000),
(0x8000000082000003ca,0xa0000),
(0x1254140606,0x8000900),
(0x80000135015073e,0x2400000005000),
(0x40000000000000000000000000000000800025415060e,0x20000080a0801),
(0x4001000050910000,0x0),
(0x900025095060e,0x20000080a0800),
(0x80000000908000200000000,0x100000001000100000000),
(0x15095420c,0x8020800),
(0x80000000908000350950626,0x1000000030020080a4101),
(0x90800035095073e,0x30020080a4000)
]
private def seg1 : List (Nat × Nat) := seg1_0 ++ seg1_1 ++ seg1_2 ++ seg1_3 ++ seg1_4
private def seg2_0 : List (Nat × Nat) := [
(0x80608,0x8010000),
(0x80f08,0x10000),
(0x800000848,0x22000000000),
(0x10240000,0x2000000000003024),
(0x2001201100000000,0x100000000000000000000000000000000000),
(0x20000011a4020000,0x100000000000000000000000022000000003),
(0x818000000000948,0x10000000008090000),
(0x800000000000000c8,0x100000000000d00000),
(0x8800000000000003c8,0x0),
(0x80c0000080c0,0x100000000000900000),
(0x1008180,0x10100000),
(0x4280,0x202000000000),
(0x2001200100000000,0x100000000000000000000000000000000000),
(0x81c0c1000000000000,0x0),
(0x1004000050440000,0x2000000000000),
(0x14200000,0x8010000000000030),
(0x1500100000000,0x42000000001002),
(0x1008180,0x18080000),
(0xf060000,0x1000000000007),
(0x48000004c8,0x400000000),
(0x288,0x20000000000022880000),
(0x4000000448,0x800400000000),
(0x42100000,0x8040000000000000),
(0x2001a04142100000,0x0),
(0x2000000068000000680,0x4800000),
(0x4000009040000,0x401000000000000),
(0x8180,0x101000000000),
(0x1001102100000000,0x800000000000000000000000000000000000000000),
(0xf000f00,0x100000000),
(0x3001300100000000,0x1000000000001010000),
(0x908,0x10000000000019080000),
(0x908,0x10000000009090000),
(0x2004280,0x20280000),
(0x2004280,0x8200000),
(0x10000a00100000000,0x10080000000000000000),
(0xf00100000000,0x80000000000090000),
(0x10000a00100000000,0x40080000000000000000),
(0x10010000502100000000,0x40200000),
(0x288,0x200400000000),
(0x80188,0x30000000),
(0x608,0x500000000),
(0x804080400000000,0x800000000008840000),
(0x102400000000,0x20800000000000000000),
(0x142000000000,0x8800000000000000000),
(0x410240188,0x600000000000),
(0x1500100000000,0x2000000005002),
(0x8000008180,0x41000000000),
(0x800a800,0x40080000),
(0xa800,0x40280000),
(0xa0000000a840,0x10800000000080400000),
(0x1001100100000000,0x800000000000000000000000000000000000000000),
(0x2840,0x40200000000000000000),
(0x8180,0x10100000),
(0x20000000a800,0x22400000000),
(0x1004000050440000,0x20000000000000),
(0x2010201000000000,0x800000000020900000),
(0x8080016000000000948,0x80000000000000000000000000000),
(0x608,0x800400000000),
(0x10001600,0x8010000),
(0x848,0x40000000000048480000),
(0x100000001440,0x801000000000),
(0x10001600,0x1010000),
(0x80220000,0x400000000000c022),
(0x4001401100000000,0x40000000000000000000000000000000000000),
(0x10000401100000000,0x200000000040300000),
(0x140000001640,0x800000000000),
(0x11401100000280,0x20002000000020),
(0x80428000000000000,0x800000000004a00000),
(0x1024000000000000,0x20800000000000000000),
(0x10001002100000000,0x1000000000000000000000000000000000000000000),
(0x80000102100000608,0x8800000000000000000),
(0x11500151001440,0x2000200000002),
(0x1500151001440,0x12000600000002),
(0x80000000000000608,0x1010000000000000000),
(0xf08,0x10000000000090000),
(0x490401040000,0x200000),
(0x200000002c0000002c00,0x800000000000000000),
(0x3c8,0x10000000000010880000),
(0x281000000000,0x10800000000000000000),
(0x240000002400,0x800000000024800000),
(0x14001640,0x80000000),
(0x4280,0x82000000000),
(0x1440,0x801000000000),
(0x4804c8,0x8000000),
(0x10001001100000000,0x200000000000000000000000000000000000),
(0x10000408100000000,0x200000000040a00000),
(0x200000000000000428,0x40000000000044080000),
(0x10000500510041fe8,0x200290000),
(0x200000112000001120,0x11000000),
(0x10000500500161fe8,0x200290007),
(0x4510419160000,0x0),
(0x500510361fe0,0x200090007),
(0x10010000506100000000,0x0),
(0x400440040000,0x800000000000c004),
(0x10000501502141fe8,0x2011080000),
(0x988,0x10000000000011080000),
(0x8180,0x41000000000),
(0x10000000104100000000,0x1000000000001410000),
(0x1000000000000008900,0x44000000000000000000),
(0x80800000808,0x40000000000048080000),
(0x400000000000000848,0x40000000000048080000),
(0x810089a0,0x0),
(0x40010000501100008180,0x0),
(0x3305102160000,0x1050),
(0x9a8,0x10000000001090000),
(0xc0800000c08,0x10000000000090000),
(0x1104100000000,0x10000000001050),
(0x100510068fa8,0x80000000000000000000000000200091017),
(0x22160000,0x1000000000001012),
(0x8120,0x5000000000),
(0x12011000000000000,0x10800000000000000000),
(0x10015021000000000000,0x40200000),
(0x8900c1000000000388,0x0),
(0x8180c1000000000000,0x80400000),
(0x1000144042100000,0x8004000000000000),
(0x400060fa8,0x10080000030000000000000000000000090017),
(0x65004a8061200,0x4020002000008000),
(0x20402c40,0x10000),
(0x10000501100000948,0x58480000),
(0x4080000000000000668,0x0),
(0x10000b00100020fa8,0x600098017),
(0x802000008020,0x40400000000000000000),
(0x4c0004004c0,0x4800000000000000000),
(0x10000b00100068fe8,0x40000000000000000000600090017),
(0x10000201100000000,0xa00000000000000000),
(0x160000,0x40000000000000040000000000052),
(0x890000204100000388,0x0),
(0x4090000204100000628,0x800000000000000000),
(0x10000a00100000000,0xc0000000000000000),
(0x8120,0x2400000000000000000),
(0x10000000000060fa8,0x10080000030000000000000000000000090017),
(0x100000001420,0x9000000000),
(0x90000201100000908,0x10000000000018000000),
(0x10000000500063f28,0x80000000000000000000000000200090097),
(0x810000c08100000000,0x4000000000000000000),
(0x10000c08100000000,0x4000000000004800000),
(0x80000034800000348,0x0),
(0x104400040000,0x1100000),
(0x400000124,0x5000000000),
(0x104400040924,0x100002),
(0x80000000000000bd8,0x8900000),
(0x8080000000000000918,0x1100000),
(0x10401100000000,0x400000000004401),
(0x1000000218,0x500000000),
(0x81000000810,0x800000000008900000),
(0x2814,0x800000000008900000),
(0x88000003c80000,0x0),
(0x3c80000,0x3000000000000000),
(0x810281c000000000000,0x0),
(0x102000001020,0x100000000010300000),
(0xa00100000814,0x880000000008900000),
(0x1420000000000000,0x8800000000000000000),
(0x810000000000000281c,0x0),
(0x8100000a0010000081c,0x0),
(0xc08100000000,0x400000000000481),
(0x180a18,0x200000),
(0x21902100000000,0x9000),
(0x4800000cc80000,0x0),
(0x12c,0x5100000000),
(0x48000004c80000,0x480),
(0x100410640000,0x1000000000),
(0x1000004210,0x804000000000),
(0x4000041040000,0x42000000000000),
(0x20036000000000000,0x80000000000000000000000300000),
(0x2100000000000004218,0x20000000000000000),
(0x82000083ca0000,0x1000000000000000),
(0x81800000,0x101000000000),
(0x210000000000000421a,0x0),
(0x120000000000000812c,0x0),
(0x2810,0x200000000028300000),
(0x104000440444,0x8000000080),
(0x32000004340000,0x40080000),
(0x1400000016400000,0x20000000000000),
(0x1000000052000000,0x2020000000000000),
(0x1200000012c,0x100000000),
(0x1000000218,0x200400000000),
(0x100110610000,0x400000000000),
(0x918,0x40020000000001100000),
(0x284000000000,0x4020000000000000),
(0x818000000000,0x1010000000000000),
(0x0,0x101004100000),
(0x8000000280800002808,0x20080000),
(0x1004504400000000,0x20000000000000),
(0x2000000428,0xd00000000000),
(0x668,0x80000000000084080000),
(0x400844000000000000,0x2010000000000000000),
(0x4130c1000000000000,0x0),
(0x1800000a18,0x2000000000),
(0x2000000061000000610,0x4100000),
(0x401000004010,0x400000000040500000),
(0x500100010000,0x80080000),
(0x144000400000,0x1100000),
(0x50441004,0x2),
(0x1000000814,0x48000000000),
(0x10000040140000,0x8400000000000000),
(0x40140000,0x8400000000000000),
(0x1040000014440000,0x8000000000000000),
(0x10440608,0x801000000000),
(0x448,0xc00000000000),
(0x42800000,0x82000000000),
(0x1a0810608,0x400000000),
(0x1020102500000000,0x5),
(0x2004482c60000,0x3000000000000000),
(0x10000000122000001220,0x2200000),
(0x510410040000,0x2000000000006004),
(0x1000500100000000,0x2000000004003),
(0x52000000,0x2020000000003000),
(0x10800000000000009a8,0x0),
(0x20000000000000422,0x900000000000000000),
(0x40814,0xa00000),
(0x50441004,0x8000),
(0x2800a85000000000,0x0),
(0x408066800000000,0x0),
(0x904,0x2010000000000000000),
(0x812c,0x22000000000000000000),
(0x2000000029000000290,0x900000),
(0x20802080200020,0x400000000000400),
(0x42000000528000000000,0x100000000000000000),
(0x8040c040c00000,0x20000000000000),
(0x908,0x30000000000000000),
(0x200068006800000,0x480),
(0x908,0x10020000000000000000),
(0xa91c,0x44000000000000000000),
(0x400000124,0x220000000000),
(0x421000000000,0x60000000000000),
(0x208000006880000,0x480),
(0x1800000b38,0x4000000000),
(0x420042000000000,0x100000000004300000),
(0x81800000,0x41000000000),
(0x124,0x220000000000),
(0x2818000000000814,0x800000000008900000),
(0x2000000120800001208,0x10080000),
(0x524010401200,0x2),
(0x14000000146000000000,0x100000000000000000),
(0x1200000012c,0x200000000000),
(0x88038800000000,0x2000000000000000),
(0x80128,0x22000000),
(0x4000050440000,0x8010000000000000),
(0x28000000280,0x8200000000000000000),
(0x1020142400000000,0x1000000000000),
(0x40124,0x22000000),
(0x4004000051040000,0x10000000000000),
(0x8000000884000008840,0x80400000),
(0x812c,0x20000000000021200000),
(0x80000080c0000080c0,0x80400000),
(0x4012400000000,0x50000000000000),
(0x1800000a180000,0x1000000000000),
(0x88000003880000,0x1000000000000),
(0x20000000000000026,0x22000000000000000000),
(0x20000281000000026,0x4800000000000000000),
(0x20410000892c,0x2000000000000000000),
(0x20602a6,0x20000000),
(0x800085008500000,0x50),
(0x808085800000000,0x50),
(0x50440004,0x8010),
(0x804000008540000,0x50),
(0x808000008580000,0x50),
(0x84000002844,0x20000000000),
(0x800000c5c0804,0x11000000000010),
(0x85800000000,0x3000000000050),
(0x40000008440000,0x201000000000000),
(0x100050b20,0x1),
(0x20000c38a0000,0x11000000000090),
(0x4080438000000000,0x1000000000000),
(0x200520000000000,0x801000000000c000),
(0x2080608000000000298,0x0),
(0x144400000000,0x8001000000009040),
(0x1104100000000,0x8000000000009040),
(0x4000460046000000000,0x600000),
(0x4001508100000000,0x2000000000000000),
(0x150c100000000,0xa000000000000000),
(0x208029000000208,0x200400000010),
(0xa0020002000000000000,0x4008000000000000),
(0xa0000000a802,0x400000000000),
(0x146000000000,0x100000000014100000),
(0x4010421500000000,0x0),
(0x1020142500000000,0x0),
(0x504400001004,0x2),
(0x5000520500000000,0x0),
(0x480cc800000000,0x0),
(0x1800000e38,0x400000000000),
(0x144000000000,0x100000000014500000),
(0x144100000904,0x100000000010500000),
(0x0,0x101010100000),
(0xa04142100000,0x200000000002201),
(0x8040944,0x20000),
(0x4200000052800000,0x10000000000000),
(0x81ac,0x20000000000021080000),
(0x4100410040004,0x10000000000010),
(0x20402c4000000000,0x1000000000000),
(0xa84000002800,0x200),
(0x4200528000000000,0x10000000000000),
(0x240024,0x208000000000),
(0x10015061000000000000,0x0),
(0x12c012c000008120,0x10800000),
(0x10800000928,0x20000000000),
(0x102100000908,0x10000000000000000000000000000000000000000020000000000000000),
(0x10015092c,0x201),
(0xa0010000081c,0x200000000008300000),
(0x40004c004c,0x800000000000),
(0x1200000012c,0x800000000000),
(0xa02100000000,0x200000000008201),
(0x10021022110000892c,0x0),
(0x8480000,0x4002000000000000),
(0x812c,0x100000000001300000),
(0x10201100000000,0x200000000002201),
(0x4480008,0xc200),
(0x80000000000000908,0x10000000000019000000),
(0x40006080000,0x800400000000),
(0x20002114210000812c,0x11000000),
(0x4200528000000000,0x2000000000000000),
(0x208438000004104,0x2000200000002000),
(0x104500000944,0x8000003000008000),
(0x8000000081800000,0x3000000000000000),
(0x144000000000,0x1100000000000000000),
(0x400000000000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000000000001,0x0),
(0x10000000000000000000000000000000000001,0x0),
(0x80000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000001,0x0),
(0x2000000000000000000000000000001,0x0),
(0x20000000000000000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000000000000001,0x0),
(0x10000000000000000000000000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000000000000000000000000000000,0x20000000000000),
(0x400000000000000000000000000000000000000000000000000000000000,0x20000000000000),
(0x80000000000000000000000000000000000000000000000000000,0x10000000000000),
(0x10000000000000000000000000000000000000000000000000000000,0x10000000000000),
(0x2000000000000000000000000000000000000000000000000,0x8000000000000),
(0x400000000000000000000000000000000000000000000000000,0x8000000000000),
(0x100000000000000000000000000000000000000000000,0x1000000000000),
(0x20000000000000000000000000000000000000000000000,0x1000000000000),
(0x2000000000000000000000000000000000000000,0x20),
(0x400000000000000000000000000000000000000000,0x20),
(0x80000000000000000000000000000000000,0x10),
(0x10000000000000000000000000000000000000,0x10),
(0x0,0xa),
(0x10000000000000000000000000002,0x0),
(0x10000000000000000000000000000,0x4),
(0x164000000000,0x8010000000000000),
(0x10012011090c,0x201),
(0x102000000024,0x8000000090),
(0x2400000024,0x20000000000020240000),
(0x1244d00000808,0x4200400200000200),
(0x900890000000000090c,0x0),
(0x44800000000,0xc000000000000000),
(0x500100000948,0x20000000000000000),
(0x10010011090c,0x201),
(0x8140904,0x2000020),
(0x106100004b18,0x20000000000000000),
(0x106100000b18,0x20000000200000002),
(0x50010000a91c,0x4000000000018000000),
(0x10010011090c,0x1),
(0x8040000000000000954,0x0),
(0x804000002800,0x22000000200),
(0x8180c100000000,0x200000000000000),
(0x20812100000120,0x200000000000201),
(0x2840,0x2200000000000000000),
(0x288008000000000,0x200400000000),
(0x200160000000000,0x90000000000000),
(0x428000000000,0x8200000),
(0x421000100000,0x8200000),
(0x8004800480008,0x2000000000002),
(0x288000000080000,0x8200000),
(0x900000000000000890c,0x0),
(0x20012011000000000000,0x400000000000000000000000000000000000),
(0xc800400000,0x98000000),
(0x8804a80028,0x10),
(0x201020100000,0x80000000002090),
(0x28800080000,0x8200000),
(0x4000401400000000,0x480000000000000),
(0x14401000,0x8010),
(0x401400000000,0x8400000000000000),
(0x408000006680000,0x0),
(0xa85000000000,0x220000000000000),
(0x208000006980000,0x0),
(0x400260026000000,0x2200),
(0x42000000000000004290,0x10000000000000000000),
(0x40810001000000000000,0xc00000000000000),
(0x60006000000,0x1000000000601),
(0x42104000,0x8040),
(0x108000001a80000,0xa0),
(0x120012000000,0x8048),
(0x8000002880000,0x2000000000002280),
(0x284000000000,0x220000000000000),
(0x80c10081000000000000,0x200000000000000),
(0x400342024000000,0x80000000000000),
(0x0,0xc),
(0x2000000000000000000000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000000000000000000000,0x800000000000000000000000000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000000000000200000),
(0x8000000000000000000000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000200000),
(0x20000000000000000000000000000000000000000000000000000000,0x10000000000000000000000000000000000000000000000000100000),
(0x100000000000000000000000000000000000000000000000000000,0x80000000000000000000000000000000000000000000000100000),
(0x800000000000000000000000000000000000000000000000000,0x400000000000000000000000000000000000000000000080000),
(0x4000000000000000000000000000000000000000000000000,0x2000000000000000000000000000000000000000000080000),
(0x2000000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000000)
]
private def seg2_1 : List (Nat × Nat) := [
(0x2000000000000000000000000000000000000000000,0x1000000000000000000000000000020000000000000),
(0x1000000000000000000000000000000000100000000,0x800000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000000,0x800000000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000000,0x400000000000000000000000000000000000200000),
(0x8000000000000000000000000000000100000000,0x4000000000000000000000000000000000000000),
(0x4000000000000000000000000000000000000000,0x2000000000000000000000000000000000200000),
(0x40000000000000000000000000000100000000,0x20000000000000000000000000000000000000),
(0x20000000000000000000000000000000000000,0x10000000000000000000000000000000100000),
(0x400000000000000000000001000000000000,0x200000000000000000000000000000000000),
(0x200000000000000000000000000100000000,0x100000000000000000000000000000000000),
(0x200000000000000000000000000000000000,0x100000000000000000000000001000000000),
(0x100000000000000000000000000000000000,0x80000000000000000000000000000100000),
(0x800000000000000000000000000000000,0x400000000000000000000000000080000),
(0x4000000000000000000000000000000,0x2000000000000000000000000080000),
(0x80000000000000002000000000000,0x40000000000000000000000000000),
(0x80000000000000000000000000000,0x40000000000000004000000000000),
(0x200000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000010000000000000000000000000),
(0x100000000000020000000000000000,0x80000000000000000000000000000),
(0x10000000000000000000000000001000000000000,0x8000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000001000000000000,0x40000000000000000000000000000000000000000000000000000000),
(0x20000000000000000000000020000,0x10000000000000000000000000000),
(0x4000000000000000000000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000000000000000000000000000000020),
(0x10000000000000000000000000000000000000000000000000000000000,0x8000000000000000000000000000000000000000000000000000000020),
(0x100000000000000000000000000000000000000010000000000000000,0x80000000000000000000000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000000000000000000000,0x20000000000000000000000000000000000000000000001000000000),
(0x4000000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000000),
(0x400000000000000000000000000000001000000000000000000000000,0x200000000000000000000000000000000000000000000000000000000),
(0x0,0x5000000000004),
(0x0,0x3000000000002),
(0x0,0x101000000000100),
(0x0,0x201000000000200),
(0x0,0x401000000000400),
(0x0,0x801000000000800),
(0x80210000000000008001,0x0),
(0x11000000110000000000000001,0x0),
(0x20110000000000002001,0x0),
(0x160000000000000012,0x0),
(0x260000000000000022,0x0),
(0x401100004001,0x0),
(0x201100002001,0x0),
(0x102100001001,0x0),
(0x188,0x30000000),
(0x500400000000,0x20080000000000000000),
(0x210000002100000001,0x0),
(0x9040000,0x401000000000000),
(0x802100008001,0x0),
(0x4280,0x8200000),
(0x4210,0x804000000000),
(0x4210,0x6000000000),
(0x1420,0x9000000000),
(0x4280000000000000,0x202000000000),
(0x18800000000,0x3000000000000000),
(0x814,0x48000000000),
(0x144000000000,0x1100000),
(0x8120,0x2400000),
(0x818000000000,0x410000000000000),
(0x14400000,0x8010),
(0x428000000000,0x2020000000000000),
(0x6080000,0x800400000000),
(0x81200000,0x5000000000),
(0x50040000,0x800800000000),
(0xa800,0x22400000000),
(0x8900,0x4110000),
(0xa00100000000,0xc0000000000000000),
(0x144000000000,0x80300000),
(0x100010b20,0x0),
(0x102000000004,0x8000000090),
(0x14200000,0x881000000000000),
(0x500100000000,0x42000000001002),
(0x500100000000,0x2000000005002),
(0xf08,0x10000000000010000),
(0xa00100000000,0x400000000a004),
(0x500100000000,0xc000000000018000000),
(0x20000000000000022,0x22000000000000000000),
(0x60006000000,0x1000000000600),
(0x10210001000052000000,0x802000000000000),
(0x8000006c80000,0x20000000000480),
(0x208000006c80048,0x0),
(0x8000003880208,0x11000000000010),
(0x10508128100000,0x2000000004002),
(0x1880000,0x3000000000000000),
(0x100110001,0x0),
(0x0,0x400810080000),
(0x14400000,0x8010000000000000),
(0x42800000,0x202000000000),
(0x400000000000000000000000100000000000000000000,0x100000000000000000000000000000000000000000000),
(0x80000000000000000000000000000000000000000000000,0x20000000000000000000001000000000000000000000000),
(0x80000000000000000000000000100000000000000000000,0x20000000000000000000000000000000000000000000000),
(0x50040004,0x2008),
(0x8041804180000,0x410),
(0x8000000c80000,0x30000000000000),
(0x28502800,0x20),
(0x8000009080000,0x1002000000000000),
(0x42100000,0x60),
(0xc80008,0x30),
(0x100000000000000892c,0x2000000000000000000),
(0x140014000000,0x8010),
(0x1028100000,0x108000000000),
(0x1028100000,0x402000000000),
(0x104400000004,0x8010),
(0x4028400000,0x402000000000),
(0x21002100000,0x40000000000250),
(0xcc80048000000000000,0x0),
(0x8042800000000,0x10000000000430),
(0x10011090c,0x0),
(0x402c4000000000,0x80000000002080),
(0x208069800000000,0x0),
(0x14200020,0x90),
(0x428000000080,0x2020),
(0x4c800000048,0x10),
(0xa8402800,0x10),
(0x428000000000,0x2030),
(0x81008920,0x2000000),
(0x81a08100,0x10),
(0x44800000008,0x8010),
(0x428000000000,0x2020),
(0x8040000144000000914,0x0),
(0x500050000000,0x2000000000007000),
(0x14001460,0x100000),
(0x166014000000,0x0),
(0x102400000004,0x2080),
(0x40000000000004914,0x4000000000000000000),
(0x164014000000,0x200000),
(0x80818,0xa00000),
(0x40000003400000034,0x300000),
(0x10001002100000000,0x800000000000000000000000000000000000000000),
(0x1080928,0x2000000),
(0x8080918,0x10000000),
(0x281c,0x10000000000018100000),
(0x800000818,0x108000000000),
(0x80238020000000000000,0x2),
(0x8080000144000000918,0x0),
(0x8080918,0x4000000),
(0x68800000208,0x10),
(0x14001660,0x0),
(0x41800100,0x2024),
(0x20000000241000002410,0x4100000),
(0x1240000000400000000,0x5000000000),
(0x108000001a80108,0x20),
(0x8000000094000000940,0x1400000),
(0xf08,0x35),
(0x4000051240000,0x2010000000000000),
(0x4404440440000,0x4040),
(0x400144000000000,0x102000000000000),
(0x800c80000,0x3000000000),
(0x20000000208,0x800000000000000000000000000000003400000800),
(0x4400440000,0x8200000000000000),
(0x100450440000,0x2000000000),
(0x400040000,0x200880080000),
(0x1000520000000000,0x2020000000000000),
(0x400040000,0x200820080000),
(0x408440000,0x402000000000),
(0x4000428000000000,0x820000000000000),
(0x2080000000000000698,0x0),
(0x4000428000000000,0x2004000000000000),
(0x60000000600,0x80000000000086000000),
(0x8040854,0x200000),
(0x14000048160000,0x0),
(0x104100419040000,0x2000000000000),
(0x802000008020,0x2000000000082200000),
(0x2000000121000001210,0x10100000),
(0xc000c0,0x3000000000),
(0x800a800,0x10080000),
(0x24000011240000,0x2000000000000),
(0x810000008148800,0x10080004),
(0x608000000000298,0x10000000002090000),
(0x804000009440000,0x2000000000000),
(0x45004,0x20080000),
(0x804000009440000,0x200000000000000),
(0x4c800000048,0x800),
(0x208020800000000,0x10000000002090000),
(0x45004,0x80080000),
(0x2800000028,0x40000000000040280000),
(0x2080698000000000000,0x0),
(0x100400040000,0x2080180000),
(0x5200,0x20280000),
(0x1400004814,0x200000000),
(0x28052800000000,0x10000000000000),
(0x20812000000000,0x50000000000000),
(0x208068800000000,0x800000000000000),
(0x1408100000000,0xc00000000000000),
(0x890000000800,0x50),
(0x1800000c18800000000,0x0),
(0x42000000420,0x800000000004a00000),
(0x0,0x5000000050),
(0x428000000000,0x820000000000000),
(0x10809280000,0x8000000000),
(0x4200818052100000,0x0),
(0x1a00100000000,0x204000000000000),
(0x4001a18152140000,0x0),
(0x4200000052900000,0x0),
(0x4004000051140000,0x0),
(0x1a00152140104,0x2041400000002),
(0x1a18152140104,0x2000000000002),
(0x480cc8000000000000,0x0),
(0x1c800000088,0x2),
(0x14200400,0x102),
(0x81c0c100000000,0x0),
(0x104100000000,0x102),
(0x1102100000001,0x2000000000002),
(0x10240004,0x802),
(0x1020000014240000,0x80000000000000),
(0x50040004,0x802),
(0x924010400000000,0x20000000000),
(0x6080008,0x5),
(0x810000008920,0x20000000000),
(0x10240004,0x102),
(0x200818002180000,0x1002000000000000),
(0x1021808114240000,0x0),
(0x16001600100000000,0x60000000),
(0x4680d08,0x10000),
(0x8801a90100000000,0x200000000000000),
(0x6180208,0x8000),
(0x1c08100000000,0x400000000000480),
(0x420000014280000,0x2000000000000),
(0x1c18100000100,0x400000000000400),
(0x890c,0x10000000009010000),
(0x954,0x10000000008050000),
(0x80908,0x601000000010000),
(0x4400000044,0x80000000000080440000),
(0x2001a04100000000,0x10000000000000),
(0x10000a00100000908,0x10000000000019000000),
(0x210000042180000,0x2000000000000),
(0x800000000000028092c,0x10000000000010000),
(0x6180008,0x8200000000008000),
(0x201808102180000,0x1002000000000000),
(0x209808106180000,0x40000000000000),
(0x2001a04100000000,0x200000000000000),
(0x500400000004,0x802),
(0x504500000004,0x2000000004002),
(0x138c100000800,0x200000000000240),
(0x5100510000892c,0x9010000),
(0x2880008,0x2020),
(0x6180208,0x410000000000000),
(0xa85000002800,0x0),
(0x600000016080000,0x2000000000000),
(0x90c,0x10000000009010000),
(0x20000004280000,0xc002000000000000),
(0x11001100000000,0x5000000000000000000),
(0x220000061a0208,0x10000008000000),
(0x81000080c100000000,0x80400000),
(0x10001404100140000,0x8600000000400000),
(0x4800000048,0xc0000000000000000000),
(0x1002900000129,0x2001000000002),
(0xc0000000c0,0x300000),
(0x80000000000000818,0x800000000008900000),
(0x1000284052000000,0x20000000000000),
(0x50040000,0x8008000000000000),
(0x810081000000000,0x200000000008300000),
(0x80000000000000218,0x600000000000000000),
(0x120000081240000,0x8004),
(0x281000000000,0xa0000000000000),
(0x8001a0a1000000000000,0x0),
(0x1000000016000000,0x8004000000000000),
(0x81000000810,0x200000000008300000),
(0x41240104,0x2000),
(0x8140c100000000,0x2000000000000),
(0x1401100000001,0x2000000000002),
(0x12081208100000000,0x20800000),
(0x10000201100000000,0x200000000020300000),
(0x4c80048,0x4),
(0x2c0004,0x2000000100102),
(0x85800000808,0x20),
(0x2001a01114400000,0x0),
(0x40040104,0x100802),
(0xa84000000800,0x220),
(0x400000016480000,0x8020000000000000),
(0x4000000000,0x11001100000),
(0x1000000056440000,0x8000000000000000),
(0x8000003c80108,0x1000000000001000),
(0x1001500000814,0x20002000000020),
(0x11000040110000281c,0x48000000),
(0x400000004,0x801000000102),
(0x400000016680000,0x2000000000000),
(0x10011c05100000000,0x402000000000000),
(0x1808100000000,0x410000000000000),
(0x200000000000000128,0x30000000000000000000),
(0x1408100000000,0x2020000000000000),
(0x4c80048,0x800),
(0x10000000000003129,0x2000080000000000000000000000000000000000000000000000000000000),
(0x804080400000000,0x10000000008050000),
(0x804085400000000,0x50),
(0x804085400000804,0x0),
(0x100a18000000000000,0x10000000000090000),
(0x810000028140810,0x4),
(0x100000005200,0x82000000000),
(0x11021000000000000,0x8800000000000000000),
(0x80000003c0000003c0,0x0),
(0x2800000528,0x1000000000),
(0x8100918,0x10000000000011080004),
(0x10018828100000,0x1002000000000000),
(0x1001504100000000,0x2000000000000),
(0x10428028100000,0x20000000000000),
(0x10800000108,0x10000000001090000),
(0x5001a00152040000,0x0),
(0x89040900,0x1002000000000004),
(0x1001004100000000,0x2800800000000),
(0x1201100000000,0x1080000000000000),
(0xc1000100000000,0x3000000000),
(0x804000008540804,0x10),
(0x10000200,0x1018010),
(0x10000200,0x1010090),
(0x0,0x11001100000),
(0x80808,0x10007),
(0x1902108180000,0x800000000000000000000000000002000000000000),
(0x208000006880000,0x10000000000000),
(0x10240004,0x2080),
(0x2880000,0x200400000000),
(0x802100000000,0x200000000008221),
(0x80400000944,0x20000000000),
(0x4001409514200000,0x0),
(0x10400000104,0x10000000001050000),
(0x812c,0x400000000001600000),
(0x1002100000104,0x220001250000),
(0x20400000204500000044,0x50000),
(0x200000056980000,0x2000000000000),
(0x1005100510000812c,0x0),
(0x4924,0x10000000001050000),
(0x10400004904,0x40000000000),
(0x4020000062a0088,0x1000000040000),
(0x20000066a0908,0x1000000050010),
(0x50144004,0x100),
(0x284000000000,0x4002000000006000),
(0x2810000000000000,0xa00000000000000000),
(0x9000000090c000000000000,0x100000000000000000000),
(0x51144004,0x0),
(0x800890000000000,0x1002000000009000),
(0x0,0x801001100000),
(0x80028003800000018,0x300000),
(0x28000004280028,0x800000000000800),
(0x28100000,0x108000000000),
(0x39001101284029,0x0),
(0x80089000000,0x41000000000),
(0x5061000000000000,0xa0000000000000000),
(0x200028400000,0x22000000000),
(0x4080648,0x200000),
(0x28400000,0x402000000000),
(0x1204100000000,0x300000000000000),
(0x2001240000,0x220000000000),
(0x608,0x50000000000000000),
(0x8140000,0x48000000000),
(0x4210,0x800000000000c2100000),
(0x80010000a08100001024,0x0),
(0x2010240000,0x200800000000),
(0x8000007080008,0x100c00),
(0x1042100000,0x202000000000),
(0x20106a100000,0x2000000000),
(0x1440000000000000,0x80000000000094400000),
(0x100a120b100000000,0x0),
(0x80409140000,0x40000000000),
(0x4280,0x20200000),
(0x220000000000000422,0x10000000000000000),
(0x2001a04100000000,0x8040),
(0x808000009480000,0x2000000000000),
(0x8001c001c0,0x20000000000),
(0x1040104,0x220000000000),
(0x8180c100000000,0x10000000000000),
(0x10061006100004290,0x0),
(0x4000410041004000,0x10000000000010),
(0x1440,0x80100000000000000000),
(0x20000284000000622,0x10000000004010000),
(0xa00100000000,0xc000000000000),
(0x284000000000,0x2200000),
(0x804000009440000,0x10000000000000),
(0x2001a05100000000,0x0),
(0x812001000000,0x2400000),
(0x21902100000000,0x8000000000000),
(0x10801a8,0x100000),
(0x812001000000,0x500000),
(0x80010000a0a100000000,0x0),
(0x80010000a03100004280,0x0),
(0x8461a,0x80000000000080100000),
(0x20000000000000602,0x80040000000000000000),
(0x8000104090c0004,0x1000000000000),
(0x500400000000,0x2008000000000000),
(0x800094009400000,0x140),
(0x800500408580000,0x8000000000000000),
(0x8400000284400000288,0x0),
(0x608,0x80040000000000000000),
(0x90c0000,0x1000000000900),
(0x40014011000000000000,0x400000000000000000000000000000000000),
(0x800885088500000,0x0),
(0x408284006280000,0x0),
(0x8100000081c0000,0x1000000000000),
(0x490c4004,0x1000000000800),
(0x10240004,0x880),
(0x500054401400,0x2),
(0x14240000,0x800000000010a0),
(0xc041800180,0x300002),
(0x40000,0x800820080000),
(0x1000100010b00,0x0),
(0x1500100000000,0xa000003000000000),
(0x210421a000000000000,0x0),
(0x80000000000000618,0x80000000000082000000),
(0x200000800,0x80002),
(0x12001200000,0x40000000000160),
(0x80000000000000428,0x900000000000000000),
(0xa05100000000,0x100000000002100),
(0x50441004,0x20)
]
private def seg2_2 : List (Nat × Nat) := [
(0x200000800,0x80000),
(0x800000000000007e8,0x4800000),
(0x120812850040000,0x0),
(0x81800000,0x1000000000009180),
(0x40184099c00000,0x9100),
(0x1440,0x80000000000094400000),
(0x1440,0x11000000000),
(0x120a001012c0000,0x0),
(0x10000e08100001668,0x4800000),
(0x14000000000000001660,0x0),
(0x4000001440,0x88000000000),
(0x401040100000,0x20000000004030),
(0x10000e0910000166c,0x0),
(0x10000401100001668,0x80000000000000000000),
(0x2c4100000000,0x20000000002060),
(0x810001200000,0x80010100000),
(0x204020400000,0x20000000002060),
(0x5e3c,0x80000000000000300000),
(0x80010000a02100004280,0xa00000),
(0x100000041800000,0x2000000000006080),
(0x2080208,0x200400000000),
(0x8540804,0x100),
(0x812000000000,0x240000000000000),
(0x12011000000000000,0x800000000020900000),
(0x1041808114440000,0x0),
(0x6a100000,0x20000000000030),
(0x298021443c0000,0x0),
(0x180a100000000,0x10000000008010),
(0x10011a09100001464,0x0),
(0x81000040c100000000,0x80000000000000000000),
(0x10000040140000,0x8008000000000000),
(0x400004904,0x41000000000),
(0x8000005280000,0x10000000000030),
(0x800000a180000,0x20000000000030),
(0x40015091000000000000,0x0),
(0x41000030c100000000,0x0),
(0x40010000509100000000,0x0),
(0x200000000,0x0),
(0x10440004,0x110),
(0x10,0x6000000060),
(0x50040004,0x8008),
(0x84002882844,0x0),
(0x4280,0x8200000000000000000),
(0x40000000000000844,0x40200000000000000000),
(0x804480000,0x11000000000),
(0x0,0xa000000000000000800000000),
(0x0,0x4200000000004000000000),
(0x0,0xa00000000000800000000),
(0x0,0x180000000000),
(0x0,0x480000000000),
(0x0,0x80100000000),
(0x450040000,0x80000000000),
(0x0,0x14000000000),
(0x0,0x404000000000),
(0x41004100,0x4000000000),
(0x0,0x100800000000),
(0x0,0x400800000000),
(0x0,0x900000000),
(0x908,0x100000000),
(0x908,0x100000000000),
(0x848,0x400000000000),
(0x10011001000000000908,0x0),
(0x104100000800,0x2000000001002),
(0x0,0x110000000000),
(0x4000000848,0x100000000000),
(0x0,0x10100000000),
(0x2411240000,0x0),
(0x104100000000,0x2000000001002),
(0x1000104100000800,0x2000000000002),
(0x8120,0x24000000000),
(0x1000000818,0x400000000000),
(0x8028000000000,0x2020000000000000),
(0x8040000000808,0x4000400000004000),
(0x8480000,0x400000000000),
(0x0,0x800000000000000000000000800000000),
(0x1500100000000,0xa000000000000),
(0x29112900000000,0x2000000000000),
(0x90006088904,0x0),
(0x8052800000000,0x10000000000030),
(0x8000a02100000000,0x200000000000200),
(0x9312900000000,0x1800000100000000000000000000000000000000000),
(0x2011000000000000,0x1000000000021110000),
(0x120012441004,0x20),
(0x1e09114400000,0x20000000000000),
(0x800060a0946,0x19000030),
(0x80400000944,0x0),
(0x500100000000,0xa000000000000),
(0x144400000000,0x80000000000090400000),
(0x80000000000000008120,0x400000000001600000),
(0x42004200000,0x10000000000430),
(0x100014200000,0x88000000000),
(0x170d100000000,0x2000000000000),
(0x1f0c102180000,0x2000000000000),
(0x80,0x4220082000000020),
(0x9f03100c80000,0x40100000000000000000000000000000000000),
(0x140016200000,0x1100000),
(0xa840,0x40000000000068000000),
(0x40000000529100000904,0x0),
(0x408812006480000,0x0),
(0x21902108140000,0x402000000000000),
(0x952850e1ea186,0x400000001400030),
(0x8000804580000,0x10000000050),
(0x1902100000100,0x18000400000010),
(0x800000c0c00000c0c0,0x0),
(0x800c800000000,0x30000000000000),
(0x500400040000,0x21200000),
(0x6088904,0x100000000000),
(0x104808c80000,0x1100000),
(0x21902100000000,0x10000000000000),
(0x20812000000000,0x410000000000000),
(0x10000500100000000,0x8020000000000000000),
(0x800000000000000081a0,0x10000000001a10000),
(0x810000000000000081a0,0xa00000),
(0x1445000081a0,0x91e10000),
(0x2010201000000000,0x200000000020300000),
(0x2000218000000000000,0x90000000000000000000),
(0x1508100000000,0x2008000000000000),
(0x120000a0a100000b16,0x0),
(0x20806880814,0x0),
(0x400400004914,0x40000000000),
(0x80000001846140148900,0x200000008610220),
(0x8400848000000000844,0x10000000000000000),
(0x81000000142000008980,0x0),
(0x102100000000,0x8000000000018210000),
(0x400000108120,0x4008200000),
(0x20806980000,0x0),
(0x304101880000,0x200000000000240),
(0x106147980000,0x200000400000200),
(0x411244bc4,0x0),
(0x1100172c8984,0x0),
(0xc085011072ca9c4,0x1000028514030),
(0x509100000000,0x8000000000048010000),
(0x204000002040,0x40000000000060400000),
(0x9080000,0x100000000000),
(0x90089080000,0x400000000),
(0x90800000000,0x1000500000008),
(0x602,0x1010000000000000000),
(0x80018021000000000000,0x2000000000000000000000000000000000000000000),
(0x10000f0f100000000,0x0),
(0xc0000000c0,0x200000000000e00000),
(0x20042a000000000000,0x10000000004010000),
(0x1468d0a04014c084,0xa00100),
(0x11448e0a100000000,0x84c00000),
(0x500441041044,0x0),
(0x106a100000,0x2000000000),
(0x9080000,0x100000000),
(0x208000002080000,0x200400000000),
(0x1500100000000,0x802000000000000),
(0x10011021000000000000,0x2000000000000000000000000000000000000000000),
(0x108000009a80000,0x0),
(0x8100000089800000,0x20000000000000),
(0x11501100005204,0x20000000000000),
(0x10000b0e100000000,0x80400000),
(0x10004a141460,0x8000000000),
(0x940001001640,0x2400000),
(0x2001a011000000001440,0x0),
(0x21100100001640,0x100000000000000000000100008400000000),
(0x100449041844,0x0),
(0x140000001660,0x0),
(0x42100000,0x6000000000),
(0x200428000000000000,0xd0000000000000000000),
(0x808000009480000,0x140),
(0x8000009c80000,0x1000000000000140),
(0x1020100500000000,0x88000000000),
(0x88000001c80000,0x140),
(0x804000009440000,0x140),
(0x401440144,0x0),
(0x9802106c80000,0x480),
(0x4102000059040804,0x20000000000000000000000000000),
(0x201000002010,0x800000000020900000),
(0x201000006a10,0x2000000000),
(0x2810,0xa400000000),
(0x458040804,0x0),
(0x1001100100000280,0x20082000000020),
(0x10089880000,0x2400000000),
(0x1104100000000,0x102000000000000),
(0x504400001004,0x20),
(0x1001504100000000,0x20000000000000),
(0x11091109100000000,0x0),
(0x110a1108100002810,0x0),
(0x848509500002c54,0x2000000000062500000),
(0x85001096c0814,0x100160),
(0x284c509101044114,0x8510000),
(0x2448044000000000,0x400000000),
(0x608000000080000,0x8010000),
(0x1040104,0x1000100000008),
(0x2840000000000000,0x40000000000068400000),
(0x100411440104,0x0),
(0x8084800000000,0x220000000000000),
(0x1a00100000000,0x1008000000000000),
(0x500052040000,0x100000000),
(0x1408100000000,0x820000000000000),
(0x19011901100000000,0x0),
(0x12081280000,0x400000000),
(0x1c80000,0x200400000000),
(0x120000081240000,0x8000000000000),
(0x908000006020002,0x20000000000000000000000000000000005000001090001),
(0x2001004142100000,0x20400000000),
(0x140016000120,0x4000000010),
(0x10809a800000000,0x0),
(0x900a8104180,0x4400000000),
(0x10000a001a100000,0x20108000080000),
(0x42800000,0x820000000000000),
(0x10095021084800000000,0x0),
(0x9d0e1081800000000,0x0),
(0x1400000016400000,0x240),
(0x12000000120,0x100000000001300000),
(0x12000000120,0x400000000001600000),
(0x116011033800000120,0x0),
(0x100000021800000904,0x10000000000090000),
(0x50040000,0x2008000000000000),
(0x4940810c4800000000,0x0),
(0x1e0a10e5800000000,0x80080000),
(0x8128812000000,0x2000000000002200),
(0x28100000,0xa000000000),
(0x8038800000000,0x2000000000002080),
(0x800a8100000,0x502000000000),
(0x10001001100000000,0x100000000000000000000000000000000000),
(0x100210021000000000000,0x4000000000000000000000000000000000000000000),
(0x90c000000000000,0x100000000000009010000),
(0x1708100000000,0x2050000000000),
(0x142000000000,0x90),
(0x1f0a100008120,0x60000000000),
(0x420042900000,0x100000000000),
(0x90018a0a100000000,0x400000000000008201),
(0x90000000900,0x10000000000019000000),
(0x8000000a800,0x20400000000),
(0x100016000904,0x100000000),
(0x36000000000000,0x100000000000500300000),
(0x1f001000000000000,0x80000000000000000),
(0x144000001000,0x8010),
(0x42100000,0x42000000000250),
(0x1000000c1000000000000,0x200000000000e000000000),
(0x80050040904,0x840000000000),
(0x412081000000000000,0x110000000000000),
(0x370021000000000002,0x2500300000),
(0x140016031000000000000,0x300000),
(0x1e001061841808120,0x10000000000090),
(0x80000018800000000,0x10100000000000000000),
(0x1f04101a800000000,0x100000000000000000),
(0x200000052000000520,0x100000000000000000),
(0x40000014400000,0x880000000000000),
(0x1040804,0x2200010),
(0x40000001440,0x10000000000),
(0x80088048804,0x20000000000),
(0x80ff800000000,0x0),
(0x1f0210bc800000000,0x10800000),
(0x18001800000,0x10000000000190),
(0x808080800000,0x10000000008090),
(0x140010fe841040400,0x40000000000000018000014a00110),
(0x800c881800000,0x10000000000190),
(0x90009000000,0x3000000000000),
(0x410041000000,0x42000000000000),
(0x50001a00a800,0x2400080000),
(0x10000008180,0x40400000000),
(0x110016208980,0x400000000),
(0x808094800000000,0x2000000000000),
(0x80a1800000000,0x20000000000030),
(0x940810e5800000000,0x80000000000000000000),
(0x1000000014200000,0x10000000000430),
(0x360000000000000000,0x100000000000500000030),
(0x400000000000000000000000000000008000009040000,0x3000004090101),
(0x400000000000000000000000000000008000009040000,0x3000002090101),
(0x1d0d989040000,0x2000400000000),
(0x8038800000000,0x2004000000000000),
(0x4000411041100000,0x110),
(0x808091800000000,0x110),
(0x18001800000000,0x10000000000010180000),
(0x1d071081800000000,0x510180030),
(0xf0800000602,0x10000000000090000),
(0xc000c00000,0x200000000000e0),
(0x140016008120,0x1100000),
(0x509100000000,0x80000000040090000),
(0x80028f0b110260002,0x40000000000000000050001090000),
(0x800c800000000,0x200000000000e0),
(0x1044904,0x200000),
(0x28b46949040000,0x8040),
(0x8044809040000,0x1000000000000000000000000000020000000000060),
(0x200028102900000000,0x10090000),
(0xc028c00000,0x20000000000060),
(0x70460406,0x100008),
(0x200000902100000000,0x80000000000090000),
(0x200028902900000000,0x90000),
(0x4210,0x200000000042300000),
(0x28112900000000,0x1100),
(0x280000952900000012,0x4110000),
(0x219429000000004014,0x0),
(0x21902108c800004210,0x0),
(0x120000000000000012,0x80000000000000000000000000000),
(0x4000002844,0x22000000000),
(0x481c4900000000,0x2000000000000),
(0x8000a8004280,0x2000000000),
(0x421a000000000000,0x400000000002500000),
(0x110089205600,0x400000000),
(0x140011244014,0x80180001),
(0x140001001640,0x500000),
(0x81204210,0x4000000000),
(0x8803c800000000,0x0),
(0x280000021800008022,0x18000000000000000000),
(0x81200000,0x240000000000000),
(0x1244314,0x4000080000),
(0x1240000,0x2200000000000000),
(0x40000000411000004110,0x1100000),
(0x100090fc800004210,0x800000000000000000000000000200000000000480),
(0x4004c004c00000,0x480),
(0x219021021800008022,0x8000000000000000000),
(0x1000000052000000,0x60000000000000),
(0x2100010dc889c64212,0x848400004180148),
(0x80000081800000,0x410000000000000),
(0x40000014440000,0x8008000000000000),
(0x1000000014240000,0x800000000000a0),
(0x1d0c10a98ab800000,0x0),
(0x150c10cc800800000,0x2000000000012080000),
(0x29902102180000,0x40000000000000),
(0x60036000000000000,0x400000000000000000),
(0x28022000000000000,0x400000000080600000),
(0x1001506100000000,0x0),
(0xa100000,0xe000200000),
(0x14021402100002840,0x0),
(0x1500100000000,0x8000c00000000),
(0x4130c100000000,0x0),
(0x140000000020,0x111),
(0x144000000000,0x8010),
(0x910e10a180000,0xc00000000),
(0x4910c108180000,0x0),
(0x4001508100000000,0x800000000000000),
(0x428002000000,0x20240000),
(0x110c100000000,0x10000000000050),
(0x104400000004,0x110),
(0x400400004004,0x800000000000c0040000),
(0x4001509100000000,0x0),
(0x10009080000,0x2410100000),
(0x1d0e100000000,0x2000000000000000),
(0x506400000004,0x1010000000000010),
(0x2,0x1010000000000000101),
(0x952000000020,0x11),
(0x890014400800,0x11),
(0x420052800000,0x1000000000),
(0x8000008180000,0x1080000000000000),
(0x410043104010,0x1),
(0x510400000000,0x20000000000060040000),
(0x1502101880000,0x2000000000000000),
(0x400042100000,0x804000000000),
(0xa0006a000000,0x2010100000),
(0x144000000000,0x1140000000000101),
(0x810009280000,0x410100000),
(0x1509500000014,0x40000000000040),
(0x140006000000,0x4000900000),
(0x28400000,0x22000000000),
(0x200000052000000,0x2008000000000000),
(0x40800000428100000904,0x0),
(0x812000000000,0x50000000000000),
(0x4100418400000000,0x400000000000000),
(0x806080000,0x500000000),
(0x40026002600,0x10000000000),
(0x0,0x4000000000000000000000000000000000000000800000000),
(0x0,0x800000000000000000000000000000000000000000800000000),
(0x10001000100000000,0x800000000000000000000000000000000000000000),
(0x0,0x6000000060),
(0x0,0x1010000000000000101),
(0x10001000100000000,0x100000000000000000000000000000000000),
(0x102400000000,0x2080),
(0x848,0x40020000000000000000),
(0x9080000,0x1002000000000000),
(0x408100000000,0xc00000000000000),
(0xa00100000000,0x204000000000000),
(0x40000,0x200880080000),
(0x5004,0x80080000),
(0x50040000,0x200800000000),
(0x5004,0x20080000),
(0x4210,0x80400000000000000000),
(0xa002000000000000,0x40080000),
(0x204100000000,0x300000000000000),
(0x0,0x11080300000),
(0x1240000,0x220000000000),
(0x10240000,0x2080),
(0x5200,0x82000000000),
(0x500400000000,0x8008000000000000),
(0x812000000000,0x500000),
(0x608,0x50000),
(0x4210000000000000,0x80400000000000000000),
(0x81800000,0x410000000000000),
(0x140000000020,0x110),
(0x14200000,0x88000000000),
(0xa002,0x10080000),
(0xa002,0x40080000),
(0x602,0x8010000),
(0x500100000000,0x8020000000000000000),
(0x90800000000,0x1002000000000000),
(0x14400000,0x110000000000000),
(0x6080000,0x500000000),
(0x102100000001,0x2000000000002),
(0x4180,0xc1000000000),
(0x20000001080000,0x3000000000100000),
(0x428000000000,0x20280000),
(0x2844,0x22000000000),
(0x38800000000,0x2004000000000000),
(0x10400100000000,0xc00100000000000),
(0x12004200,0x8200010),
(0x500100000000,0x800000000005800)
]
private def seg2_3 : List (Nat × Nat) := [
(0xc08100000000,0x400000000000480),
(0x408100000000,0x404000000004400),
(0x802100000000,0x200000000008220),
(0x204100000000,0x100000000002140),
(0x802000008100,0x41000000010),
(0x140012200000,0x1100000),
(0x418000008900,0x4100000000000000000),
(0x100000081a000000000,0x100000000080100000),
(0x1800000a180018,0x0),
(0xf08,0x34),
(0x428000000000,0x8200000000000000000),
(0x1608100000000,0x2050000000000),
(0x2810,0xa000000000),
(0x20400000892c,0x2000000000000000000),
(0x1900108180000,0x800000000000000000000000000002000000000000),
(0x4410440000,0x80000000000),
(0x81800142100000,0x3000000000),
(0x4110c128400000,0x0),
(0xc18100000100,0x400000000000400),
(0x38c100000800,0x200000000000240),
(0x2001500006880000,0x8000400000000),
(0x81a000000000,0x100000000081100000),
(0x900,0x40100000000),
(0x8000800,0x8),
(0x2000000128,0x100000000000),
(0x4480000,0xc000),
(0x10000000000000000000000000000000000001000100000000,0x4000000000000000000000000000000000000000000000000),
(0x8180810,0x0),
(0x8480840,0x0),
(0x9080900,0x0),
(0x80808080800,0x0),
(0x10104200,0x8200000),
(0x800028000000,0x402002000000),
(0x2000008100,0x41000000010),
(0x200100000001,0x100000000000000000000100000000000100),
(0x140002200000,0x1100000),
(0x20000402,0x8010020),
(0xa02100000000,0x200000000008200),
(0x1608000000000,0x2050000000000),
(0x142000104200,0x8200000),
(0x1100000000000,0x8000c00000000),
(0x140000001640,0x500000),
(0x500100000000,0x802000000000000),
(0x418100000100,0x400041000000400),
(0x421000100000,0x600000),
(0x104000001040,0x100000000010500000),
(0x146000001400,0x10),
(0xc000c00000,0x30),
(0x10c0000010c0,0x100000000000500000),
(0x120016000000000000,0x80000000000000000000000000000),
(0x10081e000000000000,0x80000000010000000000000000000),
(0x440344000000000,0x100000000000000),
(0x104000c014c0,0x400000000),
(0x600060a000000000000,0x10000000000000000),
(0x1600100000000,0x20000000100030),
(0x100089205640,0x1400000000),
(0x95001095e0004,0x10000000000000000000800000830),
(0x500028504200,0x2000000010),
(0x1d02108140420,0x810000000000800),
(0x10b5001095e0620,0x10000000000000800000c00200810),
(0x95001095e0200,0x10000000000000100000400200810),
(0x401440004,0x1030),
(0x802084009560000,0x10000000000000000000000000000),
(0x800000608000000000000,0x10100000000000000000000),
(0x409040000,0x100000000000),
(0x808000009580000,0x0),
(0x602,0x8010000000000000000),
(0x1500128500200,0x800002000000810),
(0x1001502100000000,0x800000000000000),
(0x800000a180000,0x60000000000000),
(0x4000051140004,0x800000000000800),
(0x8494808520202,0x800100410080808),
(0x498049144284,0x400080000),
(0x809c8a9100000,0x500400000000),
(0x8094809100000,0x500410080000),
(0x400000004280,0x200400000000),
(0x80809702100005602,0x100000000000000000000000000400000000),
(0x110089204600,0x4400000100),
(0x380088005604,0x400080000),
(0x808980809c05424,0x40400000080000),
(0x14210b0c100001024,0x0),
(0x380008005604,0x400080000),
(0x20000081200000,0x40000000008140),
(0x40060606,0x101000300008),
(0x808095800000000,0x0),
(0x80f5828400000,0x400400000000),
(0x1021000114240000,0x101000000000),
(0xc0000000c0,0x100000000000d00000),
(0x200060006000000000000,0x100000000000000000000000000000),
(0x4000c400c4000000000000,0x8400000000),
(0x809104109180000,0x0),
(0x804000009140000,0x40000000000000),
(0x15121012c0000,0x8000000000000),
(0x400000004180,0x41400000000),
(0x1f04114644180,0x400000000),
(0x1021000114240000,0x40400000000),
(0x1104100000000,0x110000000000000),
(0x11400100000000,0x820002000000000),
(0x204100000000,0x2000000000022410000),
(0x41304101880000,0x0),
(0x502400001004,0x800),
(0x800500409c41104,0x8002000300000),
(0x8080800,0x400000000000),
(0x100011001500000014,0x2000000000000000000),
(0x1200000012c0000,0x1000000000000),
(0x8080800,0x100000000000),
(0x100000089800000,0x1008000000000000),
(0x1f00100000000,0x8000000000000),
(0x850100dc80210,0x1002000200140),
(0x520512089cc0e1c,0x1000000000140),
(0x8000009c80000,0x20000000000140),
(0x502400001004,0x40),
(0x2020000000000000612,0x4100000),
(0x400000000000,0x820082000000000),
(0x200000012c0000,0x1000000000100),
(0x1200000812c0000,0x0),
(0x20000000000000212,0x400000000002500000),
(0x14c0104000c00814,0x0),
(0x1502501240004,0x100000000000100),
(0x9000000090c0000,0x1000000000000),
(0x10000f0d100000000,0x60000000),
(0x41300189880000,0x2400000000),
(0x50040004,0x2120),
(0x91001090c0814,0x400000000000000000000000000000000000300100),
(0x21500509cc060c,0x1000300940),
(0x21902109c80000,0x140),
(0x109500109080200,0x400300900),
(0x9500109c80000,0x4940),
(0xa001501509c40214,0x18002000304940),
(0x400100000000,0x100c00),
(0x20000000000000422,0x100000000004300000),
(0x1000000c9ac0000,0x0),
(0x1f05114640000,0x400000000),
(0x20800000618,0x10000000000),
(0x1660,0x100000000014100000),
(0xa05d0000005c,0x500000),
(0x100000001420,0x88000000000),
(0x10000f0d100001024,0x0),
(0x504409441704,0x1000000040),
(0xc000c00000,0x100000000000d0),
(0x100100001001,0x200000),
(0x800000428,0x9000000000),
(0x108040000,0x120000),
(0x40000038cd00000602,0x0),
(0x304101880000,0x100000000000140),
(0x104000001444,0x8000000000),
(0x102000001424,0x8000000000),
(0x81200000,0x50000000000000),
(0x8100000089a00000,0x0),
(0x1502100000000,0x800000000001800),
(0x2800280,0x82000000000),
(0x81800000,0x1018),
(0x80089000000,0x101000000000),
(0x2201200000000892c,0x2000000000001100000),
(0x8,0x500000801),
(0x8,0x500000001),
(0x828400218,0xa000000000),
(0x800000218,0x804000000000),
(0x34440444,0x100),
(0x800000218,0x6000000000),
(0x8000000,0x120000),
(0x40100120,0x8040000000400040),
(0x4000000042100000,0x140000000000000),
(0x104101080000,0x802),
(0x184909100000,0x10000020800),
(0x44800000608,0x80000000010),
(0x40800000628,0x80000000000),
(0x4000059540004,0x850),
(0x8005800580000,0x50),
(0x80010c128540000,0x8000000000050),
(0x4800000608,0x91000000010),
(0x1542100000420,0x800000000000800),
(0x220000000000008622,0x0),
(0x2801546108100508,0x10000010),
(0x420046100600,0x10000000000),
(0x95c0000,0x1000000000800),
(0x1500100000200,0x800080000001800),
(0x1d00102080208,0x8000400000000),
(0x1500100001400,0x800080000004800),
(0x14809100000,0x20800),
(0x500140000000,0xa0000),
(0x1500100000604,0x808084000000800),
(0x802180000,0x804000000000),
(0x80a180000,0x6000000000),
(0x890800000602,0x10000000080080000),
(0x10809100000,0x20800),
(0x10000000100,0x40400001010),
(0x810000c0c100000000,0x0),
(0x200040000491c0606,0x10001000004010800),
(0xe9810000166a,0x4810000),
(0x4000000000000001668,0x80000000000000000000),
(0xc08100000000,0x4000000000004810000),
(0x1502100001404,0x800000000004800),
(0x500100000000,0x802),
(0x1510509040604,0x800000000000800),
(0x9100000,0x20800),
(0x4000000a00100000c4c,0x2200000000000000000),
(0x9100000,0x20000),
(0x808094800000000,0x140),
(0x8005004a8000000,0x8000000000000),
(0x1000000c9ac00000000,0x0),
(0x4000000062000000620,0x2200000),
(0xa8502800,0x0),
(0x8000000,0x20000),
(0x10cc0000004c,0x800),
(0x14009580,0x1000000000),
(0x11290908,0x0),
(0x90806080808,0x1),
(0x2020000081400000682,0x0),
(0x808094800000000,0x10000000000000),
(0x8010801080008,0x10000000000010),
(0x20400000284100000602,0x0),
(0x8400000284c00000000,0x0),
(0x8014801480008,0x0),
(0x8011801180008,0x0),
(0x14200000,0x9000000000),
(0x80038005004160c,0x8000000000000),
(0x90800000008,0x3),
(0x2000205020500000,0x50),
(0x2800285000000000,0x50),
(0x0,0x20000),
(0x90009340006,0x40000000000000001000000000020),
(0x1080a10022a,0x201010),
(0x808094802100000,0x0),
(0x8000850010000,0x0),
(0x90008040608,0x500000),
(0x2000682,0x100000),
(0x90809040608,0x40000000),
(0x4400408,0x40004020),
(0x810010000,0x0),
(0x10410500000124,0x40004000000040),
(0x10421428100000,0x1000000006000),
(0x10010000,0x0),
(0x8004881200408,0x1c00000008020),
(0x22000000240000,0x40000000000000000000000000000),
(0x12000000140000,0x40000000000000000000000000000),
(0x12000002140000,0x2000000000000000),
(0x20100000,0x1000000000003012),
(0x422000004200000,0x0),
(0x2402000024000000,0x0),
(0x602000006000000,0x0),
(0x212000002100000,0x0),
(0x282000002800000,0x0),
(0x26000000240000,0x0),
(0x8022000080200000,0x0),
(0x600000b840000,0x1011000000000000),
(0x16000000140000,0x0),
(0xa0020000a0000000,0x0),
(0x8082000080800000,0x0),
(0x2000080800000,0x30000000008010),
(0x20000a6800000,0x30000000000000),
(0x80808082,0x0),
(0xa000a002,0x0),
(0x24002402,0x0),
(0x6000602,0x0),
(0x2800282,0x0),
(0x2012000020100000,0x0),
(0x6000000,0x801000000000000),
(0x12000022100000,0x20000000000000),
(0x200022,0x0),
(0x10000000140000,0x1000000000004),
(0x20000004200000,0x1000000000402),
(0x22000080240000,0x8004),
(0x22000004240000,0x1000000000000),
(0x80020000a0a00000,0x0),
(0x22000084200000,0x10000000000000),
(0x20000a1200120,0x4000000000004000),
(0x20020000a4000000,0x10000000000000),
(0x202000002900000,0x20000000000000),
(0xa0000000,0x4008000000000000),
(0x2000002800000,0x2020000000000000),
(0x100012,0x0),
(0x202818006100000,0x0),
(0x202000006800000,0x10000000000000),
(0x6000000,0x101000000000000),
(0x10000028140000,0x4082000000000000),
(0x402000026000000,0x20000000000000),
(0x20024014a4000000,0x0),
(0x2000002100000,0x60000000000000),
(0x2000006000000,0x5000000000000),
(0x2000006000000,0x8004000000000000),
(0x22000084240000,0x0),
(0x2000004240004,0x100102),
(0x402000026200000,0x0),
(0x2000004240104,0x200000000500200),
(0x6000000,0x101),
(0x400000000000000000000000000000008000006000002,0x1000009090001),
(0x4000000000000000000000000000000082c48a7200000,0x1022000092421),
(0x400000000000000000000000008080008000006000000,0x1000008090000),
(0xa0000000,0x1008000000000000),
(0x2402000004000002,0x200101),
(0x1f08114640000,0x40000000000000000010001100000),
(0x600000016080000,0x0),
(0x28100000,0x1081000000000000),
(0x28100000,0xa1000000000000),
(0x22000080240000,0x8000000000000),
(0x28d09110246a12,0x40000000000000000050001090000),
(0x1950452a1c0000,0x0),
(0x1800000e140002,0x1000001090001),
(0x80000080800000,0x1008000000000000),
(0x2000000340000,0x40000000000000000000000000030),
(0x219021081c0000,0x800000000000040000000000000000000000000000),
(0x881200ec80902,0x24000000040),
(0x1002000050640000,0x40000000000000000000000000000),
(0x85041873c0000,0x230),
(0x910219d2c0210,0x80000400100020),
(0x291021852c0000,0x0),
(0x6000002,0x18080030),
(0x6800202,0x10),
(0x8000006900002,0x1000009090201),
(0x400401846416,0x40000300000),
(0xa4002002,0x10),
(0x4002002,0x40080010),
(0x2,0x40081008),
(0xa0000002,0x1008),
(0x8000006000002,0x1000009090601),
(0x140000,0x40000000000001100000000000000),
(0x8085856800002,0x1000000000210),
(0x500524100000,0x8000000000410),
(0x2,0x10084008),
(0x40000000000000000000000000000,0x10000000000000000000400000000),
(0x2,0x40000),
(0x0,0x40004),
(0x602,0x1010000),
(0x401000100202,0x82000400800),
(0x30440446,0x100008),
(0x402000024000402,0x20000000000020),
(0x20000402,0x101008),
(0x4002602,0x200000),
(0x0,0x1008000044200000),
(0x802000009540000,0x40000000000000000000000000000),
(0x802400049044004,0x10000000000000001000000000000),
(0x802000009140000,0x40000000000000040000000000000),
(0x802000009140000,0x40000000000000000000000000110),
(0x12000022140000,0x0),
(0xa602,0x40300000),
(0x20000081200000,0x40000000008040),
(0x803104109140000,0x40000000000000000000000000000),
(0x4100000043800202,0x800000000000800),
(0x8081041091800000602,0x0),
(0x800,0x8),
(0x818,0x10000000000018180000),
(0x100110828,0x2),
(0x800210000,0x10000000),
(0x448,0xc0000000),
(0x108000005a00402,0x100000a0),
(0x448,0x40000000000044480000),
(0x8002000080a00108,0x20000010000020),
(0x8100000500400002818,0x0),
(0x10000000506500000608,0x0),
(0x506500002e18,0x18100000),
(0x40e546501a43e18,0x20000010100000),
(0x800000014400000a91c,0x0),
(0x4010400500000000,0x804000000000),
(0x10010000102100000000,0x2000000000000000000000000000000000000000000),
(0x4914,0x4010000000000000000),
(0x210000,0x10000000),
(0x90800000000,0x3),
(0x20000402,0x40004008),
(0x88038800000000,0x1000000000000),
(0x808085888140608,0x0),
(0x4100438400000000,0x2000000000000000),
(0x40000005004a000266a,0x10),
(0x4000000000000001668,0x10080000),
(0x28000000a8400000,0x4000000000000000),
(0x5195a000262a,0x50080010),
(0x528400004204,0x800),
(0x800000c3c,0x8000000000),
(0x80409440000,0x0),
(0x200000000000001420,0x100000000014100000),
(0x200000509100009e3e,0x2000000000014100000),
(0x10000,0x0),
(0x18090800000028,0x2000000000802),
(0x3a090800300028,0x18000800),
(0x3a090810301028,0x8000800),
(0x90800300000,0x100000000),
(0x90881a00000,0x110100020),
(0x90800200000,0x110100000),
(0x8060800000000,0x8004000000000000),
(0x1044004,0x20080010),
(0x21000000210,0x400000000002500000),
(0x3a090814201028,0x800),
(0x200000,0x100000000),
(0x108000606,0x10000000000000000000000000809),
(0x90809040608,0x10000000),
(0x48081404c8,0x0),
(0x8504109080000,0x2000000000000),
(0xb5045091c0004,0x400830),
(0x800a8000000,0xc00000000),
(0x104100000000,0x102000000000000),
(0x1504128100000,0x2000000003010),
(0x1001504100000000,0x8000000000000000),
(0x12081240000,0x800000000),
(0x6000000060a000000000000,0x100000000000000000000),
(0x15045a9340004,0x403830),
(0xc08000009040002,0x100000000000000000000000000000003000000080801),
(0xe1a000028340002,0x20000000000000000000000000000000000000000002020),
(0x100300000,0x10000821),
(0x48a,0x18000021),
(0x402,0x11000020)
]
private def seg2_4 : List (Nat × Nat) := [
(0x800000288,0x82000000000),
(0x8500109180000,0x2000000000110),
(0x500109180000,0x2000000000110),
(0x100300c0a,0x10000021),
(0x2800ac8,0x40200000000000080020),
(0x10824002588,0x400000000),
(0x10000f09100000848,0x48400000),
(0x1902100000000,0x10000000000030),
(0x12012422100000,0x0),
(0x10000509100002848,0x48400000),
(0x10000506100008900,0x19000000),
(0x280000002850,0x2000000000),
(0x10010000100100000000,0x2000000001002),
(0x20000a6340000,0x18000000),
(0x948000000000818,0x40000000000048080000),
(0x200d18106180000,0x4003),
(0x8001800100000000291c,0x10001000000019000000),
(0x10010000502100002840,0x0),
(0x202000006900000,0x0),
(0x1000050210698295c,0x19000220),
(0x1008250435cc,0x0),
(0x10000502181241444,0x800000000),
(0x500401041104,0x20),
(0x10000f0d102800848,0x80008400000),
(0x608000000000,0x2050000000002),
(0x5001a7a41fc8,0x8080033),
(0x500181200210,0x2000000001002),
(0x810081a02810,0x400000000),
(0x100081a01440,0x1000000000),
(0x500143b80010,0x20000000000a3),
(0x502100002840,0x8000000000018000000),
(0x500581a80014,0x20000000000a3),
(0x100100300d08,0x18000023),
(0x104189040900,0x2000000000006),
(0x500128300d08,0x12000023),
(0x20000a6340000,0x30),
(0x4801508128100000,0x1000000000000000),
(0x500500004104,0x2000000000002),
(0x2250016e382dcc,0x400000481400231),
(0x2350256a1829c4,0x400080081440030),
(0x124102400000044,0x10000000000010),
(0x2000084200000,0x10000000000030),
(0x80150012c1025c8,0x2000400000003),
(0x100005021000029c8,0x11080000),
(0x20000a4200000,0x10000000002020),
(0x100128300d48,0x10000023),
(0x41100128104280,0x2000000060),
(0x100005001a8344f98,0x2000010082067),
(0x100021001a8344698,0x10000000000000000000400002060),
(0x21004a8244b10,0x10000000002024)
]
private def seg2 : List (Nat × Nat) := seg2_0 ++ seg2_1 ++ seg2_2 ++ seg2_3 ++ seg2_4
private def chunks_g0_0 : List Nat := [
0x6806972d1ac59568e746a3900005aa1ba2a036a2f59568e638a38000a38a39a27a1c0fb11496811ca3da270009ed13f46252c0bc1e51e80d7a3e000a3d88673e24779d0b95ab657165274167a3d00034f828a1ba280b91654620d629ba3d000740a2705954808e469a2700005b5255c3647a1da39886a1c73e05911457999511c87a595a3c2473510680b91274f58335dd3fd2741624620d6a390002df07468e1a8834127a3c000577740a1d4ab88673e05911422a46908f11c247a3900018c18f5c305964773ea1da3800001c0235b95c318f1903f1647a2a73e059a2c7130732ed595a139b85425791ac72899510f98297a6e2a3700006871e737a13073a2c00049178971373e0000405c398901b01c0239ad9ae02a7265b918f97564705973e491a2a040000a1ba2815c537a2a000a0d001725a2aa2c04258401c189a0d0009dea3700c01b0251891940280435a186517f382a2c71b71f7227301b906e8ff07f6f8a3899303b19d980a2c0000fe5776c0a38a38000a2ca39a3a9c8a3ba2c,
0x37a170f85cc01b0250265b8a370fea407408a4a3d6478129ff728323a1804000071b71f72224508c091258a4000073577d9eda3d13b13f4621e82b40d7a3f000274352090a18a3d0005c3726a175cca37a2a02a02c180a382743e9323a245cc00014516342e1e01e80d7a380001431621e01e80dca37000a3ea0e875886a29a282741624622720daa2a00021b886a2900014516342e4621e80d7a28000a1ba281434620dc1e8a0e00001c0235c3a175775cc3e83e9274a16352a2902a02ca2fa27a0e26d19c3f01c74050712175cc000101a1ba2973fa2f1021ac073068834a29000a292ed0621b41b771ea290000640732f90621c171e86ea290000630672eda2700064373e01b02518873e000726a37188a3ea27a2a73ea1da1c0fb11496896e11c0b982888624773e000740a295485959ff71ea25a1d00005ba1d88673ea1c57998299511c0b924773e000577740a1d73e540a39a3c73e00018c18f3f173ea1c5799829951250a60b9a2a88697a4d7a2a000577a3888673ea39a1373e000,
0xa0724865b06271e259a070000639027dd26786e062a070001aa1be26d90c0e07150671ee0cc45091d00000200e00f9de3ab3af3b63bf50ca0703b03d48193b71f1a16210781a491d0420437c019582a9ca48100071a72976f04204391221c5814817c248100018b3ab9de0435570373b599374d1a671f1a4a400fea0700071a7299ee74d0003999dea079cea0d005007725040a4404204303717f01b01c72602318552703b5fd02a02ca41740a4774d98c577a4613b13c5377149a410b2b004000041b7c01c47dea470000099ed74d0f89a474342a6af1c271e4264292033f0067774a4600077da4574323311624233712b1af1c774d06674d0006af1c25c78a007fa450001891915c38e001b05b03a03ba4299557aa4110f9bb97a96b97c0970b6a437c024209a0b52280b82ad34f35482802c6439670e07151af5952430b1140297a440009ed13a13c2ab2ad7152ad00060f75e228a430007405cc70ba420009959c810fa410007408a422a10f2285cc00005a52b03c03d04073e042043,
0x82a0631e121715442e00006878914516334e5372b40d742800026d2e20670e00e52e45471452b440600072673577d31a00162162265c06831a0009d0a4831a0040140151953b66223e83d044027431a00059c41442e31a195428274352a160909e55a3440013a269100f040624110264919c1e814531a000143162a370241e8a260dc44e07407626c4400132eb4280003e8274352a160907889e54400135a39100f0406a442709284286f05fc31a15431a0000633f08ae5e68a09280000a30a72bc3550db29b406a070cc2764060001984054915af7891c144000003e0422e238259c62242e1433e8a372e138451951a4ae44e6ad92844c01319844042e00026d274352426a16a1b0136f30e00f042e84019c2e41023550a710722142e0001815775c37408a43e83e9274a1635209091da0da442701ac90b0e01d91ed3df0cc935a4800071a72172572900100b0ff38c3af3bf72a1b1068255a470009939c8974a4600006878914516334e42e0d71e8a440000a30a7a071af73f073102247a0d,
0x3520904067c0a2e6850a30a783171e2480622594060005c398d13b13c4320201e11e80e10e58487c08844af28d6f00752138480002e252028d8484af7c6848000a17274352a1609091d7c0a2e08fa0d68598d00022023398d24468507109733468500014315c4291e11e80eb0e52727c0520a17000181195682a2b01571e71f2e12ee249102812024678a0700018a18b9ed03b42e00071a7258e39eda4700104204303738c3b62de9129c803a31a00005a9d003c03d18b042043037a17577a4731a00b00c0fea40a0727627600073577d9d042e2763e941402e1952760003e8a3701e195a07000274352a161a60041c792826d1ed5a30f067807107625882a44d2766491e114542c5472760000a744e0cc0d93550622762760000e00e52702b472f1455479280001815c3a2f3e83e9274352a1640642e02e4403500e00e91d91ed5a34720cc0d744e64244d82a5af1452af42e0000a30a729b44e00071e7894280a30a50a71451632b40e93550621b90732594400001c74030650712700e03ee,
0x9939c899009f244a490006af7c01b3a4800068518119598d980a4979ba4800c01e194a4a1c7860a4b7c067097197a0a76850001be2e16af06e82a0a9834a4b00012b12c971a4a00059671e2e10717c08349848120241c7a4900079b9286af67097197a0a7a480001bf82c12c19497112b92800098799b2498480009ed03a03b9939c89856706af7c02e2685000577a2e40600162187165c06840600073577d9d042e042043037a0703a03b40698d5a184800c0fe9287c068542967c0135fd01e406000726a400fea2e0002e29282746af15c70e31b06e928000a0d26da161c792892800014315c1e11e80e5a0d00000401419438c98d0008487c068514315c98d2721e80eb848000352a162faa2e00408f1026850a31c707165b68500014315c4290131e13fd98d0002e26220046af84827414315c2720eb1e8848000848352426a1b01371ea2e1021c284800014315c4410ef1e884800017f5c384800c0fe01ea2f1a040613b13c4324725370e10e531b71e7992b510d23311f406000a17274,
0x99075299b0a60ad32b34b06640302e4f04d20009d03cc18119558757697e98d96d41490d9a06ad7c04d2860a0d075846a4b21f40370d2610a79719820af32d15627427215a3cc0005946142249710881111940131c44d24d20000750766a7213a4b00007171e5944d197111198458ba0d0002e171ea0d00c01e194a4b6af06e1bb2e070e6ad70d7744033291566ad0001be261a4aa4b00092806e6af70ea0d70d7743df329201156a0d0008605949710a7111250479a0d0002619289280009ed03a03b9819c89a097b98c9919959859900a60ad0af2223cca0d98d414a4b7c059407532b34b4033cc0002e26af26459471e06e07f70e70d774403156201a4b00017fa4b01e7c02660757dea0d0009ed3cc2e2a4b6af98d26426641471e06e07f42670ea0d2037740673cc00017f2cf2e25c36af0672642662e44af71e06e01e5253ed77449f13c2a41e11e80e1a4b0007c05940710753cc24f9fe3cc00068571f722726a48a4918119501e19473067b07882a90d97097a1066850009ed03a03b,
0x734b44d252f0001ad7377cb35259563b09026752f0004f61bd24a63b4d200022a4819bc4f02274d20680730741ad7375951282400b62674810000a40a638a0731ad5952674f000093b4812274d206807307465c0052410b91ad59562e4810008716274f61bd52f62f4d20000a40a610f3b600538a0680732672ce5954810004f675638a00071a7217257299de9f8a4731a00100b03d3af3b63bf72696812187725b31a00000200e00f0309de38c3af3b63bf38a1a593b71b71f7226211a45844060430373cc9c803a1950161811a500018a8829ed03a4060007217291a571f61e06d6a50422d51a50001a558106d1a500005a5ac38a03c03d1a193b71b71f7221a46215843cc9681269c80372540692d838a0000fe1002583cc00071a72172974d9ef38a00048127631a4063cc00100d38a38c6211890421a156738b1940339192760009d042e0420430376853cc71b71f722726a481b94d219518158757697e96d01e73006e90d75299b2613cc0009d103a03b9819c89a097b991995a46985,
0xe50fe3ed1e538a00009e09f0a752f38a789073a180232471021ae4404400004224b44f69ed0e00e53ed2b438a00038a36d36d0000050165779de195a2e3e83e965c4377282fa2fa0001815c33e83e92743520904a206878924108f10236da3d01f1c236d00034f4b44f60e00e53ee1e52b40fe4a20004a206807378914516324134e08f36d0d72b436d0001a94f60634a23374a200005a3b69de00503c18138a3e83e93520900a30a752f07349124708f1021c201fa3d38a0001ad26786e06252f00018a54248172861e0054df59568e52f0ad63e48100009e09f22f65b0ad24668e1aa07422f00022a4df59568e52f5ac74652f0001a41a600c61e0004df5c306459564766d0699514266385ac0000a210f3b654264400565b9894df59568e75688663712452f00054271e9d048152f3bf0050ad6474d2068834102a2f68e5ac2404810004b44d24d200009f2473511021ae59568e35347d3520ec5ac00022a63206b59565c8340051021ae52f0005429d04813bf00564752f4810000ad52f,
0x6e22414d200004d0b6426a1412815c16262f12402e5230b88284a20000a20a610f64498242235529b59548109e0ad2444402460744810002966570d60e10e21241eb4810001aa3f442682629da1a12b4400001652702740e942200018a71e05b99536d4220059bc3b69c836d0000420439de037a464280005c338a06864778942297c0a69820595b542200042242824197a1271ae59563207373702362fa3c1244220004f05928341275951ae4280000b860f0732413540a61ad9835951673554220004f64d20ad1bd63b24338a0003af00536d0680717678291ad1ae12707383436d0001a91b282936d0005777408a42fa00162187165c0682fa0009d04810430372fa1813e83e9274352a1609036d2704264df0e00e942235506629642838a21221b0692fa00008c09109e09f0a73b697d10135565b0020737252584df0624280000a738a3e04915af25882a06934e0d72011e13ee0624220001451631e10d72af38a00071e36d38a789440a440fea1802342836d0004224b44f69ed38a0e0,
0x77d9d036d48103b17f01f0210234a267e4294323374262337c065b0b53370000a310f65b6af7c02cf2e433706209e25733700017f71e01f0234374287c04f61bd4a20000050163b65ff4810001c2834102428000a0700162159665c36d0001899d001f02102338c00518a05b03a03b2bc995a4110f97a96b97c0970b6a437c024238a71e09a2280b824142a4ff2fa35442615c5370e52fa0009ed2ad00c6982fa00073577d5cc2288bf10f09f2310ad2bc72d82e2464df0642bc00071e38a7c02471021c22bc00005a9d003c03d1a171b71f72272600b2bc57757a42818a05b9951a10009d0a2ea1c42818a2d605b0789952bc97a9c89bc6472fa09a32e06953a1886412bc00024535211915c16262f5372fa00010f64473088d0692bc0002faa1c4282bc00100d6213ab3b63bf9681a11a60681272411a100018a05b99557a36d2bc0059bc3b69c82bc0005c364748197a97c0b64a24d29824222962bc29b0d60e134e06960f52315c2702740e02bc0000b30b572715c1622bc2bc0000b9,
0x7121d4a264770a2272d11142290908d9337000a13a2c0240632d34a20002035957e9a1122787c481000789840704a1111422733700000800902b96286c9bd6a09d227631a71f7229fb31a00031a0fd5155165874810443379fb3b15583b0a059a69ba1af2030243d541b86b6b832b08634a12ba0690d26131a0006da8f12fa90d9a60a59ba2036d041b71e6b826148100031a0443374819a69ba1af02420586ba0431a00067e77d79923c0a72330b565b6af1bf82c86ba0048100071e3370221af8c73370001ae1c24037c02143370002fa9a69ba1af2033d541b8b72005969fd8489a16d147c62c6ae3011562fd31a00038c740a0c8979fc71e0081ae7707ab41b2fa00071a72172995d2760009ce9ed00800986c9f91a50009de04097d51b2761a531a1a13372fa72600b8e0042037a2e4814a21a10003ab57757a9de00100533789703718133700005b9de03a03b9953370009d02fa0420430378483374a217f0214812fa0000050163b65fd97097a1064a200017f1819ed03a03ba41481,
0x8a03280007e91ae20802c86b0f300052b8a44810830fc51522a2315405b010b1320860fb16c0a80ad7c576b71e69f0f10f360f62c32842a4f002c76a0f10003f05957a106342a6d943070d77415621e07562c00049f4a59ed13f2cb5370c060f0002d17e95ff0009a6a419ba20320873f74407521d42a5c774a74b5ac0007355ac79948102a4f04a220533748100021521d8754f00005c34814f063322970a2278170a840c42a21d0762464810004815b51ab2054f002c41b4f00003f05957467449516d910f66d5b500071e7377e92037440681ae8341171276315ac00052552b97802a89e4ff3ac74052f04420821e8752150650660633ed53a99a13fa1b0eb1e64501d40ee52f0007c61c21c361811724312e53a00018d5c38a43370835155792272315b070a0877c552f0009a69ba2089d2993a3311496b4ff0005c37353374814f087521e6470599aa33700048180b21d21e4a21ab5be74442aa134f00000630671b40617464a20002032155950631b46b27464810005c371e337481068,
0x2200000587848a49622cb0637f032880f02c21a9399b27e682a5968341178d909047d6492b70ea1e31e71554e70001e41e91552cb0001854e752752b03b9bd02a62c9ba9a67409b24f021e6af0670658753ed53a9a410b33847d06e7fb0f20009620be9a69ba2d30221855273cb03b4ff0be0003ac7409620be006a0c9bd0be00018552752b8a42283cb70b02a03b22a3d99774f00a20a46af5ac5155b00fb1311690874ea59559271e06e77c69f0f20f40be70e76e21e8757740be00049f4a59ed13c2cb0be0c21dc0be00003f24865b59507a2d302474e5ac00071a72172572972a9620062d29ba9a69bd3f040327686e69c8f495721c0581c878968111712e24352f00096203c03d99772552f0235ac3ac7408a40f162c0f371e9ff60f5150fc5b016c1689982c48b90865fe10b2be0f50a82c20f100067e77d60f02a86b4f021e32806560f00020320873f7449b20755ca62c0003f06e197932821521d4f002c0660753ed3d21595375041e53222af0a311065b9510e941832360f000063,
0x17f71e96a22057a18d774875a1321e0f20000f831a2d3a2f10149752f0000674a271e1c27e842849706863c68f31a00001b01c0f102331aa414814ff20320873f74407521d42a5ca74a74b0f10005957e971e3372204ff00010b10f96848100096b97085733700057748131a00018d19202a4f00f12bf2c32089d2993a3311496b0f10000630670f206e71e2200f62c300098199110b9702bf0006206c767068462b0f60001b798a06111496d8570f20005773370f100038151c9629899bb01b01c1a531a7260f11830be00702372518552703b0f262c9ba9a63ac7408a40f371e2209ff4e75155b01691689a410b7ed0a32c42bf2c30f60be00067e32821521d4f002c0660752f70457af85912b4e70000610641b4220000a429a69ba2032082d2059744993a3307596b97021d42a9917478340f200096252f0be0f20060222d39bd9ba9a63ac7403f04033ed4e79972f27ef2200be00077d2201bf79990b32882a3420757e6045214220000071079a11214220045606617232117242090336,
0x7c61c27e83f719e03664400021d5775c38a44f002a0370650f20f200001b01c61c2bf644208044045a2d61c0006440630672c33f064864400033710b66e96864800021521d5bb5c34f002a02c0650660710752163373eda330453d219c4bc1596440005778a461c2d3a2f5a061c0005c373563c02a4f006306764467e72822018465b3281c21020a33d061c40535461c0005c371e73577d1b71c21c306110259324961c47d4053d03546440003f00f23287e902302419e63c00021521d6e17354f002c0660710752163ed67e7283d218740532341895165b82a08f0a33d03540f20000f118802502a4f0a3e58f0f263c6442ce06e06f6410fb98a0f100006764157996a98a06e71e87a18d2d5061a1321e8757746440005ac96896d99224809564100057774063c2d37615a063c0000675ac22a8d910162e18463063c87521ea13068a3993564c3551594626c263c00024382864862e00011311424724899e0b95ac00052f0f22082ce06e06f46a05998a1149930f20000672c35790f22bf06e,
0x64c9939959c8985a3609f0a40af6a057a6e20635940652df26406e6a000021d2f50656e20006700637952156a00000fe5777408a496264c063067644028a3f6a00651c7a243e96de3510da0eb46264c0006e182a3ed58b8163e96cc0de4630eb1df3511130e334f6a000021521d39996206506658b997799a1882a3ed95179502830c5de13f504a3d0da1f164c0000f264c6a020320858f73f0440459939c80759855940f200064c69f028063067a3e68f98198c649065113875a1b6cc0de4620eb272a3818093571e1172646a000064c06306769c02c1800440459c8a3669f000962a3e6490658753eda1b6cc0de4620eb2721e30e969c000a3e649065875337a1b75667009f3533510ec68f0004f002c1800440459c8a3664c0005770f22d3a2f5a00f20000f2028a3e4f00630676490658756180f200021ea282722740da0eb4626490006cca1b0de4620eb2723511133fd34f6180000f206306764402aa3e61871e3282200f20001b71c21c30611023f70363546181974056180003f0,
0x97a97c41b0b622964770e3fd34f74700021521d0754d20000f8740a2f02c10249764009071e4f02476910a33f822762f84a6311143d900052552b5959560f24d299170470b69a4f006369b63d0fb96b10b3d9a336a00a205921e87578249f13a13f64770a29f2a48471da1570e22a80f200019295657a69a70b00002802a95619257a69a7040005c34d206363d8e561c02a02c64304119262f7e98d799548171e96b83462082a9900b96ac6842296477aa4d20000612201b771e63d0008e561c6a082a99063d0b182387521e96e05918c0412e961c00071e1c398a11459312587c78996e0596a000019019262f0411c33f848171e8349952401271c48363ff61c00001c21521d5255bb4f002a02c06564304107107519221699548196b61797a97c4d296e4bc1597143d259a29f4d20000f87400f20634a271e7e962f31a0f200021521d4fe5c34f002a0650711927997469515b56476c72291160f20000f161c0f200c0255b80440456a02ce9511aea2f7619939959c8985a3667084c0fc0f1,
0x21e96b9d2a1396e0680b93540b115635032f0006c961806132f32f00063d3f487521e62e06e3f88d798a1144fc12505996e62e0002dfa1004118c62e0006cca1b3ec0de4620eb2720e91e33f40000f831a5ac63162e87521e46418da13068935a3914015952c32700001b01c52b9560f273f7444d23d932798c99170b69b7700fb96ba3305921e075a320f200032702c5c76430410751ae1af71e8269673270003273f47709686a05be3f841d07521e74732700038c53f6919bb24396e0018759d252512774b3fd8332a374700024375653f96b42a63b41d00062f3f86917473f400006f52569174777096853f96e74e1ac5be3273f407521e74b3fd2a31673270002422435255c311074e3f421207f1ae12741da1204118f6366332a34303fd3f40000595255c39d212718c76d04183397a0b51f63f42a53f400032780b2120592e95b904132700010b11496b7700002423279680b96846b796e64774e83724009c0b722932700071e8401ae9d212774e0001901925c304148196b9959b8127,
0x636de64474e06e96496559277c98c9950441932641175ac00047970e9ed6443ed6cc0e90f01e46440002472481170b919304498e77c000577a163510da0eb0ec1eb74e00021d0f20650f20003f09620f20633ed3d232796496509f5ac98c74770ea3819302c6266445ac00006e8d71172647470001bc2dd075644000410a1b0da1e062600024762011771e1c25ac00057764432700021521d4d20711c072d3cd96496599063797b2630f200052b0f10370f218802502a6344f058f32776174763132f97b98c0fb99e991a1c0410fc62d62606e06fa190f100032f06f5ac96863074e87506821e1ac6209d296e0b911e24932f0002438280b974e0000f810249764009071e24711363184a6310003d962e0fb97b98c99199ea1c0410fc18d62606e06fa197470002dfa1321207f25111762662600032f06e06f3f84fc98a11412587c87521e96e05962e00069170e1173fd96853f12734f87521e96e9d232f00006732762e32f0fba1c04198a06e2d50612df3270005ac96832f63066e87518d,
0x2e02ef7209f89ba06e38596496561a09e0ae2249cb5879b626182e0007fb045812a2b8280002f872072d7fb0007ed6e20456824978127ed000728a2b0582e87ed00020320804419402802c7c058b2055ce9d407627470d5441557aa0004039629ba7a138596496509e7aa01302c3f01163ed3d27ed04581285d0a62627a10005e261a0ae1589c42cb7ed00019404461a1177201b51c00617aa00078471e6e2045a241c62140717a10001bf72d78400071e7201024970903436e200096203c03d0f171b71f7227265ac01b0255b81b973095118803704404506e2150789959939c8112a3682a0fc84c0f1000577a2e5ac0009620f10040053826279bc19e5a15e75ac5b80440456e22037828509959939c8112985a368868565946700f907524f0f10004036e20637840133279c8a366e20007119959c859206e2df47978400032774e6de71100021521d6e24d20657117829936f86e20005ac203208044045a387822749c8a368862720da0eb9d65ac0005a072d58b7820004039ba5ac0f2013,
0x96e110a31041a432ec62e69207f24040c00006306763d61c0fb0fc96ba1c041983059a303d900019019270b04148199597aa439512410b809c22831a0000f8a4219202a4f02c373f3d97442c300006331a2c300017f18318552b01c03b40c4e72bf61b02a4f07962c32bf0005c361b3f0687648a4148104421e33706661b00019e3f04036e17e941471e3376483ed744a331103d23524bc0eb6480002032d279602c41b61b0000f88a44e702a4f07966af63d61b023a227e94e70002d37960243f9796000067a3463d0447c642861b61b0005c368752f2d33f07e971e4e74e70005a072871ea2f7e952f00052f2bf40c02a4f07709930592082c340c00019262f2bf4814ff2032082d20594d299342a40c40c000a4219202a4f06af52f52f00096203803a1915270040053825a15e78337ed84704404519d19402802c81298011685d97a90da367aa4030a73f033c7a16af3ed5f470d15552700020882e9ba38596461a11784700000c82882e04404519419d013980116a3a97aa3b833000208,
0x71b71f72272601b0255ac8e00379df73017f51d00506e8ff07f2bf03a03b5b80440451946f89930be0002bf9ba2032040692c32de0455b80582bf00019d9802de00011247c6f819482a04457661a2c300038596447c6f819404461a2bf0009625270f200c01b0251895b803704404517f0053821940285a183303b4072bf9c8a360f2000577782215a452bf0009622bf0040053829bc68a5a15e72c331a19e0f22080441949c83cd99585d0a60f20004039ba9649650f206309f77c98c2de01319404419311764406e2640f20003f07472dd2de64402c1c207571e7742de00096203b8470440451949c801302c19d90d98081211685da3b0a60a733c9d49286af8d770e31a0000f89622c303b4075a072878219371e0441940132156af1c22c30006e582802c1023f74971940446e27846af4112470a32c300052b2bf03703918918e19101c2c331a02a4f07709683d973f74485641d05921e87533840c0fb96b1101ac6a08402bf00096e98322886341d0001ff21e07524241d06f8401ac53f,
0x1811825c31013f772818024964771ea2f2c358fa160678d91c268d0af74e09f4382721632730de46231a00021521d0712c300038d5c670f9569622bf00c01e0fe2c30040056279bc19672871e7e94352bf0005c3a2f52f1821962e37e971e03718a5956332c37444d242a8316422c30002580616d974606910f66d2c300038d3969569622bf0040053826279bc19602456e72871e7e943d2bf0005c31a41821962e302303718a6472bf73fa2f1021ac7440688342bf0005957e971e4a25b522021d4d25987460696d910f2276c71242bf00002452f1a400071a7217257299f8a4700100b61f3af3b63bf72696812187725b0f200000200e00f96238c3af3b63bf0f10f293b71b71f7226211a44060376233823cc96496d9ba20517e96b9c804410419f0f100005859198017e00071a72172996274d9f703903b1823829648ba9ba0f200017e0f103c03d1a619671b71f7221a43cc96896b12625811918803718296d1050f100071a72172974d9f00f10003999620be51b0010027250f10f2,
0x18118b59597d3cc00e33710c11010f33c34806342a43070d3ee49915441d00006106521d20942a3cc0005c32203383cc1b406270d3371103ed49915440c98199033c33800062b79b40c0000637449519620be1b62164300623371103ed40549950426b6519810ee3523cc00018a18b5954ff110a4110f34806342a43070d3ee49915d3d92753380000f89625ac7408a42bf31a0040056279bc1961017285a071e24978219333858a1b22e10af6b23ed3e731b1631e82bf0005c331a03718818a18b6473cc00c0fea2f02e59540c35041d82a93506168e53515453715931a00006467e7449513d93556d90a766d41d00018b43771e72f2c306321e2d506170e88c22c1633ee1562b440c0003cc73fa2f1027446404548343cc00059540c72871e2c30633cc38a2316323cc0001822e33cc67e40c74693568e15914052c40c0000640690736d966d0a73553d927035008f27131335466f0e540c0003d92703130de16326c4060000d80e926c3d900006871e7892c30632d506163266ca103cc,
0x7444d200a42a0374305b521e16353761c34e4ff10f4ff00057a95669a62e0000d70dc27061c00070d82a0a90b20e00e929661b0000754af70d82a0e099034f5b500043771e72f1ae21e43000c5274ff52f00010f45852700096896a9950419900ac0ad18c7a44ff00052b5957e99563cc71e33870d4a221669b42a82a9909683d910f96b3550b14e70000639510be18a2164303ee49950426b1542700ee3380001811825c302464733820320841d2050599939904e773f00a4a235099197011032c00a0000690741a143054b00a15696b11035099125000a0000730758eb4d242a43059498f7a44e700043771e1ad1ae43000c74452541d9914ea97041d00069141d04404599367098f41d00018b127a411669680a90af2a70f02991564da54041d0007e971e33841d00a43598199197099011033c4a270d0653f05793463380001544725370e02720e14a20004349669c804421e7af43500006306418174495195697d00a00e21621d43006643197b98133710c1103ee49965115416336700a,
0xee1e632e0005c32ba3f603718a18b2d607863362e43196b32e06e95121670d88d1544725377142ba00024032e34e61c09a3524180de1f232e00010c10f2452466d909a4310001811822053f65c39564e743463396696b97043154b95196835370d0951544723510e23f600097b98199199024f4e70005c32ba03718a18b2d65953cc63362e4e72d883196b63e52e0b53523ec3093051592ba00001b01d06306938c0095b47a724535210c3ec34e61c4994e70001811825c34e76334ff4e998198c99197099011009f33c2ba0653f05793462ba00047c54b65170d15496c1565371592ba2ba0004349669709c84e999229361c29d4720d50de2704e900006306495195621d4c406643198133711047c54b65665142d2bd2bb4184ff00018b5953cc33743410f98196a54b4e70009624e70040053826279bc5a100a00a00038c51951a59c95600a38444c00a00052b00a03718a18b02364762e4e752f4df4ff43464095142a21d4af21670d4a24e700034e43061c4725370e56400001ab5c397d,
0x9939c89900a29850ad0af58d4a233c2f912b33800018818a18b5c33cc6332ba8e53384a221642a54064066e3380004067449514303ee49932e1544a200070d4a24060005c33f603718818a18b02e03664722062e52f24a3556442e064870d7444063f60000d80e930c6480008d795121667070d96e15764400024a2e82f835505996e9900af3503540e95b400063ba010a796b52f0001811825c33f664743100c02e1803f00440453ed49961ca464634481593f60005c322069f3373ed49961c43146374493570d1541592e54310005c371e2c34ff0637e91b71c206198a03618b0371813ed49933747d5929689950ad04409f34c12e3e798c2653e700006606721d4ff0001c10be49943198161c1e054b98b1591e393558f21615443100063712b24979ba0112d18004596e43100018818b59502e0361802202ba3378d863705999399079b82a0634f012b3f600057957a96a2ba00038d3965c695696200a71b71f72272600c01e1b92ba0040053826279bc56e5a144c00a0002702713ec418,
0x4ff33838a3f652f03718164768d43106406521e0440459939c85949853380005c33ed43100c1800440452f943100062040c0a340c00018818a18b5c36332ba52f06468e87a96899562079b04118211e52f0004c452f63082a96899052f0007448e59511c86c76d911f12496b0a63553d92704a74182a452f0005c33f603718168d64752f06406521e0440459939c85949853f60005c30be3ed43100c02e1800440452df95170d935a466541e161c46215952f0004f058f93564980b4260da0eb1e043100018818a18b5c302e0366472ba52f3f606468e87a96899562079b04118211e3f600024a5b40324f058f6306709683f60005c371e2c306398a38a43772f21e2dd5793f60370449955929c838a00018a18b2095c374b0616306479689955941663533f60005c338a03768d3f606521e0449955929c838a00085733747d59296d99504409f18000c34c68f08812e2653f600018818b63b57987a96838a0680ad2d506124a38a0005c33e73f633803718118264743100c1800440459952e4,
0x7950135de4484490ea63f00071e2c306347d59298e04419322612e24826598c38a0005c333871b71f72272673000c9511b906e21d4af21638a4ff43102e88d96a96ba1c0a263f0371800594e782a99098333800018a18b9ed2ba63370d15435115953763f0001881939ed0370440459954e79939c89900a22444310005c338a4ec88d96a96b66e2ba18b19603703218018164770d42d15449959a1dd38a00018819359c05903742d18164799354b70d85ca1c1542731dd59a30915938a0005c33383f643118818a18b38a6472ba52f4df63f0326444af21d21e76100c64806f62087a96879b11e33800069170e12774a99564800082a40621699076196811c2471276440005b44a921d3f876169164012796899024409f63f0004062163f843069161b5b400043771e72f1a821e69170e00c52512716396899567052c1662a788034e0cc09f35152f00096297d03763f1812032082ce3f60440454549939c8985a495944e70754310008699511a73f600018818b02e03673f7614d238a0005c3,
0x4410d336d00018138c51951a59c93f2bf2083844039ba38596496561a09f44c0200ae2f800c9c45911117886af2483380000440456852bf00057770f5ac36d31a00105c1812080057fb00c5a04114121a60007258e3962a470f200103703b3bf6293828ba9649ba0f200096203c03d0f200a38c3ab3af3b63bf2bf00b00d72661f6212e331a9680681a624112700a0002bf3829bc338726a2e00c96b96d1041881934752bf00031a96496b96d9ba20810418847533800062265c06872d61e31a000338a2e77d31a2bf0000019622bf00a3380040053826279bc1965a12df71b71f72272600c7309511930440459959939c899067ba460a20a60784314ff70d24497b85c27315937000a00038a2032080440456489939c809f9850ad0af58d2df5946700754e72df0000690732df4e712b79b2df0000680712dd6480004039ba38596496509f64871e2c306359238a99504421e72f38a00063f64406106521e04498e8ff59264800070d9359ed3ed6546e71df1e10e764400006306459c2153ed,
0x7192c12c100040338a4126440653f001321e0441944120002bf2089ba38596461a0ae9cb71e6482e14e700038c51951a59c6e593f38444c0130202e32f286007107544f7e701e1c14750000630644121950452620af4bb41200071e2e12ee0718eb2240880a534638a00093f33836d57658797e96d09e09f41138a20320804404532c42471e0a50a722408a7c020597261486070d1551562744a72721582a633800040338a4129356440610653f001319404459482e00c5258ff21945115b2a738a0000630642625e80440457c06ad41200059c71e2e12ee58b91900c0610738eb3ed6c605844121a45138a0002bf20882e4039ba38596496561a09f0ae9c49cb59171e2e12ee12e07324836d00038c51951a59c6e593f33838457697e96d09e44c36d01302041182c6af44f40338a33800019d59105c2220ae61a41100001e0241119352e35252e80589734516f26f39380760ec5942a838a00071e2e12ee0680710738eb2246c60580a559101e02411132c19640352559470e9736f74512a8,
0x7285a071e7822156af2e103a1c28611931940441a60005c69621a60059bc1963f772871e1c27446af2ee03a7b01a600052b1a603703818b2281a40235cc2bc04109f22f71e7e9a2f1027377442471a60001811829621a403a1a600096203903b1a617038c3b63bf18917f38296496d9ba20317104420872600b00c5ee17e96b10419317000019497a10617100000196218118a0040053825a117071b71f72272600c2ee1712a673006e90719305c0442de2bf58797e99075226199b17000001e38138c51951a93f95f0051953840f104519f02044c2a600017101e4e28ff06e07f90770d85c2a657658797e96d09e75226126209a17100082a2bf11b35548f05817e68509e97017735197265d4191062a600009610319a3533de1770005912059ba38596496509e41117100059c6e593f3384754e73ab57658797e96d99009f38a41220320804404519401332c4240a50a722496f08a2050ae7c085d99b61486012b75270d4251562744a72721582a60e72c117117037f2c6177170000378134,
0x62e2bc96b2a62c12c62de96899082a4af21d42a64063a13c47288422f00052b97d2de3f821d4d21ab4a95b400c6982de0004589ed6406982de0005953cc82a0a863e968a432c60007449512413350ac77d0b89682c100043771e3e71ae5279689950a80ad2a62a600010f96896a99509e0ad2a679b1102463cc4df2bc00043771e72f96221e7377e97441ae00c69218e74b83e2991562a60001811825c302403a2a622f98197b9919709901106864ea4ff2bc4324a24af3463f057922f00018b5c397d3cc57a2ba4a223d26106313c63a47254b0e171400c8840752e44be2bc0002bc22f9c804420821e4af4ff33722f0005c397d22f4322a64342bf18320821e4af4ff4a222f00018b5c32a622f9669702bc2c19902464af21d42a64013c63a4728842bc0009689930956204ff2052080592c10004ee9512402bc0005c372f7b03e72086af41d13c4725378842a600010f1105c397d9683486af79b72f3e720841d13c47253788422f0005779625ac7408a431a0011a618903717f004005196,
0xf100a0f21701a618971b71f72272600b00c8e00371b922f73017f51d95106e21507821617e96597097e9ba82a17104491b1773bf99305896b88d43100a0000040059ed19305705841417797235165d10615b4161770003b600400517e57698109e7524eb09a7bc04404532c40321f17e00082a2bf09e19317e17e00001e38c5c622f0042c122f00038c51d59c0054142bc2c10001811822d25c303a4324ff4e99819919701102a64af3f057934622f00096222f38c3bf18903717f9649933820452089ba18900000196222f18903717f0040053821965a12df03a36d9810f997e58709f2de2c62c122f00020832c04419496912b2de00040357663f9356440610653f001319404475282e00c4bb5258ff21945215b4da64d2740d22c600009e3e359c71e2e12ee06807158b74491900c3b15588eb2245136c60a532c4030613ed44161d45015530a6e72c10005c696222f0040053829bc18b5a12bc22f00038138c51951a59c94538444c2bc0002f76510452a600052b22f03703818a18b023,
0x1a84ae86312c2618150b22523ae5b216a16ba0316a0003f04034929ba38556880d2242143ed2df42614c3388ad11b3dd3b58ac51455736d00006306e7743380009ed13d13e1e92df0000a10a75119ed5562613b81a89ba3856c60634794877fa70d13e1e94832de000a011a62bf1af3f09ba385964115781a2611b2240b72462c600018f6d61a622f79a2bf90e96e79b12222f00012ca012bf0003993f04039ba8dd96479b8e55ab77f2404ae84222f0008da90d24590e0a71a600001b0241af3f04039ba38556880f96410b11571e1778b02248ae8a757858480d8ab86da1f6ae2a918900017171b71f7229ff17e04290e9fa1778ff86021f49011ba400829631710009ff77f8ed90e11509422417e00001b5be5cd1b40631770007408a40f28129ff90e9fc042224099170515a0517100038367e77d9de0a712c2240980991af3f040380d9ba3866003ed42614c80a86d2af1700000248a41af3f080f71e82c9fc9ff22423c328099515a050f200071a7217299fa0f10009ed1a10be97d51b,
0x20822de2d800008c08d6c422617e00085517e0f22c671f7330499ff8ed11522423023c0940f20007408a49fc6bc8120492c600001b18d0490f271f7229ff8ed1153dd32c23023c0940f20007408a42fa9fc0f26bc71e95b23520341b0f20004038c72f023500004a04e38395c18f17e16a71e8120228c72d317e00071a72172976f8ba2761861874039ba95b02221c04e9321899641153429a91221890003997e586e0013d899717108e34211523509935514d15f47118900048e70206d35514614d30217100004b04f0f197517116a99311518971b71f7229fa1778ff8602c604297711634a16a0002d82db33308106332b6c42c600018981222f0429829c05872c6189000084515587a052de0009de17116a71b71f7229fa1778ff86016b04298221f40308121849011b4e347113d1553500fd32b96309416a00018f20d2d86d68dd16b2de11533311249032b6c416b0005be8cc1b549006e9012de0000639ba1b596411216b0009de18981222f0429822c651657b5879c52de36d1af,
0x11676e1f31492b93cc00071e80f23502423500004904e18d1a69ba20320585036d0003859641121152221a60000f22d836d38a8129ff3f73cc71b722a4090d1a604a2922033d52055f941109409994d3de90980d9510813480912540f20001481554714110003f040321f3de94d85c2752928bc29200023423c1153f7000799975a401a608f90e11b1b53dd4902034ae0785f980d0442402390961a600067e73577d3cc04a22423c0980993f71a82032080443d541b95165b0b534a3cc0003f04039623ed4d33f741b2152143283f700021c21f9623282168dc3f70001af2f43f080f3283e70007408a49629759ff2d890e2242bf0980991af6023f040380f80d6003ed3281bf11b35085c65426e3cc00038d9625653905638523938bc13b13d1e71e90d937f71b72227c38a00073577d2af37f00004504904e6061860220348109772fa71b71f722a4020546c3f040306317e3dd1128d909186e06e6620962485ae25436d0001ff2080630673f02ec3de3287e63ed5f413d82a8122756e42fa,
0x9753cc5789c504444880d4260ec27127585c22f0005198b09f523556558780d3909c004a2df97582c0637741f30000450496061861a69ba2036091a60003859649a91151222241a600096236d3338121a671b7227334112108ff86094d1f36d48bc2700d15f48dc21f0812db04a97516b16b00020d3dd40394d95c9ba01b04996411511221f15e3678bc2705f40d11f300022f04a9931151a61a82032053d541b41195170d8bc6d41a60003f04039ba3852241a658779b8e50b72461126c79511f380d6209ab1a60009c09ed1f31121a68ad4110638dc4715f414970d1d10ba1a600018d9ed8dc4715f41491d11f30c41f300079b0b724a6bb6c72bf8b13cc00097522f22f00001b5195653903cc71b71f7224901773dd97504a2033d599311533332b6c43330009623cc1af2030223d541b18f8b704a1ae71e993a331158b05879c08dc94a86d6d43611483cc0003f04039629ba23538556896410b1158b05876d66db18f22404a18d85e9c08dc3cc7448d18ab8f26ae86d2a93cc00025e47c,
0x11396c0a80ac1145db19222671b71f7227606be54b2260009931f3026036117976a3e274a1b88634074a2260001868121f34c157a09b09d9693718ef7a41f30002442456e11a109b58f88622b42613f4624e41f30003ac9de16b0429ad89e9cf1a602502a726a2a1a600097902886a0361868121a65ad71b7267304ae189a4008280c1a60007408a49de9ffa2a189a3fa1827413b13f99a1a60001129ca18900018f64301c16b18916b00018971e2d12d9a2506218900079916a7268eda4011218900008208354816b0007409ff54816a00000800902702b9ed86c95c9bd16a1890f216b1a61f372c3d541b2d32069ea71e22672222f41194d6d48bc9090692700d10ec5f48dc80d08130244803430897714b0f200001b9f549089a22f0002080442261a84110696d48bc70d22600002497504a9938b05879c02260003f04039ba3859641152241f371b71f8c821f04418647c1222261f30009623ed1f381222f23579b3cc0b797529241b2146c721506e1f30005879c50449c023500004a2df
]
private def chunks_g0_1 : List Nat := [
0x7513f700058f2263de0002162c336d00001b38d56572639074070a33302a4f03f736d02376b71e9ff22911464652733300018d8a494897704936d0835792291177a208725d6be8752030672256cb71e3de36d00002c24196236d03c1179ac21e87536d0001869483cc71e9ff2291147a23f70fc8b022079004936d3f700018d8a49779d236d0873de6be2201ab5be07c74a74b3f70001c176e9627448d176d3620af45e3de0001ae1c20633cc00024177d7c396208f49f13f7631481563612866be2400af9ac07536d0001928a494802376b71e9ff22933302c4585400491172419b176c3330000231866b38a496229276a8b057a5952310ad6d974408676d3d345e3330003d53f020329200004874996264766c62d0fc85256538d23558f22f11c46459524712776122f00022f0252920361273f883422f0001c27618a063d29200071b7227306899492350002260361273f883422f0001c21c48a007f22600004b04d04f9de1a69939889d522604289e9951283fe02886a1a600018f64301c,
0x99842500022f33301c0284243f771f7227269ff2d973006e36d0498ed112a400827fc333000740425025a3e45e4753f787a5957a54193f700018d04941916b47500022a9621147a245e00018d9d2a1341906e21a4310001923f7425026a3e4195407a559587a42500018645b94841d9ff22911365b57a2315400a836514815646213f2724250008699513f60641bc42400058a8122c304958f66c87a41d00054816b04908e4693f700018f3333f771b71f7227260252d99ff1927302da6be06e36d0498ed112a400fc64654b3330007403f702502a45ba3e4f058f4197a559541293571e76b8933f700004904a45b27241926f93559515620841900059671e2d1a1321e0717ab4190001c245b76106771e2737074120001923f702602c03645645b52576b71ea3e4f058f2720d49355952d35a01d23f70008a49482923de0830fc2292315400498178120860a86d97444d28727a03f700077d3de2158454d27992293f711282a6f88863de0001ab1c16d99ce02a1164fe45624a49d951128460,
0xf52be3b75563b876d7fa99a22600018622511748e00021521d8454d236d0496be9ff48e4ff2082d34830444a286b6f85fe23409965834912b4830009ed4900844d451557a2345b054b16816c2c48b94a200082a1894900009ed3ed65093549f1e748e00069087596202a0664563ed48300058f7449519623f60648454ff45a3ed1e749f44845e00001b01c38d96256572639074062c4ff45e02a9b24f021e6be0633ed87533699a13f77471e5ff5930492143360008858b08d90903363360003f09629789790233ed7e93d271e15960f99a45e0000487499623e942558f45e71b7227306891b94250007408a496299845e02847502502676197806746443865b6de6e973c0653ed45782a08f35416345e00058b71e4833b848e11355667035151143869e26d43800034f7369ed0613ed4570e10e527248e00047983408f73d2366b76844830006498752034ff06561847500022602502a64987520306769c45e00097897922602c05203686b0f32087c63f022600001b38d9ed565726740852,
0x18818c75e8e50673534565852c000001b01c02351948156572613939085257a9819912ba96a9954300ad2be6fe29211724c2be00018c0be22602c1c24013d271e3ee4f52be00074a20821e5957e971e3ff77422600006307c73f1390003ac9623334253360f571b71f7227260250269ff9781867300440453b89515563b71b942d06e21521d36d6be13980c08f1125fe18923486b65809116e99970d1482940f50009ed13b13f35f16e0000829ff7ad82a1121390007409620f502502a525424a3e6496be8752034ffa1b3ed69c4755156cc5b00fb1681310de1cb0cf37c0f50008a496297822602842416e4830261868160459ff86b7614ff4641894a25155b013216816c2c42c21390f52c07fc0613ed2be3b75563b876d99a0f500065b4906de8602f24a2000525a3e6496be875203a1b4ff6cc75f0de48300021d8a49624f04d22c336d0260496be1861bc86b3b85565111894905155b016816c2be2c216e16e0008a496297945e4832260830fc5155b016816c2c48b90865fe0a848e2c2,
0x2348176b71e3363ff4c129202c4a23360003ff4a202c5c776a0670759ba9640f60fc96a54b4c100000780b1c421e45874b99574a4a20002035250679ba3853d356838829e3ff00021621d9624f04d21ab65a6be8d14fe76d0f697b36133600074413973f4f02c302a0649ba1929648b054b96a57a2be00004874996264762d2be23558f3ff0250267615959ba9646fe4250281133362350001c28d797970e71e3ee9356504250001842260286de37c2ba24735f7610676413ff00037c6fe20576171e35f24798c26437c00018333635f24757a98198c96a26471e4f50a893533945b37c00011712796835f0007610679ba87a9645406658e598c26506e71e70d79485c6cc33600018c22602a2ba41233396896a1142260001c276106706e71e0f62c000018c2c045622654057a3331c276106706e70e3ee2260000361273f88343330003f096229202c20846a89376d46253714a2c000018818c2c057a45699522602c1c276106706e70e3ee22600018818c45b4122728933f8226226000183,
0x27227481270d85c2750ec4c100024898c26506e71e8f24c100021d2c386041241200018618f1c294829271e41276106e59576d46342549f4a51491d14a20002164d204999311254b82a57a96a412000412028a3e4f037c4a24c118d7905952ba64137c00004999311311724798c99126406ea1348e4c10001867610676412ba4314a20001924a203635f4c106e06f2d19ba96411337c0492f037c00070e83457a98c99199522574a4c10001867619ba96411337c049419a134ae4a200066524826598c48100018f3ff48102aa3e45b41979059541289393571e76b4120005259483ff48102c65a1c276a9ba06e56838852c76d48100045645ba3e4192727900670d42734810005258454d236d73f8d19ba56880a3ff00058f7449513f642402a0645959ba2c319296411654b96a6c757a33600001b01c38d39618f5615657263905602be33602a3ff7a518d9ba96463d2ba8b02be000049996993a333d11862089ba38511740998c48e3ff0005259eda1349f76d2a01483d10bc1da3d1000192,
0x2586c7309511b906e6894120f300033637c0250269783ff18604404599399581641211257a7614ff87a29282a3360000487499623e97619ba4ff5689643ff02887a99504421e0653ed45786d38880a14a1dd0e542558b9357f845b3ff00026d26e0de4250003f04253ff00096245e4a237c02848347598198c9912ba89e04448e37c00038339937c4f00f502a9793ff37c0009ed13b13f1e01e51e80d74a20005257499623e937c0286498752039ba4ff56880aa1b0650de6cc45e00037c02a64987520306769c37c00095c37c208761a3803670e3f837c0000673f069c02c42537c00042402802a97945e33600001b01c51996256572639052562c9ba4ff38556896410b2be8ab63d3ed8b098c40276d48e0485930f371e14a1e61498a90f300006306410b7448b04f011697b25e2be0002352be33637c7227260251922d973006e41223500094833637c0250261861924127615959ba3855689644a26fe11211387a96a9958170ac4c149f4a513f4713881dc2ac0d737c0004c16650497a4,
0x4039ba56921f0734dc80a46386d4c100065b67e79a11e4830009759791a645e1ac79990e2bf47500059671e21970e9d445e00040321a71e65b67e79990e3ff11ea264797453ff0003f097512c7c61bf3ff0005b777f9fc2c602c08359671e21a40307a37c6ae8bc4621481da37c00035270e14c8542fb30a1ce0ce37c00058f9de3368110347ef8865fd37c0644031c021471e3360002d20732028f071e90e2bf37c0001859fc2c666071e61597d02c886a0233600001b01c02238d18356572695c9753901a68118521710fa90e70e2352df9d47879ba2ec12e3852252df00077f8e28f18fd90e1560aa86333e3f071e70d2df0000820843ac9ed8f17f02350009ed2df0ba13d13e1d31a600006307c2d217100071a7217257298e39ed0060072d29ba9bd40395b18301b0265dc2760f11b147e21c6069320f571f1713859646d29a91220ae2250f50007e586e8d01711121710000f53859649a912278f3430ae0f50007e57e686e7020f50009ed03c03d9977251a60f52350f333671b722726,
0x96411277f8dd5878e42614830001833364830429824e24e44ee1ac0344e914c1482fd6ae2703360003df9ba4da0283855689641136205782240ac6140651c04ae96c1a670d14870e80a8544ee00059671e9ed45e21a6ae13b13e4031e42fb1484e400058f8110345fd12c4e24e31c00644e94e200071e8129bb9de03d12e95b6f907a4034e04e20004834e22d24e41ac0344e914814c2fd6ae2704830009d686d1cd1ce57f0ce4e90001a84ae4e346247186d1cb1ce0ce4e700059671e81202c2022074e48eb6696d04e400096d96e9a19ed0980994e470e13e7765308af4e40001603fd8542a24e40004039ba38556884396471e4da0281136205782240ac61406596c1a670d14880a86d4624e20003f040395c1a670d1488ee86d4634da00058f81103488647520271e4e346286d8ea1cb1ce0ce48300004d0644031c071e8434750001833ac7269de74033637c7ef3ff47502848345e6ae8bc4621481da33600071b7227308e00422d24ae4031ba86021f4d300095c975170170000064381,
0x86d4e200070d6ae8bc1da4c10001b51c006147500018559671e81202c21a40397704237c99311783457890e77f86337c00074037c37c00004958f8110348869770422db475a0271e4e914c9d733600001b01c02238d183565726390811171083993a333368329ba3f08a73855688b00fa2240ae8ab85436208300010b71e21a4031af1179db3360007400831ac9ff3f023574508300051971e21921a56507a4035ca97704277f0837c36ae7728bc1da15627a08300070f2df4d33360268124e20424c11709824f51af60b0344ae5fd2bf4d41700003ac7409de9ff2c604290e7ef1700285fd4908601c74d517000058f4c14e71a81af0340694dc4e94c10000643814039ba56821f0734dc80a46386d4e70003ac58f9de9ff4d37408a490e2c60422247ef4c11af0345fd2bf4c10002c64e24f51af0344e779f9a186390e90a8601c47f84e20004039ba3859641124e44da1136205782240ac61406596c1a641170d4f50002223390aa4e400058f4832d279a0340734dc4e94e20000649ba90a,
0x46247186d1cb1ce0ce2df00001b01c38d1835657260480493905631850060070222d39ba95c3f04038a31711702df71e95b86421a3363859648b00fa8eb2241700000630753ac7409623367f041e38a13d4a13360008558a45b77978d93360008aa0f60fa235385568964a332240ae3628ab8542df00004a2df17000004b04d04f1850060071709970834d33360268124835cc1af0349770422c69934e914c5c75b479b0fa90e79f8630830004039ba5cc99311258d4115f90429775ce0659c058782a5cc0009de5e84ae47970d90a77f13d47114c3688e45f90002db06182a5872615ab2625e80007409ff2359d32ed3f018982a5cc0003859641124e458d00058f4831a81af0340699d74e914c4830000260644039de37c0429770282173ed87d9754111895f413d3505873492359931164830004837409fc37c00018333637c58d1ac0344e914c1482fd6ae27033600012277f8e45c70005788f15b70004112702796ae5b40004e202c5ce0654114c158d0004754ae4794c11488ee462,
0x1ef3ff0009ed4da4ee3ac7403ff16a7ef3ff00071e81202c21a4034e914814b1e41ef5855f900058f5c781103448371e4755cc0002032d20735c7000403a2548300018596204804c03a18302502687f58f38a9bd7619ba0673365c748338596411222297b6200aa3360001fd3837408a49ff48314a9ba5f914993549f4a59dd1d146466c13b2b51136de8202b86025cc1dd0b53883862220b123f4830001fc38397948302814a4647f89ba5405f906e9a25f900031b9625cc1453ed06521e5f90001e82b00e55cc00058b71e48314a88c31b4d338596411296a2220ac5c70001fb66c7404a114521e3ed0654d30001e80e50ef2880e92b11122b34a100008072273006e1b938a0007610679ba38a33648314a14d14928e06e47999d97b98c4a138596411222233600014914a1fd74093549f4a51d187a66c60613b2b56de4a10004712df02849f5ce0658d746386d1cb0ce26b48300071e3361c22df0283360009799bb02887a2df3367f896866c0458596de33934008f38a00071e85088f336,
0x49023515e0001fc4f52df14b3ac7402c615e95c7ef62067e11e1c70656021a018982a15e0001a64f57409359ff61c0d60da2702740c61d31d40d315e8012b015e00006306438337c4e20280348f487d95c9751891a60448c80736fa9642356c04e20003837959ed2df14b50437c3203ed1e90e44258bc1a695c3ff38596478f1130ac96c4e20007408a49ff2b73ff0001837260493ff9784a31f05f94e24e91482fd6ae27026f0da1f00007409fc5cc0003df9779ba4754e25cc06e4794c11488ee46286d4e200002802c4112924c15f900021480b5cc3859646142240fa6201133f08d14624c186d8ee5cc0007408a49629ff3449fc23504422440c7e64d809882a0616059357015cc00058f4240342f44a300059671e81202c95b7449775cc2032080714e91480445f99937408a48ec8ed85508e62479e4a316679d8bc1f01f00006146695b75f900040347961f4832143810717939f64ee59a1da8bc70e4501ef0d35cc0001e41e54500c24ee00004a5cc5f93ff2d30344e914814b1e4585,
0x78f81f0aa36c14946386d80a1d30002052162df14914d9357728bc28e06e4e238547996411278f0f60fa0aa0ae36c81f79f0452254da00000b39958d9979ff2c60456062ec6de23565b36600058a58b71e9622036e61d33664712df15f5ce13d8606cc1d300014914d88177227336600000121904551c4679ba2c68d60fa38522233e7db1d300004a04e81215e1d371b7227308e02d24034ae1ba2f786018921f8cb36695c6ed24558726115e0009ed4111a68dc27047114b3ec1e93660001d31a81af2032d25c70344ae2df07514814b41b50437c8bc1a628a0da4e24da81536658736511e2451d300034696c11e4da0004039ba1d34da4f50282df14837c7728bc4e21d30009ed2c63ff13b4e200026f2700da37c0000630641d302887d95c9754111891a63505872622359641161d30007959ed37c2df14814b5043203ed28a1e93080da3b15580e43b04258bc3ff9641125c11d30002054039ba15e71b7227307334ae2f71891ba8602186ee18704415e0004e24f515e0289ff3f095c975,
0x9bd1f002615e9974a31d38122c671b7228e07306a72164111ba86043370d0830002fa1af2032052082d20344119775b42df41b0446de2c60da9931123652c60004039629ba2fa9933661123854113e74da5ce06570d82a0fa13d4712240aa1493652fa0009ed2df14937c36511313d5f41d10ba4da0008a49ff2fa2152f423523c6206de2bf2f741b2fa0001fe3e73859641124e25ce8f406570d13d47182a5879c00444da3e70001fe2df37c6ae8bc13d4da2ac0aa13b3650d91e94e200000b6ae5e84ae8bc4792ac82a90a77f59e3658e40da3684da0009ff2c62fa2f423503465b9770446de2ec3e70001fd2163830f22fa38596458d11278f8560aa0ae6147a90650fa9c022526406e04479f81f8f213d47114936585c36c3660009ff2c623565b67e2fa9770280343e72fa00004460211e2fa2fa0000499083841d371b71f7308e00452d26068104039ba06e6d23669649a91220ae7921d300008409133c11262b3660001d32054039ba3664da5ce8f40456b086079f2c6385568964112,
0xa3e11371327427042696c8158864913391560f3000a2aa374a265a274a3815e00071e0f30282d1a2a595a250f300018fa2a02a02c8120f300001b01c5195657263900f20f315e1701b43b11d373f790049a200242032081a40759935ca74b59474a98f0f20005259622204ff0f657797b98c98199110b48e76d1d302a5792ba1f0a1049f2a03d118f3ed1e51481d300018d1980441f00005191d302356557a39096a98e0440ad18f3d32a959a3d24011d30009623ca4045a10245583ed51353761c2af1d30007441391ab2164f002a0492be9935778a49ff8ed63c17000071e9562c32d15ff1390230245934ff3cc0490f519e6cb071a3340899625d15e0005774280f500004b04f38c3d458493b9de02302418fa20a2302a198a1e3b10610625585132f51392ea71e1c1a22993a338b097ba213d00f300004804d52589d9ed6471395937c357798c98199110b0f271e4530672e563d93514929e26b0cd0f20007e83cc1172510f200038151c97d9bb9ed3991a50f20f30f5083170336006007,
0x1a496a96c45b3512ba1f02081d30be00045b4ff35108993571e2640b92651d300004811457924796d0982480672087611f035f1a400016a45b1a43511f098c26416b1ae35f16a00020821e45b0832723516298754ff52598c991a1b2732650d45ae0de1df0cf29e1a400096c16a1f016b1ae35f24726498c16a0004ff87a96899504448116b00020821b5258754ff065a1b7008576cc3ec0de22347d1df0cf29e16a0001b71c20be02c5a016a95e0363f85ff70ea382260be00021e59785a8753f416a00004b04d04f0f300c02518681216a71b7225ac38a9931121b99d516b11396c54b6be7a67600422f199509b24557a0f30003d458498e1281ba07f84c6f816b0009de16b0285db16a9931701121139889d57f896c0ac2441a404299557a5a127027416346214816a0001921f31a400058f8869de4269dd13f4624b31700000fe16a15e16a00018f19b5849de9cf18915e9939829959881285a12702744263d533d15616b0007287408a49ff323a1815e0007260f315e18f64316b5db993,
0x7b49882231f33ed22698c2656520b961d1fb0002487a70b961d22600022b65288e26598c1f30001c23f08d732771e7740f641b97b98179411649d0f60007260be1d3028a3e4f04242261f32082d179006ea130be00006793545b2fa21e6491f306e3f768e43187a9958f21f300006545b80b1f306e7742fa00071e2d10671f345b2722730d40e91e516318621e6e24ee0716cb1846de35198c34335f22600021921a04904518420e6de33e98c45c8291f30001d31f32262082d173f7904d276102c06ea3ea131d30009622204ff31302a02c65a2fa8d776d52c59a45618f2e5226226000a3e69c18f93545b3130002169624f065a22618f8d146313f2c62fa0004639351592c60004054a270d9351482744630eb22600058f7449519623f642402c06421665a4ff48731313f32e1f300071e2c32d158f5ff4ff3cc02c2eaa3e69c8934191d300004874996218458f6470be4534ff72893516a0286de62045b9811a40be00033996c0a81a40000672e522065046016a00071e0be0286de74e16a,
0x41219204484c1fb0009624ff3f436632311211362097b9913f704940113f5a146287a96a9950448176fe1483652ac3690cd36600093533645b47906e21a40100033996245b36593585c5a187a36c98e0446653f700096832319e87a3230003f704564c3f400021d36606536600018658a58b71e8128160491921ae3f722611316b3e700029222b1c271e3e72037617a5a2f04941b9934121920446f82f522b0009624ff3668d73272c00f64a576d9dd5a146357a96a99504481718f1493182a71663e700021696233613f5cf5de59a36600070d93515685c2742750ec33600000b02551b58f7443f64247492c34ff36d0496f89939ff64c6f122b00004874996258f6477614ff0f60281fb93545b7f832318719e22b4649681fb0006de72d62098132300058b71e1fb22b2261132fa0af16b1923131fb00004485d0b996931300024726498c2fa00022f04564c22b00018721e0656de7116cc22611285c1fb45b2723513ee98c2656522b21fb00096d9812439922260001fb34096c70085796d,
0x18d04996e9711172fa0ab2be000577a2f10269122b00052559596263d22a99522b2be049a338d132399129e14013a93522a0008348b00b996e32300018d59372596210f3d352557a62085209513a29e2be00071e9569629bb0371c21c359202c59304986407121e4088346353d122b00057763d0f571e74522a00038c51974495613921521d56573f4f02c336d02a0492be19297f4093cf84822a87372e0b996e1fb00004896218d18e22f64785262e16b00004b04d18f0f20009ed0be18504804c04d03a18300c01b02589d17138a7610670f216b1fb32311211362097b9912220be0000fe20557772d18202582a0654b21fb00058b71e1fb18719e87a22b22611316b16b00057758b66c71e7408a496243813c31b4d322b0006de0f32262fa1120ae2229919922481fb0000fe1015777020f300001b3f03272c097b9819911122220f20009ed03c03d0f20f30be00c0251fb71b71f5ac73038a89d21595136d0491860789934123ca0446f82f50be0001fb18622b0284243e73661ae761a2f,
0xf506806b59616726e0f500004874996218d18e58f22f6341fb0283693cf71e3d159576135f2470fc97f9950411a422f00087a93545b9681a43d10002fa3331ae35f3cf00011311c96836900059587a96811348133300018c18e62e0419953331c276106771e93516a1fb00004b04d04f5da0f20285db1fb00c02519281217071b7225ac2d976007f3668dd81596a96c11c17000057a97f54b96a3660000259dea1d73e1703230fc97f98c1121135487f89d59a586368e3682614ae14846213f42679417000032311211324432300096896e11c0b924732300011e95646f2be000726a3ea1d274a1b875886760a291634621fb22a27015661c5378931a850296e9721131fb00059671e1aea1318d89374a35f99583457a22a000061062a253ee71e1e861c1fb00001b01c38d3965615657260f239056016b19118f0411fb22a22b99553f2be71e5be32318d049a3398f96e0af40999124c16b0000fc10f7259ed5275257c324113a13f2fd5373010d77150e93560952440a92a33230001c2527,
0x9720f500018d19204957996a23406f93545b4ae23400053f70e23485411323a45b7072a523400006793545b68e71370d22a98c3f406e70e33880b3d921e2750cd52c16322a00062000a36918da210494ae22a00071e2d91d376132f98c99125135f18d04959670e22a1d300032f19235f36924732f0000610629620371d398c3f404199587a18d0495966cb07121ea131d300021921a33e3699d23f40006181d307121e1d30000f87402c69ff65b1132292c600071e6e22d91d37616312c6000055061062829618068071a136491f06305401d300018f5250410f51d39953d32c673f4d276102c45b27270793506f3fd53f2a55dd11753d0f50002204ff9351492c62c60006349ed3e700058f9513f64240642166437040410499953cfa3696e2410b93d30005777287409489ff1d31ac2295956342203cf93515914052c1d300095142411624609e2403cf00071e8459482d958f6343cc02c45b2723fd3cf0f522a04918d1fb0f500022a21e07107a21422a0000622730d40e91e33cf0006e2,
0x2586519171b71f7225ac8e073038a3b85563b789d21595136d04907836682a11281596e4909925241d370d1482940c615623e8732a029e3530ce0be00049f4a59ed13f2a05375041d30001d319122902842422f2343692c61ae76121d4d236d04932307f3661910000125956fe96262087a96897b98c9919950411123664d233e7f806e79433813a13f4621482ac2c60000fe577a2f6fe82a23400071e81241d0491ae33322f00018f94822a0412291c21c407f22f70b99585682a1122347614d236d04996e9924d83f36733535854482290000666e162066e2340492168d78340b268424207545a93513f46314d37023400096e84811b4d84b031893549f3191e70d42340005777403de22f0003f63d30645777409ff2293cf22900071e2c33cc22a00004874958f7615956fe1d387a54066c92b97f33371e9950417f81d30001901c21c48d796232704171e70b6628348366a964770e61b1d300072622f1913e70f50284f04242c61d322a76132f98c2343690fc97f9950415e58631a4049,
0x8609d485e96c11319a2c60003df21a3272c602c1994754ae70e7749d48412c60000610658ff32700070d85c6cc80d8410283361992c600022900c189812a2b9802c65ad71b38a1ba8602f66f8229000a2b9809821072c680132325012c1c786070d1481551df1ea1434266781565e22f62c600040321a2cb0610658ff32300070d9ed1481553ed1df2cb00022f2503298630a712c1c78602c606c07c24f0ae24c2c60002c63e32621168869d92c60002463500ad0af80e2c60000630644034929ba3874e721f6210733ed4dc5de86d8ab0a60a726122f00003e7260f5a2b9809821071911d301319911322948012ca2670e8a79d43409d60ef43e4262cb1432290003df4754ae47970e70d1481553ee1df2290002e51d34800a712ca2670e9d42ec11724c1d30003df3f09ed70d1553ed5f41d300017006316b0284751910004800a712c6f4a2632b0ae24c1700000630643dd3df9ed9fe0733ed3d25de3f516b00071e81202c2ee19945e4832020730f50009ed0be03703803916b1700f500c,
0x1918013231910000630642f51169695876bb1910009cf9de03c27027442615e0c69829931129959920b919132915632d15e0000fe5777281c715e0765e288682a15e0009ba1919939951123855688679888ab14833d0654792f14ae1910000fe5777281c715e0655e279582a19100003e3997260402c619da2b9829931071913362bf32f4ae3dc9950b98340400004800a712ca2698f0af24c3360002bf0633231980282e532f0001bf4751162bf5879692bf0009eda372c603c4265e24915af1c12c600003e59671e81204002c0834832022070712c619d88640883457799398f594040000a37a382742c60009de03d5992292c600c812189a2b98098832f5ad71b38a1ba86054b34a96c0aa229000a2b98098210798832f80133325012c1c786024658770d2624ae48719a7b411396c22485e32f00040321a32733619c7b411322496c85e33300022f2500a712c1c78602463e326206c07c24f0ae24c32f00003e7260f5a2b9809821071912c64800a712ca2670e24c4080a90ae2243291c7,
0x15e00006306747921407121ea102c60000450494882072ef6e215e4039ba03c2ee38556874496421911734386f2298ab1d300004a04e9620f503d599a2b9801d32080442059821079d432c12ca2617070e0f50003df9629ba2c638521a93532770d3ed1d30445e24754ae1c17740754913234aa4e41d300021f9821d332f02c5ce85c0756cc1d30001c02e96264914ae70e15632f0004921d332302843f1d30000638834750135e204416b2c600004a04e71e96203d81202c0f50442084830f500014914d2732290002c315e15e00004804c96203a87f15e45340306393519121e1f05ce1910000651fd3ed4570eb4260751c102802c0f619100071e96215e1f020821e0630670710653ed6266cc2724ee0e915e00002802c58b1c220306315e00004204304b04d22904000c81215e5ad71b5ac38a9931ba8602f56f804000003e39915e19da2b98299318910732f1913dc9884d51c78602c615e0002500a712c1c78602c60af11624c4ae2f532f0002469695872c60002f52f607c2bf000403,
0x26f27070d37c8600eb5ce9d635f0001481551562722741ea02c0eb9d63360009821073362c60003813993df9089ba3855682c693535f3dc40c1fe8ab1491fe0009ed35f03c1498ab5115563b84792cb3ed2e71e00eb4266c661407535f0003232e51d30281f035f0000630647448839622c621647501321f3ed5f48dc2c600096203c40472899332f203208044a3827434027270e3b85565110da0eb0ec9d63cd2a132f00006907307498f1161c13400003df9629ba3855682c69351fe1496503ed4793ba8ab51255532f0001fe21a32f32770d3ed1488ab97498b0441e054b0eb4264911fe0002e51a411332f0000647449511c11166c749d97b2c600004504941a4882052167283df9ba0633855689649351d32298ab5115563b84794bb3ed0ae6506c62c30002e54a41131d300071e9561d359681215e2ee19d7442c39934088345872c620320804407159496915e0004039ba2143859640711178346142244d108809f25d2c60004976822c300002c96203c2c315e2c6202207a3870e886,
0x3272ef0441135946205879692c30001853bf70d82a90838185c2756cc3dc2cb2224e415b8eb2182cb00096203c3230653f03271132ef5943132fa2fa00070d82a9ed3ed85c97b6506cc1910eb9882742631632f30753230000630647442157956f82c30007289628284041fe0007208120450f600004896203a4077490f34534039ba7280633859641129350f66de62098c1fe0613277fc81f2650f30001fd82a0f63ed7f897b2226501fe00058a58b71e9622030639ba1c20f36de2261123855682fa2230af47d31321e0653ed4577584102728ab4250e50f300004a04c04e96203d59981282818998015e20320804498210732c0a712c1c786067832b0ae2f624c4ae6f815e0004039ba38556815e58d32333315e0000630649623ed19175838856b8d21341fe04419a2f811397215e15e00021f9820733f54481138d365442529e8670a72611fe0001e01e861c19100012c4d526158715e0007269565251910f515e2c332fa2b9931fe20320804420534035f1563363dc6703133540f5000,
0x1c206763247611e4811660000f500c1ae3cc01f06315e1660f50001834cf52513915e6470f516603643772f21e59470e76d45753714a0d30d430a9135ae2a80f50001c258a88c47648111e16600096896d88c06787b1ae15e00002338d71e43756572f93420870e8520fc9819919951634ea59453714a1662a10f500010157759f5a01ae0630677020f300000200e00f9ed38c3ab3af3b63bf50856539085258171b71f7222541000f362304d04f0be00b6a613b96d96e3029943040990d57760d50009ed0370396a40f300018118204d0be0003999ed0010027250be3829bc00400568a5a18830400f500c0f371b71f7225ac73038a9535901ba07f15e9512160499931126f84e182a2f50444eb7bc04000004a04e9ed03d59998018947c6f82f604419a1132398ad5872452460b715e00015e0f30f61fe2c32032080452059932cb35f1481564872743b84a75563b72720eb0ec9d61162a10f30000690730748860284872702715854184482cb0004039ba3859641122c39352fa2cb0653f0,
0x2e2ba62009f6402fa00018316a1fe2cb00003287a4763d111e1fe00096896d98162009518900001f02351993496206e5650f513c63a4720e10e53181630007c300a2ba0833f077441b3660f500071e0f30f515e18916300c13903643772f21e04499559485d5ae4580f30001ae3cc01f03206306788c47611e16312c24826598c1630009621fe00c1831392263e918920845470ea381890000679621890321b77e863d3b15583ed5134572c32cba382722740eb18900003203321e3bf0711c289f03696a5927ca1e30ea1e42cb0003d24410ea2c30000247b043772f93420859404498e85d53f2260001ae9623cc0630675c668d16318902e41458b4b43ed4576cc6d55d41e21e90e31fe0001bd43762821e7e781814545716316300004c183962a3e1f021e0714af3ed457a1b0eb2724503fd1e218900099304520821e06707122615e00018b0f30f52ba18900c1ae06315e1660f500018396213915e64785216603656538d43772f21e83412747676d52f06753714a34e47d1890001ae,
0x27330514615b00025e47c51354165632e09a44b5587bc3b12a642d2bb2bd41815900018b2d62dc9ed0786478523660f50009620f320572806306718915b0f500c18364793515916a0322cb3233ed4af6490f30000201fd5191b42e55652201491593903b13ed55816651397b9911632af1590001fd0f52c049f4a531803213b13c3e91834571e10e10e531b06e16697b9912fa41402e3f92220a840011e2a40f50001fd93597d2c03233ed06521e14527470e8d70320da0eb4622c00004570e10ea1e232300067073d83406521e31316600002051993406e56531893570e8529911630f516606521e3f059457931325d0f50004329ed3180003ee44670d0c66e71e20cc29e16600009e11022316300018b1fd16300c8931832d70616479352cb02015b15b00018c3f81498fe57a26b99515b15b0001fd1632c013c63a6472fa62079b16606e11e73d0654998840bc1d816300057a97b99196a0a82222fa0009352cb2c087a1fe47696a0a811e6204ce2c00008d72fa3f02c077441b3662c0,
0xbe0001590be1660f54df76100c03618e1fb03216a06f87a9681fe0be00070e3fd47214a66a21e4a980b42666f26b16a00006716a22a0f557a97f9950414761a411e0f500093562e1fb00c8d770e83461b68e04114999566e34e22a0002e32e800c16a0f52ba2f26fe07536616a0008d762e9033f068e02e04199566e64016a00051b7287400be4dfa225350610be00058f51916656557785215900071e71f1590be16658f0f303216a4541a969900c03607118e21e70e3fd47266a14a0f30009ed64769800c18e1890000670f557a97f47611e48116a00001f51956562e85216600066c0be06c8a50be0002e30680712f20be2ba85256551958f0f30f51ae00c03618e52f15900006763054099504168e8e50f50001fb22a00c0f300057766c7c356551948b22b06788c0be0001819ed0be04804c04d03a89d0800f33ab50856539085264718300c58108000008008147a71f7227265ac38a0200242055190631b956506e0f531885297b9819914c71631590782e404515b7bc69e303803080,
0x4800a712c24c12e1c786070d43e1484260e026b66f16a0009ba15901e0243879735258a78ab1fb00006307c4800a732b0ae24c1a400071e2ee07c45e00c01e81218e0000d516b4e411b1990132e517000006307c9ea16b00003e0f316682c4e30f515948012c1be1c686070d1551df14327443e32d15616a0000f516a4800a712c90224c32b0ae0f50009ba22f09e11b3875258ab16a00071e2e12ee0711c602407381245e00c1660000d582c0f34e411b78815912c4800f300040321a6443271590000f50f300c19917001316b0f30000693b844d12c4264dc5564804a75119ba38729e3880f50001bb8468604264dc26c26b66f0e60f300059671e2e12ee0714aa8eb2220d5000577a070be00000200f3af3b63bf50850a56556798010038b39058171b2540bd0009ed0d50be00100b3ab3af3b63bf50856572639085258165c24109903703996818b12709900096d9949ed04e13e96e0980997768af0bd0c10df1da0990007259ed08003703803918a42e04804d89d1890f30be5ac38a166,
0x21f98210711b4034e199b2501660000725f26ab4032732751443090ea4490f30000f30d51701664ae18e16a70e1a42081454209d401e0e51910d50009ba15901e3879735258ab14837c1a40000631a420898204416a00016682c16a15920320832c04498212c1c678800c86070d14807515632b0aa0ac96c1ea1551660001073859829ba04420817000016a20320832c0440690730749820a747c24c16a00006440359c9ba3873ed1917580f514b0ef8ab5115563b826c16a0001e21e90e30f50000d52054039ba3855680f516b15901e0242e80d50001fd82c1590643ed5de7580f516a2230a712c1be7958618ab5044990f500009e11b4418ab14b16a0003bf97297d98204409f0aa0ab0024008ab61c26a90249911e0f500051d71e0d51073859820449ba2070d500003e04298210716a0f39880f54ae18e1a470e1fb4800a712c24c9841c786070d14843e4260e026b66f0f30001664e382c0f51fb48012c1c678811b8602462623e30f50000f31700f300003e16a4ae17018e1a470e1fb,
0x59498f17000040359c71e1fb0681b20613ed4573234500f51fe00047959c3ed4573234500f51fb00006306c20320832c04488612b98f18e00051993422616306c07c56585297b24b17000004548820821e0630674f19348583ed4573234500f516a00018b0053bf96896d1051260005779ed31a00400518b5a185256551912616a17072872e9ff19604b04f1950be03c9cf2744ae6552704260e01ed5a31910d31455af68423a0a72410af3530be0000f86e20f600c0451020be354a381700002e257759c7408a44147821961c678800c04204304b0fe8600be2f59cf01319aa3d16a00004804d51b9ed03a40789d1013da78220340306370212600000200e00f3af3b63bf50856539058171b72225410096899304f1961260d500004a04c04e9ed03d18a1950150160bd7255a10be9800d571b71f72272600c01e73038a3b85565111b39071ba86047c70d85c16604204419a0f314816a1079721030bd00016a32b0aa97211b6524e116a0004039ba2732753871448ab3090cd2aa0c916a000,
0x70d97b99b80e18b00040318e0631591a401e1980132e518e0002e249282c15906406907321f54b03c65696c18e0009649931f00439ba20316a00071e9ed2e10680711f03bf00441418e1964aa16a1fb1950240f600c1fd20704498f5948864960f60000630674799ed70e3ed4410ef4501e06e71fd00004560996206321e61403c1fb1fb00021d4cf03c2ee0738eb59470e1fb1955bb1bb00c1fd20704485d16a16a0004034799ba9ed3852223ed9f64410ef1e51fd0000496092229ba3851fb0009649936099ba1f000004204304b2e13819de19593b99301598216a17098f59498807303c2ee18e00006306721a1700001c62f19ed02412c03c1bb5f012e96924958716a00004804d9ed03a19689d15e4539ba3855689643bf00406306741493516306521e3f05c63231fb3b85565111452744a70da8ab15e0001fd20570d6443ed1636e793406e70e8ab0c616300071e96215e3bf00441416a1703855769929ba20320885256551985d58b00c1061f015e00017018e1fe20320846a044071,
0x2a00e715596a0951e13510d335310641604900032c12c1490442250b71560c646e15529496a08908900029e2a02a10ce1560002f597112b1490004039ba2732753855680cd8ab0c62aa0f600004504918159c2052169ba38a02038551956529247c8522bc03c22598c04900004204304b59c19501e1b18ff98238a07f90711b82a16603c9884eb04b00004d3bf59c66695697d1b138408051951a5c644c0800009ed0be12616a3bf00400515e5a10f618b19616319502418e1492032080442051fb12c85d1a41f059486070d64415606f70e0be00032c79b5761fb00004512c85d99ba4a2f50740767311f000006988698fa4a4801061a40004039ba38556863f1599356444793b85561495118ab1490004a77582741910c418e00004504997d00e2052164039ba3855680639a99351633f002011e4a42294793273b82ef55651100c5258ab16300004204304b19598210718e2c600c4800a711b12c3291c786018b2e24ae98f0af24c18b00004604925067818b19624f47c54b24c8db069042,
0x26434211d0f600023811d2660987cf7b60f600022360108e08f11d2640d50000400540568400be0000429b91865bc7b209934260108e8762380bd00002709211d04026443908e1439cd6798840c829a0ef1cf09900004304518171a1867e601901a4372128a64ba5f66a53d88762380924ef0801ec8849cd6a80d11d50890000c70ee1d508000000800901b01c02b9ed9f186c9bd2d16b905e05f1869140512107a30459b321c7f71847b21c66a51c241c2182ea3d567a14f8cf15a44498799b27e14529c04b0007249ce0490009f800a08351b04009951d9bc04900100b3ab3af3b63bf50856539085204b0d572665c96d96899304f61f10504000000d04a04c04e9ed03d13e04b72624165c96496d96e9ba8ba62158371e0b90987762068af13d53001301491004b00000f58171b71f7226218ba9ba25496410004b0009ed0bd0d57250be71b71f72272600c5ac1261b916a3bf0040055a108004b19604919501e73038a3b85565112e290707847c54b21670d85c1480f60895762940c60e0,
0x21e05033c14800018114815e9128748a69b416309261416618401e9760191c20d58760f61480009b91861c209916600033b34208e1630006a504010005615e0000430451811867e610001a2198744e108d6527bc7cf1483e415548444b31d3d715814800010d11d23315500048465716144b31d14900097d9cd8848a633b5f381b14800006d6a504021205410000018171f0891c60170180209b31864379b98a62124ba9b42130642ea5f63e244b75a0801003859c48c00890007e686e29810000018108938596510021c9120be6a58a69c49b461410518410c2230a758e9710890009b91861c210d12614898799b1051050002594b585d1117d444b14800031d31f1601260002642660400a04390b61437d47b67d811127b44b10500004304518601a8c04379c405821210000018186e08910021c9120be6a58a64aa5946142380890000451811867e601a4372128a64ba6a559461423810000018108921c9120be6a58a69b40bd18401e9760191c20d58760f608d0929f423f0890000f608e,
0x8e0970987b67cf1a40000451815b37121f01fb4ba0532ea14947765181c0781bd0704e108d6527b43357d71490001a43427ea08e6527bc2630781bd14907010d3351490001fb1fd0701bd0785bf0586511fb0005bd7df08d6527bc7cf1fd33534208e09f7d97bd44b27b1fd0000aa7bd7ec44b27b28529b0d91fd0001fb0703e41bd0785bf0581fd7ea7bc34a1fb00009211d8c023e87609826508e1491fd0001ba20a5bd9769897df89108d6527bc7cf7be7b51557d827c81b4b81fb00006d07e1811ba6a592d4ba5b30537b31c04c51a47ea7bc9551f000009211d8c023e9cc08e0970981491a40000420431818c49b908d1866a59127c205116318b29c15e1430aa7d829a0eb27c19600016004015330e18b0006120401660000404391437d827b27c67927f2820e715e00014838596515e1c69b31869b916a14800018115e87416616a9b30519e01c210d81318410c9c322315e0001864bb8c094b10916a00003e0431819b91869120511056148b816600018186e1481c69b31867e69b9
]
private def chunks_g0_2 : List Nat := [
0x71f7b214814986e0bd0d58760f609233534286f0bd0009659851087c11490004aa5946142381480001810891481491c60180209b31869b916a86e1969119b40530890001811962ea0533e244b1f01fb34216305808e2981fd0786511960000920aa0ac8c060e8766527bd7cf1fb0001f03427ea5ea7bc2330a41f00000928c097d8761f00786c543c7cf27f2801581f000026016627f48d7cf1f000006486e92d97d6c59794c56517c021816626048d1967ea7bc34a19600038596516a16a0000920b329b1461577bd19600018114938596519616a0440459b30516a518410c8c39c32231490000420431818c49b91866a59127c205198799b18b15e09e09f29a16633919600018186e1961499121f01fb0449b30511630927c218401e18b29c1fd11d29a70c1669051490002ea3e216631644b0c727f0d21d21fd0001815b37129764ba0532ea1fb7b41a41fb0003357ea08d6527bc7d71fb00007e18120a5bc6af92d4ba0440539f50194c51c06511a47ea7bc9551f000009211d8c023e9cc,
0x21361318416a00018a1c683902006818f21305319500016a0639346b116535285596547d16a0001c683902006821358416a00072176f27600a0f118602b9328923c155450f0890650716c50bd57b9596527bc26a1490003e17bc95912a8c038568186e0bd0001ba0639341b708957b5877e53429659b610d9c49c60587899e165264b4613703671570890001829330890720786c53e17bc8765f810d8130890006dc93387408962010d5f815587608900000f38c6dc78938305018471092138587604b7e615524712a23808900071c72372b9ed9f804900800904b86c9bd2d105e05f9159ba77b7a37f70899789c20500540170191860451c66a59120bd2e601e4c616a1496ab9438cf10898799b1950aa1961457cf5ae7ba29a0d904b0000401f04397ba19511d7d814570c19500010c5ae7cf7db7b61f00000d90db3161950001c261411d1490910928131080d50f614900019516a5bd8c398799b94315e0aa19614314529c16a0007bd44b27b2830d919600003e6148c198799b15e16a000,
0x8900020d2da0400500590002069ed00a4039ba21c16a1490590430451860586be0897223ed0a46c59780bd7721e113e1e90df0e494d0580001961611e21e90e82710e40bd0000711ff72f01e02444190c21941a9390a40001811b20716c59580bd57b95295908900018108906172221e0584ba4c82136c54370580001811b29323c50895105520890001812109ed0617220591955cc3856c596519205c0a46ae77213e6c31d80ba1e90df0e494d0590001964228c02246c68d50a415770d6af8ad0a400027519602482c6af6b119600031c0ee2702740e60c51d019600007118a72f9ed01e0249d26aa90c2199371950001819ed0596ae7728bc1d82901956c519213e6c30ba1e90df0e494d0590001811959341961652f24b61a62136136aa19500031e0e815f1db97805c61321219600001b02b1869d216a00016a0fd5877e59290580593421861929b602b0889c621e2680639346b66b105900082984f00a55d3a116a5cc6c58d496519205c1868da12a34316a00016a1959342f20584b6,
0x2f214900001b01c9fb08900020a20d00a05906e07f0500511b501b1490bd0590009ed00a16a05c0430450890656c59781f01fe82c1fd7223ed1961611e944b4a094d05c0002751fb1960e22734487c052019600006e6af94597d21370d4c50316b11461610d826b1521e21fe0005cd1fd2751fba481962730e21fd0001461613081fd00027597d1961521fb0001d01ec66f2700c519600000a08972285821e6c50890001ba00a06e6af6b81b80202f20506c51844c657b11d24852e6524d90890001810890656c519205c1f00bd1497225cc3851968c09c69cb2245879b62637bc26106e2130535a905c0008bc9ed13e6c30ba1e21e90df0e428c1f000042227519606e6af2133f16b102019600018a82c1962181f03c15547c027350f6b111040e19600018a26e7c70e214e1f22700ee1f000016497d1522701d01ec0c519600020a06e9071b50a414900093d9655f86398570bd00010c83157b5878ad8f10a400098900a0590617225cc6c596519205c18621206e1c61108799c69cb587261,
0x7222080d86be1c60209792266d527827986d92615a0e31d105800097d75a77227015a1d20c722600094d1f027058570d44d0310ec4480d80001ba9074a99090bd00097d14e4729260c505c0004039ba00a05c0590613b17226c59789fe05305618602b9790201f00bd5585130420d806306e9030590001811bf7d01fb6d522a27144b0e93d927444d0d814e4729260c50d800090592175d8570d800093d5cc0bd10d4d09723e08dd0bd00091e00a05908922607f21f6c50420440539781f04c502022b06e6af70d6b16d522a0d826b0590001811b55cd1fb6d522a2710d826b44d22b14e4729260c522b0001879059216c48574e18ca11a22b0000401521d966f22a0000d214426b2700d82290001ba97d20306e6af1b803114916a2f20d60788a66d857b11d6202260003816ae7728bc9ed13b3071d82810df2030004b10d61fd0e81433030e32810d600027031e0e81fd00026e2730d60e127c14327031e0df0d60009ed00a0506d811d57b6bf96509179c13b13d30716a00021f0400426c5,
0x5e10d826600018a5cc2766ae7729652781d828d28e31626610d10c0e036518a0006b170d22f26601e05c27600018a27607172f01e2666b177230d14f28e18a0009ed27677227828d28e26661321213d0d40f01e92760006ae04014f1d82780006b126601e6132122f070e3ee0f015f1e92760009389ed0406aa9392660008390730751c60200241c325000001c02b39a3a100a18641b55d55f05155e0bd24b3fc84f39f7729b631b15336324f0000fd2d89c424b00092993d8298b20bd0002d900a0592471b29200630759348740bd93524b0450512f001e17014f18422b05900018121922f14f05021e22b24b0007729ed13b30624700093597d14f22b49c4729260c50c727022f00015a0d81ed22b0000681819ed8a60bd04521a2f001e7fa3067721844414500d80bd00092e0bd5f86c657b8bd0bd0000cc15a04014f1d90d80003858767e68a42380bd00001c02b3a19ed00a1863f055d0513ed30677284f0fd2d89c405900000a05871e7290592006b89ea05005118697802b5be05c0bd,
0x1af86a075a0a30744b27f1fa9054dd11a96188b22b00004022b14f1fa0009229295cc0d875e97a0d80000671819ba18a0511fa04524b6207f19658311b410d18a0005cc0d89651fa0001811861fa24f18a0203f0879a0a2663ed3059c430305097914f18a00018118a0653f08748a624b62083410d96588b08f18a0001819039ed2502663853ed8bc96505097813e18a44118a0007452d826600024b7c692c9c42500001811fa5cc3859650d89be0508a60651927748bc13e18a1b410d6204419360ba24f00001e10c6ae83157b05c2ac18a0002d79298310d80002d19ed00a4039ba05906124f25007c93418a05122f3ed0452f001e1701844412767721e11530d828d05900092993d00a8298bb8a48b68b522f0001811852199ed18a3ed26627822f7728bc1e114f28d3ff96510d6200e057b9c636518a00070d22f27601e05c22f0009ed27941327828d28e0f01e944101e1bd13d7892780006b127601e6131bd2f070e7890f01e915f2790004414504515e10d82760001c301e3d24416eb,
0x99026119600092982690f1108bb6d197a19600002b8b704018605118a0000610629ba9ed00a0a45583b03ed27818a06e2669651962790511862509be3387728bc9c61e114e2b40a40009c424b2508b492a0751c727900001c02b00a18641b051a1124b19600082c9ed00a18a19605097805c70d13e1e94a028b18a00024b82a19692592a0751c61960009c408e08f24f70d1963540e919600001b01c02b1bf41b18a18a00007307c59d82c8a818a27924b92a27827800059105c97897922b4131e61662790009c424b8269ff11024f4484106e72af2780007728bc2b724f0002702710ec0ee1e622b00001b02b00a1861c09f505124ba11965a0018a00000a5cc22b38596522f05005118a1861922500a406e9be3386ae7728bc1d814e24f0a400012a57b82f2500002ac8d524f00082c9ed0a422f05c70d31213e0a400002b00a0bd18605122b00007307c8a811082657b5879c626118a00091f9249ed00a08907c18a5be2019460510562050d80457fa22b020a0a9d730519b15a0d80001aa,
0x80099ed00a86c9bd05871a71b05971e0d83b10a45be05c5583b018a26805005118602b71d20106e04204386a2502830751c61969c811051e23f12d4e00580001aa1962265879c88374de2619902830002052d09ed01b04204386a26806e2017fa2830759e82504c928596110c23812d5f526800083488b11a28500001d2052cf5d39d797515a1e64130c792641f28300043482612b97a2800002800758b31c62504c919628358708626811012b23326800043488b11a97a12b24928300001e1aa27828028000007307c00a59d8de9d718a27828005005120804286a9791964172265879c883710c26118a0000080202052d09ed0434c986a9d73ae14319b22651615a5b21331681e61e70c792637e0e328000057b92527800082692712b226000a002de19600000a5cc05c06e07c2010510569292782501af92a05c00000a1960730751c602018a18f9e805325027805005120805c9c81102266d52fd10c83158726105c0002d08bb9232780007c78a800a18f0531960509c88374de826587,
0x69328c0002162170422830001b367b00a0630671960655c02686933505794cda1c26800001b33926833c0a39654cd6972680001fc5391a12ed7659055379654cd61c34e26800088da1c4cd7d182a19600020b68e04070d6930a40000a418a49105c19620871e1aa024a1405c00005c71e42619621b0650666383381be02440621619600006306442652090c97d0241b3062a142163ec69322b1960004b44f61bd01e02405c05c0003a19ed00a55d84f0fba1c7405429af18a00000a0a41ad20120873f01b01e05b71e06ea145af06921770d6930a40005260a471e0d818a21b0650664ec4e6a1c7409af7af82a08f4d70a400006306438104082c18a01c0202f40423e827021769318a0009759ed0432164ff6643ed22b15449918a00059568e4ec4e6542a1c7400d80001b900a0610621c561002405c39c78955f39a82c06370d9356b10e92747cb83a5e60eb0a40000060084f79ed00aa1c5257408a45423ed9af5d855d3a190c6cc6c27052ae2af1510cf1cc05c0009ed86c9bd185059000,
0x2cb00052600a2b439c4915af0d855f39a2c60630672194ec2c002406e4e62bd13f9032b400082c2c006621221b0692c60001c84e6a1c69d23223b6193db10d2c00005262b42bc06306721921b06533813f2bd0fb7af8362b40009eda1c3ac7403285423ed99a2bd0001b37c782c9ed06106218f19b2833ed4992b722b0c028a28b0ee2bc00015704014e3102b700001b01c02a9ed00a03d18f3df3dd2204750633b12198a95583b006e3ed6f533813f1e81e514e0c02b148d739a1c3ac24399a2b400052671e78984000a2072199ba59d06306418f83901b3a155d9ad0a48e5a1184f9658a43d00a40001ff51557997b98c619a1c0821173ac25f5b048d16816c2c48b90a400052664705c71b71f72272601b01e1b90a42a65af2b408106e4db4e6a1c7d14cda4005c0002db97d28328c6932710ee66f5371512b40001b30400812681512fc3033100cb2a60002ff3093220cb2680009ba00a2680782920a470d19606e6932830a40000630402db28328c6932710d166f309151292000270040,
0x2e330500084000a2e302aa092089779ba0532dc3050001bd4b44f383900a01e6af1834f77b998a7402e13ed1e41e54ee0ea2e30002272315922e100052600a2dc06321b0652e11bd01e1834f7a1c7407b95423ed1e41e54ee0ea2dc00001c891a091c21c372587c98a61611753a12e98c25f2e10005267c783900a3a1a0921d2f406555d3a42d69657402393ed2639a42dc00010b1107572602d600040f8919ed13c1e61e83f5263000239a1c7705799a723900069688857923900052600a03c03d05205505c7fd26371b71f72272601b01e1b92d62a65af23908106e2daa1c2c076805c00023906988da1c7d14e182a0822390002daa1c11957985e24524668409a2397322390007d108c2da0009ba2b45af2d606306e1962d60002db2c00664ff2cb04204386a54348d8679657d19ff5c423a2d60001b367b0631960655c008c965a1c5798312b40004cd24508c09125808c0000a42b42012072085be06e2cb0207797c74915af06988da1c7408a49ff7d15420429772636fd26300018f3db,
0x4af34075b35f579826a001109c833300034534712d48d0b823f35f000183340579a004349c834000034534711a12d0b82383400002179ed32b33613c4995375850c228b33600027122b58533600006106297d9ed21732b32f13c4995377590c20d228a33300027022b3ec32f00069304032b0004f322606e6af20121207f06777449f4a513c6ba32b7c80fb537a1c32e7403ed3180e19a410d2b622600002e89f9ed00a18332e13b14e1e41e50c232b0001b31be7c782c97532b20805b97704332e0fb8261109c88a422622600006106294532b32e0fb8261108575f832b000542a1c74032e0004883182833ed2b722b32b0004f62e32e300001b01c02a3a1526a0900a0892083b152597755d59785a9ba0534756af2ec2dc23955806e3b03ed33813c6f51e80c21d41522b098c8269b62dc00052671e00a30506807139c78982705105655f18339a97701e74b5c015331647213c12450009c12d1ae1c20207c150106298a4f97fa1e20f06b130500023723885631600000a30505118301b4f6,
0x97d1bf3331da03f2082d22d407535f75b0201fa26f13c47253788403f00012457983123397a8a433300003f1da33306106521d2db3453470439875315320955f803f0003835c370d97897d0539ba13c4725370c214f28a28b8840660750d14992dc97b34a11f36510c7d19653330007af88a11f2dc00021b4915af32e4067de3180200432f41da0001bf3120203110cc0ea1da1bf00018321605b7c02bb83188b7d19c828000000a22605105618397701b01e2806af89b2bb8268319c82b60b565b22600051694597b98c9ed4c99234ca7ae2bb0001be2174af2bb579a002802800003452bb97b0874c92bb000434a0096b2bb0009543164af5c02b600052600a2dc2e32260539773336af06e2012124af0674e677449f4a513c6ba14f2bb5377c897b0e534053b2a474036b2b63ed08f23136514e0876862260001e61f23186da0d234032b31110c36599f3683400004cc68608534000001e02389100a18314e77553b2a44ee59a3657152bb08f2bb0001b31be2e25c37c782c3332082d4336,
0x52600a63318a7660f45af1961da42a20143006370d3d90c60e01d018a00021621705b1da00028c32b27122b0d119600005ca1420821e4af4ff32f32b21642a4304430f400071e8401bd05c00052b05905c18503a03b03f71b71f72272601b01e8e02d29ba1b90f40781da0812f704519603f00097d1da06306e2130531961960005c397d28343332b1697c02714bd1da00070d9ed13b13c27f4725370e11690001b34f367b97d0630672f70452b42da96510c8310fb97b4c632b96a0a236514f3038030f400000a30522639c55f39a03f6af0f40510561838462bb83188b9c85c006f1bf03f00000a0f405b05320821e06707507652d4e6a1c61969d1870202ec0f400077a97706e06f0f40fb1241bf9c85929690f400098a9ed3ac7408a49ff1bf5152e15b01311699a45921682c42c50f40f400062067e77d0a30b52331bf00082c97d03f0510561837c09778462bb3333458319c885668665b09503f00097d28032b03f05b05320821d2f44bd0200750762710d831803f0004f377a7c0977,
0x34012d5002fe00010c96035f0000b66d10409e311a12d22c3fa3400001bd4f63050005c378984000a1c305c01b5186af70318355d2c02e13f01ae20802c5fd26284f13c0bc2fe2fe0009ed2b43ed2e10003d23f51e51e81542c000026268b7563372b400057a97b98c25f2606da0a726200052b00a03c03d0520559759790a471b71f72272601b2627fd18f2cb2b442a0812daa1c2ba1192c05af2bd20526813f2b73500a40000649ba8319652bd00021d5266ea2b40370fb1194af2c04ff24609752261a2b4000619a1c7d108d80c2b40004f363318a08142a2daa1c2ba1192154af76704335032b6428310632052620004e64ec21500018a1964af21121d04318a00020c21604318a00052618a18618f2cb20821e0a46be4ff3ed2c04912622162154992b732f0c028a28b0ee0a40000637e89ed33813f2bd5797393e082a26200001b1ff21521651822655d5795d813f7621571e521500002602c2156199cea1c1171277408a408f10223d5252624d60b561d1577641d23fb0c0426226000,
0xa0532fe1d105118301b36736942a6af2bb83188b9c883408f1d10002162173f03663690003817c097800936d3670001aa36942931842636600036636742a6af20121277a3f00671d11832bb7c81d100097d3677c036d1d13f04af2083704725ba14f31736700015c9ed42b3700000574c459c97d4064a597913c1d147214f1d10001838b32bb88b8319c811a8a44d723336d00036736d42637020815c4997640d23670009b836957a4c010c1102613690003f03671963700001832162173f04af1aa2d42f100c9b83674264293694ca97b36d0004349a39c873536900001b5175185c370300a18352555d55f39c36942a6af2011b43f09ba3663b177577449f13c5371d10c20eb3649b636d5585133ed2b03660009a757a2a27402b00bc2312ab85736d0002c03403673f04263660d276415432f36900049f4a59ed13c1d15373f53670000665954ff2f302c5fd3660002082d49ed02c1a074176415c42b34000071e00a2fe05118301b61372f3057c01b71c21c35270629b835f31622c3f9,
0x4299a333600023932b2e119606406521d3705373f526f3400009ed13c4995377640c228a0d22e10001832170640655a588b2bd7d123900001b02a3a152600a18352555d22642a6af2011b49ba3b122006777449f13c5370c22390539752ec6f55274be2e15583b03ed0e12a27450fb2b82260002f97039ed4be2e10e10eb5583ed5133649b62b02390003a452600a34005b0532089759ba2204ff23922610b7703a57409a422600051f7033409ba2202e15fd4ff3ed3670fb0fc5152ba3ac7405b01311321682c53400005959a757957a2ba7402312e10005262e10434ff3ed3670fb0fc2ba2607409a42266061102260003a45c35d863317f7c726336700059532e5799a72e100071e00a2b405105618301b61372f3058271b71c21c35c05270629b831622c3f912412d5002b400052678984000a1c305c02a39a3a16af55d55f55e2e105b0532082b410b11477074039f32e9a42b40007032b42085fd262a119c868b2e10000643a45262b42e12630fc98c2ba25f2607400a79a42b4000979,
0x86e04b2952984aa05800014314c27d27e0c727c0ef04b7f508d29404b00010b1117389f808d2966cf7ee37337416f04b0009899ed04038c04b1a505872503f01f0230a418503a03b07471b71f72272601b8e02d29ba3182261d10510560459752f77de0814ff4296ab2180645a526d72714f2bd8310913510b523303f0003f097997d1960532182260001d106342a2da9652ba8311d10001d121623905b1d100038c28c19600806106521d2114291d100000a1d12b407405105618301b2801da4af2267c054683188b9c88a411968634565b09507400042a6af2bb83188b8349c808f28000021621736606120c31842642922600000a22639c55f39a07442a6af2012126b477a05b0750530675982ec215a1c8a461949d12d07400028032b2e128c19607407621d37053726f0eb0740009ed13c4724995370c228a0e10d21f22e10002262e142a6af2012124af0677743187c80fb0fc2ba74023122600033605b21621d4af32b2e11962e10003402089b83364af5a536618382632b8372e1426,
0x2da0000740e731b1450c627d3a33a529586e38556838829f1ee0001db1ee23999b0cc44e2532540b454c07400014314c9f327b1502da04b38556807404b0003a30a43a52da00004e47e9f805819b97601901c18612615044b9262802bd2b40580000dc0de1ec2bd00014c2262bb0001d91ed0402390cf0cc9c344e2532540b454c2800002952984aa23900014327c81422600001a01e9f81841861261500589002805681d12b46f31601d931b0cf0e723999b2260cc2532540b454c0580000c30c827c2b400086e23914327c0c80eb1cf16016f2800001ed2951604aa29831b0e72390001119732962260003885801d10005800cf38838660109229429a1112960aa16f0005175189f205855d55f39d3a339f5593a90a47c429586e3857ce1112960cf0e81db05800005e14314c9f827c0c827b7d50cf29610a1117f50a40000580e727d31b1450580000420430583855680741db1ee0cf14b1600cc0a42949877eb25425654505800010b44e2950a400014314c27c0c83888ab10b29f074000,
0x9764ba1ec0f600002702b1bb2ea06d0d50009f80582f195c01c02004e47e1051ec04486b01912644b0d52801471530e41ee0640f610d33e0a00a52980580002932947c109c0f600018131f0e30e41ee07e1471482b427c1431840d558e29929310c0d50000d538556822310c8ab0d50000d587629908f0f60d500018621b01907e97633692631f1d91ed14b0cc0d01ec0c523944e3402931440ce27b1ec00009a0b525354c3400000401ee1471522860e528733600092631f31f0000e30e40401472871ee00001a01e1841866029001260746f316031b0e70ed1de0cf2800cc0e316f28707e14810529498736111d5c554c10500086e29829c08f16f00014316f0e327c0740009f80549c10589c20191860454702da1501ee07419b44b92631f1d91ed0cf23999b0cc44e25325411d54c0580002b42bd31f00001e53e16f1d91ed0cf0740e731b1450ef28407400014314c2b41cf27c1d10eb5680ef16f16f00001b01c5189f818497555d04b1ee0cf0e81db1ee00031d31f1450ef27b0db284,
0x2840c30007da04014725700018118691a01901a0469b99c24868021ed44b2570e41d90ce0cf5e307807e7df6527bc29d0e40000e30e421051c9bb1ee04204407807e1ce20627c9ba0c47df10916f3852944bb0e400031f0e30e42811ec25700014b97d1472bd1ed1ed0001810f60440452185bf8cf06498799b2572e69b21089057ba1477da0f600018b29c25731d14b29490518427b14325700004504a18120421823944b31f0640e314715319b28114318429490525700001e18414c07423900018118691a01901a9b91848029c204e4ba0f631d14b27b1442392870ea0ef2572937bc8ce12a2940f600010c10d86729a10925725700007807e9052937df7bc2390000c30d21d51ec00044b0590f692631f1d91ed0ce0cf14b0cc23907e9052937bc4c711d5a61ec0f60002870c916f1ec6562952966528ce0b423900054c96c1ec0000e40401ee07807e1479057df7bc2930f60002ea97904007e6c50d50000580d50f605800091291a0400458cd1050001811bb01901a9c204e86b19b031,
0x1ae71f2d002e4fa2840580000405896b99161ca0009f80d50080291b238c3ab3af3b650e5523c654f1c91ca2044680710f61c900005e05f9ed0f60680695eb1b70311b502e1c913b3063080c01c900097d9ed0e403c0551ca2d105e05f0f60680691b70311b502e8131c916e11d1ca00004d1ca5ee7a805f0724891ca00095a97d2802810716802d002e4fa1c90311b70692841ca0003c81c91ca0c31cf5800d01c90002fb3020bc0cb3c857c2840003b950895a0f606d5555656801b73c803156457339456d1c967266f7c153828100000805e05f1b262595a9ba9f838c39b6800f606d4681b755f0311b502e39d56c4fa8133a011d7ea1c95680c380a2800002532541230f60005eb9ed0402541235367a20b30e40003f29ed86c9bd9ea0d50003899ed9f800800986c9bd2d17a305e05f9ba2107f70581c60319c19790540580009f810505871f0d50270310f60e40440456ab2180648cf25798799b28014515330e27c0ef05800029429c0c380a56816311d33933e0a02800000c30c70c8,
0x6d53d927122a1ed00018120d9061490652184ba8cb0429781841f002f1ed1fb6d522a94d26b3b844d0e955651120357b33b2d838511a2aa14900029482a11a2030001ba8ff20306306e38c51956585257b33b2d83856036c62841499784ba2810430d634b0b225d5bf14900018118453e4c74cd90508556860328161c14747228100004e34b1490a10b10b225408208556825d0780d62e802f1ed2811490001c71fc38c8598cb04003734b8c90780820850a10b11855680d60022e82f201e49531f2811472840003603618ab44b0c82702810003f09790406c528000002702b0401ca1863f005621f1c900021c08304e04f1ca9789c20541c90617217226c51950451862190632f487934a5d019500018118f0312f416b21928007172f1958936ce8056b177230d1950001c725034234a12d0b650028000002702b18618f0451ca00095d18602b1b26ab8461ba21916b1c90003891a51a500071c72372b9f80490581c900903003538c3993ab3af3b650e5521b74783c606954f1ca0f605e2d1,
0x5653904461e10c51cc1c900042644897d3380ec59b2759750e85f482c1c900002702b9ed1ca18f3f095c19b41b3ed1951a613d2830638a95f419500042644833822b82c0ec27585c1950002d19ed0834031951c903190221921a04e04f9781840457ac15f6ae77213d1ed02f3050751d814715331c31e0d22863905655196e415f00031b86204030d1531ed0006b114d15f16727470e3903ec5655191df15f00018f2ea3f095c97d9ed0630739021bd3ed2570245f413d15030d26d26e6d51cb0c71c900002702b3833995189ed0831ca18618f21a3f086c95c9ba07355d3ed1ed1953b184f55857b5132d85681c93903b855656551151980542580a86d2af1950004139ed04013d31b1e91530f02881ed0006cd0403ef0de26b0ec0ee1e61c90003060832473ef0c70dc0ee2756d526b39056551957f1950009ea0834039ba1951c971e7292800311497220612186c50569781861f01ed39056551920358c6441490005cc1ed3853b844d6f055625051122260311a8ca20300090390b02f1fb,
0x50c56539055d55f39c89290600e0319bb3fc1292543b555718c0f202e58830571e0622050f20009ed08305986c9bd14971a71b15f71e1957907a504f2031c90311af8de07307502f9042508df24722a04286a2851ed24c9e64dd4ed05900012d5f524c0002226c611a24c24700022d23011a0a04dd22a00018f19b58401e02f1af41b1a806e3975615072781c98264d523f5031c900001b02602739951879a8fb9ed08318f19b5849791a841b55d06e9d714c47113d1c984f2030000fd4d42d823f9725034b90ab1c90004039ba9ed0831951c90319021ca06e2036ae7728bc22a1d814725024713b2813853ff1950002a96c62810001816ae5cc1d83856c61472a92470001811866ae1d81dd15322a00018190393b0653834797ac9061c75199ba5652507c38742d81ed3854d92226c625d11a98704f1842030000866031ed0001be1c60751ca00018118f3f095c9ed3ed1c96ae7728bc1a613d2830631e12e51475f43ff38501e19b0451862506c62a91c900044822b4491c90730cc644519,
0x18d1971b69ed04f0613b113b1c11e85580c03b02033930fb8672b822a0002ae4fb2030001fb06e39044d21621b56506506651918e70d9356b149a0e92741624631fb00018120302e1645330650669031fb00006306497d21621728359565e47261c1fb26b3d92701641640001b63df90b0619032030001b921997d9bb9ed0610620631c502e4fc5252e63ed12e02415f4f41cf1e15a30db4631c90001be2f444d84504004204304d0719062f55438674fb34712e12d34d12e00002502a9ed18d72673f89e04212921ea3e7cc4c819500004d9ed08364712914971f7227261b94534896899ba7d338a51956585257997b9b77bc4cd56898b49d5af6531d14a726d14900020821e97d0474af9ba4ff14915f68971e2160634ec03270e9353ee2ec3235195d056585297b49d1490001c538197d02402e5254f41d15685698a43d86a115f0002f449c06362872f68990314900002502a5186e904072673f21e55d4ff84f97b98c4cb71e7cc26766712c1290000080290403ab3af3b6505506508,
0x9912470009ba9ed1fb13f30913b20b20c0631fb00006e67b71607828322a0001b197d5195657c357997b98c4cd3854c756898b22565309c1d14a795507826d1fb0001819ed1c91ad20873f02e71e3d45e93ae16c1fb49f4a513f2ff6ba1470bc1e05195655630201aa5af3933d637f0972a01c900085297d5655191a718e06e1fb03252a1cf9da1511fb0001aa44d5af70d82a11a3540e00e91d01fb00008508608751697b98c9ed5b216c2311688b92c416c0001819ba9ed1c971e1fb24c22a4a513f6ba14765951956502002418f13b30906106224721b3d47cc5d03d697b49d1c900006e3909ed0832162e656502e5193fe0327cc21b0699da76524c00018116470e53306506670d9350c60e01cf4c322a00006316402e2e61640001819ed1fb49f4a590613f6ba14722a3905655191cb1e00bc1fb00030b9ed04024705538d53356506506639228722a02e0e64ec88d24c18f13b27c3b13d45583b02ae39397b49d12d4e822a00090536212d49d6c797b24c000063064040287217152247,
0x4a71d90cc30b0003ee6b10f01e230b00096208305564720821e4919ba4ff0652aa3903b85565655115194f426d4a726e4252ff1cb1cf0d02aa0000255180834f452526d26e55d4255d85791cb80a5687400cf75d2ff00004d3810832a61bd7b826b5934f426d30d0ee2aa00002502a9ed08389ea1b3ec65e26e42526c3d90f01e42a600000802904004604738c3ab3af3bf50650850c56590603139055f39c8522846ca18c02e58830571e2810290003b455704013b84e6a32840004535900672810009ed0830f27251491831852d202502e04c04d9ba03a4fa4ff1c571e2f77f96891711c922a11924c72273338a10c27849f13c53747231802018711a0e52b914900034e4cd97b2543855687bc25e0653608ab44b2b427027800021b19506511a23b23e83497b0b549d24c00033933b7db22a00004504005668e2181c900018721b2ec0650326451950009ed08303c03d0551491957fd1c971f72272602e1b922a7305195651fb7a52a65af24785213f2680812db0422171490004cd97b674,
0x6390225702426c4f426e30e0f01640001811647740655331640000620671b32a600002502a9ed08318d52589e04221e4ff0652a613f3eda3e01c6bd0631e80c01d41520ee2891d40002a63903b85565655115192ff2a600004c04d9ed08303a31d45348928107c9ba2aa18302502e4fa31f05697730b49f4a513c5374721530e18840750653056897c857997b3362b998b08f36b0a20a37b72aa0002a02b908f2b900004d93597830b06e3903b855656562851151918e3231cb80a5680cc7408a444a0611cf69e7bf30b00026c97d30b03240a2ed04516768e70d0c61d030b0001fc21b4910651bd06e4c47c857997b3384a513c4725370e533631f08f98b2a031f00033933c0400a30b523875c3360003624e831f0001fc0832aa5336470650753382aa00071e0832aa18302502e43772f7f907c21e4fa05697774b31d15331f2d30329751671d047b51956585257934635f31612b31d0000677e803230b31f00049f4a59ed13c2866ba5370e531d00026c97d40a30b68e1451e24500f01d0,
0xf225700071f38a5901d400020821e4ff0650f214921618e58f93570d16427585c3d90366891c50f20000cd0e258016400007107972f97d03649c0327b82df1490000285186e90401bc1c855d68984f97b98c26766712c0f200071a7250309790f20870009ed08305914971a71b0292aa1857fd03c03d0554910872d179071e02502e7a504f3fe1aa5e93ae5d397704216c8266687402be0590009ba9ed0832b91d42a616449f4a513f25771e6ba14708708700006406521b2b900046397d9bb9ed2e205506330b5335370c07c857997b98c2b908798b74010c90518f33913b0a22b80870002a09ed0822ae0bc6762a908723108700018d1fc2e50201843ed04f1e50420e086a6fd33d34d2b90a12b900001502e1fc4a54fc89f2e546313b59304f7e22a07402ae30b0002e22bc4f42e200021930502e4fc9020244a22570001819ed16439067b0615655194f425742530b06e46376521616400021930507c89328330b00038143797d02e4f452526e1cf5800d025700018116471e1bd2194b4,
0x8333d49f4a513c1cd14731d1cc1e10bc33d0000265170409dd55f39c31f47968931d31d00033633d0752f20da0324622df02f7581cd1ce4a033d00007314a71a0401474fa0361d81e158b9350da27444a68e1450da00097d2573ef4a71cb1cd0cf26e40a6894b40e346333d0005180832e22573a255d3360001ff20821e4910834ff2b914949f4a513c1cd14731f1cc1e159a1490000269629dd31d71e21606387a7f82a27409ff2b10bc13b99e8572ab31f00028831b0de0d428906327d87a4a17408292a22fa31d0002574632e275814948907c75f1490000260282df2e20009620830556472084914ff2b92572aa4632d10007580401511cd57f26e0cf2aa0004250401472570000832571832d29ba4ff2aa0f20562182f602803271e2f221f0458467b846386d9a874056880a0f20000614791b96892aa0001ff21e0830f206549f4a513c1cd1472aa1cc1e10bc0f20000260285170401bc2f69dd55f68905639c31b2880de14d0d428906387a4a18e597b65234b2aa000962083055647,
0x5687408a47c169e1ff00046397d1713c17581c91cb80a44a5545681d050f7400d02b11d40000e10e52721c90001bd71e33817100042a97597d26c40a47b1671d015f00001f51956597504585257957a99e14900007c20821e4910674af72f30506e70e70d44312900004896208305564720821e4910909ba4ff2b92571494f426d5864a780a66f56874026b68930589f2d157a99e9b509000039951896204055d84f57957a2ba74099e9b50900000830821832d202502e9ba4ff1c57f92f74fa68971e17122a1c911924c7221d401f73310c3182780820009620830556471290901d438c51956585257957a2ba08299e9b50820001ff20821e97d4af9ba4ff1641494f446375880a5685693ac7408a43d80907c55b05152d10712163281c549c15f09000026d34f66f1ce26b3536891bd49c4982d100014a0401471d81e144a16400001f02351997d56572f7f90633904fa32f43093526b0c61641490009799ae0830301d40f22d118314933d2052d371e0321ae0364e90264fa0f20009624ff,
0x2b95d31ce1d4000026028790a3ea1b5db4ff2574622aa1d00009ed08309014949f4a513f5371cd1471cc1d01d10bc14d3091d41a71ad71e5044ae1490000610629ba1c55685691c871e9ff22569d1d40001491a743718e15f4e95d31cd5af4c414900061c04014747215f00038397897d9bb2b90f21c571e08218e1854c44f41cd47261c1490000620675951b971e2830f200002602804004773f2b91c81c171e0621b90900000308fb9ed02971b71f97903c28020402900072508300939950e8923c555208700004c04d9ed08303a0870f202908271b09018302502e4fa7f907c14913c49f5374720c28840754af72f2817c857a5792ba74099e13b2b808200097d1291490562d115f1cb33d87a1d42052d343726c40a0321d01a016714900097d9ba1d406106568e3f91ff1d00cb27850f5543023c106e1bd1d40006a297d4ff26c2d303240a1d097616733d00047b4a72742d10001d057f80a5680cb0d07402b12780003039ed8032720008840401531d640a2722743b86894a7556511388,
0x4ff12913f13b7c82ba3ac74099a12900002502a3995189ed08379055d9ba1ad01ca3e5d851557957a2ba3ac7405b05a81311321682c513100018c3d49799ed2b918421e4ff6bd0632163ed71e1ada3e0f23b85565112ff1ad0005199ed2d65653900f213f1e51e80d71ad3855684021ad0007408a42af1ad000a1b25726b0ec0ee1e60f20000901cc01f0f21ad20873f71e1a706e5e91d05af06928387b81a1194ab74096a0900005d39ed0409da7651d00001811859ba2b90f21c51c871e4f41d01d44a51d10f200018e15f80a1d400056856969d9ff2251d00003d420821e4af72f4ff21642a0636bd88d24c33c33982a97b49d0b51cc00002502a0903d473f21e7cc0900009799ae9ed08314971b71f72272602638a21620c2835af6be86a9cf03276530913b31e44b2701490009ed0831494911d030571e1d449f4a513f5371cd0c01470dc1cc1d150458f21b6be06e0bc30f032a3e1ff5e93ae16c83482a11a1490000669ba9ed5687c887a3ac7402b15a799a1ff00018e15f1cd4a04c4,
0x43b0590003e297d0587894be1587756f39260c30580001662b73196110ed1611ef0580001840420439b96a591203f05871f2e66ab8c498799b08715e0591fa18b29a09f0aa33503f00020038c0400820013839ba7e32213350937cf7e00591660aa7ec29b08700009470810e22508200010b1153350590001c414805805910e10d25926498705800033596567d0990590007f38c29877f409211d96510e25905800003f71f2e57e133596511d33e33908e03f0001c42191487e133596586e09903f0009ed04003f0460470581a50590870820291857fd03c03d05503614909071b71f7227260261b912701f38a21620c2836be86a5af5d306481a1194a60290003d420521606e1fb12700009049113130571e12901f12720879004f1aa5d35e93ae86a16c8266687402be0900009ba9ed2b91274a513f5370c01321cb1e00bc12700050497d61c0631475801d15330bc1ff13200018118542630515f1d45685699ff46c22512733a06e26b0ee66f53715112700018f9ed2cb20521621e07c4af,
0x3318418d91805605871f1b52d005f05800095a05805e2d02d407107a25505912012223e12a25406d3bb56d08013c9420580003bd57e08000014404015230305900083b0f60580009899ed9f101d02102238c00686c9bd20621005e05f9ba9159ce7711c67f703f05005199705871f05901901a02b9b91c006407808205397616608709041c2b731216127f28e0801db0ca1d50c416f3859c712a61a03f0007df1096527bc15529b1467ec0900001823113174be0701577751d27df6527bc0c31d90ce29d0870000222eb97d7e196586e0901096527bc6190820704707857002b70872980c31529260820004e17b108e0900001096527bc1557bd7cf0870003357b41a40820001876026066a58c49127c298799b08208719c7e133511d9cc91c8210590002122f37c904010001901a02b0709129b90530580900597899594e112a7e634396510e0580001096527bc34361a15510e3859b667f7e66571574840900009331662b70597b110e9655f87e68761552970590001096527bc347155700,
0x4b00001c5189f28c597510a55d03525d04b11534a0ad0350007f69f30b034304b43904b00010b6c19f304b2da15029503500004c04d9ed9f803a7109973893993ab3af3b63bf50550850d55556555d0330580351b108045348905f03300006871f9f87a808705f0552d208000005803003597902d18408220571f1a85fc25512112012223d0350009789f802d9180567a871f20521605f05800097d0581b15dc0703913bb3943bc03308002d9790932d205509920b9401001182553a32593a70903950b466777e0c37731cb1cd0cf0330003397db10000006871f0402d402f2681512fc3033100cb09900005e05f84b0870683a34a63a79404e181311811c0900b10b481977311a77e6d70d235e0f00930009ed13b13c35c0900002552561210870001841b606825512112223623d70008000038e97897d9ed02d03356518318d39097771c1b606847305908030313b03300005803003597902d1840822d071f1a85fc25512112012223d05800005e05f0f65fc25512125608200097897d02d,
0x588ce8cf8138c511d05800098799b9f30581bb4865bf1501099439eb1270ef27c1431151d90ce0c42931081ce0580001d729c0cc14327f2820e71270000ef27c14329509e09f8221150000272e597510a80180910900001d8a99f32e50585bf7e19009432940ef27c36111d33933e0d329310886a10a08e97205800007b46b9f301d0587f40809000992537f50ac0a41501262190640900990002959f886e3857ce37237316d0a400010e86725c0ac60c09310d7e106423a0900a71112262950990003d59759f811109023a0a32962952b47d56cf0930000401502860e50e628709000001c1155189f28c597555d0802537f50822950913855687ce7c45745593a32552560b846d0b635a0c47d60800000401ee1471f50e50e628708200010e11160c3a323a3a70a33a80a477e08000098799b03590005825d29408086a1082930d30e627c0c992605800010a04b0b00b623f7cf0ac27b0744ef08000034312604b04b00001d10e6c197d12615004b2bb29c6f316005800010a97d239780439,
0x4b0000357f408003500098799b03503500004e21c05895c0270311c647e04b7101844860746d211d0940641ee21860201901a5e39260c30ce1d901a00033933e11809400006707b46b97d01901a0998740641ee5e39260ce0c31d90740000429b904b2180641090748ce11d81304b00098799b0741155bf0a40a809433f11d6d216356890029436180a0c907400015e0e61189002940a40a400009e0a015e0e611500033933b11d1090003429cc0e600001d7e190029418b0940a430e0ef7b43610940000942951432b427c0ef1cf0a40000e50e629336111d9cc23b0b60940002f314815e07400007b46b01d2f390012604b7f411d0742537f53591450ac1de0ce2930a41ee0644b504b00010e7e181e06423a25c0a70ac1111ee2bb29507400098799b04b2941606f32b40744c286a10829304b00001d10e6c17e106404b1ee2bb29c6f316004b00091a9f80549b40991c60700587109bf58a4866c50641501bb6d28cf99b81d3392230aa09480905800001901a9760990009b9099218064
]
private def chunks_g0_3 : List Nat := [
0x50550856555d01906b39156203502d1831b50870696040350001ba38f2800870300693a31833a74e18136d211c25c0b40b101a13b13e35e0350003a877377e80911a6d778a01a0001b01b10f60190003899ce9ed9f800600786c20621005e05f7719ba7f701a9970549c20170191c610560621c04b71f1bb7100350170002172e604001d0646d21bb8cf09499b0aa11d97510a80914715030a04b00007b46b9f301d03504b7f40581c42192da1505c511d7e17c17f533e6f30b01d92370cc35b14554503500006407407e05811d0802537f50ac29505800010e81e23a25c0ac1112959260c308000004009014707e0009750582537f50ac0822950580000910b497d3855689720a72537f50ac6f30820b11d11d97ce0cc3732970c67d254525607400010e1119f378060c09314c14729505800001010820651c97d98799b02907407e04b2191487e143905804b00034934a9b486725d0580ac08229507400014314c0c329327b5a40580008c597510a34934a7cf86797125d0b30ac23a08e7b6,
0x25596510e07b0006527bc00a03503f05307b57834234325f0ae03500024335548270307b00021997906d59d03f0006c87f321206524a26a5780ae25f0350009ed04003a03b99738c3993ab3af3b63bf50550650850c98904804d55d55f04739c56539084f01a2846a372172290603458124158285a0550564679778fb11a5f70330000ba0bc97d57f58014701a00071c72372b9f803f04604703301703501a00602d38c3993af3b63bf07441571f2d001700005e05f0190580685fc1b61b50300740001b30870580009ed9f80d50070213ab3af3b63bf50550850b50d55556555d01a20641503c71f97903094f1b13913bb56256d2d094004b39557205858f4ae04f0943be10011832a3ae5b157d56a57501a00000700b39504008706939950b55c3a74e11183a832a3ae5b13241723250580009ed13b13f30904b00005e05f4599ed3910873943a39190693a75eb5ec1b81b64e181394011c11825c0b40b101a13b30735c0bf01a00004e9ed9f803d20621005e05f21c91538c3ab3af3b63bf,
0x9e50658485bd16a97813e0d608000021021c95d97d9fa03f1845e19320504823556523e024495911d03f00057857b34203f00071e71f9ed00a03571a03f05005197878907b07e0800530823ed0640653f001c2f29399e503500000a0820873a17032550fa55d3a440f082000a482760870008519ed04013e27d1e414e08200021997959d0800007409659c710e34309d0ae25f07b0001831849ed00a03f07e04324b07b06808008277213b35c9b627d3fc55d3a190214f61103f00084f04055d51858c9e51fa4500820002141701b3517a1196555f73639e39f08000094ca0b96507e0009509ed1a104204324b06d07b77213b35c9b63fc55d3a19021fa61107b00084f1a155d5186f7a481fa27307b00021a17004006407392051751855d55fa113fc55e39f2402550b706d0007409c457b92f03f00021021c95d9fa00a18441a93205078903507b03f05306d5105525507034821b306326e3c87b157854f03500025500a5789b634f5d814f24255d06d51845127393806d0007f37f40920ae,
0x86c06d91995d9fa21921c04e0639c21b38f407e00001d02138338c5197109ed00604f5659ba39017040386c1839fa0f18685b904203f06d57857b2d838522406d00084808703f0009899ed00a01d02102238c00686c0358ba8322d371e71f2061af7790510569d26ff8de02b8686af068071a0a2509419509e77c115523310e2590350004039ba9ed00a0351b53dd08906303f71a71b08005097807e6f08a60656f613e4413eda0c9650ba10d6206ba14e4c16d60350000221b42d708208000097d9ed08007e0820500512199789394419e53ed0652f207e0001831840420f124b62010d9651bf08200074096510d10e26426509d0800001b697d9ed03f06e72920a08008205005197808e13b44113e03f00097d08e2f20652131fe9e205357b7067e408e00004221377a0650d608e00071024b0420432136d811d52e5310820003b097d9ed08008755805005197808213b44113e08000008557857b22408700089400a3b230414e2726b477a0423e17bc08200001d7109ed24b0420431b4213,
0x7100420431834745658681a506e21806510909309411d4d93410b109300025434b0a109400097d9ed08703f6ab7c38bc13b45f27c09300038c0800800002800910070210800910004039ed04086c95d9fa21c04e9789c20326c50640651ba08e1846d207822a0941180aa6ec09100071e71f9ed08306d08e08000600791791986c07e1ba71a0651b351855d55b0890910900925783303ed35c83825746386d33697923556880a07e0003813a53e540f9ed08378c8bc4638041470920000279790900fd6d678f3852de0900003e540f9ed09078c13b0900001839ed02718c95c3ed0900fa0fd2de3852240910003a540f9ed08335a13d1471df0900006c47408e508356857858708718302622408a0890349c204e8e42df2572600aa96c1a608900006317020e21904508e0009ed0830896026063443ed8e409d2600aa22596c9c08078050890001af2db04e7ac8e70aa96c1a625780a86d4630890003a56c908200038e3993ab3af3bf50608356539055f39c85201a6a30800003f24039ed040,
0x39c55b9b08067ff0930009179199ed0830938e903497704e9c909421a02f07c8068e808995c0314e925714b30813b08900098799b8480852520940001839179d28de03421a03107c19818c1b395c02b08909300020258a9ed8059b080380708900001d02251971004f1831af5653908de073075a0a03f20e2507e12537f53006ae8521ed07e0004039ba9ed08306d08e1ba92007e0650753a11b555d55b08994f3ed2833087ff2550fa13e84f06d0009ea0834039ba07e20d2800917290933272186c505697804e04209909409d1f00ac1b106e2f702f49c0349e970d47f85c2751443082730ea0910000311870ac1443ec2702752293b890755610911851111a2258578660ac0000400ac14b1471e20ac0001df30244d6b170d0e80ac0001b33380a40000270285175180401bc1c855d55f06e39c55b7ff7fe09d00018318403109900004c21f3816527bc95f17e08304634b6c520d24a9725877b40870b41b11b62f706e49c03202f43347f26006946170d85c27309400001c01d020383519,
0x5097807e7886af21993707e00001c39a00a97955f05339c07e1876ef6fc7728bc29007e00002b02c2f607e0006ff7100430bd22f06d0009ed04003508000600704604786c09171a71b06d71e07e2d001d88904f8ff0759d78e90349c214c4e903197508992006e02f1a80350000265189d708314c1a82d44ae55d4e90270563a495c0941a65d858709d0890004039ba9ed08307e8ff32707508909092006306e20b3ed27214730207e0003a19ed08309355d3a409009258709d06306e20b3ed6a37f880195c0540900002567ff09d0003816c48e50830fa58778f0870930633386ae7728bc4631472ab1120aa33909300004059b8e42602611120930001832d02d79ed3dd3ed02730427265408900001d02238371091f92404f0631832d73dd9ba01c04203f7e407e0756782502530897f138560307e0001ed25325a10d08900004304d1fc97d45f7e47f542635913b07e00008306d20705607e0892052d004f0940939204ae1b00751a802f8e90349c906d00002651751879a08303455d55f,
0x6ba14e4c16d66c783600a0006ff22f26696527908000001c39a3a19ed00a55d55f39c3386ae7728bc08005306d0500517757030903ed3ff38596510e2ab06d0009a7a0c3855782ab09000000a07b1ac1af2072d39d20510561838de02b0730750940682508bb9e70894e08340fa4dd2640a307b00012d9e60890000610629ba9ed00a07b7889020890900509789396f24417729380ba28e14f1cf07b0000611831849ed22f1fa9e53ed27685128d28e0f00900002191709d208900001c39a3a19ed00a55d55f39c08005306d05005197807b7030893ed0900fa58740d1e31e714e3630e707b0003e55d8a119659b677d24f09000001c3839a79eda0b00a5785876d69659c71a525f60d08a0a71112606af93977702c2f97787723638af93e0890006ff9ed06d0bd03f3ed24b3e55d8a119659b68a424f06d0003b19799ed00a0507dc5b93ed5583b024b3e55d8a119659b68a424f08000000a07e6f071e7dd1ac6af0610622136c505397828001c6f61f007e0002069ed00a06106221c9d206d,
0xb72404ae24671e2882890de0910005f495c9ed13d09000008307b0fa5876d65b78a408a38556808009071e2e23366ae7721470938e82ab08000095c0836b907e6ae7728bc4631a61479c02ab0900000830800282e23367721479c21a636396c11308000095c9ed0836b907e7721a613d4719c014736308000008325747180a7581501d626e6d507e0003a58f707b0001839ed02718c95c3ed5f413d5d80fa0fd2d838522406d00001d02238d39671004f18356156539056056303f82b06317071e8ae6f66ae8bc06d0422e92663856e82240fd11d62003f0006d65cc0403853936206aa11d9002a906d00001c02b39a3a15b99ed0830421c78ae95c3ed55d55f71e03f21a39c06d0fa0fd2d838522403f0003983ce3e54095d88b08c69eda080834136846ae7868bc8cb0b813d1e72b01476080e206d3261787171f71f817b2cc0f706d00017917a17c17d1f92cd17306d0009899ed00a01d02102238c00686c07e07b71e8320610629ba6f07dd90b06d6f60800509978a607513e4413ed0ba,
0x311be85990c21a4ae71e8366c70ac0003f095c97d09005409109d02f97504e8466e49c20341c60636b109d00041b58b28009d0005f497d0911e215009100078b78c78e8e89ed08324977d8f70b338509309d0aa04e8f30b211a24a11f2df14777680809300004099c9c211f0aa0001900830546a909d71e24528011a41b09d00079883504e22311a1c434806309d0008f904058b8f81188dd0930001839ed0803ed4410930fa0fd2d838522408000009d03109904278809306371e6f02e96206c711f09300095c97d05409109d71e8ae0342e909d00009303419804e21a21c07309d00018478804f1700930005f408309004615026e34f0f03540a90ae0af23809100018c18d38397d9ed03104e0357880639064ae03f6f613e44101a08000039a3a19ed08355d55f39c55b06d0260805583b03ed0910fa09207e0289c22e233677214724f8a408a1a62b011396c06d00095c09023556807e07e0000fd2d838578f0920003a53e540f9ed0834137568bc0900270289c204e1e013e1472b0118,
0x1e205499c5ab0db0dd0d53c15543c06a92692b009c0d500026e31002f0900a10d50001e080a86d0c30000c19ed13d1e09780e60ac00097d0bd03290c6fb6cc8bc1e06e70e61470aa33e31071e36c33911b0a100001a3ec3ee27409d00082997d9ed0933ed09d0ac0c302f0d50a12f707307521a71e87482a11a2f90341ca8344ae09300004304504e0839789c20340542f406321971e85f83411a88b0d50000310d50f10f771e78f3850a13280a10002831ca0f778f0e633b34b56980a0a186d2af0a100011d12a77d25024944d9722410a70f700021a21c9020f100004304504e2f406325021978f3853280d50000c30310320bd0c30006788cb0c30000ac02f0c30c90d50f10634ae17071e83482a11a0ac0001be2e40c90329c20e61e086d0e39260f100014b0401471e20e600004e97d5fa9780d50001df1e90400dd1473100c90000311be90c93a78f3853282191700450c30000ac0b40bd0321be90c21a4ae71e8366c70ac00097d2df9c214714b1e20bd00004e8590400349c20b4000,
0x1aa97d9bb9ed0345d79bd6ae97740a34f42014826c16b14b30e0d50005175189ed0830bd0261af55d55f58a03420539c84f13b9d709002714c4e90c30001832d002b58a0bd00001d02251951a7108329ed08306b1831af5615653d656085202b4099e512d13e9c20a00008f90836d18638f62408fa09d00058501a3534d75ab35212d1ec0990001af1c42d458a97d9e803420504f4e90bd9c901a14c6ed3520930001aa2cf0349c204e08058a71e02f2079c909200082690a78c8e408000018318c18d2d004004e06b07a71e09903120793c0569008485fb22d2308e10a007e00001d0225195b97108329ed08304f18d1af56571e2073d68525ab05624913e12d9e406d0000610629ba9ed0830c900786c03f06d09d0800935785870d555851309207e3c155450f0a10c35685698a478f03f0003ab3bf50604090655f39c5884660c90000401471e22b00db0a100007e02f0c90ac2570c356856908422407e00007e0a108422424f5692570c307e0006d68f197d08408a5680c30e6147192,
0x1af58a0b406f97523c4d409d00001d38c5165788329ed18371e57b08732a3ae5b21301681332c40870006d68f118301d0801051080730758eb02f0852051000341ca06f5fb0920ac70d70e0df9260c609900001a70d70e0c40df92609200006871e8e220732a0859c90342d38e65fb9ec1472fb40a6ae0850000265170831af58a03420555f39c4e99d714c0800009ed06d6e00a00c30d50f707307560909302f9760341ca06f83484482a71e2077fa08925010906d00008306d08007e0920730753c155450f09302f09d0991092058dd84406f1ca03410006d00006b71e97d2078348440569c912d3160e61e086d8849261090005170400bd02655f58a20539c04f0800800001af58a0342051001080001aa2cf9ed03404686c4e91002085f71472fc6ae9c925702f1a848f10500097d4e914c9c20e68fc01a2740c41000001aa6e003497704e97602f58a2058269d71224d514c4e990f23c0f70001832d097d9ed06b07a58a71e9172076e004593c0d50738347fa4410899c213e16070e0d5,
0x6d68f108308418301d0801051080730758eb02f08520504f1000349751ca06f5fb07e05609422e0aa9ec1472fb6ae70e15308000021b6fd97d15099c9ec07e00007e5ef5f102b0c30d50f707307509302f9760341ca06f8340890c625002b00001d0223835197108329ed06b1831af71e03540b07c00a02b93c5658348529e508997713e02b00008309209907e0b410510807307502f0c60341002089c907e0001c697d06f0c628505405621b0c600071e97d10920701a70e0c440a9260c600097d0b402f8f90bd0310349c204e9750b40001aa2d304004f8480540564910bd0001af2d458a04020592a04f05678b8480b40005170830bd0260801a855f55e39f8f609900001d5195b98329ed08318d56571e2078526ae77213e44127a0ba1536ba0920009ed08306d3ab5165780995586e051308709d0a01831051080730753c155450f60902f9760342d31ca06f5fb0b47fa20771e09206d0000ac0a12fb0ce26b0b40000fd9ed2243ae5b21301331682c40a00000fa0bd0260800270fd1a8,
0x4e05497502f2d441b8050918030270001aa9020750800800002d097d9ed07b71e20704404521a0f103103407395c9c286b1a646650f5540915533c38033c407e0000275189ed08355d84f13b0900270000fa5160a006d0000830c906d5785876d65b71838a40851050730758eb01a0349c204e10020571e21a01a0001af1c62d38e202f04f1004ae2ed5fb07e0560948e608401a9ec40a01a0000265170831af2d403455f05639c4e99c204e9b00948e84ad08500001d02271083204f18371e8de07321a07b00008309206d07b1831050730750800349c204e10020571e21a06d0001c62d304004f21a4ae71e84488b05405621b08000097d07b08003103492a19078b9c204e05484807b0001af0bd8f908000018c18d2d003104e71e90221a07b00051751804055d55f39c55b07b18318c02706d0009ed08306d02b3ab5165785870805586e05135ef08709d0a01831051080730753c155450f02f9760342d31ca06f5fb08413b7fa70e4911509260c402b0000ac0a11e070e0f50ef084000,
0x9ee97005697a7f20691b20580330009ed0370380398700310009899ed9f10170270292ce02b04917f00b00d46503c66b1ab72691925541504b0580ff06c96b9669c80420b018405994215429902f0009899ed04001700f1809ee05505620603a9c802b0009ed01703703818802900005e05f00a0173f245901a00b0589190691b80301b60270000490170301b20691b701a00051b00a01700038151c9bb0400290171a503303572172284d84e00a04604701a00602d50c5570c99060622d071e18c20705503118300a0009ed08303f01a0070218fb3ab3af50550c55790655d3fc1228f503c22e97911e01a0009ed08386c9ea02b0c907b01a55851302718307e06d5781053c155407307550f60921a71e2051000341af02f1ca4ae5fb08413b7fa70e4911509260c401a00002639a0830461a81af03455f39c4e91472576ae77227714c2055e407e00006d10508003407360910020521a71e06d0000265170401af2d403455f39c55e39f86b46606d0009ed08306d02707e08003103495c9c2,
0x58b9ed04020403d0553eb01219f5af04d04f3ca60a2174ae25411d96c5ed97203100096b9709c804005610419302f0009ed03a03c20602b00005e05f9ba00a0170270199ee04900b0580681b602700038556896496500a01791504604738c7ce46d02700b0740270000171b255c3a702f0ba0bb3060270009ed9f800a01702b04604701a0270491b100b00d1b666b0682551aa47e4e51840370385d112174c01a0009ed04000a01700e00f02703703803967100b1a91ae2d904d7330550e419f02700004000a02700b1842d004d71f4150270001a91ae04000a6635f205502700005e05f00a01702701901a04900b07401a00000a0179ee01a02d07401a0009ed9f801701a1b24680693a35eb3a71b54e181311925c0957ce02f13b30635d0bf01a0003a85743733aa02f0009899ed02f03102b0491a700b1ab0682550ff12096b03803c17f02b0009899ed02b00f03703822712325b95971f1ae12002b00005e05f98901703101903304900b0580681b603100005f9899f101700200f1803bf,
0x4a530731e0d10d22a80330009ce9ed0400491b971e1b666101b0250263b806e0270465566893b70317fd03703971603100000300538151d9ed0499ba4035285a15d80f90f825756838829e0310009ce0400298a117f0051ba07f6c519305105621802700071c72372b9ed9f800a0179df38c3993ab3af3b63bf50550e55255d01a51d9bc02702b03104900b00d1b17261b641503b06806b2550ff05806c94203304604d19712106d0b673b96901a00094296696b9c89ed04041570013c15d2930d72990330003813899ed04000e00f9ee02f04604703300b03f03101405920403d0552d75af0352545fc0122e95d10420310000680710f605900025554e9ed05803f05912006d20603d03525496a1214ae04f19703f00004c04d96a12119706d00019c19f54e9ed01201304d20620771f03d2d704219805900004005505620604c04d19712196a0b696903f0003893b99ed1b25555510310140153c703320403d0e40352545733bc67216e03300012396a96c0b303500043772f0f603300054e,
0x6171dc83c3f56ac8248d37183751753770590000030040055e703300071c9ce00a03507b03371e1b43dd22006303f0090595779c85844ff3370090003a59ed04001701a05905140f25648c2434fe13b30435a14e05900020c28303f00010b10f38c5185c27439ed01701a00926055d7400a30a709a5253490535842164ff06d2ba9a51903ed30482500900071c9ce1b706306406c10b73874003306d03f2ba3dd0330009ed03b03d18507b0009ce9ed0400493e55d875006609a09b11006d3dd17710f07405121e58496903b03d18506d0001831849ce9ed04005263318c3db07400084093085d06d00000a06c57796b97008606c0003a501a05925573696b9c83376ac0be06c00004001701a7350820669c805658421e05900010b71c7389ce9ed74003303f1b510f2600a50a711009a25f0662f258434903b03d1850330009ed04003f18318503b05184098c75726009b25f03f0009ed04003d05584098c75726009b25f03f0009ed04003a7dc0350009ce0493e540f75006609a09b11049f,
0x12f71806d06d00054e0400491b7013a1b07e06553387419407e0009ce0493ec6cc0de6261df0e84ee07e00054e9ed0491ba0653ed3063080db1df1e03f50e73d23792c813606d00054e9ed04004903a03c05419401302c1b73f00632ef3ed3ef4a738856b5f415026e42585c1e08d23f532f29f09f7188d306c0009ed0400490590290250370380398950523e75d857932e05900017f9899ce9ed04004907b49b03c05518002602c5252b9a3e5d8577a1ca1b991579465970a2a4ff3ec05971e30419115126e4251df0e80590007009ce0493067250dc0ee1df1e02750eb1625300e73040cf29f09f11734c47d8d371837537717505900001b01c9ce9ed04000a03300903703803959505971e1b43dd2200632d705106c0f80fc3322ba19005334998e09a26000900001c3a59ce0400493e13e540fa110822435240b72276172ad89705218f06c0009bb9ce1b72d90630642db05957757a3322ba19004134998e09a2600590000633a59ce9ed0493e540fa1108213a13c2554a5227647736823,
0x98c99107e08007e0009ce9ed049080028a1ba0e4ff2573ed3066ec9880ee3023b85563b72a108000098c9ce9ed0490371b706308002a0fb98ba0e4ff2576ec98815608000019c9ce9ed04902ca0e4ff2573ed3d23f546208000059568e84b98c9ce2d964304d257a1b6ec9883ec3063020ee3b85565112a107e0009cea3e4a264306c00001b01c38d9ce9ed0400490335655b903739003507b1830552b905971e8a906303f0590009ce9ed0492b900a05998c0f899106c02a2baa0f0424ff3ed6ec48e3e90f205900019c9ce9ed04906c02c3ed0f23e941402348e3fe6ec06c0004ff0173fe40302306c0000493d63e573a09a05900071c9ce9ed04000a00905900400551d9bc9ba68a4035a140f0f80f997e56806c71e3274263ed1913380eb1b50264480288a106d1940565b800900054e0400490541941910130eb44806d0000033818499ed04004906c06d0265b80440553ef4a738856b1940133f03ed3060ee8d212f13427585c3791372c906c00000338104907e0635251b538856b8d2,
0x70f71c9ce9ed04000a07b08302502655d3a47fd04d48966628103a06320b5294790809dd5a113c64713ba2230214731d6b98016a308257a2a20820001839ce9ed0402d703c0554a20802b908300072b03f0673380800009ce9ed04004900a07e0370380392d904d68e6435950830250268651900800f898c0fc99e74c70023609a09b25f3c055a5543c25714f21139a526506308413c3069dd31b2a70d307e0003a80499dc26e1423ec5d427e0840008969ce04004900a18d525a3e4f45d8a1b25757726e3ec9912ba3023b85565111df0cf29e0830009ce9ed04000a07b07e0250267fd04d03a4ff0800f897b98c9910830840641b70282b905522211225f3fa11b07e0009ce9ed0493ed68030614a2d11df3023b85565110ed27529e0cf08400068e7cd95f97b9ce04019019257a74c96a7002220556476ec81f3a64f42571139dc26526e0633ec1df27e0cf5d40830003a59ce9ed04940f08224313c31b5a168030674c0d412831c0800001839ce9ed04004900a03c05552506c5d82b90f8,
0x40049052055a1c0912721513093220cb0d20d41461de0203eb2150642ed09100001b0679ce9ed4ff0400490423e83e98a19c857983106428c28309100059584b8989569ce04005205568ea1c33754b21564a0900009ce9ed04008403507b7fd07e0820876333180208592f70870009ce0490820862f704304560602021e0651712161960870009ce040049055a141870f402008600042601a0850009ed03703803907e0840000679ce4ff0497c731842942608200084b8989ce0400520550d819201f3eb07e00004000a01701a00200e00f38c39b3ab3af3b63bf50855f39c90671a72989274d2550580671a224305956539001906589c0190009ed03197009810796b03a03c21021c8590590009ed01703896b1250290238650310003995175189ed04000a01701a00100255d55f39c55b72503171b00904604705907e51d0040059ba68a4035a184f5775765682570823b85565118ab4a786d2741e00c40090009ed01701a3024793ed0820009ed07e71e08203703920b06320c07e000518,
0x4908408703507b7fd07e09909d2f704304585902031821e06543597b9911964c907e0009ce9ed04001a092052055065a1c3ed3091512153eb87801f5a31e209d0000660674ff01701a0420430929c810c7c05e08314e19875794ed09900004053353406909200000a01a0fe7408a425808700072b9ce9ed04000a0871b106e67b00502708c03703803989805205559568e0d85ac215a1c02700017f18004005508c00001e72b9569ce9ed00a08700400551d9bc9ba1b367b2a606368a5a10990204470137cc27208c9658310d62f20920870000400173f05896b921309900038c9ce9ed04903703b03d07b19d03304304519f0202c10930009ed04001703c0501506c50653f010d4ce90514f36a09200072b0170a40658c50201c70910009ce9ed04004900a0875ac09103703803989805205559568ea1c21586501f5890870009ce04004903507b7fd0900920912722f760602031818a06315b0e13093221460910000660674ff0170190420432a67269c810f10c49e99b26109200038c9ce,
0x5777408a472d67e22883c75662006490b10f6372310ad06a0009ce9ed04000a01a02738c39b3ab3b63bf1b155f39c06a00b00d1b690606ba471a22430319659709ba51d09896b03c17f0270003899890491b272506a64e0c91b607e00c9659ba51d08c06a0009ed03703803959507e0009ce9ed04000a0019df71e7291b600c0270870040059bc68a4035a107e0786c50841930510550566ab02700001b01d01e54e72b0401c80135892c108400072b9ce07e1b132706964407e00001e38d3969569ce9ed00a08407e00551d56e41444c0200131c70651c807e00072b9ce9ed04000a07e08c1b103703803906902989805205553c06588d0d85aca1c08700001e9ce9ed04004900a07e0786c55ac087037039898052055595a1c21586501f58907e0009ce04004907b7fd09008709933710c2f760602031843497b19633b0870000678914ff0490422837c032b1690990009ce04004905205504ba1c0873372153eb87801f3e829228c9050870000679ce4ff0492833e832b2700870009ce040,
0xa0a10a013c4725370e10e51dd0bc4995207c7a2233727f32b83197b9916860a100072b0170803387c71960a00009ce9ed0400a107e0370380392d709005109d89706a0a00640655c806e20909d0009ce9ed0400990ba0bc49f13c1d81dc0c214e0e10aa0a001f1b406328a28b0d10a000084b9bc9ce04018d1921b367b06320909005109d7c80a096b5790a00000872a496a96b0a20aa00072b9ce9ed04003507b0820a10aa1830903ed0640655c806e8a60a100072b9ce9ed04000a0370520552b93ed0902830800631b401f414a22a1c33710d5796200aa0009ce0402d709005109d18506a0a106520922001f67b0a100084b8919ed0400990ba0bc49f33713c1d81dc0c214e0e10a001f1b406328a28b0d10a100084b8911921b33dd06310d2a45796200a00000675954ff7c782c08204342f08200084b9ce9ed04005268e32e09964718f01f19276909d00001a0853ec09900004001730330414e09000001701a62f89f08700072b9ce9ed04005205564708682c2b933808600087000a,
0x9ed04004900907e1853df40382c03507b2db5d58746805fd333345a1785628c6869238130950a10000689ed0408a60a00a10370389310a000018304004900a03507b01e20921200c0561c73f95c03168766868a498a1240a10000678910490be07e18340303507b2092120455c05c93168766868563451240a000071c9ce9ed00a1b271e0860040051b367b2a606368a5a127270e0a43f001347909100c3fd08600071c9ce9ed04008609d07e0370380390298952d505205506e0aa06532e7696470993031515de08600017f9899ce9ed04007b08c1b249b00c03c0552b908309d0900a04a209909d0009ce9ed0492d709009959a13f52c0a00005959ce4ff4a2a3708509d0009ed00a09d01e00c08607e0370380390aa0650a18976980a008600072b9ce9ed0400520a132e63318f01f1927680a100072b0170a033818f7c70a100072b9ce9ed04003507b7fd0820860a10640650aa27287488453713c0ac08600072b891040085a1721d21e06e15370e0ac00020921106e0aa00072b8919ed,
0x9ed08d71e0a10950370380390aa08d00018571c89104000a03507b0ac01e00c0aa8740a00b00b301f1b831893533309505121e42928c09500004304521e0a000071c00a0b400c0a006e09533483110f57796a09500071c0400b30201c76063330b60518a606e21e0a00b30000b40a006e33410d4ed25a9870b600021634672b06e99b7bf2b60b40001c471c89104031833393509505121e42928c0b30005fd7e70b000000a01a0b072d96a0958560950008592ed1fa34694733499b25a0a30b00001838910405c806e8a60ac00006771c89104007e18582c03507b5c85e05955d58745fd0a03330a100034571c8918560953704725378840a00004c901a09592325a09500071c8919ed0401b701f0200a00a10b00370380398978658300ac08d89657911988b08d00018571c04000a03507b0ac1830b000c8741c76065c933398a5771bf0b00000400ac05121b0ac00020f89104001a08d1920ac05318357911988b0b000033198a62a08d26908d00004001a05121e1fa6113700ac000067891,
0x3709d0820009ce0400490957fd04d4892810634fa2720862f760602022a10c3187c397b3610e115b09d0009ce040055151187322020309a271460860009ed08608209d03703909508200018318571c8919ed04000a07b01e04d4897552810634fa27209d06508049f4a5a223186889057c85792a009d00021b9ed0400497bb15326c09d0009ed03503803500071c9ce9ed04000a03c03d0550950372b908203f08006349f13f4a55336472721477fda226df01f5a130b7c857998b2a008200020b20c06309500006759528308d0009ce9ed04000a1b601e00c59908620d0370357fd4890820632f70458590202ec0860009ce9ed04003c0552b903f08006320b04b0860009ce04000a01a02771a71b08638c39b3ab3b655f0c939c90607e00d31a1b271e9659ba51d09d02700071c9ce9ed04000a0010860730753c15543c009208d00400551d9bc9ba68aa0a8749200135a119402067800c5251990508a606806e0b02f24b14525301431fd5dd1119655aa0860009ed08d17f89503708d000,
0x9ed04941493532314531b14a2740eb0ec1eb0910009ed01701a7fa30230614a08300001e02051990595f9ce0400492f25653904fa74b1457bb85235957934699b08200006807107271e9ce9ed0400491b907349105505620f1b703707b0a018504d7fa3066804ff14a30238d5650202f28520fb34699b47d3590800009ce9ed0491b271e08051d9bc0839ba0660c90040050827305a14790a406600006606754e9ed2a60120165993fe5d206600054e01a39767b00556150708300038138c51951a51d54e72b9569ed0040055653841b33902a606368a5a185257627257725756844c01302008271b72601e5996450650830d619e0820009ce0401501b66c50653f00209058ab4a731e08300038154e72b09170e77400c3f00133fd0820009ed08203808003703909508000072b9ce9ed04000a07b09d71b09508300c7fd66628127214730213b30c0802b96070800009ce04000a1b11b666600c7fd09d0009ed03803a03c18503800051972b9ce9ed00a03556539008271b72601e00c599095,
0x9ed08000549191001302004467800c43f08000038154e9bc1b61b900c0840653f00201c708000006306428306400038154e9ed04003c0546ab8461ba0631b801302043f00c1c707200007107271e9ce9ed00a9191ba9dfa0a08e04d0204070670009ce9ed04004903808008307b06709504b09d07307749105518318568948502e4fa7fa30204b0005199ce04004900a07b56509539008207707872601e03f08d00c0635ac7fd04d8874fa04b5bf6020204bd31826b04b0009ed03703909508300005f9ce04008687804b47270d88d98b0c52a004b00004008307307549104404505518318501e04d489a270820820009ce04000a1b601e00c7fd04d5902810631950450552f70830009ce9ed04004900a1b94f107307749120b0550561b703707b04518318504d48900c0676800a193508218e0833b85563b70a03fa0324fa2f20a496988c3231452740ec2a106700012458e3460a400000a01a0fe57788b0a100002e05f54995f00a1c703268072893509187a0da96958e4624610a00009ce,
0x24601a0e400096700a0df00010100a0da00010200a0d60001e09ce0d50001520400d300014e0400ce00026f01a0c60003d20170c40001e60170c30001e89ce0bf0001e10170bd0001e70170bb0001df0170b60001e40170b40001e20170b30001510400b000013f9ed0ac0003e89ce0a400027101a0a000035301a09d00026b01a09500043001a09100026c01a08e00027401a08d00027501a08600035501a08400026e01a08300056301a08200056001a08000055d04007700055b01a07200055404006700055301a06600055204006500004000a01701a00901902704604704b00100d38c50856539090671a1b10190009ce9ed04004900a72506639c3c155455f39b50f04b9bc00400568a4035a106707248506907706571b72600c07838a70d03f03d85c0f304b00038154e9ed0496440655af0440452eb32701315943f00c0910650009ed04001703a03c0546ab8461ba8ff08e07700038138c51951a51d54e9569bc9ed04900907256508007707841456e39064501344c07200038138c,
0x1500001e59ce1530009ed01a42b15200027001a15100026d01a14e00004001a3ef14900035201a1480000530400530001530401460003ee01a14400039001a13f00039701a13e00040901a13d0003fc01a13c00040f01a1370003b801a1360003ba01a1340000ff00a0ff00000f00a00f00000e00a00e00000d00a00d00000b00a00b00000200a00200000100a00100000c00a00c0009ce9ed5a11330000379ed03700018f01713200018c0171310009ce9ed3e913000013c9ed12a00040796212900003b9ed03b00003a9ed03a00019001712800018801712700018d01712600019201712500058401712300043f9ed1220000510400510003fa0401210000560400560007269ce1200002d501711d00030201711a0001b19ce1180003c101a1150003a201a10e0001b201710a0007259ce1090003e101a1080009ed01a3ed10500024a01a1020003d601a10100000a01a5a010000058101a0fd00041e01a0fa00043401a0f800034f01a0f700024301a0f600024201a0f300035001a0f1000,
0x5dd00a1b300004003c8781b20005b90171b100084f01a1b00005210401ad0005330401ab00089f01a1a70000400174fa1a60000b014717b1a50005379ce1a40004e601a1a20008879ce1a100085b0400203ea1950004de01a1920000400174bd1900005a301a18f0004859ce18d0004a89ce18c00048a00a18a00049b0401880007309ce18200049301a1810004a59ce17e0004a79ce17d0004579ce17c0009ce01a46317b0004629ce17a0004730401790009ce04046517800045001a17700045f04017300059a01a17200047201716f00044101716e0000470400470000500400500000399ed03900005204005200005504005500058904016d00003d9ed03d00003c9ed03c0000540400540001b401716c0002d701716a0001b50171690002db0171680001b69ce16600072a9ce16300058801a16100057700a1600005a201a15e0000fe00a0fe00024901a15b00013a9ed13a0003ec01a15900013b9ed13b00004604004600014704014700001701a41015500014f04014f000150040,
0x1a22400086d01a2210009ed01a80322000082504021d0001b01fe50507721c00085201a21b00083101a21400076604021300076801a2120007fd04021000074204020f00073901a20e00075304020d00082a01a20a0007c889020900083601a20200020401920000074001a1ff0009df00a1fe00071c78d1fd00082601a1fc0003990011fb0007b80401fa0007750401f90008050401f80009ed04001a7651f70006e70171f500004001a6fc1f00009ed0178651ee0006cc01a1ed00070e01a1ec00070d01a1e90006d50171e80006889621e700066f0171e60000033819ed68a1e50006b101a1e40006989ed1e200087c01a1e10006b90401e000088801a1df00085f0401de0000400176a31d600088d01a1d500085701a1d40009ce9ed6471d20000ac0b00f71d100062f0171cf00087a01a1ce0005f70401cd0006430171cc00062001a1cb00064f0401ca00085601a1c400010000c1ac1bf00063b0171bc0009ce0405d61ba0005d99ce1b70005df8911b60005da8911b50005db9ce1b4,
0x2c30172750009ce0491911910009ce04952527400051810e07727300000a01701a2342340003215cf9ce5de0ca0ca0009ce38a27200042501a2710009ce4a227000005f33826f00000a01a31a26e00023b24b26d00061c01a26c00052701a26b0009ce32b26a00000a01a6e226900010024b58b2660009ce01a62626400033701a261000a4801725d000891049a1725c00007109225b00091d01a25a0009cea372590009ce049a2a25800000a01aa2f256000381049a2b25400010024b71e83d253000a2200a250000a1b01a24f0009cea1a24c00000a01a72d24b0007230da16068324a000a1101a249000a0a0172460009ff01a2450009fb0172440009ce9d624300091701724200072101923e00072972b00a62123d0001a800c23c00004001a90623b0008a604023a00092001723900089201723700000a01a93b23500083f01a23300090301a2300008dd01a22f0004df00a22e00093501a22d0005f401722a00038c0022290009ed01a80022800075601a22600038c001225000774,
0x17f08c02602c05506c13751616097b98c261a1c1d42585ae29025f71e28326f07400051055a9ed48e01a3a85740657c53ad5505703aa56f3c938029000089512702503d27e06c5791b028e00001b01c1b103707b18305528b28c07471e8a90632830740007e80742d62611600da13c07400002359304219828c0001840743db24f0a407400002a02c19c28b0000c901a0c900009401a0940000580170580009ce0490f20f20009ce0491d01d000001701a15f15f0009ce0492d11c90001c901a17100005f17105f00001701a16416400025701a25700020301a2030009ce2e128700037001a2860009ce2c028500021501a2150009ce0491962840009ce0490f40f400005e2dc05e0000a022b58528200001701a32f28000032b01727f00032e01a27e0008910492e327d00031601a27c0000492632630009ce0492bc27b0009ce26826800001701a28c27a000a140492790008700d80d800001701a22b22b0009ce04918e18e0000f50170f50009bb9ce1891890009ce318278000128052276,
0x630ce0c019b3fb2890ec00071e1141371600eca1c0c40fb1140000ac17e1d20bf1532690c00ce26110b7572a211400013724f0eb0ec98c1600860bf15326110b15415725f11119b0ec00095605112813227403b27e1d41145791a720e8a213c1b02493e049f12a1d21a41df0c25f883c13a29f29e3fd0ce0e11f20de29107920a06328a08b0000791c38d37183753771750790000740530525b602802a02c1740059bc0331e55571053b31331370f91f097e85c28071e1c206384922208b2b30dd0d51552b299f9a026007400017001b17f02917400018389603717000005d9ce07400400551d9bc0331e55579ba1053b31331371600f997e56829217019115522d06344802806403d1c05b60565b807400071e8491742224ce08b96c97b9860a303b2230431702601700006ea03d0551935b897b98c02c27438856b1220425ae8d27187192671742c217400039903a05403c00519401302c5e214917d22a38806d15071e0832718490d515585c29f09f2b229200003807428e55703751407b,
0x9a0a600017f1251cf27457a26229812a1a40c22a20ce14f1f90633150c42601100d131429900009926f2852980007e826226200071e29202a2942960001df2492612950005791602ba98a2bf2940008910491251cf2fe29200000400551d9bc0331e52745579ba1051933b313302c1b00f916097e56824f38856b0ec71e8498d271971837b0ce0832710b60e82670009ce1910eb47506322d0ec00027408b28e5571050373b307b17f18002c06c13751616097b98c261174a1c24f1d42900ec71e1910b00832710b629f0cf08b00025f7570a72600632191140eb0b02b11770ec00001c28b08b5571050373b307b0ec1851141f016098c26117410b0c40e10eb24f12a2b008b00001c3a51371fb0c20f612a48d0c30e12b11f00000c43f51550237e81c30000bf1531541140009ce9ed0491140ec1741372492618a43d00ec000579160a1c17400019c0c40ec1740ac1331d20230bf1530ce0c019b3fb28906e6f526b2b10ec00008526f82c2853fb19b1740000ec0ac1331d20232190bf153,
0xb82b10741223200d307400007471937a37d1380740003763781380740000740510505b826708b05305206a1ba03718806a00001c70327406a5571050371853b307b1141f016098c07971e0a602a2ba2f52bf1f92b026f12a06a0000c40e10ea15557a2a20a60001c302a29407900089727403b0a607906a0ba0de02a9912ba2942f52bf1f929f13a26f06a0000f61b01df22612a13a17e0311dc0c20de0de00006a1cf2740ba29812a13a1a40c20de99129f0ce14f1f90630c41f20d228a0ba00005d8a20f61df22682d99206376429e82428a0de0de0007e828509912a31c1a40d20c228928a0ce0ba00071e0720ba02a2948a22262270877e82630790790001251cf7e828507998c25f57a26009b0a74c00ba00005d8a20f30f61b01df2260ba0bc49f12a31c82383c9921a40d20d43f582429107907900027429598c1602969c89910a602a02c1251cf0fc26229812a1a47140c22a20a60002742995792ba2941c096a2bf0a20a61f929f26f49f12a1721142a42b00cd3150eb36421d985
]
private def chunks_g0_4 : List Nat := [
0x10551417c22108a05605504521f0b816097b98c9912221120ba49f12a0b61472b008a0003a571c0091370610c20f62260b87142632b18720b92410b800019c08a0b897b98c1609912221120ba0c112a0b61472b008a0002570b60e329f0830cf0ba0007cd89113749f12a1330b614731f0b80000ac0b013725751697b98c0830b61609910cf29029f08a0001251280a616057a99e1d408a0551a51d21872571c917b08314e85c1590eb0b60cf5d42a29884760a811e0792160631e907900008808a4ce5797cd8912fa0b170068971e21652826f9dd12a5232a214730c0e508a00005d8a27910a600018327406c0551a513725751697b98c16008314e99115908b55751429029f0cf0b657998b2a008b00012613117b1a557a2ba08314e1f796a1590eb0b60cf0e829f9881130a807921606322d08b00071e1f38d371837537717507900001b01c51a9ce9ed1b155756110503727417051407b08013e05528b28c3fe0f20ac1d218421e0bf2101530c06bd0631000d706471e2d63d07b497b13d,
0x27e1748a207207489611946707200009205525b0750d80740008700871bd71e63e2332020631da07200007b0390390009ce9ed12801f3cb06a0003995181fb27307707206a04604706651d0040059ba1e55570331055141331b01602575765680d52210b61550e30838ab0e80ba09e09f2b206600005d9ce03807408a0370391cc0b80250261ee1280a616057a99196a0b989704d0c150f0670665714f21121130de71e4766659724810630f217b3f52a585c14229e08b06600014a14d1472880f20002167f80630de0000c112a13a17e1dc1dd29f0e50c10002571c917a0ba14415908d0c10000551a50b90a81130c11d27207f806333a0b900008314e27185c15917a17d1b42360eb0b60cf29e08b33933a0630c10000b99dd0ac17e17a1472a20b900025717a0b022108314e0ba0d20b90008961261312743e71a513724f25716017a57a0831b41590eb9912ba96a0b60cf0e80ba11329e0a847608b21606322d0b800071e47d8d371837537717508b00007b08b02502621004d079557,
0x6619f11e9a52650633f52a51421d70e50ef2a730d15d0300000551a508b09c09949f0ac17e17b0b800c2109dd13a1d82a20a80d72ac08b00052c0bc0b60bf1530d70b80000850991911f70eb21606322d09900071e72001789330509c0001a51d22571c908314e1591e60b60951365560cf51129e08b00038c51951a07b05305204789689701e00c0b808b6a97c00b997b1604ca57996b10c27c09c4ed07b0008a24ca1c422c2311190b90001bd87071e21706387e05f18995420297b4ca6c44c90b80008b312501f1bd71e21705f12a16f1a471408b00005d9ce06a07256156508008213e07b08b97b1600fb2ba96c98b12601e00c0b80560558971a64f86a907b0004911c51c825e71e11f19a2ec0635900b80003938a20fa10113d49f17e08b89689701e4674f91191a62a008b0000551d206a49113201f54a12601e1c808b00007b5791602ba98b12601e1bd71e1a108b8971a648905f17e2a007b00000a05508a13227b02026f17e2a06dd17308b0005901d226f08a00005d8a274807b,
0x6707b08f50f5a85790790790008a21ff2ba08f00007171e1c521e03604d72008b00007208b02e00c1bd71e08a8971b51a621668917b05f12a30c16f0e508a0001a508a0993109dd0ac13216f21217b2bd0d750406330f24b96a96c11e1ce0b30d43643683710a908a0001261310a61602ba08b0000c907207200012512712803011506750f08b8961b500c58b2160631ce99e1d423408f49f17e9dd2a214717b1ea0e50300001e922d18e85c0860cd0e229f08f0000551a549108b07957a16099109a17e08f00c2a29dd08b0001a518e29f2a21721910cc22d06318f21609a0001c11a527403229f2a22e81720bd18f17b0db08f00058b71e1c589308b0008a21a54694ab1d40b110207945c11c45d15b11f1c803608f18680817e29f13a07900004d0491d227321e07116459017b0632480b522d6790790000a657a97b98c16099196a08b8968971b500c0791890300300002571c917b0302160631ed85c1e90300003ab68e71e71f01912501203070074c84e9972364ce89709a09b969056,
0x5525b2830642e501f02018413316e1e423006e0f021908d0a408a00008a18307b56505513f08f09b01f52013321971e22407b00019a07971e00c0642e509b00004d1d24c87f905f08f00001e00c1bd21071e28305f13301f27808a0001839ce04905507201f0205207c718413316e0431ed0f06f608d0a44ae07b00007207971e2e50640720002ea8390630790001300f40230244c80a408d25a07200007b1ba03007208a11506750f07989689700c1b502e1a617b7f906305d08f09a12a16f0e588430c6286890300009ce17b1e922d18e1710ea0eb08d1440e91e432324b1ce2a209a0001c22ec2ed3f810917b30c2502210e516716f31912a0950cd2a399229f08f00005d06807171e17b30c8840ef16f12a1440b308f88c2b105d00005507b4911a507902e00c1c51c816f71e09a0322f804d21209b97b16096c11f2ba49d06e50417b16218f1d91720b307900005d8a21a122f27e54a68c0460fe10207b6c706e0b21a516f5046e309b00019a2ec06359009a0008969ce115126131273,
0x2018404204d21019809b57997b98c16098b6fd25e09200010113d12d09b0000921ab1ca07109200006304906404707171e08b1c521e02404d19a12e09200017408a01e00c08f0206026062f90926a97c009b06820a2140fe26108f00053b5c033f27c12409b00005525b06410811f1cb09200008f0440450552ed7c008f0002ec78906408f00017009205525b8750641082e51cb11f08a00007256508213f08a01e00c1bd21071e04d2830641a11a605f27802018a12190520307200018305508f09b01f0205207c71840421f70bf1532191731980e72502033930fb98b08a00017407201e1bd71e2830643282612140720001830490550720205207c71841ab1f70bf1532090d71a7a1c70537f07200007b08a56513f09c01e00c21004d1b21e791019c0452f707b00018305549109c0a60a901f02006413323009c0000a62e50640a900007171e08b2190632f10a600004d21e1e70714890631ca09c00008a01e00c1952108b309c08a00009213016d21302062828306406e23009c000183,
0x21923006e07100006804008b6590bd0b30800db08b0001a525709971e0830d514e1bd1f71841a71e60951365565112ae0cf08a16099129e08a0001a508f4910bd07106426c0b61e90e707100007104721e0a604d0710001a52570830b60d514e1f71841e60cf09513655651108a16029e99108f0002931d14779880da08a00017f08c00c05527007b25b06408a1741910b00bd1e926c0e70b607b00009971e05c03607b1a7a1c10018425908d25a07b00016e07b08f0631ed1771e852c15507b0001be032100a1c2582612647001d45ae86f22311e0820b60d50b030d2b20e708f0000db0dd36e08200008e0d50ef0800000c42750cc52c07b00038d39604907205305204718318501e00c07b71e61372f1bd7c07891c201f02074b1460bd12a0b31e40f00720000640a19c821497b4c999107b0009ce04907b07208f56156508008213e09201e00c21004d1a67f906309b02060218a05512109c1600fb6a998b4f807200039310121b12449f2ae09c0002eca2704509b00018305549109201f,
0x304906407b0530522c10920130205c904319e07b00006407101319901e00c09309200000338138d39651d9569bc9ed06407b56e44c01302008b01e19e0420432f907b0001bd05f71e28305f00001302019719804208b00003b03d07b01e00c09307b0000710130201997880420440632e871e21907b0002e72ee71e0720009ce04903703d0392c107100054e9bc04905403c2c10130201995c904304500c2f80640001e50c905d0000380c903903055710503751407218807b07100c21004d17c22109211506750f06402e1a67f906309b05d09a12a0bd0e530c88468962803000058b08b0641640b60e30bd1e90e706400009202e1bd7f91a668905f12a30c0bd0e509200000c08b2570b60e30bd08314e0eb85c0ed0cf0951365565110920f709d0ab9880fe2b209200016029e99109200019f08a08f00049f12a0b60bd14708b0002570b60e30830bd0cf0ed09513655651108a16029e99108a0002930f74779880da08a00018327405527007108a491a1508b2830642e503218404d,
0x2211c20630952f513655651115e09309b05f0009ce03d0e60b60d52210f50e30800ea0bd1365565110e70ed09b0fe16009309d09629709c00038556829e38809b0000170fe16004e29309643a09a00008208a09a01319403c05519308a00054e16d22a19449909905f0e722b71e15e1c20630939651be84922209a1502710d51552b20a254d09a0001932f597b01a0458bea4a09a00041b58b21809900001a0fe2228a409300054e03b03d19401322a4990e70ed0861e822b58b71e72004519d15e04e96514917d0dc0d57141558492b229f09f08a00005605419308200060101a8a404e00016e27409201312204204405305408204c19704e7951771f50ea0d504c00025708a0d504e00004c04e14b03d0b60805301360724915563b74ae1c00832690d038529e04c00019309319710038556896538856b5ae86f8d2719082491a1508200024f2640ec71871e25f84908209f0b62b537b0e708200003b03d07249124f0ec71e2693859659c47b44b78492239b625f0930000c42750d90d5092,
0x5c00004c08a08f09b01f09918511412a0c20bd0ce0b404c0009ce07b49989712a09b00009b01f02308f18528478905c08f00009b02009918511478309c7891710bd1e915409b0007c727d71e26f09c0009ce08f18549915422b71e78927d09b00005213227e0740870f408f00017205f49f08a01f02307b18512a1d81dc0ce7150e11f20d229172f28706331108a00008a02009918512a1d81dc7830c27150ce1db0d10d20e11ef28d71e7dd1a225026110d36c48d96a08a00007b18512a1d81dc0c20ce08a08f71e78927d08a0001748a208a4917890d808a00005227e17407452008720e3e021320a0990003121f906308f00087002727d71e31206382d08a0000521d213207b00014415908d05f0001251cf06a01f05305218526a29228412a16f1f906328704c0000c903051d9bc05d0040055579ba10551413307b04c00c08a04709c05f0130992570d52210f51551770632f505605404208f03000058b7959ce04964409900051d54e16d1e022a4999ba0990e70ed25705f0d522b71e,
0x9c01f0a11850ac0bf1530c00ce0b309c00012a1140c20bd0b40ce0a10009ce2781854990c00ac0521530ce0b302342f1572b732249109c00002401e00c18605c27a2840201876020a425c02400004927402401f02009b15311418505209c90b1e43d92196f002400071e78921959d09c0000790b017178309b0000b30bd0ea0ef0db17758c08e07900002405e18518605217409b22b0ce10809c08307902342f1570240004910491c112d2c60634d709c0009ce11449915422b1e37890e10eb14e05e0000c405e18505209b22b0ce02402342f1570831150673c04911b348d4bc0ea2b102400027522b07902419b91015732202400002482c19e90b0432304ae02400027b07926f07900071e78907909b0009ce1140eb49927502305c15205e00004c01e00c18605c1a126a08a17e12a1d216f1a40e10e51dd31b17209b01f02012518705b08f6b57c088406e2f505e16026110c10d36504c0005207c728f25026110d2095792a408f0000a01e928001f1905201250997c008a00078905c,
0x740001d227405f1140b00bd1540a15570371805140791520a01e609f00071e78905c03608314e0eb0b3079100a1c2610d01d47002b229f09f07900012727e0c907414e0871e60a02130a10009ce0c909919a13255710503727051409c4990b00a103621319b28026c0e71570860830ee11506750f08d0b61740ef08448d2b10990000b32750790db0ea0ef25317408d0ee17708e09d0699880f70a10000bf0d51530d709c0001d208f09900017f89503708a00038c02403709c01e00c05c08a89704c01f1ee0990240001e226a08a08a0000272740a601f0201250998970a90b149f13a12a0a11d81dc0ce0c27151db0e10d10d209c0a21ef1a222710d36c3e036509c00005f1141710790b100059d90b0408270a900004c08f13a12a1d81dc0ce7150e10a231106382c2870a600071e78928d0638390a20008a21ff5792a496a96b0a209c00005f05e08f00089713205204c00004c5571053b302449f17e09c01e00c18612a1d227801f0200bd0bf1336060e10e52f731b90288407508f024,
0x51416e09b2532750130ea0ef38556896508d38856b1770ec71e7898d271912f1358497182ca37b0ce0bd0db0802c717605f00004003b2740c905d00400555710519351411413308f01316e0ea0ef08d1770637950ec71e2f50537b90790e30b60dd0860d305e00038138c51951a51d54e9569ed05d00400510538413316e05c44c02005e09b07407105c0000033813e693f1530ce3dc2c102007119e78317715a08d0f014e7890843e020a0710000033816ea9569ed04905207144244507400001302008b19e7880510420430632192f92509657e207100054e04903d07101302078317715821971e6f01c16f74911ed05e00011405e02009b05c00003902408a05208700c18003754705c0741d205f26a1910b00a102400008a05209909f0742700870870002740c905f07455703709c1805140b00bd0870a126c0e70b61741080a24911c1215a1c2456fd08700001a0830f70af0e93540a20000a01511e60a100078926905c0790d70e7a1c0b61a708700087012705527e0c9074087213769,
0x73f1bf1231695c84369c810f1fd98e05f00010902405e05605518300c1ae1af71e2569c810c3290f899105f0008400242d42d000c05e00003510903a0500041b706405c00001b01c3a103300910927303507703973f0590460471700551b103779020804d05900071a71c00902b05184016c07c1ac5be16924b03003103704c0581b057a2ba3321280539b805900010912a13a0241a42fd7643f50ce0c32770d20580009c802471d12303100010b11002400f1920300001700240550528401b10372d002b00071a7217291fe38c3993ab3af3b63bf50550807710e21c23700b00d2550ff05802b11800f03071f0811610f60590461d616a13b00f00007013f23e5650f616103102b97096b09802b0000fd11800f0300009569ed00a01701923e06106272284e2350c900106603005104605002451d9bc9ba56e00400505d06305c00c19351951a54705e44c0130202f85fd02400004016d0138990420432f905e00005c05e05f05c0000040051330630003812740c905d05f00400555709c193,
0x9414309e1917142280260003999ce00900b03c05000f17f3290052051434bf0638ff06d07f06c00000924216616906f07c20105605516c02819405f00003810908a0240550525b884028e03706c20808525905c00038c51951a70f9569ce9ed00a01a01922505905c05f04604756156513e07051d9bc0040051e556e06343d02001344f05900004b10903906403706600c1ae1af71e02020b20c13218921b07c24707000012613101f06600010902406400c2101ae71e45306400018310912002479005504d20806400038d39670f9569ce9ed04900a02705c05f00400551d9bc1e506356e43d02001344f05f00054e06105605512201325d24407a1b806200084001920116906f06100002710903905f0379305be22e02004c06106200c1ae0aa4af1e228405f0007549ce9ed0490191ac02016c04c13926a2113044af58569506200020c75402716a00c22e0201ae7090aa04c4af74f1896d10912829541900e016f09526c0610009569ce00a01910905f0518402012d406f20800c22e020,
0x43b602f26d05f00054e04002710903a05403c89519498d01358a9ea20504341b5cb01625d13323906f2e06071ec05e00002710903605105005c2080610050123b626d1239c803600002710903605c16616a20504205a98d0620053b626d9c803600005a71a05525927049108505a00006b07a8400be0552dd01419405c00002710903a05403c89619998d07201324610a71e2050432440165cb03600003810903908a05505202602903784011d06f7601744af27e20c03602e1192121d226a0f10260003e701910903704616603d07509027e58509d0a00ce0f70ad03600017f9ce08c0271091882ce00c05506b06f05e73f2080610364911f71a41d02862cb0260003995180091092730770260460470289bc0040051e50632421b057608520504f04232914c05c1430941911120b60e322800900000924200f16616920504207c12201316c05c00003803906403776007a20b20c58f02800000910905c0040059bc1e50631b02420f997e08505f02608206c5b8051055045205194329028,
0x771a07e2862741a402106f1920df1a076463602800000723a02402102c26b1a06361f20e10ea2a202100002171a0241ae07f02607c1f902713a1dd2fd27715a1f20e90210001b000f00957a2a209142c02700002216302403096b0581b00855792821542857640d202600002202420103106f03001900000100d00f23b0090000191090090030460470289bc02728120504f03602600c04900450d5551340fd00300010904919d89720001613323906f18d08514c14311a04900054e04901910903d16d0550120132ef2f307f03f06f9d818d0490005cb10903c1b701501620013323906f18d08514c14311a03600016616a02604205a19d01619916901307c2e502600071e01a24200410a50e3c506502700004b10903a05403c19907201301424610a71e20504f2e55cb01616b2390260001090269bc03600c00305105005c1930043b626d02f00300002710905e05c05f20589520004219498d01319341b0033b602f26d00300000300504010906325d60767b1ec00300005500f193,
0x99124d70377004112802800027602802700071a9970242012d471d02c1230231ac5be1bf42a03103002300071a71e0242070270230497035fd1e104b9c824998c25f1110230000d616000f23224904b00000f0090a413024f04900071a71c9ce1fba351301330235fd02300071a02402702870302b9c824998c99124d02700016000f1df02b00099727600f2920270009ce1fb17002400f05505213103728b7902081d224f42902200071a99702402b0590518401ac5be24a01903704c02702a7700280220531a063603607c03096b0581b00fb0190001f90240361543111402fd03600002400f0091f21f41400eb2770360000229eda1c04001a07e1631741b00f313a11005806f2fd0ce23a35769409724002200005200917407b1b002800002259571a71c1251282760412747039b802821e02606f07c1f902702c1a06362a399224e1104c01b013a35702700005703b1630240091ae27407f02713a2fd3013579922a30e902700016302400927428202715402700002403002607fa12026,
0x42a02697b0954af21e0554ca6d12a110c11033c02700001d9ce01a00f0f864002600000916f1a40e10e51f10230009ce22502400f0220510460231ac5be02004c26a2fd13a27a2844af21e2861a44990cb0eb1f202200071e7892250241a902300089606605202200022502400f02101900c2d41ae1af05605171e2569c810c0f832999101900095600a22502400f01905173f2012d42084541ac5be0201bf12342a43601c07349105218528616f1f901900004600906402100002400f1fc99119248001c0001830240092d005520145401900001b01c3a100127302400f03307703503973f02205104601902303704c02702b0285be79a00702a7700260216361a00531741b00581392ed00700015412a02400f1521b02860ee98c99121e31524d07f02600002400f0091f21f47642210e10ea42a2a32a253f02100071a12803b1ee02404170300721e02607c0366361a00df13c99124e00700000771a0510242862741a402142a0262f302c1a076463600700001c71e9ed1fb0246921b098c,
0x12702400f0091f727e1741b00775181aa4541001fc0191322335d329d1f61bc01900005b9ce01a02400f0099c80a744e44001900038c5192250070199bc0040051e506302200700003b03d00919d02600004304502400f20802300038138c51a51d54e6ea9569ed01a22502438444c01302044f02200004204304d9ce05105502400f00914942994485301d00003522502400f03901903702201e00c1ae1af02071e25604c1e202326c02601d56504713f06a59021b97b99109157996a98b53f67507c2ec35614602708511506750f02b0190000c70ee2a00cf2a19882a302700001701a05100f00928621e1964af02600001d02400f02711506750f0280560557c08b302a02b15c21642a02697b4ca6d157996b10c27c01d00000f08d1510c50e00e92a302b00001a02400f6d397b1c49694d802a00001d00f02802a21621e07642a84615d09502800001d05b15c02400f77a7c008d1510c542a0e00e92a33e06d333a1c402a00016d0522ec06917402602800001d02400f0850c70ee15c216,
0xf12701c12804659059b2be02100008c02101900002400f00902873f0190371ba0184913e70271a91aa71e08524b00d00d00089589604601800071a00d0240180461310321b421e07f21606e1a82e98931ad15f09500d00071aa1c02900d1741fc01813203223311e02a3e01bc22f07f21e16217a0dc1a401800071a97223d02a21e07f09d0e40d19901d109c02a00016216500929d0d109c02a00071a00d01827921e07f02a21626a0f10a81d109c0d10a001800006006e07c71a23d1ec5b502a00012c00d16301802a21e02b0f10a84af1d109c0d10a00180001540ce0090f79881e60bd0d229d02b0009ce00d4fd0d10d224c12b29d02a00001889313100d1630240327612164fd0d224c0180000510551700280005181cc1fb27302400f07727428e0468961260553e71b098c16024f57a9911b421e02771e21658f07f76189306e2e91d31791ec18c2a20270001fb02424d2511ae11702700071a1881cd02400902108c0552ce49171d1f752c09c5850bc0cb01905a25802c454019000,
0x8d143421a4a32c10710685d02b00003458a71a00e1e002402989702332ca4a02a00010757608402900002401932a01900002c39951871a27302458a0771b057632a08801902f2571561161810b70280000113816ea9459ed04001a05405002400f0091999ea01302101020501c10e27307750584607302741b1ca14308d145423427971a4a4e012d0100001630090851430c409c0eb01c0000106ea71a71c71e9ed04002400902320701c02714508d143421a4a32c10610797101000016e00909202700001a00f04e1061078a423f02100002c51871a1fb27302458a0771491b057632a01997e1f82200c409c0eb01c0000a56c602400f24e2520ae01900002400f00903803900d00c23c0190371ae1af7611ba71e2560210270466891de21689704c0550321b42be01c4915af2170ca0ac18f14899136f35814157a32000d00089502900f02e05527e1741190270695af20a02700002d0281d20f102702700002d02400f1322124af21e1d002800000f00926a2792160270000250401ba273,
0x26649698f0330000113816ea71e9459ed04001a05104602400f00919405c0131932072080c902c42702767c08d0d442302910032d12d97103400019802400f00901303202703301d1971491450d2034a4a32c02906b05c1fa08e0330000da02400f10058a32c02903400002400f20804d14319384008d0d442702932d08497b0890330005180240771b057697b98c24d2511169e603200005502400f00927020720804225904d64805c19308d1f709c04902c0d421342702932d0d612d97101400003a05403c05000919919d01401613301001000054e1ba1e500f0183ab3b603c65f04617826e27e97010401800003b03d02400f00901827402302601501613301002b25401c11527306750f03005104620804219401319302742714308d1510ce0d41b30310002e716302420504219901302741b14308d1510d41450e04272a303000016302402d05104620804201c01319401c00016302420504201c01319902d0000116ea71e9ed04001a02400f009206207044051199013021028027145,
0x10710685d02100029e01901c00055600b04700f51109a29e2a110797209601800051800f0771b057616001997e1f80832571e829e01400000f0090310180230100140045090c956600373401000000f00901401c0635095660c973400301400054e16302400927402b01c03010e07750502c00519d45320d1a001302702d05120867c08d1510d420f01c00001a00902d7c08462dd1a300542a2e602d00027301c03000001616302401c11527306750f02c05104620804219319401302742714308d1510ce0d41b302c0002e738101a1630240090230300731602050428a472e25465b4530a367702c00016305505202400920825905a08508d15111527306750f5af0e00e91c101316d1b342719b3fe2015fc20f02b00071e00f00901402b0635095660c973424201400000f00902c19d27401602b02b00002400f20d0331a001303402c03204805119302c00054e02400f00943772f2dd4ac0917343fe56650900520802714503400027303203200001602400f03419903306858b64804d19e,
0xf315b0af02100000b05405002400f9ea09401425418e20502111506750f07341b01319404a01832911b02717114724301400029f2a31e802700071a71c00b0240851431910eb01101319404a14c0b615058601832911b9719725030ab18102100010310797201800001171471a71c0bb00b0c30dc0ee5860e74480c607c02b01819402702c07f1c702101100007d1be02710610785d0270008c504702d07f1bb1365560185111e82a103010711b3290180002a39720ab03000004702c30e0801365560185111e82a102d10797209602d00002400f32932a0b711b2a30af25202d0005180240771b057601c3291e811211b2a302c0008c500b00f19a20707f0479441c6a4a1fc57602702b000970a4a02400f32909e24e0270003a1a4a02400f0771b00f918111232902100058a58b71e00b02400f72014917d01402101319404a1f825708385c1e82202430eb02701c1071039720140000fe00f2b204e10302700000b1c216b18b54431b1500dc0ee0830d21e830c1360d50eb01819402101c,
0x97001901900003a00b02400f02c04405105501d12914917d01504702b25702902d01832c12c97211e0150000440450d502400f0d10d21eb02932ca4a0290007140830d21e802d10757685d9880f702d00029e00f9740ba02d00000a01a0da16000f8a459f0f315b2380af02b00001519402400f02d9c802b01d19e985106a4a32c01500001a0fe00f0931068a423802d00019302400f04d20802c00005d00f02600003b00b03d00f1b602302601501613301402825418e02c05104654701400000b02400f20420504202c11506707307541b50f0132f319404a01832911b02717114608d19114302c00003e71a71c00b0240851431910eb01102a04a14c0b60e358601832911b97198849418102c0000c819401301102a00058a58b71e00b02400f72004420605114917d02102b04721a25707c02801324301801c1e80831461ea0e302800007d02402c0d50d21432430281be02a0280007140831e801c10757685d9880f702c0009449c801910710697102b00001a00b0fe16000f6828a4238,
0x1200001a16000f0030100fea4001100000300e12001000000200e00f23b00e00072200300d00071f00300b00071b00300700000f00923500700d9bc01000c01400b0043ab3b650c50d0c900384e0fd13426e55755589503c02f00300000b02400f01501902102320504201101319d16d01213301d00b00004d03a00f00901c0633b626d9c801300001600b02400f13301c18e01d20425401111506750f07341b01319404701832911b02717114724301100000b02400f2040852051431910eb01102a04714c0b60e301832911b9719720ab02701100005104605019302100003c16d05505202400f0090230132072f320804225907f08584c4ae79401d00003a02400f02c04445305105520520401d19401341b01c0001781e550d0fd13455501900058a58b71e00b02400f0260c90230630151bd5182f007703a1b057616002c98c12125124d31311601500001600b02400f13301520704405105514917d0280210190472571f80831e801c10785d972096015000944019107106971019000,
0x2400300700b00e01100c0060080090013b650d18213455502f03c05020400100001700100202400f00300700b00d01200c0060080090040052720218ff20407f03d03f00100038c51922522901000600801b0040051e50630220090009bc00600800002400f00900300700b00d00e01001101200c0380390060080371822728e005271616804621107f02102502ea1c2ba54b1d506921227f94e1d100600002400f00900b00e00c08c21045300800038c51922522902400f00300700b00d01001101b01e00a0378e005505206a00604c01f0201aa0781680812680ac013046a1c21200600000600800b01001100c1e201304827f174a1c1190f100600000802406600300700b00d01101220c71608124721b565767a1c07f21501300000a22522902400f00300700b01001100c2d22100524551d2a1c0131741190f127f20505b9c83290970f81aa0780e400a00022522902400f00b01100c16d1b205b06a9c804310d0a427a5ed97201300000c01000c00001700900700d00e1b9
]
private def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 466056) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal 12 12 4095 255 3529 58 0x98c0000194302018c40000043000004a000104300010400001001000dfc200013c700002420001bcf000000000000450001e27000000000000002002000072842b43645efadfda300fffffffb9f9fd00020000000100000037bffffdffff0010fffffffffff00000000000000000000080000400000000000000800d2080377000000005a07ffa5ffffffdfffffae4007fffffff7efc007fffffffffcc00000fffff9ffc00336000000080a0000dffffffffff80cffffffffc002bcffffffffc0000400300000000000000002200000a00000010000200440000000001080000001001080180007cff6cffffffe407e000000048025179fff7ffffff7df7b0000010000000000010040000246fffffffffffffbffffffffffffffdffff7f0fe0078a5fbffff1097f8fffffffffff7fe chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl)
    (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 466056 rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit 7 466056 rows
  apply hlift
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < 7 * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin 7) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < 7 * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ specs_g0, sp.1 < autsL_g0.length ∧ sp.2.1 < autsG_g0.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp spec_ok_g0 sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex autL_ok_g0 autG_ok_g0 specs_g0 (7 * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hF : ∀ cl ∈ baseF, validCl aExt cl := by
    intro cl hcl
    unfold baseF at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hRam cl h1).1 (hRam cl h1).2 hAgree
    · exact hSym cl h2
  have hL := hS aExt hF
  have hAll : ∀ cl ∈ filterMask 0x98c0000194302018c40000043000004a000104300010400001001000dfc200013c700002420001bcf000000000000450001e27000000000000002002000072842b43645efadfda300fffffffb9f9fd00020000000100000037bffffdffff0010fffffffffff00000000000000000000080000400000000000000800d2080377000000005a07ffa5ffffffdfffffae4007fffffff7efc007fffffffffcc00000fffff9ffc00336000000080a0000dffffffffff80cffffffffc002bcffffffffc0000400300000000000000002200000a00000010000200440000000001080000001001080180007cff6cffffffe407e000000048025179fff7ffffff7df7b0000010000000000010040000246fffffffffffffbffffffffffffffdffff7f0fe0078a5fbffff1097f8fffffffffff7fe baseF ++ seg2, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree 12 (filterMask 0x98c0000194302018c40000043000004a000104300010400001001000dfc200013c700002420001bcf000000000000450001e27000000000000002002000072842b43645efadfda300fffffffb9f9fd00020000000100000037bffffdffff0010fffffffffff00000000000000000000080000400000000000000800d2080377000000005a07ffa5ffffffdfffffae4007fffffff7efc007fffffffffcc00000fffff9ffc00336000000080a0000dffffffffff80cffffffffc002bcffffffffc0000400300000000000000002200000a00000010000200440000000001080000001001080180007cff6cffffffe407e000000048025179fff7ffffff7df7b0000010000000000010040000246fffffffffffffbffffffffffffffdffff7f0fe0078a5fbffff1097f8fffffffffff7fe baseF ++ seg2) with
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
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 w
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl := by
    intro a hF
    have l1 := h1 a hF
    have l2 := h2 a hF l1
    exact l2
  have hc := glue_all hS (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [HasClique, edgeBit] at hc
  exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
