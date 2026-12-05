import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Splits one gluing instance of the R(4,5) proof into consecutive segments of a single resolution
refutation. The clause list `baseF` is the CNF of the instance (Ramsey clauses and lex-leader symmetry clauses);
each hypothesis states that an explicit list of clauses follows from the previous ones; the last segment,
which derives the empty clause, is replayed in this file. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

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
[0,1,2,3,4,5,6]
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
(0,1,8),(0,2,8),(0,3,8),(0,4,8),(0,5,8),(0,6,8),(0,7,8)
]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 433344 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)
private def seg1 : List (Nat × Nat) := [
(0x908,0x30000),
(0x80608,0x8010000),
(0x80f08,0x10000),
(0x908,0x300000000),
(0x800000848,0x22000000000),
(0x450040000,0x800800000000),
(0x2411240000,0x200000000),
(0x2a0020000,0x400800000000),
(0x400000004280,0x202000000000),
(0x401400000000,0x8400000000000000),
(0x3c40291400000000,0x10000000008010005),
(0x140000481600000000,0x0),
(0x100002011000000000000,0x2000000000000000002030),
(0x908,0x100200000000),
(0x848,0x400200000000),
(0x608,0x800400000000),
(0x854000000000000,0x10000000008510005),
(0x10000102100000000,0x100000000000001030),
(0x2200260000,0x20000000000000000000000000000),
(0x4000000043004300,0x40000000000000),
(0x2002a4120000,0x0),
(0x4108c100000840,0x400000000000000),
(0x8c102120840,0x500000000000000),
(0x400250160000,0x20000000000000000010000000000),
(0x880000008800,0x4400000000000000),
(0xa02100008900,0x4400000000000000),
(0x8001a02100000000,0x4000000000000000),
(0xa02109000900,0x4400000000000000),
(0x400000000000448,0xc000000000000000),
(0x4220000,0x4800000000000000),
(0x400000004280,0x82000000000),
(0x201100000000,0x702000000000000),
(0x8100000000008980,0x400000000000000),
(0x500100000000,0xa000000000000),
(0x500100000948,0x2000000000000),
(0x80020000a0a20000,0x0),
(0x800000448,0xc00000000000),
(0x40140000,0x8400000000000000),
(0x448,0xc00000000000),
(0x500100000000,0x802000000000000),
(0x4004501400000000,0x8000000000000000),
(0x81008980,0x10000000),
(0x500100000908,0x42000000000000),
(0x4080648,0x1000000),
(0x4000448,0x40020000),
(0x400000004180,0x101000000000),
(0x848,0x40020000),
(0x908,0x10020000),
(0x400050010908,0x200000000),
(0x448,0xc000000000000000),
(0x608,0x500000000),
(0x400140110000,0x4000000000000000000000000000000000),
(0x4400440,0x801000000000),
(0x400000000000448,0x4002000000000000),
(0x6000600000000,0x10000000000000007),
(0x908,0x1002000000000000),
(0x40110000,0x400000000000000000000802000000000000),
(0x800000008900,0x40100000000),
(0x50140648,0x8000000000000000),
(0x800000008180,0x101000000000),
(0x4000000000004280,0x820000000000000),
(0x608,0x80040000),
(0x4000000050010908,0x2000000000000),
(0x41006100600000000,0x1002),
(0x2840,0x22000000000),
(0x8001000080210000,0x1000000000000000000000000000000000000000),
(0x448,0xc0000000),
(0x8180,0x101000000000),
(0x4000421000000000,0x60000000000000),
(0x440000000002448,0x4000000000000),
(0x400440040648,0x8000000000000000),
(0x80000000a800,0x108000000000),
(0x1004000050440000,0x20000000000000),
(0x2840,0x2200000),
(0x50010948,0x2000000000000),
(0x288,0x20040000),
(0x80000000a800,0x402000000000),
(0x800202028900,0x180100000),
(0x800080000200af08,0x4400100000000),
(0x1001102100000000,0x1000000000000000000000000000000000000000),
(0x8000000000008900,0x3000000000000),
(0x608,0x8004000000000000),
(0x10001600,0x8010000),
(0x800408048800,0x402000100000),
(0x908,0x3000000000000),
(0x848,0x4002000000000000),
(0x4001401100000000,0x4000000000000000000000000000000000),
(0x20000a0220448,0x4000000000000000),
(0x4000000000004180,0x3000000000000000),
(0x20402c40,0x10000),
(0x100000001440,0x801000000000),
(0x240000112400000000,0x11000000),
(0x40000512400000000,0x11004020),
(0xa081000000000000,0x40000000000008005),
(0x188,0x300000000000),
(0x10001600,0x1010000),
(0x288,0x2004000000000000),
(0x20000a0020688,0x4000000000000),
(0x188,0x3000000000000000),
(0x288,0x200400000000),
(0x509100000000,0x20000000000004003),
(0x90800080000000000000000,0x4010000000000000000),
(0x2000000000002840,0x4020000000000000),
(0x10001440,0x80100000),
(0x188,0x30000000),
(0x4006500600001640,0x1000800100000000),
(0x2040000000002c40,0x1000000000000),
(0x100000001600,0x10100000000),
(0x2a00200000688,0x4000000000000),
(0x44006400600000000,0x4002),
(0x204000002c40,0x100000000),
(0x1a00100000688,0x4000000000000),
(0xa00200020000,0x40080000),
(0x40000491600000000,0x49100000),
(0x5001500610068fe8,0x40000000000000002000000091002),
(0x9080000000000000000,0x200000000090a000000000000),
(0x2000200060000000000000000,0x100000000000000000000000000000),
(0x400600061640,0x20000000000000000000080090000),
(0x5001c006800617e8,0x2100000090000),
(0x5000510000001460,0x6203000000000),
(0x4080408000000000,0x200000000040a00000),
(0x2000200060000,0x20000000000000000000000000000),
(0x500400040000,0x80080000),
(0x5004000000040000,0x80080000),
(0x8100000000008980,0x1000000000000000),
(0x500400040000,0x20080000),
(0x6f001000617c8,0x80000000000000000000680090003),
(0x80020000a0820000,0x20000000000000),
(0x1000000000001600,0x101000000000000),
(0x5000502000001460,0x11000600000000),
(0x1000000000001420,0x90000000000000),
(0xd106f001a0161660,0x80000000000000011000610014003),
(0xf48,0x9001000000000000),
(0xa006000680008dc0,0x5001000000000000),
(0x40806080600000000,0x8020000),
(0x40106010600000000,0x1020000),
(0x4001400100000000,0x4000000000000000000000000000000000),
(0x1000000000001440,0x8010000000000000),
(0x4002500001160000,0x20000000000001000000280080000),
(0x4001401508140000,0x1000002000000000),
(0x100000001420,0x9000000000),
(0x2000020120000,0x1080000000000000),
(0x20000a0020f48,0x1001000000000000),
(0x128,0x7000000000000000),
(0xa002500400060000,0x80000),
(0xa002000080022840,0x4000000040000000),
(0x430040004300,0x10000),
(0x1041100000000000,0x30000000000),
(0x90400000000,0x10000000009010005),
(0x2000200020000,0x10000000000000000000000000000),
(0x8120,0x50000000000000),
(0x6809600000000,0x1000000000000000),
(0x2a00200000000,0x204000000000000),
(0x8120,0x5000000000),
(0x20006000600000000,0x80000000000000000000000000000),
(0x500000004200,0x82000000010),
(0x8000908,0x30000000),
(0x2a68200000000,0x4000000000000),
(0x8080c28,0x6000000000000000),
(0x20020000a4020000,0x4000000000000000),
(0x4000010440000,0x110000000000000),
(0x2216001200000000,0x0),
(0x50000000520500000000,0x0),
(0x810000008920,0x400000000000),
(0x608,0x5000000000000),
(0x5091000000000000,0x20000000000004003),
(0x1400000000001660,0x0),
(0x10001420,0x900000),
(0x10001420,0x8800000),
(0x8000000000f08,0x1000000000000),
(0x14001660,0x0),
(0x1041000000000000,0x20000000000001043),
(0x1041000000000000,0x200000000000000001043),
(0x1044000400000000,0x11000000000),
(0x10401444000000000000,0x4040000),
(0x8120,0x500000),
(0x40104100000908,0x2000000000000),
(0x4000000000000000000000000000010000,0x2000000000000000000000000000000000),
(0x800000000000000000000000000000000010000,0x400000000000000000000000000000000000000),
(0x2100010021,0x400000000000000000000000000000000000000),
(0x2200000026,0x20000000000000000000000000000),
(0x2000000428,0x800400000000),
(0x600020006,0x10000000000000000000000000000),
(0xa001,0x204000000000000),
(0x20000000000000000000000020000,0x10000000000000000000000000000),
(0x2000000060006,0x40000000000000000000000000000),
(0x8180,0x411000000000000),
(0x6080000,0x5000000000000),
(0x100010011,0x2000000000000000000000000000000000),
(0x4104400000000,0x102000000000000),
(0x6088021,0x1000000000000000000000000004000000000000),
(0x220026,0x10000000000000000000000000000),
(0x4500020097,0x100000010000000000000000000200218000),
(0x2000000128,0x100200000000),
(0x10000902100000000,0x2000000000000000000000000000000000009000),
(0x4000c400c4000000000000,0x8400000000),
(0x206c6852000000400,0x10000004600e18200),
(0x81a000000000,0x2010000000000a08200),
(0x40144000000000,0x111000000000000),
(0x440344000000188,0x0),
(0x1440,0x111000000000000),
(0x211422000040b3,0x8000000000000),
(0x4144001140114,0x0),
(0x19021000000000000,0x2000000000000000000000000000000000009000),
(0x3440000004400000,0x80000),
(0x220082000004a2,0x4000000000000),
(0x2952016c20b180400,0x1000a011800e18200),
(0x81a0000000000000,0x2010000000000a08200),
(0x1040000490400000000,0x4800),
(0x21420028200000000,0x8010000000000001800),
(0x400000006080000,0x8004000000000000),
(0x400004014,0x6000000000),
(0x5001,0xa000000000000),
(0x2a00200000000,0xc000000000000),
(0x104000000004124,0x40000000000000),
(0x6080000,0x8004000000000000),
(0x8000000580058,0x100000000000000),
(0x6080000,0x500000000),
(0x2120000,0x140000000000000),
(0x6020000,0x101000000000000),
(0x20206920000,0x0),
(0x400000844,0x22000000000),
(0x400000904,0x20100000000),
(0x206020000,0x10100000000),
(0x8100898000000000,0x1000000000000000),
(0x8000290200000000,0x1000103000000000),
(0x5800080058,0x200000),
(0x6080218,0x200800),
(0x1001000000005041,0x20000000000000),
(0x100004011,0x6000000000),
(0x4000000000124,0x50000000000000),
(0x108810100080018,0x2000000000000000001020101000010000),
(0x1400004814,0x2000000000),
(0x1000100000011,0x2000000000000000000000000000110000),
(0x104000004224904,0x0),
(0x1a08106080000,0x4000000000000),
(0x60800000008,0x3000008800),
(0x60800000000,0x5000000000000),
(0x40045014,0x1000000),
(0x400400005114,0x0),
(0x206020000,0x500000000),
(0x2c800000088,0x8000),
(0x1000000004011,0x60000000000000),
(0x2000006020000,0x5000000000000),
(0x602090c,0x1000000000000),
(0x400540054,0x2000000000),
(0x1000000210021,0x1000000000000000000000000000000000000000),
(0x2060200000000,0x5000000000000),
(0x20442800844,0x3000000000),
(0x1000000510051,0x20000000000000),
(0x1000000110011,0x8000000000000000000000000000000000),
(0x40800000008,0x3500008800),
(0x1000000001041,0x110000000000000),
(0x100005001,0xa00000000),
(0x520500000000,0x800000000000c0009000),
(0x2100210,0x60000000000000),
(0x6020000,0x801000000000000),
(0xa00200000000,0x4009000000000000),
(0x4004000000005114,0x0),
(0xa00200005114,0x9000000000000),
(0x1000904,0x4010000),
(0x602090c,0x100000000),
(0x84400045014,0x1200000),
(0x6020000,0x10100000000),
(0x80028100000,0xa000000000),
(0x100005001,0x800800000000),
(0x441045210,0x82000000000),
(0x80408540000,0x2000000000),
(0x9040608,0x3000000000000),
(0x1600,0x11100000000),
(0x800000608,0x80100000000),
(0x80409141600,0x100000000),
(0x409040000,0x20100000000),
(0x20000005200,0x800800000000),
(0x808200020000,0x4100000),
(0xa4125200,0x2900000000),
(0x2028200000000,0x820000000000000),
(0x2840000000000000,0x40200000),
(0x2800000528,0x100000000),
(0x2202821420,0x80100000000),
(0x140412028404120,0x2000000000000),
(0x1080000000009a8,0x0),
(0x408429144a10,0x100000004),
(0x9000000000e59,0x102000000000004),
(0x1000002810,0x402000000000),
(0x2840080000000000,0x402000000000),
(0x800000f08,0x100000000),
(0x5200000002000000,0x21200000),
(0x1080108,0x3000000000000),
(0x20000,0x10108010000),
(0x28200020000,0x20200000),
(0x608000000000000,0x10000000006090000),
(0x206020000,0x80100000000),
(0x2800a80200000000,0x800000000a0080802),
(0x100000049004900,0x2000000000000),
(0x100490000004900,0x2000000000000),
(0x100410000004908,0x2000000000000),
(0x2060200000000,0x801000000000000),
(0x2060200000000,0x101000000000000),
(0x1000000002011,0x1100000000000000),
(0x200020006000000000000,0x80000000000000000000000000000),
(0x8000000081800000000,0x10000000000010180000),
(0x285028008120,0x0),
(0x1000000002011,0xa0000000000000),
(0x1440040000000000,0x11000000000),
(0x2010000000002010,0x110000000000),
(0x180c180,0x80000),
(0x2010000000002010,0xa00000),
(0x2010000000002010,0x11000000),
(0x10809a8,0x0),
(0x1440100000000000,0x801000000000),
(0x420000005210,0x10000000000),
(0x2000200000000,0x101080100000000),
(0x1000000000000000000000000000000100000000,0x800000000000000000000000000000000000000),
(0x1100006011,0x2000000000),
(0x1000100000021,0x800000000000000000000000000000000000000),
(0x800000448,0x801000000000),
(0x100000000008900,0x411000000000000),
(0x800000448,0x11000000000),
(0x108000001a8,0x1000000000),
(0x2802200000000,0x50000000000000),
(0x1200160000,0x20000000000000000000000000000),
(0x1a8,0x13000000000000),
(0xa80000000000,0x4028000000000000),
(0x4080000000004380,0x1000000000000),
(0x10000000004210,0x60000000000000),
(0x4280,0x820000000000000),
(0x2800000528,0x1000000000),
(0x100005001,0x80200000000),
(0x1600,0x111000000000000),
(0x5200,0x2028000000000000),
(0x440344000000000,0x8000000000000),
(0x101,0x0),
(0x90e,0x10000000000000000000100010000),
(0x9080000,0x1002000000000000),
(0x10005200000000000000,0x800000000000c2000000),
(0x10021002100000000,0x2000000000000000000000000000000000000000),
(0x800280a2000000000000,0xa00000),
(0x2000000000602,0x101000000000000),
(0x20000000000128,0x1002000000000000),
(0x5001000000000000,0x200000000000000005003),
(0x409040000,0x40100000000),
(0x100601460000,0x2908290000),
(0xc000c0,0x3000000000),
(0x4408c400c0,0x2000000000),
(0x1021160629c60f18,0x2000000000000000000000000006002002191007),
(0x8001c0021201c0,0x0),
(0x5004100600060000,0x800080000),
(0x40000004c004c0,0x4000000000000),
(0x200000006100610,0x100000000000000),
(0x1a001000000000000,0x4000000000000a004),
(0x80400005bc400000000,0x40401080),
(0x4081000000000000,0x8000000000048810000),
(0x1040000000000000000014440000,0x404000000000000),
(0x80c1000000000000,0x8000000000008818040),
(0x200204020000,0x1040080000),
(0x440084406044600,0x20002800080004),
(0x10000000004210,0x820000000000000),
(0x89040000,0x2000000000902000000008004),
(0x5041000000000000,0x200000000000000001003),
(0x2000200060000000000000000,0x80000000000000000000000000000),
(0x5001000000000000,0x20000000000005003),
(0x1440064000000600,0x100000800000000),
(0x4280024000000e10,0x60002900000006),
(0x1040064608060e18,0x122002900080006),
(0x200061000000610,0x100000000000000),
(0x7800500488040608,0x80000),
(0x1001000601260f38,0x40000000000000002002900090007),
(0x4200420,0x880000000000000),
(0x100109060e260f38,0x60000000000000002002801080007),
(0x400062000000620,0x800000000000000),
(0x9000900,0x20100000000),
(0x3040204404c40000,0x4001000080000),
(0x29540000,0x2000000000902005000002004),
(0x413041000000000000,0x3000),
(0x2000200020000000000000000,0x80000000000000000000000000000),
(0x5041000000000000,0x20000000000001003),
(0x1440000006400600,0x100000000080000),
(0x1051210447c40700,0x40000000000000d02004000080007),
(0x1001002601060f38,0x40000000000000002000900290007),
(0x1040000490400000000,0x200000000000000000),
(0x7461092606100730,0x1001290007),
(0x100109260e060f38,0x40000000000000002000801290007),
(0x100092042800920,0x0),
(0x22002200200020000,0x200000000000200000),
(0x20000000000128,0x3000000000000000),
(0x20206820000,0x400000000),
(0x20026202206820814,0x100000000200000),
(0x80020000a02200000000,0x20200000),
(0x10045064000000000000,0x0),
(0x1000904,0x2010000),
(0x28082000000000000,0x10000000000000009080),
(0x400042800000,0x200400000000),
(0x212000006820814,0x1000000000000000),
(0x10040000506400000000,0x0),
(0x2000000000002810,0x1080000000000000),
(0x10040000106404080000,0x800200200000),
(0x6080000,0x800400000000),
(0x400004914,0x102000000000),
(0x100400040814,0x2081080002),
(0x8082000200000000,0x103000000000),
(0x22082208200000000,0x20800000),
(0x81409100000000,0x20000000000904003),
(0x1001100100000000,0x20000000000001003),
(0x8081000100000000,0x103000000000),
(0x504100000908,0x2000000000000),
(0x206020000,0x800400000000),
(0x40814,0x10800000),
(0x1900100000000,0xe002000000000),
(0x1808100000000,0x404000000000000),
(0x80818,0x10800000),
(0x4000000000814,0x480000000000000),
(0x5064000000000000,0x80000000000080049000),
(0x4000000000814,0xa0000000000000),
(0x18011801100000000,0x80100000),
(0x3420240004200000,0x1000000),
(0x81c,0x10810000),
(0x9080000000000000000,0x200000000080a010200000000),
(0x80c18100c900000000,0x41410000),
(0x2000218,0x91000000),
(0x3204106020000,0xa4000000000000),
(0x40800000418100000000,0x1010000),
(0xa002500400020000,0x90000),
(0x848000000000000,0x40000000000048480000),
(0x1000000818,0x400200000000),
(0x1a00100000000,0x204000000000000),
(0x2c00000020002c,0x10000),
(0x8000c9c18100000000,0x41410000),
(0x15401104220814,0x0),
(0x20400242204000000,0x10000000020200001),
(0x22422040004020000,0x10000000000200001),
(0x8002a0a2000000000000,0x0),
(0x402000026220000,0x0),
(0x100100000918,0x2050200000000),
(0x60800000000,0x10000000000090601),
(0x80020000a0a200000000,0x0),
(0x5004000000000000,0x80090000),
(0x2000000000000000006020000,0x4000000000000060400000000),
(0x9080000000000000000,0x2000000000102080a00000000),
(0x97808302020814,0x20000400800003),
(0x5041100100000000,0x2000000000),
(0x1041100100000a18,0x2002000000002),
(0xa18,0x902000000000),
(0x1100100000a18,0x102002000000002),
(0x104000049040000,0x2000000000000),
(0x41200100000000,0xa0002000000000),
(0xc1104100000918,0x2000000004),
(0x18000000000a18,0x20000000000000),
(0x5204500008040608,0x2000080000),
(0x1001100300060f18,0x22002000080002),
(0x41000100000b18,0x20302000000004),
(0x1000004210,0x82000000000),
(0x5021304306260618,0xa402001080002),
(0x5100344006004318,0x40c000001000004),
(0x904000000000000,0x10000000009010005),
(0x1003100100020e18,0x20002200090002),
(0x3100100060e18,0x1060002200080006),
(0xa003100100060e18,0x1000202000080004),
(0x3100101060f18,0x1020002200080006),
(0x8003100102060e18,0x1020202000080004),
(0xa18,0x9020000000000000),
(0x5000500000000000,0x8000000000000000d000),
(0x1002500500060f28,0x1000000080000),
(0xa000a00000000000,0x40080000),
(0x104000049040000,0x20000000000000),
(0xa006700105260f38,0x20000000000001029002200090007),
(0x6100105260f38,0x20000000000000029002200090007),
(0x1044000000040000,0x1100000),
(0x4210,0x60000000000000),
(0xa800800000000000,0x22000000000),
(0x60000001600060000,0x200000000000200000),
(0x2002500000020608,0x20000000000000004000200090000),
(0x60016000000060000,0x200000000000200000),
(0x62023502100060608,0x20000000000001000000200290000),
(0x2000000d38,0x400200000000),
(0x2000000738,0x200400000000),
(0x500100000000,0x20000000000005003),
(0x4022602000000000000,0x200000000000000000),
(0x80010000a08100000000,0x200000000000000000),
(0x5206500100000000,0x80000000000000000020400005003),
(0x504100000000,0x20000000000001003),
(0x2002000004020000,0x101000000200000),
(0x3026f02100060f30,0x80000000000000009000600291007),
(0xc180a9004910,0x200004),
(0x1026502100060f38,0x20000000000000009000200290007),
(0x8082000000020000,0x4300000),
(0xa026f02140060d30,0x80000000000001001000404218007),
(0xa002000000020000,0x10080000),
(0x2106200009040900,0x20000200200003),
(0x3106200001060b10,0x28000200290007),
(0x5286d02181060f10,0x2000000000080000000000000021020600210007),
(0x8106f00151040f20,0x80000000000000028000200010007),
(0x90000008904000000000000,0x8004),
(0x1044104400040000000,0x80000000000000008000),
(0x2100210,0x804000000000),
(0x84600060000,0x110100210000),
(0xa00200020000,0x10080000),
(0x5000a00200025000,0x80000),
(0x2a00200000000,0x4008000000000000),
(0x2a00200000448,0x4020000000000000),
(0x2a0020000,0x100800000000),
(0x904,0x2010000),
(0x904,0x4010000),
(0x200020904,0x100010000),
(0x8980,0x410000000000000),
(0x2000200000904,0x1800400000000),
(0x40124,0x22000000),
(0x2a00202080208,0x4000000000000),
(0x10011001100000000,0x800000000000000000000000000000000000),
(0x8000008180,0x41000000000),
(0x400000904,0x40100000000),
(0x6020000090c,0x1000000000000),
(0x30602a0010288,0x4000000000000),
(0x6148600020004,0x10000004040002),
(0x904,0x20100000000),
(0x8980,0x1018000000000000),
(0x2090c,0x1000000010000),
(0x41304100000188,0x0),
(0x410010000090c,0x2400200000002),
(0x4000000000124,0x2200000000000000),
(0x124,0x22000000),
(0x4000000000904,0x201000000000000),
(0x2000000020188,0x1010000010080000),
(0x948,0x2000200000000),
(0x1044924,0x0),
(0x110c100008120,0x10000000000000),
(0x602000000000000,0x10000000000000603),
(0x40284000000000,0x4020000000000000),
(0x8980,0x1010000000000000),
(0x40010000509100000000,0x0),
(0x41000010c100000000,0x10800000),
(0x90c,0x1000100000000),
(0x1420,0x90000000000000),
(0x1000100110000,0x6000000000000000000000000000000000),
(0x904,0x40100000000),
(0x402040200000000,0x10000000000000403),
(0x104000000000924,0x200000000000000),
(0x4000000001044,0x110000000000000),
(0x28200020000,0x20040000),
(0x40000c924,0x101000000000),
(0x40124,0x2400000),
(0x44800000000,0x40000000000044480000),
(0x2a0020188,0x101000000000),
(0x1024,0x20800000),
(0x1028100000,0x22000000000),
(0x28100000,0xa000000000),
(0x1204100008124,0x210000000000000),
(0x124,0x2200000000000000),
(0x80000000000a800,0x204000000000000),
(0x804000000000944,0x200000000000000),
(0x100,0x101000001010),
(0x2001304100000120,0x200001000000010),
(0x400000000000c8,0x2004000000000000),
(0x528,0x60010000),
(0x804000000000944,0x2000000000000),
(0x20020000241200000000,0x410),
(0x10081000008800,0x4402100000000000),
(0x4001400100000000,0x20000000000004003),
(0x1000000000001420,0x880000000000000),
(0x104108c100001c40,0x0),
(0x80000008900,0x101000000000),
(0x1a04100000924,0x202000000000000),
(0x1041808100001444,0x0),
(0x5100340004004188,0x4000000000000),
(0x280028000000000,0x20000000000000002280),
(0x5001a00302020000,0x90000),
(0x8980,0x10100000),
(0x2020000001202020000,0x202000100000),
(0x42000000529000000000,0x0),
(0x2080000029800000000,0x90),
(0x1000100010000,0x2000000000000000000000000000000000),
(0x40000000529100000000,0x201),
(0x284000000000,0x40200000),
(0x2000002820000,0x2004000000000000),
(0x904,0x201000000000000),
(0x140000081600000000,0x8020000),
(0xa002000200000448,0x402000000000),
(0x4088488800,0x402000000000),
(0x8000008280828,0x200000000000000),
(0x1000010410000,0x8208000000000000),
(0x520450000000,0x20000000),
(0x60a000000000000,0x10000000000000601),
(0x2000200000006,0x20000000000000000000000000000),
(0x4000602000000000000,0x8010000000000000000),
(0x8100000281800000000,0x20080000),
(0x1208124,0x4000000),
(0x9000000090c,0x200000000000),
(0x284000000000,0x4020000000000000),
(0x110018201900000000,0x20080000),
(0x10011061000000000000,0x600000),
(0x600060000000000,0x10000000000000601),
(0x840084000000000,0x20000000008420000),
(0x10010948,0x2000000020000),
(0x1001000010010000,0x6002000002000000),
(0x81000080c100000000,0x80400000),
(0x4000000000904,0x401000000000000),
(0x200061006100000,0x100000000000000),
(0x4200000052108980,0x0),
(0x4200000052900000,0x0),
(0x2000000128,0x300000000000),
(0x1002180000,0x200400000000),
(0x28000000a840,0x400000000000),
(0x402242200000000,0x4000000000000000),
(0x904,0x401000000000000),
(0x2104212000000000000,0x4002),
(0x2a02200000448,0x4000000000000000),
(0x880408008804,0x2000000),
(0x448000000400000,0xc0000000),
(0x2000a800,0x44000000),
(0x50004200,0x20200010),
(0x602000000020000,0x8010000),
(0x8180000000000000,0x41000000000),
(0x2000008120,0x24000000000),
(0x100000001044,0x820000000000),
(0x9cc,0x9200000000000000),
(0x8180,0x41000000000),
(0x1802100000000,0x50000000000000),
(0x810000008980,0x100000000000),
(0x5001000000000948,0x200000000),
(0x1420,0x900000),
(0x6000000020006,0x0),
(0x1001106100000000,0x200000000000000),
(0x2104010420006,0x200000000),
(0x2422000004020000,0x40000000),
(0x104000001444,0x800000000000),
(0x8022000000020000,0x500000),
(0x5200a00202020000,0x80000),
(0x1202100000428,0x6002100000000000),
(0x880000008944,0x220000000000000),
(0x242204020000,0x40000000),
(0x41004184,0x4000000),
(0x142000000020,0x8010),
(0x1042100000,0x804000000000),
(0x52001000,0x2020),
(0x2000000124,0x20100000000),
(0x8120,0x240000000000000),
(0x4020000242200000000,0x20200000),
(0x80400000854000000000000,0x50),
(0x40044800000000,0xd000000000000000),
(0x142000000020,0x90),
(0x100110011000000000000,0x1000000000000000000000000000000000000),
(0x2042200000000,0x4a00000000000000),
(0x14000000166000000000,0x0),
(0x12221200000124,0x0),
(0x40044800000000,0xc000000000000000),
(0x2000008120,0x101000000000),
(0x4120c1000000000000,0x2080),
(0x2200020026,0x0),
(0x888000000080888,0x4000000),
(0x20000060200000000,0x10000000000000601),
(0x180c1000080008080,0x50000000000010000000),
(0x60200000000,0x10000000000000603),
(0x400002000200018c,0x2000000000002020),
(0x42200000000,0x40000000000044220000),
(0x40014091000000000000,0x90),
(0x10001044,0x82000000),
(0x4100000000004184,0x400000000000000),
(0x8120,0x2400000),
(0x40220020000,0x400840000000),
(0x40015091000000000000,0x0),
(0x1021142080210000,0x10000000000000),
(0x1000080210000,0x240000000000000),
(0x12000000160000,0x40000000000000000000000000000),
(0x60a00000000,0x10000000000000601),
(0x8180c1000000810000,0x0),
(0x100818,0x40020000),
(0x200000000000a800,0x4400000000000000),
(0x8920,0x5010000000000000),
(0x100814,0x4800000),
(0x8100000081c,0x100000000),
(0x14081000000000000,0x4000000000000004480),
(0x4110c1000000000000,0x1080),
(0x480c48000000000000,0xc000000),
(0x413041000000000000,0x80000000000000000),
(0x69200000000,0x10000000000000203),
(0x60200020904,0x10000),
(0x2000008120,0x41000000000),
(0x1000000818,0x640000000000),
(0x1000000814,0x48000000000),
(0x808200020000,0x10100000),
(0x42240100036,0x28000),
(0x10000000000818,0x4002000000000000),
(0x2042200000000,0x90000000000000),
(0x1000142000000000,0x90000000000000),
(0x8000000000000000000000000100000000,0x4000000000000000000000000000000000),
(0x120612001c,0x900000010000),
(0x810081c,0x10000),
(0x814,0x48000000000),
(0x4001008100000000,0x410040000000000),
(0x48000004c800000000,0x480),
(0x2001a051000000000000,0x0),
(0x4200000142800000000,0x20000000000000000000),
(0x10000000000000000000000000000,0x4),
(0x10000000000000000000000000002,0x0),
(0x0,0x8000000000000000000000000a0000),
(0x0,0x8000000000000000000000000c0000),
(0x0,0x400000000000000000000000000a0000),
(0x0,0x400000000000000000000000000c0000),
(0x0,0x1000000000000000000000c00000000),
(0x0,0x1000000000000000000000a00000000),
(0x0,0x80000000000000000000000c00000000),
(0x0,0x80000000000000000000000a00000000),
(0x0,0x10000000000000000000a000000000000),
(0x0,0x10000000000000000000c000000000000),
(0x400000000000000000000000000000000000001,0x0),
(0x40000000000000000000000000000001,0x0),
(0x800000000000000000000000000001,0x0),
(0x100000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000,0x20),
(0x8000000000000000000000000000000000000,0x20),
(0x2000000000000000000000000000000000,0x10),
(0x100000000000000000000000000000000000,0x10),
(0x40000000000000000000000000000000,0x8),
(0x800000000000000000000000000000,0x8),
(0x0,0xc),
(0x0,0xa),
(0x10000000000000000000000000000,0x8),
(0x8001a021000000000000,0x20200000),
(0x81c,0x108100000000),
(0x814,0x4800000),
(0x814,0x480000000000000),
(0x106110010000,0x100000),
(0x60014404218,0x210000000000),
(0x4210000000000010,0x8040),
(0x1200000012c,0x100000000),
(0x146014000000,0x2000000),
(0x4011000000010000,0x84000000),
(0x10000104100000000,0x100000000010500000),
(0x520000000000,0x8000000000009000c200),
(0x918,0x64000000),
(0xa000a803000000000000,0x0),
(0x100000000000908,0x4002000000000000),
(0x400041014101000000000000,0x10100000000),
(0x3448000004400000,0x0),
(0x100000000000908,0x6400000000000000),
(0x2001002020010124,0x20000000000),
(0x1000080810000,0x410000000000000),
(0x4001000000810000,0x410000004000000),
(0x5041000010010000,0x20000),
(0x80c1000000810000,0x2000000),
(0x20002810,0xa00000),
(0x142204200908,0x0),
(0x4011000100000000,0x840000000000),
(0x210021a000000000000,0xa0000),
(0x180018000000000,0x100000000001900000),
(0x8000000890000000000,0x2000000000083000000),
(0x4217a08206020814,0x1),
(0x2400000024,0x20800000),
(0x1808100000000,0x1010000000000000),
(0x500100010948,0x20000),
(0x1002100000128,0x6000800000000000),
(0x81c,0xa100000000),
(0x68202020814,0x0),
(0x18800000000,0x20000000000021880000),
(0x2002a40200000000,0x10000000000000),
(0x4001418050010000,0x10000000000000),
(0x1001000010610000,0x10000000000000),
(0x20010000a01100000000,0x80100000),
(0x20000000240200000000,0x10000000000000403),
(0x10001465000000000000,0x600000),
(0x20020000ac5200000000,0xc000000),
(0x12c,0x510000),
(0x80206020814,0x900000000000),
(0x20412c4040810814,0x0),
(0x50010908,0x42000000000000),
(0x81c,0x80a000000000),
(0x4022000090c,0x2000010000),
(0x918,0x44020000),
(0x50000000520400000000,0x2040000),
(0x8000c200c200000000,0x420000),
(0x808182028a00000000,0x830a0000),
(0x569000000000,0x80000000000082009000),
(0x8001a0a1000000000000,0x0),
(0xcc00c000000044,0x100000000),
(0x918,0x4402000000000000),
(0x40814,0xa00000),
(0x428000000080,0x8040),
(0x2100000421a00000000,0x0),
(0x818,0x9080000000000000),
(0x421000000010,0x8040),
(0x2020000069200000000,0x0),
(0x440444044000000000000,0x40400000),
(0x2020000068200000000,0x480),
(0xa8005021000000000000,0x2000000002020c0001003),
(0x8002a1028100000000000000,0x210000000000),
(0x40144000000814,0x2080000000000000),
(0x202068200000814,0x0),
(0x1800000018,0x90000000),
(0x200020006,0x0),
(0x600660044000000000000,0x6000000000),
(0x2840000000000000,0x402000000000),
(0x0,0x402040200000),
(0x4001000000010814,0x400000084000000),
(0x28400000,0x402000000000),
(0x20002810,0x10800000),
(0x4001408100000000,0x1000840000000000),
(0x81c,0x80a0000000000000),
(0x41000010010000,0x2080000002000000),
(0x120000021600000000,0x2040000),
(0x428002000000,0x20200000),
(0x14200000,0x90000000000000),
(0x420000014220908,0x0),
(0x81c,0xa10000),
(0x600000016020908,0x0),
(0x90c,0x1000000010000),
(0x80000000814,0x840000000000),
(0xa04120010000,0x100000),
(0x20482048200000000,0x480),
(0x40810001091c,0x4020000),
(0xa04120010000,0x2000000),
(0xc0c100810000,0x0),
(0x81000000000081c,0x1000000000000),
(0x408000000180,0x41000000400),
(0x81c,0x1081000000000000),
(0x20010000a04100000000,0x80400000),
(0x30426a0c100000000,0x80400000),
(0xa80000000918,0x44000000),
(0x5200000000000000,0x8000000000009000c200),
(0x682000002020814,0x0),
(0x21a000000000000,0x800000000000801a8200),
(0x80010000a0a100000000,0x0),
(0x80000000a0a300000000,0x3),
(0x12005600000000000000,0x80000000000000000000),
(0x81c,0xa1000000000000),
(0x80000000a9a200000000,0x9020000),
(0x2004610000040040018,0x80000001000084000000),
(0x5600000000000000,0x80000000000082009000),
(0x818,0x908000000000),
(0x42005290000000000000,0x0),
(0x2005698000000000000,0x44080000),
(0x210421a000000000000,0x0),
(0x44800000000,0xc000000000000000),
(0x100012c,0x20800000),
(0x220426000000000000,0x4040000),
(0x4022622000000000000,0x0),
(0x41000030c100000000,0x0),
(0x4814,0x842000000000),
(0x1024000000000000,0x20800000000000000000),
(0x810000c08100000000,0xc0000000),
(0x402000024220000,0x4000000000000000),
(0x80810003081c,0x204000000),
(0x529000000000,0x200000000042200000),
(0x10000408100000000,0x4000000000044000480),
(0x8000814,0x92000000),
(0xa0a2000000000000,0x400000000000428040),
(0xa0a2000000000000,0x400000000000c0020000),
(0x14083081c,0x40204000000),
(0x10000a0010818,0x1080000000000000),
(0x120006000918,0x400220000000),
(0x220026,0x0),
(0x602529106080000,0x1000000060020001),
(0x4289028100000000,0x200000000),
(0x400000024408124,0x200000000000000),
(0x40000000539500000000,0x0),
(0x918,0x6400000000000000),
(0x504110010000,0x80000000),
(0xa002000000020818,0x10800000),
(0x144804400000,0x20000000),
(0x2001a01100000000,0x400000000000000),
(0x52001600085c,0x802080008000),
(0x40014200000081c,0x81000000000000),
(0x408100010000,0x20200000),
(0x2020692000000000000,0x0),
(0x800980098000000000000,0x9000000000),
(0x80000000f02100000000,0x20000000000001003),
(0x800206c6a12100000000,0x100000000084110014c3),
(0x600100000000000,0x2000800400000000),
(0x680504120010000,0x2000000402000000),
(0x809880298000000000000,0xb9000000000),
(0x18c5298000000000000,0x20000000b905a0c0000),
(0x2469a70652000081c,0x20008102124c8001),
(0x500400000000,0x2009000000000000),
(0x198000000880018,0x10000000),
(0x506110010000,0x0),
(0x502110010000,0x20000000),
(0x566400000000,0x80000000000090000000),
(0x600160800000000,0x2000000000000000),
(0x1102100000000,0x2080000000000000),
(0x142000000000,0x90000000000000),
(0x120216000000000000,0x2040000),
(0x2000000020014,0x8400000000000040),
(0x120016,0x0),
(0x14200400081c,0x810000),
(0xa002160806020000,0x0),
(0x100110210000091c,0xa2000200000000),
(0x2840502110010000,0x0),
(0x40284000000124,0x201000000000000),
(0x402000000000622,0x40000000000000),
(0x13a00100000216,0x0),
(0x2840520018000000,0x200000),
(0x8000000000218,0x60000000000000),
(0x108000000000108,0x10020000),
(0x108000000000108,0x30000),
(0x22800000738,0x0),
(0x2000000000212,0x60000000000000),
(0x200000212,0x14000000000),
(0x1001100100000000,0x1020000),
(0x6000000000036,0x40000000000000),
(0xa081000000000608,0x60000),
(0x2000000008332,0x40000000000000),
(0x2000000000602,0x801000000000000),
(0x200000212,0x6000000000),
(0x800000218,0x6000000000),
(0x14400000,0x10000000001450000000000000),
(0x14000040160000000000000000,0x400200000000),
(0x98000800980000000000000000,0x900000),
(0xa002000000000000,0x8000000000000a00a0000),
(0x100008000000002c5816000000,0x8000060c5082a89a8040),
(0x3a00300000616,0x104000000000000),
(0x108,0x300000030000),
(0x50040000000000000000,0x800000000500c00000000),
(0x80008900a0a200000000,0x9020000),
(0x108,0x3100200000000),
(0x1a08100000608,0x4000000000000),
(0x2080618,0x1000000),
(0x41004100000000,0x1020000),
(0x104121c309400722,0x800002000200800),
(0x10c0000070e,0x1000000000000),
(0x10800000108,0x3000000000000000),
(0x41010830410108,0x0),
(0x20c1285800000000,0x800000000000a0988841),
(0x90800000000,0x1002000000000000),
(0x1041000000010000,0x1020000),
(0x200000602,0x10100000000),
(0x618,0x21040000),
(0x8001000080010288,0x4000000040000),
(0x13c,0x0),
(0x800081200000,0x24200000000),
(0x608,0x50000),
(0x4100001849,0x200000000),
(0x10045064,0x0),
(0x808208061874,0x0),
(0x4445c,0x90000000),
(0x90800000000,0x30000),
(0x800280a2081c,0x100000000),
(0x1608,0x880100000000),
(0x1001000000005061,0x0),
(0x80648,0x1002000000010000),
(0x8000800280020000,0x1000000100010000),
(0x602,0x801000000000000),
(0x150010000,0x80200000000),
(0x4000000000016,0x9800000000000000),
(0x5000040810026,0x1800000000000000),
(0x806000008040636,0x1000000020000),
(0x110410000,0x10200000000),
(0x529000000000,0x800000000000c2000000),
(0x4000009080016,0x9000000000000000),
(0x4000000000036,0x140000000000000),
(0x244000c800000000,0x80000000000084482080),
(0x80008801880100000000,0x801),
(0x9001800100081628,0x804000600000000),
(0x8803a00109080616,0x4000000000000),
(0x1001000040811420,0x802000000000000),
(0x6818000000616,0x1001000000000000),
(0x20c1000000410000,0x40000),
(0x800089000000,0x100200000000),
(0x8480000,0x400200000000),
(0x1001100108480000,0x2000200000000),
(0x4080628,0x400000),
(0x80128000000000000,0x20000000000020202100),
(0x28000000285000000000,0x80000000000000000000),
(0x5091000000000000,0x8000000000000004801),
(0x28000000a85000000000,0x0),
(0x80218,0x80400000),
(0x100500410008521c,0x8020000400000000),
(0x4000041040000,0x42000000000000),
(0x8904880152011226,0x5000000600000000),
(0x1000040810000,0x820000000000000),
(0x400150910000,0x0),
(0x1200000010001244,0x80000000),
(0x8c8000000000000,0x80000000000080480880),
(0x200000422,0x480000000000),
(0x2440012800000000,0x800000000000a4682100),
(0x1420,0x9000000000),
(0x400541636,0x800010000000),
(0x218,0x90400000),
(0x400001024,0x208000000000),
(0x14001620,0x400000),
(0x40000000000062a,0x1060000000000000),
(0x9080000,0x100200000000),
(0x2000000000422,0x4800000000000000),
(0x2000000000212,0x140000000000000),
(0x602,0x101000000000000),
(0x848080000000000,0x400200000000),
(0x4000010440036,0x100000000000000),
(0x422,0x4800000000000000),
(0x4000051040436,0x800000000000000),
(0x4000000000016,0x1100000000000000),
(0x5000050010436,0x8800000000000000),
(0x200002012,0x110000000000),
(0x804580018000000000000,0x45000000000),
(0x80008100a1a100000000,0x101),
(0x14daa91c010000000000,0x1e54a88a0000),
(0xc48408100000000,0x80000000000088888841),
(0x900090000000000,0x10000000000000901),
(0x2d58a9a100000000,0x101480189941),
(0x4000000000036,0x4040000000000000),
(0x200200002412,0x10000000000),
(0x200002612,0x10400000000),
(0x4020c020c000000000,0x20800000),
(0x40004280,0x8200000),
(0x4000010440000,0x8010000000000000),
(0x212,0x140000000000000),
(0x4001000010012212,0x100000000020000),
(0x8001a00100000618,0x104000000000000),
(0x200002402,0x8400000000),
(0x6000000002636,0x8000000000000000),
(0x908000000000000,0x10020000),
(0x1001000109480000,0x2000200000000),
(0x1041000109080000,0x400200000000),
(0x4000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000),
(0x2000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000),
(0x2000000000000000000000000000000000000000,0x1000000000000000000000000020000000000000),
(0x1000000000000000000000000000000000000000,0x800000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000,0x400000000000000000000000000000000200000),
(0x40000000000000000000000001000000000000,0x20000000000000000000000000000000000000),
(0x40000000000000000000000000000000000000,0x20000000000000000000000020000000000000),
(0x20000000000000000000000000000000000000,0x10000000000000000000000000002000000000),
(0x20000000000000000000000000000100000000,0x10000000000000000000000000000000000000),
(0x10000000000000000000000000000000010000,0x8000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000,0x8000000000000000000000000000000200000),
(0x1000000000000000000010000000000000000,0x800000000000000000000000000000000000),
(0x400000000000000000000000000100000000,0x200000000000000000000000000000000000),
(0x400000000000000000000000000000000000,0x200000000000000000000000001000000000),
(0x8000000000000000000000000000000000,0x4000000000000000000000001000000000),
(0x100000000000000000000000000000000,0x80000000000000000000000800000000),
(0x100000000000000000000000100000000,0x80000000000000000000000000000000),
(0x80000000000000000000000000000000,0x40000000000000000000000000080000),
(0x80000000000000000000000000010000,0x40000000000000000000000000000000),
(0x2000000000000000000000100000000,0x1000000000000000000000000000000),
(0x1000000000000000000000000000000,0x800000000000000000000000080000),
(0x1000000000000000000000000010000,0x800000000000000000000000000000),
(0x80000000000000002000000000000,0x40000000000000000000000000000),
(0x40000000000000000000200000000,0x20000000000000000000000000000),
(0x40000000000000000000000000000,0x20000000000000000000400000000),
(0x10000000000000000000000000000000000,0x8000000000000000000010000000000000),
(0x20000000000000000000000000000,0x10000000000000000000000040000),
(0x200000000000000000000000000000010000,0x100000000000000000000000000000000000),
(0x800000000000000000000001000000000000,0x400000000000000000000000000000000000),
(0x200000000000000000000000000000000000,0x100000000000000000000000000000100000),
(0x10000000000000000000001000000000000,0x8000000000000000000000000000000000),
(0x4000000000000000000000000000000000,0x2000000000000000000000000000100000),
(0x200000000000000000001000000000000,0x100000000000000000000000000000000),
(0x4000000000000000001000000000000,0x2000000000000000000000000000000),
(0x100000000000020000000000000000,0x80000000000000000000000000000),
(0x80000000000000000000000000000,0x40000000000000004000000000000),
(0x0,0x90000000000000008),
(0x200020002,0x0),
(0x0,0x10108010000),
(0x100010011,0x0),
(0x2000200000002,0x20000000000000000000000000000),
(0x6000000020002,0x0),
(0x908,0x10),
(0x220022,0x0),
(0x120012,0x0),
(0x2840,0x4020000000000000),
(0x421000000000,0x60000000000000),
(0x16000000000012,0x0),
(0x26000000000022,0x0),
(0x6000600000002,0x0),
(0x2011000000002001,0x0),
(0x4011000000004001,0x0),
(0x1021000000001001,0x0),
(0x8021000000008001,0x0),
(0x11001100000001,0x0),
(0x21002100000001,0x0),
(0x40014001000000000000,0x8000000000000000000000000000000000),
(0x802100008001,0x0),
(0x4280,0x82000000000),
(0x102100001001,0x0),
(0x401100004001,0x0),
(0x1600000012,0x0),
(0x2600000022,0x0),
(0x80218001,0x0),
(0x50040000,0x800800000000),
(0x1440,0x80100000),
(0x1420,0x8800000),
(0x500400000000,0x80080000),
(0x500400000000,0x20080000),
(0x5004000000000000,0x80080000),
(0x1440,0x801000000000),
(0x4280,0x202000000000),
(0x2000000060002,0x40000000000000000000000000000),
(0x2200000022,0x20000000000000000000000000000),
(0x1000000004001,0x60000000000000),
(0xa00200000000,0x40080000),
(0x5001,0xa00000000),
(0xa002000000000000,0x10080000),
(0x808100000000,0x404000000000000),
(0x200000000,0x101080100000000),
(0x1000000002001,0x1100000000000000),
(0xa00100000000,0x204000000000000),
(0x2840000000000000,0x22000000000),
(0x60200000000,0x801000000000000),
(0x60200000000,0x101000000000000),
(0x9040000,0x40100000000),
(0x2810,0x1080000000000000),
(0x6020000,0x80100000000),
(0x608000000000000,0x50000000000000000),
(0x42100000,0x804000000000),
(0xa00200000000,0x4008000000000000),
(0x142000000000,0x90),
(0x814000000000000,0x4800000),
(0xa00200000000,0x10080000),
(0xa002000000000000,0x40080000000000000000),
(0x1420,0x880000000000000),
(0x448000000000000,0xc0000000),
(0x602000000000000,0x8010000),
(0x124,0x220000000000),
(0x8120,0x24000000000),
(0xa0020000,0x100800000000),
(0x428000000000,0x20200000),
(0x2810,0x10800000),
(0x1041000000000000,0x1020000),
(0x602,0x10100000000),
(0x50010000,0x80200000000),
(0x10410000,0x10200000000),
(0x422,0x480000000000),
(0x1024,0x208000000000),
(0x848000000000000,0x400200000000),
(0x4280,0x8200000),
(0x100000004200,0x82000000010),
(0xa0020000,0x400800000000),
(0x1001000000005041,0x0),
(0x5200000000000000,0x21200000),
(0x9040000,0x20100000000),
(0x144000000000,0x111000000000000),
(0x2000000004020000,0x101000000200000),
(0x200204000000,0x1040080000),
(0x10004200,0x20200010),
(0x40020020000,0x400840000000),
(0x2810,0xa00000),
(0x908,0x4402000000000000),
(0x100006000000,0x800480000000),
(0x212,0x14000000000),
(0x81200000,0x24200000000),
(0x204020000,0x402040080000),
(0x2000009040000,0x1010100000000),
(0x8002000000820000,0x4000010080000),
(0x1024,0xa004800000),
(0x4001008100000000,0x1000840000000000),
(0x500100000908,0x402000000000000),
(0xa00100000688,0x4000000000000),
(0xa0025001,0xc000000000000),
(0xa08106080000,0x4000000000000),
(0x410400000,0x801080000000),
(0xa002500400000000,0x90000),
(0x2060209040000,0x1000000000000),
(0x1440000000000000,0x11000000000),
(0x1440000000000000,0x801000000000),
(0x42128120,0x40000000000000),
(0x500100000948,0x20000),
(0x4000009080012,0x9000000000000000),
(0x5004a00200060000,0x80000),
(0x104428000000924,0x0),
(0x8800c00018,0x2090000000),
(0x2520000260000,0x2009000000000000),
(0x1001a08106000000,0x4000080000000),
(0x1440000006000010,0x81008042),
(0x4000000000000000000050040600,0x2000000000204000001010002),
(0x244020010918,0x42000000020000),
(0x10000002804a00000000900,0x200000411000200000004),
(0x21000000010001,0x0),
(0x40014001,0x0),
(0x20012001,0x0),
(0x10011001,0x0),
(0x80018001,0x0),
(0x42800000,0x2030000000000000),
(0x1,0x1020002),
(0x100010001,0x0),
(0x1000000010001,0x1000000000000000000000000000000000000000),
(0x2000000020002,0x40000000000000000000000000000),
(0x0,0x101080100000000),
(0x800,0x410000000001010),
(0x800200000000,0x100010180000),
(0x1000100000001,0x2000000000000000000000000000110000),
(0x4000000408,0x500008000),
(0x8002000000800000,0x4000010080000),
(0x948,0x2000000020000),
(0x19000000004801,0x2000000000000),
(0x100005041,0x200020000),
(0x6020814,0x1140000000200000),
(0x244020000918,0x42000000020000),
(0x134,0x2),
(0x22100000260e10,0x20000000000000000000000080002),
(0x100,0x204),
(0x92c,0x0),
(0x8000002680268,0x0),
(0x16080000,0x8801000000000000),
(0x1004000012001244,0x8000000000000000),
(0x400000004025c,0x100000090000000),
(0x100100005041,0x200000000),
(0x4000000001024,0x880000000000000),
(0x100005041,0x10200000000),
(0x8100800180025041,0x1000200010000),
(0x4000000005004,0x8008000000000000),
(0x4000000001044,0x8010000000000000),
(0x16000000,0x111000000000000),
(0x100001041,0x801000000000),
(0x1000000218,0x800400000000),
(0x10001064,0x2010000),
(0x60800080208,0x1000100010000),
(0x400001024,0x9000000000),
(0x400000018505c,0x8000000000000000),
(0x904000406020000,0x100000000),
(0x400001044,0x801000000000),
(0x904000000040000,0x2010000),
(0x890080000000,0x30000),
(0x1000000218,0x500000000),
(0x800089000000,0x300000000),
(0x80000090c0000,0x1000900000000),
(0x8090806020000,0x1000000000000),
(0x240024,0x220000000000),
(0x400040000,0x20102010000),
(0x41044,0x80100000),
(0x8001800280021041,0x100010400),
(0x10000000000218,0x8004000000000000),
(0x2080208,0x2004000000000000),
(0x8001128288009a01,0x0),
(0x2080208,0x500000000),
(0x1000000001259,0x8004000000000000),
(0x234,0x2),
(0x150010000,0x200800000000),
(0x40004101410100000000,0x101),
(0x80000000a9a300000000,0x801),
(0x8003808100002402,0x4000000000000),
(0x2080618,0x80000000),
(0x4104000410090000,0x240020000),
(0x6428000000022,0x2000000000000000),
(0x812c000000000000,0x400000000000600140),
(0x150010000,0x800800000000),
(0x1000050010000,0x2008000000000000),
(0x5000010410216,0x100000000000000),
(0x1000050010618,0x2100000000000000),
(0x8005000080a10814,0x0),
(0x200200002412,0x800000000000),
(0x4000008480436,0x6000000000000000),
(0x428,0xe00000000000),
(0x5000028490436,0x4000000000000000),
(0x409080012,0x900000000000),
(0x80218,0x600000),
(0x8001000080a10000,0x2000000000000000),
(0x500108080808,0x2000000000000),
(0x80000005100c263e,0x4800080001040),
(0x100450440000,0x800000000000),
(0x400000144400000000,0x80000000000090000000),
(0x8000a9a1000000000000,0x901),
(0x144400000000,0x80000000000090008040),
(0xa1a3544500000422,0x2000d0020941),
(0x1500109080000,0x42000000000000),
(0xa00024880000a40a,0x1004000000001000),
(0x8000a0a3090800000000,0xa0901),
(0x22632,0x80100000),
(0x40055005025c,0x800080000000),
(0x10001023e,0x10000000000000000000000000100),
(0x904060a,0x1000000000000),
(0x1004000008445234,0x0),
(0x804000009440212,0x0),
(0x4091400100001420,0x0),
(0x5294000000000000,0x20000000000030006000),
(0x418000000000,0x20000000000000006180),
(0x40000000529100000000,0x2010000),
(0x2041a00181200212,0xa0000000000000),
(0x1600,0x1110000),
(0x20602,0x8010000),
(0x1000109480000,0x2000200000000),
(0x4000041040036,0x40000000000000),
(0x1041800189082632,0x400400000000),
(0xc1808181800212,0x0),
(0x1041000189283602,0x8400000000),
(0x1408484016,0x0),
(0x409040000,0x100200000000),
(0x80000000a0a300000000,0x30000),
(0x80c2000081c82412,0x4000000000000),
(0x20602,0x1010000),
(0x4022602,0x200000),
(0x80010000063e,0x10000000000000000000000010100),
(0x880000006c102c,0x10000000100000),
(0x40000096442b6,0x0),
(0x1100002219,0x400000000),
(0x80010004023f,0x400102000000000000000000000000000030500)
]
private def seg2 : List (Nat × Nat) := [
(0x908,0x30000),
(0x80608,0x8010000),
(0x80f08,0x10000),
(0x908,0x300000000),
(0x800000848,0x22000000000),
(0x450040000,0x800800000000),
(0x2411240000,0x200000000),
(0x2a0020000,0x400800000000),
(0x400000004280,0x202000000000),
(0x401400000000,0x8400000000000000),
(0x3c40291400000000,0x10000000008010005),
(0x140000481600000000,0x0),
(0x908,0x100200000000),
(0x848,0x400200000000),
(0x608,0x800400000000),
(0x2200260000,0x20000000000000000000000000000),
(0x4000000043004300,0x40000000000000),
(0x2002a4120000,0x0),
(0x400250160000,0x20000000000000000010000000000),
(0x8001a02100000000,0x4000000000000000),
(0x400000000000448,0xc000000000000000),
(0x4220000,0x4800000000000000),
(0x400000004280,0x82000000000),
(0x8100000000008980,0x400000000000000),
(0x500100000000,0xa000000000000),
(0x500100000948,0x2000000000000),
(0x80020000a0a20000,0x0),
(0x40140000,0x8400000000000000),
(0x448,0xc00000000000),
(0x500100000000,0x802000000000000),
(0x81008980,0x10000000),
(0x4080648,0x1000000),
(0x4000448,0x40020000),
(0x848,0x40020000),
(0x908,0x10020000),
(0x448,0xc000000000000000),
(0x608,0x500000000),
(0x400140110000,0x4000000000000000000000000000000000),
(0x400000000000448,0x4002000000000000),
(0x6000600000000,0x10000000000000007),
(0x908,0x1002000000000000),
(0x800000008900,0x40100000000),
(0x50140648,0x8000000000000000),
(0x4000000000004280,0x820000000000000),
(0x608,0x80040000),
(0x4000000050010908,0x2000000000000),
(0x41006100600000000,0x1002),
(0x2840,0x22000000000),
(0x8001000080210000,0x1000000000000000000000000000000000000000),
(0x448,0xc0000000),
(0x4000421000000000,0x60000000000000),
(0x440000000002448,0x4000000000000),
(0x400440040648,0x8000000000000000),
(0x1004000050440000,0x20000000000000),
(0x2840,0x2200000),
(0x50010948,0x2000000000000),
(0x288,0x20040000),
(0x80000000a800,0x402000000000),
(0x800202028900,0x180100000),
(0x800080000200af08,0x4400100000000),
(0x1001102100000000,0x1000000000000000000000000000000000000000),
(0x608,0x8004000000000000),
(0x10001600,0x8010000),
(0x800408048800,0x402000100000),
(0x908,0x3000000000000),
(0x848,0x4002000000000000),
(0x4001401100000000,0x4000000000000000000000000000000000),
(0x20402c40,0x10000),
(0x100000001440,0x801000000000),
(0x40000512400000000,0x11004020),
(0xa081000000000000,0x40000000000008005),
(0x188,0x300000000000),
(0x10001600,0x1010000),
(0x288,0x2004000000000000),
(0x188,0x3000000000000000),
(0x288,0x200400000000),
(0x509100000000,0x20000000000004003),
(0x2000000000002840,0x4020000000000000),
(0x10001440,0x80100000),
(0x188,0x30000000),
(0x4006500600001640,0x1000800100000000),
(0x2040000000002c40,0x1000000000000),
(0x100000001600,0x10100000000),
(0x2a00200000688,0x4000000000000),
(0x44006400600000000,0x4002),
(0x204000002c40,0x100000000),
(0x1a00100000688,0x4000000000000),
(0xa00200020000,0x40080000),
(0x40000491600000000,0x49100000),
(0x5001500610068fe8,0x40000000000000002000000091002),
(0x9080000000000000000,0x200000000090a000000000000),
(0x2000200060000000000000000,0x100000000000000000000000000000),
(0x400600061640,0x20000000000000000000080090000),
(0x5001c006800617e8,0x2100000090000),
(0x5000510000001460,0x6203000000000),
(0x4080408000000000,0x200000000040a00000),
(0x2000200060000,0x20000000000000000000000000000),
(0x500400040000,0x80080000),
(0x5004000000040000,0x80080000),
(0x8100000000008980,0x1000000000000000),
(0x500400040000,0x20080000),
(0x6f001000617c8,0x80000000000000000000680090003),
(0x80020000a0820000,0x20000000000000),
(0x1000000000001600,0x101000000000000),
(0x1000000000001420,0x90000000000000),
(0xd106f001a0161660,0x80000000000000011000610014003),
(0xf48,0x9001000000000000),
(0xa006000680008dc0,0x5001000000000000),
(0x40806080600000000,0x8020000),
(0x1000000000001440,0x8010000000000000),
(0x4002500001160000,0x20000000000001000000280080000),
(0x2000020120000,0x1080000000000000),
(0xa002500400060000,0x80000),
(0xa002000080022840,0x4000000040000000),
(0x430040004300,0x10000),
(0x90400000000,0x10000000009010005),
(0x2000200020000,0x10000000000000000000000000000),
(0x8120,0x50000000000000),
(0x6809600000000,0x1000000000000000),
(0x8120,0x5000000000),
(0x20006000600000000,0x80000000000000000000000000000),
(0x8000908,0x30000000),
(0x4000010440000,0x110000000000000),
(0x2216001200000000,0x0),
(0x50000000520500000000,0x0),
(0x608,0x5000000000000),
(0x5091000000000000,0x20000000000004003),
(0x1400000000001660,0x0),
(0x10001420,0x8800000),
(0x8000000000f08,0x1000000000000),
(0x14001660,0x0),
(0x1041000000000000,0x20000000000001043),
(0x1041000000000000,0x200000000000000001043),
(0x1044000400000000,0x11000000000),
(0x10401444000000000000,0x4040000),
(0x40104100000908,0x2000000000000),
(0x4000000000000000000000000000010000,0x2000000000000000000000000000000000),
(0x800000000000000000000000000000000010000,0x400000000000000000000000000000000000000),
(0x2100010021,0x400000000000000000000000000000000000000),
(0x2000000428,0x800400000000),
(0xa001,0x204000000000000),
(0x20000000000000000000000020000,0x10000000000000000000000000000),
(0x6080000,0x5000000000000),
(0x100010011,0x2000000000000000000000000000000000),
(0x6088021,0x1000000000000000000000000004000000000000),
(0x10000902100000000,0x2000000000000000000000000000000000009000),
(0x4000c400c4000000000000,0x8400000000),
(0x206c6852000000400,0x10000004600e18200),
(0x81a000000000,0x2010000000000a08200),
(0x1440,0x111000000000000),
(0x19021000000000000,0x2000000000000000000000000000000000009000),
(0x3440000004400000,0x80000),
(0x220082000004a2,0x4000000000000),
(0x2952016c20b180400,0x1000a011800e18200),
(0x81a0000000000000,0x2010000000000a08200),
(0x1040000490400000000,0x4800),
(0x21420028200000000,0x8010000000000001800),
(0x400004014,0x6000000000),
(0x5001,0xa000000000000),
(0x2a00200000000,0xc000000000000),
(0x6080000,0x8004000000000000),
(0x8000000580058,0x100000000000000),
(0x6080000,0x500000000),
(0x2120000,0x140000000000000),
(0x6020000,0x101000000000000),
(0x20206920000,0x0),
(0x400000844,0x22000000000),
(0x206020000,0x10100000000),
(0x8100898000000000,0x1000000000000000),
(0x8000290200000000,0x1000103000000000),
(0x5800080058,0x200000),
(0x6080218,0x200800),
(0x1001000000005041,0x20000000000000),
(0x100004011,0x6000000000),
(0x108810100080018,0x2000000000000000001020101000010000),
(0x1400004814,0x2000000000),
(0x1000100000011,0x2000000000000000000000000000110000),
(0x104000004224904,0x0),
(0x60800000008,0x3000008800),
(0x60800000000,0x5000000000000),
(0x40045014,0x1000000),
(0x206020000,0x500000000),
(0x2c800000088,0x8000),
(0x1000000004011,0x60000000000000),
(0x2000006020000,0x5000000000000),
(0x400540054,0x2000000000),
(0x1000000210021,0x1000000000000000000000000000000000000000),
(0x2060200000000,0x5000000000000),
(0x1000000510051,0x20000000000000),
(0x1000000110011,0x8000000000000000000000000000000000),
(0x1000000001041,0x110000000000000),
(0x100005001,0xa00000000),
(0x520500000000,0x800000000000c0009000),
(0x2100210,0x60000000000000),
(0x6020000,0x801000000000000),
(0xa00200000000,0x4009000000000000),
(0x6020000,0x10100000000),
(0x80028100000,0xa000000000),
(0x100005001,0x800800000000),
(0x80408540000,0x2000000000),
(0x9040608,0x3000000000000),
(0x1600,0x11100000000),
(0x800000608,0x80100000000),
(0x80409141600,0x100000000),
(0x409040000,0x20100000000),
(0x20000005200,0x800800000000),
(0x808200020000,0x4100000),
(0xa4125200,0x2900000000),
(0x2028200000000,0x820000000000000),
(0x2840000000000000,0x40200000),
(0x2202821420,0x80100000000),
(0x408429144a10,0x100000004),
(0x9000000000e59,0x102000000000004),
(0x1000002810,0x402000000000),
(0x2840080000000000,0x402000000000),
(0x800000f08,0x100000000),
(0x5200000002000000,0x21200000),
(0x20000,0x10108010000),
(0x28200020000,0x20200000),
(0x608000000000000,0x10000000006090000),
(0x206020000,0x80100000000),
(0x2800a80200000000,0x800000000a0080802),
(0x100410000004908,0x2000000000000),
(0x2060200000000,0x801000000000000),
(0x2060200000000,0x101000000000000),
(0x1000000002011,0x1100000000000000),
(0x200020006000000000000,0x80000000000000000000000000000),
(0x8000000081800000000,0x10000000000010180000),
(0x1000000002011,0xa0000000000000),
(0x1440040000000000,0x11000000000),
(0x2010000000002010,0x110000000000),
(0x2010000000002010,0xa00000),
(0x2010000000002010,0x11000000),
(0x10809a8,0x0),
(0x1440100000000000,0x801000000000),
(0x420000005210,0x10000000000),
(0x2000200000000,0x101080100000000),
(0x1000000000000000000000000000000100000000,0x800000000000000000000000000000000000000),
(0x1100006011,0x2000000000),
(0x1000100000021,0x800000000000000000000000000000000000000),
(0x800000448,0x801000000000),
(0x800000448,0x11000000000),
(0x2802200000000,0x50000000000000),
(0x1200160000,0x20000000000000000000000000000),
(0xa80000000000,0x4028000000000000),
(0x4080000000004380,0x1000000000000),
(0x4280,0x820000000000000),
(0x100005001,0x80200000000),
(0x5200,0x2028000000000000),
(0x440344000000000,0x8000000000000),
(0x101,0x0),
(0x9080000,0x1002000000000000),
(0x10021002100000000,0x2000000000000000000000000000000000000000),
(0x5001000000000000,0x200000000000000005003),
(0x409040000,0x40100000000),
(0x100601460000,0x2908290000),
(0xc000c0,0x3000000000),
(0x4408c400c0,0x2000000000),
(0x1021160629c60f18,0x2000000000000000000000000006002002191007),
(0x8001c0021201c0,0x0),
(0x5004100600060000,0x800080000),
(0x40000004c004c0,0x4000000000000),
(0x1a001000000000000,0x4000000000000a004),
(0x80400005bc400000000,0x40401080),
(0x4081000000000000,0x8000000000048810000),
(0x1040000000000000000014440000,0x404000000000000),
(0x200204020000,0x1040080000),
(0x440084406044600,0x20002800080004),
(0x10000000004210,0x820000000000000),
(0x89040000,0x2000000000902000000008004),
(0x5041000000000000,0x200000000000000001003),
(0x2000200060000000000000000,0x80000000000000000000000000000),
(0x5001000000000000,0x20000000000005003),
(0x1440064000000600,0x100000800000000),
(0x4280024000000e10,0x60002900000006),
(0x1040064608060e18,0x122002900080006),
(0x7800500488040608,0x80000),
(0x1001000601260f38,0x40000000000000002002900090007),
(0x4200420,0x880000000000000),
(0x100109060e260f38,0x60000000000000002002801080007),
(0x9000900,0x20100000000),
(0x3040204404c40000,0x4001000080000),
(0x29540000,0x2000000000902005000002004),
(0x413041000000000000,0x3000),
(0x2000200020000000000000000,0x80000000000000000000000000000),
(0x5041000000000000,0x20000000000001003),
(0x1440000006400600,0x100000000080000),
(0x1051210447c40700,0x40000000000000d02004000080007),
(0x1001002601060f38,0x40000000000000002000900290007),
(0x7461092606100730,0x1001290007),
(0x100109260e060f38,0x40000000000000002000801290007),
(0x100092042800920,0x0),
(0x22002200200020000,0x200000000000200000),
(0x20000000000128,0x3000000000000000),
(0x20206820000,0x400000000),
(0x20026202206820814,0x100000000200000),
(0x80020000a02200000000,0x20200000),
(0x10045064000000000000,0x0),
(0x28082000000000000,0x10000000000000009080),
(0x212000006820814,0x1000000000000000),
(0x10040000506400000000,0x0),
(0x2000000000002810,0x1080000000000000),
(0x10040000106404080000,0x800200200000),
(0x6080000,0x800400000000),
(0x400004914,0x102000000000),
(0x8082000200000000,0x103000000000),
(0x22082208200000000,0x20800000),
(0x81409100000000,0x20000000000904003),
(0x1001100100000000,0x20000000000001003),
(0x8081000100000000,0x103000000000),
(0x504100000908,0x2000000000000),
(0x206020000,0x800400000000),
(0x40814,0x10800000),
(0x1900100000000,0xe002000000000),
(0x1808100000000,0x404000000000000),
(0x80818,0x10800000),
(0x4000000000814,0x480000000000000),
(0x5064000000000000,0x80000000000080049000),
(0x4000000000814,0xa0000000000000),
(0x81c,0x10810000),
(0x80c18100c900000000,0x41410000),
(0x3204106020000,0xa4000000000000),
(0x40800000418100000000,0x1010000),
(0xa002500400020000,0x90000),
(0x848000000000000,0x40000000000048480000),
(0x1000000818,0x400200000000),
(0x1a00100000000,0x204000000000000),
(0x2c00000020002c,0x10000),
(0x8000c9c18100000000,0x41410000),
(0x15401104220814,0x0),
(0x20400242204000000,0x10000000020200001),
(0x22422040004020000,0x10000000000200001),
(0x8002a0a2000000000000,0x0),
(0x402000026220000,0x0),
(0x100100000918,0x2050200000000),
(0x80020000a0a200000000,0x0),
(0x5004000000000000,0x80090000),
(0x2000000000000000006020000,0x4000000000000060400000000),
(0x97808302020814,0x20000400800003),
(0x5041100100000000,0x2000000000),
(0x1041100100000a18,0x2002000000002),
(0xa18,0x902000000000),
(0x1100100000a18,0x102002000000002),
(0x104000049040000,0x2000000000000),
(0x41200100000000,0xa0002000000000),
(0xc1104100000918,0x2000000004),
(0x18000000000a18,0x20000000000000),
(0x5204500008040608,0x2000080000),
(0x1001100300060f18,0x22002000080002),
(0x41000100000b18,0x20302000000004),
(0x1000004210,0x82000000000),
(0x5021304306260618,0xa402001080002),
(0x5100344006004318,0x40c000001000004),
(0x904000000000000,0x10000000009010005),
(0x1003100100020e18,0x20002200090002),
(0x3100100060e18,0x1060002200080006),
(0xa003100100060e18,0x1000202000080004),
(0x3100101060f18,0x1020002200080006),
(0x8003100102060e18,0x1020202000080004),
(0xa18,0x9020000000000000),
(0x5000500000000000,0x8000000000000000d000),
(0xa000a00000000000,0x40080000),
(0x104000049040000,0x20000000000000),
(0xa006700105260f38,0x20000000000001029002200090007),
(0x6100105260f38,0x20000000000000029002200090007),
(0x1044000000040000,0x1100000),
(0x4210,0x60000000000000),
(0xa800800000000000,0x22000000000),
(0x60000001600060000,0x200000000000200000),
(0x2002500000020608,0x20000000000000004000200090000),
(0x60016000000060000,0x200000000000200000),
(0x62023502100060608,0x20000000000001000000200290000),
(0x2000000d38,0x400200000000),
(0x500100000000,0x20000000000005003),
(0x80010000a08100000000,0x200000000000000000),
(0x504100000000,0x20000000000001003),
(0x2002000004020000,0x101000000200000),
(0x8082000000020000,0x4300000),
(0xa002000000020000,0x10080000),
(0x84600060000,0x110100210000),
(0xa00200020000,0x10080000),
(0x5000a00200025000,0x80000),
(0x2a00200000000,0x4008000000000000),
(0x2a00200000448,0x4020000000000000),
(0x2a0020000,0x100800000000),
(0x904,0x2010000),
(0x904,0x4010000),
(0x200020904,0x100010000),
(0x8980,0x410000000000000),
(0x2a00202080208,0x4000000000000),
(0x10011001100000000,0x800000000000000000000000000000000000),
(0x8000008180,0x41000000000),
(0x904,0x20100000000),
(0x2090c,0x1000000010000),
(0x41304100000188,0x0),
(0x410010000090c,0x2400200000002),
(0x40010000509100000000,0x0),
(0x41000010c100000000,0x10800000),
(0x90c,0x1000100000000),
(0x1420,0x90000000000000),
(0x904,0x40100000000),
(0x402040200000000,0x10000000000000403),
(0x4000000001044,0x110000000000000),
(0x28200020000,0x20040000),
(0x44800000000,0x40000000000044480000),
(0x1024,0x20800000),
(0x28100000,0xa000000000),
(0x80000000000a800,0x204000000000000),
(0x804000000000944,0x200000000000000),
(0x400000000000c8,0x2004000000000000),
(0x528,0x60010000),
(0x804000000000944,0x2000000000000),
(0x4001400100000000,0x20000000000004003),
(0x1000000000001420,0x880000000000000),
(0x80000008900,0x101000000000),
(0x5100340004004188,0x4000000000000),
(0x5001a00302020000,0x90000),
(0x2020000001202020000,0x202000100000),
(0x42000000529000000000,0x0),
(0x2080000029800000000,0x90),
(0x1000100010000,0x2000000000000000000000000000000000),
(0x40000000529100000000,0x201),
(0x284000000000,0x40200000),
(0x2000002820000,0x2004000000000000),
(0x140000081600000000,0x8020000),
(0xa002000200000448,0x402000000000),
(0x520450000000,0x20000000),
(0x8100000281800000000,0x20080000),
(0x9000000090c,0x200000000000),
(0x284000000000,0x4020000000000000),
(0x81000080c100000000,0x80400000),
(0x2000000128,0x300000000000),
(0x2000a800,0x44000000),
(0x602000000020000,0x8010000),
(0x8180000000000000,0x41000000000),
(0x100000001044,0x820000000000),
(0x9cc,0x9200000000000000),
(0x1802100000000,0x50000000000000),
(0x810000008980,0x100000000000),
(0x5001000000000948,0x200000000),
(0x1420,0x900000),
(0x6000000020006,0x0),
(0x2422000004020000,0x40000000),
(0x104000001444,0x800000000000),
(0x8022000000020000,0x500000),
(0x5200a00202020000,0x80000),
(0x1202100000428,0x6002100000000000),
(0x242204020000,0x40000000),
(0x41004184,0x4000000),
(0x1042100000,0x804000000000),
(0x8120,0x240000000000000),
(0x4020000242200000000,0x20200000),
(0x100110011000000000000,0x1000000000000000000000000000000000000),
(0x14000000166000000000,0x0),
(0x2000008120,0x101000000000),
(0x888000000080888,0x4000000),
(0x60200000000,0x10000000000000603),
(0x40014091000000000000,0x90),
(0x10001044,0x82000000),
(0x8120,0x2400000),
(0x40220020000,0x400840000000),
(0x40015091000000000000,0x0),
(0x1021142080210000,0x10000000000000),
(0x1000080210000,0x240000000000000),
(0x12000000160000,0x40000000000000000000000000000),
(0x8180c1000000810000,0x0),
(0x100818,0x40020000),
(0x200000000000a800,0x4400000000000000),
(0x8920,0x5010000000000000),
(0x8100000081c,0x100000000),
(0x14081000000000000,0x4000000000000004480),
(0x4110c1000000000000,0x1080),
(0x413041000000000000,0x80000000000000000),
(0x69200000000,0x10000000000000203),
(0x60200020904,0x10000),
(0x1000000818,0x640000000000),
(0x1000000814,0x48000000000),
(0x808200020000,0x10100000),
(0x10000000000818,0x4002000000000000),
(0x8000000000000000000000000100000000,0x4000000000000000000000000000000000),
(0x120612001c,0x900000010000),
(0x810081c,0x10000),
(0x814,0x48000000000),
(0x4001008100000000,0x410040000000000),
(0x48000004c800000000,0x480),
(0x2001a051000000000000,0x0),
(0x10000000000000000000000000000,0x4),
(0x10000000000000000000000000002,0x0),
(0x0,0x8000000000000000000000000a0000),
(0x0,0x8000000000000000000000000c0000),
(0x0,0x400000000000000000000000000c0000),
(0x0,0x1000000000000000000000c00000000),
(0x0,0x1000000000000000000000a00000000),
(0x0,0x80000000000000000000000c00000000),
(0x0,0x80000000000000000000000a00000000),
(0x0,0x10000000000000000000a000000000000),
(0x0,0x10000000000000000000c000000000000),
(0x400000000000000000000000000000000000001,0x0),
(0x40000000000000000000000000000001,0x0),
(0x800000000000000000000000000001,0x0),
(0x100000000000000000000000000000000001,0x0),
(0x2000000000000000000000000000000001,0x0),
(0x400000000000000000000000000000000000000,0x20),
(0x8000000000000000000000000000000000000,0x20),
(0x2000000000000000000000000000000000,0x10),
(0x100000000000000000000000000000000000,0x10),
(0x0,0xc),
(0x0,0xa),
(0x8001a021000000000000,0x20200000),
(0x81c,0x108100000000),
(0x814,0x4800000),
(0x814,0x480000000000000),
(0x60014404218,0x210000000000),
(0x146014000000,0x2000000),
(0x4011000000010000,0x84000000),
(0x520000000000,0x8000000000009000c200),
(0x918,0x64000000),
(0xa000a803000000000000,0x0),
(0x100000000000908,0x4002000000000000),
(0x400041014101000000000000,0x10100000000),
(0x3448000004400000,0x0),
(0x1000080810000,0x410000000000000),
(0x4001000000810000,0x410000004000000),
(0x5041000010010000,0x20000),
(0x80c1000000810000,0x2000000),
(0x20002810,0xa00000),
(0x4011000100000000,0x840000000000),
(0x4217a08206020814,0x1),
(0x1808100000000,0x1010000000000000),
(0x81c,0xa100000000),
(0x68202020814,0x0),
(0x2002a40200000000,0x10000000000000),
(0x4001418050010000,0x10000000000000),
(0x20000000240200000000,0x10000000000000403),
(0x10001465000000000000,0x600000),
(0x80206020814,0x900000000000),
(0x81c,0x80a000000000),
(0x4022000090c,0x2000010000),
(0x918,0x44020000),
(0x50000000520400000000,0x2040000),
(0x8000c200c200000000,0x420000),
(0x8001a0a1000000000000,0x0),
(0xcc00c000000044,0x100000000),
(0x918,0x4402000000000000),
(0x40814,0xa00000),
(0x428000000080,0x8040),
(0x2100000421a00000000,0x0),
(0x818,0x9080000000000000),
(0x2020000069200000000,0x0),
(0x440444044000000000000,0x40400000),
(0x2020000068200000000,0x480),
(0x202068200000814,0x0),
(0x1800000018,0x90000000),
(0x600660044000000000000,0x6000000000),
(0x2840000000000000,0x402000000000),
(0x0,0x402040200000),
(0x4001000000010814,0x400000084000000),
(0x28400000,0x402000000000),
(0x20002810,0x10800000),
(0x81c,0x80a0000000000000),
(0x120000021600000000,0x2040000),
(0x14200000,0x90000000000000),
(0x420000014220908,0x0),
(0x81c,0xa10000),
(0x600000016020908,0x0),
(0xa04120010000,0x100000),
(0x81000000000081c,0x1000000000000),
(0x408000000180,0x41000000400),
(0xa80000000918,0x44000000),
(0x5200000000000000,0x8000000000009000c200),
(0x682000002020814,0x0),
(0x80010000a0a100000000,0x0),
(0x80000000a0a300000000,0x3),
(0x12005600000000000000,0x80000000000000000000),
(0x5600000000000000,0x80000000000082009000),
(0x818,0x908000000000),
(0x42005290000000000000,0x0),
(0x2005698000000000000,0x44080000),
(0x44800000000,0xc000000000000000),
(0x220426000000000000,0x4040000),
(0x4022622000000000000,0x0),
(0x41000030c100000000,0x0),
(0x4814,0x842000000000),
(0x1024000000000000,0x20800000000000000000),
(0x402000024220000,0x4000000000000000),
(0x8000814,0x92000000),
(0x10000a0010818,0x1080000000000000),
(0x120006000918,0x400220000000),
(0x40000000539500000000,0x0),
(0x918,0x6400000000000000),
(0x2001a01100000000,0x400000000000000),
(0x52001600085c,0x802080008000),
(0x408100010000,0x20200000),
(0x500400000000,0x2009000000000000),
(0x506110010000,0x0),
(0x600160800000000,0x2000000000000000),
(0x120216000000000000,0x2040000),
(0x2000000020014,0x8400000000000040),
(0x14200400081c,0x810000),
(0x100110210000091c,0xa2000200000000),
(0x402000000000622,0x40000000000000),
(0x8000000000218,0x60000000000000),
(0x22800000738,0x0),
(0x2000000000212,0x60000000000000),
(0x6000000000036,0x40000000000000),
(0xa081000000000608,0x60000),
(0x800000218,0x6000000000),
(0x14400000,0x10000000001450000000000000),
(0xa002000000000000,0x8000000000000a00a0000),
(0x100008000000002c5816000000,0x8000060c5082a89a8040),
(0x1a08100000608,0x4000000000000),
(0x2080618,0x1000000),
(0x10800000108,0x3000000000000000),
(0x90800000000,0x1002000000000000),
(0x1041000000010000,0x1020000),
(0x618,0x21040000),
(0x608,0x50000),
(0x4100001849,0x200000000),
(0x10045064,0x0),
(0x808208061874,0x0),
(0x4445c,0x90000000),
(0x90800000000,0x30000),
(0x1608,0x880100000000),
(0x1001000000005061,0x0),
(0x80648,0x1002000000010000),
(0x8000800280020000,0x1000000100010000),
(0x602,0x801000000000000),
(0x4000000000016,0x9800000000000000),
(0x110410000,0x10200000000),
(0x529000000000,0x800000000000c2000000),
(0x4000000000036,0x140000000000000),
(0x9001800100081628,0x804000600000000),
(0x20c1000000410000,0x40000),
(0x800089000000,0x100200000000),
(0x8480000,0x400200000000),
(0x80128000000000000,0x20000000000020202100),
(0x28000000285000000000,0x80000000000000000000),
(0x5091000000000000,0x8000000000000004801),
(0x28000000a85000000000,0x0),
(0x80218,0x80400000),
(0x100500410008521c,0x8020000400000000),
(0x4000041040000,0x42000000000000),
(0x8904880152011226,0x5000000600000000),
(0x1000040810000,0x820000000000000),
(0x8c8000000000000,0x80000000000080480880),
(0x1420,0x9000000000),
(0x218,0x90400000),
(0x400001024,0x208000000000),
(0x9080000,0x100200000000),
(0x2000000000212,0x140000000000000),
(0x602,0x101000000000000),
(0x848080000000000,0x400200000000),
(0x422,0x4800000000000000),
(0x4000000000016,0x1100000000000000),
(0x200002012,0x110000000000),
(0x804580018000000000000,0x45000000000),
(0x80008100a1a100000000,0x101),
(0x14daa91c010000000000,0x1e54a88a0000),
(0xc48408100000000,0x80000000000088888841),
(0x900090000000000,0x10000000000000901),
(0x2d58a9a100000000,0x101480189941),
(0x4000000000036,0x4040000000000000),
(0x200200002412,0x10000000000),
(0x200002612,0x10400000000),
(0x4020c020c000000000,0x20800000),
(0x4000010440000,0x8010000000000000),
(0x212,0x140000000000000),
(0x4001000010012212,0x100000000020000),
(0x8001a00100000618,0x104000000000000),
(0x200002402,0x8400000000),
(0x908000000000000,0x10020000),
(0x1041000109080000,0x400200000000),
(0x4000000000000000000000010000000000000000,0x2000000000000000000000000000000000000000),
(0x2000000000000000000000000001000000000000,0x1000000000000000000000000000000000000000),
(0x1000000000000000000000000000000000000000,0x800000000000000000000000000002000000000),
(0x800000000000000000000000000000000000000,0x400000000000000000000000000000000200000),
(0x40000000000000000000000001000000000000,0x20000000000000000000000000000000000000),
(0x20000000000000000000000000000100000000,0x10000000000000000000000000000000000000),
(0x10000000000000000000000000000000010000,0x8000000000000000000000000000000000000),
(0x10000000000000000000000000000000000000,0x8000000000000000000000000000000200000),
(0x1000000000000000000010000000000000000,0x800000000000000000000000000000000000),
(0x400000000000000000000000000100000000,0x200000000000000000000000000000000000),
(0x400000000000000000000000000000000000,0x200000000000000000000000001000000000),
(0x8000000000000000000000000000000000,0x4000000000000000000000001000000000),
(0x100000000000000000000000000000000,0x80000000000000000000000800000000),
(0x100000000000000000000000100000000,0x80000000000000000000000000000000),
(0x80000000000000000000000000000000,0x40000000000000000000000000080000),
(0x80000000000000000000000000010000,0x40000000000000000000000000000000),
(0x1000000000000000000000000000000,0x800000000000000000000000080000),
(0x80000000000000002000000000000,0x40000000000000000000000000000),
(0x40000000000000000000200000000,0x20000000000000000000000000000),
(0x40000000000000000000000000000,0x20000000000000000000400000000),
(0x10000000000000000000000000000000000,0x8000000000000000000010000000000000),
(0x20000000000000000000000000000,0x10000000000000000000000040000),
(0x200000000000000000000000000000010000,0x100000000000000000000000000000000000),
(0x800000000000000000000001000000000000,0x400000000000000000000000000000000000),
(0x200000000000000000000000000000000000,0x100000000000000000000000000000100000),
(0x10000000000000000000001000000000000,0x8000000000000000000000000000000000),
(0x4000000000000000000000000000000000,0x2000000000000000000000000000100000),
(0x100000000000020000000000000000,0x80000000000000000000000000000),
(0x80000000000000000000000000000,0x40000000000000004000000000000),
(0x200020002,0x0),
(0x0,0x10108010000),
(0x100010011,0x0),
(0x2000200000002,0x20000000000000000000000000000),
(0x6000000020002,0x0),
(0x220022,0x0),
(0x120012,0x0),
(0x2840,0x4020000000000000),
(0x421000000000,0x60000000000000),
(0x16000000000012,0x0),
(0x26000000000022,0x0),
(0x6000600000002,0x0),
(0x2011000000002001,0x0),
(0x4011000000004001,0x0),
(0x1021000000001001,0x0),
(0x8021000000008001,0x0),
(0x11001100000001,0x0),
(0x21002100000001,0x0),
(0x40014001000000000000,0x8000000000000000000000000000000000),
(0x802100008001,0x0),
(0x4280,0x82000000000),
(0x102100001001,0x0),
(0x401100004001,0x0),
(0x1600000012,0x0),
(0x2600000022,0x0),
(0x80218001,0x0),
(0x50040000,0x800800000000),
(0x1440,0x80100000),
(0x1420,0x8800000),
(0x500400000000,0x80080000),
(0x500400000000,0x20080000),
(0x5004000000000000,0x80080000),
(0x1440,0x801000000000),
(0x4280,0x202000000000),
(0x1000000004001,0x60000000000000),
(0xa00200000000,0x40080000),
(0x5001,0xa00000000),
(0xa002000000000000,0x10080000),
(0x808100000000,0x404000000000000),
(0x200000000,0x101080100000000),
(0x1000000002001,0x1100000000000000),
(0xa00100000000,0x204000000000000),
(0x2840000000000000,0x22000000000),
(0x60200000000,0x801000000000000),
(0x60200000000,0x101000000000000),
(0x9040000,0x40100000000),
(0x2810,0x1080000000000000),
(0x6020000,0x80100000000),
(0x42100000,0x804000000000),
(0xa00200000000,0x4008000000000000),
(0xa00200000000,0x10080000),
(0xa002000000000000,0x40080000000000000000),
(0x1420,0x880000000000000),
(0x448000000000000,0xc0000000),
(0x602000000000000,0x8010000),
(0xa0020000,0x100800000000),
(0x428000000000,0x20200000),
(0x2810,0x10800000),
(0x1041000000000000,0x1020000),
(0x602,0x10100000000),
(0x422,0x480000000000),
(0x1024,0x208000000000),
(0x848000000000000,0x400200000000),
(0x4280,0x8200000),
(0x100000004200,0x82000000010),
(0xa0020000,0x400800000000),
(0x1001000000005041,0x0),
(0x5200000000000000,0x21200000),
(0x9040000,0x20100000000),
(0x144000000000,0x111000000000000),
(0x2000000004020000,0x101000000200000),
(0x200204000000,0x1040080000),
(0x40020020000,0x400840000000),
(0x2810,0xa00000),
(0x908,0x4402000000000000),
(0x100006000000,0x800480000000),
(0x212,0x14000000000),
(0x204020000,0x402040080000),
(0x2000009040000,0x1010100000000),
(0x8002000000820000,0x4000010080000),
(0x1024,0xa004800000),
(0x4001008100000000,0x1000840000000000),
(0x500100000908,0x402000000000000),
(0xa00100000688,0x4000000000000),
(0xa0025001,0xc000000000000),
(0xa08106080000,0x4000000000000),
(0x410400000,0x801080000000),
(0xa002500400000000,0x90000),
(0x2060209040000,0x1000000000000),
(0x1440000000000000,0x11000000000),
(0x1440000000000000,0x801000000000),
(0x4000009080012,0x9000000000000000),
(0x5004a00200060000,0x80000),
(0x8800c00018,0x2090000000),
(0x2520000260000,0x2009000000000000),
(0x1001a08106000000,0x4000080000000),
(0x1440000006000010,0x81008042),
(0x4000000000000000000050040600,0x2000000000204000001010002),
(0x244020010918,0x42000000020000),
(0x21000000010001,0x0),
(0x40014001,0x0),
(0x20012001,0x0),
(0x10011001,0x0),
(0x80018001,0x0),
(0x1,0x1020002),
(0x100010001,0x0),
(0x1000000010001,0x1000000000000000000000000000000000000000),
(0x800200000000,0x100010180000),
(0x1000100000001,0x2000000000000000000000000000110000),
(0x4000000408,0x500008000),
(0x8002000000800000,0x4000010080000),
(0x948,0x2000000020000),
(0x19000000004801,0x2000000000000),
(0x100005041,0x200020000),
(0x6020814,0x1140000000200000),
(0x244020000918,0x42000000020000),
(0x134,0x2),
(0x22100000260e10,0x20000000000000000000000080002),
(0x100,0x204),
(0x8000002680268,0x0),
(0x1004000012001244,0x8000000000000000),
(0x100100005041,0x200000000),
(0x4000000001024,0x880000000000000),
(0x100005041,0x10200000000),
(0x8100800180025041,0x1000200010000),
(0x4000000005004,0x8008000000000000),
(0x4000000001044,0x8010000000000000),
(0x16000000,0x111000000000000),
(0x100001041,0x801000000000),
(0x1000000218,0x800400000000),
(0x10001064,0x2010000),
(0x400000018505c,0x8000000000000000),
(0x904000406020000,0x100000000),
(0x400001044,0x801000000000),
(0x904000000040000,0x2010000),
(0x890080000000,0x30000),
(0x1000000218,0x500000000),
(0x800089000000,0x300000000),
(0x80000090c0000,0x1000900000000),
(0x8090806020000,0x1000000000000),
(0x240024,0x220000000000),
(0x400040000,0x20102010000),
(0x41044,0x80100000),
(0x8001800280021041,0x100010400),
(0x2080208,0x2004000000000000),
(0x1000000001259,0x8004000000000000),
(0x234,0x2),
(0x80000000a9a300000000,0x801),
(0x8003808100002402,0x4000000000000),
(0x2080618,0x80000000),
(0x4104000410090000,0x240020000),
(0x6428000000022,0x2000000000000000),
(0x5000010410216,0x100000000000000),
(0x1000050010618,0x2100000000000000),
(0x200200002412,0x800000000000),
(0x409080012,0x900000000000),
(0x80218,0x600000),
(0x8001000080a10000,0x2000000000000000),
(0x500108080808,0x2000000000000),
(0x400000144400000000,0x80000000000090000000),
(0x8000a9a1000000000000,0x901),
(0x144400000000,0x80000000000090008040),
(0x1500109080000,0x42000000000000),
(0x8000a0a3090800000000,0xa0901),
(0x904060a,0x1000000000000),
(0x804000009440212,0x0),
(0x5294000000000000,0x20000000000030006000),
(0x418000000000,0x20000000000000006180),
(0x40000000529100000000,0x2010000),
(0x1600,0x1110000),
(0x20602,0x8010000),
(0x1000109480000,0x2000200000000),
(0x4000041040036,0x40000000000000),
(0x1408484016,0x0),
(0x409040000,0x100200000000),
(0x80000000a0a300000000,0x30000),
(0x20602,0x1010000),
(0x2109081023,0x20000000000000000000000000000),
(0x4001501100000000,0x100000000000000),
(0xa843000000000000,0x40000000000000006800),
(0x40005291000000000000,0x2010000),
(0x2000000002402,0x84000000000000),
(0x80428,0x900000),
(0x8081104181800212,0x2000000000),
(0x80815021a9820000,0x0),
(0x80005001a8002402,0x84000000000000),
(0x20032,0x400000),
(0x650040000a002,0x9000000000000),
(0x800000a280a28,0x0),
(0x602,0x80100000000),
(0x21a,0x6100000000),
(0x2000a853000000000000,0x801),
(0x9040000060a,0x1000000000000),
(0x1000050810422,0x800000000000000),
(0x18800000000,0x20000000000020082180),
(0x90400040000,0x30000),
(0x9080000,0x3000000000000),
(0x2010409040000,0x1000100000000),
(0x48140014,0x400),
(0x41024,0x900000),
(0x10000000000218,0x2004000000000000),
(0x8010818,0x100040000000000000000000000000000000),
(0x80800000808,0x3000000000000),
(0x10081800000,0x101000000000),
(0x1000020410212,0x100000001020000),
(0x1a00100000000,0xc000000000000),
(0x5004000000000004,0x8008),
(0xa002,0x4008000000000000),
(0x36,0x49000000000000),
(0x40500108480000,0x2000000000000),
(0x0,0x102000001020000),
(0x408440000,0x400200000000),
(0x2000000002012,0x1100000000000000),
(0x10009080000,0x400200000000),
(0x2000000020002,0x10000000000000000000400000000),
(0x12,0x11000000),
(0x602,0x1010000),
(0x1000100000000,0xc000c00000000),
(0x2000000000422,0x90000000000000),
(0x40000008480000,0x4002000000000000),
(0x2000000008001424,0x80000000800000),
(0x10081800000,0x40400000000),
(0x10809a80000,0x0),
(0x402000000002602,0x4000000000000),
(0x44104100000616,0x100000000000000),
(0x8180200024102410,0x0),
(0x120000081280000,0x4000000000000),
(0x100000009080000,0x84000000500000),
(0x480cc8000000000000,0x0),
(0x2100210,0x6000000000),
(0x20000084208420,0x4000000000000),
(0x80208020,0x5000000000),
(0x808180000,0x108000000000),
(0xa002000000000000,0x100800000000),
(0x400000814,0xa000000000),
(0x8480000,0x4002000000000000),
(0x2000000002612,0x104000000000000),
(0x40104214,0x10000),
(0x400000022,0x404000000000),
(0x22,0x48000000),
(0x900090c00000000,0x1000000000000),
(0x2012,0x110000000000),
(0x400000012,0x110000000000),
(0x602,0x8010000),
(0x441040000,0x4200000000),
(0x8120010000000000,0x5000000000),
(0x900890800000000,0x1000000000000000),
(0x120012800000000,0x4005000000000),
(0x80000,0x501010000),
(0x2000000000212,0x9000000000000000),
(0x261000002610,0x100000000000000),
(0x104014c000c00814,0x0),
(0x10412612,0x100000000000000),
(0x1000050010000,0xa000000000000),
(0x10410000,0x102000000000000),
(0x40004210,0x80400000),
(0x234,0x0),
(0x2080208,0x200400000000),
(0x5004000014404114,0x2000000000000),
(0x1a00106080208,0x4000000000000),
(0x8000a8000000,0xa400000000),
(0x800c8000000000000,0x2000000000000000e0),
(0x403800106220a18,0x1000000400000020),
(0x3808100020814,0x400000000000040),
(0x1400000016400000,0x8000000000000000),
(0x1000000016404014,0x8000000000000000),
(0x812000000000,0x240000000000000),
(0x8402844,0x80000),
(0x1000050410908,0x2000000000000),
(0x8400804,0x84022),
(0x400004014,0x840000000000),
(0x1000100210000,0x800000000000000000000000000000000000000),
(0x2a6a600000814,0x0),
(0x1001000010614210,0x0),
(0x1400146000004210,0x0),
(0x10400004904,0x2000000000),
(0x2048204820814,0x0),
(0x4080000046800000000,0x60),
(0x4000000540054,0x20000000000000),
(0x2810,0x108400000000),
(0x180018,0x9000000000000000),
(0x200000000000218,0x9000000000000000),
(0x142410200000,0x80000000),
(0x42200200000,0x48000000),
(0x402062200002840,0x0),
(0x810000c0c10000,0x0),
(0x48800480218,0x2008000000),
(0xa3168414400004,0x200002080000003),
(0x1021000000000000,0x2000000000000000000000020000000000001003),
(0xd120560000000000,0x8100000000c00010a0),
(0x2840,0x220000000000000),
(0x202000002820814,0x8010000),
(0x20023102156c20b1c,0x400000000000000000000011200040200210023),
(0x8000c00014,0x960000010002),
(0x20202820914,0x10000),
(0x2000004a200c20004,0x10000920000210020),
(0x8081000000010000,0x4040000),
(0x10081800000,0x43000000000),
(0x10041800000,0x202000000000),
(0x19021000000000000,0x2000000000000000000000000000000090000000),
(0x19021000000210000,0x2000000000000000000000000000000010000000),
(0x90800000000,0x3000000000000),
(0x1200000000005600,0x8000000000000000),
(0x50241004,0x800),
(0x400005004,0x800800000000),
(0x8000940094000000000,0x140),
(0x50005204,0x80000000),
(0x5004,0x800800000000),
(0xa00284000004210,0x1086000000000000),
(0x2080000605016,0x10000000000000000002900000800),
(0x20000004210,0x6000000000),
(0x4210,0x6000000000),
(0x428000000000,0x8200000),
(0x1000020110000,0x1080000000000000),
(0x400005004,0x200800000000),
(0x2002610200212,0x10000000000001000001800000000),
(0x23000000010422,0x4040000),
(0x4000000005004,0x2008000000000000),
(0x440444044,0x200000000),
(0x4002420242000000000,0x2020),
(0x219021000000000000,0x90000000),
(0x12001204212,0x40000000000000),
(0x90c00000602,0x1000000000000),
(0x1000100010204,0x0),
(0x2100215016,0x10000000000000000010008020000),
(0x2100211026,0x10000000000000000080001000000),
(0x200002612,0x10000000000),
(0xc180018000000000,0x800000000),
(0x15001000000000000,0x800000000000d0000000),
(0x1d041000000000000,0xf04000000000000),
(0x45004,0x20080000),
(0xa840000028000000,0x100000),
(0x60000000600,0x8004000000000000),
(0x100000000,0x802000a00000000),
(0x2000000002612,0x100000000000000),
(0x5000a00100005204,0x0),
(0x1a00100000000,0x4008000000000000),
(0x1500100001622,0x800080000000000),
(0x5004,0x200800000000),
(0x807a001090c0206,0x1000000000000000),
(0x100400001066,0x400000000000),
(0x2201200000000,0x1100000000000000),
(0x284008044294,0x200000),
(0x11841090e0606,0x2010200000900),
(0x8140c100000000,0x2000000000000),
(0x8120000001000000,0x2400000),
(0x1201100000000,0x1080000000000000),
(0x3208300000622,0x404080000030000),
(0x3206300004292,0x4000000032020),
(0x1004000000005044,0x2000000000000),
(0x3420240000000000,0x800000000001c002020),
(0x104100010000,0x1020000),
(0x5091090800000000,0x20000000041020000),
(0x1000050010000,0x802000000000000),
(0x200,0x820000000002020),
(0x5001000000000000,0x200000000000050030000),
(0x808000000000000000009580000,0x0),
(0x200002402,0x480800000000),
(0x24002400,0x84000000000000),
(0x2001080908080000,0x100000000000000000000000110000000000),
(0x1440,0x11000000000),
(0x2810,0xa0000000000000),
(0x108000009a800000000,0x0),
(0x10015061000000000000,0x0),
(0x15001000000000000,0x80080000000000000000),
(0x1001000050010402,0x800000000000000),
(0x6000000000002,0x80000000000000000000000800000000),
(0x2000009080602,0x10000000000000000000100000000),
(0x100000001880000,0x9800000000000000),
(0x1104100000000,0x8010000000000000),
(0x1001502100000000,0x800000000000000),
(0x200000282,0x82000000000),
(0x41000020c10000,0x4000000000000),
(0x8080000095800000000,0x0),
(0x4000000004104,0x42000000000000),
(0x140010626,0x80000000000),
(0x90000008900090000000000,0x400000000000400000000),
(0x1000040110000,0x60000000000000),
(0x854080400000000,0x2000000000),
(0x804000008540000,0x20000000000000),
(0x8000002880000,0x2004000000000000),
(0x40000109080000,0x902000200000000),
(0x200000602,0x92000000020),
(0x200000612,0x100000000a0),
(0x104100000000,0x102000000000000),
(0x4000000000004210,0x8044000000000000),
(0x2810080000000000,0xa000000000),
(0x504400001004,0x20),
(0x2000200000000,0x1100110000000000),
(0x504100000000,0x20000000010030000),
(0x1001000050410000,0x2000000000000),
(0x104100000000,0x1020000),
(0x100110010000,0x400000000000000000000000000000000000000),
(0x502410040000,0x8000000),
(0x1001000010410214,0x40),
(0x344804400000,0x0),
(0x5041000000000000,0x20000000010030000),
(0x806080904,0x100000000),
(0x20042800000,0x82000000000),
(0x200000002880000,0x3000000000000000),
(0x5246500000000000,0x80000000000000000024650020000),
(0x520010002,0x110000000000),
(0x800281000000000,0x1100000000000000),
(0x50005204000000000000,0x2040000),
(0x100450450002,0x0),
(0x50010000,0xa000000000000),
(0x41000020c50044,0x0),
(0x80400000944,0x200000000),
(0x1d001000000000000,0xf06000000000000),
(0x800094000000940,0x2000000000000),
(0x42800000,0x82000000000),
(0x800000028101420,0x84000000000000),
(0x20000a002,0x100800000000),
(0x4290000042001420,0x0),
(0x0,0x80208020000),
(0x808000009180000,0x1000000000000000),
(0x4000000000844,0x4020000000000000),
(0x10801a800002810,0x0),
(0x20000a002,0x400800000000),
(0x402262200000000,0x0),
(0x1000040810000,0xc00000000000000),
(0x8060800000000,0x8004000000000000),
(0x400001044,0x11000000000),
(0x1001102100000000,0x800000000000000000000000000000000000000),
(0x1400162000000000,0x800000000000000),
(0x4000000042800000,0x820000000000000),
(0x900000006088904,0x0),
(0x41044,0x1100000),
(0x100016000000,0x800400000000),
(0x1400000016202840,0x0),
(0x11601100000000,0x20000000000000),
(0x60800000000,0x8004000000000000),
(0x0,0x8),
(0x100010021000000000000,0x2000000000000000000000000000000000000000),
(0x5044000010040000,0x20000),
(0x10815090c0022,0x2000000000000000000002000000200000),
(0x1004000001041144,0x2000000000000),
(0x90089040600,0x0),
(0x80009040602,0x100000000),
(0x80409440000,0x200000000),
(0x8001090000050000,0x2000009020000),
(0x400100010226,0x8000000),
(0x1000080010680,0x4000000040000),
(0xa000281000004280,0x20400000000000),
(0x410240000,0x208000000000),
(0x8100892000004280,0x0),
(0x8100000089204280,0x0),
(0x800100000680,0x4000400000000),
(0x8001800102080200,0x4000400000000),
(0x100110210000000000000000,0x4000000000000000000000000000000000000000),
(0x20200000202,0x140000000000000),
(0xa0a2000000000000,0x10000000000010029000),
(0x4005408108041420,0x2000000000000000000000000000000000),
(0x140814600210,0x0),
(0x8040c040c000000000,0x40400000),
(0x100014400910,0x400200000000),
(0x940,0x2000200000000),
(0x1001100181204314,0x2400200000000),
(0x60800000000,0x80000000000084088200),
(0x100450240000,0x200000000000),
(0x4200000042a04200000,0x20000),
(0x10240000,0x2080000000000000),
(0x800280a20000000000000000,0xa0),
(0x900890400000600,0x0),
(0x102,0x0),
(0x100,0x800),
(0x100,0x10),
(0x800281400001420,0x80000000000000),
(0x90410051666,0x2000000020000),
(0x1090410111666,0x2000100020000),
(0x4002812200004210,0x40000000000000),
(0x4400003c440000,0x9000000000000),
(0x4002802200004210,0x40000000000000),
(0x1000900,0x40020000),
(0x4004000051044210,0x1000000000000),
(0x40004210,0x600000),
(0x30045024a8000000,0x8000000000000),
(0x2000000d30,0x600000000000),
(0x2a00200000000,0x1008000000000000),
(0x6a00250040000,0x8000000000000),
(0x4210,0x804200000000),
(0x1002128c94a10,0x1000004200000000),
(0x1000040010930,0x3000000000200004),
(0x1204100000b30,0x9000000000000000),
(0x41000010c10000,0x2000000002000000),
(0x2808200002810,0x1008000000000000),
(0x1004000050044210,0x20000080000000),
(0x40046004600000000,0x42),
(0xc600c600000000,0xc6),
(0xb14,0x400000000000000000000000000000040020023),
(0x40004014,0x84000000),
(0x10b14,0x408000000000000000000000000000001000023),
(0x2810,0x108000000000),
(0x2808200000000,0x1010000000000000),
(0x100000910,0x20003),
(0x2000100020910,0x1100000000003),
(0x120000001e0010,0x1000000000000),
(0x8040914,0x10000000),
(0x600100020002000,0x808400000000),
(0x500400000000,0x8009000000000000),
(0x90001044812000000000,0x2010000000000000000),
(0x80010000802100000000,0x2000000000000000000000000000000000000000),
(0x4014,0x840000000000),
(0x20602000000000000,0x1010000000000000000),
(0x10012840502100000000,0x0),
(0x180a10,0x200000),
(0x20c000c000000c40,0x1000000000004),
(0x2040000000000c00,0x1000000004022),
(0x40804380,0x10000),
(0x2006000020060000,0x8000000011010000),
(0x2500400060000,0x9000000080000),
(0x20036000000060000,0x80000000000000000000000200000),
(0x20400c00,0x14022),
(0xa002000000020000,0x40080000),
(0x5206500100000000,0x80000000000000000000400005003),
(0x6000022260000,0x8000000001410000),
(0x6006500160060600,0x80000000000000009000410094003),
(0x2000000730,0x200400000000),
(0x6500110440000,0x80000000000008008000400005003),
(0x4000010040000,0x8018000000200000),
(0x84000002844000000000000,0x2004),
(0x2000000000000000,0x8201000040200000),
(0x2102100020910,0x1000000000003),
(0x500100010000,0x20080000),
(0x2040244000000000,0x1402000000000),
(0x304100410000,0x80000),
(0x200100290730,0x2000000000),
(0x300100090f30,0x2000000006),
(0x408100290d30,0x0),
(0x428100090f30,0x2000000002),
(0x800000000000000000000000002100100030910,0x1002000000003),
(0x800000000000000000000000006300000060f10,0x9002200090026),
(0x4004521050040000,0x1000000010000),
(0x6006521140060600,0x80000000000000009000400094003),
(0x2006f00140060e40,0x80000000000000029006600094007),
(0xe006f28150060e30,0x1021001020010003)
]
private def chunks_g0_0 : List Nat := [
0x6d06f0724d360b00b6342176730845bf0a398f0c30c54820320335bb0113df0443b713f00000198148d4914d413f6348ba1960b20b40c30c57e108c4850445bb0116fe62121a6770a140d3b708413f0006c01420114846604850c65ba08c6243b65388090840a12fb1960005bc7972fc14200000100b13f0b20b40c30c598562103229b79f13f00000153004462f0b30b548401163113f9806326fe14213f00008a08c3020a00a22a680905c3b014200048363b9859890a20c05a813f13e40508a3761421ab97d0b729598b19637b13f00006e0883020a00c047f0308686336310000019995300b50c10c65ba08a08c64028897d0300b72956326918090a12fb04a0842835300005309872a80b329f53403003129e0a328808c3035300002a753404e0a129e5340000010424882a848b53a54753063199708c6350a20a30c26773ad3a404804963229c04a53000008a08c28878b40747d82b69113646413769100000107f2e448848b4c854799a6350c242b97d0530b629504a588030631631,
0x472953a30842fd65563b49233f1771736081960002a80423a44340c598552d2a740604d2950b63a40002692ed43448652b08a08c3020a02a703003104d29527c3b452f63b49262e08433f45b15863c43400028903203305229c56a5882a704d29552e62e63b46217534352b00043408c3020a00a20c92a740663b4925ef33f18134e34d0fb43400028903203356a5882a740504d0b929543400006e0883020a047f03004d8683a40001964343a40c15ba08a47d0462950b797d1960000014340b562f6403a448401129f52b63b49298233f5303030a20a329e03304e3ad70a65c17215a70b3a400008a08c28805017447d3ab53b17332e0fc46413753000005305528808c6350a20a358803329b3ad0467b763b4923a470a07f33f15a17270b3a400043462f66c08c0b398c3024340004349872a80b329f53403003129e0a328808c3034340000420530554340b391d3030a20cc2b943400006e07e0881960b562f64028803005047f0a03fb54019600099862f0b330298c19600000129613f,
0x6161e974588c0213a402920c0000b50c10c60c70d16c17b82456ce00b8823b600009997900b0218ec2d778a3b40002d89330c38ec01d2da50d3b000001a01f8ec41c78a8a529d2d70980996a92d83a36186d509720c20c0002222250973a40000b00b129d3a30004bc54f89219600000150697298d4bf99564f00500648848955353a5435474c813f08b08d08f9814d407351101120f2180843a37cc7bb8bb1eb04650900b5380451960b42840304800a040d13f0002967e18ec19600b78a8a52ff3a30005389840b540d4100a019600000199613f19606d06f0724d360b00b6f121795e08490e0310334820a36f304205397f01195d0b441113f00000198148d4914d41968ba3a30b448504405105666c08c6244100a00a240d0842a60312811960003a30b562f95e3a44840114dc7c22823a30000530553b697f01108c6350a358803121a3b34110843a400048504405162f98c2484290b93a300000100b1960b20b45283a40440510566210a00a20c550901128988708c8092a60313b43b0,
0x5ed96f26641c6158970cd60229d0c95f94da00b01a23d0b47b81ea95e6a388b4da0009335bf47f52b4da6080ed0f811f6fd30e4da0000eb0f610512323d8d33545f900008509047d0466dc0f43a517630e5bf00045a47f15852b0000876c16dd0946a68970468a83b000020c3b053852b08908e08f6dd5305345775bf01d5f94db2376732990bc20c0002382510b80ce2d65f900021f96f2d463488a2995bf0006c152b61b53b07f6a896f02141e60f5770bc52b0002d72d84db0ca2d48ba00b23a53b00060260429953800001a01f52f4db4f541d65e52b0000013a352b08e08f6dd3b096f01d01f2da50f3b000001a01f21f53400000b02121f53000000152b5f65305fd3b008b6a841e2da71352b0006003b02993b00004855f652f5fd42004594353000001a01f96f2d74f54342657bc52f00000100b02196f4f541d8a90af60586c8a54345f72d72d84db26161b65d5f943f61216d6e812e52b0006c57b18ec2b343400000126341b6a820c3b42643b03a360441c60562d3b62d7098,
0xb6237df97c0466212d341963404f28f6230000a50a79336a46e52420c74170530570b795e28e6230006c07df97c04662104d6a396f0111e87c26210002a575f0c92486210006c05077df97c0460471e41e359401196f60f0006c04fa07b08725f70504671672009125a4fa0006c05ed4fa2d34194d94183a405197c04f4f700b63428f4fa0006c14fa00b60f0a50a70d16a42420c74170530570b795e28e4fa0004187df93305697c1e86330b90c924860f0009334fa0572694f74fa0006c051c72801196f5ed0002606c03d661b4da08f9913a44195037df4da0004186c03b03a451d08b2d750d01125c8ec28c7bc4da0000a50a76c17f75076e500b8ba2420c76232d63d600099199308b3b00000430456c14fd88f00b8823a400000153a4887f74b14ba19664764820c76976d4b55b376b4b87676f98a95c210b3b043e2d33a32dc07760896f41c6c589729d5ea2666e90c95ed7024da0983a421a08547f7e323b1356dc88b6423d602923d0b52ab20c00001d01f0219331e71f27a6608,
0x9104d04f2740976243f10a60b92b23100000ab8650a64076240000012643104fa62309750d01d6720984342d82d76e52b33b631000004304f9331df6230000017e24fa4d96e53b62b304304f1df4fa0000016161df74504f88500b0214da4fa00000101a01f5074da09750d6720982d78ec4340432d37bc26507726056620d6624fa31031211f3100001664fa4fa0007027e27a24da1664fa0982256230292388f96a993018b34f0ff34c4da0002d74fa18d43418b34f4fa0009331e44f717b4fa09822562334f34c8f913762300013518b23b2bc4342d80c96230002d748560443418b34f12334a4fa0004da4fa2d70982250293c68f905a3c24da00060260443404f18b3c067b3c217b5ef0e735e4fa0009331e44f704917b2a818b3c067b6a934c0e735e4da00048955326048c4190000011964ba7f700500648848955348c4da4fa61b3d641907a09550d0117cc08f7244180512593d60005ed7df60f00b97c8ba6214196fb05704f2934190006c06754fa62307b2120994fa0005ed60f,
0x60593339f0002a35fe35f0007a97ac7d87b52bb3100000013104bd4c16f94c27678a95c210b10e0876dd0946a60468a88aa10e0000012d310e07707a09509626650d35f47902d1562e70a630c47a0a511f39f10e0005ef61693339f15832332d0e939f0000b00b15660432bb35f00000160896f2666157e210e62335f0d150700b88b05195e10e00000161697c0461e910f88b88c6022d702922509826868935f00001a10e6610aa62415635f5bf0c94766022bb18b70310e00023b5ef0f46032250982686106890be1053485bf0000b90c92b918d7064760002d760235f18b5ef0c970335f0000012bb66188b0460510c917b23b5ef0e90f46a715b5d45bf0ce48461024d2d610f35435f17630c47635f0000902831585206174761b01b13874760005f90855bf30e3491035bf00028352b1585f944e5f90006240be3c004604f1da2a805662400062404f18b3c00b93c26dc6240002a888b0516240000012636a831007b0875fd09926097900b02102d3b45076a647a6d42d74346058a9,
0x7cc26604526503027110e0006c052f07a08b08f09750d0117248db5ed8ec6052a30432667bc52f0000ad8e90422b36050000310335949332711eb6ca5ed0006c07a67b55ed2a32a80a750700b0c78ba2d652f0000012604b467535f07b08725f70552f2127200910998db60568443a0c343616b3040fc4b40002d02d64390a70b643a4360fc60500010b10c30c63652f0005ed7df35f0a735f0000014b14ba4b44bd4b74c14b87675c210b10c30c6360830850872d35032e70a635f50d0117cc26604304552850700b2a595e4b400051d64260f00b2a595e35f0000016476487f74b14ba10e4b54b435f6dd61b01a08e50752f10e0006c160507f08a08b6a896f01f0212670886df60839f03e6105778f92d635f8e53fc0ce2bb0bc35f00060c9332bb8866837cd6100006c15bf60307a08f50d01d4342d78db50701a7246050006c13105f90a75076a400b01a6f72d48ba6030006c14766f86fa6042d70890c02d45f900039f26526662301a01f4f55bf0006022d72d808908e0be238530476,
0x6f992a4c27678a95c210b43e33e2d35fd0912dc66d5ea0963d66a841e6c529b29c61227762328005117252b0e981f60907d95e00b32210f4e233e00001a01f20b4b469913552b1722800433ac02920d07c27727700031a32a0e752b0004b40438220f617247d0c827707c52b4b40002809330511724b407c4e210f32a0e93224b400027248512315652b0bd31c31d0f41033414b400041c8977b18910213d60000bf9333a32dc6e907741c6a82686890d533e63802d16b89b33e00026341b6a83b426435f3d652f4b45382d92d892301a3b635f00007c0989336a108421752f0006009333a32d86138ec01d01f6235114fe26d4b40000017027e26042d841c39f4833d63b666674588b0be6182601664f43d600001a01f6c49238a57000be6d53d60000016d620c35f6042370c65960962d709867235f0006009333a32d86137b101d01f6238894fe26d35f0006d69339612400c40c629d6006d520c0000014d220c4ee3d610e00500648848955348c4c84b461b52f35f09509750d01108d08f,
0x33e0005bf60333e0000012d292a4bd2636a83b426431052f2d94df01a6a40b72d83b63100000014fa01a01f5074da31000000133e4bf4bd20c5fd6de31008d08f4b42678a939f08697900b3b42996c52d74cf71329a71569920c0003103b441e6a008856c6c500b01a2d46343100000012996476c541c39f3107132d70890992686a056c3d671b03e29a2960af28005a2bc3100002d77d439f08908e26803e2960b128053029a68205a1d83d600041f5f810b43743917e31000020c31008b08d08f4b441d5bf4762994342d83a38a501a53b20c0003d631007f08a6a82670882d521a01f0216343100003105bf6045f90c12d592301a08953b3100002996c16c53d607f08a6a826871471321a66601f60803e29664b3d60006003d63d60006c120c08b08f4b46d67b19682d74db24020c00001d01f0217a44b40006c52d72d80d14760004b035f29941e6a820c20c0006c16c535f3d607f08a71451001d21a35f0002d84760d13d60000b160093307f08a2da51001d21a35f00000135f4bd4c1,
0x93341e5032b20300310487d01ea4da00051d7df3dd7ac0306834d50002602d292a4bd6bc4da4d596033e0334fa33e0002d94e36c17a10a70c74df00b5972b695e4fa0006c14374df5fc00b0810912194da00051d6426c042485050351c0114d96200b76667cc0307622b74d50004166c01966bc41f61a0a72d94d508f41f0006c099204204361a7b50a74172d90894da9904e200b4d56f195e4d50000c76c12d961963400b4e24da00028d6c14ee61c24161a6cc4de6950b94e200b2484d50002d24d56c041f4374df5fc00b08109121941f00007d0999332124370006c03109602d94de4e30a70c74df00b6200b759795e29005328e41f0006c19602d94de4e30a70c74df7d500b5976ce95e33e0006426c097c04604704f2690575150118ec8a03100000017f74ba19664764820c4ee3104bf7693d608908e08f90354d0a733e07d0995305348f963490e90441e2b20481df7d087020c00005a88241e0006c14df5fc00b01a8ba3d600033e07f08a6a826708821a90301f02160839f577610,
0x10b15689b7b321e6816a80862d797947e47b5f20bd1285f03450f492d0d031612310534241f00000129951c20b21e0866a82d74cf63d29a7136996121665f213553b0000814cf29a68205a7b351c0000795f592f3b70424fa0002d37949333a34e967f2d76a821e33e02d06e1e489b04604804927e4da0002952966e604629b0c93c24d500000133e2d341f6e629c4f77ce5271e46823957b321e08641f00029a9337ce26d4f704f7b321e08626b41f0000030bf3a32962956e60465f10c93c233e00000120c00500648848953a55348c4ee41f4c833e4bf4df61c6cc08908f4d520c0006c14d56224da4d50006c13d22416f14da0994e200b3dd03195e26f0422684da0006c14df5fc00b8ba4df0005c06c17f761a61c0a73d10300312412d908908e08f3d262594b00b06d60b07f2176146262a30423b701124f5dc0ba4822480c968862743870b1811251893633d200009a7df5ff4da0006bc6c13d608908e4bd61a61c6220a75304d50994da0420432680312a25032b24d500002a26f2a3,
0x5f21aa6123165bf2800466a715b1a81a80000b20cf9335101283453cb0e91583561aa0002d64846120e913517b7f532b1011031762503223171a84694681451a80001a81aa1ab38d1a80000866a88910292d42d747e1287f53450f42523160d012334231600009129b7b304628804f29c0b30c92aa5f00000510569331e55ed0002d295333e29c7ce4790af48405727239a02904f65d05f3950810862d66110c80d02b756c00000129953b02d5f556c20b63d5ea27f6a89790292d771369953b0007bc93329b57729a5bf34334561251011f5ea00016618b5f25bf0000b00c93f157700006e08193320802956c71369956c0002d783547f6a227f04d05f3a556c0002960b129a7ce26d5fe29b66d04f48439505f08139705a2d639a0290c86992b753b0002d37949330b30bf3a367f23733e02d89b4fa7cc29b0c90463c94fa0004db2d76a827f04b04d04f29b0c42d327e2ad06e0cf0c92d64fa00000141f78a8a529b2d76a871c4da00000141f4da02d4fa1e453b4bd7cc4c14c45c2046051,
0x41f4fa8a542829b41f00001d0219336346504fa00078a7bc27f2d76a84280000918c69630216478a548041f0002da6bc9330c30c51962d86a829b71c3ef00000125006d06f0724d360b00b21708490e41e4da29971b29a2500000012504bd4c16f94c438d5c210b29b3ef00b4da41f96397928062329c0c971b42825000005195e4da0002d360c9330b30bf0c971b34211e41f81f2aa41f00002d1573546380d541f00033f3420d53420009339533162d34fa01d33e02d1e73ef0000cd6c57b101d0216801f238d00029b4ba93395331635629c7ce6237a097c5ed0462808a73160000b30c99335770743f635600008109193380431629c6232887a05ed3160000bf3a33ef3160002996c525000b71b29a2d362327f97925000000125031601d02197927f71c62329a33e02d1e725000041f53b3160002d39334764fa01d0b36a871c29b2430c925000000101a01f7b14d34da1a878a8a529b71c2d76a81a80000014fa53b4bd7cc29b4c14c45c210b10f56c02d5f591a5ed1565f020b57729c,
0x12996c525001d0211a897927f71c62329a33e02d1e71a800000101a01f7b12504bd4c16f94c45c210b29b41f2d329c7ce7a05ed5f09061aa61227704f4d55bf39717b8221aa0000af1aa4795f41561aa0000866a826b27c0961565f24d54d500027228829b09615620d5f201b1aa6123164d56a80f461127731715810347f0bd3412770002832d447e1281587f54564d50000b00b30bf0c99334d502d89b0462aa41f0002991a825029a7ce53b20b63d41f7bc04f5ea29639766d39508661217b82225000026d27f9336a88912d741f0917136121666995f213541f00000106e08109147c7a051c2081e441f04f7bc02939547b0bc2e742725266d0d050b66216661253b00027f2889336a82d74f702971369941f0000be0d12d72d16a808127f7bc35629b2500000012d34760766a833e02d27f71c29b89b57704d04f06e27e1a80000011a82504c24c14bd62d3ef53b41f06f4d300b63409971c29b2d60c50990006c18c63ef53b41f00b97927f62371c29c41f0006048dd08160753b000,
0x7e56366b51213761233e00000135f1aa29a6de2d77ce27771320b69963d7157bc28561218b18d5422aa00007e93321a08a2d72d87ce5637137a051c6990291e42770000be0d16c52d12d707f1aa0000010992d292a4bd3162d98f50c10c71a82d52aa06e1aa2778ec01d02120d51109900006f6c12d54d300b01a6343160002d98f50c10c71a82d506e1aa3ef2770b70819312aa0000b50d16c13a33b623a29e00b6ce96327e0481df1ea0441aa00001a01f78a1a80000010991a84c24c14bd1aa0724d301a67209662d7116136c52770990006c11aa62d2776c57b101d6135115154fe26d1aa00025027f6a82d83b427700062339f29c25000001a01f7b18a542829b1aa0000011a806d07252f4d301a67271c09628738d62329c0b371b2f01a80000011aa1a800b2504bd4c16f94c45c238d10b4da29b2772d397996329c6232801a80000b00b30bf0c971b2aa34202d11e1576380d535427700029971b29a2d397962327f2500000011a84bd4c16f94c438d5c210b29b41f2d33161a8000,
0x4de71d06e7d59630c720d6ce41e27e0481ea1df04418d07307607751122460e11f12843815815731f18d00043248401d6a822018d0000010994bf4bd18d25001a4d31aa09900025008b08d4b44808ec0c08a500b8ba2d425000025000b6348ba61e4fa2522d425000007f08a21a2520002504800884f54fa2500000c00c58a50212d68ba25000001f1a88ec2d707f08a08b21a1aa0000012996c518d4d300b01a71b29a62394a41e18d0000011aa2aa29a2d971318d25025208b08d4b44767ce6997a02871e970c02918d0002da6c13422d97ce0d06091e97457d92d00bc20825202925200000101a01f6994f527708b2d87ce71539f33e2859065fa61218b18d54218d0000012d92da27721f6997ce20b5fa7156127bc9115862770000011aa2aa29a34208b08d4b42502d747671328728804570c1e96990292aa0006c135f1aa29a2506de2d77ce0d07137a01df1e96827d92082d00bc02925234200000101a01f1aa29a4f52aa08b2d74767137ce69971539f28533e90663d6125862aa000,
0x2772d90c10c72d506e3a705f29074c25896300b4e92942770006c062d2aa2771e11e260104d05f1e05350604180c16d22770000437a82772770006c062327764029405f1e12aa0006c08205107bc0112770000012d22504c87f82aa63a5eb2770b320d2420d133e10b10c63925000043643a0f60fc33933e0000014ba7f82aa06d06f0724d360b00b21708421809633e2aa0004bd4da4c190e4c45c215789815a33e0000017f84bd2770bf4c14c45035c210b10c33f6382aa0002d36c04d46097a00cd5100117cc29c2770004156c01966bc5eb63a18d1aa97c81f04704c5af0117b163f20d28e2500000c993389c20d0006c118d97c0460471e90540551e400b1e804d7189641aa00093398e4179885360bf89c28a0462900c918d0000017f74ba19664764809994b00b4ee01a18d4bf7693d606d06f07260b25065190354d0a708f07f21761490490e41e66501d94c0481df8700444840ae1aa09900024f60601d11f4840ab0af2531284381571583521aa0002d26c192a4bd6343162d52d9,
0x24231600025d1aa0ca1aa0006c198e5eb25d0bf20d28a29004631600099208b08d9942770006c17f84c81966bc9913b008f2500000012504b82774b776d4b163a18d4c83162d98f50c10c76372aa0d14e900b4da2a403355d18d0004876c062d2aa0c30c50c75100117cc29c04529b48500b4fc3160006c018d2d94160c10c71aa97c0460472905150118ec28e18d0006c198e25d2904e94da00b1aa0006c031662d18d1aa97c04c63f7b10115af18d0000b20c36c096505151001171f7cc28e31600064098425d25d0006c02774c833e35f63a3162770002d94885c06c00c10c75532d52aa06e0d15034e900b96334270e0427a148348d5fa77754a5a835f00003127e3b30613420006c062d34206d06f0724d360b63a00b6342170842180966734fa7b12d60cf2d433e29c04304527f0313dd33e0006c02aa0c30c50c70cf5100112d733e29c04529b0302b73420007bc93326d07577948f27f03103304a2a71eb6ca33e0006c07da4d42da0765110118ec2d82aa0002574876c01966bc63a,
0x43843b1678671251aa00000134224024448155d3b60b727e0300481ea0443e001122007508209322226d48260a5394381678671253053060ec2500002572589331966bc3a774c05f2901aa00000118d4b54bf25033e25d76d4b11aa4c82aa18d00048827753a3162d90c71aa1aa00006f08f6c14d360b00b07f63461e2d433e0006c025d2aa4c825d00002a02d4876ac6c053a62862d62962b03062c61e61f0880892aa0c54802aa0006c01966bc3b03162d90c10c725d2d58ba00b4e925d0006c04d262d25d0c30c75100112d708b2523160006c02507696bc3164c833e06d06f07208f4d360b6f100b4da21708490e0310334826f38560554d438d2d54d60d02428d32500009339662da5eb38d0006c033e2d935f38d0b471324233e0006096406c09844d42da08d0735110112880307cc20f2188ad08438d0000b50d193324235f00002a02d6c033e5eb7da4d462a2da33e0000b30bf9336e92420d12d107f2d733e0006c031606f08f4d399200b4da9903160006c02773162d91aa0b4713,
0x4e715e2bc2aa1637068ec0213aa27731600034e34f11452d2aa00011a16332d35a3650f127700007a93359d2500002bc16391611445e06852d2ec20c00028933215f1aa00013f4fb96203609726c18d0000372a36c12a54e700b63413f0006c096109550d96801110e00007b93359d09900000197113f10e20c09900500648848955318d4ee94b00b1aa4df61c8ba06d07260b61a6cc63408f07f21761425d0044da6f13dd90e03104c97c9900040000019712504c80043d22772a22a30314810423b701124f4dd0cb48262770b11e1253360040000ae6c024f2d80114d42773b73b80332770000042d22d92da08e4d427748401124f2aa0432b20314816650cb48262743843911918944600400026f2a30ad41e2b22b30312aa00004204426f3dd05e0481ea2770000b90c924825d0000a71966bc9913a428d6950b92482500000012d26342d506e06f9632d94de4e37d50c76a40b71aa4da5976ce3b303141629005f1aa0000011aa2443424814c86ce41e27e2502d807509348626d482539,
0xa02bc34200000900b1154e733e0680690852db0b75a56d90c52bc0542e009448233e00021b33e03f3b02bc47f0a033e00033e47f0a05b22892bc05433e00003615e3d82aa11411a32833e0c52bc16336533e0004841191aa06a06b09432d6d90ed0f759635b33e0000b60c05c06346c000600b1152db08308568c4e72bc9160de2aa2772770002a86c193595b00b4e73160006c018d48a48e4f249153e31633e3a727e0363b015e38d1145be34218d00072d9333b00000680690852db0b75bb6d90110c596f2e03a700027e03615e3420c30c55bb0113bb96f2e006a28903a15f2bc9160dd34c11a32f38d0004840114f15bb67c0b72b615f2480a044511911a32836035b0ec34200000900b1154e733e03f4fe0112bc8a533e00095533e0680690852db0b75a66d90c52bc2e091696f0211143d80363a803d2b733e00027e03615e3d82aa11433e0c52bc16336533e00027e48497e0361193aa11a3281aa06b0942e36d90a332d2b615f0ed35b33e0000b60c06346c000b1152db08308527e,
0xc00c159d07c3d603f3b027e0684803ef0004483d211a5b23d60680695a63d600027e15e32832f15f2bd0c20f70f93623d60002e434233e38d3d66344da3b43b095c3a733e00000900b1154e73d20c65130114fe2bd05428806a0916733d60002ec4480685181142881633313d20000a18d80862e338d00033e34238d6343b63ba3a71144844295f215d11945533e0000810912193b60006703b00683b33a700003503a93395c6e03b04842bd1e28e538d00007d93359d34200000900b1154e24e733e0c10c651397e0113a900c1144fe31d2bd15f11953111a36633e00044851611433e8d82ec06828816333133e00008108650a11427f2e30a11642ec06868b33e00026d6c159d27796107c27290c0370574e76e000b63495a31600007d4cb6c103726f4e700b0810912192770006c009925010e58931648a18d48e4bc4f24916bc53e27733e3a74da3423b40c35bb01138d03a6e028906b3b718d0004840115bc7c22b63b40000c30c52bc5bb01105428996f06a2e038d00003f0573b047f,
0x2db54b47f03615e21b11a3d715f36035b3280ec21b00006906b2eb3d60002bc36516333e0000b20b36c031648a48e4f249153e33e07c3d64176344153b63ba4850c61145f22e906a06b2886c768b16431600000900b1154e74170c10c651397e0114fe2bd15f41831d11473453241700011936036611a69a0ef35b4180004485163d20a00a10bd1142db08108648116432932a0ec0f535a4170004863d66344153ba4853a70c61142bd15f4160dd34b36011a46206a06b2880fc05432927f1643d600031d11a36646206a0e533141600003703a93395c6e03b02bd0a32b541500059d9333ef00000900b11559d07c4e73d63ef0c65130114fe2bd15f05428806a53211a4623d60004483d20a00bd11a5b22db3ef4151194174330c22e10825a60685de41615e3ef00005205415f36692c41700032832f15f0f70f92bd0c23624160004fc5ad8ec2b941500003e03f6c04fe01192c2493ef0000093ef51759d97e01107c3a91144fe31d11a3d60c61192bd15f3663d60003d23d60a03d6000009,
0x31a31d0dd41500000b1154153b408b08d2881636e111450a6683b400038d3d23b448401111952911a4170c64163b40002bd36615f4170000a30cc2e306906b08647f15e35c3610ed0f732741600031d0de11431c5184150006703b006847f3b40002e44866c008b08d08f2e19680110cc4fe7a400b1154e72bd15f2886e111422306b53246211a3160006c027796107c27203726f4e700b8ba21b0006c010e61b10e0002dc6c018d31642448348a48e4f249153e4f411421b07d2ed0c12ea0913b600b4e711528816333118d00021b6343b40b40b50c658907c48611a4153a795f15f46206a5b221954b3b315e36321b0002ed6c007c3b403503703a16195c6e03b02b47290a39160c52b63b40003b40c30c52bc5bb33e01103f0e016345d06806a3bb11a28905427e15e32f3b40003b42482bc03f0b74845bb0113b40000a00a23dd0363b03d66d93d03b404c27f3b400000900b1154e721b0b40b50c658907c48678a0114fe95f15f41621b0002ed33e07c0a00a20c00c58a50211193d66d9,
0x6c009925058913f48a48e4f249153e0ba03703a95c4e76e000b8ba3b028906b2810ba0000ba0de3e34858ba08e11428915f20c21b11132c11996f3bb59b08511a2aa32f15e3dd0a02480b80ba0002e90a20a32bc35e54c0540e34510c22b32aa00031934f0dd20c00003e3b02aa08584e0de00000b1150de21b20c0a00a22ec0680690852db2aa6d90c531648611a3b40211191aa08a2e10ba48103d16452e11491d16332632e35d0ed0ba0003a53b796f04c2b22ba8bb3b40000c94cf48116424c11435d54c0ec0f532631600003e03f6c04fe01191d21a2aa00008908e6c051b0111194fe28915f1aa11a66474421b00034f2aa0de0de0006c196196203703a4e76e013f00b0578ba26e06b28113f0000b20b36c010e21b48a48e4f249153e31607d3b403703a95c4e76e000b8ba3b028006b08621908d28210e0003b43ba4858ba3a711441541608b08d2884ce0112190865f31165a55a66e10dd2bd05432a1642800364516342b23b400048438d01111979752967311a417416416000,
0x1206ea10e0004845f80f00006991a86e312e0de0db1053250ed0003269330f317132515c39b0de0000ed0f03200dc0001451484671a437f0ba0000015066540050064883ef06554354718d10e0ba48342448a7784f277753e4f41140093427179762ed0dc08b08d0de03595c1616e17290090006700de1aa11511a2210113e40de0006c00dc03503703a16195c4e73b000b8ba7296e106a2820dc00020c8ba3a72ea4840110c11194dc0dc0e015f1aa0683b30362820dc00000b11513f1aa06a0884841192ea0c10dc15f5de0363ad20c00032c4610a30dc2e30862db3277420b80ec35c0dc0002883311631aa0006706c04f54fe01113f0006c000908b08d08f2ed71797648611a0de03516195c6e17290090002886701636e10dd0e011545d0a00a28b92bd8bb4540c136315e2b20de0005892ed08908e2ea00903a95c3b028900900000963425d0de28948611a15f1aa0e54620a20a32bc0542b316436400900003f3b04d60de00000900b11521f33e0110c911948611a4fe28915f332009,
0x1053302aa00000107b08769f2144c569b6e393427c1a748121b69912e0ed6ea21b00004e18893327c18539b16a32527c0000882914856c16c43a116a1bc6ea0f00971856876da17143d21b00007b0881153364b06569551380de0fe18568704917189015f3346da09748472638c1b71bc36e1bc00000189f6c51451aa4e20dc27f6c492723723c0bc14500007b08796f2e065e8a510e0d028c9274856c427520c11515c28d45703c0dc6e812094f44d0bc0e33c315e34e0dc0000b30be9333f420c00093318d0be0d12912936c40b327f28b96f2e08a50c92dc0652753f40851aa27e0361ee03e3c21aa00003c0493c21aa0000b114518d07b79d27f8ab1450002df2e178a96f27f2916c418d0000012140ba27f6c429129292778a2df7135b604e25439b94d6126e310b14500000196f2e02e10810920af8a528d21069f10e6e30ed2916c427548515c1150de1204570fe12e1857b30490dc88e15f3340bc6da09748472664a0ba4651381a738c1bc36e0ba00001a2e06bc7f91968a543e656,
0x10e21321b3220dd00091093318539b1713261bc00015c1bc10e00043f5f70f00976da28b43d16d0dd0002e336d36f1b90dc00089f6c50ba3200dc27f6c492723723c0bc0ba00000107b08796f0dc0922e065e8a510e0d028c9276c421327520c15c28d6aa2aa0dd33a33611f0dc0004b093318d0080be0d12912936c423827f96f2e08a52dc06567a69c94f12333a11f3200000b16c118d0ba27f6c429129271396d0296990ba00007b0874b06c196f2e00af8a510e0ba28d2136e32aa0d065d02996d12e13127515c3250ba0006f221b27516a3203251202aa00010512633a21b0000011454c04c26d776728c6ed7b12aa65e3164e221b28835621407e69f4c533e4f60400593363c20c827c3c305e1ee14500006579d04028d0bf35607e2db35600000107b08769f93433e13828d21b0b20ce72a3f947a0d04851a403c4791a236b14837521b0000b30bf9333f433e0002e19339689700c96e407e53c0653f43160000010af0b028d2e14e221b28804069079d21407e69f6e31856ea668114,
0x96d7133ef2540291aa0006c10ed1262de2e289f00b0c962d2fa5b009221912600007b08793320f18d0007dd3422191450000d160293329329162d6c427f2dc0878041260000010ba00b1dd0dd0ed12663462d29390d8820d127e9265ab20f21907c0ba0002de0be0d12381260000b00b12e20ed0002df8ec2e18ab27f96f0dd00000189f6c518d0b10d12932916c41aa27f62d89c96f32010b67a43e43f11f0ba00000100564e6567f701a01f4b14ba4b354f76c4e714568e0ba6d710e4b64c04b876776a6ed28c7b14b993413813a1bc20c21b4f63360de03c0dc0dd0ed03c0000b20cf93351047a03c16a3c344a35212615e3250e633f03c0000dc0dd0dd00007b0de0de0000b30bf0c96e407e33e0652db21b0000af0b028d3360dc0dd0de0ed20c0002e13160b01bc00008908e08f53410e0002880591856900ed6991311353300ed0004856f228007e6687b61303250ed00007d79d0402880de00007b0876c159b69b1a727c0dd69912e6ea0ed0dd0002914856c10dd1151bc16a0de0fe,
0xcf40d0ba0002df6c063428f2900c79670470cf5100110dd06906b3b807c40d0dd0009335032dc63462d7bd23c00000120c07b07d4cb48a48e4f248f7772dc53e23c2aa7232944fe0118ec20c0000c72934850cf1153d22aa00000162d2934830c14e954923c00020c23c2df27c0117cc8ec2910c178a00b95e28e20c00093327c2e486c07c2724f24fe29427c0006c15032dc62d2930ca4e900b95e28f23c0006c020c23c2df0dd01127c86c26d89d4fe29420c0008ec0dd26d2e196f0dd0006c123c0685032dc62d2930ca0d14e900b92607c54b21923c00006906b6c023c2df20c01127c86c26d4f24fe29420c0000c793329351027c0006c15032dc62d2930ca72c26c27e4f223c0006c120c2df8ec2e108296f21a26d07c48a48e48f72381c0c72ec20c0006c15032dc62d2930ca4e900b0c60c772c41207c3b320c00000164e6567f74b14ba4b396c96e0ba01d02168627f6c318d50d2160658930ba0000ba18d27f6c41261aa2de89f00b8ec1dd8ab0ba0006c59279332912928ab79d,
0x2e108b2521190000015030f062d2930ca0d14e900b0c60c78ba2ea07a2e906b2e30f00000f01190f00004bc9336bc35f2930bf6e928b04729111900000128c0b30bf20d2db6e907e07f11911600b96a96b0f00695100857a44841aa4fe0f000026f94e6e20e30e431432b1111aa00000f01124351000b96a1197a44424551111190005c011600b4ed96a96b40847e0cf7a40f01114510e43390f00003f140347d6e211643c44415d11600000164e6567f74b14ba6d74b354f76c4b64c096c4b86ed76796e28c0dd4f614461b0de3ef72421601d1aa00b21508e28804005947d0c80dc0af3c30dc0001dd96d0402871aa0000017f72154ba08e54f2884c00594c42806c41aa65793413813a0dc0dc0002e10cd7b12e44b41440000010b00b30bf0c96e921b00b1dd8b92380d12f106596a0dd6579341381a313a36d1443780dd0003ed4044811644414521110dd0000010ba0064883ef06520c03503703a95c4e76986e000b72923c05e0dd09934227748a77848f3b62dc63428f2902800690c7,
0x29203e0ba00018d8950923b60f400000127e5ab20820f0dc01d07c1f068603e4320dc0000855ab2f96340f000000120824907c0be48403f1f54804fe0b05490dc96f27f0f01654601640dc00030b30c4478880f40e83150f00006156ec0e60fe69d0d834b0dc00040e4813ef1450ce27e68601d5ab21907c4110ba00000103c0ba0dc0064883ef0650f003503703a95c4e76986e000b8ba72905e1196f313f4f220c4b84b676c4b163428f83971029203c0006ac6c013f4f277b28d29448e48f4bc6bc2775eb2ed25028128206b20c00026e26f06b25028113f00000150311928f0ca25d1190000010020bf20d2db4216e907f73e96b5101190000010f013f11907b07d4cb48a48e4f248f77753e2aa7232948ec0114fe0f000027c2880110c72931191190006c020c4bc6bc2f186c28807d4cb4f22943a713f00b13f0009652772932f10002e49333ef08d08f86c2724f26702942880000b493371324227700008b25223c00028c28d6c04f24cb1aa1190112e451020c00094e2501aa0007b1,
0x1d0211f00df00078a8ec2910ba00001f1a82918ec03c0000014c64e800903c4ee7f200b0ba0dc4ba7f70050068ba3ef0df03795c6e08557bd8940576f15a40692802507f60090002938e49099339550360a76cc7cd95e28c0c76f07ad3b30695d70df0004bc54f28c7684c20dc0000010ba0050063ef0650dc03503703a95c28f6e08550a78944b36344b10577293ff0680694816c60f07e50ad0cb4820802e80992190940df0f90ba00010b11115e16133c0da0df6cd1b51bb1bf38c0df0006156ea1740e630c0f900024f6c00116c63b70f00002935c06c08808e49090360a788295e28c6a46e50c70b70f05032942927234cb26d1aa26c0680694817dc48604a05b1ea4821e80dc50c09430b6156ea1840f34600dc0000f007d1450683b30f000027e6c006806954b48121907c4110111f003d05b68d1f326d4820dc0946156ea11a12530c0f934b0f000011115c8670dc00000164e6567f701a4b14b390d03603728c2938808e40a741e6a46cc6e51dd0c70b70f427e0f080b0ba0dc294,
0x612646ca4e00ed60441c0f996e6c31f301501500003c0ba96e0df03c0000010f04c00dc4c26d76d86ed0dd12600b01a15e4f61440590618b918d2800dd00071b9332996e941c6c415e0000011a829a1440400450590612962994f70af6c51da12618d8a10658a212600068e10e6e312628007e73b12600007b0871261260004be15e4c096e4c41bb00b0dd1dd28d0400dd0001a828d14404005918d1dd0210de7b141c6c49481bb0009331116e91a800001a01f10e7b141c6c411129a1bc0400592960af0de12607e08728015e00000169f6e31856e80f317116a39b12600031e3250f30f30000b021b11100000126341b6c40f089e0612646ca4e00ed60441c6c30f996e1f362d01500b71b0f40f00000156341110150002948201190009330ed23a62d5d20f40be11100001502102978a8a58ec2924e262d30201500001a01f6c11a86ca8ec29289f8a51eb1f641d6cf0ed04c1dc2dd2380294e25b606551a16344011545e0f900000103c96e0df8ec0ba00b41c96d2646c32921260f0000,
0x1791060922131283210e816727939b09717030e15e00001e2832f64b09330070970f04e83a517030d30e0e81011030e55201061461984771ce1cf2c11060001973844771061ce47810600037c38214614600004d05828b3c20b91440002f64250670b98011143c20582830971a46ea0f03a517030e1030e538912600004218a93330e17039b0f00000400596c80b92600659323c20dd00000153a48864964e6567f74b14ba6544b354f76c0dd0156d74b64c06d86ed4b87670f000b01a96e8ba12629a0436010408971dd0610150000b00c971b15e2962990406c42fa18d2661260000010f00f929a0b00c91a829603f1266c441c2666c523b8a34417dd80b16443c0f00002688976f44b412600004004f05970f93305c57f0657e00f900000101f7bc41c8976c57b10f029a04004f0597e006557f0f00000b00c929603d04123b8a32667094c57dd69f0f000000126341b6c401500b01a96e0f089e06126453f4e071b62d0f401500093396d0df2648ec29129262d0d10f40f000000103c060,
0x9747f0ce33931f1021020000011922f93026940b14e202923819200007b08769f93216423b8ee1705e36ea1201631796f630f1876eb1a246619b4671920000b98f99330292f64e21640000012916c52f996f2650dd26407b0879322f069f1060c923b8ee5e36ea12044f14465916415e09750d1281920581812900ce3491060002792830921673230fd3211920003a54840ce17030d30e1031200e534915e0003c23c69339551442a74e85fe0ce24d2660290876ea4e412817933969e18a48409728309232114400000115e03f10604c28b0b939b8012628ee0971815e31676ea12031f1060001060a60b98f928b47f09719211533c3341701060006ea12016333517030e34910219200000123a23b8ee5d45e36ea10609247d2131281793210e816727909739b17030e1060002834856ea09712016330f3a517030c30e1031921463491061a81f312e1041bb1060001921973841920001981c13843861481a24671bb0001891061a80000013c66619741442a77479373c28ee5c35d61896ea,
0x60f15e0000ad0b16c00f42912924f71060000470536c07cc01197c3a450f2940f40002912920610dd00064964e6567f74b14ba4b32636c40f40dd03c03c00000100b01a10226418d0f46c56e56cf2921642380f400000103c0600615072646ca11910616415e1f367601f96e03c0000b00b13011640005c060485195329167d0044e70156610c43013026d02384e202915e00000107b08718d01f6c36f59321ef1f62658a547e69f16423b5e36ea17969d10600000128c0dd00b01a10226428d18d2f96e56940b12380dd00006196d1020000015070dd28d0410432600656f22f96c32656ee05908508727405f2f80a69190dd00000110296e0dd2f90b10be6c56f22910602e82384ea1f30290dd00093318d2646c36d80dd0dd00000101f1060600612646ca9746761eb1ef04c1e81026c32f90b10be6c52e80652380294e20763025445b615e4501234631020000012651920b00c923b5e31022f96946c52e82380297f008169f6ea12030f18769310200007b08769f6ea1201798ee16715e,
0x6906b1bc1bf07c1cf0564f72920c24820250002712919330b74f328b04d1cf0004875c06c09554ee54502502500031029351d5ed1bf00043709902506906b08625f0461bc09191c74905626e1bc0003024f80c428e0b73fc1bc0000014810dd0b70c38ec0256c82940572935150250001921bb5ed5ca07a7df1bb0004256c007c4f33101bb0004370992ed19200000119206906b3ff0a615e00b4da88119b5030f428e8f70570ad2420a504251597c01148507c07d21a0826a315e0002e86c03ef09925064297c04f6a364696f01151519b00000119749050750315e24b0f44f90115e349230c6360820862663a497c04628f8f751515e0002e809925060f1970004006c06e515e00b4da1920683ff0a60bc8812480ce29005328e5150110cb24919200019219704705397c0f42e83a46461920002016c01970ad28e2912920dd0a63ff3a497c68504f6c61970002e893318d6757df97c1972670552681970005946d00dd0830940cb2e51970006c05032e818d6756211920001062e8099250,
0x5e38c26151881bb00015e2f90ad1920a62f819b0452b803003156d1920002b703003156d19b0001920440513d501150919200000100519704205552a07c4835e34926085ee68921e30c5016361358ee08015a5a21921920000df07c4850219830460502b90af1eb59f2f80bc3cf19700026826903103304e0df1eb0df00007a51d15e0556836080af96f5a006806a2f841130319291b15e00010b10c6890d70d931b19200026864603103304e0df1eb15e00007b07d52752a1922f90ad1060a615e7cc01102124f1060000690864b05260025b90469833b640d47d0a61920002f91060a60ad2b803003126756d09121d40d9830512725d649250b15e00010606809121d47d0515e34da27249227150b1060002235e349230c63608147d0460504da0212670331eb1060002e819719b00b0992504da2a57df0a70990000014b34b115e02500b4da63428f1065030f428e0c38ec0112905150250006c01060aa2a46a40520b728e10600019231007a07c2ed1060000015071bb5031065450f4025
]
private def chunks_g0_1 : List Nat := [
0x69d15a19700000102a06207b07d3b652752a26f1c46e52f906906b08625f26e05604d2711c400041448505626e06a06b3028950ad0af2bd1c46d301124f0a619214b1c92c32cd1501c40001071920a624f2b801104d1eb1c400054954a5e219200014b1c92c32cd1501eb1f604d2b85d310700000150710619206906b1bf4ef2f80a61070470527cc01102125f5c40300821ea51d07c2201060001071c40440515cb0111ee1070000010694880151bc48b4fc50348e4f90ad0bc84b2b924e1dc04250c52a48352f5d45e321f5e25ee14e1351cf95e5e55cf1c47e41c40003cf5090461dc0000014882503ef06548b51d6427781bc4fc96f15e0694f951b0bc6830af1f45d45e349224e6155e213514e1cf4da5cf5e51077e410700013714f2cf1cb3911cf0000310337b01bf00001102197f1bc0000011920470520537cc01102125f4da50f1bb2f90ad24f2510a647d3d70800bc3d004551d07c48641450c5d45e391b30c5e21775e031c15819200007a0830856460452682f86430a63d00bc,
0x3f59332480002419332410002439332430003f79332470003c793324600024093324000024593324500024493324400024793323f00024693321b00023f93320c0004ee9331f000050f9331bc00000f0118e51bc50f59700f0008ec1c40440515091cf0004fc8a52b91c40000527cc0218e54da3d71bb0006c115e0a70aa0c75076e500b4da2a403355d19b0005ca10607a7df15e00007b07d2ed10600000109949050310600b4da1c415e0a50a70aa6e52470af59755d0331bf2f907a2b60531bc41109900000115e0470520537cc01125f50f19b0695c40300821ea51d07c22015e0001bb2f90ad24f0a62b60bc3d069241419214b1c92c32cd15019b00015e0691bf2f80a619707c4850450562665c40300823fe5e40bc15e0006426432b419214b14e5cf19700015e2f90ad1970a62f81cf04519b15e00019704404505651d07c4861cf41419214b14e1071970002b82f803003156d1cf0000bc2480af2bd5d31070315cf1070003db48519704207c3e354919214b49214e68930c11e5cf,
0x1e29331e200039c93339c0003c99333c30001e49331e40001e39331e30003ca9333b80003cb9333b70001e89331e80001e69331e60001e19331e10001e99331e90003a09333a00001e79331e70001df9331df0003cc9333b40004c79333b30005159333ad0004fe9333a70004f79333a20005119333a100039e93339e00021693321600047a93339d00021593321500039d93339b0002139332130003f69333910004ca93338c0003a19333860002129332120002149332140004d49333840005069333820005439333780007d693336f0003c893336e0004f993336d0002429332420003cd93336b0005079333560004ec9333420004f09333340005039333300004e993332b0004e29333200004d393331f0004e69333160004e79333100004f293330e0004e59332f10003a29332f00001e59331e50001e09331e00004fd9332c10004ea9332aa0004c993328f00039b9332880003f493328000021093321000021193321100021893321800020f93320f00050d93327c0003fa933277000,
0x7cc0118e51bc2b610700000f8ec0df0440450564cd6461f641454919214b49214e30c11e47a5970c441006859203140d55d1070df0000ab1bc69d15788847a00048507c07d1970311bf2b70df0552b992c0af4112490bc0df0003561bb6340217cc1cf1bb0001bb1cf00f1bb00089b93347800089c93347700088493347600072e93346700074c93346600084393346500080493345700084b93345500049381445000084c93344d00049372f44a00027a87b44400081f93344100072993344000080b93343a00072493343900084d93343800082193343600081393343200083f93342800072393341f0006d79334180006c39334170006cc9334160007cd9334150006f99334120006a793340e0006ee93340800069b9334040006a49333fa00065f9333f900066f9333f700062d9333f60006019333f500061b9333f40006209333ed0005279335da3d70005709333d200009b49349d59a3cd0005679333cc0005719333cb00058e9333ca0005909333c90005519333c80004c89333c7000,
0x103c00500648848955341948c7783ef0253c700f3ff2cf0565e60df00b4da0331ea04d19b0a74152b400f00015e19b2cf03305649059f48507c07d3df88d19719b00000200306226019b3ff00000148819b48b48e5e60311cb5a25e82cf00000103006248848b48e5e619b0000013565e615e0300314903301cb5a20df19b0a65e80520565e90df0000460500512b02c500000148e5265e60300311cb5a25e80520561cf0111bc53992c5cb04625f40508153d30307a07c5cc52726674b5e35e117230c19b0000b70c22b110700000148e5e60300311cb3ff0a60df0115a21bc5e80527c219b1070df0002b72b83a21dc00003003158a1cb0005c35d65e214e14f0991bb0003d55cb0ad1bf40019b00000100200304605048e25f5e603156d5a25e75e80ad47e74b5d649253930c1725e110700000148e4fc36d5e603156d5a23ff0bc45524e1dc5e87c65398cc0df0002c52cf1cb09900009919b4903301bb00b4da63410700f0df0aa4150c755d0331bf2b641107a07c52a00f000052053,
0x1200003c29740f90581892662a21200600f00cb47e6ec17969d1030007dd6ea1030f02790972fa3010ce1440f00002680f00f00000421676ea2681260ce1442fa1031030001793396ef0e514400027c1a81036ec1793391030003017dd1466ea27c1a81031281791c01c13889510e66eb1051260009277dd6ea2101791a71202fa14412612000007e6ef0e52101a73390ce3021261200000f903c26628d1201b707b3020b003c0002ed47903f0406461b700021407e69f40828d4c59322ed47903f02533523b8a36f60f21702882621671a81200000650f926628d21407e69f9324044c56619341381a20251a733523b8a36ea03c03f16346b1b719b28e3736c54816ef1ef0fd18906038912019d03c00009727c1283231a80006ea1631796ef19b0002832914859271a424d4812440df3713751481200000ce3021a80df00023b3c24794ba8ee9740042103202140390584be5d45e31892a26ea12003c1797684c49341a21a76ef0e53390ce2f63020be48106012603c0000b90c92f6025000,
0x2fa87e0be60223800b23b5e36ec17945445112810e00008308584e2793a41030003ef2aa03c0a735641541600b8b95d703c00003c04004305970f0f900b05c4795635f68cf2238af10210b1dd4811e601d6c50df28e0a60f011f35c8a407d8244ff03c0003113611850f00000d60d73130df00028d3304791b703f4cd03c00001a01f10e7bc0f935628d26603c68e4c593413813a3350df0f007b1641b701f0009322ed47903f04026608702523b1146f60f21702881672621a80f00000651a20f92669320df0c90253020870df00023a23b0f911426610303f0f028e47d07e6026ea1ef2901636ef0fd3490df0ce0602681200df00007e3011466ea27c1281631c16ef0fe95112000001e1894856ea0df1631812101a738514837619d3890df0002831260ce2f53010970df2680df0000581201261307dd6ea1441671e80f00600f00001631796ef2136aa1440000be6c547e69317a69d13000023d47f1a43713751481260002832914859270290cc1f16ec1631795ab38519b14845246d130,
0x5c35d65e214a14f1c72be2bf1ce13000028e0ad0ae2fa07a2fb12600010615e3f510e07f23c01125f04d1e610e0006a33f503c25f1e046607e4210a610310e8af4c48c34c04be4ba1e20616c842507c08e6d024b12033c18b18911433270d31210e0000f60fb0fc32c12000051b1e301110f00010b10c0df34934e4450852ed08e0f60fb31910e0000b925d00b6c81e41030000a735641541600b8b95d70f900010615e2663f503c00064964e6567f74184b14ba4b354f6d876c0dc4b64c04b876701f96e03c12610310e1204f60400435fe0f900b8af10b8ba10f5f68960df1e61dd3131851300a60a73b70ab35c11f0fa6db0f06c514413a01f0004714751bd14400019f1a036913a4731b937c13a0002fa6d26c513000006581516407a07b4b00026425f63f500b0f926612000047903f0404cd6461b70a735600b5632ea10e00020f21643901d7bc12028d10393270810e10300006543a07e21601d7bc12028d10393270810e1260009334667e012000010e0c98f900b30208e21510e000,
0x19f36a10900036736819f10a00014a1c72bf2c010910a39010900013a13e5d51300003123150f81260000dd06806a08808d10349033028d04304f46625f3f507f26e1260a60a747f05f10f00b40c2681300dd00040d8ca07d0ad0ae22248411a11f10b10c12313066313e5e213a1254643120f813000013813e3673691ba13e00014a14e1c72bf2c039010913a00011e8e131913000035d18018835c12300033533c12011f00018118b45b11a00010e10615e0f02224664210a62a210311f10c11a8c312045b18133c10300044518134a34f12011f0000a70aa2e910e00010603c2692520113ad0f00000f910e4908cf28d04304f62346625f3f507e07f1e00dd0dd0001260a61484ba4be4c04c48ae10b10c0df1230ad29147e0dd0113ac8ca08558f0f011f35c8248a407d4ff0dd00007f4810606c80dd13a35c12307c07d14612300048512313031c58f1230001e20606c80dd0ad24b13048507c07d08e14610b8c311412033c14800013a3123150f833635c0df14600018518831313a000,
0x4661e11e23f505f0618fc28e0c329010c0000dd4b34b110f10c1151092934240576460dd00003c0f01150000a541524210f0003300f41031092920ad0ae24288005729410c0006c03a497c44104e81805405588f3a200b8ba13f1090000f02920ae29405705f3ad01123c26607d5a006827110300004304f97c0f000028c0dd06906b10910303c35600b8ba10e0dd00003c0f008b03c00000104f46621725f07e10e4210a610308f2ec10300049033028d04304f62346625f3f507e07f08622210908d08f25010c0a50a74158f705f2710612a910900010c28e47d8f700b05e0ad6e722428340d1e106119214a2a914b1c81c62bf1512c710c0000a62d90672fd40d47f87800b0ad1e411a46311549212331a0f610c00010f00b10c0a710910900028e8f705e0ad0ae1e14ba4be7684c48ae10b10c13813035d18b18a46410c0000d70d931b13800011e12618b3190d935e1300000a62fe40d47f05e0ad0ae11a11f10b10c48410912545b1260d735d10900013010924b5d513810a1ba147369,
0xaa35641500b23f0af7ad21907f26614513000004b05c6f401102165c22022106813a0000f42b20a61230ab0af4550bc23f13000010c11503226507f23c0212191230001f310311500006806a08808d5920332714840214294144d75e34925d04d117045416c10c00000148e5db0300311cb0f405c5a25dd1090005c43d72235d35d45e35e210300003003104d4d708d56b0f40000dd4b84b676c4b110310c1090f44246460579092c100b4da0dd0003300f42920ae0b73fa2932940570f400010c11542464612315e35600b8ba10e06a06b0f910c0001e105e4401230003301150a70aa0c73563fa00b0b72948ba29211a7ad0440f906b1aa67311500029311511a0442947ba7c40ab0ae0af1bc45501123c23f3020680bc8ca1150001e204a05b1e011a0005c06c01190060446ca1e21150006c13a41e206174590910c00010c1031150a735600b8ba4da4211030003300f410310300010c11a64612303c0a735600b8ba2ea10c0003302941196f41bc01112300004205f1e111a00004304f,
0x5e21c95d32410f617d13433d0df3610ad2fa1c71140d80d800031a31d1360f633d35c0df0f600013416717d1c61c71c931133d0d60d835c1723920d80000300311cb2204d700b08d5a22675c90860ad52464d5d649262e31217317d33613835d1300000010f412313e1f35c42230f93020af1034ba4bd4c010c4c44da21907f2655995c810c0000219830461eb10c00010c10313010300005678427113e00024a2b847f0690ad5185e34927dc21962e63633635c0df1300000685920562711230000a624a2b847f0680690ad51859f2ba48110c00b5c35d65e21c71c911404605025f07f26510c0001ef2c32cd15011400021948507f10b10c13522126512831115917433610c00045f46318710c00010b11433533c17710b00010913013a13f0f413e10c0ab0ae0af4552b823f0bc10900000229f10c3026490060c42bd59f47f12310c0000a70aa0c735600b2bd03205c7ad21907f26513f0000a62b847f0c27842ba13e00003c0a735600b2ea8ba03c00049033010913a0f42b20a61300a5,
0x3c702a06206908548b48e87d0215db10c00007c07d08908e4cd04448613a13f2bc0af3031bb1ea14503359f2b30ad10c0a613014e0991c32c22cc1cc09900026e0482b24d61305d31450000300322b24820a61305d313f0003d33e353013a0005d45e35e21300000454cb1aa1301091090000aa4152b30331bf0f906a4821340004853c700b52210f2bc1bb13000000103003205927248e5266478109550052710694d83ef1aa1e50854cb5140d85d64925db02130b23c1716ea31518410f00008908e0f61090aa4152b30334821090002bc0af3031095301ea88204e2b356d0ad10c0a647d19710900024f8ca01123c10c0000010650af3d348848b1bb1ea48577888204e08e50056d5dc5db26e53911f6e313510900003205926e0f60000302710694d804e2680d80000420434cd64603c4903301090d813f0f604b05c7bc0111bc2bd0c430208d1230314d703c0000f412313e3020af0c42bd0f600010c0470526d313a01125f10f07e07f1bc2bd1301231f35c422100b2235c35d649262e,
0xc530310c0000010300324888103ef0153c726e48248b0500c20c448e5c45d85db5303dd5d910c0000454cb1aa0d652710952896935600b1090004903300d80aa0c730363506b0f91090004853c700b5220d82bc1bb0d800025000f0d810f0550d800008908e6730f62a83302bc0c40c53030d60000012a313449033010909910c04464648313013f08b08d26514600b5d64920d61150311cb5a25dd4b49831eb04809900003359f2b35a20ad5ce2fd0a631b12807e86830b0f28ee6670d60d600026f31940394917a12831d1280002218b901126f1461151eb04814600003359f2b340d5a20a60ad5ce5e34925cd1460000014883ef13f48b11503148e1cb14526f5a28ba9835dd13f0002b25920a63020af1151150000310484d714500000100602d03304448859f2b35535a25d03ef48e4d721a13a5d649202151e5db13f0003fe40d0bc13a0000300328102b23020a60af1151300002724854cb1aa10c2bc1bb3d350e27102108523c1f425f26604a10c0000010020304888102712b23ef,
0x10910c0d60d60000a50a70aa41510e59c23f0af10f0002a84903301092690530552bc26607f25201125f04626e50497f1bb1090000f62bc0af1091bb48350450e6412701090000061ea1f588204704e26e5003c71f256d01121a4845df4d653911f1356c210900009910910c10f0a70aa35641500b0c78ba7ad0f906b1bf4820325d109900000115e49010f04464648311513412808d3020c00c40c548203359f40c1300114b44ce00b5db40507e25f3fc0bc2b404810f0002493e00bc1300000014883ef12800b48b5d648e49213030208826f66c5301455db12800006a7b20333020c40c53d713400002a0c00c40c55c08a548264903340578407e86830b40c3fc0bc55d16c4d05e11300006348ba26f14512806a4dc0113020c54841280001284825920c441012800002d0337843ef2aa7ca13a5d11280000328103020c40c53d711500000127248548e00b10f2bc8a50211bb50e5db10f00000103048e8103ef5db0218a58ec96f2ff10f00007c07d08908e4cd04467315e33010c2bc0c4,
0x57684700f00049301500400f0a40a80a97362452406550bf71f03c09950448208e7345227370040000f07377a325f04704d2b809900036e01f50450e2b248208e52203c0000432b273704d7a325f01f0003c943921501500049300400b22822b4c20b60c04c071f7696b549a7743b300948354807b3de8101e03fb07f59400f00006209a09c37815e3b336b00b00022b4930b60c071f49c49a4983b31e23f50311e004f59240f3fb58f84e0090004934974bc54f7757687726b57ed09c36e24571f0040005c095495500428f0090151f038200f01f4887f900648955348c7783ef0dd3c703c09900b15e0d60010d80440450510567ba26f0881153020c41344820010004906493c70d80d80000a50a70aa3563c741541600b4da23f0ce7ad0f91bf55d00b00000115e4903300d804404505105664648326f10b07e0888ba00b25f0479833025090115c30af3d75e21c951f1141c71030315cb0010000012724854cb00b0d86460530552bc26623c0110211bb5230d800007c07d08908e6f110f,
0xb00000f0a40a80a97b124227708e2f28eb25f2d767e26503009f2a201f00000b01f4fc7cc26500b00001f8a58ec2ff08908f51b01f0000437bc2660d600026000f0a40a80a97b101536e2f32400bf2f21cb2a201f1d955201301f0000d606503c03c0004964bf5557697761e20310331e05768470d600000b03c4fc7cc26503c00003c8ec09903c0008a52ff07c08908e21f09900000f0a40a80a97b12400bf8ca8eb1cb25f79e2b203c00022824b3d309b7bc09f2650302a200f0004974a74bc7e87e944d25f05f07e8eb1e251b06008f27100b0004938836ac48955348c0044194bc76900b21200f5b509a09c24824571f00400006906b1bf54821043808208672b0f022822b6a32660527b003058700f00000b4965b549597c3b382c3ca00b00049303c00b00f22b71f6b549a4983b34411e500b0000a40a80a99333562400bb0bf09950448273473779e25f58f74b8ca03c00079100b00f0000044bf55576900f7744997736b538c3cd20f07f8eb2f26557b72400040003b31e20311e0,
0x8a58ec2b91090003f05545662282f80a81030004974bc7e87e944d47c79f05f8ec1e206029109b2b70dd00000f03c4fc7697cc0dd1033c80650736b37745b55ed09a09c1f78eb2452406552b988d00f0002120dd5b509a24839d1cf0dd00006706906b21043808272b2281cf0dd0dd0004fc1031f94965b507b09a09c4955ed1fa01347924065509e2b910300010374b96f21c25f0461bf5090f91ed0421030004fc2655980680dd4981cf10949a6b524210310300004679e26650904204479d10900025f7a32660454e10d80a82f81030005ed0f90460dd8ec1c40dd0001e51e40330f900025f7a30d80a847856e0dd00022824b09b09c4e13000d80002604196ac3c81d926404304f1e20331d703c0004974bc55026039c06500f0004f523c00b6af6597e802e02f2657cc1e200b00003c00b48c48b6ac00f06707955573179f26503200b0006d821407e0894fc1d901f03040800f8a58ec2ff00f0003c100f0a89322b200f0004974a728801f00000b4bf78576901f8a58ec2ff08908e215,
0x5750d68081140001348ec10b10f0008a50992ff08908e21510b00088301001413010b4984997726b51091153ed12810900010c1341155761283ed0a410b3f522b10f11410b00036e0dd13400038c43920f21307f1300000b60b722a12800009a09c3ed0b62451150000c09333de71f0a41140000300328101e50495c122b4830a60b60c03f44864503fb08542210f0001e01df03210c0001e71e30300328100595c122b0b60c040f3fb08584e10b00047c3560dd0f909b09c36e2452400b93d40430453d30bb21b09e2a21cb42508e2eb10900049379179220d22a6e90f900009a0a47910dd00049749f4bc54e77500f7e63bc58377101f7720b66b522b0a924500f00009a09c24636e2450b600f0000046ae7eb31000b02c0f91e067e5c18470461e202f22b0a62b77478660040007e944d03900b00000402600b0dd00f4896af6ac02e02f0f91e27697cc5ed04656b1093c857b5b509a09c3b46c50772b92451f78eb88d0040001095b509a5543f02466558a52b910900058a7b22077a3103,
0x2d02f26339c10920907a07b1fa06b2251150001d926010939c0420432640792630331f612300022f56409c2452400b61150000650747961090001094bd1480264bf7688830100146ac4890f94c21150f90000dd0f913006509c13f2452400b914712314604705225f48208e3e204552742509e4800300852710f90004f54fc7cc23c26514800007f08a25f41348205607d4cb13e04d1470002022655a00320500013e248200a06b08e5c625f52707a04e26814600006a08d41348203305607d1234cb04204d25f2680861230005ed39d06513f09b09c36b03203355480713f00079113a0140290a86e67f30bb57a2ad13f00010902d4896ac8830264f523c10f1090000a40a92452400b611400010948c48b6ac1d98830264f523c5fe10f4986b32650300320420431da7310791f60295641148ec10b1090003c15799282288dc0a81140001090264f523c10f11413f8ec10b1090000dd13a09c2452400b93d40430451d93d30107b124740b79d13f0007917920a90bf24013a0000130291d9,
0x2b786610600400010f02e2bc04b2b70c248291d10f0000462a77c78662b784a01022e45002623c10f10f00000f0f911576913a11414a22b0b60c01466b02c513f0f900009a09c2452400b614a00022b5b50a60b60c02c513f4981466e68830265aa1da0561c41460000106ac48b48c14624049c49a14a0122264fc5aa7cc0ab8070331c40441ef14600014a06806a2150912eb0ac30014a0003fb40f21608314a0000c21460264fc7cc92c0440561ef1460000b61460473da47e81040f3fb08314600025f58781040940f0831460004b05c05ed1e50320521e30102b98835aa02613f0000dd24813f02d02e02f4896ac88302613a09b09c2452405543f00650730741f90b91f72f808513a0003e613a02906558a8b610313a00014609c2452400b913f4986b314740207b07d4010bb2090105273e20523dc13f0000140297308b38bd7b51470000a75ed36b13f03203379807b5547960140293c613f0002283e613a01402913f7f30bf7308b604381214600047c4196ac114883026115029123,
0xb75842b714600056596196200900900036e01509d0d613f2390b32b23d402965823801500001001409d3d40b30b53d304b13f14601223c39e07410613f0003f413007407d9761460003b23b908a13f00008808c38c1fc3b907b13a0000657d18481150001e20f902c02f2a20a00a155b24b0b25414a91bf7c75a60d600022849d7ef0b20b32292b25847907ab0268830294871e202f7b07c700e01586c22301500053a6ac8830264f523c14800f8a58ec41c41d80539f00f00049300f10f11536e02d60d1d95817bc2650320420430d670c0291f600f00009d23929602e0b20b37b19682e06d80a29790292541150000f902d29609d09f24210f00036e1e202f09d2960f90002287b141c6c47bc1d980502d6d836e0b31ec96822997902900f0004974bc54f7857e944d00b53a05c6ac8830267e800f47c39c0658ec41c41720900b0004c04f523c41c5806598ec36e09d29600f00035600f0040f96ae7eb31002c1e01e55c184704604957613422b7350a60290c010f39c0653aa07b4833f5,
0x57606b22514800041b7cc13a14840e14e04688e13a0001e01e504614e00003203341b05257e5882dc8a623a5fd2df0c91480002283e64fc7e67b141c96f20906557b2480330b340e29c04e13a00000f02a02b02c3101e01e54a804604901514814e13a0264f523c8ec10b01500004681501001448813014f02e02f48a42809d48c1e704b15013a4800a248208a3b53f41ff13a0001503b548007a07b0a00c53b906b08e2ec0852db6d915000006806a08d09d3b948207d0a20a32bc0b242d8022db2e308615000014f2a709d09e86621b14f0000a01154a913a3fb0b70bd40940f07b08a3b914f00067e1e202f03314e0264f58ec23c59642b08e48214e0003782a70a00a152d55b0cf23f0b35414a92aa4253f714e00057614814e0264f55aa23c10b1480008830100141281300653ed14b22b0c014e02e1e704b48006a4833f43b914e00022b5920c03fb40f07b50527108514e0000b322e3e20cc14b00067e1e202f7b07c71460265aa23c59648208e42b1480002232182aa18d07a0093ed,
0x1503c02a02b02c3101e01e514e4a04a847c39c0490091468150268ec14f1f94a107a1f700900006547c88393320965407b41702626402b8a527e0682e014f00048714b00a1460120133aa8ec07b1f98a511502e2b91460001461f94a907a07b3aa0143784672a752d8d814600011502e4670101e71460005760650098830262095aa8a507b27e0684172e000900014b0090120133aa5aa8a507b07d2b72b95a702e5923020090001460101e71283ed0090090004675925c414614600004b67e0143a907b3aa14b00002e5925c40090143aa14b07b22b0c040f00900021c07a07b00900900053a6ac88302613a8a58ec03c4124fc29b03c0000320335ec14800003c12340e14802d1d92607bc41c6a892e96f1f90667db03c0001e539c14f0491f926407b14800003203393357e5886fc0b623a12300014840e57614f02d1d903c1237bc81102922722f29c0bf03c0001e539c04906520926407b14f0000320333945c026300a6a841c8a505c67779f1d93a902d39c07a07b2e10be227297029,
0x3205642d5872bc04d15000039c02d4981461f92d149b49c2400c20832d714600006306421021508114f0301460268ec2fd08374b0293a904386a14600027e42d04514f0003de48058706604d26c1460002480dd13a00006206c79801500013a0dd0154bd4bf06206400f43800f00011414a22b0c003c02688301113006206c2d913a0004f58ec23c2ff03c0000dd1344986b400f09b09c24524043806408a44a06e0b95bd2fd0bb6553d30430293d40150007910a924027706408a0bb2d700f0004974bc78506206401f21539c07e00900000400b00900f0156ae02c1e01e514e47c0c60c778a02681539c48204936b0b586c1f93e206b01421c00400053a6ac88302678a13a01500000f02a02b02c3101e01e514e0490150c60c778a02681548208a08c08e36b0b50113e22ba13001467e86c28347e0b78eb22306b5760a02dd00f0004a636e0b40b54a82b23d401509d0a00d60148830264f523c2397b12e00150002285765842260268830141e23f702f7b07c72aa271907223015000,
0x2911a27915100006c49958544a06e08849836e09d0b40b51511e01e50480493d40291e202f3c10130f90f900002c03329610f0294db4896ac88302625415100022857644a15007e3e514602a02d0bf49822949943929a0130431d914600049d44a57315000044a15007e08813f43902621007108a15102a02d29609e2ff3027b113f00036e44a06e07e09d43902621028815108a1e50488613f53d37b12ff0a02fd15100002c03203378d1140022963a00262990a148923c44a06e6ac5382fd15100006c49944a06e07e08849836e09d1511e01e50480490f902623c1f70732ed2ec0a07b12ff13f00088313f22367e4670f93108602710f900002c0332962990a14892ec6ac0738830261f71510002283e957644a07e2d11460bb4982d749923c0264391500001e04780332290291e214600006206421021507e11400035600f01513a11414a22b7350a60b60c01464bd5b506306421021508115103205642d1500268ec2fd0834832b004d00f0004822f00c22fd08374b0294833b9043151,
0xb40b52f84020142121bf7c915000009a21113f78713021600208374b40149d0b388340201413000003203305642506656a2f88bb0830b340113f0000667c70300312ec56a13000097c4410471e311a00022847c0b20b32298785a70268836ac4890142121bf5486404411e41140001144bf4bd0f913f11a13078a8a503c0f900006c49958544a06e07e08849878b1500c678a02688310c2450110b51511e548208a0480493e202911a2ba0a03fb0b747e11a0001501800268a503c1500008831800118a503c1800001511891e504804918002e3b51e704b1800002452430c218900009d15e2f60b72ff08a2702860741800000a00a22a615e0000323b51e705c15100010c0220268a503c15000057613f13078a14613f0000268831300111300008ec23c2d714600049944a07e4983e510c0260b778a23c2d713f00044a13f15014607e0880f943902621008a15102a02d10f02929609d09e09f2990332f37b13d34080421f60f900036e44a06e07e09d0b40b521028808a1511e50480493d4,
0xc60c778a0264822770330b58834137a80141ec1500001894821800c20c46ac48b13f19b1921500133aa0430453a90832ff06642513f0004931503f815106615000048f77926c03003129b3a319721267e29767858419b0001d71d904392e80c1800004826ac0c448b13f19218003027e7c70433a90832ff13f00001001422e19700003127e14f04e5282950bd19200048f13f03177926c13f0000320331892770c20c429b05c79f1d93a90832470101890001801d98830265aa5fe8a529b18900013f1800120133aa8a50454250664301800001501510662aa0144800c00c422b0b341318000026c42504504d1ec3aa0141510002955841280102ec2aa1500000ab0ac7a81ec0100144130c222e13f00047c24811409d1501300b54fc7cc2f84020a056a02f29b7b12391bf21201413000013013f2f002d15101340e0461da1300003b94020b37a215100003203313f48956a6ac2392f80b313f0008832114876ac15048900a13f1304820104fc2121bf5881300000268830116ac489130,
0x6306421021573308113013f1806ac48955315011a1894820c615180c27048d48f04542d6160bd0cf69604e63e11a00003203305656a57e58880e3008738790660b542d4300c52a804204d29e4e11890008834120264fc8a58ec29b1800006ac18048955311a1500c60c778a0120b54824130146405041500002770c20c41804fc0110123ed12818000029b0477cc0112970b622a1800001504821800c20c418919203029b0477cc0111282951500007b080c5282120b31971920000ab0ac19764074b2fd5841ed2c51890000311bf27028621201004e48d12869618000003203305205692c1504250660672120144300c022b0b34131500000ab0ac4130130147a81f41500005ed2f039d03203305256814f15078a01101211a11a00042592c0ac4131500000130141e914f00039c02d15013f18914f18012313f0002770a20a315126c0660672f518900003003158815100009d19215103003226c27e48214f0430660a00c23a90832ff14f00056a5882ec0673000b33a80147a23aa151,
0x55b13f00009a2460b60b73c32430231e206084705f1d00261df0581230003bd47c36e13409d00b28807e39b03705a53a48880029a11a00006500b0f948853a03703803911577b77849153e16016112307b31d11a06a08808d28205d1d20233a279c03f0131df00b00011512306a06b48a5b248e49153e5a511211316016134d11a07a5892ec5b10120131d079c05d3a20101d212300058d48a48e49153e11211316016112344864407a31d12300010c06811a07a5b10120131d07ea16516633212300022433111711a00028632f16610c0003f38b38bd7b40f900007c07d08e4a64b05c06b76b864496100b23e6ac53a0370396f305d58d1d20233a27ea03f1df01300b00000431f00900f0f901511a44a06e1f90712104a980377e7330831fa13f10c81502640e78a8ec1232d700f0000130146ac48910c49849b1500c60c748232b50464010c0001503782950b72fd55b1500002d749c0c22771500003e624809d13040e0320332390b32f856a13f0000146ac48929555b2f80b324b0be130,
0x311ec80712315000004204304d2a22b27c439a48512332b13f00025f07e07f0f40440454cd64620b13f2a22b21232420b10f40000300315d008d80722412301386913f0001d80f44cb11a2a21238eb2424e10ad2fe0f40000100147920bf4500122270a73f92261230000300311cb1ec1f50230267b23000bf7900a778f0cd22a11a0000420434cd4850a705a0f42b20bf2718eb0102b10cd22a0f40000300311ea01201380722c8693f90100f400005c59f2710f405a0004974a74bc54f7857e77e911a00b39c06505a12315013f00b0004884b053a03703803915018079c0130141df1e203f03d1d00111d21500000403a20231df0261d203e1d018000026c7d115000058239c03705a4196ac2648b605a00039c12358203705a4196ac2648b61230004c04c212300b28807e07f39b03753a4888150262130231d005d05f8eb27900b0000654b24b313f48853a03703803911577b77848f00b2460b63c300b0004938838b38bd0261d005d05f13f09d8062e48c013f0002460b72ad3b8023,
0xbf19d27248507a0a747d07e2430cd2f719f00007c08926e47d0a73af19d11312d12f15b3591683150e90eb35a16e0ef19b5e213c13d4701b537919d00045912916e18233235135a0eb19d0001c51c71ca38f19b00045946118219200004204304b04d2a22b27ba7c44850a727106832b0232240263b108b3f948418900025f07e07f05a0440454cd64620b11a1890300311cb5950260133d480709f2420230bf3cf0cd2fd0a724305a0002a22b209e09f0bf2420234770263cf0cd40a2430a71890004064140a711a0001d825f05a3d34cb11a2a209f24202314718027208527105a00008e08f13f0bf3d00a76f03f918000030340b0cd13f0000300311cb1ec0237b23000bf3d00a74030cd6f027207a2fc11a0000420434cd6464850a705a40611a2a209f2b22420102430bf0cd2b105a0000300311ea01201380709f3d40bf2440102430cd5ae11a0002280a80a90f411a0440454cd64620e13f04d1500f40002a22b21230b124213f00013f1d94cb11a2a212379e2427370b111a000030,
0x40a6a30cd08648408d26519418411712917935816731a18700045c45e12a16935818400045c45e18714700041411a0880a72243013f90267b003226548408b13f00003003104804d48700300e3d31ec3ae49d80701001407e09f3d40bf3fe0a72b53f90030001891d93d34cb48848b48e19f2a209e09f2420231474900ff4850a72722712439500bb20c0265ac0ff00007c08908e1a20a71a40ff0bf4770ef2f70ae2b704a0ee06806956d19474444c16816d1843570ff00042c0ee11312d12f17c3591683623150eb0ee0002b230004959f26e0ff00007f59413f0bf0ef06806959f26e04956d26619419b32c33216c1790ff35a0ef0007c41a00260491f56f30321a40006f03f91a200016817e18435811231119b00011312d12f31319400042c0ee11312d12f15b3591683153140e90eb16a26635a17c0ef3620cd2fc19b5e213c13d3791944731b637b0ef00045911212912a4923193590ee16833235a0ff0ee0003af7c40491a00000300310481cb1ec1f50230265a280709e09f490300,
0x6ac3c15790f400007e07f9332130235b721406b2f40ff0002280a805a25f5b906648b33e6ac1d90432610302b20f400007e07f7353910a72130237908eb0bb2f205a0000650f409b09c05a0ff0440454cd64620e48848b7780032a209e09f2420232b24901873d30bf47702614c0a73f948408b08d3d914d00300014d17a16d18911712935831d0e835b36016c14d00032e3310f110135b18900012d12f19408635916966817a00026618916d14d11712935831d0e835b36016c14d00016917a35516d00032e33116d10135b14d0003fe07f40a0ae48408d19f08619419b11712935816931d45a59f14c0da5e213c13d46f14c00014c14d2c42ce1cd14c00026618919b11712935816931d0da0e80e935b16d31219f00045e16935835912a19b00011312d1947b017c31118900004b13f0bf47701218707e0883fe0a73f948408b2650325c419418945c11712935816716931d1870001870a747d3f948408b08d2650325c419418945245c17918700011812a35816716931d1890003fe07f5c6,
0x407977a48ba3a71e704b1f50372820400001df0121b50a00a15b21b64461a40b20b33d40bd1663cf1653661b500009d19f31b1a40b20bd0cc10c2db07f2e038d08d1b600004034d3d61171181a70b30b53d31601a81aa47b0be45f07a35e15d1e303e3a51b500007e54b2e92ec08e1aa0000b90c93653d01611a80003633d41661a70000050a20a37f919f0224456b96ae1a40b30cc3d404016645b3610e41621e303715d47e08a08b0497b332c0400003d319b1601a40000680697ae19f00011711836419b0007917920b31890005c41157910b20b379201301486c8ba21d18700053a6ac0f40ff28817a02e02f56856339b6820ac80017a0002968110ac29a17a00007e07f2130231e202f2141bf0ff0008b68d55659612390f400056413402a02d0030f40ff09b09c16d1502a257906806a8b000300006906b2f416d0000300311cb2f47b21500002280a80a905a28033e0bb1502b292e6ac48b48c0ff0ff00079e81119715000004d92e1500ff0000f409b09c0ff25f5b906606748b,
0x3000ff00002b02c5c184779117a0000062280a804025f24607f0041d857f0510ff0000460477353c30a71e30237900bb1e40312ad04000009b09c0068470320335548070060000300315548070060005847910bb0bf7920147a38eb2fe00400000300402a02d53a4882961d904329a0b12990310331bf0ed7c700300036e17a02b02c1a40ff2881a702e02f1e20235681b509d00420808e73306806927b00400001448848a48e49153e1121130045b227a06806927b0040000063d14870184bb6b86b96bb00a4a600400b0ff2880403d627b06806a27a0040002281890b314f56388302639b0495a72b21b50007b07c720f0267db7911890b30138115a72b21a70000650f448818702e02f1e202348a01477848f77718953e1121131b51b61a70a00a15b24461a40b20b33d404904f0bd2db07e86c3ae1a40003d31a404b1e71a400000606234d5641a70b30b53d304b04f1e303710648508908e3b207f2db2e90b91a70000a20a319f0405b231b1b67a41e704b10c3d30b20bd2db2e30861b6,
0x7a07a13dc0cd2bd1c00000567c20264cb3000bf19d3b14850a73f99051bd0001801b74830435c511a0882a65c42ba1641bb00007a07b7ee3d86430a71b700003003104d80709e09f2bb18000025f07e07f0d81bb18059f42209f2420101b70d80002a659209f5a02420100141bd0511800432ba0bf2b10cd3d04030a71800004cb1802714d81800000a93ab47d6f30470a740a0bb0cd2b11bd0000300311cb5a28071bb09f2420100143000bf1b726e0513d00a74030cd1802b10533b11bb00007b07d08626708d7a12681bb00005205647e0bb3b11a20a73d01b700007f22811a48307a07b08551d6430a747d0504da0264070d803142209f24b0234030ae0d80007b28073f90d80230d80000420437ba7c411a11a0002280a80a91a425f0460471a71b542259f2a61a40007308b38bd7b51b600012379e2420ad0b12b81b500003003104d1ed8071231a700007e07f0042270a747d4da0120137922260cd32b01022a1a400039d17a0650060ff02e02f2280a80a94894888b604056d5a2478,
0x4b01c31c404604706606787b1bd0331e30237db7910b20b363f2266551c50001d828805107e39b1c40005630ff1c30000658b68d50f456320b0ff02e02f1bd24656d5a21c355456a2391a41a40005847911a41c30000460471e40231e31bd0004782e442056f26203e1a444366d16643c1a400011211345b16631b1a40003970460511d80ff0005640ff02a02d0d81a409b09c16d1bb1505798092a60332670d800006806a2f41bb0002280a80a905a2801a448c33e1500bb48b6ac7300432ba0522b81a400025f1a40465633971a40000651b648848b1a409b09c7780d80460471bb1bd1c342259f2a60d800009e09f2420235c61c31c456d5a22700565c513e07a07b08947d0a73000bf2b70ae2f71c30000320550a95c45c708926808b47e0ae0bb2b63fe0a71c400003304e0657c72ba5c70890bf8ba0263fe0a73f91c15a008b3fd1c30007c42f60a73d93f91c100000203003104d1cb49d1ed5a280701001409e09f4905c61bd26e0880892651c00bf9050cd3fe0a73d51bd00030007b,
0x7f21302338606906b7331870001a88b30f42461c55542399220a20a32af1a80007910bb0bd97065c0532ad1c500001348848a5561d048e77753e1121131a81c50a00a12af1a80002ae1c51cd1c50007917924781d00001891a80a00a17aa1cf1d00b20bd47b07f3cf5ad0571dd0680697af1a800028310c07d1dd00024b2bb16019b1d000031b44619f1cf0001a80b31cd34d1ca1a80000cc19f44516207f08a65c05710c07d3a61cd00042a4561621620001c534d1171ca0b51cc1a847b0b90be5330101181cd47d0891e303e97607a3a51a800003715d35e3e31601cd00008554b4831a81601a80002eb2ec08e1cc0002ba3631661ca0000a20a319f24b4452bb16019b1c50007b07c77db22818739d1890b20b31c58830265a71c40472260bb8112b81870000130142181c50000651c31871c50460471e30115a72ae0cc2ad1870002464787920135931df05565c9701c500053a4888151a402639d1c502e02f1bd28807f56856d5a28081c809d56a5888071a40007910b37ab56e1c8000,
0x35f1232e759f2a60b10000e22a67c759345012358f2f80ed0000320561ea0e20001cb2e71237a32422f80b10b10000d80e21a81d80510561a402b0ed7b07c77db0d80000460471bd1bf2de1e30232120658b62dc2df0b11a80001d84930510ed97318724828839b09d8062df0811a40008b60f45b83c31870007914782df8b628839b0810ed00056413a17a0658b60062280a80403959294782f80e20004880d853a02b02c7b07c72de7db0e20460471e301021c2120652dc0b12df07b0d80002281d001447821c2df21207b0e200049356413a17a0650062280a80401d00130147360d80000034bd0d84c018702a02d53a4888150267301c30650660678cd0430f30e20471480ed2397db5a72a67fd41c07f29c33e0030007f10ed0ed0000b20b37a81110001d84930566f165c7db2285355a72e041c11129f2290b25782620af2ba2470232f22420970d05250e211235c35216912e6680e200003003157b0f300033f34312e0e20f30e20001a402b02c18702e02f1bd5683cb0261a828807e
]
private def chunks_g0_2 : List Nat := [
0x3f94070801d012912a45c12300035844e16835b3600ec1d00003cf3f90a73d02c50457cb7ba18411712935816945a08031d3ae1671cd0002ba4020430450de0de00003203305659f13e07c07d4025a20bf3d00a73f94841a411317549230c1c500045946112912a1683591a400040107a07b0836430a73f94840551230335a05921230004da0e22a67c73ca01001409e59320c4801bc0554020b92b60e20000300311cb2e709e09f4905a22420100141230ed0121a41c50bf0f23cf5ad5ae0441a84cb19211312f12d3596890825a32660ed00000200c0a40ae3f90a76b93d06ae7762276b17ca07a07c09f8d54882fd0825537784901cd45911212912a49235916935a0f231d0f200011312d12f30f0f70fb3621cd0002f887807b07d26e05152752a4850a73f92bd1c50000520561a40bf2b00a73f93cf1a819211317549230c1a400007a07c7a11a800040279d0420433dc0cd3e41a40002bb40107a07b7b51230001ea3ce21b0440450bb4017ba0ed0002280a80a90b10ed0132290bf227,
0x1231c144f16b17635b0b100016f35135b1681c10007ba7c41c10ed1171293581dd0803ae5f21670ed0003170fa16b35b1231697cb31c1dd0000550ed11712917435830c0da31807a64604e2681840000ed3f91230a77cb1840ed0002b64840ed07c0a71840ed0004011b71b700003203305659f13e07c2e709e09f4905a22420237c20261230ed1a411317549230c1c000003003104d1cb1802e709e09f1ed4905a20100141a726e1b51c00120bf16e1dd1d01a82f71b50002f81c007d1c00000818780bf16e1d01a819211312d12f3596890822665a31dd0000460a43f91230a71e31c545912916e35135a16916e0002b60ed0a71c545911212916e49230c35a1771d000011312d49230c0fb16b35a1c50004804770914021b50000567c20261230ed1a819211317549230c1a70000ae3f90a73db1230003d948407c0a74850ed0002280a80a91a71b542259f2a60e200025f0b109b09c0ed0e20120131232e759f2a60b100009e09f4902420101231c55925c40de1940bf1cd0441a83d00a7,
0x370048150265b44a14a01d80040000042a20e215e1030494a04a84a11f85b401208e27a0d60149073d40b525300400086b2880851fb02327a08c55b1e202f2e02a07b71030007917ef7ab86b0111fb0e200009d0ab57686b2881fb01122600400400029649353a6ac1d98830265b407f8031fb0237a973229a0ac2420d800007a07b4961fd49502636e81548853a56564496101102b2283d32530a02a202e1df1e704b0b100056413402a02d4984993910a60a705a8830261fd3c15b407f08f1fb0232423e909f05a0006ac48b48c05a1f85b401101208e08f5b957609c0b12a20300317d004d1f505a00009e2512538b70b100007f08505a09c1fb0232421cc09f05a00000347c0b102d02e02f1bd5680d82dc56648f77877b4882df8b680828800300013a17a48958a4888b31030d80000d802a0b17308cd0de04324813a1117d72390b10000651b60de00048848b53a48c56477813a0b10460471b70a80a90e21b51c07b07c72a609e09f2420100140de0bf47701219418426704e0ed044,
0xf400047d07e08925f48504467e1ee1dc0310e20008ba47d41e0d84504770c522c2e90117970d800073707b07d59308d7ad0c37a11971452ba2b879f0d800039d0650d64c257257d4c00794bd1e20231282432275aa0268ba7977a467307900000602b02c8470d60000310335c107900002b02c5c100400000300447c1f93e60d607902a02d49549624809d53a4887302391110030000798150260d824809d8002df0871f83d209207900007a07b0f41f72df4a94a82464781870500512391d802f5540d800048853a02b02c0d824809d2dc48c77b0e20131fa0780797db0790004da0e28034570e20001fa2df0140b30b595b2a40a324b0e200007b6ac2df53a79601301402b0b102f4da32b37895b15e3c30b38b10d800009a09b13a07a07b4961fa49505a1bd0b18830262461f70852f84780b93c30502395540d600001414f0501e40b100003103384705a0004bf5731fc4bd05a0b100402d02e02f39b1e20231fb07f5b402681548853a2880371e71f504b0040000d802a02b02c36e39b,
0x48508e1a019d0461ec0100ef3fd0ae2b70ee06806919444c74416816c35811249231919d0001ed26e02359f0ef2f70ae2b70ee19d00025f3d004407f7d03cf5d008d0c32ff1870000331bf59218704a04e13f26e27018021d19419d07f3fe9050ae4cd0442b713f00026559407d48514711717931919d00025f3d004404507f2b10c34cd2ff18700007a07b0855ac0c325f04a51d2b718000008a08e4850440452ff0ae2ba16b21d0102b114c13f0000300311cb13f5a213426f04825f3d004407f7d03cf0c32fd13400007e08808978b14f00004204304d5ae0c347b07f4cd2fd13f00007a07b7a67b52b04850481ed19d13400013414f0a70c73420236f02430b716b48304211a07e25f04b13f11a00007a5ac27148404416b00014541448308911a14f00007a07b64314500003003118025f07e2bb11a13400009e37802320c0b721b1030008098070310332a60e200057257d0a80a90d80125aa22c0c722a0102270bf0e20f41dc67e25f07f8eb8ca0d80000300310481cb25f5a27a3300,
0x92c03e80a04965c11600000201e0b60c00c12db4a66b76b86b907f2386ae48848a48e49153e11211300b02c1343d61cc0680852ae34d1172871601ca0b345d01e0000c259619f06a16231b1340005be6348ba4670237a414211a0007d18480ef00041a02e02f56a5888070ee00057257d0b222c0268838ba0117a41420d800056407902a02d0d80ee09b09c16d1bb1505798092a603326707900057257d0a80a939107e0880898ba0262800b733e15022c0c50c74850452f308a72b59f2ba0ee0000650de48848b0d809b09c7780e209e09f10302649001311a0ee2440232430b70c31a27ad0ef16b52752a48408b3d93cf14d3ba3b104b0d80000300315a20ef07e25f3fd0481a83d90ef0002fc47d0481a83cf0ef0000a70b614f13413f18719d1a02c50491b50100ee4850443fe07f40a0ae3e414c0ee00007c07d08e4cd7d00ef3fd0ae1230ee06806919444c16c7441683194921123580ee0001ec48167e0420697c43fe8ac1b50003ae04204b1ee3af02308b3ab1a000007a07b7ee51d,
0x27a1420000c619f27a08e2ec1420007b07c77db0e300006501e0e314202b02c11502e02f14c2ae0a00a12af01e0000a20a32af14c0000ee09e09f13f67780d02e02f55414200003003157e13f0004c257257d4c03c34bd0e348853a02b02c13f0372ae0c20c622a0231e201102f48507c0895c421e0e30000cf5a701101211613f0007a48ba1421160005638838bd0263f14073f90231e202f21e1bf0e30000d809d0ee02b02c11502e02f11a01e0a00a15b20f92db07f1168fd0c123848877b48e77753e1121134461170e30b213f10c0680695a601e00008638d08d5a613f0001e41e22c51340002bb16036470319b0e37a38eb32d0e30000c20c62db19f07f23848877b48e49153e1121131cf10c07d7a302340a1160000bd55b65880248848a48e49153e11211316019b1cf0f900001e1163d61340b20b36f00f948848a48e49153e11211334d1ca01e00023b48877b48e49153e11211334d1ca0b51aa1cc0682db0be2e20c56f02ed2e30971340000c20c619f2ec07d08908e47d037116,
0x40400000ef04002e02f4896ac8830268b622c56d5a20c72270bf30004000022b6b939139d16d1bb2120234946af22a1280c35aa2800260818836ac55341948c5974da0e27c29287370432b60551f50ef0000652600e20400de0f40ef02622c5aa0c722a0232270bf1dc04725f74b8eb8ca0400004b04da4500ef47d5922ba5930430451f50552b60ae1bc01079e25f08074b2fe0ef00003203359f0ef7b20ef0000300311cb5a20ef02622c5aa0c722a0232270bf3000f47a325f04d1ed0f40004da45030047d5930910ef0001ea1f504d0790005c03c30400e20504da24647812802302622c0f42ae8ff05204000007901e02a02d53a4888150267300de0430ef14841a0660f314201e00009e09f13f0e367714800057257d5aa0d822c39d02d0c50c739107e0882270bf8cd29c2e008b84a2620ef00001e39d0d809d0ef06687b14202c0e302e02f56801e00053a6ac14202e02f57b1420007300e314805c1420000ee02b02c0ef02e02f1425b273306806927b0ef0001423d627b06806a,
0x8092a60332670520000652600060e209e09f0de10302648848b7784900522440232430b70c35970ef5ad0ed14d04625f3cf1a84070800f27b07c71940f412a1183581683171723600520003d947d1a83fd0800f25925c41940f411812a35816831735b3600ec14d00045c4601171291763170f40000335a21a411317549230c0f20000320500552b60ef0000300315ae1cb4cb5a20ed3cf3d90460ed0001a82f719211312d12f3596895a32660820ed0000a70b62c50ef14d0525925c42670f20101940f404704e0ed0441a82b70ae1c145c1293581684600520003d00f40440f400021c0f25a01802700940f200003305205659f13e07c2b05a21452b71c50c34841a40520000320558105c40f20101940f404718414d00025f1cd0f400021c64604579e3d00f20000300311cb1450235a20ef0f414d0f204716e0ef00025f0f20f200014d1c51d01a819214d0002b13d004414d0001ed1ee0421450000520562b01a702304d1ed0f40002bb59e1450434144cd0ef00057257d0a80a904002a,
0xc30f20ee0000f21613d03e304b0f200070611734e1cf7aa0f20000372c53d048504907d3aa0ee00003e5ad3cf48404b07a3a90ed0005be6341e90ed0235bc3a72b60e200057257d0de02e02f0e239d3c30370ed0265aa22c0c50c722a0232271e21bd48507c07d91203e97074b3a50de0008831df4670236ac4891e703704b1f50ed0000b20b322c0268831df01122a0c23a78ce0e20007b07c70e239d3c30650de0de0000de0265a75aa22a2ae02359621c2ad74b09467e26a0de00049359388341e4da0de26c3aa01421c6459072272ae0b75960942ad59114b0de0000b222c02688301122a0c20e25930de9610e20003a039c0ef0e200007a07c2240de00053a6ac8830260520de0ee14802e02f57e0520000660f31420de00057257d5aa22c0c50c722a0230b22270d605202d02e29b39d65b8b68d567e97074b2620520000650672120d60002600403c31b62121bf1450520000460511d804000056404009b09c00602a39d0650d600600005202d39d00606500600005215016d1bb579,
0x3e77a501e00001e00605202a02b02c0de0e302e02f56806a5540e214c2ae0a00a12af0060000e20260ed0e200006a73306806927b06a00006a06b27b06a0000ee0f448848a0ed0b20b40c30c548e49153e1121130f91e40230f20ed00003715d1062b92bc48503e07c16004b34c1173a554b10c06a2e045d0830f90003d53d81e41600f20f91420a15b21cf19b0f200034d19b1ca0be1420000a319f19b1cf4457aa0f900023b8b38bd9610f400001348848a48e49153e1121130ed01024d1e40a10a315d3d621c86c0b30f40ed0000f303715d1420b30f903e0ed48407c4850c60bd3e434b1663630ed0000f91180493dc3e40c234b3601650f90001420460493aa07b14b2ea0f92db86a1420001180f903e48407a07c2ea3a64850b50c654b7b334b10c1ca5b21420003cf3d00c634b3601651180000b73db0b50c634b1ca0a00a15b20f90f900024c1e20460a10a334b3601651ca5333cf0f40003d91e303e0f30000b60c00c123801348813402348a48e49153e0ee1121131e30ed0b2,
0x86c0ee02d7306400ee00039c0ed02e02f63e1bd2880830850875882e44205979705ad39e0232651e42790770ee11811344316643c0ee00017817b45b0ee0003c20400ed0000b60c123809c00009a09b09c0ed02d4984990ee0260f23910921fa0137300430f42643c204009b00008109279909200009f2440232433f90b72804a980377e7960138cd3cf0f40000a70b62800830854a977e2f23d00440c33cf0f20006348831036ac4194da2a40337c20230111450ee00049349e39d05a07a07b1fa0ed8830261f70854a94a82460b60b75742430238e03b409f0ed0006ac0b14190ed00057657d5b501e4bd4196ac8830265aa22c0c722a0233e90922640de0de0004bf5731fc4bd01e05253a6ac8830265b407f1fd4a980308d4a81fb02307a0de4202660e265b3910b60c02e00c329805200009d8000e20001023a21d81e202d0de00009a09b0524984993910a70b66340261fd5b407f08508f4a94a84850442f20c33cf05200009c39d05a07a1e20231fd0261fb07f6341f82430c36f0052,
0x7e901f06306439c07e07f39b2130231e206027a05f7e80261df05800400000b0030060526ae7eb02c0851f90ee1fa0f40048470f20268156340140112445bc0a12ae0030004b05725762460041280f20268150110040005640f407a09509739c4bd5b509d09c2790470530f90e28c02e11070f40000135be4da2b63d90115bc0f900063409c01309c00056564496157223e01301425346715e0f400058c80309239c3d20ee0004bf5731fc76901e08539d07a1fd0266348830112430c311608500009d78508502c39b03709b0de1fd5b407f08f1fb0231e248502f0b46300a124d0850000265be8830111160de0000c163402648508f1fd09b00007a4b01fd0265be6348830111160850000521f90de09b53a4888150260ee0f202d4984997308cd0430853910922640f40ed0520000b60c00c109c09f2800830850874a92644a87961d84bd0402984c10c32974c32470232f21ee0cf5a197812e70708500039d07a07b1f70834a977e2460b60b72e12430230be2440f200009d0e28c009c23b,
0x67116f45c1294601683241480000052e27bb1180511f806312e0b414711712934945a1771420003d99840b502512e0003a63b104711800024b7b70b20b363f3a698410c00021402321307f08b66c0ec10304629558b0420b80bd4070b42a81070003af47d66c0420b83fd0b20b42a81030002a62a715e0a30b40b54840f98f867116832c46074212a0ec35c0ec00011312d12f3460f900000a00e03203305652656a5882eb7794910f44591124925a898213c13d33f3748fb0b548506f0b934b17247d0f400011317549233f0f40003000b30b53e37a20423bb0f20008ba4da08526e2aa43a02307f2130850000320337c202356a5882aa8070850002281891117300130148ba2145481bf06000039d56400b09d05227a44403003115156a87300b00003203356856a5888070520002281890b20b30060260132260bb00b1c897905244456339b68228880800b00003203338602327b08821305200007f08b48428865b68229c79e1e302300b0008ba39b41e4da29a0060004974a74bc7857e7,
0x26e08500056406009d29608502610773011123906000048848b0f410c10707e0880891502707b015e77949114b16d0a156a63e0500b20b44853fe0f90b854016216b11232416945e1171675ef1070002a615e0a35880550f929e0b42a716216b11232445a16916d00033f49216b00017417745e16200003015142356a7794911135a898214d0b54850512a40b915000011211345911300013c13d3748fb14d00021414504605107e0893a614b00014b7b010710700003015142356a06777949121402321307f08b66c12e0b20b42a804204d58b14b0002f72fc4841920b91135a813c13d3748fb12e0000311bf7c715e10707e08914b0a110c0100f911808b12e04405158b4840b20b43fe0b85401471175a95ef10c0003a64850460b43fd48404254012e0007bb11805112e0b20b42f60b81471171293245401675ef11800024b55b10c0b20b347b0479159848ad10c0000022a615e0a31f87d110c0100f914208b1480444840b414712932416945a14b0000022192e23a64850b41f7484063,
0x34e12945e17400017506f14712912d45a16932417500021416e07607f0f93af4840b265a8f817449234e12912a45c1750000da11234e19b1740001ac1ad37638314016f00003203356a5882eb11306748d0850264915a813c13d14d0b53741622a70440566130be16b16e06f07e3fe16200021421302316e00007f1af9050c33fe1ad37f16b00016206f07e4850440563fe0be6131620007308008c07a816700021402321307607f1af12e0c30c57b90be37f1ad3fe1620005be6342aa02311608500039d0d809d05227a44403003115156a87306000000b02d0600858b010c10714b2f40a00a14230660672f500b0000a20a31517b07c72f514b00003203380e10c00009e09f13f6777b07c757910700022872b0852961070265a72f40cc2f207f08b33e2290137308cd04329c0473a50850008838ba4da39120d2290142aa2141bf26e7c20111451070000850265a72f40cc2f207f08b33e2290137308cd7d23a584a08500048f8838ba4502296ac48b0147792141bf5480437d229a4da79f,
0x1171750002f60f10b70f100016e0766730050b70c39050050000c20c61512707b07c748d0850124910f129d4810f901806f14f48504429e0b27191175a811232416916b0da1410001a91ac37337d14111700016e07f08b8f80180da0db16b0b20bd3fd0180000125a87f90181170420440552993e30b22fb3fd0b601800028129e0b271916f48516916b0e832c45e17911700000506f07e14f2ff4850440762f60bd55b14701011712912d58b04a29b3241693d516b1790da0e85a81a93270f15580f100021416e01007607f0f98f80050da0db16b0b20bd3fd00500034f19b16b0000054926ac4896b916b0420444940313db04a3e32952a70bd00500007f28248458b04a0b23db16934f0e832c32716c16b0001752a62eb80911303106606748d0850124915a813c13d14d0b537412e06f14f2a40482950b74850442fd58b12e00016e07607f16b0be42f0c512e12e0000a20a30c61512706307b07c704448d08501249117548129e0b20f971917432412945c12a1750001691744925a816f,
0x6f90e12e0000312a615e0a30850120f90ec06f1141420761480444840b414712944e17745a1140000818780b30b52867a211400016e07666c2a70b40ec0834840530554010cc29b0ec0004804da20f2163a105508322406f28208500027042315106000005227a4440300311512eb56a0180002281890b300b02d02e02f4896ac8830265a71bd2f856828820908700b00000b1117300130142121bf54800b00000b27a0311bd0b128804039b11400b0000330561bd0b11d800b00000b06002d0050188b010c10714b2f40a00a14230660672f500500057257d72b39107e0898ba0262800b758433e1280232f40c62f248504404508b29c3a567e0180005640d809d16748848b16212e0a00a114142306606708502648d77700556a4810f901806f07e14f2a40f10b429e0443a61751123241680db36017916c3260050002f60bd3011175a81123240da0db16b0f100016e01808b67301800003100506f07e14f0f10b40b524d0f99843a604a1488ad0050004925a813d1a946c37e1b2915301,
0x1401033aa05648506f16e0760f201200010306f0814143fe4f80be11710300016e1030760871180c00c52fc1030007b916f0be3fe1180004064144830b60c01ad29538337a1981030005be6347c23a143a86a2fc0ec00006306457257d0b20b322c0268836ac48901112822722a0c20851119841f50300322703a15ba67396308500039c0ef1df1e704708500047c24813a00b09d01802d08500b00016748848b0f40600660670d602301448d4910ec0a00a10850260f910356a63e0300500550b20b440112e08711406f3fe0b80f108500028116e07611400003112e11821311414107608766c1030469152950b82fb0b427d0422a81030004017c82951110463ae14100006f0811180761480444840b42f60f10b81180002864020b30b57a212e00016e11407608366c1030462950b80bd2fb0b427d0422a81140004017c80b30cc29563f11400011412e0120ec2a61135a898215006f21307614d0b34010b998a0420832a404627d0ec0000a215116d06f0ec0ec0004da20f2163a1083224,
0x3260fe0120002a68091130485a83a614d0440519861030000810f20a00a11030b30bd4330452954850c12a40490f20003011030830b50c12a443340b0b704929510300061628603003156a1030003000b30b54850453aa4140830518fe3b20470f200016e0f20760836731170b20c51030a10f90da03003156a0da0002a68091130315a814d16f29d3fe0be1030000f20a00a17c82953011031113ae0460f20002a62eb8091130315a828714d0b304d4060b62950f20000100a20a30c20c61510f90f211892b0b20b31030bd2959843db0470a20000da06f2ff0834f80f111800016e0760838f81170b25282860da4925a813c13d16f48516916b0e945e1291180da00038938e1b31180000da0db16b0da0003fd4070b61170003013a91111030002a70440452860f206f2fd0764840b271917432412912a45c0f200016e0769750874840b28f81740f20005bc5be63420f2163a108322406f2fc0ec00003203356a5882eb11306606748d0d60100144915a813c13d14d0b30b53745280ec012,
0x55b2fd2fe0b50060005735be6347858836ac0de47d53a5b41160234a980341e77e29524d0a10be7ff01200000b0265b407f1fb0231e203103327a00b0005be63411a0de11602340708d3a024d0a10a380900b00000609d10f0232961fb48908b6ac1fd88302600600049c5735767910b20b31fc49b4982880060262265fb0bb00600006306473301800500b01239d02d07910c10714b2f40600660670a00a12f500500057257d39106f0850790660d602312822a2805aa0262242160830790002700300310790265a75aa22a0232f214504826a74b0790008839630790450a24504770c44230790000444869840140cf52c56e67e26a74b0a200003203308502622c5aa0c522a02379f29b0850008830850bf4770c52270d129e0420441f50850000852f40cf6409841f50850000c20c419729b79f08500072b8b07c501800056408509d01802d1674885530120600660670d602301448d7770ec0260a20da06f0f278b2a41030a00a10f90f10b40b51751129843a63248ce0db16836036616c,
0x56401001202d49849b49c6b61670420260131fa0870921f81f70954370231fb0100005be6340420600781fa01421207508506f47d4da0790420001fe7990114a924d77e0a10a32950be3000850001fb47d01141e24d27e50e82c2956400be07900003203356a5882eb0781fa01450479f21204204364098086004200039c0ee00b1fa4bd5b509d0b109c0e28c07c90ed02e5883000120003e647c09d78701202d1676ac5530f40100260600131fa0870921f70953c80231fb0100004da0100600781fa01407901000007818d0780003841fa13079e82c9380790000337c20100111450100000ee00b1fa0b18008c02f87c901200003103327a00b0004bf5730184bd00639d02d39100b01e0b60c063410c02609b5b40874a14a004529703028600600029648f00b10f10c02313f1fb08b1fd0268832706ac48b48d00b00022800b0265b407f5a72f40cc2f200b00047c88345029a6ac8ba04304548b48d1f50f600b0005640060d809d00b02d0120261fd5b407f08f4a18031fb4a00232950b7,
0x1d28e4b423329075e12545846417e01400000300400578379a01028c72b78678e33028d77b41e01226e03a56f08f39a01300003403803927a0100000620658ba0030040057be84078379a07f4654c200f8b68d501001c20201378e3304f641e8b800f00093300301001d20201378e51901000019606801128c03803959228630e01300000c0270100247a420581d00f0dc01178e1bc3ee00f0000a80a99520110000040100110124f63303f210e0a925d2ea01000041e30e26e26f03901200007a07b00320500f0dc0a80a995201100000300400578678e33048a83839803903a2e14cb0100000380392867b030e00f0009530010010000030048839530220060006ad00300500048700300400000100200a00c49d4b06b76b86b96ba6bb00f00e0037a70040055bd7f47fc7fe00601039d6af24801101e01210c79601401373004373f03003180e0030008030922803910b601e0006348832443910920141fa0140000a10a32f401200057d01e06f1f83e90830c722c0261fe883011011000,
0x26d01400028c03826c30e28d33027e2e80870130000024bf7688ba0042aa7be84000f4654c27670130140100dc72b87c4f641e30e10247901226e03a1d839a08f8b50278d183886201e01c1bc23648402d97938608782612516a8f815f1101219341a10423221004681b846900f00047e0600d082312516a17167117c3210420002fe30007f0d092702d11012115f93417c1a14681b846902d0003f400456e41701e00000200400548978947933028d41e10204f1d426e28c72b26f2990ad01401c7a41bc3be2330420271de0453868913034db07820f01e8f874412c31b0e101400000207f67821676001e29075e12412532f07800000248400485704208718d8913860600d075982317118593413913b1a516a38119919538a0420000608f816a6126e30d206000011017c6e312516a33a1043220600002fe30007f4db20f02d11017c6e312501e33a7b61043220420007448f817e7b60e131b10d33a02d00011017c1839341a11a51a633a0e010438701e00000a3f40044172fe0cf74f857,
0x23888d2a403a1de2030270d18e83b425b75861570110d11015c3580780000022f82fe7560044c36340b70c32a403a60401c3c01de0271712031252002058e825b13502d11012176617c3073080eb1057551ae1b494413913b37407800034b3553600e102d00000447930e25807b07d2572ec0380397640b52ba01e0000040050132584890744790130000022eb00407307425830041e30e01310201406c25785a42c0390140000040140b525d2a43c603a0140000024bc76400475f90b20c2400c92383c00d12a403a4813b40751de02781620020616a12586795075a01400000378378904f06c90b0130000620650030057be84078379a46501278677b26c85a0368be89401200001401301c6345bc01e0a40a801107b0812eb01276426d93d01200072c26c30e27e07b08193d2ea01e0000040146340130a40a901107b0810864823f60393ed0b701227f6c429201300072c00401326c30e27e07b0817dd8b30276c52ea33041f2920c76d17bc0130000130a80110872e742703833028d30e,
0x2e72eb87c5bc01c11921003d56e07908227f06000000233004230e28d93d01c01d2108ec8ab41f0ab0c776167892408327f04200000226c26d00403689472b08507908789118d21001c20839579a1bc04c09126e03a1de2754810270ad23223323104228d6345bc29275993e93f8b417c4561243370420000602f475904209547e09b8260b633b8b417c04200012516a8988f832110009b0002812fc93e05e7257268231f20427270420000c40d092706006000000300484f85702705e44003557a08500056e94000401c41707900000a00400548978926c47933004804c1d405e1d501d0271bc57a29429076004594089127501e0000029330040124c18923787387500130147cf01e07307425841e30e10225a07802787425785a0398270140009330030040058cd1e905e8c78270780000030044798752578e230e03925876407d2ba97601e00000401401e07307425841e30e10207806c2579210382a601400000407809a5893c603a9592a407800000276400490b09407875f20c24001c,
0x2d463402d00004b04f00302d83829c0780008d09032ba02d00007307493394201c01d72823c0140000038409390100000024bc54f00400f0140101965b337873875001e08538425841e30e10204290b02d7cf09787402725a07800f00003803993300382704200000200404225708707109402d75f23723878c01c09a2ef39d3a10354c36342a42030d148109825b75897810d61544b15c02d0000022f82fe0046340b70c32a403a60401c3c078c09a1de2163a102720375639d28017112516a20509848413525b44b10d02d15f44917c30810575702d0003008b000375f78c08700000300447930e2580797cf87525703803976409a78c78e2ba0b53f30b92e90720850000030422578c508707179a07900003403827404200000300400548978378778947938425804f2570700718b001e0000022aa3c90047be8c501e01004247930e06097921809107976075381b0372e98f00100002e72eb6340c20c65bc5d201c2100876d127f0bf8ab07900027e4b000300400103600889472b81b3b0,
0x2b82ba0c20a20005ff85000308b4b481708700093300300402d02a8270874790730740a20b12a22a66340c20a02d402d0000030047608630b100006c00309b7de0a22a36342d69350c70a20000030040980a208a79701c9015fe2840a200028600300475c0278b10c923e2d66732a20ce0a200004f0040982d60b93c00980002da00300409b95009c2d80c73c60370a082809b0005bc8e501c23c0a00002a22a30cf09c00000309809b08a79701c9013f528409b00028643300300475c9020279410ce0cf8c023e23f0d009b00002a04f62341e0030041021d73c082801c5bc2a20ce0cf7600bc4810753b40b48c020390f70431531270d09800033000300401408508708e79707801c01d39a03743626f04b04f83883a08700000374f8572d509500026e00403739801c39a7a407d36f0870000041d71d801c03726e79708500006c07a07b0032da79a0ae5fb07800093300378378906c06d82707802d02d0000037878d09032a607800033000300401420820e02707f07826f04902d838682,
0x8284e30a00009032a22a60a96342d509b0009333303780853842d394201c01d8ec2d80750767620bf96f27f04a04e0a208700026c4cc83100300406e0bf7609032d58d10270cf20e06d2d609622308420f0850008ba93300300402d0d102a82739d0854793840870bb2a22a66340c20a02d402d00074e0030040870b30b58000273c603725d27887479786101c9353f508700000409b0760977a401c2d88613c43f56040cc2a30870000ab0ac00408708538485008d7a44b401c20f1e00978615fb3f504a4340850000040870bb97921838608d2d61026342b208700074e00300408581e87527079a8508615fb7974b401c04a04b4340850009330030047837898270d14797873840d20bb2a22a66340a92d50d100073f74e00300478741e0458283c60aa0d20003303780040d138494201c01d23c2d87b18ec0d20bb0bf2b204e4340d100073f74e0046051020d20008310040bb0bf26f0492b22ba94101c63486d0c22d40d100004b04f0a20bf0009030037600952d54b40cf2d60bb0002b2,
0x1bc0980003780030047837898830476bd83185696376d39a4b505726f20e02704f83b83c08500000a93300402d0a002a8270844793840987cf8c427427e41e10207382809b0b17de2a504f0852d20840002d30c208504f2d807527f0b100000a74e0040d17de2a504f0853c00be2ab4810758d380083202720618b1255ef0e735e09b00000a0980b109b2a22a663478c0852d58f40c26d60750760bf2d60b227f04a2ad09800000a74e9330040d10d27de0986342d67460270c37632d409800000a02c2a22a347c7602d609827e0ce7548b102709800007a0972740d20002d30bb01c01d89a2d88ec0d10003a12da4d90c30c52510bb0000041d71d801c0375bc8fe08500000a3300843842d394201c01d1e00877638ec2d808400000a26c0047cf87526d0bb0851e001c1d83950371bc08474082e20e02790883886f2369418243473450e41015f208400000300478379a8758c68c99020841bc2040962d66342d25c18df0bb0009330030047837898270874797873840d209b7cf06f27e41e,
0x300400a78e79a07e9182460b63f109500036e00378d91808400000400a20707e20a01b00039c0d600306279b01a00009d09f00624636e2440b601700000100a01700f00093300300400600101a01b4b06bc6bd00800f46785b87601082708476976d4da4b55b376b4b87670954793845c28282d30b173992a2a509802a74e0d109b0ca00a7cf9380948322032840473c00be1250aa00a0003a101c0ca04f97c0d100000a00409b0ca8d90942d48320cb2031250aa00a00001c01d0037cc87496f2840ca0000ca25d0b10000040aa80013534c35e0d50aa0003b415a35435e0e90aa00004f0041023c009b67b09b0000037837870aa73f74e7a209800000a3303780044c27672d35c238497908502a15583081e0815025c126f09585639a05720e02783886f0980b101c6e60f02b80950001bc0030b12336121250b10002814840041bc01c1022b86d30980002de43e0ad11e0980b101c01d3f50f00952b80950001bc00300423361252b0e99468bd38615a3220b100000381d01d122442,
0x9804a04e39d0ab0ac22622c0a20b808400000400606b5761e039507e07f57f0371fd08f1fb2710248eb06b0005925c406b5aa08404a4a809b06306427006b00000300400a20579a07e07f08f7704ac2260c739703742b09b0001e000400639507e21e21407a21d0241282262460ab08400036e0030040060ab0ac22622922c0b886504e0611021e039507e07f57f21e21406208f0592718748eb02494e28555e5c16c901f15515a0df31335c0f50fa32a17d14419e1493610ad4731b937c06b00033633d0f80fa0fc32e01f0004974a74bc54f7757857e800300400678809b7687ed08406b09a09d8530958f101f07e07f47d0377e70280094f523a59600900024636e39d0064996b36b40b60b72430234f501b24506b7ae06b00039c0036b36b479b09b00000400601a4c009858001747908403e1e009b0360381d10241d208400084700378e8f106386109b00036e00309a78d09500003903a08409508400006506700a28807e21409800000300400a09506228839d07e91878c0b63f1095,
0x6b39d0ab2260b622c06b00006200300a79a07f06b2260c722702809906b0004a400a7711280237801e006b0001e200300400602f06b8470173c147978c15e72285d0843c20370aa6300a185755b3c60ca39c3c80739351f74a14a01e01090247dc0d174e27e0592b96ff0d515515a0d207597a34645f0d432817d0f555818f46a19c46901700030630a0f80fa0fc3620d500070115515a97a32d34617d9770d20000033eb7630d100009b07607708f2ff0ca0000c60c700f2a60a124d0aa00049d00f1f71fd07e09b0000657d10e306427a08400009d09f00400601777e36e39d36d1154a91f780f07c78b01700000406b3c14795aa09b57601a08406b00000400a1d73c089903712863002458409b00006506606700300a09804a86121406308914f22c7630c50c72ff08400000300400606b47c39c01a3965761e03c885c2460b612836d02460001520107506b00000606b0845761e009b39d0731f707e1fd06b0000ab0ac49385c0062263e828807607e5b61fb0242d865509b00006500a,
0x6b0d45761e002302809947c5aa57d22a06b00006500300400639d39c0840ab0ac22622c2300290b60b88651025680591e502339b07e2882000760bf6f722d0a53eb0d400006306473308400000500608402e02f48a56606b5761e002302809947c5aa57d22a06b0005735b400a07f1fb09900006a00300606248e48f78279a79b5c107e07f0995aa06b4f502302857d22a06b00022822936e0060290a50ab22622c4a40a64a22b24a01e002322d0ad2b309907c08d4850370ca8e65e21558cb01f0990001c61c72c82c91540ca0004841e000a03e3ab03748507d08e3030d215515678109906806956231917b1260df35c0990001380ca09931512618a35d09900013517b31935d0995210fb1904721be4740990008c311f16018b1260d200015515613846018a35d12012617b0995e218e19010a1ba4740ca0001c61c71c92cb10815339309900000400639608409957684903757f08400059206b0990003bd36e00400602c0ab0ac22622902922c5630b83978650378490490840005aa00a,
0x2f3f174e0dc87106e1f90e002802923a83e14c02900000c1f809200400a27e3f37960c60c778a0231fe24308297627f0f30de0e085745b12b97b15631831d0e20e00000fb0fc3660e20000e01603453471010e000044797b1560e000013516617b31831d34b0fb0de00057300a03c0288a50dc0000030050840e378648a0db00006208408400009d09e00300400609978836e39d11503c3960731f74a94a82468490b60373c30d200002e02f55409900009b08f03c02302809903c00000a78a03c03c00006b0d25761e00230280da47c09906b0005aa00a22d1280c72260da0000220030040050d206506639d39c08448c48a3c15aa0d802802923c85210b0d200057d00400a22c0c73c20373c60d800002200300447902e02f06a06278e79a79b5c107e07f3f173c75b0d257d02991f9252ed0d20002280030d202802901b08e91f2ed0d200000c2271060040b93f307c08e2b279201b02322d6f70d21551560d50d47541354470d200031231570d0d500015644512b34a34f1200d4000006,
0x36914936a0d200002222d48579008e08f0ad0ae3202424840533030955e218e09b1ba19a36914936a0b500036736814909b0001c61c92c62cb1521ce2ca0950004b05925c400300401000a79a2053972140ff03704605008f07a27120b02403c28555e5c11647920a60a755c15562e0df35c1733115600ad24255f06b00000f22c3f903c00000300a7837890620630641bd00b00b00002c03349e0030040067837890620644a039d0ab1bd2264a44044a202900002200300400578802b02c01706b8470db0d209578c7220b702903c39c0730741f71fd4a14a01e002302824310908009b02f77b78674e77977706d83427e0e007527f0dc0c60c74840b50f30e44640e385718a97b15545b12a3453290f801700013113516617b32934b0f70fb30915555818f5a80e40000e346416518a34c15d3450f832812a3290e300013516617b34c0e300048500f0370f30b20c53029130dc00000400a1d80373c209b00000a09b03c0dc0768a50231fb03c0000230281fe0e000000300400647978e02e,
0x55c1551560d513506875444706800000c06922906b2ec2ed75406900000c08e08f75c06806b0000b90c900f13406900055c0d406800002200400502914e00b02b08406802302803c0da06906539d0ab0ac22648c77b0b80401e304739b28808087802900002200300400579a79b4c04c456307f1c302e02f48a48e1bd48f7820a60a75c117a22722d2130ad0ae0b922955c15506948503705748406b5e21c70ca2ae1c98e71c22cd06900018e19109b1b936914936a06b00007c07d08e48405306918e1a33035e209506b12a13112635c06900006b1a646017635335d0e806b00037746e19a3881760e835d06b00009b19a1ba36936a1490690000220030680650670d676339d0ab0ac09804722638622c04e39e0240b86552b806800002200300579a79b4c04c276707e07f06b02e02f48a48e3161bd48f7825c117a02403c5665560a60a755c1550b50d242d0680697544810ad47e0df56062e31117335c06800000c02208e08f32075c42c2fe0ad0ae8e90532262420955e218e09b1ba19a,
0xc605a0bd44712b13231717234b04000042e44512b0de31831d0e205a0000a10a344512b31831d17234b0fb04000000b02b8470db00b00009d09f09939d0654bf01503203355401500000614e01584705a0305540150000040060680730741f71fd4a977e24608006a0150240690280403c33cc0b60b92f80150002420690690005b800300f3ee36d0233f906a00000300400679b06c06d0150240680690280401f83c34a977e2460b606800000300a8382440b63b80472460690002420030040060283ea0e01f84a904077e0ff0822463c32f906e0928570b92f806800006200378302b02c80d0650005b500400502906502c03203348947956802900002200300400514e00b02b08406806506739d48c77b0690d60230280400ed0d873c75b39b1e30472272880b90808780650004c00030040064c278d0dd0240690280401c40471e306900038600309876304a39e06900002200300447978e79a79b02e02f4c05c14c276707e07f17a06a0243f10a60a71062030690282273f308e08f0b9,
0x79255c1570153250d70d932401700012912d3240150000030040050174bd02901500b02c4897894a078747909a39d0520734a11f700b00000300614e00b4bf5b302e02b0317891bd00b00084700300400688378778c78d4c37220b702e15e4793c20ed0280500513c81fa6300a17530aa6580240680d174e2b906e06f55715562e97a55907532817334455a02e00002e02f00300500648a1bd78683402474e2430405f57791fa49106806e06f5571555a81a903e0280e007507606505a27a1ab48503727b0f30c50b21910dc4310a33721af1b038002e00000f1fb1fd07606800002306d07309a0b77ec00500f02a48a0e00751fd48d06e1a949105a4850571914840b20c50dc8022874310a342c1ab3721af1b03800650000b40c65ba1ab48437237e19305a00000a3161e418f05a0a10a30be03e28838667803e00007300a86403e1fd06e2b70c742c1ab37219337e03e00048100f24d0b20c52bb19037337d1b105a00000c0040063f106e06f71797683e0f30377b35571560402350283f3,
0x502906606785972b9320172104a231f4a42260af35643001700002201721202302803c0a60a77a512322948578f06f4a42b74a20ad02c01700013e00300400f3978710290000220030040051da01803003192e02403c02901f85966d3be3bf0448380288c10180000a60a772b0522480ab0ac2264a405a0660674a20d602822922d0ad02c06f03e48504448407602e8ef01f01f00026e85604005a0000c07a50030287c61d505200000d2ef87a00403e0ab0ac2082290281d56c213533c13704000015715844e45a3240fb03e00000c0224c00040054c25c67670293be8591c30288380290000a60a772b02906606793201702900026e85600408820802579255c15715845a1333240290000222706bb7b07c70030054a093285972b01721202302803c0a60a70187a57904a44a22480ab03e06f16e0764840291578ef6c201800042d04448407602e15716945a12b33c03e0008ed01512a32502e00002293302915757c1140761686c213146002c0008f801512f3250290007684c2767791
]
private def chunks_g0_3 : List Nat := [
0x702649e4a64b24bb6b86b900900b6ae6af77678378878983d76976d7806b204700c00d4a14b50157873c209a2482800b600600009d09e09f0040062482800b60b72443d50231da14a6770150000630640038b010778700d0000225b500300406306400c4797873c206606772b0a60a752800d05682f04d2a800c0000220030041da00d01703104d2a80443c51d605211406f01501817733512b44e00d0002a70030571d601521202302822f57d01706f01817733544e12b01700033c45a12b01800000f3af2130760170006f176800f4c27677910245c655c0250150001570153250d70d932400d00002200401803203305601704d02992e00c2104a24a42260ae0af66d3562b900c00000c02202400400503c02c00d3be8598c102883800c0000220a60a772b01f0292bc0520af0b055200d0d602848506f2130764846c211f13500d00000d00400639704087100d00000d76800400500a4c276702c3be8591c302883802c0000a772b2bc0b055255c02c00015715815b324029000022003,
0x83886f8590bf4cc02d0201e500d00900004968200300a29c8d104b2ba4cc02d0200c631f23c2d700d0005c100300400f01506f07285831f8da00c00000300400a00b4bd0091e51e401c02002d10294186f82e00d38494200900003793300300400a00c74583886286f0090142ba74e0a20d00c423201701c1e031f04a2d73866a800900006d93300300400a74586286f2ba0d02d748502042d1e006e0bf2720736a821e0170000030148c939d0ab2743ee01701400008b08d2e120f21808601700000301400d0742d876301400000301402d00a02079a23c2d84f52040860140005c100a00c74e01576531f0200a600963400c0002d94de82543600f01c3420ad24301500000300c8c939d0a527401500c00033000302d00a0208c927a23c08e1462d70ad00976036d01500000300c00d0730747632da0ae2d800c00026c0038c900d00001402d02007801b08e43600c0004bf5b300300400a4c22d338432081e92a5c186f0091e50203973b600b0009334412b2745009000003004006001883,
0xd00004676900400a4bf5b34c21da01c0202d300c08502400093300300100700885b87682702300000100700846700b00000300400100a01800900801d0210273b346785b01000b4793843a101f02d0222386582a68e52a20090004d900f32b02200076900400a4bf5b34c20ed0b12d301f00033000300400a00c01f02d26c00b74e7cf20b00b0007694da00300400a4bf5b34c20ff8302d308101f00094238400c00026c00300a79a8eb00b0000030040010180083b346785b01000947938400c4bd00b78374e78701702002d0a00090004b000100701800043600f31f0170004bf92a01500000300400a00c4bd00b1e50203c27602a263400b00003700300b8d12a263000b00007507600300a00d27e21e7cf01400023c02d02000d0005c161d74700300400d74e9009033c47cf02000b02d00b00093300300a74575d76300b02d0202843562a87bc00d0004bf5b300300400a4c22d37de92a87400b1e50203c20b100c00093344127e74500b00033000300500a00b0094bd78378974e00c,
0x27e03681b2eb8e42e778606206002174903d1ee00d00001b00601802001f01d00093d33000400a01c01d4f611903d4c020720a1ee03608127e01400000400a32001202020708120a01200093300400a01f2080125b601200000a00d03903a0140243b02f103d04c11932b29347800d00000400a02402001b20727e20a08102400001f2740120240007688ba00400a4f60b13f101f00093d33000400a01c01d28d01b20720a0ba03d0812f127e01400000a00d01c02093d0140362f103d1e300d00027a28600300400500a07d8f23f33b63f10a70140001e000400a2071e520a04828608100d00000300100b02300902a78378900d00900000200700800482d83301000d47978738401401f02002d0a000d00000400f3c431f1da0494e373f01f00004600400a01f0201da01400033002400d02102d08700d00000300400500a00d38400c01c85931f1da04935673f0142d87b12d900d00083100300d26c4cc06e0bf86f90300d00000302d00a00d02001b07252752a1d504a0a283c86f3562d7,
0x94b354f00d0020020000020070080040144bf89237873875047938425801b01c2a200a01301e00200003603800300400a2572a320d2f81db02787400a00093300371f72109a01c00000400a23a3c202041e01b0002aa00300400a0127be84047933001b01478904c92e0271d405e1d501400026c00a01d7684f63a201b00000300400a01403403501d03639701b1db02791701c01f01400003603896f00300420739808193b87f8382fe01f00001c02000300400a8b202739a87f32094001c00000401b02056301b00026c27100400a76801b0200894f639788201d00093300300400a0140360384402f105e04c39739584184f26d0810838783002fe0c201400026c93300300400a4c04f684174539701400000300500100a01800848930e00d0124bf73875025832038401403490b07b87507900d00000301403825707b87507901400000301403925707b2748750140002ae2ba00381e9760140002aa0037be84046501200089200300400500a48a2aa7be84000d03403503b01401d012,
0x3ec0af2d008b20211b83636d0ad43f01f0000a55c185e01300716c35540f0af0ea36002400007b0972ee2f70ab01f00027027100300400f01300700803708a08c31001d07b3978b37128d42ba83501f0ab13386e2bd18c01e3661373d478b83601e0002ac36e14f01f0000ab0032bd85213718c6cb01e00027939d00300401300805d0ab2bd85f2d775201d00000300400f0060090130070080198eb01b48601c08a08c08e2d86000ae2da6557b70975455c120b06e7c381771e2bd01d31084218a83654201c00026b27200400a39a04b4a82854ab4ae82b64c15513744301d00026a43300300400600900a00d0130070083980bf4a04a84a34ab7527b72d84a477d08b2da60c8505080891bc4320cf64c1101597448370ea35735011b01c00004f00f00826a08e3a226b01b00027000400f01300808a08e2712d80ae3a228485f01900000300401379b2098310140000010090080080000010090070070000010020190130006be00200d0006bf00200a00049d0020090000010064b06bc6bd,
0xf0060090130070081e501e8eb01f08a08c08e2d86000ae2da6557b75455c109781771e7c382b84213601e00027300300f00901300700807385c27d2da60c36e05d0ae3c32d80750c70b62ad9310cf74076320125314f83774313674401f00000401300801e08a08e2d80ae28385f01e00027a00400f00901300700807385c2da60c36e0ae3c32d807507f0c70b67d314f2ad0cf21e25383774374413601e00000300400f00901300700801447933001c3207a301b01e01f08a08c02520b06e8d42ba0272d18f69450243ec0af2bd05d02631084218a54218c01c0000b80bc0bd00f01300824c02700026b28500200a00d4a04a84a34ab4a477d64c15515943d11b31102600085443600400f00a01300803720e26b34204b0bc4a84ab28577d82b64c13315515902430d02400007007b09700300f01300700839d0ab2d06552d70a57522ba8de0bd54502500026a00300400f00600900a00d0130070083980bf4a04a84a34ab5084a477d75264c15501f11020e20b67906e44c170945542024,
0x79300400f00201302d0a60cf02e03723e27631006d74374418c68f15543d43f11b02f0002a12b900200a4a84ab4ae64c15515934034411b02e0002a78f300400f00901331023e74374418a18c7060e534f02d00008a08e00d01300894702c00002f48600400f00600a00d0130070080298eb02c08a08c08e2d80b70c20c32da0730973a14769470c12a04a876f23b77d5c164c15982b7b666902900002f43300400f00900a0130080c20c40c62d807507688705d2da0a20272d10890cf23b23e21d73f21e0a68297447433100244a84ab77d92c64c15583713744302c00028600401308a2842d80c20c365b2bd02900004f00300f0083a20247522a62a00270260002a12a702702400093300300f00601300700833094301e48601f8eb02443308a08c08e6002d87280ae5455c10978627c382b1371366cb01e00093300300400f0130070087527b72d80750762da60c7d30a20272d10890cf73d21e25383713743b15513631502400028600401300808a2842d80ae85f01f00004e059061003,
0xaf3ec01b00000301300700802f08c0257bb8d42ba2bd0af40f0cf02500026a00300d00700804626e78093693a0905087bb7522bd3ec0af02f00027027100301300700805708a08c01d07b8d42ba2bd0af40f0cf01d00000f01300801902d04e0618eb26a08e26b01900000702608a08b2da28943205502d0002d80130080ae2da08d08f7b72bd7bb02600000f0070081e91e405001e00000300400f00600d01300700878802a1d91e201c38401e47c39c07302202902627e3aa8eb02d07502e80194706d2d00c583211d43515543d5c18d213734835a0e601c0002d82da0c302e00000301300820121c07002d00093300301300700872807520121c06c02900000400f00900a01300801e0263c102932b80102c2868eb2d108908f28905d2d00c30c502f07521e02d2a63c42a04a876f77d64c0cf23e11074482901e00079300300400f01300702d0cf23e23b0a682974423274331002e02d0002d447e79300200a02f2a02a64820a64a84ab4ae02e03764c15574011044c11b43f02f0002d1,
0x1300801e01902501d02907502c32b8019477bf2868eb02f2890570240462d03c202d74778d0c301900007307709700400f01300739d4760500b33c20c940f02f00005305505700400f2a12a70462b93c20c802d0002d32d800702e0c20c34760552bd02c00000301300820121c73f02900000300f01300700801b6003302d89430ae5455c17b771e0ef02500007507600802921201b00000300400f01300801901d01b32b80102c2868eb2d108f6f10240462890553c20c92d074778d0c392001900000300801c01e04e0610247522a60272a001d00000300801b2d807608a8870530550572da4332b87520ce2b901b00000300400f0130086557b743302c2a00463c286e78d0c101b00001300700833002d04e94305565c2d87b791e01900000300400f01300700801447933001978383120b8d708806e8770572703a28d42ba2bd0af40f0cf01400002a00400f01300801e0193207a301b1db03704626b01900000300400f00d00701b01d02508a08b26a0464a09364a33974a408806e2d0,
0x32b80102402502a78385901d2a673f0150a900c00000400f0130292a10252955ed0205c123e02500004604700f1e30290002a02a100400f0180130373100203c20c923e0cc25102500000f0130083a279e02402400000300400f0180130084791bc3302d332001c02a78383120b20e0201da05127106e01c00000301c02674e02578301c00000401801300820e90602009139809322302600007b09400a8468ea02500000400f01300801b20e7a30205ed1e504626b01c00007b00f00721321609101b00000f0130083a226b79e01900000300400500f01300700801c01438401902a78385901b01d2a661d0a90573a273f2394e37bf0c428907740f0140000a60a800400f01323b01d00000f01300700833001d01b6002d35450a423f2440c001b00001300821206c21c01f00000f01300801d73f01f02606e07521d01d00002a04304500300400f01300700878379e69001d07507660c48008821421d06c01d0002d860000f0130070086553425450a42b02422440c001d00000300400f00d,
0x194ac0274ab76933077e26a08a2ba2b20b70c62d701700000400f0180130080154793a101702202427e8eb01c8012d02d101d2a63c402023e0cf01500000300f0180292a22a74f102031f78331001d0002d300300f01800802e0750bb02176306e21e01c00000300400f01300801c32b80102401702a78378701d2a62a773f04428908e4e30170000030040180130170252a63c401d02023e8d601700000300400f0137837875c174e0170208e001700000f0180252a22a74f131002002500000300700801d0292d007e2d60c82320cb2340250002da00401801301c0250292a202e0c30c50a288721b05d0b23c501c0000ce00300700801d2320cb2340290004330040183c40207970250000070080240b40c72a209c04f0ce0272a023f0d001c00000300400f0180130081bc94233036f01526c2d30960978eb20b06e22320209339802026a5bc79e43301500008b08d08f4b40030180087a402021607a8174e34363e11a80150004bd00300400500f0180130084bf5b34c201c38400c2d3,
0x628bf00e03a8a08446550c38fc7bd47d28b32b4868bc03b03f3a008801a01b6cb11d34135b15f00e00016517618231701b00095400911010d8ed0d331b01700002b00400f01300700800c01732b33080128b0352f039d0b38007fb03f00e00e00000e02802b0350367bd95400f00601300700c0c078e28a31603d0c33de7408e31e371a11c56111b16334400e00043301300800b2927b701700028680a00400f00201300700800c03903a0146bc6bd0164b354f27e93d7684f632b28b80101500000300400f01300700800b00c54628474b74d84495202728b32b29295601400000d00b54e01000000a00b77c00a00000d00b49f00c00000300400f00200900d01300700800b85b8760230100146bc01600c0153203847a34793301bc01901726c01c01b26a4a06a54a42d009700b00000300401801302690606e09020201c00009401b01b00000300400f01801301708b08d4b44ce01b02090620287731001c4e32ba3560272d101700000300f0085372d783801c0002d04bf6bc01800a008,
0x4af6521616f601e00095400911010d34d3580d301d00002b2e52eb00301300700c2734ad07b73a90a09178e09a01c4af3b53051616f601c00095400911010d4460d335801c00000400f01300700b00c25c7c025e03b03f01b80101c48c07501f08a42603903a2567fb06d0b339d01b0002e500300801a7bf01c00000f00800b00c01c01b07548c25606d06f21401b00005700300b87225843308a01c00000300400f00901300800b00c2568717bf2e52eb4333f24ad8d701b0701104af30416566e01b00044674416501b00000300f00201300700800b2aa0127be84000e3207a301a01b6bd0164b33a793d28d2940c72ec0272e600e00000300400f01300700800b00c01503d0418ab6557b79562e542603903a74d0ad0ae29403f95828303668771e47d01b00000400f01300700832b3302e680101a00000f01300700854803401e1e201500080a00400f00201300700800c0150360381ed03d00e6bd0164b33a793d1e303511932b80128b00e00002b04c00300400f006013007008958786,
0x6ab1825618ed0e101400000301300800b00c00a0057527b728b4ac29177079f26a00a00000300400100f00601300700800b00c00a01500501b27003903a05b2713991db87120a95701484430002700e30374d28a86c08f27921301a77d4aa01701c8ed11c8f812733332117b84583845800600016816a6cb01c00003603800400f0130051db01b00004104e00300400f01300700800b87120a39703627003905b01a00e30307c08f1d928a79b2149572790174af76e33368a1a11a601b01a0001681767260030010028ed12c38b19a23636c37014301b00018618846201a0000af0cf00400f0130076903de00e00000300500f00200d00700800b00c00a01048977b30e00e4a176f66a37873875001a6bd0164b376c4b52583204eb03503731603d1e300500093300300400500f01300700800b00c01503d01b32038425603503703a31001a2ba03801c01e03f0578c87fa09a78608c0713b501a00002b2bd00300401300700c01503d25574d25925c09181a09a86e2e62ec01d4ad8199143b5,
0x28a39805e1d31d405b00900000300400f00700800c0052132143970580821d31d426a05b00e00006400300400f01300700527187727031f3970598b21d305c00a00000400f01300501b26c2702710390898b220a00900000300f01300800c0050063207a326a87226b00600000300400100f01300700800b00c00500678378806200e00a30002743379f0542920ad0ae54501156929430374d1d383828405f73001c8bb63582a6ab00900600000300400f01300800b00c01000500a0510560577527b72702940ab0af26a39839d1db4a258d4a474b77f2f20170cf4a57951698ed1813500fd17f56933800a00000300400100f01300700800b00c0053a200a30002700e30328b74d28a0530555691d301a05f73001c7bb63501435624e82a6ab00900e00000100910d8ed0d37b631c00900059c00f31f0176ab1761828ed0e131701c0002792838ad00100f00800b06f31f47d0176ab84524d0ad69712746245317b01a0000ab00e04339d00e00005505705f7bb00400c00500e56939a635017,
0x2ee2140750b943325c79f01500000400f01300700800b01500501b00200600d00e0100110120422a603a05b3c525c2a707632b2b83030cd01400000300400f01300700800b00c00500200600900d00e0100110123a22568fa00178378709a06d06f31f39d04301d6901db2148b007533407021301467412770b46217b00100000300400100f01300700800b00c01500501b00200600900d00e0100110120240422a632b05b1d96901db3c53000142553030b40c778d0cd74874735601d2ad24374a46230a1271684587637410010000960970130073b501400000700801138401200000400501047901100000700800637801000000300700800673800e00000300700800675000d0000100026a500a0000100024a100900000d00b00266a00600000300400f00201300700800b00c0052aa0127be8404793300066bc6bd0164b354f1bc00928d4f62944c026c01b05e1d41d305b26a3987a30205bc43300200000300400f01800800b00c0100053a200978306200a00e06f0194a24a439a020,
0x700100100000300400f00b00c00500200600900e01000100a78378709a25631f0207c13c60a700100000400f01300700800501b00600d00e01001100a0422a22a78b20c123a00700000f00800b00201200a01176c3a24b525800a00000b00a4b30110006bd00100a00000300400f01300700800b00c00500200600900a00d00e0100110120010147bf8fa8722a02a63c401b77a65578378878780107109a0510571db25507307607725c01d8fe39d4a52fe06e65217716965331e3520fd00100000300400f01300700b00c00200600900e01001201478378709a01593c43342680101400006d06f00f01300800b00200900e011012751
]
private def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 433344) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
private def checkFinal (depth tokBits tokMask perChunkM1 steps chainFuel fMask : Nat) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask baseF ++ seg2) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
set_option maxRecDepth 2000000 in
private lemma chk_final : checkFinal 12 12 4095 255 2568 64 0x1ffe004f7c01fdc004f74003d800016401ffbfffc000000000000b00cc7000020522c46fffdfbd0e7cfffb6ef5909007cfdf27bbfffff7d77c67fb2effeefff4803fbaeffffff704000000000000000000402048000020100124901918007b6d147d31d60cfdfff7ffaffffffdff5effbffe9bffffcf7fffbfff5121b356040052ffff7c7fffffffffff7f7fffffdfdffebffefe47fffbffbffefec1ffffeffffefa0015000000022058f8100000480010000039080ccc82fffffa20414439531901f7ffeffffffdfff008300080021f01200000de0039e69ffdf79fe607df7b0800000010600000000000080000fbfffbfffffff9fffffffffffffffffffffffffffffffffffffffffffe7fcc68fbf8ff chunks_g0 = true := by
  decide +kernel
private lemma glue_all (hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl)
    (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 433344 rows := by
  obtain ⟨rows', hlift, hLex⟩ := exists_lexmax_orbit 7 433344 rows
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
  have hAll : ∀ cl ∈ filterMask 0x1ffe004f7c01fdc004f74003d800016401ffbfffc000000000000b00cc7000020522c46fffdfbd0e7cfffb6ef5909007cfdf27bbfffff7d77c67fb2effeefff4803fbaeffffff704000000000000000000402048000020100124901918007b6d147d31d60cfdfff7ffaffffffdff5effbffe9bffffcf7fffbfff5121b356040052ffff7c7fffffffffff7f7fffffdfdffebffefe47fffbffbffefec1ffffeffffefa0015000000022058f8100000480010000039080ccc82fffffa20414439531901f7ffeffffffdfff008300080021f01200000de0039e69ffdf79fe607df7b0800000010600000000000080000fbfffbfffffff9fffffffffffffffffffffffffffffffffffffffffffe7fcc68fbf8ff baseF ++ seg2, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact hF cl (mem_filterMask h1)
    · exact hL cl h2
  have hc := chk_final
  unfold checkFinal at hc
  cases hload : loadTree 12 (filterMask 0x1ffe004f7c01fdc004f74003d800016401ffbfffc000000000000b00cc7000020522c46fffdfbd0e7cfffb6ef5909007cfdf27bbfffff7d77c67fb2effeefff4803fbaeffffff704000000000000000000402048000020100124901918007b6d147d31d60cfdfff7ffaffffffdff5effbffe9bffffcf7fffbfff5121b356040052ffff7c7fffffffffff7f7fffffdfdffebffefe47fffbffbffefec1ffffeffffefa0015000000022058f8100000480010000039080ccc82fffffa20414439531901f7ffeffffffdfff008300080021f01200000de0039e69ffdf79fe607df7b0800000010600000000000080000fbfffbfffffff9fffffffffffffffffffffffffffffffffffffffffffe7fcc68fbf8ff baseF ++ seg2) with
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
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 w
  have hS : ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → ∀ cl ∈ seg2, validCl a cl := by
    intro a hF
    have l1 := h1 a hF
    have l2 := h2 a hF l1
    exact l2
  have hc := glue_all hS (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [HasClique, edgeBit] at hc
  exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
