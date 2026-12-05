import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2
import Mathlib

-- Checker framework below: reused unchanged from the merged reduction reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R2.lean (PR #69319), which adapts the fixed-graph gluing checker of PR #52414.
-- Certificates for the five weight-three bracelets: new.
namespace OMA.R45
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

end OMA.R45

namespace RamseyW3Cert

open OMA.R45

private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private def c164 : List Nat := [
0x3e377ddf003e19e278003e3ce739003e186619003e0a3e8f003e1adeb7003e3c4b12003e3a5294003e1d8b62003e197e5f003e358160003e392a4a003e399264003e3b4ad2003e3d1344003e38fa3e,
0xafabe003e1b66d9003e09de77003e0e57950028bf826699800f828ba2c00f8d6358c00f832bcac00f862088000f875ad6800f865795c00f8383e0c00f820a82800f876fdbc00f8ea1a8400f87e39a268,
0xd334c003e1cff3f003e3e23880028b01c07003e195a560028ba2689003e1a729c003e3769da0028bcef3b003e0384e1003e156158003e0394e50028bb7edf0028bb2aca0028be4390003e1cb32c0028b,
0x91a460028bb6edb003e16358d0028bf6bda0028b2f8be003e16318c0028be8fa3003e00b02c0028bc9b260028bc6318003e155555003e1f77dd003e1de3780028baa6a90028befbbe003e358561003e1,
0xc1800f8d6258800f87d4f5000f87a8ea000f8ef6bd800f871bc6c00f860b82c00f8f7ddf400a2fb1ec400f8b26c9800f8a8bd1b46003e35795e003e0ccb320028be6398003e0d6759003e0390e4003e1,
0xdd268003e1ede670028b8761d002669a2660028bf826699e660028b81e07003e154d53003e2def7b003e163d8f003e1d4b520028b89e270028bb5ad60028bc27090028bf88ba2e800f8ddc77000f8306,
0x8b400f7f94c9c00c9b466e1b80028bdca690034689224003e21d87600326d1a669a666003dfc9b27c9800f7f46d1f46003e0f4f740028b01405003e0862180028b9ea7a0028bd3b4e003e1651940028b,
0x326a7a9e003dff077c003dfaceb300346df3720028b85615003e3ef350003e0a6e9b00346ba6e90028b8360d003e0b0ec3003dfd4347003e0b62d8003dfb06c10028bf88bd2f400f86f1bc400c9a2d,
0xf8690a4000f802e0b800f8300c0000f7f99e6400a2c0100400f8e2589400f8a9fa7c00f821f87c00f7fd2edc00f7f91e4400f83c2e5000f83e2380e00028be3b8e003dfab6ad003dfb2ecb003e2e1b86,
0xd1bc7f0400f7eeebb800f88781e000d1b87e1c00f802a0a800a2f6bdac00c9a2188400a2ec8b2000f879ce7000f7fd1ef000f82e4b9000f863a8e800f88741d000f8707c1c00f7e1685800f8e308c000,
0xe5c00f836edb800c9bb9d5800a2f56cc000f7e7b9ec00d1be376ddb0028bcc2ea003e009c27003dfb26c9003e3e866b00346f8ddd77400f8eea9a800f7e5a9680099be3f866b99800c9b4699a6a99800,
0xf7fe15695a0032691e470028ba0a820028bd5354003dfd3f4f0028b90a42003e21cc73003dfdb76d003e3eb7ad00326f7bb6003e18ae2b00326d19ba6e800f83b6e8400f88771dc00c9af2bc800c9b97,
0xcc7310028b8ca3200346c7f1f003e1b36cd003df95254003dfed7b5003e00b42d003e1ac2b0003e21c070003e2cdb36003dff855956400f833ecf800f7f55d5400a2e1184400f7e9aa6800a2e5b96c00,
0xf7e4491000c9acfb3c00d1aa0a8000c9b466f1bc00326c771d0028bca328003e0c330c0028bf88bb2ec00f86c4b1000f7fe357d5f003dfd775d003dfca729003e0b32cc0028bb1ac60028bf03b9003df,
0xf3fc7003dfafebf0032686a1a003e0abaae003dff855755c00a2f70dc000a2e5394c00f8fc8f1000a2fd8f0800f825595400f82efbbc00a2c0601800c9a3b8ec00c9aceb3800f87c4f0000c9b63d8c00,
0x4a000f8f38ce000f8687a1c00f8f20c8000c9bd5f3c00a2c0200800c9adab6800a2e8ca3000f8ebcaf000f7e769d800f872664190003e0f73c800326d6f5b003e0c6b1a003e3d9f67003dfdab6a003df,
0xa2f26f87dfab27cf4aab9f44054d8e554c7f5400a2fdfed20fece1057bd3003df55d62401000028bc9be1f7eac9f2ab9f58d5515331bd200326f868bf7c3d0f99168724c97d1003dfa2e8a8528984d28,
0xaae7d554535b4e40d9985b871151a22280013c3b13c00a2f2664199d704a13f5d635746e83f3c4333f5728102a2296f71cfc13c00f802f0b52af7800c9be1f7d8d1018e554c7f7000f802809d2af6000,
0xd7f5e6a87f6ac6f635b73e599003dfd1b266a3759a1b63f46e5d000c9b46f85746386e635b73e46e00326134fa635b81b974003e25f9aa390fd003e1f7d6b55440f7154318fc0028bf7fe2ab27cf4bd5,
0x6da5df665bf095ef90007c8fcd7400f7d605550541400f7fe08cc028c94c0b17a178b75f5250bf5c0028bf7eac9f2ab9f55371c00f80b40ad6a47cb12d0005b1212d0b4003dfa2f46c99f9dd6686d86e,
0x518e5504036c0031cdb6e08a003dfa2f26f87e2ab3d2f55c722aab31d8e14d6d390366616e1c4546885300346f7ddc580dbf9800505d32f7e5003e1f7d5457d0441000a2fe0d1b26f7e60d7a5fd7e5e,
0x17c5f003e1c9b46a2fdff8153ccb33cd736cdf382c812580a9289125b95f76db8d20cb3489ad2930d2cbd785cc2388e00157af8b2afde92c8002a51257ddb6e0d226930714bd5b800c9be1f7d6b3f0c7,
0x5442f484080151f45a5a9645f003e2c9a8bf87dff82332e7028563285a04c0679c0278bfe77bf6769d14ad7236d6c1d8df5a58c5f8e7578e3307441d00346f7fe276b592a0a7d61d3777301d485699b8,
0x2ed1e96800f8bdff8f46745da1c4cb760aa58dde3625900326630d27a400f89b1618e568800c9be1a2fe0f7ea89c6a7a8ea6a9516003e1d1b26645bb3d4d2003df589dd358cb003dff828b5795340011,
0x9a651dce4e75ca927ddc4f49002d3002c0057dd7331d700346f7d6e80ddc580d3a9400f8326d1bdff8b9887f9a8839b88b9c88f9e8939f897a089a6be8a5a7436c1c76b759ec2815f75ccc9ac00f88e1,
0xec172588e506d9f5607c1159b93800f7edc30adb55d3d003dff8a8b02d532c812580a928a6ba96fe75efdcb8e1cbd7a02c00c9be2a2fdfd18dbe53c0f17c6f07c4f266ba976cbfb28daefdca9e1cae52,
0x740cb28d63778d894800e67987088d94400d1be3c9a516ec8d779bc4388d0006242dbc7748d94400c9be1f8a8bf7d6b54d3d6443c5c8e56775e93b5f93800d1b26f868bf8bdf5ad534f5bb647af0f43c,
0x16dbc5fc7becf99ed39849d3639ea700346c99da741d1249dd6ec63425a76907b1ec00c9a8bd1bdf6efafec0cb589da06d635610e3edbca9800c9be2f7fe3d19fecef3dcfb3fd0742d0f44d1651579da,
0xf853d646a62ac00f8f4693bde49c2a2acc0334cf7407b691de6f10a1ec00a2fe2f7f2e3872f5dccf003e2f8f465201733d47748e10b0ab5f9de16c7b2ac00f8a8bf7d53a0e82f794b05d493842c5f866,
0xcfd49cf82ccf57ecec66745bcecf99337b4e60974d90a003df1ee43909532ac7b003dfa2ea78420f2ae83a087b1ec00d1be31ef99e613633497779bc4387b00346c99dd6ed0b33400745441ec7b00326,
0x28dd050cbba9c00f790a42800d1be3f7fe0c9a8b42a1083ea69825f97a5d96d44e64cde613625dde6f10e42800f7fe3d19da510cb2a963778d851000811d1e64cde60844daa600326a2fdf5294bd0017,
0xfc1c0028bf7c7ba6698054150028bf7fe042a4390bd352aa7e648d33798ebfb058a8a3081ba25632a10e59dbc0701530c97629330a42c0ba3553a3405400a2f46c9bdf768cbec3af6ec626f0d858caa,
0x57aa753800f88e12ed2542800a2fdfa625ca665b54cab2ac00a2fe2c9be1f7e989729996d534f5910f43c674e55d4325c045649583107b003e2f7cfd49c6616d0d3942a6accf74c72205a4b7ee066d9c,
0xf7f26a2fe1d1bb4c3bb3c35dac3173003e25cce539dca2513c734bd250004a9270b98a5cc00f88e50e99d0fc505cc3a003dfc9a8bf87e2ed30e2e3b3c352bc30e539dca62800f7cab4aa4390bd342a51,
0x5294b314175e14916c2c6032f003dff8be0a2ea437ea365b2e003e2aa0e5675ca3c2a800326f85724283c0fcf064dca170781cda56905eaa000a2fe2480b98540285927811d139799677983c13662800,
0x18cc202559368c66f9943f809003e1c9a8bf7d931a0c663d59aca8a4a2b3a242e6209500346c9863308a656409368c64e5be25409003df42cc2519592981e584a6003e216d0d33d7874c5e1c9a45e000,
0x3586884db94e89107800f8726a2c1e64c951a05c1998f5e6b20deb36081e003e1f7f26a2c6330959078c60582155994522b210817acdf151d4f0cc1e0013b24d3c734bd24c0070d363c0a600346c9895,
0x3c037003e2a2cb985402859d181399aa3980cc00f7fe2a2e332e40100a32f781e07800f83dfa2c1e83e105294bcbcc50a42a4ad802e01e003e2f87dfa2f46c99273942a6772f0f03f2981e4f55764e14,
0x34000f7f9a30800a2fdfebcd0ec1622e000f7fe2a2e332e615004028ca1605415003e2a2fdf8ccb9854028c8fd859d10710d90e425296730c1c003e2a2cb9004023f4666f17f25094003e2aa0be675ca,
0xf0d92003468f58e00326d19b662000f7ee360800f872663979003df90d67003e1c999258800d1a9356400a2efd55800f8aba53c00f824552000f8a2e51800f7fa44ec00f7f5f4a000a2ea33f800f8285,
0xa2800d1a6398c00f8733a2400a2f7fa1400f7e9998000f86e591400f80280a000f7f6c90c00f7fbf8f400c9b466edbb003dfa922e0032698209003e00a4290028bda5f1003df825be0028bc0db6003e1,
0xa2fb3acc00f872664591003df8ce33003e1e12b2003dfed2a8003dfe4ea400326cd6a300326d92990028bb0293003e292248003268b22c003df9d67500346f8dde77800f8680a0000f82388e000f7fd7,
0xf7efebf800a2fcebf400f825e97800f7e7d9f400f86f0bc000a2c0802000f7e8ea3800f8796b9400a2e7c9f000c9a5896000a2e1384c00f839bb8c00c9a799e400f8361b0000f7f2aae800f86398e400,
0xf855455000c9b53cdc00d1b37cd400f7e5d97400f870dc3400f7fdbccc00f88711c400f7eacab000a2e1b86c00c9b85ca800f8a92a4800a2ee1b8400f88721c800a2eabaac00f7e298a400f83a6c0c00,
0x3e1e9f4300346d0f4000346b46d10028b8da3600326a068100326d3738003df8de37003e288e23003e09fe7f0028b83e0f0028bf88bc2f000f8ad0b4000f86afabc00a2eb4ad000f872664d93003df,
0xf802b0ac00f7f3dcf400a2eecbb000f7e288a000a2fd6d4400f8351d3400a2f48d2000f83e237cdf003dfec34b003df9fa7e003dfc972500326a22880028be074a003e08aa2a003e2d0b42003dfb0ac2,
0xae2b8003dfb8ae20028ba6298003dff675f003dfc2b0a00326de75c003dfcf33c003e0ddf570028bf4353003e0f88e238800f8686a1800a2e749d000f82b6ad800c9ae7b9c00a2c0300c00f8701c0400,
0xc2308003e28f23c003dfbfeff00346bd6f5003e00bc2f00326cd334003df8721c003df842100034692649003dfb1ec7003dfd2749003df581600028bc9324003dfbb6ed0028bb76dd0028b8d23400326,
0x77c00f8ae8ba000a2f92ddc00f7f75dd400a2c0401000f7fb2dd800d1bacdb000f7f17c5c00a2f5ed7800f7e1284800f7f76da400a2fafd9000f7fa5d8400f83e238ce3003dfa368d003e298a6200326,
0x3e2c7b1e00346769da003e2c4310003e2384e1003df56158003e2394e5003df87a1e00326ea68b003df9725c003dfa1284003df58d630028bf88b92e400f7ee0b8000d1b11c4400a2f16c5800d19df,
0xb16c5003dfc6719003dfdc77100326d19b96e400f7e0882000c9b466ddb7003e2d9765003df58561003df83a0e003e2eeb7f00326a769d003dfe0b79003dfb72dc003e21d475003dfaaaaa003e2bd2f4,
0xaeebb002669ba6e0032688a22003268320c00326b9ae6003266358d003e22f8be003266318c003dfad6b5003dfc1705003dfd6358003e2eaf8200326deb7a003df85e17003df55555003e2f1b8100326,
0xc3800d1bbbe4c00c9b1cc7000c9b9de4800f7f0bc2c00f7f60d8000f7edeb7800f7e358d400f7e83a0c00c9b466f5bd00326eab8500326f1784003468be2f003df5795e00326cb72d003e2390e400346,
0xe0000c999465000c9b02c0800f7f8fd9800d1b66d1800c9ab9ae400f7d5354c00c9bb8e5800c9b41d0400f7ed7b5c00c998f63c00f7f73dcc00d19dc77000f7f04c1000c9b0fc3c00c9a6198400c9b0e,
0x37e74998279d6768540100a7785a7853a79538002e40100bde5b0435a995387260007b675961c47b00162560c49b00099a6c9980099a6d9b400c9a91a4400c9ab1ac400c9af3bcc00f7e1485000f7f80,
0xf2bcd86fccf2d02002332e7028540100b8f8ca16f79567c1d1c06ffacf99c02a8ed798e854b08017524e1aa9c2aa68a57351409660800036df236c002e40100bde5f45e5e9a63878f00120c9b2600028,
0xf03c2e1381f07c440a1083d273942a24d5c02875661c53d80a001d0a921c940a228508dde1b749af93cbc1664c5158551c0a3a0164d51835c0a000e19ebcd7427bf321cf2bcb86d5c0014b05d655261c,
0x58d58404220022e37e74998fe6a27581e0c6fa0b828d7000df9d2669d6768540100a7785bd89e2279e6288a6048a8bc0000bcb72c02c008ccb9c0a1500402e3e3285bde55addc06ffb7b007c1c3e535f,
0x74618e6604e60f96dd18001860a0e55f1af15c7c6c901001626f0f73dc002e6156a216158576c4e51e1877483228584741b6c10e8000b9c0a15009a88595674701bfeb340300ed604e8688a1cd046422,
0x17d1a45e19d7a386aa69ea91e87d1f9a4b1c5cb198d6dd9a1004f13c005585641afe405b642704740c900233854028ca1685dd1862b3e6604aa3b5e63a16dd4a258da6e15a2d8ca3251b2d80085a17,
0x7e1a4b1d07172c673db766aa40ef77641bf128f16343b002338540100a3285a17f7a1852c1736565788a5291d37507f05c008cc0100a32f797d52cc51f4002e615004028584f0bc2b0b7de4997a2dc4f,
0x43d64781ba3034fa174ee01ad1f80058d4d3b07a002338540100a3285bde7c102e53c4f03c1e138119c005b9dc5801434d5f7849f9a5cfdcc4a000b98540100a16f797d1a45e19d7a386aa69ea91e87e,
0xb6be432f4bd91bb3257c8b8df3f9f9278008cf8f8cadd7c2de2600066c71395955c03d0c9751f8008ccb98540100a328587e3581a2b9955a8e1068004701a587be3b63d7a01a001362109880d0e78c9e,
0x42432001e93df24b706b18325b6d019725b55cc85604b11cc06bc71395a6610570c9870c8001d4e11d1a068f1739846c59f7300006bdd0394e9610b70017a698e12900063260b5a5ea62d7976d896ed9,
0x319940e000390eb74c4b000e23a9d9108003942a67578144426056f0e0380016b54e93842c183c3b480470009e0ca60b5a5ea62d7976d896ed9b6be4f4ccbd2f646ecc95f02837e66854028590a741a6,
0x508060392d4d0f136954108002e6150040265a16f7a93746c112c380e0000e035394426743c0e0004a92b0d4bd74d0d601811a435000e50a99d5e03f2544200324b706342f25b6c424a8e56743f55038,
0x670520d000675ca3c051002332e615004028c99670e164d8a621c84674e51e0734a8e2145db748a92856059418060003a8516f468444c66e55420caf7b8510032442f2577dd527c5100196f944b2a122,
0x6912bb7ce5b819b6703f18c002e4010099670e93146c1394fd4a864389fa804ef15c0065be512e93436c15f852000b98559685a93746c112cfd1985b4357f6ad6274c34204721d4bd69129b7caeb8176,
0xf944b435225f803b765ab79951d0002e70285402859d1c044b18c5b55affc006418c0019074711973e06400195708f3190003f45b435d31c87569195b26c816c00a4ec13f46616d0d6add31c8752f481,
0xd938ed2f6607c711c1ca76497431bc6d1b31ac1f001c3e408521391728bea99334e40c07c008ce158ca161e84b5302406554130b545c052ecb14699508c1f0fd5d064001d04baa522aa8030191e1d000,
0xb761a636feb7a19c9a272d228855181e8006f1de4382400136464d108c008cf02004028cb014d919c0087212ff6ed56c9062c957f6f03639cde5312b4a8bd018e2731cb23cdc4d11d0380e00206234cd,
0x5343a02400acf59aa35a298002e6157461627c0063260a61a25f156b7459bfade635ef2784d74555410141340085a7185495278009c26e25400632601ea981e8008275e97d280c832000d76897c16556,
0xed63a90ba18ed3d99e3c0cf5663b7f8fb938ff50903bd0eb532bb2dcb32baeb288103702400905ea2b800ef3b770f740e800c6b1bc71208ccb9854010089f8ca1649fde3942a675780f03f0255706d58,
0xe1b20e1f21e2322e2723294090032d45b2c7472bca2ba2bc00814a50dc71675d80fcff551413680d76d422b4a5001d170b53ef037001208cc0100a3249fdecbc2a0cc008423683e37025da62ab38e167,
0xa58a54584290efedad564b577014060ac2c4904200323a5f8be30335ddf6b778db78a50002c9e9229ec0644c330016ba4fcfb07d40255384a110cea8acc9f254af5cfe6d2b1ade71be0f1dacb1ecab1f,
0xd2391db59612f6f14522db8e52f8070d40900035f78350034ac6b79c6f83c76b2c7b2ac7f86c8387c8788c8b89e2842108001093fd4ec59c516ef2c4a4f2370ac3b06c210800a4ae8566e9a526aa56eb,
0x48353aa20face1054e42e5244f0148e1246e0647f0648f1249f264a92d65cb72ccaebaca1c374051384e55c9500fc1355013000099f28cb91c79f68e91612a3ee6b9e11a4038a4495109da4bb49e436b,
0xe8e27df0139f28cb91c79f68e91794a3ee6b9fc0a4018e12914bb81d2790dafc1d2391db7c465bc9dbc51db8781cc354f9d02ec0900292ba159ba6949aa95baccf695a4178350016ba4fcfb07d40783a,
0xa6e9aa6009d7e6887f0cf0b6987b0dd5e1dc3f78d737a5ae93f3ec1f50134ee28e8e274801e0600027c95480af59f1c79642c6f10def1ac477296712df753c4f14dfbbcedf157f37404c000253b8a3b9,
0x35a4ec10d400cb83a0e8000ea5c1ee5b54d3d9b1911383a0016b93a9384ac184435aa20f5ceb3843e627c38274ac745411c40d761422b43a0015f76cda0e000071200d400cf2ecc633bbb719a732e,
0x8a7a88ab858af828b76c51bad8be3007156b761abfade8649e190b48621585c1c0001ceba3147d2d0ace10b349e41215fb48e4408198374cdab4348774dc92041c000b98541c27e1616c1c003260d435,
0x6444e0dc009392084a110d4000ea60a603507c1c8b8df9d2669b4fe9d6769bc649c6779e67807000aa20f5cfd3ace10e8f43f989f0e361c0c9d2b1d150471035d8508ad0d40007fa3d843559e27c0e42,
0xfd14866d4d165ffbc0d9c2488d5019130dc000735f87fc28789f876662543798298481672d242a4d5eb04af0e82c47c052c5210bd700fd710e54d5fcc4070005f94c30c3a000359707b96d534f66c,
0x44dc20148c4bc37000b918c9f59c19908190032e71f43a0f03a0834254390dc34000370e3e64fc9d0dc00ba292ba5599aa94bae950dc3700156b76feb79960e4007d4cf0dc711c19df443f5555408437,
0xaf263af664994160580005838f993f27416002e8a4ae95666aa52eba54160580005956b76feb787427816000cf0de581c65766c1656df310554670cc058009543f9515494c160cd47058001d35345bbc,
0x65d1e38cb05a416001953865a5a0b00e80033cfd1990d6add31c881691c9b7cf9b819c0dc004532d45b2c1d2feca156ae8cfcadf310554050cc5559c110330034396eb6c0e5dade5eae65f53e61aee62,
0x5816000168b8df9d2669b4fe9d6769bc649c6779e6780580006495058160001657ae8a4ae95666aa52eba543389f038a7a88ab858af828b76c51bad8bfae8c2314b749e4348e4437b76de0eaa910eaa,
0x64009829807c1f0001f0a26649c0207c00c9819a4ec107c00cb839065921ef944f66c6444e0700048094064000735c9f28cb93789f68e91757a3ee6b9f69a4268a441fe8f610581600034982b4a62b5,
0x66a883f0eace10c370c0726041105a60140854a0a26609c010092a06400cb83954e83a096b070711c19df443f555540841c001fe3f451198e51e1626ad72140542099e0700007f2e0e41c065539725b,
0x21087345bbc9062c95bc26537041230d8e74895201cbd0180f7313823cdd34c864553235007000b9855c38580e03800cb9c70e683a08577d52ed2451d20be1e0fd4d866210876f1ab26482201ce07000,
0x2ecb1b799504000481360080f0016b0d693056c1038000593b8a2b8ee7a389eb7df019d727cb93789f645d5ee6da66807260ad298ad6b601c07000070a26609c010092a01c00039e64b823020042f9ca,
0xb04712f873a9dfcd4fbc03c002e61500aa78581500120510020400076ab3234cd09238ed4978eba18ee678f35663b7f8fb93d400fd0b40d10108ffbdd164072071947902e3912b80f000b9008154cedd,
0xd040f0380003d4a79d5e8225333607950b8254b49551695a5794a5803c008da3703e399a30c32e38da70dd2f57c3f64de3106ef7ac4462def126f3723637d58ca32a810d0b40d10152d345c4f7ea4dd6,
0xd8a10645bba660faf84e114fbd938ed96bf1f9bcd2f66d18e1184c4d9d70da0280680e0000e8a3dab0227ccf62f2363f77b654d3d9b191138455c8283956b66c3d1f19f038005397303a5ecfa5dcfe5b,
0xa4268a44048a3dab0227ccf62f2363f75c7ed804001da234cd0929225d59a500c0080499804001364ccbb031c84e4712165103000010be009c8a565a0100003a98972822ae6096e84a1ac054d3d9b0d0,
0x6743c0fd576341b1a9635e4a70f9dd6878ed980e000a47f45e145a91e00e0038f4800c002e1c2621b8982c2e2001c070001801007000078275ecee5f4a360cf40ed727ca32e4de27da3a45d5e8fb9b69,
0x5afcff500f0380e0000e83fd3840fc31c215e5541000e0000c59f1c90b1b54f1a8d80e8de3932e3896753273bceddd8dd078291a91780e0022889c0caa20face1054f5df70214455f03c007680e1c470,
0x57895d0c16c0d3f06000d4ec59c7bcb1293b06c26a2c3058001b8100545a5e5b83e815001a85f8710d9b15fc6f05400635b73e4100007aaa20face101340f0033cbb318ceeedc669ccb839a6e9aa6053,
0x4167f050257994c008364654d0980e00015d7be44a27d842366227c83e378e4328e015000d703e7ce4a7de7018aa2e3accc2e620005415000186235ff089f57895848168453f06000e8f610575ff089f,
0xabab0ac65981b53b167132fbcb1293272c1b09d8b0c78291a91780c0005f528180012003020b76de030000398c982b4eda98ad7dd0553b8a2b8f6ba389eb7ccd88adbc8a075f35fc203e809f27d9f904,
0xacb1ecab1fe1b20e1f21e217a293890ac2c90c185f522dac6900dc00188900c0055addbfade7449e064005e8a40b24348b6b0192c01800f98387fc9d385d15eb28ca4180000c59f1c90b1bc681d25418,
0x165cb40bcb029cad225b4b3028002600a90a4a912495224891a4701800032a8abfd3aceae8489f844950640301a43dadedb1671b1293b0ec200c00291d1178c14597d5242b01800d2b1ade71be0f1d,
0x6600b2cc294880b0000c90f28daeba0600a2c9e604412545600a8a9289d7d53559ade10280090b94913c05238491b8191fc1923c4927c992a4b9340a02800b1671b1293b0ec2060002905e5f5a938c0c,
0xc06000034ee28ee7a389f7c01895482a8abe1daceae8780a00c0002956b76feb789e02c0a0000b2c9e604412a95515802a28a6b02c0090b94913c05238491b8191fc1923c4927c9929d092c755964d,
0x1d9d27ed0302800066b3e66a8ed798e86006dc966e058028f964ebe122bf651891746d2d82d60d207942a59cbf9095102800646beafd893882e7e96d1240a0022ccf2ecc633bbb719a722ba6e9aa60bc,
0x3d30889505808c0f61e8d88d7fc257a5902c007ad3facd00ed411e8519021210bc2b47d508360e020006897c1645655add86afeb7a192780a4efa3620d26ef5fe38f524bc2d99936f04c1b18f155b3,
0x36de501c0001c060180003a8daaf96a32ad99c06018000180a0180002b5e4a188d7c32f080a000d70280a0000aa625ca2e829825bea28402d3be8d8834b5f3dfc21ac603a1b125471394162dd843840a,
0x37cfe6199902c005e5b83e80e0022ccf2ecc633bbb719a722ba6e9aa60bc5ae93b040702c0002e2889c470ec074820f8435df70214455f01c0013c0776b1ac6f1c4820ff4e103f08a02c00acca6aa35b,
0xe240e0000b0458c622601b9280400ea635e1681202c0004a2e0a0df3f9aa664e462c12001745f871390366d57f1bc120022ccf2ecceeedbba2b71ef0bbc532f0110000b6318898010a600e1697c8b828,
0xce08ed301600242e5244f0148e1246e0647f0648f1249f264a92c1045ad55242b3857d6905e048001296504000d2ba3c6b794ef1be0d5ec731dac8381f7e6c7b2a2b09dc7f86f9720e1e43c8788dadbf,
0xc6d5ec7038f98ac05fe504800039da8a3b989f7c0ed20256d0cdad1cd6d2ce6d3b533a05b9404bc090c71e136be0418f07c4f25e106890035b776d11038006e1dc4481a001302f40d7353126c0d001e6,
0x867e505c100022ccf2ecc633bbb719a722ba6e9aa60bc0380e0000e55add86afeb7a192781276a28ee627df0674833605b3590b94ce644f033a5238491b8191fc1923c4927c99281092c0e003a3c693b,
0xa780600006a740b00006c2b75bab30c2668cc75802e8db2b32a32cba26cccd2a3b36ceb3c0e01800039884a3a3d793bd855ed0e830e3e6c0e822b09d0400e000100a26609c010092a040005f15686afe,
0xe46722bbe5144b82a0be1e1de751362648020887738100000b2e401009c34d88421ddd6f6fd1a3c76e53a20c100000b0256bd7e6887f0cf3fc2da61ec37d4d5e1dc3f78de8138a227079200380002c06,
0x749d02841000006ace38ed63ae863b99e3cd598edfe3ee4f500429fa82a1ef6a247f762efb173c100000b2e402659c34d85121087394781cdbd4285c691a5178120000b040954ba3fef749e427390348,
0x5ec70195ac0380002cb98540100996858136743c0fd5764e143586884db94e89104c0039478429d2740a104c0002c9f510cb4fcbe271d80480002c122552ed27909cf48e4672144e52f8781cc107450a,
0x6bb712eb4e383707b1e4d1f37d3752040000180bb8709886e260b0b8832e0e40e972ef96ef154d3dbcaf38423683e3704239c3238c370fc4311c4812a7ef4a82f5a86f604f13a8af747d772ece00c1a4,
0xdd8bbec5d004800f4c08020000180b032432e76b254187b69fbd2a0bd6a1bdaa2bdd7a03000cb8397d00c90e581c4b91c36b95d9d254189543c0fe54636531a868171790f9a1c95f11e724da9b9a1780,
0x2c03972ef96ef1bcaf303156b761abfade865c327a1885e150229fbd2a0bd6a1bdaa2bdef804813aa2b3a9549be6fabf2fb0200002de547c238d4052ecbe8d1216bc2f2fd5004c00842ae83eb047eb1,
0x2efb1740170000bc080100b01c00161c875742a428508dddd22ddc11e056164936c08b205bd718920580002d98714f605800384e9740130000b0222e37e7499a6d3f9c39d6769be719e6779e00800006,
0xd7fc200e2e0a0df998279b4bc3f8010089f9be7104c17498010000b00e5cbbe5bbc6f2bcc0c55add066febfedebd09ebd6f604c1604af705d1f8761e87e2088a23892258991e0a831611851640300376,
0xceeedbbb19b8709d5dc7cb982c2f69bc268bbc090100002c0100d88d7fc2010010003235c040100003f9602a6701000b8709886e260b0b8800400c008b33cbb318ceeedbbb198ac0e042abe5aad99c08,
0xf0900c00007300200000775010000070a00c0002c01ab35c9f392aaf789f79c010036218cd7f98983b6f08c2a63ddb8c158a3da4110589f3309421053c8450d70094c464360994d00400cf2ecc6011,
0xa4c07b04070000c02a2b0280003c0cc640f0000e046ee0380003aed044000333b03000024030441000009c600f00009bb00e00009cf00c000098b00a0000400c0b620090000801358020000126801000,
0x480002403041f403c125e9b617908c13055f602c182fc1d25c200f00003040090100102c0c0ace13a57d80910241e2714991fdc60480001003024883c9b75e46a03c000040803c11030090400400d6b,
0xd500f0000402c0c040010461c2861b789252642f7196c33846560140000b0300302602240f4715791c877161cf6b10704c000040b030043867ae5ce99eee580b7724327717951c87f50dcf718a026ddb,
0x44406000100100b02403018080440e01e5cbbe5bbc553bca10d6e0f299daa7c1aa82a103ea247d2e01790487913b9400140002c10010b9c0a1500a164db0103d56b76ffb7b000496ab82df051e104f55,
0x40000b5b0080001804b340400002020a60080000ace0180002c030100976a2806a270188826802008000300b010024c12e2f40d71471008000040b030b9009c52f47f4f1c626c0200003010096dddb,
0x100a8200400006830040000c0a030bc008000041100953004000040500c00006ca0040000403b2c0100004006cc
]

set_option maxRecDepth 2000000 in
private theorem checked164 : checkColumn 8 59186376 164 10 10 1023 63 916 55 leftAuts rightAuts specs 0x20800e00000010020800d00000210000000600000000001010d00000000020040c00004000000000900000000000000900000008420000d000000000084c1c7010106101e9000930106101e9000000000000189df1509060e1fb000511b06030e8000000000000009df131906247ff000020f06201eb0000000000009c0cf000008000189cf1001020a1eb000010502001e9000150f46021e9000170122003e9000090b470002800000000d07c98410000000d06400040008046d035081e000000010b808000014000000000000000000008000007f04820d02c089d0000000102000490048002d034082400000000000000077000000010081000000005014084900c830116bca8800c8781576cafa00a0201a010611ffd8347f83a9fa00f9305e8ba8fa00a06019050c01ffe835555189d800e00010010191bf 0x2b800000000000006288000000000000000280000000a000000000000018aa0000000000000000ac8e452a880000000a0064562a80000000a000000000000000000000000000000000a006456aa8000000000064562a8000018aa0000000000000000a0000000000000000ac964522880000000a0064562a80000000a000000028000002aa0000000000000000a0064562a80000000a0000062a80000000a0000062a8000018aa000000028000000000064562a800000000006c562880000000a000000000000018aa0000000280000000a0364562880000000a0364562a8000018aa000000000000018aa00000000000000000cb6456aa8000000000064562a80000000a0000000000000000a0000000000000000a000006288000000000364562880000000a000000028000018aa0000000000000000a0064562880000000a000006aa80000000a000000000000018aa000000000000000000064562a8000000000364522a800000000000000000000000000000000040000000a000006aa8000000000000062a80000000a000000000000018aa037792448000000000064562a8000000000000000000000000a00000000000001aa200000000000000000dde4522a800000000036452a880000000a0000000000000000a000000000000000000064562a8000000000064562880000000a000000000000018aa0000000000000000a000000028000000000000000280000000a000000000000018aa c164 = true := by decide +kernel

theorem glue164 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (164 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 164 10 10 1023 63 916 55 leftAuts rightAuts specs 0x20800e00000010020800d00000210000000600000000001010d00000000020040c00004000000000900000000000000900000008420000d000000000084c1c7010106101e9000930106101e9000000000000189df1509060e1fb000511b06030e8000000000000009df131906247ff000020f06201eb0000000000009c0cf000008000189cf1001020a1eb000010502001e9000150f46021e9000170122003e9000090b470002800000000d07c98410000000d06400040008046d035081e000000010b808000014000000000000000000008000007f04820d02c089d0000000102000490048002d034082400000000000000077000000010081000000005014084900c830116bca8800c8781576cafa00a0201a010611ffd8347f83a9fa00f9305e8ba8fa00a06019050c01ffe835555189d800e00010010191bf 0x2b800000000000006288000000000000000280000000a000000000000018aa0000000000000000ac8e452a880000000a0064562a80000000a000000000000000000000000000000000a006456aa8000000000064562a8000018aa0000000000000000a0000000000000000ac964522880000000a0064562a80000000a000000028000002aa0000000000000000a0064562a80000000a0000062a80000000a0000062a8000018aa000000028000000000064562a800000000006c562880000000a000000000000018aa0000000280000000a0364562880000000a0364562a8000018aa000000000000018aa00000000000000000cb6456aa8000000000064562a80000000a0000000000000000a0000000000000000a000006288000000000364562880000000a000000028000018aa0000000000000000a0064562880000000a000006aa80000000a000000000000018aa000000000000000000064562a8000000000364522a800000000000000000000000000000000040000000a000006aa8000000000000062a80000000a000000000000018aa037792448000000000064562a8000000000000000000000000a00000000000001aa200000000000000000dde4522a800000000036452a880000000a0000000000000000a000000000000000000064562a8000000000064562880000000a000000000000018aa0000000000000000a000000028000000000000000280000000a000000000000018aa c164 autL_ok autG_ok specs_ok checked164 r hm hw


private def c168 : List Nat := [
0x9894050000979e97a40097a0b82c0098986618009792e4b800989886200097a1e8780097a4d93400979f37cc0097a2c8b000989e2788009899b66c0097a4791c0097a288a00098262511440026083a0e,
0x7c8008325283c0097a0380c0083a628361283400836628460e0020d9860c8420d0020d9825e83e0d0020d97a0e83400832618360d002618320c0025e8621800262601800025e8721c002626619800260,
0x60d830025e81e07002626058100261058160025e8392d4b4008325c92800831f67d8008324a8ac0097a5d84800982625094200262839a168400830010040083256844008322b840008320882000831f2,
0x2628399c670008324691800979fd7f400832298a400831f87e00098a0e771dc0020e6e1b80026261d8700261054150025e892240020c886210025e86a1a0025f044110025e7adeb0025e96e5200262,
0x832198640098e0e6f5bd0025e88a220020c896250025e839314c400832338cc00982625194600263839b46d00098a63839e378c00831e4790008324e9380098a63839e178400830040100083261284a1,
0x6298a0020c82a0a00260989415040097a348d00083206818008323784c0098e0e6f9be002609893f4fc0098a0e836138340097a0e4c93200263839b76dc00979ef7bc0098a63839df77c00831f47d000,
0x92c008324491000831e87a0008321f87c0098e0e6e5b90020c7b1ec0025e7ddf700260989455140097a0e4cd33002609894751c0097a519240097a398e400831fa7e800979e779c0097a498dc0098a63,
0x141693f09d97000832615d10828e5b00089229a168400832615e91028a560020e98e627d8aa7dddd2a8008326198c6619186892235e4182817a43c6761d122ce510025e8c2300020c9849f27c0097a4b,
0x6d64e4380097a0e98db47d5f4971866ec380e5a12fc009866383a5e8305313c545d25b2a8a393dff43a4e7f9b520c932512e2fd357f1fd41a2e8b5a62b51848409024008360c986142749d0020c9865b,
0x97a0c276635a62a90229904092fc9423c80439868903888d875513596c7469179138526e0bf002612741805d535d42b3e5a46900097a0e98e0c9864f2ae4e959b51c97943ca04d40097a0e98e5c1464f,
0x830ec8a1dd89d930026097e0e9866398a5e2760c8ca3c922318f637515a08fe3e64d870dc3c66e453b24457c13059570b2106122c1c56f5b5850922e0a9518b4240006f1ac76355460dc3c1359364c00,
0x28c025c4fc070515dc360025e8320e98c368ca48092318dc8f5159b0dd87518d50900098e6197a0c61a240e22361c781ac7664d7806013288165b91044e2c28cb28417176a2e0da2d558360020e98e62,
0xdd87518d51c40097a0e98db47d5f40d9866ec380e5a10d8008326097e0e97a6198e628ca3c922318f6375163f8f83661c370f19b914ec2224457c1355c2c841848b0715bdbd3c036002618305d1bd08,
0x2618325e98e0e0d89423cef1c586890380e62361c2364db66e1fb7e8b21c9105e0a208c008325e83a62276351aa365fd9d054230d029544230020c9857e43ca02c80097a0c83a638ca488c6375159b,
0x8320e679830dd9f254896d47b1c5ff7f92d4b8c52fc0083122464021c4008310142c030d80097a0c83a628ca488c637678240020e98a63979de601f9881f887c2308c00978bf8260808c230002408c23,
0x98a638319e60dfb0ddfa67c912709a225b81ec712a90100c044a8030025e8326383a622fc380e59f315a1255b53547b7f8717fcbf0026383a5e6d888354b84d132314c50020e4b52e314d50026298e5e,
0x225be67c571b0380dc4d60e529699c0b03b64191138355a81905c1556c350006e160692fc032a8009860c97a6383a6200e240e03988d9f2449c6e1dd6d87b89dfb684718a1fa2a96e4049e00c0097a0e,
0x641911384a6fdae8ba2d1280098e0e98a5e8309d60c3767c9127089210031706d6dc972fdfe7fc7173a4127e4059cc60020e9792d4bcc62fc0098c036e05725db700c0083a6298e0c27661789b46ec8a,
0xb2296aa2a8b5bf8b8100026383a6297a0c2749c26889210106d59d2fc5c0a84c7f9a87fe4173a4027d672b40097a0c25c7b670710b03b2b5ff7f92d309313101012a55951387f0c07f5cf0400097a0c,
0x97a0c06013058c055a2e8b4c20009d97a6154e098214586a1976d5f05c225d422000163d972300008325e274851ec9b6a1b18a4818a9aa5aa2d0562e59c810020e98e0c979b5214971ec9b0419c6a081,
0x6742a204100009d8325e206419016a59c152040097a0c6a0c00843b67096228712fdff7f881000972059c0b022000102299c0b03b205e30a821309b16a07c040002766154c221396a064215802100261,
0xab2b127258006c5a80a0810020e98e6297a0c6d803684841706d71db7624971d0bf7f9ff4887100808904fd900030026397a0c83a626798831a351a2528da5a2b59f0f04d04010002628381017022,
0x5a815285513f4f52add20a0002042b258571c47e0ac0098e621f4982043a0adb00a0961c47e15cac2b4d11b546624d20a00098e620d04c68d8b21857718570018a2b0d2345462b40098a6050d44388ac,
0x14c10000aa0d40300c0097a0c98a0e040380e59f2449c268038d4688d99c0a0030025e8326283a630a1a125db52fd9d1706d7f8340a58d7fe401c6410a00083a6297a0c27428674340a42b9062b9024b,
0x21d10280083a63989dd04010000102dc100026283a6397a0c679837ec377e99f25489210d56d5fe2dc971edff04250242494040b0292148c050280083a628325e275312eda209da687a2d8762e59dc8,
0x2ec108a62a5a9cc284022950947c0c040008325e275a66a61e8b4b98762e4e93759dc82f810000351b8581a40a028008325e98e0e9880a0e03967cc525489210d56d5fe25c7b7fde11b010241c074053,
0x16069042240e03988d9f2449c269b8775b625c7b89dfb685b7206287e92d1b0b95b9fe2dd3a4ec9e7fcc840dd1020080020e98a639789d8319e60c3767c912709a224846e12d25c7b7f8b76ddff4c46c,
0x25e8309d204b94de0579604791170149f3ed3c044110026383a622760c9799e62183040270dc5c67c912709a224847212d7f8b77fdce7989f79d674e6402fa414dda82e4100026283a639865e8306e,
0x6aa2d8b9ce6fde62f5e74d8220020e9899f4cc3c134ba0892d6748a0a99c0b03b084c26c5a81f0210009d98e0c97a0e988100e03967c912709a6d9a12112d7fa027fe03046411f6406e05c7396727c10,
0x50c12371444b0bc088009825e5192b36c220020e98a6367988084210009d8325e0849c268892112d7f9ff08a418ae4092d6a3f4a10840083a62088976742a131a80880097a0c6702c0ecbb1293195654,
0x8821f00c030020c00dea7ac0a0200300008040080025e8326383a62042351a2528da5a084380e59f6709c268224c9a1210974b59d6d5fe808340a45c1b5ff80d8d0464090410002629825e2e12d088d1,
0x16069608080d029549d5540530701b27d775d8a316d040200097a6283a638319e60dfb2248a89dfa67e281003f688081b1bc6dc769403692408002618325e645d9870300641586d595b62d8b8080025e,
0x5bdbd3cc0a00263831b86dc6c6461c86d6e5bcf30280097a0c2766298e0e021816ec892299f6f84d12c6d6082a549d582640822414fda8364da5154d524460d0ca69992846570200098e622760c9846e,
0x8e952572290662a5a8110013f514d90440098e622760c9846e160696080a0d029549d5540530701b27d775d8a316d040400098e5e83a6283261679837ec8922a277e99f8a03f02a50925010d89e1d96e,
0x415071f8b62d02202d1c4580102c0046d2900422002639881b1706d76184058157657511cee6c1603e021002639889d6082a549500701b5d81b0020e98a639825f9865e2759e2259f1004d60c680463b,
0x171d80549f5a9754162a900b68a641549a82908b088210026383a6202c892299f1004d12c33774870846c16dbc6487402c008326283a636da502447921e4967c401344b0cc211b05b611927607427dbc,
0x5d62a900f98a641548810701a0bc4c56015002639898206c3406c0098e0e98a0c9844611582675af1702f08a1e875723e4fa5795805022002616b9d8394e657958050220020e98a0c9789d67c4b0cc1b,
0x8915388c130816e550e7101dd0280098c08041810440b020008325e02e351a2528da5a0849c2681b1706d0540b000151344b6bc150026383a620899c6241576034674ac344d2518150020c9789d0556a,
0x26398982504d404400275536a0e90400083a61832639899e2248a3a19f1004d12d8358868948d1060e996942585b167047384496594b531823580b0020c9849d83a639886e1606934d82029401302a,
0x66d9a374e05100a0013f514ce0200097a0e08e1284e4a8e42400d987d5f4020030009d8325e9866397e60022078193f8ee3a0298102c111302a0d1530401305a418ad4e9024b8418c8b05b594fd28408,
0x29a2928a2a3f80b0013f518d002c0083261946565e8b42890d0280097a638309d9863218e488c5878dc088621702c4d12c0a549d654c50060206557c194080020e989a037d4051cce02c0083a621002a,
0x5b9558b2100400098578580550516e0400097a6283a63276515495c8a4298a99a20c93251ac6f9e10286b6f16c3dc0a0020e98e62831dd616501de490280a002632760c9865e61c6702e1885e565497a,
0x158147e9662c826028002760c97950044e4901a590411002629849d83a6313c110a59a20c933c1ac6715e06414574476505a599703dc756f0150009d5418e390cf6b1a55354935c110026164c1004c16,
0x9597a288205522929a2a3f80b0000b110330280a0009d98a0e029992519a0a552540e46b1a51f00a0020c98a0e98e5e9849d1004b02a098213f040619486296815046290a62a66893250f06edbe579fb,
0xe598ce588d1987e6477e2460218689223028030026298e5e8309d02a078193f862179440b0cc1011829785d6248de90241695a73603f5214a610c90280083a62669413801000263832612765e61c67,
0x5e535060172825b5e90f16475182535c20f8989e71a254008268ca90440000e0e988430f99d040000200a9790e9709493db49380b0000a8840a0000884c08000038880a0000397a380200083a5e98e0c,
0x98a63838150e039685bb2508f200106d98b8d44e166367159c230150000398e0c77d882283e0b9839484e96810670940edbe640590540083a639880a0225e832616d09423c806d452041888903988d8b,
0x105104699117c9b165c9030009780a8326100c0898e0e8ca4814450972318dd7428d0a2c40c4105d6e98a2203766c0b0025e7e5f802409000080280902c11024000200a978117d5f496c150440097a0c,
0x110e03968411002630200a00e612740c0198813c7860d740f437064146854f0b0110000398e0c0f8b060c4e13c6a45115018060000a98e0c00c0896c781d1880f82e60e5213a5a43c106700700485,
0x24ceb6f45e1dc725a1814489f2d90502c0000c0983a6298c5160843605a013c9423db802c002740a0220c97a208be1f8c1698aa408a641024090026383808978096cdf57d00b6e5fb2248a7e9ba04409,
0xb98214811892235e4a043e5383dbb2508f04011002638300377d8322a529681067094105be16475644110025e8320e9880a2740998c088ca48972318dc0b3f0027b801421ef1c06f5b0ea081c37816b,
0x331790601f5e8d64f53e048120025e0200a0240383a6298ddf7ec89228e87ea56050726084210da2620941d9bd0540002808832615e50f280140009d00c099880a832610225e83a635a65b14d8110c3e,
0x6edfb229fa6f8141cc1c0009423c10040000209d028771e16b5b02006c0000c0997a0c2760e98a638aa290483210843605401504f32d4885a15544eb6889423db80680098e62026610200a2758250452,
0x141825d0b128d0a04400979f97e00b02c0002c1102c0000e6298c090289d0220c046078181589223068fc009ee421ef071811e01b5b1823a832108296f48324da60440000c0998a0e98e5e10d8206c10,
0x421ef1bdc25b0ea068009880800e6198c098309d97a2a900511422990582420321084328d815004f32d4885a15545733ae5769a11068008320e8a0e789d9b054002740998e620200a00e0c9856997051,
0x3a99b5b03e2b981494762896b044000220e98dba4ccc7070009880398e610260c2765e8aa40144508a64160832108432c5815010a13ccb28d4885a15545733ae5769a1106c00830082740a068fc009ee,
0x98e620200a00e0c9845414d825d0b128d0a05400830030200a0266398a5b030538918188c4395814608720300097a0e00c0998e0c9849d0200a8ca488c6370460781815069ea7ad327b5ec06c1c2208d,
0x1504f14c7695db84297a39ca305973048000200a0266398803958141d8726058210c0c0009d028088325e5a64090406018009860c0280898a630240303015604432c00660a2414a235e5142800600009,
0x6081b1c8735ade1288e92bdd3018000200a832615e5142801b0009d0200a832615ad0b2881a0009d028081d8785ace9705cb1e815000030265e98c0802a0c9862a900128a6410c84210cb16998184485,
0x83a6300c0b025bc785b72404169c0c0000b8325802c0001a5e9640b0000998e5e771f57d0060180002c060180000e618300a0209d98a630260e978116e5fb2248a7e9ba01a073a206030120558110cb0,
0x97a6398a0c2740802a616f1e16dc90244ed108410b5a06ac3e90d859087775d6b04c1b0020c97a2a90229904110540097a0c83a3594a369699b048008380b0240398e62030932499a69c420f58404400,
0x5e599148430f98506c009780602c0983a6200e638309d0200a8c863920648c637048155b01b6684210de16119962c921fc3d89c8f6ae286e21c8405e1de1b8b16b5b4160580024c9406dbe06c0083803,
0x83261021df8922306c1c6ec9423c800419a6d832108616958b5e41420856281c64487503d1106c0002c098380398e621504f6d88f664430f9850700001a610200a02c098380398e6219c625e9b60608f,
0x1a0c98c030546605223891836203e0540001a0c984080284f14c151981443ca05ed7c0941c0000a8300898c0600c0b0246718a564422301e2443d831983d69c92239b701c008380302c0998e6202806,
0x189d02a610220e98e0c19c625adb62888f940fe6ee4900878430150020c97a2a902299040701c00274090180a022618325e06dfb7e807070158d4618d81443e0b88ca082a245f142078cd325d401c00,
0x2a0c9840604461948145e65a80418282005e9124c0772cc0f30de9629e04d1e82d49c251260440002c098380398e62276610280801a0c6d88f664430f9851dd6b95818289793f8667b8a67bc1104400,
0x578110009d02808832615ad10288100020c77e2488c1503c0f000089860c0180a97a6298c038380902c116ec9423c800419a6d8428d46162e36051791599c28092449c603c754440f0025e83a6298c08,
0xc842695842183d69c0f0025e7e5f80580701c0001c0f01c0098c0398a0e0240b8300a2740801a5e03dfb7e81019c655b014078f209623782240459a6f4431dd8803c0002e0e98803024943cd9910c4d,
0x988030243210843611990f49a3e4110781d5681100261590173d1636c848044008325e98c0302c0983a6201c0801a2a90051142299040c03d9a614980f43e69d992649b729cb1940f002639880302c09,
0x7a9eb4c92d304020020e98e6200e5e832610200a275a00f82e615dd6105e940903b441925ab90df1909f075cff04df227d6b7cd681ddc938c1300008830072449c1f5b773498008014a0020026302e0e,
0x97a6300811832610200a7ce11215f295db89424942d06288a35f412000117e8110000f979fb044000080801db903c0097a630209d0280983a628300702c068c863920648c5ba8dc1203d6c0459a04c02,
0x26298e0e00c1100a618300a02012892239597a2890b2b9f6775f70480000a6300c0b0260e98a0c978070226103d830f43e89d996222815053049a50ca1e8b59a8762e26d7372c193c4f8590120000f,
0x8d46113e366700d2a0af481180380145001000020440f832610200a0510f3c8a05f00d0020e98e620180397a0c04402049c8031dd1546514c750f9c465df1891f088d0140c140340c0000619c6204813,
0xc98e0e020076e80d00006008110040383a639886718810068ae7d9dd7dc0c0020c97a2a9022990401004000081100e5e01a0c03c0902e6283a630200704dba25484694320c62d669a78b8972400c,
0x10440205406040141941000003004110080602808056610380d98a0e0240b98d830f43e664f9590175e4650401a2b80e0000e03c0d3c8150000d03c8404c000340f254120000c0289d020015b00e,
0x1405000130240d03e0e98e62030010480b01c0304006008110c84210c292c5ad6b1a5244441eddd63d242b856011010040001e5e7fc0700007831fe01c000500b01d2d01c00051eb050000420c7a814,
0x101861024000060c8d4050000e004010026183011008150181000e6298e0e0340902c0f0059a25c0566491775b789cae15a285b901278010001000e0e98e620341301c0b8303e2c1dd2409147923,
0x29c0200002010040000293406000060301100809408020000801855018000340a020020557a0200003261830a003000032610600d000018325a004000240a0200205579030000165e8d8050000194801,
0x40041000ca8004000180104c02015aa004000100b04c1201d1d0100001a0c930060000204003
]

set_option maxRecDepth 2000000 in
private theorem checked168 : checkColumn 8 59186376 168 10 10 1023 63 379 47 leftAuts rightAuts specs 0xff000101040820c000000000000004000000000000000000000000000000000802000c8800c0000000000000000000000000000000014008a319c8fff54200e214ddbffd4200230898fffbf1f0e2d1fe000a33d27071bb000102810000881ff000000004800000000000000800000000000000000006008010981df00000000000005000000000000001e9b9e101bc000bffd1e370e00000000000004000000000000000000b560bccf78a000040001e0f408040002002c4b6001c8000000000000000000000000000000000000000000000008002e884080c800000800760000000000000000000002000fe0d618418000000400000007f000000000000000f4ff7fcfcedc00feff7ff7effe00f7ff7fcfbf9c00802c79038801fc000800000000000000000000001000000000040000002060010c81df 0x1f8000000000000000280000000a0000000280000000a000000028000000000000000000000000a0000000000000000a000000028000000000000000280000000a0000000000000000a0000000280000000a000000000000000000000000280000000a000000000000002a2000000aa80000000a00000002800000000000000000000000000000000000000000a000000000000000000000000280000000a0000000280000000a000000000000000000000000000000000a00000000000000000000000028000000000000000000000000a000000028000000000000000280000000a000000028000000000000000000000000a000000028000000000000000000000000a0000000000000000000019548c0000000a00000002800000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000002800000000000000000000000000000000000000000a000000000000000000000000280000000a000000000000000000000000000000000a0000000280000000a0000000280000000a0000000280000000a0000000000000000a0000000280000000a0000000000000000a0000000000000000a c168 = true := by decide +kernel

theorem glue168 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (168 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 168 10 10 1023 63 379 47 leftAuts rightAuts specs 0xff000101040820c000000000000004000000000000000000000000000000000802000c8800c0000000000000000000000000000000014008a319c8fff54200e214ddbffd4200230898fffbf1f0e2d1fe000a33d27071bb000102810000881ff000000004800000000000000800000000000000000006008010981df00000000000005000000000000001e9b9e101bc000bffd1e370e00000000000004000000000000000000b560bccf78a000040001e0f408040002002c4b6001c8000000000000000000000000000000000000000000000008002e884080c800000800760000000000000000000002000fe0d618418000000400000007f000000000000000f4ff7fcfcedc00feff7ff7effe00f7ff7fcfbf9c00802c79038801fc000800000000000000000000001000000000040000002060010c81df 0x1f8000000000000000280000000a0000000280000000a000000028000000000000000000000000a0000000000000000a000000028000000000000000280000000a0000000000000000a0000000280000000a000000000000000000000000280000000a000000000000002a2000000aa80000000a00000002800000000000000000000000000000000000000000a000000000000000000000000280000000a0000000280000000a000000000000000000000000000000000a00000000000000000000000028000000000000000000000000a000000028000000000000000280000000a000000028000000000000000000000000a000000028000000000000000000000000a0000000000000000000019548c0000000a00000002800000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000002800000000000000000000000000000000000000000a000000000000000000000000280000000a000000000000000000000000000000000a0000000280000000a0000000280000000a0000000280000000a0000000000000000a0000000280000000a0000000000000000a0000000000000000a c168 autL_ok autG_ok specs_ok checked168 r hm hw


private def c200 : List Nat := [
0x125a24448001254939270012562e45c001251dbbb700125414829001251f43e80012523646c0012549592b001256094120012560740e00125204c09001254949290012560540a00125221442001251d5bab00125611c23,
0x1251c5b8b001259fa3f4001251ceb9d001251d13a2001255e2bc500125619432001259f0be10012560dc1b001251bfb7f001255f23e4001251f8bf100125a4648c001255fdbfb001259d6bad0012507d0fa00125206c0d,
0x125a32c65001255cab9500125631c6300125229c5300125a0ec1d001259e33c6001259c338600125231462001255ec3d800125238470001255bbb77001255c638c00125494128001259dcbb9001259beb7d0012541502a,
0x125000801001251ebbd700125a28c510012561fc3f00125623c4700125a05c0b001269b2364001251ca394001255cf39e0012561dc3b0012562c45800125919232001269813020012697d2fa00125216c2d001255b7b6f,
0x125a00400001259d9bb3001251bb376001255fbbf7001255ccb99001255f93f2001259e5bcb00125414028001259bc378001255ea3d400125a2644c0012561542a0012695c2b8001259be37c00125208c11001259c738e,
0x1251b736e001259cdb9b0012523fc7f0012563b476001251efbdf00125244c8900125a03c0700125a1a43400125233c67001269823040012521b4360012564548a00125a3947200125a2ec5d00125a0bc17001251ddbbb,
0x1251b937200125625c4b001251d8bb100125a19c3300125a39c7300125223446001269b4368001255d1ba300126980b01001269b4b69001256344680012507c0f8001251d2ba5001251fb3f600125a15c2b0012521d43a,
0x57e0024b49745a8b4004978e91d00049791d2380049783d078004967dcfb80049504a0940049749692c0049590120000494792f240049692e8bd178009292607b8f70012561bc370012500300600125e1ac35001255dc3b8,
0x125a2cc590012522dc5b00126a4db036060024b39672c0024b39f73e0024ac548a80024c4208400024a40580a0024b4188300024bc148280024a43e87c0024bc498920024bb827040024bc198320024abca7940024d2bf,
0xe0024a44a8940024b38570a0024a4758ea0024d4919220024a0020040024b4778ee0024ac982584b0004968490900049a936dadb580093526db3b67001255bdb7b00125dcbb97001256034060012500480900125211422,
0x125e00c01001255c2384001255d93b20012500180300125214c29001259d23a400126d70ae10012524c0f61ec0024ba4e49c0024b3dd7ba0024b43c8780024c4608c00024c3b576a0024b3927240024a44f89e0024a007,
0x4628c4004978190300049784b094004947d8fb000497742e84004978610c0004946f4de8004967b2f6400497774ee80049a936bfd7f80093526d80300001251ff3fe001255e7bcf00125e08410001251fd3fa0012695eabd,
0x125e0fc1f00125002805001259e83d00012541582b001251dfbbf001255de3bc00126a4dafb5f60024b46e8dc0024dad75ae0024d48690c0024b3e67cc0024ba4f49e0024abe97d20024c3897120024d47c8f80024b497,
0x92b1422800092a0981300092affdff80092cf05e080092a0b0160009290560a80092b1c638800928e41c800092cf31e600092b0ba1700092edc5b8800936b817000092b2609692d00126960ac100125e41c83001255e03c0,
0x92906a0d00092a09c1380092cdc1b800092ee71ce00092f09a13000928f6ded80092d20640800936b716e00092ae45c880092ef59eb00093011823000934add5b80092d0720e000934af15e0009301082100092cef5de800,
0x126630c61001255d33a600126021843001259ba374001251cc398001259c0b8100125a17c2f00125a3546a00126a4dafc5f80024a4981f23e4004967a2f4400496734e680049775ceb8004978590b000499934b0160000,
0x93526db33660012664d2b656c0024bc994a694c004979329292500092cf1de380092f16a2d00092ae01c0000933242480009292607a8f5001265c538a001259f7bef001251e23c4001251c1b83001265d53aa00125df13e2,
0x5b0b600049671ae340049682704c0049770ee1c004957dafb4004977faff4004947a6f4c0049692e8b91700093326a4db6a6d40024abdc7b80024abe07c00024b40f81e0024cc9b5b2b64004998f71ec0049588710c00499,
0x12664d49b6cad94004978f11e00049401002000499760ec000498090120004949303d07a00092f20a4100093326d6dadb00125a1c43800125e37c6f00126a4dafd5fa0024bb937260024b3ea7d40024ab736e60024cc9b,
0x3552740009c15ca6a4e0009301002000092cf95f280092915e2b8009280100200092ce9dd380092b05a0b00092d1923200092d1122200092a0b41680092aeb1d600092b1b63680092f2652424800125a34c69001251f1be3,
0x5822c9ea00092ce91e9ba37a8e89eabd300126a4bc9b932ae5260b5300c056dae21c9280004979352664da4c2beda55d2c13002d56d2df6023924f8009362a0533045f836a4f00093326c5609c15cafd4e2970f02997cb04,
0x49e5fe5480092ce7e2a39e8ab2a00049949eafcb1ca7001260269281ea9a0938f4367298002674d01725280008c10133ca4001260940f536928c004984c29cc20ca200126e4cade49e5d65080013c2d94dbd500126a4caba,
0x6a466a58800936c06570f21e06c061098958a318518b9600024e0aa5552bc0049b6023c8781b0958a7a5700013029962cad000288503179580005909f5312ac004989372644308a4f09dcd08415c4988d04aa00126e4cade,
0x125e4dc994986016dae21c32d40049809a4a0270f531c9e4948f6322c7e5a0009332c95e87d114ada57a9a5a828a5780093326160b6a3429e159844178ad65980016a305554b200126d80cae1e06c04dcac5192b80034f,
0x70cb556a38417ae0e5d3e76f6f99bd3e43c4f8c7d29f55213e5c8005f6bf073cba0012664c49b9349b13f2da0dc11470ab615a54982a483405ed1dcb900126e4cade58636836ad79700024cac156a2da5b80015e2754d4b6,
0x182b565e0009372664c0720dcad8560ad2a4af5240860f09f96d0451c08e17c831476174d03033552ed6aad415d2ec0009a144b1d4f0c29760024cc979312e4432bd1582e45295e56c93dbf06e714df53738908f291c4091,
0x9760024cc989721349404e08410c7a98e4fc2195e8b914b2f550cbb16b2e40019163f2f40023b54a57e5d8009304a47b31f63e0024ccb99781c8374bb56c2b0a92bd4aa218172599720024c4994d89b843047948af4488b9,
0x12564c07d114ada5b0472543dc200564fe9847d12d2523d8dfcc50012614027608b3100049809a1393ca8908930c002985342aa6100093011e524c1000b15620ad9800004b8966252fc00499582adc56cbe0012e983898,
0x97930448ad45aa2f65d3e76f6f99bd3e43c4f8c7d2a953e13e5e00093126e4ca7e5b4114238421c29b96f8720dc1b15b4c81542b963ad312f324002d452e25c4e2c79900020d3ed836fbe63800932add608af96cacc274c6,
0xfa2155b3c37852a8950f708c10132056780989df9291ec645242496445f265caa00126259caa95e116550009372656c2e21bd32c0049809a138212792523da534ca00000c022127f00024b3c07eeefdfc3f700125e4c26e,
0x12602084100126247c8f001259fe3fc0012664d2b95720024a4318620024b3a07400024a3ce79c0024bc4e89c0024dc929240024ac982544a80049689b13400496784f0800496881100004980881100049692b2624cc97,
0x9160024c04508a0024c12b2560024b3f37e60024c3a97520024bb7e6fc0024bc9949a93400499936b7d6f80092d1562a80092f236468009332164280093526d82b0500125ded3da0012609492900125e1ec3d00126e3ec7d,
0x8060024d49b5fcbf8004998510a000497768ed0004981f43e8004979329452880092efc1f8000930ebdd780092efe5fc80093326d6d2da0012660240400125dbcb79001260939270012624248400125a4ba304600024b48b,
0x125de1bc300126e43c870012664dade5bc0024bc9949893000497805008004982504a00049777cef800499934aed5d80092ef9df38009332695d2ba00125de6bcd00125de93d200125e294520012664d2be57c0024c403,
0x5700024cc218420024c42784e0024bc994a4948004977d6fac004978bf17c00499936d91b200092f1e63c80092e8c919000936c098100092f11622800936be97d00092f1062080093326d712e200125e1cc3900125dc4388,
0x9303e07c00092efd5fa80093011c2380092f19a3300093326d6eadd00125e2f45e001265db3b600126d8230400125e4ca504a00024bbc87900024bc568ac0024bb756ea0024bb8f71e0024bbde7bc0024c47a8f40024cab8,
0x126527a4f0012655eabd00126570ae10012652724e001265b5b6b001265b3b670012655fabf00126525a4b00125e0440800125e4ca494920024bc6b8d60024cc9b6d0da000497750ea00049b602c0400499936da5b4800,
0x16a305a80a792f2c87cc980007acf30183e125c0030157e36e5b2fa92c00229ba18472a1d042473d09a4a800988ae82e84d16e2794cc940012656e2dc0012655bab70012655e2bc001265702e000126560ac10012656bad7,
0x9ad2f04099800160ad21762f1544b3000939b33c979af29e64af0004a0218f531ca7e5eca8000a7d500fa3427897db7a6f68c80022f464508a10009642d4608f93d67988849b000b055b955934000740db1a8bca4c800,
0x9fd3a84595c001808e81b63516c2e6315296570459a32940030196037c794d19581414f4d20002ee56cad0009e53a0559a200160ab798c274578f73ad340004ce5822dc4f29999e0005c09f5333380005e09e1753cccd,
0x5be5f26b8009a830563ad51301ce6aaa953e13e6b00008217d304d50008ca6a0441ec384d0aa7168cc08a10b3b9350002fb464dec7b04f6f4788ee0fa246aa56aad417b350000ab160bf5c08e1700c09bf8c33ccaac7ccd3,
0x322b61732f2193370000fa091365aa0a79b200180abf34827457ace6bc3dcf51d620d36c000db1b8b826d00069e9ec7b1af3bace0884d90002ec5d2a91f4788f29179b000021cd59aa0026b19153e1043005f4d335800250,
0x95ab243cce3001384af2524a2580afb6b6d261e71000580afc5dce1000ad9251529c00015b2482a537c0024d498580afb6b6d239a6f00057b34c304de9a60002085f4d3378002484925ecbe2e29ba001df955780da651176,
0x843e5c030296cdfc619e83cc79c104ed000b716c8da9d8000738e15b93ac002bb5745a6750005729345a981602b646dce9000b99758799d0001292c057e944b4ce7000a1d3704e9cc00137a8909d3940004408aa2272000,
0x77f1c12424a5b25f67a8009e617827a749e80013ea7c0913cc000cd1bcc36790004993a9710b557a1f66ead82ed3c40024c3005a5b4cf0000dad7097f4a2948c01696d33bc000af96c7a87bcee0002ac582fd554e0470847,
0x9ee0016ba48943284004ab96410a7e000412820104fb000b015f8b79f4000388735f13e4001ff3fc4267c0005b6b70c3cf70005fc6da525b26067b0009de3a8c0ae04a45fe778000fa2283b08556d3d1e1c747851cde0471,
0xd957989635aa32810001cc681b5ad9130299bda8e6f44a47b1bda020026aa9f09e14139500000bed828de9fe0005d8bc5513f8002321ec13cc8cfd622bee5d8c99fa001bd8de6f4da4ed9dc1763e891b639fa00126cf7,
0x93675a4c9d53dc5a8da5f7410002e15c039a818000fa2283b2b66f82b056d019eb404004f510d3d40024d9d740680800a02a053a84fa02000208fa25a10d1cd01606c16760d33445f52414ca04369791ad53ca304c501,
0xa1a000208600bea554609da180004b09b57742c004989641164c00013a2be842d4181428001280863d4c727597b424004b653611a8400060a27457cb69dc3dceb1ef01d41c000e61b8b66830001cc681b58bb544ab022d05,
0x12ad1cbd5a21444a62985362c68880056eae0490a4a1ead458b5008a90155165a22001813051b9440001af5f06acba240a1e00126a4c9d53a8000e119c3c8782fd82d0620c9ff7f1438002b60fd40e82504000a053a84f,
0x9c82e452aa053e1787d04835ece0edcb3211458004e59cc11a8a8002d051518d14000be95c0db18426d80c9b1862d4cb51414f4542204f4f926c002a151a1068a80092ed507c848557450000440b8a8a89800604bec6dd12,
0xc05601862d494a8c8001b43c8c35184a4440c43386d60084c1cba300006f8f230c948c436b0182628c000602b006d0df1e46184c0a64a46200611042c72c0300a3b945c0021100c724ee00201885006000a2a1bc36ce1,
0x5b6924550870deefe8ebc05669ec23520000be95c0db184c0570cb218e1098526d35947c002b31ee7bcf5116a3c0002f04e4db474002b556611a8e00059cd784e847080a528d8000c21353951a001464b42522d4621b5d19,
0x4a257cbdb69a46002621a098ada66280058eb544bd2200148685d1fa445168a23149255290800602b006dcec184b60638f1615488002faa3f36837d1f000da95bbc378548180ae128a62118a492a9484004ec1c83a8c4365,
0x8b2e1a2d388460e25c552a000d955d0e113a2bd6c2e29e54a4001582a2926940005d8b8d768c4a4e001b4adb15a5dd5b07d5c093cbccd4001351191914640005f8a79a8a80c8d26000306591eb1f34940006c1272f292000,
0x1ce68982cfea620015daba1774c00008610a9ee3a3c08e6efe38a484931c0be2d8a5e00049d2618226d63d2e000398698c75cf4b4002a714f499500fd1ec645985260001b049d22464306960002bc93e91d2b000e0e2c384,
0x4dc101305341302eda53693414cc0036b1a6689892a935b4d0002d558e1cc4c26e6d6100699a24c0c49549ada6600060d31a4ca827e871322bb98a0cea64001370464de2456a531a0abf85dcfe6d668a828001822f5b58e6,
0x13583753249d4c66b8679ac0028026e4de11c200914c0b5298b422dcbba99898176bf94a1a0a62001b5d34190b96998002bc93d291602fadae990009c540d2738a9aee2433b8870ce11c1d32a674026b06d9ac00299871,
0x62ac486bd3900093d292512f65f5b4b6b1774e000044090a869b8002f25dd27d360005452424a2ee5f56e5350001f43f2bda073529a0009a94cdb2cea2ee5e527cd40002ac5ad12a66002980ac16b4117dcd41b43996e4d4,
0xa86002634d01eefe0f51ef0335080017f300946a08005b6b88725400001f445499a7e001f9c3a92afca1dc277e30f21443d4612540024b4a05629f0005b4b7c7253d00036c6d2daa7800127a482a94ec002aa3d63e69d000,
0xb03e55a54b0001668ed4a00142c6130a1e23b18b546144c2161c0e81f042a400120682ea48006547d88ad480001602ca7b56614aa3800a86302a300018630569d450002bc4ed43a860005f8a75a3510005081ea758eb807,
0x5cc1ae908005b8b6c755510013be73a4b2f3540000b5168ad6a78000881202c275a9c002858c1a9747c2c1954f747c0050ba8ac28788eca9753000d4d3d60188fa0ba960008a916210832a68006555208454c0015124c497,
0x9aa02aa8005c2b827124b2ae94928987aa8002a7d491f01604a9f14d845a358428d49fa340928ceb8463b2a5ca40ea980000201e51d52000afa8f5490014a29f4e99d2002764f61d431d25bc42a2f1525521a3d52606c99,
0xabc0024d8580b29ed449969360003e07b5c03306f2eeaba00146a9f08357000094124b4ead8004f8b10c6be063ef85f155a000a9d50044ab20015c098176b1835d575029b421d5800013c2eaa5aae000210434ff55800042,
0xac60023c3c58eef123b24b49b1d4c0adcac4001ada6c2563e0940f5379584002c19a02bc4e8f5a8ea6268000492928c45140005168a2314a094cbf9805c0514004c35301602ca89ac0002ae0f63b67240155f00026c6130a,
0x34701a31c6280f022b3a8062d59850d61000cd8fd0072487c6b380022a458841e1acc001708c734c9b6358438d4a063406b8ceb96b28002563e0241f154c45850d10ac69b4d32e15b8490628d94307e800d640004a07a9bc,
0x4d81182404255cabc4a8bd150dad5c0d518ef91843e3142a9ab20008c265ab2c6012824925d564da698252dc51e5c8a4235ac8002b0996ac8a9eb2894124b5aab0a84e269830851094191b5adc4d497d4827f17a36602c64,
0x5ad5581b8a84da976ac9a60c2144250646d6b713528f4fea005e9651b25c8241a349497d8b37e8c8285bec63accdee313366f4004039e33f4492b480010e1d26d09412555a574c44d8182b400059b5862e45d8bd17eb235b,
0x346a3d8bb381363748836b3d279c6a8f101e0780420bac80015cbc816a2d1e3abe1121c2b156859b592b0c5c8bb17a2fd696b69b023048084ab95789517a2a1b5ab81aa31df23087c628553561001184cb5658c02504924b,
0xad2c5d9b8c61a2440f380200807cfa564000a9a6cd6c00159157847084abab586fad49bd37048100a995c19517cbfab20009b4da43e0be5715ac0006f4de9ba9b8800cc29d5c2c61375a8001e63d6442b480032ca98208fa,
0x8d4abd3f11612a2f6340926d719c63ae565440eb080032d5944a0925ad5585426dab2698308510c8dad6e26a4fea005e8d9346c5850d10acc3159b56700359c00083104af85a8c3183590440759b4b883e56c32cabc7c998,
0x1509b4d30610a21296e2a54d4a3a258c50c913226a7f89c3e896848346c952f93080a6fa0310a80e7ea04564000d997d3e71b6371f3301ac8ae6b0bc816a2d1cebc757ce7844870ac55a166d676b69b07c0468d6108f8aae,
0x1f44b4243254be4c2029be80c42a039fa810428000d41c86916e55118e69ab60804da10821bb8502edc4a06b58029183895290d792a0460805fc1d2364b0d181ed6d00092d26981ad8000ab9484a959c005651282496b556,
0xadab85b40ea1aa31c78b086162a2b68001a8390782dc1d431d8430b1482a16056d000b85700ea260000850db1b8c0c850006c8beeb6b68606250490ea1d26956b5566d6b7054a6d8963142884a899135352a551d1383227f,
0x5f744085000ac83916e1a64da10ddc28176e25035d6dacf5900026c08410d3f092adc21eb4551260bec7256e000b35adbba13c119dcbb876f5b86dd105c2da2b6d6c12b59e8e06b364a06b70006c8bec3fb5a12b5b6b7000,
0x50c120d1b545ee202b38005aebec722de12824aab26d0c21455286450ca00d18805f0bdc678e25e359c001a6ad89b4ab04349ca0654894ac8000850870e95a2a8afb1c84c04a092aad3113686121400166bba13cee485564,
0x74ec6a783a6122e952695c9522483c5564d49b428d6700093925956ae0001e9ba38c0f59d145f8bb1718d3a674a936b64f06d73c0000e8a24be07856f000b344f5646d6b70525671b43646e1965bcda6ac89412555936864,
0x5662f5b59acad93e4ab17e6895d0002de953448ab0e4ad8b72b9800749185e9ba38c15c5eb3a20dd17eb3c5d8b959c002d75705cd2424a2b95c800551896ea62644d751139d3cf0ae2002b25676d6b7225ba9899135d444e,
0x952252ab5754fea11a204511e5f9b4af81d4696bb0dcaee0017d9ab5f8a94525760001042425faea002b1572acf59c00567ae6250495564fc9b02392c1f21baa8c4b899136275740f12b87d12d38359c0035b5ac12140864,
0x8f5f4004c1aeaa12be000498b6cc057b00010ebad75000559261802b4da6bd00011e1b9422d708265931d790015dc3c4ae4d410422a65aee00166cc1aea2794257711e559b4a4c3015dc002dea24690782665d262abc000,
0x8362c61bbed83b5b9f641e7491861c43921492d26d6c7a6e8e305716d6b71eb3a210f12e2facd8991362ec4e8b95fec0092acb4487210a000b59a1965b00000960f93815fc0012b1f0121a202e68249c7a1b7afc00143284,
0x7c6659f235b5701185f2aeaca001530fa090789aa37a6fcdedbed530004297d5611b75a1e53fba94c05e4bfc168ff566d654d954c2139e8b89f9cec5d12517970a30ad8604aba52214000cb565ab2248542d6aca0021b3ee,
0x770959db83a4a95b80033c10e1d27d4c412818257565000b356b09c678000853f08393ae0dcc7a24bee883867d8f9eb43847cce0eb28b4166301b409412555936a6c34c6596e2a61b23e82f9a3678ac47b90a000b3450d53,
0x1594494fa6d0b00438d43482905bacd774ee6b724b49a5fe7b02f0fe8ddaf040aca000a8d6e0d760536a810875b8001a60c2144252dc51c5e4a4237b02002b707f7c8d79f18406928d4a456e0013b0750c734cc2136948,
0x4be4a2358f57711a9dbc684a919cbc83a63ebb12b4117c9049f1c134670521642b8550a6b31ea3da8340fd6e0010d9f70b186efb5f6438873596b2800aca9b02127e1253e9b40876b6119ad07f9ec92d21a442a20f525565,
0xaac1443a26a948001300f5b06ee84ebb957eee1dbd8410e544a456eadc00125a4d2fe0bd2a584000758ec01f028041035830010163206b80d18e31407811604d32dc5b238e08c12827050fc1f500b6080026d50210ec0800,
0x4963a8639a62a2b997426d81a38c9446b1eb1a89cd846925212b03a4a8edddc3b977560c0091c3ec3da082a481f0381d00024e3d2a931cb0719e345840000a416a2644a4e49c80056211c7b846080a4ac156e12824ac0ca4,
0xa94f25fe3fd074252c09a65b8b65f242e7c70be1822d2828c4bc97f4960e80051a4acd244383a07400035d82b02698252d952a2004eacc6920001d0f708c101a483a0015b9a4b49000d781d03a001546a82560002027b4ec,
0x1a8691588f73d47b40f81402081aa48006034f0740d40749b2358421eb1a93f0924ac21e523ca7f7529e4bfca92acdfeb9e8b83ddced838bb1a22f4674605fd291815b8bc47183a000ab9578f713960e52000349291e53fb,
0x1562aab2b86074e11f841c70731df656e074002b726c55c1087a8f74fcabcf51ed124270082c03a62a6b7000a92da04a092b03558d30514d4b703a0e0678bc466b03181540238f74fe7b07d56e000ac55805faa00029e0e8,
0x9d8c587634900042ac11a4602e12b738321400158a92081608005657d8fb5f7bf0602bea9e565001585c23832155954928f0a9594000f409472ce758102805c4a1eb58030ab28004d81093f2af1243096010a00042a16be5,
0x7deff5f8301a783a06a3494d810826a7e124b012b0c29ec1fdad2cc0802754a03a0013d925a302a317916d2173d171cec5d9ec000d2349692001a4894125606ab05d094a314a89d69200160256a34309a4d1b586200514ac,
0x55e3095c2c0102428003a48c2f4dd1c60ae2f59d10878bf1762e10a166b34500a23d63e559291082428005823d41502f801010a98e68a2184b315c08021400044870ac40e85950b16ae1ab28aa214fb1e53fba94fb5e4bfc,
0xa37468a0800b04691570471eeabe5209c1ea011a61063d47b5068149ec001a4bf083931df610a2140008508896a561299805c4b6c7090a00158a7590a0deb8a5a9802b094c85000602bea9e349001585c23832149b02127e,
0x7a75242fba38c15c5eb3a210f17e2ec5c3d40047b808560734510c259ac10600e66068c400301a783a06a17f9ecf29fdbc97f8ff518941111282a015830094ca08009d30b9f23e385f0c116941580958610870de2028a9a4,
0x78e0e81d000074af8590b512d4f9c310a85af94551417e1071c24c7706fb2c12310740011888896a561299805c4b6c70a3100158a75a310df2d57115830094d18800462ab823aaf4fc270612cc6d61feb6528462001d2461,
0x18ef9983be74ac0021b3ee1650ddf6bec8710e518b685814f04c0bb5f75b51880046257929160302dad188004969112195707a94918800130255b5ab85463543fb1f8cf1a165acf0e85040012a1ee6ec85000572f22253aa,
0x3a863b089d200118ca06d0b01a4d3c1d03504c0a67e107275b0762331d7dbda144fb0613d9586a45ec3d7940000528b916a2d0a0a567d9529f6d597def8df82fa7cf5a1f35587c9280002b0564a985ebe36d6ae1f20d5,
0x4fd12c960f9899134e044e380001361288d6108218f58d49f8850810fe8c4a0ce64ac8c4000890e1589361288d6108218f58d49f84910a941280004a01582b4554e16d0b00438d413029a74adc9d838c3faf159d19e344a0,
0x1775b6908001582945c8b5168adce00880eab045da311034853f47878b1dde24764975ee3a9c0000114960421f2d4c32256550a75f189e7c8f99f3cba5f54840012b1f07152b0009b4bf0755405c08c4005624621bc36d51,
0xad9450a8d710003a86e2d9adc0006a4ec9d35a0003685803507209814cb7274d650001093606faa312e2644daff13aac000a422ca9f349a922055c364a0c2ec6db03a42001b42c02fe58129549000addb50819d6b01a4898,
0xb091dd3f478b0c000750dc5f82edea2c16934fa5a9802b094ec2800899136bfc4eb080029e5405f83aab880057e8c45dd5800158aac27ea434840052115b5c690800ae2daa9f549102b62b70db6075c4005651035b981cec,
0x2563e023195ac6d9137080940001e444a78f280e01c00007025a9c000148444587b0d27e5a800ab02b55fbd45822069f52893f2d64f800ab161440ae297c38459349ab00016dd8515ab069f57b30056129d870011d625c76,
0x17aab14a0f431271995108b10000958f808d58d3758a0015ba76303b12000560b9a7d28170892b10000960421f29bd2b58500035674d580014f0740d46234f8000ea1d237170b111a94840024b49a5825a8009c89f94455c,
0x6d1526b29794a0da92916a940000560b9a7d2817088156ed90b92494945aa500001121c15dd301302985d88796b562c2d88b12202c52884de2489446b1eada2a4c6a21438da2af106e0e633a437d8134c74687dab29673ee,
0x1ed3914488133f2f9b20c11b2aac7d1af3b67740920a42e3548bb40120001a856533ea26b28001d43717e58b0001182429f32abf0750d518eb897399f0d49e2b28005774c04c0a61772d44386fab16165058910162944081,
0xae362d710c51c2241a4b0416c3557386aacb6313f08197cd906cd8d364a1c950f70c49e4948f66441a8004ce55a10ec680008e10943ccf0c96300019f50e4a87b8460a4671540624f24a47b322aca00052ad112159422045,
0x1a8481652f0974350004ff604208600a2a38e00005debe4658cf5f62400035f59012035b610d400244b9f8b60ea29b8d915151c648c7172362ac560d40e8001c06ca1a835000b101a8350009402203aaba1762e856a31,
0x9fe331774ff0001a95c37e6fb5c5400610c015554d7100021c402cf120380712ee8cf1a23546b4da1453556594032c67afbae20008b5662107704f37a5f4deeb280042c854044a00002605d9c01281ad2906a10e1d25686a,
0xa3b3ac78afa42cdec8b37a3c677002d65000bedf38d96f6f997737a7c919df1c68abf56635095a3b1ad8a5534da34eb28514d5474004ff9d63c50b41e22c4560e9e18360157d1e36f6deac600000c47c871dcb100017db05,
0x1c0389a4aee8362c60eacf83c27a504ff19f5c4000ac14a2e45a8b42af5c44958eaa8b8443d651302eec62c60d760430851094a3ab28006fc1fec437db19630002b86fc1fec437dacb5940053c1c8beec700010eb3ec609e,
0x15a2a8a8d0c12c522034638c501e0447eb1892ac79871da8d21642b8550a552d663652818a0d8ae200181b051c963c004118e4f92094717c71c119c13859052159f785559a14d8c000ae040571164259a4a923455c400090,
0xd71a961c6838000030851094a3ac80001dac506c4a022c8690e007ae2002b889814c2ece00940d7385b42c310e38d77c678d11aa35a6d0c21442528e380001b5ac01289fec0d560821802f8515009a843d7580b192b8be5,
0x14a2d45a2b8540a9567be313cf91f33e75f52e8e00001302985da8eb24001b5ac03582497c8e01c638a5030183d06e0ed91000b7d2817aaca00044870aca700e000038024a70b6858021c7189814c2ed77c67b209b6c0c6b,
0x3642c553d8c000a544b89612a52203463b1f188768e680f022c8d8c30e8d21642b8550a5bc2a5acc6c98a0d86ee7e5bb0083be61c002b812020077b6db22001f2951b1892ac60003801142126a4da1d03084a0c964ac88ac,
0x1c038d14b01730e7058b9b59ee644f1376063bd0c8090040101001f3a27ea1f46287f18e2046488297cda12b0e80013fa801f41202fd7580b190c38ba15aae0f2b7e6f43f1beb7bb182c84b349524688c3800b1d2e97db01,
0x12061c7143f000a02aa0611296061f0009febba33c688d51ad368610a26c9529870001d04c0a617764136d818d625035c6a9c2da161c6810e38e33aef0e8001b5ac012824ac0d560c2144250ff4d4de43a1872583e4d62f9,
0x6f6f997737a7c8345f1b16abe2562000087c21c402cf120278700e25f5475773e76f6345f337a62cf904abe3abf0f80043f1241fec45549fe21c628e11e2b3cc38d91c4be977c1b1a30760f1f943200a1f80087c21c402cf,
0xd71a8355545c221d6307fb113fc628e11e2b96338d13211a2acac21f8636b33333f2008350006d6ae1bf37d87c1142126d1fe191500fc3ca79004c3e0010fe1f43e0010f84907faa821d6789e8810f80051d1c2be9f38d9,
0xb383fcec0e82c86143e38c018e81cd22b0f80000120674d0e00587c000e31c700a700003051cd5c43a00079ef3925ba58f4e9a3dc7c8fb59444870380e79ce8741582945c8b516855ec743e1302eec826db031ac21094,
0x570b3c3fc688cebbd780e288200270b6858021e9e0e41c6260530bb5df19e342c36e21adb858187eb3a1f07f9d8650614400020208e1d087c000e99d8021100003051da63d8a19454aa38259940002a859b09380dbdb743f,
0xe09b2358420863d63527e1250f8560a51722d45a58eaa821e208981772d4aba522c14743fcff18b5c4711785dcd14c8044ab2a942643e000bbd8499031b566b88006c8b1835d816aa634262ef2f0d14222a551c12e8e800,
0x3f2008059e5028414ed3240008b05dcb5583594379604d81093f08156e928a8a2c000dac78d1d1029f8960421f2c91362163f21bdcf002016b05ce9c14322e85693c05a795160151deca116000571450a895249747400089,
0x1bc36d544fc1168ec1b4590760f22c000be9f38d96f6f99bd3e47c757eaca9f12a6bd8b51d0009b2358428d49f840d5488221e208006d0c060d8b283b079160880eab065f0bb1742b44f0816089f8788450843e535216,
0x13c6ae0ea9783c254fca8a1e88b00026c0843d53f08e102b4970095aa8bf184afa1da3be0d89e83a7020f00100485ec60001b2331775540003c476ca05dd0786641d5f506e208004589b22084296a9fab29571025812922c,
0x3a6005920006d0b0c71c685df19d16000894eaa3b44b7531de2644d7511e23cc4e74e1a8350000d50f96fd3d18a3851606a000c90560a51722d45a2b76fcdf51622c0008b0440755822eec606d4fc114238421f3475a9c1b,
0x24e3d0958f8368650001941703095604d31ea44c630b61035cca000b1e650d88bd558650005904db6049446b08410c7a8940d71a9160ac1734dd55aa11822f5ef8f6b1cb85924688cebbd728e219461d7d880ab461c001c6,
0x30e9b09446b08410c7ac6a4fc248ca0ac1734dd55aa16ae3045e8f60d7639923ba8d0ee633bb85deb95db9782d6d152a15e0d6001b422c1c838cbc86b5de94ac0c672c11a0ca4ec100b385e96255818826a432b80dd48b45,
0x79eedc4406f5769b0b00420869f8c38ac17257955a521822055b86b000da18098730e0015d15f49894cbd3b700092eb2994000aee984b51701beb2bce2c0f3d360424fc2055ba4a2a461c000890e0aee9809814c2ee5a887,
0x31ea547a1893eeee4000f80b08388b12430ec15840b818462548bb80003346820d0047dce716b3130d91ac378730e0c38006c93b279bc30a4f09e03bf4946112e837072915fdbfc7fa8c11694428800035adfa7a384ca3ce,
0x8250b9f24137c705217a0e860490c3bb8000ee2c7307170308c4b4952266da480085af960942e7c904df1c1485f0c1dc2718d63d635468594ee45c0c27746254aa9109aee00030819a63d4a8f43ee718843ba00163eb30cd,
0x4e51ac210f58d51a16534909a63d828b8184a44c4b0861635ca200052a3d0249c600c3d8842a5170308e6b49000250492f91ae512088806921142392c0843e535a712563e02c3b8170a48938f436e5100058eb1f59a16be5,
0x30e83892187000a954704987c000628e133ec045c3b833a388bc27168c9749446b0843d4b2c6a772bb8404f30aaa50938f4638ee80046731f1a152aca0a0d25dc8005debe467bb80014f0720e32f267977c6728851000144,
0x1eb1a9dc8b860238066aef30e001dcaef1c45e1773464ba200b2cf30ab0f94a1291ec49c7a1b37720023398f7731a02daca692ee4000441f01202c19d5de33066b018362e20eafb83d0b61f0554fb0461741285f04e18414,
0x594d24c7b056102e0611895234740026f08c161370809d8d91dc944358ee85c0c252356c7a189144c21650cd362d259500301a7428e800b1f0f8d8bba000580a924a772001e7d9079c511b4303128249dd1874e24a235842,
0x1c65e4cf2ef8cf475291602894f6358f58d51a16534909a63d828b8184a48c4b0861635ca20004ded34220f808c1202c2701013b1b23ba1382e0512925643d0c48f93587ee9e8001253917c8d7a3b1ac210f58d4a2234058,
0x30e000c3944288000a2368606250494e47751ac210f58d4a202d19d5df19cc7c68692b28a20004de1182c19d4dcbbddc2f910033066b645b2c05e1bb91da3621b0b87850dd8a3ba8713ce1cbc0486efcb124a7740029e0e4,
0xa3b4740051d60abec6651d00031478d1d31e3321f3077bef89f03e1a3a0018430b6ee2f5bb324a3a00195338004ee8002724e2169a480012824aadd45120674bc3464ba595a3000a7867ac70c117156d7d27233610821ab2,
0x4de1102305aab89c0ca8806c824000094125392a2890ab90f8ce84c4de130003cfb20f38c3b465c2d26358420863d63553da3a3045c2b209a6394a2fa31232eaf187000bbcce8e25dc2013e36432b4f4004678d0b29bcb78,
0x2e4d90260001121c15dd301302985dcb510e130260002882b05c987098242358420863d6353465c30f8bc2efa3a3045c2b209a6394a2fa31232eaf04c000674bc3452f0000b015e4a50f80053cb1c3045c2fa56466da3000,
0x8f71f23ec7e00470496a816b2688480009bf380be86b000af69906a00093925977098001e5bfa834e1c1d03a0000e9b3ada7a4e863abd17401a83584c074000262df32867de73b779e22043abb5132d42317a50e20124bb9,
0x30e0004786e992a0a6f94f2ef2e4bc0001f44b4e09440001a84a092aac9f9360452583e44836b1772d4b03a58f5381d347b0dd1f1b4c7d19b1f8010f43836481412d05a68111b5927a240000e60d61b9b4cde174e963d3a6,
0x6b26504800030eda4531601842f4732a3549274ae8645f6908b919847e61c002bda5688c0019414a2d54fafb33065000194344bf18253c328001549980af2e94f0a0328001b48e693aad97e49e7cf4f1f33047c82e5f1a9f,
0x3b0d6299140beccc37b9fcde96a1e524c4759f194000aee9806a2c0250494e0aac1b936187001129d5476896ea63bc4c89aea23c47989ce9c4806c1269f8228472581087ca6c0e7488a24ae2f088c3c2f930e2ec5d0ad,
0xdc200238424dcd18001870d824d3f04508e109360732f14895d2231762e85695f6aead9260411f4121bf1776facf8731945d6be4b5878682d40d114f5322817dbe72e4f9919be47c65e0002fc93cdedbd1e53b678807b3e,
0x47017418a3b4760016b972494920ae4790004a0210f54fc428492dea78b5c3fa8295ef2a54bc92f000048178120000bc19b68c1b049a8308ea0847aba4462e8af8946b293020977690d04a4978000aee9806a2c024a70283,
0xd824d4184750423d5d22317457c4a359498104bbb486825259f00011e1b9412d795ef28b9bc94908ec00366a443842623b5742ec5d0adb16d5d5b0fa6fcdf59f0c7328bacca00011e1b9412b69be270574c82ee298a7a99,
0x49e948ae47a000d18940421eaa2141891a952bde5557762581e4bb2952c643c2d1594574a1a5c4b60e41b22d47cfe5fbb460009b9378470a467048a835ef52a57bca1d25f9e4b054b896cbd03906c8f5a30006cc130cdb46,
0x15d62e4f30318e3a174af71d91f0002d74905ce3d8004dc9bc2392a1ee148ce091506bde57bca1d05f9e4ade4b896c3c03607b330948f609ec891f1700729641c8005774c0530bb96a2e23cbf67821b84058a68c2496f179,
0x8f8260530bb2c0b445c95d52a9712d85306c8fe3e0008f82e856b615a2aa64f1957eef0063bf977eba5168ec1e2bdd7d97e28e971171648f80023e0b912e5754aa5c4b614c1b03d47f1f0001271e86ccd98006c2b45ae8a5,
0x9392583707091e3e80050616257bca510f26548940f156d68c9e1aa31d73c7c00023c1ca3b0dc11d41caf7951ede48390016281c92808410c7aa885064284884d95ef29e4ca90f09dc948f609f1edfb3c13671f01c800,
0x11c2123b4dd1f8002ba76e2ec56ae2b171f00024e4969401c47a0011e836093072ae85d8ba15a2d84f58b8f84b0210f94aca743247d2be9323f094ab72764f2fca7c65582559a8a0e4000c7358ba64e8005bc944bcc7e,
0x2b69265c800972aec530bb96a2e23cbf67821b84058a68cd180008f8fca0c2c059794a2543bc91221002919c952bdc3c0e91d05f92e25b06d325818bb9732e4000aca8b51153cc90002e8568b65a2a415414f29213d19cb9,
0x68c001a34de0dc201361281ea429414e668c001ea47c1762b625231b0c2066f0008f11de3b47c68c20040ade9923903d36a5762e1a30005af2e46d8dc1582b581cb9000b7a548d41c8f257abca338a0a648005af1ed5b973,
0x172ad9532d10dc10c48a6fa7a0005d8ba15ac115b2a614a1b821ad14de246958009c066d3f0479cc1c83754556cb60568db1b8c0e8e800506a0823ce000023c402bb56cee66f0008f91285ad8693f27c0036679af325cb46,
0x8942d6c32bd102ad96c0ad1b637181cde00137a8ed3da57569361281ea429414e69bc0003687256cb624c8ac15a37181d5a00066d410460a467295d2b0001e83c86aa7a0017a8d31a94ae9eabd6062046e2d8a56000560a5,
0x2ba8fd2e25b07afdc002a77c6fdde03e47f2efdf322d7ce50d7e55a286000638f15d35940009814cb0aad0002f09f9360470dc8ed6bd72adc36c560ad6074ac000f03574758258b1594740009814c2ee71aa417b474004de,
0xb0165e4a889531ec488787ecf0437143080149538ac15ac65fbb051d43a5822f31a850c005656083a0782f67ee0004c55a5262718c8004dc4a0218f56329dc27bf728635463d65a4eba57d8cb286001f28aa2a4f91aebe3,
0x4182d069b04632000738ce63214a60aa71222d059abd5a81e0aeaec4b25c18c8004dc4a0210431eaa225e8914ef4883c2bd14a2e69f2a45e0b945e8c65f8bd86eb1900050c49871ac49b0bc1430014aeb106c11f1fa703ca,
0x12652cb032e03a579bf7000fd9828cd7ee1e2c2a887ec001762592e0fdc000e719cdb0632f61e0c0d821a014d569528789c8fd8002b66fc1b9beb195f6f9c6d8dc926dedf3305004de9f20bb174794f13e324c07407aa7,
0x6083a98c8001d06a97b53e0011f83c5855111f8002c25e653cbf2598fc000698d4608fd8003191582b4552bd1294896a09c12e575fb06e7ee1e2724c1510a90210a6538fe5828ea1d2c117b1aa63200073b041d03c17b3f9,
0xd61b047d229902723f0a6538fe69f3056083a98c8000d6b70358001842814e53e606c107547e001589e286c11ef12700580b2c658c8006322d44b2bd58e250610a07ed1f8372b615a2a96a15d7ee1e260a88084a729f303,
0xc652724b788f1664093124b715e97d2ae9498c8004fc11c960421f29b12b0730dd1f55b0631582aa9aa9c0d8272914c8000ec647bb2921246493196320018c8931241a98c8006329f8228470849b03986e56c2b0568aa,
0x6335456d86c1263a8748dc99092de23c54fc11c960421f29b12b0738fb4897b0633571f97d8ac1542714e31900088ebd8947894897b3c54fd558228478fd4757d8ac1542714e297a7c299824c80002d46158b15a2aa3f47e,
0x1589e288f7893802c05950ea2420052122fddb547e54e2d059abd7f21e0532d27ee000560aa57afe43c0a65a51f8000b512caf43c3f756ca40370b35a85745125959653dfb80015a2a96a15d144fdd2c86e29eb2dfb800,
0x16a2d1fb8804d8574940f52140e00056211f629690952ba100292907ee001414e62ba000560ad2a4af440cdf4925f16c0db1b8c0c358007ee9f8238424d81c8372b69be1ac5515211eb5124a872ba0e0190644b48e81f838,
0x5201644c283550204d92de5f94f0a78001582a8bf07a102b4a54ace29e5352b94f001381443ca122f26548785a4290a7a592fcbd8788f06085f8003660700e0005875b62b05ad8b5822edfb8000714f435ab61021b95e8a5,
0x2583e5fcd8b5f62905b9ab54aad42e57e7f20024e4125ad04c3c41495c8347d3f90005f9fca7e2fc000498925b92a6b61568fc000238424d81b91dc7b5b855ab63f90015884988f9c01602cab52fc002b13c50a4f10a7aa7,
0x5353204acc800049c7a1b736e001820c7acaba5832fb19732000093124b7a54d732fe2ad292c02b91f8000470849b03723bae55b855cc213b63d1d8008fc5faa8adbaf55ec360e91b92a63dbc4129045e2d565ec9f822847,
0xe72a65707881ad6d6b12b1f1272b79b79901b140d740c81728e53c12a2f44f28a6d62a2070d518e6b207b069f27e6080d100240d7da0b1b2fe40057e0b94f04f4c85342a04aa8a990001b48ea1d23727cd76a780005b89e,
0x15012552d590ab5e4001a4ade9c04a587000b783c2cd4be2787a18a6067e4750dc34b5dabc8001562a99e0785bcd78d25730001cebc86e7951ede4d3e000fe63ac4b8ed13226c7789d1e13f04508e4b0210f94765113657a,
0x3256305b89e53d61c002cdaf82782c3034ce3a46e18a5ecbdd7d8eb19eb91720001562aab9b3c5982444f58c1a8354c93046a2292c8800a4ebcc748d160b6300004508e4b0210f94ad4fa66573b0eb7abc87859ab592f89e,
0xb182dc4f29db1800166ad6af8278540580b35653385524e3d0c52a52523d8c931db0e002c39280863d5722e40012a6bc3c979564c0056f5c8a116f0780b01653baa7324c7ccb2f35f634572000b0eb784a2e40f133028850,
0x2583e52b1c24be4e87a18aafe7e89201a3e35e4005620d823ebc99208130532891794f2654c7b0f01bac61281ea42972000a7d646c98945c961c3c58c25010c7aa844ee1602c99263ea9d799961a2becc900099811028992,
0x9aa1e1351291ec6fabf8000e61ba9f27f5ae3dc7d1a31b285ebc8005c95e572000af2b72b65642ac1ba3dd790001b047d79af2002bc84708130532891795559e4ca98f61e03758caf20029f591b26252ab56fb181e2baa7f,
0x138a714b9a4148c12c38008f0f163bbc48ed5ee3ad79000b923ac4b7531da2644db08ea23bc4e74f1e18d3a674b5e526d6c6d6572c04a98f62443c06eaad605350515c800036579afe25048d936795e4005564fe3e896d75,
0x2583e4e1319000d981c038000c663d0381c2daa4fcde070001fb8380700018cd8609824c4906a6320017257a952252bcd56b0f12ec22804fe181720005b63a8748dc34abd9404c408a11c3c2d6b0ebf2bb0b7b0e000558aa,
0x3c235052304286000048020087149c8d4608262719c71396580047f709141d7c80707145d74818a4eb64131b758ead8ca8393eda8708ce9d6fdc3d5940dc2057624f1a8579b4595000add24152b2800049892a655264f800,
0x80392bd14f4d84a07a90a29e002c33f71001bac515d08e1013f14f7ee000a18930e358936178286002c3143af55e6a8adb9531ed3f06c1d43a46e0948221142392c1f2bda8eafb1582b60941382965906a1024c07407a07,
0x11e2353d2815f2660d62d929e00049892a64da16053696a50c004898a8ed5c648a7172322abb491d159d98380700001c3cd70b13dd85701642c5e63b1765654a183800050db54b929e50c003f70da1fc4095db14b7a54847,
0x5be2423bc4e70b13c594808f0e1228481707146414522869fa7004508e4b0210f94d851039cae29efde5ab4405cd04364e25021e0322f9358dac4c0a65482a97da8d3300e00015649857cbdb6996a000938f436cfdc0006e,
0x93edaa3e4de70b13dd80b813ee12283af576e0e28bae0f423a293ad636eb1d5cb57ecbd46cad810293db417f102000528b9594b44394b50009f94199b29e001e444a78e0e01c000070b756d47f8eb12c708e00991da2644d,
0x52d2764f28d00023c4008d576be44c0a6170ee546afb33061c0045476ae31c5c55769159d9bb21022040008129e1142392c0843e52b19430edaa3e4de102001c2c4f709141c1c51633148ca00067c61d3606c0e6650c3800,
0xd996ebcd8a8ed5c63cc717155da4567660e41c80051a93925caf8f40dc1c9784d81c53f4e02583e52b47d68a19046aba1762d84f29d072001a30392f09b0388734fd4ac2292c1f34c15d2560d82ec5d0ad16c2794ead3,
0x71af441c48d79f231e748a912b756d04c0700001c3658ea0e41c0000731fc708e0098ec440adf12050dc2c4f90053dc24509021142392c0843e5c1c51904a0a293f730f4c15d06c16c278afa4c2eed04a4b475161cebf039,
0x7cc8d5f23e3072000260931253ad6e0eaad860582a5216e55d6004c000a0e700472581087cbf70735eabcd515b75ed3606c1b839439b41afc5b0a43d5592c264e04c00023c4008d9d75b96b3059382dd5c039000f4a29bb6,
0x8991363bc4e8f00e41c80007224c49090a6c5fe99a4d49eb00ae039000b85b456c30255d290900002ac5509c59c2040014f9c011c960421f25101ca6c7ef5e839cae6880b9a086c9dea043c0645ad4724e0bd5f6ae1f3973,
0x5fabd579aa2b6ebdca98f69f8360ea1d23704a04508e4b0210f95ec1317dafc3562905bab554a172bf04c000f94a8c9c96cf916b2c97c61e0a42755e6104b82330980023fb848a1201c1c5190314a4104c8eb12c70c76,
0xe5cdc7e7f2e65cc04c8eb12e3b44c89b1de274784fc1142392c0843e51d9444d95e9ba8739532b83c35b5ac4ac7c49c36f63a6406c5035d03205da394f04a8bd13cdadba28a18e6b05421e60c099b99c16e4008e3839,
0x12050e25c4c89ac6a2709000024c4909049e5fc4800009850d3fd560821213286c9d6b70751a660a2dc4f29d2860004a24f2feda0abd7b686244b1ad6286002b15790d823d32841080125430940e624542b3c0b414d5384c,
0x13c520a786c5b9590a18004be49cc521eaca6ad539960ab5d8a78005f7440a4000ac55e42c86ca7c23ec65910f0a9d66a5f32c1544f127314bed0f565aec50c0047f709141d7994900e0e28bae903149d6c82636519d63ab,
0x8a11c960421f2958a194f2e05b16e567ad9590c09510dc928a18000d85b0b6000af52a44a5872e000047d3eb235e04a5772d8002b15790d823e9f5914d75e03c094af853c003ca7932a63d89428761c4006e4d75cc3c2cd,
0x28613026000100f26bd156794130a7adcad81300006c11e994208404ff4f84a591b2653c004a98f62504008000053d3fd5634761d7b06e100bdc762dc0d95d6c6078100002b15790d823c371929821e2c61281ea428a7800,
0x8fcb91ccb980991d625ba98ed13226d847511de273a78f0c69d33a50d93c126d6c6d6572c04a98f62443c06eaac9a936851070000360807935e9e52650821013fd3e128246c9b3c0d800254c7b1289febf8600dca0040000,
0x49f381bf06e714df5c4b8870ce11c1d244644a07a84d09c639f1cbd7c8a95f30bb7cf2e81c8000740e01c000070d9d5cabc8b6f22253aa79ae1627b9c7615c0590b178ef315f039749185e9ba38c0f59d145f8bb1704839b,
0x520a4df18bd7c8bf1f33e70980001c83a1582e45a8b456cda83e07b1ce88e7006ea2a686c509154eb516abe317af917e3e67ce130002bd0f8ada6f8ad2a4924be2d81b63718183a0002195e86a4462b0528b916a57847ab6,
0xd6901441631229443600008a11d5206b000ec5d904c70b13dd80b2329201c245075f205c1c5175d20a293ad506c6e4fbac7576503e24f2bc5fdb404c0001324fd3d0d60e95b0a516a2d03d86d6d4b48aed8a1ce25423840,
0x56c9405697c5b036c6e3030f0000362500645f11cb6a2501087a896480a0c8516409cb1d438660d80003388657a2b0528b916aad9bf07b6fb381c4b8870ce11c1a327c6f91f33e7974bec4c17c342b1c5ead40e76292383b,
0x2d8d0819250127484a79430d8000940f51204294116c0009b9378401222516a14f000da66d0bb97450c000955262f4b1b6b4a45f44a0002503d65404d09c639f1cbd7c8a95f30bb7cf2e84800008e10937080000af43e086,
0xb14100bf1281ea428bf000684534b728b130dae5d0c71b6b94bf0006c8ae06d89814c2ed70d582f0000560ad6d0b006a0db13029961ce929ab651c87b2503d54110a2e0000360781582945c8b5168ad83e07b0db62840240,
0xa9224db50f07f0428140274568a09d1920002b0528b962261c0007c10d2e4bf0005bd2a46dbc95aef283dce00d80023f84c49cf25c506c79a2c858994798f294197e098000bf2506d45f0bf0000ce218498712e05e03da82,
0x214a084707b5af5b95b8db1582b581a3b00019c430930e2b78b80e81a836cbc2fb30e1ec782c0504fe04c10a5864a0a6a3947600141ce00841ed1cad706436d282de10c8cc0017e5bd2a4360e81a836de4ad77941ed41187,
0xf81ed5ea239c02b05c8b51681ba8ace6342bb84884654eb516a99717b2e81c8009be648be192000ad92495232400244c5476ae324538b919155da48d8acecc2636679a2c9e619249d2bd19a3b0980011da500648e4940f5,
0x19c6483e07b0daaf4aeaee1002b0528b5168118202d212aa4d480bd32ebf11d80010c24c352330000e5c2c4f165201c2450902e0e28c828a4a0e7012c1f21ec333f74c615d330865bf6515b97c2a49241c800072b7c67192,
0x400eae42011016eb2429fe90d22243a560016515b97c2a49252580010c24c38d326d0b004c0a61765812924b0f6a0840046080a4c40d889fea40790f00ac845095920400087b1ca2c0001253b92ead9125800a7a8cd6f8e7,
0x8fe0e18c91e40a01302d43ab85b40d21ca1e8528b9426b4a5d81512a65eafa1d0008000880b3fd2213a8003fe84401a6d0003c06eae16d12e83d0a5130b49498bd4d8001f28ac2a4205f2368526f8c790f0292fe11a9ff,
0x707145d7482907149d69605be39c6724b0f81ec36a82100bb8950f708c1012b26c4da8750027504204405c8790c9f92795e6d03c94092021c091b59dc14c0e40021242607c6f4ba1302ece8a81000eae423ac90a9f800003,
0x5073822912c1f21edfba634cc15cb000057a2b0528b916aad9bf07b6fb38048389472e2018b86708e0d193e37c8f99f3cba5f6260d0ac717a1ad6a2400e658e5e2512c0001e73cf0728edc2c4f7602c858c80709141d7c81,
0x1eb18e354628d0c7233a6c000af4560a51722d55b37e0f6df50ea3b54c15133285080958000410be9991d800712e21c33847068c9f18557c8f99f3cba5f62ecd0aa532261e5d8c943a000b03cd70b13de63848a0f29c1c51,
0x6d037d4089e9fe39c670f24dafe13aa8d000b0d67095502001e18ac15a2a9e12bf4d821047ac0130298ae5905909284e3bf586f00394f34d8002be873122b3840cc129ab21428970a814151a6329d198938f44711949446b,
0x6be49c7a12b1f128d8d0004d8d916988458c2604bab811eb6a3304a8caaa631c625c832ccc0df50cb9439a6c000be5758e55c800131a660a8b680057d0e6a34528b9572994202850a81414fad300011423a9f50a1515c800,
0x75f205e53838a2eba41a3b8a4eb53f48690e9b0b00004d81eebe873634b4e5d2fb14c39c6733c6d0b945c8c9572c4532c881e89b0000f21e0fe136a75678000560ad15420540abf29a24660ac850a25c282a329c8e021265,
0x16a2d15b37e0f6df44024029e53c0014f504118200946902625d36b1ce34d8a197350aa0a7800120e251ca6e7105b82304070cbb8a7a6070940e9c3832c73f5499991312e8a78002c0959e6b8589eec0590b1900f31c2450,
0x8c1013627514a2527f8bb6d6f9069be3628aa0d409400039c672e1678a340036851abec738ce6789d400364570a344c15c526948b1a6c0002b056ac0130b0ca6a398d63d6354688ce7fd3a8e71ccc152b00057a2b0528b9,
0x4d80015e8ac14a2e45aab60f653d530544cca1420256000242800544e09802014f00053de6b8589eec0590b1900f31c245075f205e53838a2eba41c5275a9fa434874aca357dbe77cc2504207b58cae04c09400020141240,
0x709141d7c81794e0e28bae907149d6a7e90d21d46a6c5f6f9df32751081ed5c2c6130250002759fe2945c8bb570f91f1aa953e1453a8001582b670ac060a2605315c19a396c82c35de270a68841228e97728408469c20294,
0x14a2e447ab69c0df8373890b0df440388510e1848b845aae0c60a322d81493704c0010c60b43282f06219c348330d4262dd8fe0e5274d7792e28338861280e4001601261c44a0940002526aa5679ae1627bb01642c6403cc,
0x1d0b80b000093e25127d23792e282616079a651e6283794130002bd0d42b0528b911eada9bce06fc1b9c4b7d100e2144386122e116ab83183490b6160000578bfb68128001e4b8a098f34ca3cc506f282600057a1a9118ac,
0xf6bf85daff1aa31d890e85ca5b9a11281ea638852824ac000b63cd328f3141bca2d80015e8ac14a2e55b37e0f6df6700590b05806096ca4cf8c293e44dcf9839be75a92e85e96c000b1e910980e762d7f8801aaa2189091,
0x798f29361780f7629410400a49982da7514a2e690afe1762797f8d56185b9a11281ea428b60006d0b006d898170bed4817c2b291d3a8001582b5602fe1315b96187b29aa09a112a1ee4a07a9bb4d80015e8ac14a2e55b521,
0x6fc1edbece0712e21c338470658070b806fe9d4402a21822417dcbc9b4580002ab1f47b8ee806544000370739b4b557d8c14ea000b00c1464f8df23e67cf2e85dafe1d2680c3aa2322580003e87d2fa9f596c1261c52b3cd,
0x6844a07a90a4d80016009814c2e161d8829a709a10271ea428e100057a958560a5172385c017756cdfc3d8804809d5558fa3ba79c03256000304b1afb4a436cbeae14ea000b03cd328f3141bca2c00015e8ac14a2e55b537,
0x741e01d0000f09383c0000ce2182624e792e28b61601261c52b3cd70b13cca3cc709141e53838a3149360e12ee5c1201780f6a08950f73842e53aaab1f44b4e184c0009b0bc07b504708528b9a42bf85d89e5fe3558616e,
0x4a83546396e5c6580005159502452f2d432213d894fe1d2bf8b00005102456a2d51822f5b52ff1ce1e00003a70b13dd83848a0ebdc1c5175d149d687849c940be15b6d40e8003b1764c6dd63ab490548b9b640f00015b0ac,
0x1302ec5ea943840006a8c75c6c1cb71494a8650003e80a4fa5f53eb0f14f4b62a651e10c4c26fb16bfc48afe1aa39d6a4fe5ea6a0b8000a2a2456a16c1302ed7f1a017aa50b6000b16bfd7f1a29fc5b000160690260a4aff,
0x1823b155a911f501a03c089266512a10b3ea79407a540007759a0064a8001511e221665000160690f8c4c3e45fef98ca3e72c00028ab892d8245c43e30acb51c33e4708f99c1be7384bfe5d1a2182ab5510fa216788b6000,
0x49f48e48bab7141ba4915db142002007870b13dd83848a0ebdc1c5175d149d6b1b7581e0002bd1582945c9700f0385c036a6fe305558fa3ba79c030780001e29e96c2c10152a0985223045ead20f00017f8d518e39db52f5,
0x31ca865e84c000161440915ab4b0608521209b826000913151dab8c914e2e46455769236474567661301d07c0f61e01d0000f0939280322f8da8adabd2d05803715d6844a07a90a0f0001712512f6580003b191e251d9490,
0x35ad08b72ee5ca320b6000328aac7d15e00138144059122b5460890a4c9b8290780001c439ce05a8b55c48c117ae225d3867cee11f33837c88c9f186a0008cc352232bd3803724f100e29c4b8870ce11c184ca484a0218f5,
0x6248c8000e1700dfcca28350424c20348130dacbea522c6aac7d1dd3ce018ca000712e21c3384706578608905f6d086c96e5dc6500024048c0dc1b8005044a87b8404ccd204c2ff1a6c48b62a155a4a47b1a86445c000043,
0x1e91958e4628c6b1ce59cd21c95000078126950292560f000298ca84ac001371280863d44818e09b2f460aee5468cc4c1c21e872ce690e4a80017f8d3344321893635ca244772ef466001410400a4999a42a6130bfc6996c,
0x2e0e25c4386708e0caf0c12c6241373422dc0c577251a49415291972cb2e8260007d0fa5f53eb464e242c858710e19c23830f0951373420a45ba6b52e5dc24d7f8e61903b1758780004a07a89031d2a0268c10a69a633127,
0x34e772c90f60f000216be51390b9f2293528f8cac86285e8fa1807800098c290560d42b1b22b832e2ec5c2ee9fe338350006d0b00cc898176d9161aac1381a8002bd1582945cab66fc1edbe84c49ce28350800f14dc1b994,
0x97434c60b125565b0b60001202605d8b8abf3fc85a8d120001f40527d2fa9f58901302ec5c55f9fe42d46970000bfc730d35fcc485b16c550a7cd41291ecc8848000580260530bb170571618789fe3846728d5fcbb88a10b,
0x6834ca7114905cb0161b4417624537c6b8d48b2342fe8ce3957782e0009fa434870f02b0528b9a645c01b8901c2aac609639fe9485d97d6d6240000fa25a70cb6000120f8c2b3e47ccf9cb60981765714a2522c6240002ff,
0x90520e293ad05c0b80002e1081ec352831261c4a4970158ae05d8b85fcc147082e000b005d8b85fd63cb800019a3957794900039c73305120000960f97ee999318570d4002702821261c42392a1ee118202660d45b04824e,
0x4e46392a2ee4668740021d18257963ad53361604c2ff1cc6897f2a90a8149381281ea6392a4bd122a8daf8bc38600022847084a854fa700a6650000710e748860a1d476d6426000098e1627bb0900e12283af902e0e28bae,
0x1c163c6d2e813f18961c632bc00038873afa53c002bd1582945cab66fc1edbe84c9aa650a784c00053d530544cca142014f000e25c4386708e0ce189329e304af19b43a2605dafe340a507a1cd396438a78006d668954854,
0x43a24cb8149122a10230400f01e00057d4ca2442004a292a157f19eb1e2e04faad58625d0e80008e4b0210f950aa11fb9aa1225252f97035224d7c9c3000b6a3304009519542a840a85785d8ba15aaa4af00057e244a4afe,
0x801e0000540a0a7caf0006d05783c0bb1742b45b09e2b4b0161ace1265b83c0002dc9942004a50aaa42a16e0001142392c1f2ae4e1a857ee5382a1aa5521851a14a4b05b97721d5fec407016e000398642eb43a0015f9c3,
0x2925b8560a5172d90e1ab82e024c3c0001302ec5c3085fcc14629c3000ae156aa911e655703121be3b97c970000da0b809311eafc568b66c8b186fc635c9188b70000e21cd4315e00053c3c0780001e0560a517257933285,
0x2ba200a4aee08069c489c25a85b8001924962e03c00049d35c260000ce218173cf79c939e4b8a098f35c2c4f761201e63848a0ebe40bca707145d7483477149d6a7e90d21c3c02e0001e04207b5b41aa330f40951964415e,
0x1582b58183a0011fc1d02e05c000172df1c239c672ff1302985dafe098f39e78780f81ecb748017120560c820dd381410805dc3dc201a7529648e13df1ecb48f03e00f4f86993e259ccc04e10b0147241700057a88c5c86e,
0x21e84d118001e03b17a992000bf97f8ea2fc001069f70045c0000c75fe390622f52dc00257bca952f243c0000ce24c38ac0a92261274af586a08a6b422503d48506c001380364af0980003e0862fcb5d272501b6370adab7,
0x386afd69091384bdcd38940005b91658b5f8649118e4992da97acce35088c002fe44657d28a230002b4bf0e4992da84fcce59c188572ac458000940f5214428002fe1742d84f2232e0ccc04802008764fa80f4460008590e,
0x2902444f2cd064001e945376ce35e88397020b81700005cd996ebcd913151c63cc914e2e4645591b1581d2de1d03506d9875ae1ec2606c0da5744058a0804293783205c0004a34249c94019032000252a487a4462985d8b8,
0x59a7c04f09c120d91708db2ba0027028207224c3884708c1015aab41021b1708c71ce24172afb13cf556618d12aa404a000361448360006d0afc6d88f5b20e80026650a1001c8004cb5f42018a50a691b42e5156334672e0,
0x2ba8ec190840f61a96d15e314b344f0900742adb21481b6339728320000e4a79a40a8141b40ab4460c849ae134c2405b89e550d387c0f53ae0c8000f90c6a81538a81f07c1118001282103db5b0d43e0242833e25784991f,
0x64e7a2e39d8bb17a2f8948c28ee3024e2845f0ae8840f61a8af2cd13c240a403a1560c80003929e6902a3681565217d89e9b4b356609112aa1023040520574000941081edad86a090a0caf09359a278482e15b236c4a000,
0x16d420750e7570b884788f00011c2335b16c5f9f58e17d4b61f48db1b8fa181cb2074002188b21630c95f43386819c43435064b783c0db5ae1ec1c9a4098a083884708cad55a06c1020c80047f709142403838a320629482,
0x5081c9668b61465f94b3eb7d0fa9f495d0003e8969c4128000708e75fe23c0003a50419847842086a0c3c88ea0cae1b58d518f4b5734701b71c639c744f41c9668b62fcc0df5cb27d4fa1f483a0012adf43e97d4facbf2ff,
0x4f41c9668b62fcc0df58c3182fa955be97d01c8000411f410c241a34c7191118b61465f981b80186305bf9dd3ce01911800516a744d46334cd02312ff608dac7f90424ae00609fd6fed7cf311e446000228472581087c894,
0xf821842abe17027c1d03a0000e96b9b78f65ccada49074001272502b66dc0030434ca654ea9e0b45740004a53a4ac7c1b70e40023fb848a1201c1c5190314a4103a11eb606d8dc32cb883912c1f2575fb8664c60e800223,
0x4766902a05029eda1660c31828c955be80b4fa5f53eb2fcbfc5b0af34caa11980008e1094222c16c28cbf2967d6fa1f53e9464001668915c03a8668e56208b0002829c011c230935812c860be8568fa45b3ea2fcfad11800,
0x2e04fa335bc1e06dad70f60e5119a44460023fb848a1201c1c5190314a412331081ec35234476b68af04a314b345b17e7d6381f52e87d236df436855a30d1980050624c38ac059b2c85b3e82fcfa5f5bea4680001ca23,
0xad15a89c0d8950002cc17a265552b45866785fd3949600047ac06d631c480b613cf5566ab456a3d4540b0a252e95c2e56fc635beaa86f6de91a0052247491f0003b278c80234000750eb912466002410789031fe40078,
0x4640004797e60a33572af0188a80002cc464d1c4ca32000a0a7004708c24c38a3e1482dc482e11d092d2a24e2b25712917f48c0f92385b0d8aa84e23e0009392797f49c0008a11241c9d4003303cc019360001c03957f256,
0x4766902a05029e8c91622c0008b04f0905c224d3298a5ca334673054580016622c16e264482e1126994c536c19a33982a2c000a805b0af458a12be846126aa1709a6458000960421f218dfba3213ca80522a534ac157f0e1,
0x16c2bd5a86c4960005224b496000bf36b1c83a982a3e000e12283838a31491622c0008b04207b0d48f941a65476628af2a016c27966a2c000959192e81b8a80000930e3419190b716c27967a3e000c157f0e14640001ca3e,
0x964aa9b42c07ec2b86d87a24162d7e16e3247f1118005b098c6d8536d12c8bf8000ce88cac9590008b16f0e81b69396b87b072691414e008e118498714962792a23e2b25712917f48c0f92385b0d8aa84e159000b3125a3e,
0x34cb895406e15eb30950005b05cd24a482b65b0000395053802392a1ee1182016c2fe1b5a62cc1ea88cbf2ff16c2bc750d559aad171091182da1602c31d01e84d2f4350aa156853254001f5b807d4dfdf49d43aafa005821,
0x1ea88cbf2ff16c2bc750d56b6ad171091466305b42c01d01e97a1a855014ac689a2e6448809c72fe000eacfb0225cc00039254151d2461476691e9ba38c0da1eb3a28be30c60c5d8b8c6555be80b4fa5f53eb2fcbfc5b0ea,
0x24a001c245075e23dc1c5175d149d696c0f64a8bfba48c2f4dd1c607ace8a2fc5d8b8c6dd63ab49e939b40c12d0600372236fee00bf0b659a8cc890033e04a8001d43cc00d118005c494cc0180000a0a7004708c1b5a62cc,
0x98001f5b807d4dfdf49d43aafa005821964aa9600ae0f4482c5afc2dc648fe07a0000e49297e5fe2d85795a6b6ad129891182bdd619a8134aa2c6852122001c00e433cdfcc04b2554750eaac015c4940880b0f562cfb16e,
0x2b6b5c3d84c749185e99a4747181eb28574517c2345d8b84283d06e69a30511b7f7005f97f8b634ca7417000a8294db495a0f4000262820da11c2334c5983d44887a2fcbfc5b0af1d431dada332e642c809122e07d4f200f,
0x6d338c66b7160cdc1ed36f7b2db9ec1cd7ae3e54884c0003a873ae2074000740d41b6b61b20ce1e04e5fc1fe00c014de1c504e0c80002e6ceaf1cfc5b79ae1627bb07980c9c083a0f05655f0b813e6dc952de9523a06a0db,
0xa28c28a915348024400369adc1d666cc3960a242205c4f21e8003f0838e1263b837d80c837088074131820a21402985db691b8d905507839a7b8010780000187c8083beac87d078001419818bb15aae037000074c105d8c2,
0xf00003e0320640003c36a97cadc4406f1582b6b75856063a06d8321e0b6448d1412e5498ba402a60c8000b512c1e1808e81a836d7d2d815a2a89c8f07f02443d582360a247c1bc05009d1422b2661e0000880deb66c28c7,
0x30ebe87512515ada4ac8001ce4a9b42e1158220a1ac1b162eca18001d03506d98724ab045d8ad5f84a8000880df526c2a504806181fa5224a0005ab681b61e15f8bb15abf17d03a1220004406f581526c2a504805a81f252,
0x5fc260530c2adcc4844075144b15860cdabc1e9ed3d97b0f5d48845084a283d00086305a194178310ce1a41986a0c819000064245b51432b2da0560b956ebe83dbe79b4f9837be4b15455f1a6f54c10c190001d03506d92a,
0x6fefa46e3e85c42203786eb0a2945c8c15441300004c158d906e2fe176bfd5c03a1101300006e1101d41d2ff1302ec614ad098bf8510e9122cd48990139c130000fa004ac8e68f9122000740d41b661d6c3641c83c05697e,
0x7d6e01f537f7d2fa0b60fa556a842284c00079cee8062d8002c2ce54deac821959000bf85daff570354638880eab9d714051e2c2a034078101b8881133f450c00330668018370007e1071c24c7706fb0263eb1c2e01f52d8,
0xa936168ad8a522c4a182505121042596a2ce8fcbf800286afc1d0bb5fe50c000880deb004c0a61773a57f2565e2334a18000f8130260000992f95b8881582b6b72feb1e1300007a0981300004c6022b0528b9182d906e143,
0x13131dc1bec122ccc8596c0f00004406f2f05643dd8a0f4000740d41b61e8c387b2fefac723ea7d2fa03c2bf5c42ec56d8b0f000044078581524bca504a45a83c000286bea16be515b0b9f22bf2fcf8c4406f1302986142f,
0x1101bd70d15b1439d37afa086f9d533e67c6f90a18001d03506d8e430e50d7d0ad582bf8bf0880df5b84c549b0a1ed28515b1461944a523600fd492440920dc3d0000f0da0560a51723043d4da5c0d917d0e9b16fc20e384,
0x71cec90428600144a8b0961e8004b053aa1c23078000be96c8caa28c28a9153480130004898a8e324538b91915646c56064e04260320001303c04c0001e1b507a0f00003d3681582e55b87b28736960afa9742ec3d000,
0x1762e856afa7cef98bc07a6fcf91bebe36f6dea6c4cd51ea982097f00010e6198d54c5e000178166b18331430f03e03d07a0005e14484408c9d14e1992f0000d84b0b05334bc0001101bd602c314d579b89c66e0db9b7959,
0x2203784c1988b0550b3570b185355e6e2719b836e6de8b0003243b02988f36b7703286b54841000916000708338a4b833fe414f100436e0012824030c0fd291800002d44b3681e43c136a117f0338034ac2b33855f875,
0xc3e40404c97cadc4406f1541e9b589814cee5922504811a019c6a4731ad16000195450a92402a6c5d850970f40005a8969588b026364198da45d8ba5701d4bc07a098000568aa6d27606611e098be43a8d65e48209084c,
0x103609489b0080a1c4080097cadc440ac580601dc9800001f11623e97cadc378ac15ac05819494580005a896602fc20e3841ce33a63b836087fdf60a618400c7a80439a7b87a0a2522a2822a3e0003c87826d422fe2338ce,
0x1722d17d37d7cededf337a7c8770edbe3048026af9e41308fc000819c2b043a8bb1742b57d37d7cededf337a7c8f8e6c4cd54c3e8f2b3822e204000880deb028a89814c2057d37d7cededf337a7c8725f18f451e204000aa,
0x167f8e70d203ebe50911e4580011617f47eda0560a51722d15bb7e0f6df4dbafa7cededf337a7c8f8eafd59130255690755c3458d92a6550120bf8001ce6dd70ae01106dc000f21e09b5088ce00c3e4c037e0f6204560a5,
0xf4dac4c0a63c00910a002040728260004240081001f4267444c0976d6c5876a4700039d1636b130918000b512c8b25623f4240187c8084101306b2f923c72005a003b432aaf04c0000080f9c847e001c20e719ce0d00011,
0x98ee0d823ec14c2ec613032921be71b716e092ce71cd02000ce520004292c000f4496a45490aa0aea3d2580039c7348f24e000005b70023d8dbc51306496000790f07f0130260000992f95b8881582b45524648e0187c808,
0x12c9525623f424019041591ad3855faf91762e8569203b47940a282000e10738ce7068000880b3fc7386901f5debe50906f2413852a0000f81302600009892e5f2b70de2b056b016065242600016a25980bf0838e10738ce,
0x103385608751742b57d37d7cededf337a7c8f8e6c4cd54ca3c2088100022037ac01002ec4080600a91d090b317a008e78810012f95b9801102b4550f948e600000e719c95100098022b00ff0881a52f97caef0daa0c000b5,
0x5f4f9dbdbe66f4f91f1d5fab22604aad20eadae8b1b254caa02408100039c672000227f8692f95de1b4c0000506601bf07b1022040008113025d600880eab0456afa6faf9dbdbe66f4f91f1cd899aa987d3383ca45c40800,
0x16a2d15bb7e0f6df542afa7cededf337a7c8f8eafd59130255690755c3458d92a6550120408007e1071c20e798ee0d70bec110b045dcba7cf54df33e37c8a14000f21e0fe141081102000408ac14a2e45a2b76fc1edbe980,
0x6a8150c6cd2518129500003b0c588f2f91ac8207d1216aa150c6997538a80000ad154c90ec0a602e4797c8d6410008908816d6328fa8cc6d3520bf8001101d5b4af21982040017f0981300004c102130000816d02b0528b9,
0x2427d5b196d0a26c91c27b2504acde1b426c5400017f138c286536b14c780120234287b4011153945fc000b512d2b0bfb64198a8150000540ae05355e64871859b6e58cdbdb8b70540000440756d22ec5d2a0166b18a18f8,
0x54d335510006708508baa00001f0a823e97cadc378ac15ac05819492a0000790f07f09b5088ce00c021504be56e22037bc31582b4553c22fe2604bb6b62e32a8a09c77e54ce99d859ef000b91e5f29746b1504103e804802,
0x15a2a9608885809484c0a6310780120234287b401115394af0000b512d466560880eaafc5d8ba15abe95c8b3578a8820843090a2d5c8000a86354f28c094af0001d862c05d5ccd809533547ab9000150c6997538ae4002a9,
0x552aa0241500003c8781867f09b5088ce00c0215caa01582945cab75f4df83dbe76faf99bdbe46f4f8e8c55f0ea255692a0000af15bafa6fcf9dbebe66f6f91bd3e3a2e2203aac11762ea6c2a20c21447d2795406c950000,
0x1da7627d91e1acbe4bf8003fcbbc6b2a00002d44b24b1e43c1fc22c9588fd090064103597c91e39002d0a1da195579258002a0a81b423e1582945c8b456edf83d9b76fabe9bdbe76f4f99f23e3ab357c4c0955a41d5709b2,
0x2203aac11762ea6c2a21fe3e8f2a820002b4552c111091c0300857892c000b56d03c8783f85049180007c4972f95b8880de2b0568aa2fe5fc0017f602c0ca497f0003c8783f848c91c030085405fc4c0976d6c5d8b09c,
0x1306c954aa8090600000f21e0619fc1805f4f9dbdbe66f4f91f1a82abe9484c1886d6600003681e43c0c33f850692d5bafa6fcf9dbebe66f6f91bd3e3505385602521302985d98857272ce49150207452580000402d0a2b9,
0x2f0a1c3c1b22a00018ab0a12e5fc001d823cbe544046352161589500010c60b43282f06219c348330d4263cf79c940a804c000540bfa463005400024b1582945c8b456edf9be98050abe9f3b7b7ccde9f23e3505566afae1,
0x1a233d8ba4600054180950000fc20e38419c23e63b833fe260530c27d800c7a80439a79c7a0a2514a44229800003c8783f84da844670061f2022561d214cbfcea8ca2a05fc5736457033044075240bf975a881742f033046,
0x5b2328bf89c4965400018048cc04a80f21e0fe25626d4220187c8083a42997f9d51945fd25b64570330441205fcbad440ba0cc1182428755a6c8a800015a2b97f1d819805c8f2f91ac820fa802496000528b91825b0021ff,
0x4dc1ee5f2b71102b44e2fe2fe330652d9504000e90a65feb00ea8ca1101d48b92057f2817ca881742b476846352be9759780cca79439b25040003e1502a0000a84be56e220378ac15abf8a4b011e43c1fc26d42233003008,
0x5042b0528b9506addbf07b6fa6dd7d3e76f6f99bd3e47c757c4c2ff1e29b508c671a201801b353a43ea342a68d3454a800019c6dd368f036e000c0246506001b40f21e0fe136a118ce338030f95052b2344698d51ad37846,
0x458d915c0cc2e684c6b1205f2a08000ad15cbf876b1612e8fd090084968b00038419c23dc189814c2ec612fe2921be71b716e06dd1636e004dbcb63061446dc001ce39a07c080033ba7485122c0003c8783f84586dc00150,
0x1228b0001b756f2f8568880debf8a4b011e43c1fc282458cad5009c00ccd0db800198b646517f1382f51624700c8b0002ff1945fc4e32b504a08001b76023c8783f8958cad410a61847499a00636e0017f9d51940441097f,
0x1ac3327dad3000298611d26680195e00011e9504c2540001f0db9b70006dc560a5172addb20c12d80080202003e8b14128562e324689f436e000658f140abfc08898176729428001e54e5410007e1071c208f98ee0c4c3ec,
0x1e0fe12a2d35b42985dac15fc22037a4700ca80ef0cc02ab740a80066891c5ea470004541020d5ba001600880eb2f9608ba15acd57d0fa7cea89f33e37c8b68004ac656af17fac03aa3284411702202cfcabf2402b57cafa,
0x36e000db81502a0000a8ac14a2e523afa7cef992a0c156edf9f237d7c6dedbd55f130a147d1e93b60440a80054ca7d5484f50a0014116c0040101001f50ac54648d13e89500008f176bf8a486f5823051616c48e001b40f2,
0x36e6dc001b7158a0d5b9b70006dd5bcbe15a22037afe292c04790f07f09b5088cc00c0216c8ca2fe271259b7000601808f21e0fe25626d422af0030085fe328bfa4b6c8ae0660880eabf85d3351f4a882a18d53c144d94d1,
0x496b684c0a6177640e92fe57f1a0660880df1a97d46b138d2538d132563e1489271e86d0140274568a099a4b001466560880eaaf0eaabf4a24808b8ba15b2819ab155f43e8b22a24ba150c69970780ed4f24599a92c0007c,
0xcc7c9439789606c8bc00011e2605d8c239cbf8809499c61bca800002a541e7bce4a06dd258ac14a2e541ab748edf97d37d7cededf337a7c8f8eaf8985fea14788fa4dacd468815000da0790f030cfe136a118ce338030f9,
0x36ebfced1781943b4bfafe15c2e9b22b86702203a9201f40097caa21ac150f918d53c144d94d136e0004c0bb185578e72fe1944046f4e35b2220db8005fe768650ed2febf8570ba6c8ae19c0880ea480012f9510bac6b046,
0x940004010f91da7b0f12fe17892c245375641612a000512d50d91af1f6ab52580019c23d160bb3dcbf8018081bc8052380036eade5f0ad1101bd7f1496023c2500ed1bcb64db8002a0c04790f095885a500060063e4041ed,
0x1101d4bf9fa42c344008021e8404030031f27896e92d0c15d53112937e0941621e25e4cd90a2027c4bc002855563ed6e8003b23e1aa0551f698955851086a756d0001302ed7f0de42a004091cb5a60017f8ca1e25fcfd216,
0xf0765e792079cbe5280d630c590f92514ba634b083b53c9166683b000a1cbc1b20267903c120320be4f90d60f00003308e5d66dc0008f176bf95f9490de4f80007c2266dc560a5172addb20c150491d69aff570950650f1,
0x2660ec005154dca4420178000bfd600ed1101d57f4be1742b59c2fa1f4f9d513e67c6f903c0009580ec1d8000762605d95957e0ec002ff580328768880ea5fd7f0ba15ace17d0fa012009f3aa27ccf8ccc9977c86ddaf0bc,
0x5fc52437ac118291d163643c442cbc0006d03c87813e42d280030031f20ec3c0000761e04c0a6176bf95f8ed1d63784406f770be96caef21c1ee33a0d012008e309c8d11aa35978b209c5a492ba26a44939b405009d15a28,
0x16084902f91ac7d8f90cc48e000fca190045e0000010107e4a800011e5405dac15fc1bca492f0004bc3c0ac14a2e4bc2fa7ceb4df32ff1e285a500061bc6fd5bab8182221412e00f000085be43b6f8c7d28537e000478bb,
0x2fecdc010f93c4b74244d935e3f14497f00033847a2c1767b97f00301037901ad30004bd808f21e09504c0bb39cbf8008022027b50b8bd1bc3b671ad91104bc002ff1945fca81ed15cd915c17800c00d23ab73b52b12a000,
0x1f20201da170760000101f39cb74002ff580328441502f0afc030031f22e85683b670be99b00903e91c5e2543c842d2a0000f844c978ac14a2e5b22b7182a096997f1302ed7f0de430004041cd25e0017fab81943c43a9fa,
0x2fe0017f8ca1e25251600637eadc6097f02807ced949000cdcfc8c1004adcf110b458000792822f0304032b737e5240008f176bf8a486f5823054122c3c442c09b645a64f80036827c3c87803b0760012a0985ba86403003,
0x2a000b60fa556a842283b0000548803b02a0003c12f0762b0528b927cbe9f3be62922605dafe1bc330bfa544583c5708880eab06568c12027341d80000c00c0420302807ceda54000cdd160bd192c59160001e4a098b0bd,
0x12254a1832000ade5f0ad1101beb75856063a06d8f05b231e8a1782e054879a40064001c30325be131c08157d6e00720e17d4dfd80be91582945cbe85f4f9df303b182addbf3e46faf8dbdb7aabe261428fa3d2774f100f,
0x981e04c0bb583560442e1064002c5ae01101bd70acfb0b6286a8c713c9bd443082511ac218f52151a8a08780003a06a0db622130000320f8da0740d41b63c09292a7f13855f8ea18e1d45d89e2f05c0a82e700c05d041d8,
0x6c8ae06d8880ea6dd739043f47e48f0060063e5444e43fc118242771a24859a90a000008821e9208001b50b813e5f97f8b61d4b884406f59e1e00043182c2c858c32830daa19c348330d4190320000c8560a5172adc3e07b,
0xda0740f07f04945dabf1101bea4d854a0910c303f4a44940017e5feb005d09e1d431c4407566a754bc1b70124807ca889c84ac23278ac66c0d929e24a0003e10a1762e17f2c1adc220850002fcbfc5d0ad1d4354638f1,
0x15a31c950a56d03a06db642e042c950000f844c928bb170bf960d6e1104940017e5fe2b4750d518ed915c0db1101d4fd2e72024940010a24a428001251582945c92a1762e17f2c1a42220928002fcbfc4f0d5618c486892a,
0x8cef01284683111aa35b42474184289b24709d152c2c8530ae1510a0012262a38c914e2e4645591b158190782140c80010a24a4a84c0a61762e17f2c1ab03a46e0880deb86c28d430f5252824430c0fd2910a0005f97f8ba,
0xb650a4700051c4e54732451d13e941000c8cde13727c0018192a5b23c476ca025e000660de3fec3d0aaee0062700091c3a04a8000f21e0fe136a118ce0187cb244891a019c6a4731ac928006d6b3c78d144daefca914c,
0x510f6cd48f808ca7943a342820004406f6d6b3c78a6d8cf1a23546b4de9b82312f000ade5f3c31582b4550880def088509814cee52812f1e43c092bf84da846505908ce018043243c0272340248d51ae861411943b58590a,
0x7c957df19490009b6500cc1dabf0bf8001e43c1fc26d422f78030f97ba50452ad212a700012083b6358872f9292000a486d7b85057ca887b6de8d484653cded43afc3645040028159c254a18f84dea24c81490001b5ee2f9,
0x42294a338061f26181f4688d51aca49fa02e08cee1490000087a1df46c254185904849c4241490004bd608ba15a279be94925e000a4ce26d6940789882fe949701862920003a9496d0b8052ad212a5fc78afc7cededf337a,
0x1ac61d0437b012de916254000480871e53b2025698005f2bac6b2080128b0a181712a7612a0005f8dedbd22c012851041201acbe51a0003c67901222c00022037acf378001608880deb01b5acf1582945c8ca1e2620a826d,
0x320a25438464a800137a6e08c5240012f79ef39281491742b44f37d378951b58f13105fd292e030c4bc000754a8da1700a52feb48788cf12abf0ffbe7aba415f355f7c8f8d2a0001e43c1fc2112fe01804234194b4d7ca54,
0x2a08458580617a780ef8230047e8060001e43c0c32119409480318801843887af91ac3ad0480c0002b0554128e2da1674701e43c0c34134da845294148ce0180418841b1a0f00098d409235a0f4e49c4d4a6e0005247a9ff,
0x1eb1aa344674404cc9da290540b0dd0060205e1908f225e0015bd14786efca914c784f011c8424880d921a5808c100332642140008537e8231c83e07b25e260530bb58222037a5479f641e72504dc031b42e117232878c41,
0x2a0db2200d17f0428002d9198bbc77bf82a4950000f21e0fe0a90ca214542201ba000ae4e009c2a4018041e0394090102142a40010c9cf012548000804880fc19a4a4b00d819800378dac650f12a04283e07b5805249446b,
0x4a0910c403e4a40cc000f21e06e8655712f0358034fb60ea80661c0000ae4e04688cea8100011374000560aa8251c5b44701e43c209952828328b810a000adc560aa77294019866374c0c851834886ac358330009506510a,
0x28200144a8708c960001fe25ef797e1877ba328a09781f250400005022764e00003fd3ec6612f0009412995f2140011f9c8410040400005822203792f130298198330000ce08c720f81ec401498d63d63510a380da170c3e,
0xf81edbe90a4b05067136b59e328789880da9497c98607cb81220ef1f25e0198000ea505b42e014ab484aa6e5f832876b091de5c078950028860a08007cededf337a7c957df1a6e0003c8783f83805046b2f90da52550190,
0x3be08c011fa470001375902e03f2ae2a80888e0000ed43007d0b8d11debbca08001e4619fc1784a40183e2a056f45233bc377e532343c27811aa35a3a0c2144d92a54709d214c2c8550ac1f0000662ec5d0ad13cadcde37e,
0x6d6328789882a00f8a0b031582945cab76fc1f1bea381a2b9602a8712b01a03c083f47e40823a4700013759050e3f02aaa03ee3d87a28e50e000ed9c9004a80005595526bd438003c077c118023f48e80017800c8e04a9e0,
0x2a4328789412a0548002d94a91c0658dd8e2bbd87aee8e63bc4e0668e8ae56427c0f21107c2744c273cc591e3f4548000f21e0619fc03e56e1f1291883751aa35a720a86c2ac83e0002b055152194620a803e8800f8001bc,
0x12a4bc002fc4684bd0c8d6040c41098cc2a4001608880de0f81f0004702605359007c5495bb7e0f81edbeb685c22e4650f14dc541839417c4c2df08bd5a4de5f03787beddeae3761f8a801f0001582a9b43030f8548a9000,
0x378df83e07b6fa4bd7036814a5484aad20eadac650f11da5410c01403e040ed80c0009b97e0ca1e23b4a83094303bc0a1702a4000790f030cfe0e012f6d6948c412f000548651502f0b4d7c8d64104bc0480203e61ce39d8,
0x12eafcec3150f82b9b20330009b508ca01a2018018f91da7497f0a31746f18ab352140240116438e52d1b12763c4cc9c1b905009d140280010c60b0b21630ca0c4338690661a80c73ce7419bcf79c9401f0bb1742b44f2b7,
0x3d2084140007f05e18ab353803e4609640047491f94b46c49d8f13327089cdc82725e0017f0ed07cfe0bc0063a428cde033066000790d1430cac0f8036687e46080b60c7a44b83e000fe10bb2b3800240101f198748e38a5,
0x921293c044252a74d99280660027d2b80f84bc0003e58cbad6983e000404a19c80340f8002442be9443e113570768901b75f2a2175a581f06a4a184946e52c19800050e79ce8331742d8de10a25e3441f32b1da00c02213,
0x3b01f05736457091ca900042d280030031f23b57f0ba15a2d8de10a066b803e1135707e83a8021e8405632eb2964811b1d93ca5907c3155b492ca18001e46198a8c12c84bc3a9b707c52d1b040067634251b24b00cc00033,
0x5c052c89a363f43d0198005fc3b4dc8f22f085c03003012008a90a33a67184bcbf62a358571f31985c1b210b2a4000de1522a40010c11302807c083681582945c9db372000bc21700c00c0480203e764e39fa12ec5460abf,
0x1dab803e1135707e83a9b70043d08080b58c794a583e1ea6e92c4d11f8111aa0330006c8d7ccf5523ecdd00065a764b40f846ed512585407c000bc31500c00c7c8c12c84bc198ed37285c049d948e5c1b210b0660001983e,
0x4504cc0031e63a4e0a180051090c2303e000bf9608ed1101be501411e45e10b8060040800f9de14a28ce8ac037825c3e31556e2701980017027d7f8ca1e2540140280000a0a19521742b45b1bc2140cc140000663c8689b9,
0xf8428c413307c3c9700ef282be436833000fe0bc3353807547c8fa0120080f9d24587e85290e30c761289612be0f87f8fc5520f80026d4225fc68806006b819a9d230c0240125238eb4d7c8d628609413136376c8c13933,
0x4a2aa0ec16132e914a08005fcb047686f9406e47917842e0180180204007c1f13362a2715b87b216bb8b80cc07c0005c8973a24cc001bc146718f0897048c55891da1603595baef216330b803e0000cc5d0ad16c2795b9bc,
0x42000688ef5de0f8002ff1943c4a80330660001983e1742b45b09e56e6f03e10b214504a18f2372b80768330005e0b822c7ce3e1f33607c86c9f1aa82860010b4a000c00d160ed1f00240d2e06c076c791863646c052970,
0x394744998bd1ec2b150d5c5461489580042d280030031d63797caef5b243a3387b41a3e80480238c7263442d7ca2723542e7c8c5635be32930bde7d90860f3938a3c4a04ac1813e46a4f4939b404e4dd1583000008010a14,
0x5b2bb85612a2566e48880c000ae4109de3a20409580042a00404111238740950bd254000180ca1da540bc4a042e018010203940c0000302560180413e004080e503000085c758de5f2b650690e27c0010c8fa0040800f9d0,
0x6d62b04458b6d20c00036a17027c14088378dac5b0a31d55604b83b182c0d600db0f8b60140005c4372c5ad81582b43e2bf050000193a05be030060000180a01989814c2ed7f2c11101bc1f0301e03c467ae15de1f075ab7,
0x1d4354788321762e8568b613c6f17007c56eae2c69b7364960140006d2c0c378a51734dce1a894de6c821aad064000180bb1742b45b09e60962cde0a55c00ec3e0c156e0c000030170b04442e10f8adeb70acb1e0c000304,
0xc260de72414ba608180000602605c2c11101bd7087c56eb64560d96075501f0cc60c27019a1543085c0f8300000040411c3a00cc004a02a08610b81f0640018236b14a2e44403b5823041800091322a4648d05039062830,
0xf87683207c000560a55701f03d90a1a2bbd780e2254000191781b2018b81de21e428000301762e8568b613cc11b5afc3782943abe71b24281dd377cc5e860b6097c1f03dd5d7c8b8036be31992cd880641dea20193cf,
0x2400c0002e00f8add5c58d0ea6dcd92589a214495000214b05b48b813e3b6500324303447781403e0417c92a1582945c9db2140015fb0623c25cfc9e90164a8000880de0f9818ac14a4a85c2b70f81ec850d15debc07110a,
0x21e2a8599cc02a001e9453742e35e881586cfba0dc377db0720ebec83d0e21c80c7d705e0b3817d4e01f4b7f7d00a16f8e418a0c0060000603c4a810a1762e8568b613c6f0950ed07d280192181de07d7c9e90da02d5c1f9,
0x6022037b6b1840a1808e81a836d7d2d81541f03dcf6a2a6928d51b050001c20287060a0002e257e3703e2d80600004406f6d6308140e519abc4140006063a06a0db5b00555ccfb39a018140003d6018042084127a804802,
0x27c41ac18011ee201ad4db050001068045bb60e6d8f76b44f8003f0838e1263b837d84a9820db5b0bf03d8aa13b609661a40daab8238465104ac000be1856081f10a1fc7b4e7001254000f59ea010428002af55c11c1f000,
0x42643c0012a5801f16c2b88e02a84ec71598b36398661811d2baab008c1013212b001561818e81b6b603e07b5803098599281b03a07c109f68240a91502a0001412b6023a06a0db5f4b605509d8221f03dacc8241be09c14,
0x828834011ce39a08c0320721e0012b0cd5e20a00041616a25a0c41902a054000281d435463ae21101bc0a90f706455c2209602018840db426b60c907b02a00095bec7dafbdf83016543a06d8010045c16c21741043c76006,
0x2920004406f22ab84f40d4a720187c8a73eaaad59058a2aa4cc51410000c1b41151a87a00320840e008119d127c000878c366a3e80109139afb07cbed556fbc2cbf04b0ee8d298a5284ac000306d0220378d4050bea09413,
0x7cb04a173e4826f8e0a42f8604f861b351f4024010042825257087522e8023395228aac8228470849ac95800794fede4bfc7fa8b4a29450011a436c685ac88c538213bc7a003152000352a0a502d45a12907522ebd5078eb,
0x7f63e5e4bfc556ff42c858460a2630461292000f71ec0105040013e706e11808e81a836d6c2fa0f627511acc572418400800004a8853ec5bafb5f7bf06023a06a2144100449f0005fc3a46e2d88221f03d92b706e117d42d,
0x1e5e8000880de454bd07c0f6b85660db13abe8bd0005b15b86dae12a431aaf0cb1ba57c010046527f44e81f937584bd0003ce5b00180814e80d6b11e2be0018ab161ba5480010a73d171cec5d8bd17ca08fa004244e6bca,
0x59a5e8002c00f8b615c4701b62bc4ec71602b3166c737e1070330c08e931ebabec560118202642560017f89b1844ac5f080186525c1b842f42000017a5c43a46e33562cb617d00900401075c1113b048e3c1314f050e920f,
0x7e06597d196000a995904708415d381bb000428a081f040009049fd00d0407453942703cc940e81a6e8002d857036c5790a28207c100023fa6e4001ee3c4438c40002563085f09b292e0dc2301abc3a076316304000508c0,
0x41a29c0480212273e8a8f934a6294a182000200750d518eb897f0880de5e8c10c13746584d8be292200001154120188456942679c0f8ec0047f57a8db0f6b60dd0003721f03d9ba1782bd6b1881f46edf65157da699f7aa9,
0x5ac1bc36ae25b0370a28005fc5f8750e91b826c612d8822f043e07b21643c6198232c1b4a2b383740a087800004244e594585b0c1dfc2e85ef00a28003dc840901ba000b24809cd1f2d89ae1a532c0004406f5c20a29cbba,
0x2a2000a800100440879455fe3a86a8c75c42203792b2f4304dcc720f81ec859821f4008cb1f63ea48a383638e2698ddd1510000003410ad303c0f8203fa7f07453932503a06996000504f10af3040004d8c217c5246017a,
0x22a43c0036b11045d5fa000f84844092200043c750d518e39c78b036543a00117841001887800608dac740d41b63c0440755f8fe15f8aa0f9264401eab06b74500a228243c00001010739091211000000a8b20f005400386,
0xf83a46e4c76c8fb05558207c4287f1ce1ceae47f0001d03507817a372000012dd39c7348501715472ccb0004108480317a000b66b70db6064880010f706e11808e81a836c784ac7f0be855583002020e42122443a9b4a13,
0x100200000800f81edad4db1000017908021ed6a6d880000198474ca5352948780021e3087f383708c04740d41b63c0dccac5f4fe2af00215560c639c80107408a81d6d2afd0007c2435b8408fe000658dcb016d0c0df841c,
0x24284dae9150cd3a0400001101d66690f21e0008787c0f6d6a6d90f000bc8879216b536c8780010031c73b016546e401080000c11b58e81a836c781b91101d57e3f81f4024012dd154276c19c71ee301583ec99afb5f7bf0,
0x16a25a0c4191fc200400001003085f10f27ce0dc23011d03c0dccac7f0c5c0480238e3004000018e39c78d5e21e00040383708c04740d41b63c0dccac7f0be87d0090048fce38aa9ec720eb0c01ee02087b6b5803a86387c,
0x1d435478b011d12b1fc1d42e64f80012118443c9f1210004f96ea232142885f0915fcfb074bed62afbc783f06024f8001b9602fc20e0ce98efb0952fe1d2cd451223656084019e827c0017f88f18ec05951b900448400416,
0xb06b645f0880eabf94a56034a70c00291524108319a4512a602d1f6000738e681300c818e18002fcbfc478c71e2c05951501d036c0120d5f404c579ed27c0009f09b184485c1b846023a0781b9958fe11fa232420017f88f,
0x39a3008981300c3e57f2bf3ea22037bda244b0dec87b7b0f5d48a94a2a6949f000602da1f841c0f844e639ce7d83d095291524488228630ae1d53a2080003a06a0db1e0c54511c30023d0fb3ec7dafbdf833741a00c7c90b,
0x7d83e5f6aab7de1642c3f0512ee8d298a52870c002ff11e31c78b0a3860009091027c4f80013e1362697f88f1aa31c78b012a03a06db156712b17d00415d60c9f00027c30887a081d03506d8f0386c5404802008288e39ce,
0x5c21f06300062a3c067a0022eb843e2d9adc5497f0be2a4000dc9e72d8cd4018a71d231868ad65fd57995a0024027570afa2be374af80038626d7f88f1aa3c59bb1700c00c689fe386000a49c317cbf874b351f4008489cd,
0x122000bf2ff11e3a86a8c71e2cdd8a806006344f9002202504c10af216ae0440755ce548001c3706e10630c60003197f8d51e2cd18a806006344ff0c600043caf802008548748e818c3457f1f46568004e81f22ebeab0c9b,
0x3f25768412f0ea4117393e0003180480200871c630003725e9830d118c001c308027c30c608c6100000631102a426ca48be5fc3a448bec7dafbdf83387743e8011cd1f2aac2c858512694c529418c000489ee1f2a4559041,
0x524740d160c524001780065256b06d2a536889879390b9c8094900160db20af2a40009f4da0f844ce41d82022b9631490005c2c190b15cd909f00018c2689f0c60004f80480465675c6897327c000dc97a1a2cac018f5,
0x16c3a86a8c71e2b34de1500f2054000c61863056b3151d0345700795ce4f8899013f41e40033465600c9f00018c5244d13e18c0009f0e86d044cfd1015cebac3c93e000c54bc00327c36e6d1133f4760808aead6b9c3a93e,
0xb067b002079000690d52989483d4630001d40e84406f5804ac3e3035b036c40000608dac6d8880eab617e2e20610443d89d15e336092cc2dcc420986d181051751043f07d4028790000544041b1642e04fc1c83a5f97fc1e,
0x5f50443e41258104c44117828b88180ea13a840ea8040f20003cb011d03506dad85f50443e07b824b02098758285b8b8079000fc20e0e07ed31df6080608dac3c8e81b62216c2fc5c40c03e07b13a2bc66b10180319af0f7,
0x60000181e822a0c00000640c81c0482441e4100020d2e0024010c741e838e682418c001f841c70931dc1bec28a244180a211088d6e8806d0c0c3e56e100000740d41b67d87a1ce028041030800001e5c1b846023a06dad8,
0x5b1046094138286e87d2ad556190228474f01e400079136308403011d03506d8e35b0bea0887c0f704a09c1418c0c00310440c3a8638025c552018000ad2e7a2e39d8bb178180be13b3d9663ca7f61bde4bfc5c5505fea30,
0x4882c958005b0bea08c12827050fb8023dc7a40302440e410003176703e956aab358318003841c0e0c3c8c7074220378803dc3e6592ab34c10c242711000007d009004ab5558f93587ec400006d62203a88e5c43a46e58b,
0x122200000800f2319b58ea1aab888a9043d23e956aab34c11c210f9ad52d8f407900003c0f20c2080003a91711c7a47d2ad556190228474f0318000791aa31c630e8208364958fa004ab4fd1a603f4943c8003dc7a403008,
0x62e4f87cd693ce080011fc27c002592ab3464f80013e1f4009559fa1f207eb48790000c0618c107629d6b079136514f38f9556104242930600007d009004aace78f928a000f73381f32c9559a327c001f841c70931dc1bec,
0x1d4752e21106f1600b60f8c0d6c0db0ea0018236b1d03506d8755b0bf20887b8245ba099708281d4003860600c0000301c831470b011863041d8a75ac1e49f0c6136514f38f9556104242930600006336b18c000750f1,
0x7f5069c3883104031b3abe73f16c0abeb82f059c0bea700fa5bfbe806106c5c09f8390760f0790ea39062b041d4355818b659a1f1ed8f57b8750ea9c07ba02def1f20160025595d0f8000618c19f9635118ff3d275402079,
0x164d0630000161d83b000016228450000161f43e800016424440000173c43e0000165003a80001922806000070f3c1c000016f401c000016ff81800001708817000016e3c0a80001722c06000070e0a0a80b016000173cb,
0x17404af800060ffc1800002ae380a800016fc8ae800017410a90000161dc3b8000164c8990000161f83f000017350a48000174d0a00000164b8970000161a0340000161a4348000174fc9f0000172a89a0000173d484800,
0x9e66895724408e4600000b23002c0000b2324640000b2184300000b2344680002e8460b80000b2044080000b23646c0000b26a4d40000b11622c0000b1182300000b9f068c0000b8766280000b05d254b9800017314b7000,
0x1141d8492b627cf0c553c2230b703488c982b6d572b3340166621180002d44b2bd0fa2283b09256c4f9e18aa784690751185b6c0c46d465a8694002dc6081a4612c7348000752db606232a35355aa934c097d490efca9bc0,
0x271879f2aad3124e1a734e001e2d79788930bda4877e54de04a208a645221f20003a8482dba8c2356a1c3000460558b456c1f43f4daaa32e97d869127304dd09517ab1c8c000a38ab8d09ba000bcd7607334c0015e87d,
0x4d4694001a523070c8c0003862ac5a2b60fa1fa6d551974bec348933e42545eac73860028e1ba34211c202653e40015e87d1141d8492b6932f0c553c2386b703488c5b63a46e0cd5e469d6a83ea8c682623620b211d599c3,
0x1562d55b2fb0fa1fa6d1a5000af43e88a0ec2495b499aacf0c553c234b41c748dc19b5b9790691185b8d383e34a0004b1a5184b5563d460d2c0e831a5000fd9820ea18ec0c4ecb69dcc187b9d66e403407373418dd07b375,
0xa381a446077126da03e88a7847da570414ca4b07c89434a001e2bc40929313197b780921df9f6000fd8d2d43a2562db42db0fa2315c1c300024182adc1d23343b9a634a001b31182300008c4751c31da3bc7834a460001a5,
0x5ed2b8d58414ca820000490b6998fb0005f65206e0b75b62303f2b8386000d2ceb19c1a446077126b6c748dc34c351fb3681482dc3e88a58ad917b095787471e11ab3ec9953f84134a000e18b7290241829a57862a96e0d4,
0x12555a573d50908d0000904116243e87e9f48d0000691181dc49abf1152b820a652583e44a208000694559c39d63383488c0ee24d6d8e91b962cd33641482dc6a07d58a2568e1f64101cd142e5316694002654cc18d14000,
0x4820004607e5708fc002345ae36c6e3034700003e87e57e8d00047f709142403838a32062948234a694001a58ea3863b4778f08d055afb2902dd1acda1181f95c1a50002283b092aad2b9ea84846a0011a543a24da045076,
0x12b470c806c316980fe0000fa2283b09227cd906e2db1188fd6e0a416e35463d651e356179c0512a3460351c5d901cd7c0895c164af0f93f27f00681c3e87c4921fc0008e05bd43b168fd6dc758ed1de3c2359b4da17d8e4,
0x904559fc8eb1da3bc7848a3916f07d1141d8492356c955a570dc090da6a7a9b1188feb947947343ca6a483f8002891485bc8d5228003867f0fe0003f8b78740d41b63c16bcf90fcb6ea8d8b0d21dc498a416eba4d32c5,
0xad156170a45000af43e87627cad8fe546ab63095db040d223296a41000ae98188cadc7f0001a518325c7ccb255e66cd280057a1f43b13e56d50d5d3031195b8d2800790f1c8c118000461c2c4f1642c4d2918000694fe1a5,
0x5f61f43f4da4a80015d090a202303f2d94a00015e87d1141d89f2b63f951aadad1152aed820691194b52580034a904618c114f56d22a47178ad81f1403361de4c24100027457a232140f87ea98964109238005742303f50b,
0x90492d280b716c2795dd430d22303b8935f762e96cda6201f51a8cb32abad319894960005c2bb0d22303b893a5aae85b5435f836e6d304115515258006cc38520a4100090525a504a82bc5809d07c66d55298084904002b6,
0xa86984002ba4702303f08b160aeeb72d7148c16380db8e2b7a398768e95112eab556867c22b504c2000220484e6974000b85761a446077126ae85b543b169417e0db9b4c10455454b00006a8c75ce9400047f1c038640481,
0x4c29c5258004e22dc5b2bbb168fc348771269417e4da0fa2291a9954bb28953bd508a16421a864e20015d1484702303f08b47e392b93641491e56f24d0ec248ae5444909bda855695c11288a71000654cfd594de001308b6,
0x1b6a1c000aba868d0482bf244231388006ccaf4558b5168ad92a07e1ce33a6d4ba48224e818d41e06e404a4b1d0fe1258003fc8000300f3e02f4dd1ea1ee92c001f212a2f563a41000461b2a4123000120a4b48200125a58,
0x51000055d43470a240047f90120641271510a200028816f62e5d23f5c036d44000290240672879b52e9b20a40f60e5445033721b07d00956a7c423123508a2000077126b144ad1c0d81951414f316b95440001181f96cae1,
0x5fc5f8750e91374e563ae1126a38004971f32c957ab40b0a200041682f0620ca4b1642c54424b000a216f0e81b6b5c3f07b513448781b97f13e4048023e275c9189eadebddb491f1d762cfd9f017b4703618b4d20e53004d,
0x6254e68187758a2641f1a0322d49508000b02c15b2540fc1ec478bda387c8d089307340c3628e00125c7caaa55ead02c05800030c60a8814ea8523a8e7d6e01f537f7d20edf4288000ad82607e5c140ec5893136b1d50800,
0x59aab8238404ca950001a034264559a62080b34002a158a2f56a0735cb18a31c658ccb315726508ea84001a0322d4966000160a9950beb700fa9bfbe9076fa15f0001782748503e4463f555298084a98000904645f9438e9,
0x16d50d4700047eb8173cda1d10343bb6425e30c6084c62a88e070f022842e07a07820a38003eb700fa9bfbe93a8fa07acab510001b32bd4a89500028851c2fc53abe56c9502607e0f63846708f5c140c74877126c49508bc,
0x542af8002a15bcb5c6a26c22842cf8809030835508008fee122848070714640c52904a846a5030ee24d62899a387d9142aa24e3d0960f936ca840026c2287c47c00900aad10306a216a84000b813ea20bf2ff1d435463a8e,
0x1b8a1db22a10f62f68e2da5bc3c0364f907213930270080a84000cd3420e4360630cb40caf0935ca8a0c5ada00150d5f3eb700fa9bfbe97d0b585858f468afeb708c57c000f32aa1f2b580017e5fc290750e91b8a1d5f8b0,
0x132af8228472583e55189457c001552653ec10159abe000af919a330008cd50afb2913685ba3f466000720e15bca84002a116e27ac5a3f5feb826d2501d1448784ba0ef3e567a337f0450891f1466000a417e5fc290750e9,
0x5425f97f0ea1d237143b6457e1ec5f84c6234856f077126b6962acc1321ad59a65080520002be7d6e0150bea6fec15f48ea7d0a1d6b2bf160af80017e5fc3a874a8757e2c05fd39624b7a81b848a01dc49b838a2b1566452,
0x11823638c738e897679a7b4c812ca40005b623046adc49a5f5243bf78097679a7b4c812d198001d55b98208c1849301f4dd9b85200011870505433886496e04a4118000951c2c4f51c520a40004662d8519482900015f148,
0x8e71d12ecf44f6d66c106534e000a436a56ef0c558aa78469ca400034e2c6a1a897a93ac461a7000d9a758e119c2316dac11d2372a32f25a8b344703e34e69c000b216ad995b3c31554a1e11486075196a2331c2b6171470,
0x4a800138a89496001b32bd9d62ac5a08c0eeb05188be483470471a15a40f8542330002c85aabd34e0003e88a0ec4f8a414800052034d6e34eda95bceb6cca24589480002c85a8966ccad981ceb1555196c2e25a91c046c71,
0x2684d0001340d219ab72d46075189a0002695196a233212230474b458f3064e134000ab9a4040466001818eaadcc10460c25920f8474b42684d0003c72905200014834eda92a3664673ac349480002c525ab70fcf51188b7,
0x1f44507610a4f89a1340004d1b52b71562a9388b1a86a2448122268001b30e719c4884ed4661eb512a2710009503325400095084ad955c100cba634a80004608e98331957254000b049108c244000590b512cd995b0aa,
0x1b87f1712a61183095d9480010c5e414882b0ca0b43382f0620c93434eda8dd1340006e858a4b56e1f960cda16e27ac5afc5c03c4741b97f0024eb9ba000d995e8e719c2ac5a28758336a5d0be3743dcf51ef01c079001ba,
0x496001818ea1d2372b73045b0bc84609b8d8b1636c6e8df289e03bf492920be1ba000d94a4148000521b52b71c2d99309480005205c2bb0d2231ea0b6a86d92c5a506093f0619956aa97421bd5290001b32b61c26956c544,
0xa8751857aa65a83046106611ec116c03a8e0232389098e6d663a041090990dd0003741a484d6e5fcc0dc00c16feabcf30f9374000dd0c10b029d258e111ebf84dd6e58a230dd0005b11c06e4715c51cc4647421328957845,
0x7026e8a4000374da95ba614702daa19ba000b052588c4715b8582fe7d6e01f537f7d2b59f4238000d9925d4315ea99388b04c200160a321195b9258003742e04fa882fcbfc5b0eaa868fd5c2500d26e80036656cf0de11ba,
0x2f65f1299ba0002314397d4a4928aa1ba000d9550b6a34a694001ba0fcae925b6657a694a00c11781dc1f498336694000b816c8c6a1a4b000b606dcda5bcda0460c15762e15b1a548e29d229ba0001f44507627c521c1085,
0xb029d30aff1369c5238bc0980f96a2e0a061a07487758ec465a06d323330748006d23a69cd030d21dd62a71000fadc03ea6fefa56b3e84c2000dd0b813ea20bf0b6a86d911fcda374001b32bd56c3069da47375369b4ad8,
0xee4c06a04c098000538a80b09400030c09828426000a862c153238000add1c54316caf5530b0374000dd07e0f7368748e90003a45c09f510bfc752e25c03c07424758030c60b151d2000348774a091c0036657a0e8618c1,
0x1ee3a4001180981300013409813000148098130001a5704e042604c0003a5b52a13741f83dac19b41305b89e16c23d7fade18e3c4742713ae7500490b03083426000006fe0bc0180327c5388006ccaf4478ce17c8e1282d2,
0xa864600051ea94521571161ee7bcdd0001542f91f9a50007a9570f72900023ac4b8ed13226c7789d1e2575561f44b5351291ec6f89a0005b8355762f31a2460000b216a25980b86606fc20e38498ee0df612a5702a8f52ae,
0x1e2c28e18001642d44b3866d0b00740d41b6308d29a50006943f234aa339cbca4c49a5a4d2800add3b1b20c721e2a8853837095787631614551961b690d15364c9a50001f4450761244fab70e92695448c30534a6e8e18b1,
0x78ad24293c4084934c0a434880f4c08001d03506dcec6c831c558aaa865c27d51c60b63c458873646c078272b033cd389783203ecff0064e4000dd0aa12a70c3f4da2615457d8e4386002b736457036c5e8be5c2c14480c7,
0x17d56c2c1fc17e69400258185516ad8583f8300c0800791129e391834a70e1b3ee16306e1bbed839075f641e8710e4c09180006043f130aa33e872533302002b72726d04c1708ab11621d1f8b7148c16ac095a386cac0cf3,
0x1f202157a0b33640ea61a50001f4450761244fab718134b06c5b8a4839074fe30559507aa20c5512d42571c30883e84e2b56c86bc6ca1700201cfd1f12486040019f56b4712e89932b5616ca89000d41ab045386000dd0bd,
0x5741f943d6eab163c539a5000962858c270c160488910002443f2ba9b4301530805f42440056e34ada0982e1186940458d518e43c402d1a97534488910003506dcec1c838db20c754cc2d5d0ec11621e4cae8a9b4e8f5806,
0x1d2000418890e024448800230d955d9811226960d8b71490720eaba83c1f845a87adc35463d5860b63c4c8e41e2540f79baa38acc5fa583386a2c0891000c4d988d100cb94fc9034b0000cf9b2b026e8001ba1322f45f058,
0x1555184e9395864618bb161d66048b9063ac3de4b3db184cb9ee3de7ba694004ee3d44a1ed8f500ef71903dd7bc604003f0838e1263b837d85208c0000fa1d89f3017e1071c24c7706fb0a40aa6c837074b0311891c5f304,
0x5862805109d100be89c8000da606c593915551a090e3230c5a098c4828ee88bb4041e0249c8001842f81f10a231328832fa92c2747b9d6302002c58aaa8c2760913923104d8b4141d66048bb4041e0249c8005b0d90720f0,
0x49a6040014855c11c7bca43de038a40000fa1d89f2b71562a9809182d2000590b512ce1874b681d03506d9392720009cac03021f91a5519ce5e52624d2d24e4004ec5b043cc08000d22303babfa803a8d2c112724e400139,
0xfcb066d258156a38c080051cda1470001d0352a054134aa38002fa9744605f2580010b5f28aa85cf90a43e3794fee17bc97f90c1fea3045a1d4d280056ef0c558aa784da0740d41b639078148a8423043a87a8f45290151,
0x580aba5b0691181dc943db09a13961bdc4f2f758fbde1fc0009cb6a3022c60dc1c83b079472722720013907e5822dea1a314e40015b8aba86da1ea1221181bc752724e40003e87627cadc55d436064887528e000e18b4981,
0x6d03a06a0db1fc1f83da344e4be81d1185f82f87480085af945509d85cf91673e30db0be181815813bc6103e794fede4bfc7fa8b5180754e400034877982aba5b4ca3020016c3641fc6e4780aaa8c2740211862e758610f7,
0x7854716092236423045d149e6efde0122000e18b48fe0fc1ed60cda4b02ac5509d6d0b38740d40da694c0cef1fc0015bbc31562a9e13681d03506d8f02915084608b50f451dfbc09e617959a7b08c3f8000b216a259c30e9,
0x4a0b44910006027f0709185c42f91f9390003f8608ae602460910000b1511531fc1fc0009cc1510505a0bc188323a5b50fe16306d4741c2441f960cda16e27aa1afcb1631c78ae01d06e5388093ae3a4002b77862ac55543,
0x8c57d0be2306e400412a8751857c1354c4620a0c262caec6217022e8410780934a0009cb681829402c24554c2f1b211807c3726d08c11621c37a87a9435463d1f2d20006d8e45b04e40007d1141d89f1226c83709c8c3,
0x18694168231000c058191817c8fd8203a462000b4b011829411c2615fc5fab709b0d2231629a5000fc20e38423131dc18ae7d87ad578f92d2001b292224400091169244000b4c110fcaea6d1b9470da0740e3a8069475169,
0xb098490b641b93697f2871783548526c220160001a54701dd7f56e242000740d41b64e56c3641e05a4878c34a0c488780024244087abfa862bd531ea1845417f8c721e0004628758043c878000fa2283b13e34ad906e231,
0x8dd1bc2c00070c0e81d000244e08413814621603f07b9b40e8618c14a09846aae02603a8348775fe26c402c55f48e01d0001d14e46a8004683557d1180742f97e03a00150c4e8af54cb386106d5806046a80021eda060a50,
0xaae1e00007d1141d95b8fe1601600003a17027c2c382104e05440782fcbfc788b61d550cde2475704bc3e8c3182b818a8e8074001b2abb0d22303baba4962d83e88a27d50db258b5c491c62b045ce30e7e46c5a265636ca2,
0x9a02bca40d50015b9602fea87519533121523540007d0ec4f95b9696028e0582c14c22317f56e0f0001b28e11c8c05280580f01f95d4da3728e02c00056ef0d1c0b0784ae84608b10e1bd43abba286eaac3bf132f001f4f3,
0x57629144b505541146a00016d50c3c00070c1602c0000b0e08413810f03543f07b5833692c238a875184e8af6d0a99670e81a839036b123022a560058000adc6aa38160b053088c5fd5b86a8006d03a06a0db272354462c1,
0x5fc986c78b01b60003e87627cadc3c2c11195b97f3034c22c06a8006ca3906a0d50fcae9700b70f162c6a00056ef0c3c3c2574230458870dea1d5dd6d3754504cab377e119e027b1aa0003e88a0ecadc3c2ba3f823058544,
0xb049e8d6815001225fa80c7e8054aeb8c7e2e2c1d00c000131e5bfa834e1c4883a0740007483a6d41620dc1c83b0786a3827023546d87e5833685b89e16c1e2c5afc5c031c788e81c85c13890b3a80e8002b70f0b044656e,
0xe96d8e69d81a6603be77a1300abc077e920bda4c788f16574c435c05400015944681de4c4776f15e224c4b26140a8005e6bd86b84c000232765351a69357997d490efde025d02a6893e27d11a10421ad4a042881d000,
0x34e1f44507610c2495b3c77862b4553c202b1d63b4778f12baab041122161818e619ac116c8c21bcb55878a202a0006d0580b00003488c690d29b49a0122002765351a69351caf22fa6b52428c2981600001560669073015,
0x95c1047d0d4a6b3b1b5ad91302986f37b88ec3dbd448139124afd826b0194358d40001a44609195b3104b9ae5a8d00f611d1a80016e0691194896dcad6081302c3c478b2ba621ae18e001261852f6969241530b00005a896,
0x4dc241b48775f633570a6d1e0350003c71a8350000d46fc1f43f2bd1582945cb7d1aa261372fb9d61a43bcad1a80025d3e76f6f99bd3e43c4f8c7d2851aa0015b37c88c2b0568aa57a2404507612431e3ad8f8ec3363bc78,
0xee24c528b9183514e199b6b03e4f70092468706d8001582b55eaba1141d84908c57742c530c25a270c5119b6b0114210f95147347a0db000031e40151a90543388682caf60bc181582945cc1956cdf83f37d1aa2605dcad,
0x6fc1f43f2bd5742b0528b9176df46a8e8000ad8560ad57aae9190901141d84908c19b3b16cabb8e03784c0a68e31ce3a0dc1d070ccd8e80000313d041690d607c9cd00240d0d0e80002705730f1b8000060db56c1f4a02bd,
0x1d08710152222847d089cd1962617e0ea1d2000b61e22163f8005220e26207d1bb6c6688750000ee24e56d2211ebfc730d35c0b9d890c81dc3a0959e22163a40000c01248d0e0e8000d94708e01b636c000db1d036c000e8,
0x1a8000060db70419c4338157a2b0528b956cdf83f07b6fa3a4608d51302ee56a6e464241bc8775f633570b785423c8783124daddc8a10b6ec7706d8001fc024010041d2fadc03ea6fefa41dbe81d2000060e9a074e5410ee,
0x118b70748000fa2283b0921b6d9074ab89d6b705db051cc36c00069118b6e568e61ca3358809e410f15e224c2f65d9240e9000f0c56bc2120b703488c410b6e56bc5608f102624c30a5ed2434477e105e02631b60006a0db,
0x5b72b4668db1582945ccba58af9df310f242f91f1d5945010425aa91b6000352d04ca1ce330f45d91964446390f18a432e54fc93d241752420003e88a5a043c000db1d236c000bb15a2791fadb1cc39466b101d40015f890,
0x1208d1042d92420003e88a0ec24a575560823e896848242bec912650d2ae04c0bb52163ccd5922523d8df1210004b07c894244000568aa12163d042d96d63369acec1b2c3d26a392b8531241210003a8482dc0d22303b893,
0x468afc462d91be9b4670cd60a484003c71b71d470c4b8ed13226c7789d1e0908db000484560a5172bec6d10f26140d70a3f1202ec908000d22303b89395b3117019aab28a02084b5524c00007621e43c001216d03697d8ad,
0x5462102235f29000127a512b44f80000c120da4728cd1bcc40ffa6d8183d46fc0b473028a6c095e01ec352484805d09c800018da0908bb15a2796023f97424c6fa6d4223347caeb4cb18820c662bd19561c6326000006090,
0x47eae25d5036fc37dbea114dc0180180812a74c9c800018241709484da37c782fb298000670cd60a5200008c0ee24e56cba7cef989c89e27c5203dbe4072f8eaca2809619554939001300352d012a901328732c6104202cb,
0x815024c08000181306f8f24dac146617e0004a47b04f4fa3e8969bd2720016da4c2ec4c00047f709141d7c80707145d74818a4eb6414831b70543388686505a19c3482f0621ac192602b0528b927236c0000c2725305d89e,
0x1b000403b0f5e6bb04a8ef38e870839850000316e069118b6e568de6092806f988000030c2b0319837a502151e236003af35d83bd0121c20e6140000c09837c794a060a3b4c28000185f9818cc1bc7fd36b0f81836205aec,
0x1bd280dd000018bed7e0f01db280dc800018b5e508df2ad2806f2db1188fd2695c34a000560ad468afe5088c2acb012695c3100003e88a0ec2496b9851582945cad030a0000618830a2ec5689e47eb6c660de940854788df,
0x6083306f97e372060df0000186040c01934ac0c661b91e23610e2f31de6040000c5ec3bd0121b0066e40000c0983c87721c34a000061855bc620d287e5b66e97d9b91e43c05321694162076af85b81a03bcad30a000060df,
0x300c80e3fe8c40000c43886803a080000304623f5b8260c08bd1e2361798ef3f8809008073020000600301a038e821a0027f00000c4da6e40c1b90000302617e1e43b80c0194385f8000ac15a2a8c0adc0d223256adb,
0x5f81de569be0008d2708bb0d224d7e2e91946040007d1141d8492d737c5f8528b921e5f80017e1768fd6d8cc1bc6e5188df6083c46c2085e63bcbf0002fcc0c660de37260518a381e2361042f31de5f8002dc6081a656a38,
0x6fab6dbd8cc6f48c5369e30308e00000c9425591c2db498330ad4f74629b55f8690ee06052cc03c72c44a8121ec7811c0001188fd2695c470000062fb6c83c87807e302294c38d637d6210da110306f8002f80d0ba4652dc,
0x45012d22800942f25e51be6d33844f0935d2996310418cc57a32ac38c69140008c47e5712924a2ea6f8000ac15a2a95fb0511822c792c05f02988f9e0310000560ad468614001852fcb78c41be1be8e0bf0000188e1bf07e,
0x6fc1f9beb694dc2784a9d32fc000062d70fc6157d8f04226047c8a5481621748ca5f82605dcad5921dcb29634a491c004a137cda45d89e57074c3b8955886f8002456fc1f9f22346fb385f18bb6f624dbd22c1f0aa15385e,
0x180b013a24444318160000182b0568aab1e33187c0a817031008083820b013a24444318df0005ae1f4c2aa15f66200000c2fd054338868650596f4338690621ac1948ef9c6fa6d422330030031f2020c43e648a2945c9be,
0x82f1d625c168ed13226c158ef13a3c1881b43656f07d1141d84955695c4d0208fa25a12204c6937c706338cc8d0a2c4aa4512e294878db000c0c5da3f570a76620690ba18932a6353815d228000180b0a2003010804e0800,
0x8fee12280e61a7201c1c515fd206290ba15b209b223f0f6b801c97e14a304c39ad29e6515585353e3d99832f21653c002c00ee24d73c622fc1063314f8cab0e3197e00099422842244978a797e0010c5e444a1642c46d97e,
0x302ba46425022842c0c2083c83580e9044b000006211006020eaa1a03c9400000c37c35c762e742b1880080748b6352385a0a6aa125800072a787a84d38e9a631c668ca91c001ac3189953405d48a000064a05d2320df000,
0x24ec789e1b8054c747b2770e6bb5358d0aa40b512a262629600005a072a78940f509acad348d024e6d01482d44c894989b400092d2c0d71e0b9d22d8d0b40e54f0fd1ea7540e9044960002d0535501680000e03c75536000,
0x60528114216061041e41ac03d0385a000030df2151ae0047b80701016ac69b148a6b1341f708249c0b31e2786e01531d1ec9dc39aed4d6342a902d44a8989882d0009623124548e1682d0003ee42c0b1b43626b134041,
0x1742d83b8934963b41685a1ae3c098a1a4100047b8071debdc399b4216cd49e004b1a754d8a4535803d3412763a4a414a6baa40a4001e440e03cda000368cd4d8a45358011341d524e03d8e9290529aea913c00045136131,
0xa060ee93c000030168930e2b3c2d2161ae3b1042152283dcb603b6603e8743c51eca11e229f794509e03c90eaefd16a2e28e16800006006438e92750b4000df0ec410450b60fa0083a0eab6124c6b1b182d0000311a2c0,
0x69a67ac6a6a318115329b4000754f480429e0003e8866c8aec5688c5741680000c6cabfde306710c53d6bade7821f83d9850522945c8c1a72a087713c28e1685b2fe1da3425030c1ae0a40015b2d093ca38000184c50e009,
0x1c1201c1c5190314a411b470419df4b817d0e01bf87b1cc34cbf0a51723041d9b40002b056abf44a0004623f5802b0dc0005761a446077126ae85d0ad5f839869ae05ce3110412629e06cda0a5a8ab28399b40007687a907,
0x370895b22fc368a856f0e348e2945c8c1496e09f4b817d0e001db7f0520015d8775a2b2839a4b0008d1600ba16c1a449a2645c8200ca6c48e000620ec1dabad170000186f87620842a4980394f664049130008fee122808f,
0x1b09c53880029e790092720000888eaf71deb9d062451ed636511954e20000612424c768a780401c7950a8124b00023f88f1c039869c80410b9e4092424d208ed0f520e6d0209896ae91c002654bc114da000052fadf505a,
0x4cb1963317e0001f44507610c249b2abba8a3686c869118c115d0ba15a2d887a474b09c5388004e23c4652e94e2000062084343dc038084e40888eaf71de9c6501048d91b63746f9449dcca841928994963266504fd38800,
0xdc4510421c43a4484987159e1b80000c6d0b015f8da1be1a43b8931742d9b2aff2fc6f9749311943210421a4a0358770072233e5392ed044410661310011fdc24501cc34e403838a2bae40c528c5208bf0840f6b1835463,
0xdc0005c09f0520a4000294e26e11293114a2e460a4b70419dc082d7d6e01f537f7d20edf40290000317f86e5bc37d415391dc4f0dd02d42cbf84987100c00c8f8b659e7490e11205a0000608f1cc34d7f2e06242d86f8ee,
0x13c2daad90f14b27923a5827e1680013f1e23297493f0000310421a1ee01c042720444757b8ef27e36173a0c48a3da5127732a10d4c93f000030df1048d91b63746f9449dcca841928994963266504fc9f8001186e15d886,
0x90258c6f8ee9045f95c3e40f6f8c1cd593ec18e9b8374880dc0009343a8208a12629e5f80000c974bedb22fc310b78790f0194d94c086714a61d748d6b108450da160304fc0007d1141d8430920b4d955daba1b21a45d0ad,
0x6e000988a517292dc10677020b46d0d9542e016f5036fe380a7a0824c0b4002ff05a0dc168000180dd6f0df0c64f049ab8b108450da160300dc001be5d24f06513c000358773120c60023f88f12039869c8016c4f970312,
0x1de0cd7b85a00049083b2d0b40016cad71200dc0006e0b48949fbe77cc0b41680005a2795d2bf6d2e08528b9198379c08371b4a85c02dea06dfc70090410498f480900881016800018bfc482de1be18cdd26d03086d01003,
0x272910998000188209210326641cfe01c40441c0000c940854ba0f700e0cc112041ea41d35845272910838009441149ca864ca104b1800709140cdb838a29ea290942780000600301080498800018c19650c50b48210d0e0,
0x48811c35a432c44cc0010718a4cdccb982fc5d0c400e30241c0000c402808039880010307a80d8167a0f0c0a1fa3da04a445e211c46a6b3020000632643c4b8bf0000192810a9740023dc038333e70307ac0b81502535845,
0x86d8e2026266001be4468e2371bdc478e670dbd4488e91252e85a278e6e3ca4d2b8920b19331de62083c0c81702a049817327f1cc0f11945f8838000192810a8d8066bb4c0800018be17b97411a0cd3e2154027f0cfd57,
0x266168b18f62781680000c278804009c93940589e0000190307ac0b815024c0a150024f0e511c2780000700d3c26040035069e654b18000023dd358f63927280b13c000c3c2d0bd0b4001c24501c2381c1c5141062229103,
0x5fc19c660de2621a82d0005bcb84481070000306fa6d0d5284ae2524945d4350000191fdc245012095a403838a286e40c521f044a4106a5e21c4af2670821a80007610c249b2ad11b43645cd8f1980b09885a0b400083ac4,
0xb4ae9b486710d2b512abf6f21dc5cb7820e4cc660de1b437c98a6d0c61a90d914216014ee05a000031b22fb5423c87828230e2f5bbb7654042ca621166a022c41e05f048c998001181f8458378e01682d0000b441c6d365,
0x3893ad2695f0f86f83e0008ea3686cc4b8ecc0e2644d8ee336274780584c4a215f4f457c00109a5f6093d0653880016e03a1ccc0cdf0005b0b647395e0001a4464ad2280004636b1ccc0c6d03a2134bec127a0ca1a80000c,
0x48e00279b60364874002744e6194d904353c57c0007c6d4b04480e11181f845ad95b8ade383c31582aa38bc257b1cc3b4744ba7103e00016a69d1a08a0ecad9e1b7c88c2aa943c222857a3837b88f1c5bd4488e71263a25d,
0x10a23569247270c0c660de4da4c6502f70303bd0d938000030792f38d835a36c6e8de9cc7d12d270e65cc22b0546f4030054364e00000c42cc940313837a4e0004751b436625d8f8ed132268cc8ef138161318f051286a7a,
0x99a0e52c00001839c670ea62105472c165c10606fc194da3a8002fc9743c4652e94a00003688e502295692c212a8ac0000c5822303f08b47e6e1b5837a28f0dbe4461582a83b0901e2efde137b88ee6de037a89097624a1d,
0xfadf55093e1d5385b58a52ae39c788ca5bc3c8c32539ef0560b418832845fc00601074c4aa6e60ec246b1380001a43ba2b4a0f9dbdbe66f4f91f18ea5bc37d2c2db4706e8750000190543dc1683106508a2c1f0a9d541b0,
0x158369822710004e04c0a6176b044607e1160dd5bc701582aa38c738e88e03b2a120e9c65095c4a4928ba9380013ac90c1583305a0c271000b492e88d9e93cdb027a0c812c21a935162711c0000184e05d0ad13cadd1fb7e,
0xa5f3cc3204b5229f00008f4e22e856ab647e1f5712bd1cc394668c15febf06c9313107b8022750009c44607e47edacaf0ac1ccbf9818da4e20015d369704399c0aff700fadbfbea7d2fa138a3414a2e46083b4e20015b2d8,
0x14c2ec612561fc3f80000c50e1f8c2a34574da45c8fe19a024022021fc0015b3c36f9118563c257a2283b1142bd1c1bdc478e2dea244738931d12ea7c6cab446d0d9144c0c669313107347a8f45141149ca9150e00042909,
0x5fec40020da70028d8237f172304b62890002b238c738e89d5b58e65fcc0c6d2870001a44626344a1044527a4ea0007f36a11e3844c0bb6cab044607e1160dd5bc707862b238bc257b1cc3b4744ba7113e0bd1fc0013a898,
0x1b0820fca3151c0023f88f90120641289512001448ad16c8fd710e61ca3358828900095944a89000a243f185468f51b48a5172305c10e619ae057fafc1b2e00c437f0085b1448005b11c143a3f7a8da665b821cc334c4381,
0x1b0038fca8e0013342c84e99ea8c0008c1166e15db6b0ec215c125d9e93cdc0a7b4f412c328434c8a3202c640cc25e034638c501e0428e1b4365c03035eebd5bf8cc1de360a79314107e40f28e000bf8660ed5ee4c57a8ef,
0xa39533d444a2283b0854ba9ed51a756d73ccd928e000230459b8576dac3b0854bb3cd3d9b254c001473d46d2896658cc1141d8429314ba9ed51a754f4104218654c8a3202c640cd01a31af75eb18877c074106220436b,
0x41086877af711c4448eaf829e3604bb0c58c28d6b0000192810a8d8618bd45191123ab18a789759c00266acc1eb328c408e1debdd6680099ea7829acc000bfd820da5840012ea7b4c8a8c20a7a57c000564718e71d14728e,
0x5be0016f8a517243d6f800018b096f8f119528174b9911ce617b8f2058c199321e26cb7c002534925d972000018afc4508557cb0966ad6700dfd6eca04d882077af75f02396f8001b06617a88e4caa1820add00003167231,
0x18bf076aef30f4e46c0d67012810437f4d8bd00000c1de34104131310010071e7940dfc6bb80618bbc002a1504bb80000c5ea3606b4a0410065362e6000b5e3828e47eae1ea3690d21ddc10cc1bce0498ae42b7284452df,
0xb1b2809398c732879cc2d6000031b28da1b2bd1710f119528174b9911ce617b8d12620b18332643c4d97c8005c856d241762e49317a0005be1f43f185468b79ea36914a2e460b82702bb977adf000bd06d0dea72bbd77800,
0x304510f5f22155f2c65ac3c4652e911cb7637c6e8db1b1738cc1bcb9166ca05ee56ca5b991e4d05cc02c24e8795f0005ba1002b2625ba0013ba78086120d929d5ba000064cb5c4331722d659a56ca58da32ab75a082c,
0x3042d0db333c83580100f3ea7d4000035a6b4c002e25cc3b566800018d96a02a11c63b5732084d88540390d664af8000194d89b0002d75701a43b94728e0015f0a521f284a395a4a651c002c257c4f9b44a12ea56d24abe,
0x47e51ca380028e1f56f2be0d21dcfa8da1bed943dad65feb34651470000317486d5a68590881843635973ae3198b58002fc3ea7d4002bb580e08528c1702bb9712ef57c000060690eeaf83dacd5423c4650f25d2b4d0b211,
0x552aa0240630001a43bad63ea000061f558029431a505c601802a1b0c6001282f80d09400000c5be9b0ee10b21c84571800018858b810e5be0016088c0fc8fc1ba8e51c0014747051c0004fa8973651d5f0005be2e8568b6,
0x8a237898988903148024824f44b44a02a37a0150d8df5c20b01500057cda8478630c60003189e5822303f23f54c0de3a4708e71c43180051c2e8568b656e8fc3eade5423c8783655fe32831be77ccf91f19f5580296ac9b2,
0x6d2218730cd57a8957fb6b5f82e460ab61b43644987b5e0b5439a8e000f200a8150013d279a7b488190fa800019280bf3997305f8004a22729e9318412ea0016f4a12b8929291751280000647f7091411925612052240383,
0x14a3047ebe76f6f99bd3e47c6a147d1db3ca03c7e8005f839869ae030e3b95f2bb0ce1ed718731d0b58b61bb3283f5558fd000b5438ad66b2d8cd12e3000104219ad4c0b58000690ee24d73ad51903a10416c032af8002ba,
0x3186aef000031872e6000032792e300003114a2900003113a2700003100a01000031962be000031012020000310da1b0000310e21c0000318128e0000319d1bb000032121940000543708f51c2e856ab66fc1f5beabd,
0x310d21a00003269b13000030d19a3000030ff9ff000031102200000318030000003276b110000319cb0e0000311122200003108a110000319db0d000032873070000310aa150000310b21600003191b020000318c2f9,
0x1582e487b1900033076aec1b06e58c2830000314180c00003092925000030c0180000030bf97f00003123246000030190320000311f23e0000303a07400003136a6d0000325031800003146a8d00003294b150000317eafd,
0x19837898b1a63a0018d0f1194c61850bd62c3bcc421b3020158d00063ac685e8ef62cc68004ec5c2c780031b22c8680080739ec740021539a0058d8000e8621040bd008458f731a0002283b092268b7141b051e2bd879301,
0x42286c0c32300001802a1b644000560b95a15990b1507740191d0f2640000660de262c618d11622b599809e11e4390029a64363598d00060a3306f131634c046d1ba22d599042ec1acc7c000b9168c698d0009c2da45c8b4,
0x116c758e8002e0858a81ed02ec7c0011622b598f0af26443598e80060a1d0768d66281d000319634c680031a6fc6151a37d1729b98d00063cc7445b1f1e2329850bd634c2190301b1e3c86b2f6644c8c0411f3c0c6800216,
0xabcc74001a622c4550d0010107418d800636854041a60003686fd5e1943218c1163f88210d0ee1ac004044ac38c7407b10822ad49a59a66d263cc7800634be8560aa30ac056c8741e2328790e463ec767088a124bd98d000,
0x1141d8490f21c81318c8007cec64dc2c044a2e55c3e66fcf91bebe36f6a15bd0fa3b6794f100f6320004c0a617663cc78006342d4613014693b0c7b1d34c4598f8f1195578c78006373850408a0ec3b86b2f263e000760c8,
0x64a002799a863e10cd6a9c6400025727378aef1e23bb4ae964b7b1f0008208b12442a738009160003b4681315d8c8c6c31a000c6452b015802283b092268130770f260a3b4681315d8c8c6c319000c657d0ac154c0560074,
0xc66858b56028d1602b81141d8490aa268130770f2634da4439161d83219132361400c040a0648762213be24805dde9a50349b5904748e71c6382078871122285364a100d9a9c2504580005335b2b829800b04a314a84d,
0x5a0364c7d66630698788d817ac503a00031e3c46555e31e001808e431f63c3a0ed17ac6c3a000184c758d98f000f22253c731edac8b1160004585d0ad570be9bf07d7cedf5603e66f6295f237a7c6a147d1db3ca78807916,
0x16a1f845a3f370c0c550761256089a04c35a14d764ae4e6c7de28451ecef5e23be49ac20be8c8488cc41e8f74860f40030005c652128740e80008b3655774c04c0a61761f8458749d8c7980876172b443a0000e82b05cafa,
0x1f2734298000ec24aad1340983b90412420673829800576dade444a1cc34de383d51d42c5aac00fa2283b2b81545a6c10500a817d3983d000fce1d15d314fc61e43d07a2e856ab86fc1f5beac014a2d46a83d000241b4d0b,
0x1a6241840c27b4320403d94102e4512ca0ecb0dec1037ae735488f9268002250535b84598f2e130a8d06d0b55f614c0008a0ec2489a11600039869890610da45a8c27b432045b03100f6451053586dc5ec3707aedbd48b6e,
0xa60f40005351d42c611eb214200030031f22f8618a257cabd48a3419a1047a04a6d2c0ce708b9d805c11a7db0234ce5a0732a2a9b2853000260530bb0a614c00053a609583f08b10e4d0144ec63c8c981892a8a14c000e6,
0xc464119a563c0f4000e61a6830d28001e840948b4708463c0044a268b718f116268000730d36d221c8d134586408e69ce00c08d061340002488c9ce002408f6ac81664d0002bb16ab003e919570738550013da14c0003d,
0x172ae17db7e6fa9b84a9341b23796d874000c618a0d82680003e88a0ec4595c0ad60a3b58c0d85e6bb068074000e183a3f08393adc24c7706fb01e83d0000f61299405ca3a85853184200618a22548d09a2ba23463ce69ce,
0x1e2c60769a50e8000d28ab47eae16d87d1c8b80d2800580228491165ecb6c79087378c0c4f1a50001d078b181da6943a00034a2b0528b947e43d6dae01c8694002c00fa22849116570bd8568f260669400074370b01128a5,
0x568881a80073b1589e973843080db22a04a4d0000ed42a4d07b8bd4860ccb124d4940d41b2524881d8228424d60d40044a1626cd6e11663cb84c28da5f66cc000ed42a4d0008070102f4e79b3000aedb5c4a1642c43a28e,
0x27a000788ca630858a80ed00c00c7cb696169103f08717a594e99e049427079ac639240c7980051cc15f9c3a130574c53f18790f4d9b65a601f84588706b3b18f2d90ec364662ca5a285498af1058004038ef268c08e2937,
0x27a3c46531842c540768036d21f8458871e65cc4a9ef23e08cd98d9b1ed90558f3000bd8790d13f49b4051b3000c2c5e9ef3ac47c1189c6c8b186c9035ec7e879173000fce1d0982ba629f8c3c1e70f4798005b83908b2e1,
0x4945c91500027858c7b20c0003c58c2162a03b46c8e200d63db20b0616be44c8bf474724001735c2b643b0d9594b458c21517233c0080701163d7882c1de4d1811c526e0ad111340003c58c0ed1b363db20ac2e6002250b1,
0x9e6acd5205126e0010637c88c371bdc4706670dbd44832a6762482625c000130f64ee9ac218260000989726494449c949b504c0009722226e4b8000f50089ac949bd36a098130006046d89712e000c701292e4448880024d,
0x5b24646c9fa4300043a0000e82dc520b806a0d4000351e6d955d0e418a1f84588726872570ad90ec2486caca630854678011ee01c042f10587e8921f1a888a89709926e70da84aeb02594228410a29111b02f06a000ca99f,
0x23e08000218232da0818ab206000721166d02ac818ed1b2da5b207e36c0010c032028040689dc5ca08c819f9206001b2abb1c83145b8a4170ae83f0872341d0789501e67e90c1021b23897412e000040f09de0363cc002e1,
0x6064ec559021f6b94100002f0bd80311f3c247c001fa3f2040119e12760003b092232bd8fd0d11e840abacae1f684c018f94ce1112f1286423189da201f6000051e11ec015a79e31f63ec001031e45e10b8060160817b1e1,
0x1e2328a80200400007d82016e278d28ed2063c8bc21700c00c048023a671c4a820000290d28ed1f63907917842e02405af6124b0055ab84584307d8004300c88c8ef580be4540fb0006d8100ed6d21f84588723447c790d1,
0x630855bd4481391cc678011ee02224c740587e8f325d0369ec1319f238d40f08f604c000418890e00f61b3ee8370ddf6c1c83afb20f41f8710e4100200000d61299405c08010000040a38590b85760800012e8942c85893d,
0x7a81f84588756ef0c558aa7840d68a3bf7808767984408c6c952035000b718f2d99d963c3b0d9198b490a9311b80cc039f01300d400365576390628b71482e1ea07e11621d5b9346f9118e4ae15b21da380d96f711d65471,
0x43b3cc22046364a90448005b93b062874106000590b85761c0000261642c41a8260000d5b58f1194c610b1501da00c1eac1a802797007d97cadceb0aa06a0003f08b10e8fe8a3c3156efde12c07801d90ea5d07a0005b8a4,
0x83d07e1c4390e0da81342525c6505882e112dac788ca07a5416089e1f61f4862c015640ea00f21da5e10ba2c012098002e01da0c8688ef5cc40c002b7a285464d24c1f60005b8a47a81f84588756ef0c553c2107451dfbc0,
0x42c5407691f15a8fd7d2db1b2470002c10fc22d1f9b82e62ac553013da3c88f2f623e0004c0a6176b043f2b71562a980cec1e43c0651786140180189c64847000365a603903f30156e2b04480086cfba0dc377db0720ebec,
0x4fe470000c21766991a31d9d84b8003655774c06107e34cb606c91f0004728591f16ac04720f21e0b718c2161dac740454058022d1faf6154478f691c000d955d8e418a30980d5e34c2b06eafa23e0004491c6d63c465318,
0x4ba6c93d92e0002985dac10fc22c43ab77862ac553c26033b28a3bf7813ccd927b0881195211f000471b550b23e2d58092e5801f445076570b60554701b46e86fc715c485a398871f20223a1ed4bb3d08f27bb04bd8d685b,
0x5714a09a0890013dd26134000d955dd301c83145307e603578560b91e243d8f11f0002248f88900047db592e5823ec5d0ad0fabe9603e714a2d1f33e47c7565429b2090aa08f8000fc22c43a3f371451e187677ef09e04f3,
0x6dc718e8006276000554718e71d27998c23e1d884159394288008023be4200025d9e89ed4886423e001b2abba602985d87e1164556c0d91b4c045cad1210778e500a0028680500011247c5ab011c83c16e0caabcb009707d,
0x9616d48a4007e54d2480a000308530bb468b62764701b437d8ed5e3f8421711345c85608400011621c8a9082764f50d0194220187c9ca2b20087a0a23bea454a0b30b8a4c84000002020e813d0001d887ac4144dc5b836f,
0xb616c0005ba60ae89505b0001f843ad81b4da03b2ca14c4a9818e605016c003007e70e81715d314651f8c3c84b0f48e0896d542c050b56024216007d1141d95c2d81554a2380da49a4d2388878e71d279a5d9e89eec1064,
0x7aedbd48b6e1f2734080005e6bd6ad0ee066f61913317ae2a94928f33242000196254c0e760df1a6c2c6410831e468e71cd27a04011a0b020000f590a00c02059a0a5f23b8840001cc39466af1112001b2abb184200618a2,
0x8790f52203f2a69240800018420051010020000082e21cc39466adc2102ed1a2d85c88a8b50100004a97323416732e7630f2100003f08b10eb604481005c2985d9946070946d4ec1be34d85bda190f6484076586dc5ec370,
0x5c40c720f2a80bd87680b42e0980002670c029f841c9d6e1263b6a706fb2858100200002d8b5020040000106d614d600e60fa2283b2e2570b60438aaa511c2c124d8e25f639c749e69753d86409619548a730a24621d18a,
0x1b8798080000201bc13386014fc20e4eb70931db52e2706fb2858e61ca335b5adc184200618a206a4205da345b0b911516a014002982ba2540d40041b0e0f520e41d6d42dc4f0b683caedb58351e23287dc252a01f436994,
0x374bf81a8006d0c0c3b0de4bac60fa974306924130005fafac720c5700fa9bfbe97d00405803b17e098789c92a0be48d0e21e6860080005b21d06c9e642a02013000b1eda0080f13923b4a8119430040002d90e837866131,
0x3780fc0003f2347a07caaa5581841f80042c9847c8615580fc0007d1141d95bd14786efde13c09e6974d927b06a0005b8a45821f845ab7020fcc170ac772574ca3f184a0d56c8f12e6c617f0ed020002384718e71d0130e4,
0xc01c3ce8010051822f28c16c002b4a38118d484b4e098033053000e040836b1e23281aac007e6e16089e16cb3c080005fafac723807d4dfdf4be807eb044f0b62060fc0007e1168fe8a3c3160efde13c09e60fc4f0b6,
0x8d51ac13000a3814e8a1b277f3cde0053000b66384718e71d2798640961d02989c10e1d9708f2360fe1a69905e268c6b053000975692640cc21c002f95689743b2e10a63587a99034614c000f019e375708dc0ecad12e874,
0x8690661a85b04cdac1eacf5822780800016e2916087e116adde18ab154f082982e130ee4ca42504c098000265b23c465211630540030031da74d8589c04c002384718e71d0130f21e0495fc2114da924034672dac9234239,
0x5c2e85299484a858bfa6d00c00d702eb1a274db88956e09ba1f9871ac040001031e450dfc10c3aeaf87c54f7aa6401e8007020fc174be44a294ca42563085876806006b80e90f221650c130000210c458c1686505e0c433,
0x3649ec1f80004c0b8971946d309476b1804c0017ebeb1c8e01f537f7d2fa03cac06063b58c2182320980036a020040000100deb045b89e16cdac788ca06a5416002686305855c3282f0615bc33869065bf06d86adf42d83d,
0x7d01e5602341141d95c2d88e03646d4716071cc664741b93cd2e9b14f6ab0320740003c46515004c2d8de03f58030c6085305c294ca4256303b5700e41e54e4130005fa40c720530001f445076571451e1bbf784f0279a5d,
0x7d03cd1a0c31822941d8f3000ae16c0ac44b1c0dd0cc1141da388dc10f1cc334749453cc229b15583cc0007e1168fcdc2d80ed1c238c738e93cd2ea7b096990330871da3657f0bf000c617a8d810e0017ebeb700fa9bfbe9,
0x7d4dfdf4be80f2b009787d15eb61778cc2060003a02e3290945fb691dac610a8d800201c040f30440880002246830c52b0c62434011000570b60562253743303b0dc61821c5191139e7a04d02229e088003eb700fa9bfbe9,
0x6306e876ad90440021b3ee8370ddf6c1c83afb20f438872040080000202c85c09f702dac11010000098110b6378b887690305c2e85699425f094608a56303608430c624340110007d6e01f537f7d20edf4108000bf5f5b80,
0x1940d65f26d580895bf0d1168be9be9436f6de81100014c2ed6087e56e2ac553011e0858030083c07b4118260000885d8ba15adad5bafa1e20d5f3a16580f98030a57c86fceebe31f4a14110005821f95b8ac602390782fe,
0x2162d60b30182f060790f08332b1fc21600c3e5921c61663d149a913841708c0006d64b87883f630b00768c3182b818b8f2230000610bb1306998e8265f4b64c290b0003786cafe04c001b502282d05e0c41904cdac970f1,
0x1dc0250e023000e0485b6b17e2fc000bf1742b51fab85f4b883ebe71983b5603e626230452be43dcf8c7d28517e0005fae21da3cd8c2151b00208e0c3182294f73120083bc6818817e00180a341beb608e00023030853098,
0x1e0844118000444605fc3116a25a193018670d21a8236d6b003eab85b037d8c2161903e5852402a659124822000308530bb468472af2167b4018018f9010f64118aa166b19ec3d75227094985c046000e99ed1452b0119ec,
0x5f4df5bdb7a3b68b0048230002985d8985821f88aab7156c04790f04220187c9ca3c21e80101e4281e8000236d64b81aac197cb01128ba14abe9f3be67c8f8d428fa3ba7a4078230002985dac10fc4555b9de158019808e4,
0x14c2ec3d0bf1862b08416c5f4bf8020cc3fe1e8003014684716c0da5fc9b4660bf0001e9808c30184203d0001c83c8784ac7f0af03d0006d408e18c1686505e19c3486a1e9b592e1e20d560cbe422b01128ba6fc0185a0a5,
0x6dea5148b7009a171b8a5f0f4000790f0958fe2af21100cc90e30aa166db96336f6e2dc03d0007021e9b580c17e30c608ac14a420b623f5f4011711ff198030002c017e1f456ab817e0001fac01863045280c210030000c2,
0x328fc61e42587a088880230182d60b09660305c3d36b5801f44507607eae16c0aa8e037e38a114db1cc030cc8e8b8a7a25d22b6093da093261953980c000308530bb4681e88e2d8abc845368cc00c3e57106f22a729b70f4,
0xc0227dc403da3485481f5f26086007a000b84450762333cd2e9ed65a9ec7bbf855c6bc28a730f40016086f23422578b031a43b8784fb4260181180060e9b4ffae10061f4f5ab72bc2c06e0dd044001803f38740b8ae98a,
0x152284ee1db04802405a13664db46f02200008c3d0230001e85f07d6d03c8783f8400044ff0d203e284602e60f40005f8f73da7b00f81f000abaa80bf000adcaf37c1551c1bdc716f51ce3a09d5deb8c6e87a1e4085fc213,
0x1ca2cd7307a0007ad5f003046001b50e11ce339b58220440001102e17665160c250fc1bd5b8891588c981c161e106136c190440017ec16831064110231682ad5b87d0fc1ec862e15823c8780be042fe1000113fc3497cae6,
0x19cdac6109b10030c5107a05c2ecca23484a57880c1683106536a3e1e01e80025604c601789310de73670ce3202404002fd255058cb23483057a0c87a1e6da58186f1e4bc4bd0d20f400072ae35f22cc798001e037581aef,
0xd3ec770001be37581b0f1ca2cd7310b0007ac850231f22a8598cd196a456330b7aef69ec3d9202001f5c171b505970b037d433444be90461bdf41195c8cb4e716a2ce3d47a102494a314c34a2e417c30a42112000708e7,
0x4685783786f000224730d35c4c0c378da5fb05880c1823463e0c9d041201837800112bf60b418832404770890003b8668cb5c4c2c3791a7b463ce81d17b23e48ca91586f5dec0ee00042c79ae26061bc8d2f131e740690ee,
0x1bdb58e61a6b883f08b47e57a384718e71d27988916a30c60b815fae01f58e01b2421bfbea25629df48fa5f2fa1559ac0de001600764ba9ec25a640ccbd46c9a85fa2585529255c17c282771120006109b10030c5112a,
0x4685784488900022477416831064799ff196844030f938ca447a08900000c7a9cd1e8a45450451e60017f0264ac334c41311ea7347a291514114770007d705c700d91b505981bea19afa4c41317d03d4e6a961e811548889,
0x838e1263b837d80883d06f01800037bf38740b8ae98a328fc61e42587a225b58e65c41f845a3f370578568ac0ed1c181c711b51cd7f47486225a944f34bb0c93dc330961908fa402c854d2486f0003084d8a6176200618a2,
0x3c078b040f4000018083ac1bc000cc1bcb99778ef154addbf07d6fada1bd9ba1acde88daf33c802c03805414088000e418ac11b40f10fa540060d91c4ba0080006308608c80c000029c1415104041c300c014000063f0,
0x5de3cc003e71b2c610a8cf00201c042be5de7c4f80f515e2a15ba6f7cc1f5f22e57c6416ac9cc3c8254804cf1dc001820f2196cfc0480741a8640a0033b032c000eb1acbcc05a0d2f485c090cb000c610b0ed0debf055089,
0x1a24317e14322a000858322a0344062e65c03bc858001e233d7332e5de01057ab70fa431701e41de01d0b90b0003786637b42abbdbd00100e254e6105000390628ee1e6c60712e65d0ba868adf202000788cf5f8b98578e2,
0x5f24b8000070107c0958001bcded372156f425403ad23c8474928001c8b808fafc1e23b58c11f000f9c6cb7b7cc855bd3e400ef8cf19e4ab2401542a909047c000de19885d730ef230000720c5216364710f35f2b99740b0,
0x826bf20913d000364dd0cc58421c95a156d04746e0070fa9c96309a27a001721633061152213b0004b89591b29e4bc9d8322a0be47780c5c00c8000f119ecb97780415e7949d8000280490c12f0004ad0a92b000364710f3,
0x2322bd6321813401d391590004ac6cccb1c431076c115ccbf0684122e104e0a1580004f45d0ad286b617e0ed10e8548e90d00e790a88001b2b0843a1523a01d391430004f56c4110fada071ae63763400480741a8560a0ed,
0x1502c1652b75f81b5171730001e9823686308591700323c480ed1590005646194f25eb608620d1a03bd7312f0003646d0cc25ebbcf28af25e000acad80fa431b420d1c634173159000024021d92da0006c8da198da17787d,
0x630378768895f82b4448001c8314580b00003ba1291b3280b8858d91c44b879ae61a25c0bc10c02800d5b9da1602c00015923e3b8b98f31562255bae00fa3b8000ba15b2f85290f23e47c0011f6fcdf48f8001dc3cd8c12e,
0x3068f52983c078001b5022044000583655b62261291b3285b417022044000110ab56e430f2007230bf0788ee0440003d0221dc32d7e0af044000650ed2a042d0b8f21dc000448f10f42ad5bafc6fcdf4828ba14a49444800,
0x1820c8060000f4da0a8119018768710035cc5e06880c000564618c1064fcc568a576e5756510f7e2b801e03c0000f17e0f11dac601e0007ce364663e66308547893b1ee01d8806d7c890d391c37c6474cf99d4f011522174,
0x1b26e8662c2286da04389a0fa22847306588b91df1642ceef52d1722d6955ddbbc944668cacc4160000192d88221f60936882638e0a2e637634004a0d0780006c9ba198370190001c83140600c0000f21291b3280b8060c3,
0x6044d8991b51960011822d0ea1d40029f6a29e0208652c25291ba532d03cc002e42c65a0a58454a2910bb1714aa32c001435b0bf03e8ed6d0854438e300e435990b00005606083c160b617e07d1dada10a8e300e6ec1e000,
0x1deb9865800078fce1d0ba15a574c53f18790f4580c114a43c658b000032d6c2fc1da21d0a91d21a5b4f28cb000f9c6c8cc7ccc610a9310023dc039cf4869c88eaf5196df9f237d7c6dedbd0f308a4a47b2442e81d610c20,
0x442c9b280c5c42c0580001610948d9942da0b8658f31b2368661185de0040380815e864f22722180506189a5c87e96136839eb10b21671b0229df2f577a2392d1722d6955ddbbc944668cacc41600016c20d2183cc000d0,
0x21ea0970013000fac083807d4dfdf49057d0460002e221642c0010b5fabfc170ba1da6521288742a4448e94f216001f5b807d4dfdf4be820a42c858002a30948d9942da0b89790b00030c60879210294828007a82dc4f0b6,
0x468afd6c4cb1b43316110b236464ea94f43000c4d00100e73d630dc2160009e88742a4c48e80100e53c4b9cf58c0c88580016c04c098002164617eaff05c2e8568f119465212b1842c3b401aeb2405b4ea9e5026768608a5,
0x222474a7832000e008437f18253d1a2bf236b60878320640008c2fd5fe0b8788ed328c621290b00042d7eaff05c3b4ca42510ec610a87b22247400807010b60a78cc1be25c61b0f59c73c57097000fadc03ea6fefa5f4105,
0x8408bd8142884e0d8002fd5fe0b85d0ad97c3c4651942a10950aa161dab4d75897000040194252366508a82e0640008091f064000590b813ee040981300004db490b06404c00097146b144d0325fabfc170ed3290950a887,
0xda851758ca14600055ab70fab80790f04280f41e80007a3281e800196850788ee0ea000448360f0adc3eae01e43c1fc26d3ae3e1b03d53200d80043a05d2f8c51940fa8ae1e4265c13061e8f04868447ca4406c1d610946,
0x10d9f741b86efb60e41d7d907a0fc388722c1c141510404db52c116e2785b03212f0c60b4328310ce1a41986a16c1b425236650b682e0ea0f43d0a356e2be8451c1ea640e01da5cc7f88c8d65c00d80007d0f6b81408f2,
0x15adf97d37d7cededf337a7c8789f18fa5440f40003d574da45ab01468afcdd08a5b01e8720f242c1300192023c76a5603d0002e856afa07b50180ae014a43c1e8001bc330dd318262c045a8c16ca7b87d2a23306555583d,
0x6fc58c222a832a0ec0c8124342c0001e53c8024770006f4dedbeb7e2c6115590fa3d20640921a1600005a89660237c6d26d6468c40c0ef434c5800812166730518004d853d0d208030048779e462c2f04b80007ab065f0ba,
0x6021eaa00e41e4378663162629b459b230307646b1065d82c00036529e3906c8186022956510f20cb80ec8cc1786218b0ef160001710de1984c451b6512e3685030114a2c05e3161de6210400e12e0007737a160dee66b7d,
0x6478ed097000b608e4cb198368989b96462386b2f51600005d0ad5f425c580a020225c0010116ac043d0f2958404003651c83146cb0114a43d700cc5ca418c42011df2b18b0f1178d00770fa024a881d995202000580b5,
0x21025c002e23743786630142a4c45a8c114ae04f7108008bfcff88722221c0003d22e25c1e80012eb065f0ba15adf97d37d7cededf337a7c8795f18fa54425c00097574da45ab01468afc450b00f4390794ac5e6bd86b323,
0x21c0100200025c5a8966021e879216958ce0018023967200b802000e044baff1e23298c2161da00cdbaeb2402c1808f26703e9511973324065609700053ced0172263b85e35e202000608a550443d700b0000040608a5,
0x9583b4018f9010bfe188961554a2191d8866479202c92a6591248020006e86f3016302d4618c114a3c5c09085fe25c000875f4b60c288700021cdd0c360221c000ba15abe9f3be60052f9bf3e46faf8dbdaa26f43e8f1002,
0x2e794770fa178a898b19931a65d4e097000e04a79e914001043a463fe1e868cac10e00072108602294438005c437866131146e04a79e9140010ff8da210c045281000000960b6910e25d7d1851588958087a0203c98c216,
0x1b49b4438005f43786613102028c438c36021e8722110200005ac160f505d088a300004061b01238369088100002e856afa7cef984bcbe6fcf91bebe36f6a89bd0fa3ca25c0001010e2d60b3010f505c792114db2b1fc1da,
0x87b8608a0608c406f8bc4367b003810000c01f9c3a05d2b4ae98a328fc61e42587a0f5c14151040088811712eb05b481030a2b112b0111421c3d0e41e49b508cac7f0330409da1ac05d740ca42883c04802000b608e0cc,
0x3e504608a3000bf06f0871402004b3651b4788f71e902804801a031460000480440825c002e36202f04380007a040579ea2143dc608bf020000510c0620204000ba15a0401e8005c4b6c70817000398728cd5f8378c4131,
0x13a2ad8801f18028c004ba56e21c860a13ca404000b02022bc4e8ab3d41bc3d0074362c0004ba56e37843b7e310285be8046f6789bd1010002e856cbe974df86f37d310dec0237a3c42c0000810210948d99405c25c518af,
0xa516082b0de1be42cc413100886cf60072160016c0e10f43c8d82f25ec64c474a24f29e02b056000b90cc967944965de3bb2160017e0de1be36898a1b4da068e70f451ea48cc90600028db508f1610948d99412e0b8808af,
0x3d4434002b721646c860973c442c000a1180b98508003d4428038a9376809690c0008434f110b0003084d88025430c51800146ae9608b512c8d15fb0458a229df3bd216464e70011e87b54934a154158cd28f0ac000830aa,
0x2366504b82e0282bca081f182040002fc3c421c0a0a01007b84b0035fe8146d01400005c730e519a08c0b8000ac45086aba5822d44b0c257e201648a249cb9811801166464f68230002f851b6a1c2d945090b1562fc0f8f7,
0x186304f7056000c116110612c158002e21c239c6708f82d0620c81416a2ad5b87d5c03c8783f84da8008d823000c103d0f24dafe08da00028000730e519a041b508f1610948d99412e0b8808a115e2ac0f81000020408425,
0x3ca430580b512c07d630b320c0017fb813d2e01bf8b0000158830c3160158002346084060b4178310640a26d5b037c8300011eb096c1010002d4608ac11e7acb48f9262aca658410c017c3ea691600017e0de3104c402056,
0x3fe2a4022d24284742b00014242c5581f03e0000f8bf3d43dc0f800046398728cd020b042b4252366504b82e1662c06189a468afc80919154738f6801020000580b515407c580005f84186189a1448d1612c65c62cc59800,
0x7e1071c24c7706fb00800200005dc14151040408a01f0200000fac118426d648801868d15fa4e1143d14929108a15e5101f0002f851b6a1c239c672fd82d0620c81f1a4395738c90ac07c00056236851000040ac000851ea,
0x3e3b4760c85c4ba4298f21742b4bc2d302e0000f8d81acc617342505c6500f800004bd5769921941b57481f000bfd880e302e000ad95a4a60400038210a04c05000834e1c01002000080010020000283488c0ee0d9c3002,
0x4c400a0ab5f8adc3e87b5bc0e4361a9332a9c298000040c9508850640000102e15b2f8ca37e0fb095beaa10c63a81b0000040b8a399484a080000025fea84718da5c4bf0680ad82504e0a20d0125b4dd91b03e00001017,
0x4b0664400000ea46cb6a140ea000012163ae3e43780915e850bd2b72401f43daeb4cab781c84031664d3c0750002248d96d0ea1b0000020a6b98788ca4da46cb68755ce3596f07d232add6b9fa8e03d238a638e71d029800,
0x3e3b566af71e602c06000004031710cb07846cb68f31b4bd16f07d018000013d4582e08050b213e04d6f2bf040e057e8847000e5bf99e20a2240000227cb781c98636094e5b95a0b6208000023ac2bd5b87d21cb7d6f039,
0x84489e16c031b502206d054192fd86305a194188670d20cc350a61b0678d17f01d4652e92a05e0db9201007647c0820fa4655b9da156030000b20200817e80c0180000100c70402809ade942a84420da822b880b8cb,
0x5c5b017000008053e97d1636670c313532a5c00a0000080bae25423143e88a5ceb5d2454e8d85c94ea4c086134aaa795511bccac6e6af1b44d2c402e000010cb026b5c3eaa107846c7996d02e000010da5e8b783e813,
0x16e2e16080c000008064cd794f240536a5822785b02206c0c97ec318650ce1a4350b605c220f808c1713101f98c9e47a0030fa62cfcade1e0028001d93ae46c0f80053b2dc270170002c84f8205faa8df5bea014f500b80a,
0xf4ba4472f71a20b15f21e1ea49d31995598b7655851044001118183ae7c001817000009710135ae1f56f0e302e46c8620e1f0060ea94f1ea269eaa9d516128098004106ec768f8030bf0ea0781eaa74308510949880b800,
0x26a84720c50fa2296ba481b2bd0b92e74991b0aa8222365b4190f15d22397b8d15de0b0b0a1e45296c9382518c59931a241dc6547e128956088002c2186b45a00ee8da3463732e8de3d6511951f92ac1900000405c60b04,
0x20000083d4020000010b602004c112a11c93343e88a5ae922a70d92e4a75260f52aa07d54007030635019d4232040003827d2e05f43806fe0c88d9d51eb33a558610a212931032000a20ea0f599c1842884a4c40c800002,
0x56eb5c578de198bbc230001e00886603c01cfe0f88180780000f80900e060bd1d61ac2bc4aafc6123281e0004da8c40c1f1044000012a118a1f4452b75ae2bc6caef19e34574af711c04c000b213e0817ea6c7d6fa819010,
0x44f96f1861e43c129bf82b407e5085b1f01edea88296e1382300000432c234720fa4f96f1861e00f12991b218568b68534203297488e0daa04559573c816c7c3d510553c2703c0011c0664715cc7906b0182f414c00002,
0x2000001138894040000691181dc0600a0140000100a732e600836a5822785b036026bf61883c5b7056194168670d20c4358321183e88a10aadd6bb7c88d1c1bdc478e2dea244738931d25125d2523d9321271e86d405000,
0x75cec90c3c68b00f1780a60001a88509c000012bb5faa841a88508c000010b213e1c0102fd704fadc0bea700fa5bfbe820ab003e8855ae0fc6cae20e840c1e0000043ec3e93e580a84ab9340260000102e32909431810,
0x4f49ec3a04b1f410c328b615ea2d4da9c1343dcf4b0e1fe08000002018dac1e36a5823c46509e16c040234310270ca0ac3386905a1ac178310642713e5bcb00c30f215694dfc2b82b416c298f8012f565b97a32035973013,
0x20118588ab5801d81a84e11a0f13995f4e82784e1af5f2bdc768e2606bcc6b010000008948f62729e87d12d37a0f00001054c2c4080000042c84f870040bf5c13eb1b2369c0bea5bce01f487610adfdf44f44ba0fe79905,
0x8e2dee23c736f51223a4494ba0f0baa734e86bc100b11562a91c2d2130198468359e6b72760641b28aa3cd8f2b83302d8dc5680400000204cbdc333656a067c10000004dad1fb7c88d1c5bdc478e6dea24474892081b50f1,
0x20da9608e119c2785b0365cc3956d82382a0400000216427c47ae21cc39466aff620fac5b3ea7a80c81728932909408000736028050000140400500000404c3f08b5af1c008010000008080b71482e04a36a56e1d9be446,
0x3c2090050000040b84c1945150944e02a5262c410000004dad1f8e71a71c5b547316427c384747049e9c08414c6198098ad50e04c002fd7d6365c03ea5eadfdf48767d0b003c813000031b58e71ccb88060000d22303b80c,
0x738f300547f709142403838a3206294820200303f08b2bd1c0098b71482e1b509056e38675b7c88d1c60ab7b88f1cdbd4488e91253d03c0823e82184824498c330205fa2ac554165a50603b41920e484790f02342210a212,
0x5f8df9f38de6faf99bdbe46f4f8d510fa3047948d81e41004c000025cc21c5e2d85de1f55e8c114e0401db7f700e05c12ca3861b40800000466cce03e5608ec0800005c2b4ca2fc84a3781e98841003806000004f35c2c4f,
0x62646c4b9e9020002380de1b51c57837d812dee0537a8163ba0611b31004000002018384738ce11e2d4d38140fb0655b52883105a0aa4c9ba55406000004b88730e519a2040601310eb603e9a75fe040060000042804eab6,
0x8911ce24c749444a47b1b5040000012ba5fe9c5c13eb702fa9c03e96fefa0082b65b0406382e4186306389688e71d00988a10b2892ea6408a1055582000000a9d9600260000137e8e41f51a07b186304840a75cc0417e311,
0x1f403ced820000031b48e61ca3341000c000008100e111e2d44b1a70f4c111a014122228792b6a5106420840787061e141682abd92608e9baa126e020000008100b512c69d1a091114ad96c1271e8df2234706f711e38b7a,
0x40ada5f0af1562855e87a608050450f2832b520c08e82cbda0a80c000009bf07d57a2d055cba6faf9dbdbe66f4f91f1820054080002db047054118001ca378508ee54446c20848376a400389561c0a8000ba14a3b9510d5,
0x5b0275718200000801189d5ccb2c538200000a9c138121029d84823188bd411800a4e08c5382a6a0d46ae05205400001045322abd5923b0540017cb091ae311780230003646d2f00400000100c6d4b04708e719c23c118e5,
0x34e30c53aba5fae09f5b817d4e01f4b7f7d0515559e71f208c0000217c080708e719cbf4d387d114ad96a09d142bbc690e55ceb6c64c155e50586ec188329b5fc11b400080000025c4394668a15a8228d3abd5fa08036ab6,
0xa548ed5835808e0800000218426d6388e02604c00002040da448ac508210011ab60263857e8b534e2a8452d45089dc514b4534a70280130000096c4cb8e0b917ac718d91ce36c748dd1be5108a57a04cb40130000083ea34,
0x5c1054790f060f0588dc18832fe100020000008728a1216e662c3988b31681008e3e40c01c3ce8010051817b2f894c100005a42a41006d0553302204556814130270080080000420872d15902a000008f9030070f3a00401,
0x5a82392a2d5983540549a16a74bc2203b00000872ae3142b50472d51520edac9a16a611297bc706a0d4000410860d82284752e0ec000024ca9a0d0036000009accae342f15a9bc4322161790350000083eabd1682ac102db,
0x7d533053be9088115f4293556104100001ce399710130000083488c0ee0308a0136d4b04708e719c2f97ebc8040ad9e189d156f0977abd1140d56dc1510b05a0c419076300508d25ce325790561ba089fc11b40003000002,
0x7d21b5f41453ce3e6592ab9aa0800000205c298ca10884a3f918a1c012060b602a00000a5682056c579be4468e0b91bdc478e25a9bd4488e71263a175114af5291680400000107d2801fc369a757ae097e8c3702fac15108,
0x17c29c118411f4120f3a931f208c000027e70e8170bb2ba628ca3f18790961e82a996620fe0fe8941f0150000041f4a023434ee0861b810540a80000258e0803b1a757ab8461949704e04152fd7d6369c01087d4579bf8a7,
0x50408c002e21ca334100200000081006805408d5b15e7871c1723c28e25aa39a4a8e85d81aa5d0ecaf5291680400000103534f4a13e24c06a000013155fa9f06d2e106a0000107d2801ecd3abd704bf461b81700b508437f,
0x7f0084690e53fc84c030230003084d820040000100e19d608c1000000408d7e8b534e1f445076212ad85503eb041402a05f4e608c0000214c2ec11ab62bcf0d12c707842283b4718e71d13e25d0460000107d46869d708c3,
0x57ab85690ab1e43c1838887f0430ee1fe4003480f0a13c4b50058350000081187d1141d84290956c5781f37c88c2763837b88ebbe38b7a89037639c494db1d01e4f34f49d07f8fa35e85015000004af5708b41e43c183af9,
0x54000011b815a2b03b2714ba2585506a04000009b6b04004c000206d4b04708ce9d62ec5f4155fb05a0c4190542a41a8200000081aab62bcdf2230ab8e0dee23abd8e2dea2408a0ed1ce24ad28e8198ba8350000083e87b,
0x8d3ae15fa3681d8000042ec562bd0ec9753a2734f819420cec52aa49819a006a0000136b1ce34db50200541d8baa5d4e89cc328410860d45a8961541a94609d0400015dafd0cc3657a8350000095ed3b2fa92929154,
0x5fa0f46d03d0002985d8ac610a48644f45ea234230000040d41d8762ea9753a2734f8194208439d80f45a8aa524a327a0a211ab501f80007a2884ead107e29d492956066801e8005263e64b91a2047401f800518a2ea203d,
0x213064baa744e73cc3306535e3e9692b14282a47b90007c7bc7f8350000084c0ac06aaf45e8763889741a80018426c1e83d0000081f8e71cc34c150762ea9753a2734f81942084308c0f45a8aa524a327a0a211ab501e800,
0x87a0a4098005febf06d00c0000080536673515c0600a0000300980c0000080987e116ad8af3c36f911a3837b88ef0a38b7a8911ce24c74078080098000400d4100000040f5b50e11cf3ae0a8355fa2a855c1657b0603b085,
0x140311703d0685981f90c4108993603d000029990ee00e46c9321a07e0000125c4b20d01a0000040283982906a8211326c07a0008d90c0167941a800186269618290004ac0b820000008053f38740b8ae98a328fc61e425,
0x347607abd553a1442525e02e0003c1bb1f001ceb0f553a1442525e08c0017c8201aeb9c0b8d023602da00170001142392c0843e54d25e0e40fc000026ac624cf2684ca980268200000287402002e31106ae719605c00002,
0x5ac7691e0f509ea740d8005f20806c2e71a0819068054d88382700002f5141a16641e53c7c007034761b90f56e6f554eb740a2129baa5e02e000dd84600edd4eb3746e4dcc230000141cc1483f02e3042311b41e53c7c007,
0x7c904df1c1408c46cb6817036dd439b74a8a0d1b99666e453c0f9da03405c002ca0520fddf14f77a13860ac303614a330f48cb18e311f73f00600d8000049793126509a148000441ed1bdde46e7771b52bc6c40e8180d96f,
0x6fa941f3b7b7ccde9f23e354e3e0f21e324c0d00000236062d142604d213416800014009f9c3a05c574c51947e30f212c3d05a36c0d8000040285909f026bf5f5aa11c6369f50325742d89f2e62f2930ad03d15e555f2c12,
0x68110229291ec0f421ca650c0fc0029d5361441e800015288caa354ec1541a000014009bf4110fab780b81b51ca84790f05faba67c8b18c40b41a0aa1574715f89e07eb0e31c658cc9942926809e14026a9e02e0000100a,
0x62000050028ea3686caa118b12e3b08a10cba62644d8ee3c467c4e8f00b2571c128846c8c80340a1100000a004bf55088a10cae84f0b6068110229291ec0f421ca650c0d00000216427c09afd7d6369f52de0642295d0b6,
0x260f2524046000008052de94237c793c92acba67cbca8c43281683182b05a0c4197f0119b48cc4da8008d8310000080509e27c07cc30f856a0c01c3ce80050a008460000092615a062afd2b8ab29cb16acc6333319533466,
0x240000380561c8544a9815922a02880001478cf212609e000011ff31080477807024bdcf211d09c000012ef1962557c2c958a1e85404d0000084f2ef1962bc4aaf85e6b123646d8dd1be5119a33098a6204178aa19e23ca,
0x7223bdc821472ae511022126a048000021e23297484e0003e003805406862060f530302e054095d91b236c6e8de9a92f04978aad5e205b29c5352b8490000282740c00902e05409506c10289bb3e213c7792601c8510a812,
0x1be3c855ae99f318816c63ab3194cc99a8cc9a4188000040297eaba5422180b8000140080bad707e06d47034790e5e250b1088e581888a10cb6de38cc1bc11826b93724138090f2098048003041560488d9190928159f804,
0x114218230f60083c8260040000d08d91940a011c89817200041f8c9728851ca804001289a919a08c0010c1fa002004002204424d41f800014c38039bb3e23bc9312440a011c8a14720e55ca2204424d41a0000040296f2bf,
0x6fefa03c8120000283488c0ee24c020040000485b8a4170451b4ac551c2642701772f128588040080000100a008b5c3ea345bc2ac790f09f2ba63102d8c75668e06b8ca15633268008000050cc1bcbbdc9b92088e581887d,
0x310604009243b87840b0160013049b844000009be4466f711dbd4482eb1241a0006a0d0c22831000008053f38740b80d95d3146505b8a4130fc61e42587a36c2d01b000028590b813e1c009afd704219f5b81580fa9c03e9,
0x5ee3bc0b1f323260400816000c399e91909200137b7c88cad5bdc476f51222483c4e6a943004400070c18965062000012e909c33cba03132a67e510f60695656254413363c2208d5ee3bc0b083234778f08190680000530e,
0x8911241e27354a1047d12d35c1817c2f72e823679d570c44dc4c96206690d0bb2705ee641282b46ce610f8f918c1348d1023a0058001e638a060268002c63d80b306278468811ca02c0000109980d01e040491ee01c9b88d,
0x5803c855ab87ccdf9f237d7c6dedbd0171f08b0f19e42f00780b80054eaa0d9017000028012fd5423906287d1141d8430925aeaed150d916e2923c95c02e9201a405062654cfa5d089512c78cc058059be4461b8dee23b7a,
0x2690560b418832fe0298094245eac40d6150be40f000014009f3c7002e1f445076124ae17c37c88d1c4550ab1a23c9bdc478e6dea244748929741e2730866bd5a85f03c2784e3035f23bc0b80061ea794e1a803c000012de,
0x56f8ec45595d20b40f0006d63c46501702e0000500202eb5c3e87e5bcb01508f21569403f81e6d23b57b8252690560b4188320ac8722cb100245417a5f23580b8004248440582b000008ab15749e094000020142789f157,
0x1e13e404008000008042d71280200000a0041f91a3691560949a4150ce1ee0b4188320780458842484415809218bdd990eb0100000104e5f00ac0300805a7805e8995920200000a04848d0a02d000028013e71bcf997bbe4,
0x204468fe82d000008778de5f22f68e1af95c165430f9646464810013e87ecc0805002001b4934962f1022bc55009fcd702b0000080547522c8aa3cc762b91dd2405b8f12b8242b535f3e4ba1ab68607800002014b79508f2,
0x1e4005b482b1963bc4e2f900200000830070f3a004018040187682d044540189ef17a265858010000b017c0480689d1493a00c0000082d044858a80061f20c4f01f117a3e15a001000028921b30620001617e2620bc00119,
0x4c405800029008106330068ca018002eb5ce35c040008c462631cc455ab0c30cfc00c00001265368108020007360100901b51c004008000040280b3c88942c40b8b71480203e88a0ec218492d778e0796e0f11941397b0d1,
0x6fcf8dbeb7b6f413c7c2b55508a025812000028010b217027c090135fa1a446077126fac703ea064ae85b2e67bc335ee8160081040308a50c4b07cbf700c00170006010018003757b8dd1edb736e407c7c29d7aa0f425061,
0x82d0620c8141572e809ae01e43c183bf8236800090001ca3797301681902e054090263c8783f8026000c4200236058002e5008bc2314660f621232ac68c604c000025b63957309e1d22ac12cba4984c1f397b7cc16d243e4,
0xa38150090000140092617b0b7471141f608262e570735d8b946baf994ed0c228424d40480000a024228432db1cab98018f209800c000026082ae5d0de05805001c0c1eafde059b48150240180031046c8ca0502800009415,
0xb634812099a38848d80094cc7ecc58010000283488c0ee24c0180300000c5b8a46d2b14728995cc0483e88a02611435846356d917c89c0060000103650c104098000140095f8ab04a04a0ac1683106409b640f6b681cd59,
0x70b13dce3b07980040080000402800c7f709141d7c80707145d74818a4eb64148300c06d470e11ce3397ec3116200e75b6b82a19c4343216e2920b2e18670d20c0f21e0c1e1ac1951afe010ab990e802430114fc7f8f09ca,
0x5ca030002e00111881046308a10a32a5e8cc05c00003004004730cd5cc2755b2fc06a3664b93102c001c1108702050003f38740b88a15d314651f8c3c84b0f403012000004050020063f46a00600000401366006000013cd,
0x1543980b9a43401326205878af100d8000020080b89a466d22c10410a89e80b800002009ac8bf08211d3281700002801001ab6b1c4d016000004018e619a0580801000002801aba02e3986681614e70d2599b13a01006189,
0x60095e8c3182b1d6a873018e09f4814702fa053b805f2dfc022b6622c4c8d80b3d2010000030f6041700081af188622ed8c71963300431d331300450a0aa802000014004010035faf205a89634eb1c3e88a10cad96dbc7,
0x8ea38004004008000008020083084dac7008000050030020085a89634f1d83e88a10d1dd5b47815555a570172dd430040007d4010020000060040100a0081f44508656caeaa281615c2740b99baab3114c85d00800005001,
0x4ac0203889257a30c562b60fd4c1b4d03028398668285dc8c50e00900a448ee80600000c01001014b1c340675ab3adb2d45144af43b1c3336d60228421f2a287a1d001a070e421c2480200000a0061a4460771260480dbeb,
0x40fac127a0be02c0000101400c0136b57639869b820ce219f4b8157afa0618c15aa4204587314f40d73af948aab420843091355302b43540200000a00200c013f38740b8ae98a328fc61e42587a054030d414c2ec4c0c2,
0x281514512b657af0de100c01a66e86d0953143004000004005ac0421f2034082233d60600ca1c01a0008c902234744080000022f860508b0402c2a00d00000801aba9d42f860177490efde000b337436aad08a1803000001,
0x55611c211aa4e00200000200200d5b02a076b64068000020080180a0101d95e8c3182b54458680e740ca4ac77d20504dbe814edad7c80c55aaacd600800010421cd54c12c8d500c000028010010060206109b58e1a033ad5,
0x18b556383e14530945847180d0d4a1a06d2c0c084ec0dec34c200c00000c010c2938dac2397d686920a980c00000d7ebeb1c2381f50080100000500300200804071124af4618c101a1f83f940a0619df48147d029d7c80c,
0xc00001003002028040b512c69c3e88a0ec218492b67862aa9abc249a0323c4778ed1d49a2dc37c0e8bea4877ef00069a24f402c21d0c9383dcd4049010000010014fb3cc21d0c11b4280680000400401caeaac1042450c,
0x14aada5d10f6fcf9dbebe66f6f91bd3e309ea16ac8f80828a02f2a801600005004004004032bd44a4fc5c8a556cf9dbf3e66faf91bdbe36f4a147d1db3ca03c040000140080087d10cad95d0ad00c0000200600800003008,
0xa062985d89895a2e55b3796fcde1be9334dc0180000a008004018020d22303b893228021e400b57a1f44508656d489e38ad1542704836918f1d63b4778f12baab4c40826801b27508e15d4e00b00000c008040042d0558b9,
0x1682ac5c8a556c43dbf5386fa55ca941582d05e0c4192982edb5cba1ce39869b7b6f43b80e9040100000180a002008020060fc1b95b0bb1585212b03757a098431889d60390400600000c008020140129800601019d5ea25,
0xc0000080a00400c6a00600c0000580600c00002002014004018068940203f08b56c2b45589006eaf63807610d1c56e47348f1d00300000400c020010140215e87d10cad856d356d20dd2617b2ec9200400000400402003,
0x4004068063e49044acba58e2a162a6e14204800010016e580800001ce5c0800001cf20078000160197e80e000020018ce01a000040031ce030000080063840580000c01147008000fce1d02e2ba628ca3f18790961e806,
0x4088140d01700003401ae58c518e32c6606c1142125e02a000031bb02a01c038000040045e89958e0580000d016018008043de7a91881500000c02002974f9dbdbe66f4f9027be31f0aa15384a4501780a00001003801804,
0x12e05c54815020b1450a6e54083c028050000280680c01002e0487381502e06200408069028f2098054000080200300680b5d80546b8f2428e55ca03f44e09c0800000400403008016034062c75f23c00ac0981502e06200,
0xc00c0700582b05a0c419020b8072ae60240500b00723625d0021481832605ae5815024028000060180400b01a031838f21e046dfc2000200000580301a018062db1cab9809030070f3a004018040500b00780846c86403,
0x20682623c5788930bda4877e555e04a208a4a47b0506c52994e09c00a000018470800d80900000600409ab108a1502fa7302000004003002018022b355c6840380001c008008b4156ad9bf07d6fa0140280001a0200580c,
0x18015708150000480080257a0500000f01d0580980000e0284301200001c0506702000003c1501e000028080073ac038000141a4460771260140280000400c0700b01e0040500557a1f44508656cf1d6dbc3154f0809007,
0x18020018010460040001901604c06018042070000180344300d80002e004012b603400009c190260000a8081e0054000150103c80c80002a02007806006c1c0c00002803855817000050070b402c0000980b83004c00012,
0x14018d200a0000780403605c009dc01a00007805026034059fe00a0000601802203c000050180340980b400030000010282a00080003401c3d8070000683f00e00004c0c815016fe0028000260140900e00c03c0580d,
0x9f3802000005f180100000c0d81700a059990020000080080402c05eac80100002c048030000340180e00e0200b8040240400500200cb680100001804c0c8150168480580001804c0e01501684c0680001a0301200c,
0x80202ef9800800002069f2001
]

set_option maxRecDepth 2000000 in
private theorem checked200 : checkColumn 8 59186376 200 11 11 2047 63 3686 77 leftAuts rightAuts specs 0x10000000001ff1db7618dbe5c9000202408000408000000000000000000000000000000001277718c3e60900081468002310b0000000840004000054206af14dcfff54206af36dffff54204af36ddffffffffffffff000fffffffffff0005420081104cfffcbdf100d1b800000000000000000000000000001cb56300a7c1820000000000000000000000000000000fffffffdfff000fffffffffff0000000000000000056302a3368b000ffacfefff9e7980eb40feef6516180fb8cffcf6386b800000000000000000000040a40040000000008240000000000724820841000000a008608410000000000000007fff8cfefde9c79808000a008600007f000000010000000fffffffffffe00fffffffffffe00fffffffffffe00e4ff7bc70e95ff6305e4901c580000000000000000000000000001ff64ff7bc70c95ff 0x3fc01922b5200648ac4801922b12000000d4800000312000000d48000003520000000000000ab12000000c4800000000000000000000000000000000000000000000000000000000312000000c4800000352000000c48000003120000000000000031200000000000000312000000c4800000352000000c4800000312000000000000000000000000000000ab1200002ad4800000352000000c4800000312000000c48000003120000000000000ab12000000c4800000000000000c48000000000000000000000000000000000000000352000000d4800000312000000d4800000312000000c48000003120000000000000031200000000000000000000000000000000000000000000000000000000000000000352000000d4800000352000000d4800000312000000c48000000000000000000000a91200002a4480000a912000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000352000000d480000031200000000000000000000000c48000000000000000000000035200002ad4800000312000000d4800000312000000c480000031200000000000000000000000000000000000000000000000000000000000000000000 c200 = true := by decide +kernel

theorem glue200 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (200 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 200 11 11 2047 63 3686 77 leftAuts rightAuts specs 0x10000000001ff1db7618dbe5c9000202408000408000000000000000000000000000000001277718c3e60900081468002310b0000000840004000054206af14dcfff54206af36dffff54204af36ddffffffffffffff000fffffffffff0005420081104cfffcbdf100d1b800000000000000000000000000001cb56300a7c1820000000000000000000000000000000fffffffdfff000fffffffffff0000000000000000056302a3368b000ffacfefff9e7980eb40feef6516180fb8cffcf6386b800000000000000000000040a40040000000008240000000000724820841000000a008608410000000000000007fff8cfefde9c79808000a008600007f000000010000000fffffffffffe00fffffffffffe00fffffffffffe00e4ff7bc70e95ff6305e4901c580000000000000000000000000001ff64ff7bc70c95ff 0x3fc01922b5200648ac4801922b12000000d4800000312000000d48000003520000000000000ab12000000c4800000000000000000000000000000000000000000000000000000000312000000c4800000352000000c48000003120000000000000031200000000000000312000000c4800000352000000c4800000312000000000000000000000000000000ab1200002ad4800000352000000c4800000312000000c48000003120000000000000ab12000000c4800000000000000c48000000000000000000000000000000000000000352000000d4800000312000000d4800000312000000c48000003120000000000000031200000000000000000000000000000000000000000000000000000000000000000352000000d4800000352000000d4800000312000000c48000000000000000000000a91200002a4480000a912000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000352000000d480000031200000000000000000000000c48000000000000000000000035200002ad4800000312000000d4800000312000000c480000031200000000000000000000000000000000000000000000000000000000000000000000 c200 autL_ok autG_ok specs_ok checked200 r hm hw


private def c208 : List Nat := [
0x10b5a83500010c54c2980010c53726e0010c538a710010b5c83900010b5febfd0010c5f4be90010c53b2760010c56a2d40010c5492920010c569ad30010c607c0f0010c56d2da0010b5e7bcf0010b5c2b850010b4f91f2,
0x68c0021701702e00216b5e6bc00217c314e89d000431764ec800431528a50004318050080042d716e2c0042f684d080042d6b2d640042d85e7ccf980085b0bcf89f10010c56aad50010c5d8bb10010b5eb3d60010c5e9bd3,
0x862c798f00085afd1fa00085aeadd580085b02604800862d55aa80085b0bcf69ed0010b9dd3ba0010c54ca990010b80c0180010b80e81d0010b5eebdd0010b80d81b0010bdd6bad0010b5e63cc0010b6179f03e000216b46,
0x85f0c590b210010b5a03400010be0cc190010b5b4b690010b5c03800010c5e23c40010c56eadd0010be18a754ea00217c31646c8c0042d676cec0042f6f8df00042d82b0540042d6dcdb80042f7b0f600042d73ee7c0042f,
0x85b0bcf61ec0010b9c638c0010b80d01a0010c1cc3980010c6084100010c218b3366600218adc5b800216c2f3de7bc0042f710e200043165ccb80042f4949280042f49692c0042f8629cd39800862a4d4980085adfdbf800,
0x8310600042d772ee40043183b0740042f6ccd980042f776eec0042f75ceb800431732e640042d7c0f80004315a4b480042e1c43880042d69ed3c0042f8609552a800860d2da580085c39c7380085edddbb80085cdd9bb000,
0x4a000217b82704002182b656c00216ba07400021741782e0021843165ecbc0042d68ad140042d8450880042e72ae540042e702e04004318530a40042e1c83900042e6d4da8004306e4dc80042f6c0d800042f6a6d4c0042f,
0x6e6dcc00430862a414800085c0640c800858e3dc78006c2e45c880085aef9df0008590520a00085af8df1800858d85b080085ee89d100085ad61ac00085b0bcf41e80010c15dabb0010bdfbbf70010bda43480010be18250,
0x72600216bf57ea0021635d6ba001b0b6c6d8001b0bfb7f60021701c03800216b94728001b0bdb7b600217c3049c9380042f746e8c0042c714e280042d77eefc0042f71ae34004315b2b640042c8110200042f7a2f4400361,
0x81d0380042f8629b53680085ce1dc38006c2fe1fc000860acd598006c304e098006c20200400085afe9fd00085f0c53c2780010bd9eb3d0010b9e83d00010b9d63ac0010bda4b490010c1f43e80010be182514a200216b93,
0x10be18431640c8000430862a5d4b8008630c96c2d80010bdb8b710010b5e4bc9000d84020040010be18a6f4de001b0bca79400216b8670c001b0bc778e002183c378600217c314e49c80043056aad4004317b4f6800430,
0x862d31a600085cdbdb78008610c61933066000218432570ae00042c6dadb4003610120240043084f09c0042d85e7a4f480085cf01e0000864e69cd0008650460880085f0c129a53000d84030060010b9fb3f60010b1cf39e,
0x407e10301586e0021721a3fa0561b0008610c961ac21a63395a2b359c208cea6a86a002191a7322b4e1a0008630c147a9f0c30cc0042d85e7b8f7000858ee1dc00085cdedbd800862e99d300085cd45a880086100200000,
0x42c0be1f8008630ca1832d51e63851b2e87c0003087c4b90f40001704090e1e000864acd5b0cf87600218432562aec6543a0010ca180d6192bb95899887200218431864ccd4b1980c01fc362d75aa30c6c2c087000217436,
0x10c217c3249a154d024e5661d031ac858e342220008630c217a9613aa653b07b0aa942218008630c04d89c523108000b115e5961bc36078569464410010c218c3252c2754c87b5b63615b4400010c6178a32b09dc2e214,
0xaa96a268008630c147a96139130004318610c999a8f35c6b04dadc89600218432892ac55c43a1921ed6e250341128004328626b96e2d71a512400431860a3d4b09c8871200008687b11c0024147e0be230001462853a445,
0x8aa00218432566ad0c78d85a9150004321b03515b4530010c8cf1975671480043085e13c2324d8a200218c2c6c30ca1842f666a5a10c20876acc3d99849c93423c500010b15c1a06aec81ac44f00029c4b09c55113800040,
0x11e27948a94512281752a5376344318ef5683657b0e44185340d2468b20004e88f13ca922c000864670d02b68ae002192d45b832064ab38ac0021842f4e493429b10052541232090340a4004328630c229adb13aa454a0a1,
0x31e2459828012d18400432862638c9ad55aeb0061c60000128212598be0021824a0940dc244378bc0021943131e6395c2b65ae3562e8003386a16145c0010c959ab632916c00431860a454a0a18b400218c32860d853c09d,
0x31eb5d58ab019f1980042f8610ca18a5264692c230474ee9545187b4e517558ab01aa33d6bc650010be184324a4c8cd00a3142ae1598cf1a4b6632000660c80d04630010bc250374ec23c4f2848c400219431860cb54745d,
0x8610c62144e4decb59832031f1b00043266710cd71ac5b910c004308646b8cc2d4568acc6546b0010c96cad81c030d65c6a000348702ee8d200217a714ec116340008610bd2924b0aa1193b4670010c61943014627198463,
0x8610bd26a500991d00007c8e09184001c4891cc000610f89652303702e0680e2018e40004e88f13ca0a3880047e8d80d2360001861ea5e0a31c00043085e935348538de002190c3184b72370008610bd26a4e08f1b400432,
0x729923e8004608bc0dc7c0010c61842f864c7d9799b8f60021842f8f266127a4d0801553dc7a0010c95aab318636170479000348700de59d1e0004324aaaeccfc770010bc3a0638b09913b0398ec002192d25c63363a800,
0x3d47c09b4850007a0f713690800216c2f9044fcf51f224120c001ef3d0482410008610bccf8475909306807458f2040043256aacc6c4800010ca3fad9884b493698e8fe000670d45951fc0042f8a411d3a26e8851f80004b,
0x49e13c2648649920d3a26d885228004301522954a4890009192201c9100021842f4989b83a45890e000288554a1214004318651fe212db8fe00218c30900e223fb87522a4a40c858fe0002484586d2180042f85b2109f928,
0x8610c94b33311625e3d4900010c959ab81a523c0048a9169fc2dc8a0010c95aac51872380003b0b4822468004fe9ec4cc8c0010c217a4f09e1321b2760891092626d90722c0042f861228290580ab0d92684f9140021842f,
0x10bd3b27b0b40fc20a6c9300001c0494c325c004325ba360d68db5b422c4ba7f9182acc6aed92c0021842f49e9302784c0890da4a800864b696c0d5928000ca0c158b24c000d41b0b62490008610bc2385549924400431,
0x85e9492584608e9543dc89528a393b09c94000217a760b46b13fade11d27c0015f04a8f64f0009329424e8008610bd2932349611c230a61609d9570b19380002d8524fb26c00432860ac9588df1aab8e4d00007414131499,
0x564356354a80010b1b0c7b948e09c0b8094cdf9bea3a47a56e5380085f0c12624a0a52980019334a96e528008650c1592b01ab2900042f8650c218b2266467e518008650c16cae319a37958ca20009d13e85a94200218c30,
0x95e002192d25a635467ab595c0021943065cc78cc4ad0010be164318650c149322664350d6a4f498e10c9b8665aac1c39500cae211ea3458a5ae5600011625d4f4ab0001e840488954002192c157e310602d995200219430,
0x96c00054cab96a001fa3f59668d11e81a0460850c4b4000d861643085edf4a8b7e4992102d8587eefd90ba180392cc0043085e94925c9108c63d3b33089d2c8000a2130aa6588008650c16ec965b4ac8654b000013c2e269,
0x97a000538965d72f00042f8611ad26a4e0ab1ac004318610c948cad524ae15d89d1943616a4bb0002804828597400218c2c8610bd92293970e21c3b867089352705597200219430900ad25c0000a416e23cb7000280482a7,
0x668c914846313a272339ae570ac4648ca5b730c004308652b5492b1874aec4e88f13c33173cc200016a57cc10010c93c2dd35b300004328611084eb3052918e0a2dc826325584bf0010ca182bb56834a5f0008630c22d296,
0x9493140043185e1142327098e00218c328611a0d6ad65b6348642b198c00217c318650c13a15a122a9c522760926b61b2d65b65e8642b198a001284610811840044c88710c00431860a394a46613b19e6200085f0c219431,
0x5ae63a6600085f0ca18a74122a9c5227635ab596d8c8996002163610c8fcd5e3f2186b626500085e110d127111e27973cc90010c617a734e056822436990001b0c2c8650c26309d98e9d26295a0c88e9beb7e700e05c12b1,
0x56b3480001705e8226a0000a21610bcd30010c21943116aac8640ca5b734800432566ae059cd1000298468b05413400005007295e678008650c617ad71906396e27089d338004328630be660a35b86493bccd0010ca18a72,
0x4fa12a6e80085f0ca18a7192264d382d689c3216dcdc0010ca182b15642e26d80009e171884da0010c96cad8185364004321702cd5acd80012505acd70010ca18992326b6e6b00085e9ba421283d27c09b4d50010c85acd2,
0x9285e720008650c6704d60920e0c9c375b65ea1b8006c30b270b4d9c4d3a71800864b656c0c99c4000da1b236a03e7080085e9fd3b04a9c00001c0510a09926f8008650c66e46831c64d6b4680010bd3b27907137800445,
0x862a594b00085f0c218b1f63e00217c30862c899100085c0580b0006c2e0dc18008610c547a8f0010bdb83700010be182524a400218c2f4e69c0264e7001388cda744e61702303f4cb398000ab13223955a9a0bb39400491,
0x85ee59cb00085cd05a080085f0921200085add5ba80085efc5f880085cd95b28006c2014028006c2d35a680085f0c218b2464800216b7a6f40021841b83600218431522a440042d7defbc0042c708e100042d6c8d9000430,
0x864b5d6b80085f0c127a4f0010c218a9552a0021634468800217b526a400216c1682c00216bee7dc00218c1c838002173f07e0002173611c23840036176eedc0042c67ecfc0042e678cf0004306a8d500042d85e7a8f5000,
0x864b596b0006c2de1bc0008610c54728e0010c61843265acb40042e6c238c7180086300e018008630c219334668002183c2784001b0bbc7780021735f6be00218c2885000216c2f3d67ac0042f7feffc0042d7c8f9000431,
0x4e0002163796f200218c30864cc99900085cd84730e60010c2192ba574001b0b3e67c0021941e83c0021940480800218c30864cc59880085f0c218b1d63a00217b5b6b600218432560ac00042c7f2fe40042e02a05400431,
0x6b8d700036180f01c003616ced9c0042e6b4d6800430694d2800430748e9000361672ce40042f81702c0042f8629dd3b800858f7def8008630c96dadb0010bcf91f20010b9d0ba10010be0640c0010b1b43680010be18a70,
0x4ec9d80042e6c23947280085f0c126a4d0010c96a2d4000d84008010010c1492920010c969ad30010be12c250010c96d2da0010b19d33a0010c2192b25640021740a81400217bc1782001b0bde7bc00217c304a895000361,
0x10b9a3b470010c1cbb970010c2192b756e001b0be17c20021829853000217a6e4dc00217c304989300042f4e29c40042c724e480042f6d6dac0042e84708c0043274ee9c003616fadf40042f7ccf980042e7caf940042f,
0xd85e6bcd0010c1d83b00010c14ca990010c20d41a0010c1e93d20010c206c0d0010c200c010010b1fe3fc0010c14a2940010b9ff3fe0010b9ebbd70010c1d7baf0010b1abb570010c96aad5000d86104200010b1d53aa,
0x79cf38003617d8fb00042c7e6fcc0043278af14004325bab7400430864ac558800860c8d91800858f55ea800860f9df3800860f65ec8006c2fc9f90006c2ea5d4800864fa9f500086109a13000860c798f0008610c95a2b4,
0x10b1e5bcb0010c999b330010c96e2dc0010c21932e65c0021824a4940021824b496002163bd77a00218293526001b0b8e71c00218321642002183a574a0021634e69c0021942a854002193b376600218432572ae40042c,
0x10c95b2b60010b210c210010c997b2f000d85b1362000d84720e40010b1e43c80010b1ee3dc000d85ab356000d85ea3d40010b1ba3740010b1f6bed0010c9692d2000d84710e2000d8401803000d84738e7000d85c4b89,
0x63ecbd4a8a365cc78ca42c00139965cd93369d13985c08c0fd32be20010c95aab50010c959ab30010c96cad90010b1bf37e0010b1f1361000d85a1b430010c95dabb000d85ceb9d000d8401002000d84038070010b1b1b63,
0x9094d3688f9d0aed5c8de8d33a40019f342b9e7400052d24839ab98640005d8be342bbe1880052ecc85d0bb5a4b8c4e0bd4e6b623bc30000cc55319e0c6b605d8bc5770bc003316432f8cf0bb5b10b80029752428e16800,
0x2ea001994a3924b616aaba1a665cd32875c8262770000ac69145ae815d3b4000b1146a2a7600053ccd44c4eb00139e51b305b018069a9e66a262750009d2cc59085a358679462bb5b024c570d35d13a4000b1146a314585a,
0xcc5909ac9e40012a24f3581c198aba1ab0c86f8a911627053ae35329b5690ab0c6a2d649909e2000588a31389b4decef524c78398454a495019cf00003fc811c09de000e29bd00c6f4000730c61e998249464678baaba,
0x943512a2ba086309341d32003f0d8cfb0009ce638334a93e80033164264a7c800664c88c9cf8000931258369ee001993223353d8000566321da174be9d13d40049b0b49527a000574ae6494f30009542a8544a810a774ee,
0x9fe00171ae517634c6a2ca9fc000af9514253f40042d52ec8a1807616228d8c8595193ed39cee9f60004bcf00040267dcfb0001cc3187a4928c8afcfc0010b54bb326441c03b0b1138c65369a50ac1667c047518b496fa52,
0x4a425c4e502a080001b0350629527605aa06000190334a81181fa86a0400216a976441c0588a3a00c5c24a6d1389cc194ee5194040003606a9514605aa000024d4f79f13e43207a1473e84e4fe17233465abe5921761f31e,
0x518950d30465749b46d09c5926153204e4e21598ba8b036584a9175424060ba80085aa5e808b114740c0dcfb006010e59c52053ec0031f65ea567b0b114740e820739353dd4709c98e9501999c4e0ae8ca0c95ab41400294,
0x614056c270947418000971393bc012f32043b87d9bea02000decef9de001452870853ec004fb0c81e8398749fc5d598b2119a3146f2b833c9cd2909706c0c56fa4f73ee79cec842447b4f59422ea000588a3a0694819033,
0x1bcae0cf3204a425c1b0355bee7dcf39d9f806c0ea479fb3f0002499f93f40c4fc00028e81a520674218ca640360e58ba71061424000500969c68400012e272815070010b54bb229ec1d8380b114740c283190360658ba39,
0x64a321800012e27283cf04da948010040133e16fad21823015d0c23a6040801b736201a780009353de7fcf89f21903d0a39fd37c668b91969c55f2c931c175974fc0005d67e1750014183207a0e61d27f509662c84668c5,
0x2980c819d07548a952a4fa1313ed36a0f0605490ccee0010b54bb220ec1c0588a3a070c27b0390a214171a546349900d81d032189514ee9e6b60629a694635995a7013065d7643000141e80a5247017e770008613c139cee,
0x4e205c0c1584285d40016516228e81a33a109480c14c0640ce83aa54a8c684c03f9f606c0c8304193c0004ee662c84668c51bcae0cf2734a425c1b0315be93dcfb9e73b210911ed3d650a770002ca2c451d034669480c020,
0x1390c13683606a0c423cfb9dc488949ed9e0000f71ef2813b800273946cc16c0601a73ae758001392ad3686008e94a18000a0b3f0ba9750005d4b3c300c81e8398749fd3ba783316426986f2b833c9481b0350620ea4cb09,
0x85aa5d993220ec1c0588a39e13d81c8505c73aa7e2d8946c8138060060a795126813018946a630853f0000971392ae77ad20c000a7c2525e60c8810ee50c6f874cfc0000d418cea9d8272559a75a41815c0ca9d400275897,
0xe01fc31a9412e2727fa5206540538830328b585d8d3a0a2115706f4d06256fac61993f0002c884032a10adf84462611a688481be3e0178789218b81ba0a000cd0475c0a18c4d010000d418a874e2624cd2e09fe0003d86a,
0x9dc488949ed9d4000bacea2ea0027e4ea9d40027531f65ea55474f61381fd4a4ea0001ec3542d52ecc99107616228e785089ecb8e7524b9413e0238490c0afe5aa9e54426040a8d4d062e750009f8c7d97a958593d8588a3,
0x316a28184fc2cb3518b3180373500031763206e7e0009d49cc1903394611d463305b0b553686017634c598b22faa7951098102bc5668c55921892585a9e0488949ed9d4000f79e826f3c0000971390c13683606a0c423cfb,
0xdeaba750000f61aa16a97664c883b0b11473aa7b0390a21426a2d8946c8273a700c00c14f2a213020541a8d4d13f0a60422ce595044d400025c4e4ab5a41802ecf81942e8662c763aae0310b316e605772ec4a40c94303f,
0x5ee30a83000736e69cc9182327ae828009a8c7d97a959ec2c45187f104a504b89c51c18e754d40013a92917e5702cc5b8bc5acbb1638d33125fd642681081bd574ea0006041a831074ae27da874e25f9319899325fd66884,
0x5189516c2d534c34cbeaf19f62628300012e27283a6d4a53e26dad29dedc86a0bb1a6008020096e2ae96536f0c4db9513c7724f21ca3c972ae59cbb98739414be8459dcd55b636d6a8d4da8b5069cd34d91b41d4400031d3,
0x2c451d03a13424005094e73e8bf4f76601ce8480012e27283a6d4a41ce6dd092fa1156b4ee32649cf99f1289424002713260e16b0c85746092a2649f61668480085aa5d9907616228e81d06a0c002832739e60c819ca3,
0x3a0810c820000a013898773600163ac81b2e680018106c0c55c24f2fce7139b9b734e648c1eb3da509cc800a0094a850322fc119462b84da6985b89a5e0a2c5e17f58f428004db9ef3e6858004a40c8bf28c57069a34d0a,
0x300bc1760cd18cae8c00004a528e83b30732002830640f542598b21a161cc3a50a126a71533c7724cf1e4394676f25cab3a672e59cbb98732948190332fc1181fb305709b44b8b3134b59cd39b06013a7e1672f4c691981b,
0xec2c451d03072144282544c8e64c018000060251d075b0600001809e731d382d89ee5f45a0c20c4bc1761a6130cacc000012e271694f89ee1c0314ef54439c013c772417de4394792e55cb397730e72828302fb3f0b3b1c,
0x570a285a17e1843259026112e5fd7589a5ded39a6b96002008e4b960006d0da80800c3ccec3960002c451d037281ce6dcf79be9c4be8455ac950650ba304b55652ba12e370622ec72a0012917ea0ecc1ca00085aa5d914f6,
0xc6c480ad1188740eb8ba040002842d6734e6c184fc2cec680d81d032831cc0003020d81d2b84c83268409a5a5385a734d72e001cb2520645f81fb3057025c598b71bd409772f01342f1442c72fee580018106a0c41d05a,
0x16228e81d040e736e7ba8e13931d2a182574324642d50400001035276ed45dc3507726003207a72acc590d0b0e61d1cb093538a999e33b674ce5cba520640ccbf03f660ae268897166379cc09a9c2eec811067746dd69003,
0x912e5800175300955ca99a072b60cf8ca4e0b48184713000013983233e11d45a6d3430c447ae772a0019832033e75c0003506339e7605a4a667d6c19a1773a4c0000576ae46f4692ea000bacd40400800002063ecbd4acf6,
0x2ce56101a1603134400015036071144310000680cb1b450598aa016424e70003983686d4030f301e759cc800002008e4b980005d5cba5572a6681cad88ea67e38a70060e5c00035062169453970002c4519803000003d87f,
0x518d49db83a6a2ee1a83b99a3351982d80c06685d8d369c939a6876730af6709b411e021739c739233084ab165818a6a00033c3286b8c2874c8030399776eea3aaef73e23e38b9e538685ce86249c1c03b39c8628e66a000,
0x180300004d44ab37c1cce9660b603019a5772f9600de1781d860189588af4408624d092c248c0000678610d66401816019a8eabbe389a19d200139b9508e6795da4b4dacc06f08f0c0a71620629be0001b0350633c82d2bb,
0xa0c0006009315d41060000a089568284633c92d982d80c0a70312a10ed0ba5f2e81a74100027307214141d050000c67905a577410cf2d81a62ed745040009cd9028d0c0140d224e66a1da820004e69c01c83050535000397,
0xa12b4977c712ff4280019a69caeda68bc731384da08f8e200c0417f5ed4240018106a1695da8c6a4edc1d351770d41dcd065b02eda734d731384da1b511e021739c72fe3c1415060002d0bf0c9184e65ddbba5a4bbe3897f,
0x6414143024e5381d8312a1a1a00283255a14b628483208c0fd25d0b6a4669a8abb97cd405e07069c9a1a697f730b9e7088fa18001caa6d516aec4797f178b9e858004e6d481cb51a12d42848001685f864a736a40e5a8b50,
0x324642d5a1c0015d182339269718b931c32d5f32e5921761700072c60198a956421a8600c00003028609315d4352ad052fc119982d84961814e0625421da174be5d034c600003020c55dd0d5b034c5dae8a1a000bf43a,
0x1972258fb2f0e73de4d4c7a1c9515d19c1960003207a85c95263cf70e61d1ca330641160cf26da04edc4c3b855eee687bbb774b8d690cb172b24658007306d0d9101a1e00019a736409c039cf785d43a4d42e00126a6dc9a,
0x1923086b070732eec813ba5c71d577b9f11f1c4d0b9e54ce74310f965817d50b9c8628e47d9d072805cbc1477e2fc101a022cc079151660007acf614728e0018d9692cc55101a122ac059143940002c451d0330032c65800,
0xd81a8319e54002d24f576d49db83a7c21d9f6c926a2ee268b617ded41dcbe32cc5980016633cb61a734d7306d0da8081e071cb30006405996c0d3176d396534d731384da08f010b9ce39c91984264d32c0c45980043a,
0x334740b30003a0aec701d0000e5536a8c5772f8479a61c01c153062670b102fb9c0009cd90051072141ca2d8334aece80e07280027bc9a9f2e64000c91ad268e819a8eabbe389a17280015dcbe1bc1d932062670b102f9d0,
0x42a82c0d11800059a865060d2956853305b14241903308d42da90390a0669a8a645772f8bab500c42dc6f0bc0e0fb1a73387dad342fbee7310c668ce162e23cbfae70d2001cbbec2cc955ca032066118cf3305b0e701c850,
0x728c658d1677380000e8192e083d05150728000698bb5d074000036062169278760e0a983132b54269020bc75c8f2066bc95c4460cf42f5d0598002739cf415ee3ec7bafb5f79183da7b0a2918000fc48c12223cfc0f1154,
0x54c18950b3778ecf066bc8676f259d118672b4a70b4e69ace4001664ab4141903308c6781fad83a0aee5f0de1a42f03b2e45aafb1f6bee738665a90396a3345a831969c0740cb4d412828a84e100271ce50f02cc00136ced,
0x52ac85edb990d2080000690e6cc19019e0d20003489315c5999c8320665f82303f5b07415dcbe1673c86f0bc0ec1c16aa555e2b9df61a42fefb67e3ee9a2e701c8690009ce82b524aad441b0310b4d4127a8d0ec1c0d2041,
0x3d67b4a11b10006dc03101362598000cb0046f4e00ff196000da1b220232c000770caa498f32e0f45f67f0c0180000600c818ab7c60000574368632e05be2e8c72c963a1d06000010c1843e4d00d2000100a915830065b31,
0x51d3d83805e0c61ce680cb362ae99c8303283b130ad637a61069802008024b31d2020034e9af7184034002710a2668772545ac59a7d8c80046a4deafa1fece400453338b58ca2711dc598011bd686d11a3347692d29a5b4c,
0x732c7d97a949ec1cd9d99c574aca873990001dc32a92522c799707a0e65f67f33aa10cec19b3c574aca87399001248632e01306a146b3c000951264c767600139cfa0669319d00063acb4c70c000025c4e507180c7d97c2c,
0x4187daf8002020dbd00000f241f19c5dea20d4bc9000ac95a8c89f40027f0cd18a69996ab25c0a304d0da1a86a577bc9000f1ccbab55671e45abc800093d2683378e0018f32e32ee64000b11460340680001ae6406800,
0x53877965ac517c38c0024f0680d8c14fe19a378628da65ab804d0d879235049a9c3bcb2c5f1a94cc106800e3002bccdb9061c60017c2f61c6389159582a08d00e95c43c38c00003010bda80000a00bcc008f65f07787e1de,
0x5e80047b1d800c3ec7e1c81c600179af420cbd00024f4981157c00006667139ac5000b61778d63bc0019832033c6dc003be12ef203987e77aef27d0e31c60007183008a65d8ea4c13460a7f0cd1bc3146d2e07923606a093,
0x1c6002490df18c6a08328d963408002f3730f240010720c3ecec9060013cdcca544a60cc28a731c600006b3152ac854b8770ca1e9cc8e301a000719b70e61fa7d4925f060962cfe5b138a6cc751bc3686b09a3bcb2c49a9c,
0x1c72258fb2fa061cd9dac5574aca870e30013cd9d5030966516a99e184359762ee13069946d030009c01919e9f73b16a89834c33978d03000951298516740003bb1e65ca44be8e30e61f99d33b09665019ae37934095d4fa,
0x1a0001006901a0340000d1522b07180d00038d98a956421dc329b7a061cc3f2f89f5249629825c6b62714d98ea3786d0d611eb2d4e1065e60047b1d838e3f071800a0665d5aab492540c0024f49c0cc28a73a06000588a3,
0x19aae2348e30013d871a7d860168718005a53e06631d4f49b6778028ea6d0d900801e774078002043a4771be8ea00171af016ecf4003729ecdc53ea6d6de12023b6e86d3b9b6b6c1c6000b295d49291c0d820000e459e80d,
0x9c53d9941d862474af7a02002182d619e6515c2718400e610a634c5088248548469ea80c243122ca3e2c959a05cb406f4871d40019a1a62ed3dac83123286baeb8600003d86a85acc9914ab0ec1802e8201c6b48078c9,
0x51d4227b0630e81fe3a9661c6000b35034e3404ca0cb5acaba180842cc0001c99a4c6b58248cf1909e95c1891acbae818008ea9fd3d8428ea000cd2d63293ec2e0544a51d400475108ab865d010723b92c1660043d4de966,
0x52e1ec7180016228c718e300038cb30e30005998fb2f5293d83f9660001ec3542d664c883b1d70c0a894f081130c98d2d0866a9f539ca308eb616aaf117633c592cd18a62d64a590c45980009713838c718001c6c7d97c2c,
0x3a474800175a069561804f0b8a2a8500016228cbad06a07424005035b03286b99f5a4bbd3988f3420e5415030002eccd503a0600129a5586013c2e4eca0c0013ea7386015023a8b4db3a047d0300094d2a85a86000071a95,
0x749781e98c57693840acd0ec3312bab10c5440005035772fa790e01bc3483b2f01aa2f28583999e749cc4e13686d4478030103c8dd3271e01894124b09342c0027d9bb17d3687011ea98e93983686d47950b000420810f9,
0x9dedc8013716dedb9b6b546a6d45a834e69a6d0d90eb1d6000348e31c6000718a9158e5a84b3152ac84db86a0c1442858e300142c498ae5394141f84733c9656c0623a0a865f076a160028550ba160012ac304b52867904f,
0xaa150312d54a865cd34fb66e261aa00012e2700780f000c7d97cf61d60003b0eb6a74227b0510729916900f9f032466a4c4f51a578062084ae0d52a265817c078004fa9b4253530009519d0554fa9b6774f86aadb24d2d2,
0x4dad4e7a047070125292634b01cc2eb1e87d3bc005080a20e532355000350698bb594d500042d664c887587601f3ce4950e934d50078006a8b62518d71849cd382f0a10ce8cb9a65d89f84c3540013d8698bb4fa9cd654a3,
0xa2745288af41c27e40c94f4648480c14f001448fd514000548a531761259e8980002c0550cd120005a0b7b098f880011d1100025c4e4758ea0023aa7f4f610821a548ea00277b1f65ea38288734a91d63a8000c81e9aaa7d,
0x288bd000354924b615d0ca33d269692540e815d318379e049cf99f12887e40014f63ea502887367653c000640f53bdaaa7d4e73d2488550a811c3a0734a8cc0eb9b7084b595d0c316ab95700da130b25529854c81582728b,
0x1d039b306413bd2a26433caea490b55ca368c2ac99de0002b83e9f89ecb39651308cd5294c9de001399f95ad3bd25c9a31c7e4000740e6cc17a19e09caea318b54c8b946d1855933bc002540ae98c1ba6d9e049cf99f1,
0x29e0013fa7b0847e40027d942128d324b8d21cd292b833c53c000b114603c0780001f1d4a780f00053d38a7f9e87e4a78003f2c7d97a943281cd6b2d5934328fc8000c81e8fcd089de92e4d4c706e110c72584c6cb82e9f9,
0x72991cd8004fb2866eb530846992589a9fc1cd290550a867945ab891e1599e8b87da2f1f72ca728c658d167728000a7897a1c6de4d07329e000fcb554fb284a784a08424d258740e69482a99e5703496b39a73661c27264,
0xe6a91ca0005e81d125c9a06e63d2c2d50ba6398f394000e6d39c9108e1d039a6d8b053c0000f662a5590a970c81e8a7bec72803c003944ff380fccf449625c399b7728001cdca19bad4dca24b13424c3a2a672800028051,
0xa6a195d09816aabe87bbb774b49718da172b25ca0009371d525c9aa1cae8ce2d83402d5382e331c3685cb2e592af82ec750001d039b308b118d5d50e184359692eb69c261a6aafa1f1d40027d4e73d1ca4c76a692c47874,
0x7740000e8192ac829dc80073343a8549a1262b8383b89cf4152abb800067a17ad55d0345dc00016228e84b94912c7d97873934cee8719c574edc000640f453dca35276ed45dc3507731d52a33b98e1d039b30641160db83f,
0x7dabc5f71a47389f01ccd16320740ca0a4125418c800a06aee5f4f21c03783b3ed0e0bc1f70bc7741895339b11ed4ddd00067017d93aa1084ee9a93516a0d39a6b983686d4793ba0009cda98550a867847ced772c658d167,
0x23005870a14368399dd8009c2004e39ca2003cd7c9d600aeec0049a4993e5dd0000e01895335411f3896939c000c9d9605f0be0018cd03774aee4d4f29f292d8c8001262ba828550a811c1f99e5b07415dcbe9e43785e076,
0xe7269dd4f993692c2f800770fb18ca5586126e50cf209e171a92bb49ed443b3ed6a0fbddd39c64e17c498ae4fc0f4d233719a3148c19e5b07402f800776b6169147230fc40b3f04288280d118000d38e834d28efc5f83bb,
0xe734065d010a26692a2d63293ed9c8545746c4658000ee1943d31e65c3003a073414950fcb536aac64001184fe9ec21a0a000d542aa6d92e4600042d1d61dc2f80001e2a45605f01e001dbb3152ac84dbbdb0be17c0005f,
0x672000d44fe16ab61788ce738001aac914e6ce4003be12e32d98a956421dc3287a3f2e65cda7d943375a99a69fcc65debbc9084a0f49f026c32c001b132e93d268556320015aab316a6c4000b11462718cb1f65f0b14705e,
0x4ff380211a663b3f84d4d89a4b60ce0c14e614d3290676e004e39ca1e0ce4001b436a3c9db80073724539b9c00028d9cb39000ce58fb2f5281cd9d99c574aca873390001dc3287a522cb839b3b6729fc21a7b130e715d4fa,
0x7769c276053774000271974fcee04c3bb000ce4ca0d14e014ccf4fb5e2261dd0005aabb06b3b8000b55770d66720012a253674155398cb00017c6585f00032d9c8cb000ce598a956421dc3287a36ee643987e5f13ea4939c,
0x65c53c6008f9a1344ce04b5b06805abc95c740a688004fa9ce7804335015cd00375b0a04670985e33440012824e7ce680009e632ddd2950eeeeccba4f49c1442aa738ea0015aab4924eec000b1146e643bb1f65eee8629a6,
0x3943c26880016228e690730fccee4dce09a2eea7799c5b06805abc95c73d15bbba0001dd8f04ea053d00027d4e615c29a8b9de0015d2b2a1d380004895221de690008c61cc3f4d19a200268b1f65e672688000ee1943d31e,
0x1e03c0000f0be03c0005f1522b23a87e0be001dd33152ac843b86536ee643987e5f13ea494d1338b62714d95a43585a88f596b8d4e0de1b4419798011ec71cec0fc0fc0013ea739ba1082999e4cab60608d520cedc009c7,
0x1461a82f89c92475d6b860544a78408980fd4227b051072b61394a319435c180312faa3578268316afc210624c617c002739d60ccbea720fc00007cf84de9b42885f000b51690d401e000468b001a0340000d01e034000e3,
0x3000004e8a80fc03e7ca6f4da0d828a551c60016a2d201e3555d80f00028e8317501e64d37a6d0a21f80005f0f61fc4131f65ea554a0b11462584e28e0c73aa7fa520669c9379948bab580785f0010b54bb326443ac3b0b1,
0x3529559c19a1bcaeddb80073b3e5cf2b195328a790764ab2f8cd4d100003d37cf98ea00139832066678232d84de23c4f29c7742b8e850497d4343b24b542189dd0005194321805a9beee8002725aa65d798001626003f09e,
0x76e6796c2e300092e792bb874ac45d0cc5cf3740006276eb626cae33bcf246b2c034c36c843001cf3752a8350630fd271470ecfb4383f1862fbdf8239428069718000733a66e80069cd35cc1b476e00c041ba3924259605c,
0x4a4e5c002724de0c4ca2525af174608d5978b7d5c0b472e00071980662a559086a36e181dd3526a2d4171ae3000b8c1b0514aab8c0047573e23c4f29c5c6b8c002e315d41286a5507214142ae3001431cbbec9a3374312e3,
0x5306081983616228d49b3c0eec7d9799c0be001292e313924962a7365ecf0c006485ccf0002e5a10cf19e0005201f839ae300017c430610f8a802f8000beb8c2f8005c61ec3fb1f65ea554a0a312c275cbae3000e5c19836,
0x11d5a9c9b0a29559e00016228cb3166000cf0b33970f61fd4a1660014243f09e72e0004e0960fc1ec3fb1f65ecf24d83e3389493d2d75a833cc7ab86780013926f098651292d78ba3046acbc5beae05a33c00017d9a324,
0xc21f1503940005999a32453126c588a3678d4d7189c924aec39c9a496e5c4f39463ecbcce166000b58c72714e011dcb8004a4ae0d035300037c6ab3d678000b333152ac843d86a52ecf04e89e36e181a996600142e88353,
0xe0af5340620850c58b3172caee80009c0fc1ec3f88263ecbd470632cc9c93783006265022a634a4b5cc245d1823565e2b816a3595f3b70000cc1b2522cc0002f9660be000b3394668c914c0a35261dd8fb2f33859800086,
0x3005d4eb8eb85b2483607670af516bbda774600002704e40ce17000690ea418031708f54beb47754e0deb346756d11d634375cf65d7bd8760f5dd93b37753d9da2d800435d7e300210ee80027306528c23a8c5b092c698bb,
0x7c1cc3207a1873dcc047111e27953898510e5d762e630c38c0018e56237c692f057c2fdcb8005ace5d588df1a4bc15f0bf300000c033152ac843da972ea38e4942e5ae65c7180076f0b8c01800006003d87f52860000506,
0x18eb24b80004e49bc180310961158b2632ca574c20374391f1210176305c15eac82fc5c0002c5338b5d6a0c818eae5648ba58a0013926f06011529a63072b14000e3668c914c1820660d0b32e31390ba492c54e65d597ad8,
0xe45c90e31c6000719701c6000b8334648a4c3bb1f65e670b800010c1f15731f65ea56160682e05c00017085ca50ca07f0d8b556b8b5186361601700002714707058a1fc424312e05c0001700660d0ce2615aeb50c20c8,
0x75ef61d83d7764ecdda0025f8718842c50009cc2a8470a867d3928c5b0d205d97007ebcc27c5f3a8a484789e5173a0ea00068e1c1a3268688655a19d438a7100210c1e0754ea000006020791d43a8002781293d47c89b970,
0x1aa0dd5c42084308a11c2476e91d8b1657740000a81b0387f9db8000f61aa8307e2ea272491d75ae181ed1d40a20e4cd2725b0d21d48d733eb154909e8e2bbcca9d4000e15ea347754e11eab46756e0deb344758d0dd73d9,
0xfc0003f2940ff418ba99a0fc001ac09c12c1f94707f10418ddd05207c671292d75a833cca0c818eae143ac9840d5c29984842d5a11423849096134278510a61542b0046f52c0f50fc0013926f09812cca0450889496ba63,
0x6a6ae02d9a051925c2e03c9dc984939220887b1ea800a0c5d4d6bd40001f998a956421ec352972ead61dd4754e4274cbc925ae1f8000520a2955dd0003a8274dba730c067a26af36b000007a6d9f2750001d463ecbe1607e,
0x5193c1a1bae07849c913af4b0f782ebdf59af808e9f5232c0489912228784890004e223c4f2a75ce26143a8007860d25bd5000271482e34da1c0103d535c37c6aa528d2bc0239a008c2fd7a2c8592a30d19a276ec597a000,
0x34037e34af017eb21649a2226a1d4304b08c98d8b03776e44c0005334698d8b0150365b5db9fb06e44c002f49249ce319a00aa101c82e30e6b616ab8f182355c72b118ef55a43a9708639a3baa70692da33ab0b613da23ac,
0xfc0008931f65e670890000ec19089112000448ce05207c44e494635b0b8c398b518668125a7098e12c221140ba95cc039706e23c4f28d130bb17328830c448002639f80dcb2bb762c4500009c12ca4171ad20e0949a9820,
0x969752b8372280008905107c672382534b4b5c2b84a0d8a504e09651cb514307019031c29a61592610898004e46516b8d41824484e2945aa1b05aac02240014726f0e0114222634a60e0890000fccd192298526e15ea112,
0x11838c3f05f0001f88a07c226a543f000668c914987763ecbcce1140002183087c55cc7d97c2c0d044c3f882108a521889c12c4501f19c5aeb50ca0c818ea1d649844b014c8c95d610908b4113000915189682320013926f,
0x7c6b9ce917f7306d4781c700e2312acdf1c6002790f35767806988c0001f84607e000d61dd4754e4274cbad536eb5e370b51b01816008c0001f819bba3a89cc4e87e0011d53909d13c0c4cbad54aa67a6a07e00017dc9889,
0x2e8000f59ed2585a0004f20b4aeccd1477e2fc08e97322644c0021340405c8e8002e88551501703c80c898000740e52a8f30009cc1919e08ca2d6c4dd0603cc718e300038e490d557638c004be49ce54798007c21c1b0c2f,
0xc401c462553352f95d870178379342e75885fc460005040c0b43f126a4f0ba0359e41695d99a17644d271f50001d9f6bef7e044c8eae7198ac431070862780159802260021fa1647208cf000002c0b115180000954249e9,
0x3a89cc4e8e30011d44e89e36e1814e0e36a4d45a80f311938a6c9de5b0358cf2820605fcb42c057ef25b3935279248d08622105d21824e6000d43b36a0e039e18b696d0474f008c000d39a6b9836a7d4cf04607e3c26e9c7,
0x7d0748000bb9d05d0004753a8ee8718001c71d44609d13c2b8db8605385d139d051e6955411f550a0c6794e29b2691272b10ec1c19aacd2fe2300019e08c0fd6c1d09bb2f95d8620e13c85e0de4d0b9d6217f2e800019bba,
0x176fc5271132260013999e08c14c1fad89ba968311d215c7425f2bb0ec2f1934ed3a4001458562e92f95db607c21d9f6cf21aa2f0678de6bed859325d7dc749af3e4772e627abeb36a561f50f01e4fa4ed3e56bad71f33e7,
0x2b0f95aebe96b8f99f3be81e4001411139c4750ef0ae50b4141ea5a226000ea2550926865f3ed7dc5a09a93c3d2750004f20b4aed589a10c4978ea0002269542499a97cfb5f716826a4f0f49130013c82605a0b8aecb419a,
0x1122302f80011838c4e89e36e1814e1d26a43cda8b501e4230000f27743c80011333c1182983f5b13752d34e0c4140cd34d50b2f95d8ae6c0f843b3ed0e13c8678de730d7db0a5d7dc9a1af3eb36af91dcbea1e03ca7a9da,
0x1c60003b0704c618a18b1662e5944600077c2702fbbd7793b89493e0fc0d9ea1f05a864d259e923e1f8002723e40c4a01f00fc000b32724de0c423a520be0000685f01a0002f8af124cc54c2956421f03d86a52e1f9b5bec,
0x2260013783808e64d4132d5a8dfc6d8d86fcdf446292148a142c9a55d0bc45e8c659a204790e302a070b02291c6000f71f027c3c80012c23e7c8098e32ca8701102b432790ac81e44638c0021a40c564ad018454870f201e,
0x3a8250fa88c066230000f21180e125cf023e4f8f488c00023141a4b34a64d6088c0005c1ce838326e7942ac134a7d4002d75aa360f000037a010dc9b8218750004fc62c594e90001c60cdea0f25aeb506019323e7a0f493e,
0x5e80002a8474deb8c000760ba081010001189c93784790d3b9b6b6c2260002a8589dd0d9b636d1180003f42e3aed20180310c044dcf9e02fa231491f506611cb807e0003ca388384973c08f93e3d27d40007668ed19a2343,
0x6101819ab1e546188933d49a6b500a81c3267e91482604c001379f20885010b81b86279c931260001d8383354e49bc2203842e9621886266a001ea4d35aeb52188c818e2e8312c966a001294bb0ec1c010308000cb58e993,
0x1dabe4930003726e08610c0001d83834768cd11a19d412838dea0585a9438638ba592ba8311a5862a0d2e9d207638c0026f0880e0c98e34b0a156a1980c46946dacd66e31871800138258899652bab8e773f72524f9fb2f4,
0x2e049800270690d1d490a424c5c1ea0583eb1c42d98751aba8d29260001101c47124c00171af44e0d2071a92148499ea2d43262e9751a551a16c7911f3d07a49f0e30009bc1c19350a694931260004300180438a430000ea,
0x23ed0c7934433e155a3272690139a3a92148279429875d0b9c6c826000b8d7a2521e447c718453269c96a3d424c000f41e927c38c0005a09e1714507e0001f813026000098eb9e00c0431a1b4468c38c930260004982a847,
0x258500f91f50012f1770c63a8001292b633e748002510fc4984e4c73ae78071a4b21847da18f268867c2ab464e4bcda42b768e741490a424c0003d86a6defce831757e8fd5b702604c0001307e24c272639d73c038d2590c,
0xa0669392856901305242d68ed18e906021827171af44de1c0221935a88782292600098d7c86202a8790f0003c0431a23432180018b3172cabe40021e44c89c0b81c2ba8110f0002b4c5c0d81c43c8a4ae97b03e8210f000,
0x4971998b8004a21fa639b70a638d25ab76c44848f0636ca34c5d9ec6c8ba964b4809cd8c4a19568e9a9a30846893f1a195a37a83c73b08000320652b757033d0f0003af2144e26f5a864ce9000a0c5d493126000499dd0f3,
0x428480026a1093f15295a12883cde8e766a00129250098c20004535ae7490f2d46cc27221330640e146bb0862ed21d4b8468eea9c1b46756d11d634375cebdd83b1764ecdda00260071405003370878002714e516029063,
0x4e4d21d4b080a811d71b66139109c2b47754e11a33ab706d602803950a2904a2d6688eb1a1bae37aebdd8002762ec9da3b36b800128a4a0fc0fc270636ca38e2c3646c4b59b1b44686cd41821202c074fdb5800084907a09,
0x618d984e4428b0d94dbad64e2d915bb4809cd8da3b466b0d1019b4366a15ccabb7592464b2a470440ad049190009bd4303312c2525ec6336ea948f2d75a8adc421ec18e9a8272c90aeedd359190de59586247044c3000485,
0x719051a6ab85d4e2e0b18f172611c541763aa01c4c190c625a0d41b54b0704241d83cc3029cec0ae9a037b389545c921a42038c30002634b015d4519d6701bd66c1f0043dd8030c0009452807e08c14c1fa4b1c618db1121,
0x758adda1bae1acebdd83b1764ecdda0025f471480901000b5d6a194190addae8008ca9bc3184508917531ad466a650c20c15ccd60002b756c3086b2eb66a00138a721485982903e4a515d6bad419031d5bb8d826d38678ce,
0x6bb15e32a6f6b018c228448ba2584a2f94c72f5982a502a06c0e03770ad1dd50b5186210ff38468ceadc8832706cb0379015f46115b8d6672b3c6d06f000b195e0da724e4d7a8f51d440cd9afa000bd57d8035ea000ca344,
0x36eb8c4e10100114ce906f0000989307f104879ae1190de2722132070ac5dc2348752131c1b47754d19d580a5aeb5a2bc588ca18c13000688eb1a1bae75eec1d8bb2766ed0011c538c00c051b801400186348752c202604b,
0x1490b5a3b4621827171a6f08a7d4f81312887c8930004a21f88c89c21931da324a1c647c7919f0aa9c979b4856ed1ce8292148498002e35e83c88f8e308a64d392d435a464004850decc95c8a42021401ca8520200128a50,
0x40493101000499992b9148bcc28850072a14930004a21f97d09c98e9287191f1e4154cf2f35e6001718f243c114254c74e4a284b1a93a4be80031d1c647d0f000070649402d4978634e900024c144280394e4a15a404c,
0x50cc5c0045324cc30002b756c6797d0001a62ed751260004043f88290a1bd391260a00e5428a45ac6515b997190ac031a584c60c0808004a29403f04e08a1517183f49438db30636cad89b23634240580e818420884b2926,
0x6c000128a5008cbe92530c17618c5227132eaf9648b26be00129b22148c5d90250138259ac2b96b8d78640c95aead8ce317000cd56a19c6bc0013926f08ad7000453618b5d6a2b7190d60000460a60fd7d30c5726dc4e096,
0x55e3c4422124d40580e8303f6d7c000e7008848dc9b81e2d800035c50c0cc4b0944b8abc2b8844d4d7c004535aed7db009c884cc1c28ca6189c5a43a9708d1dd538368ceac0530c0002922c30c0c6ac1860006b0d7452271,
0x5cce4c0027207cd79403915ae6715bab6192e48000c856e338ce1845d4e44002d64e26515bb35190d80002514a01f82305307e928718636c4d7db309c885161b2ad64e2d91a404e6c6d1da3344686d80e29c637a00c4a1b8,
0x33a18ddbaee62c36967b8d308e315f38b2f05cdc5243712e5c0027285d15d6bad4a1c63dc8ab763ae3431b8c716e29c4c8802c06181b97000d80523926c0001c935d096e54ca19c726a15c900056ead99a8c972a000c20c1,
0x7630620bc1682904d5bab0a1c0280048802c8911322704eec4002d64e2d21d4b8468eea9c1b46756028050006c02584a33064116957b85108e5da43a96ba12dc234775515c5ab8368cead37b5c50a0282203731ecb196832,
0xa60fd8ba124e40580e84e420594ad227768000f019756e35093397000d71864c743c3c98bb5f00113419b17000ef9debbc1e4878a08453e67b18f1256180018b882618028050006be0280500072e2722138501516031867,
0x72ed74002b9722b5d6a0c8726000ce182584b0063391000e45ae8451a8609432b7584f2466b5d0013ed403c9174e456bb935cc609610c67220016a0d4304add610c5352bade48006bed984e4c749438db2b6223ed9079363,
0x90a6ddae09d6ba001c9b97202000dba5213ab8c130001622bc0500a000098430610f84040507f0d894d9107e148ed1ae80a000d744e393096e5d5c9975aace4cf1a651ad74002724e0c5dc98006b80f98ba5a726d744b270,
0x292c4dec00044c89cbc3d7000f24929417920016bad4190f58001f03d6494928003e67b092bc90009402305307e0cd4325c0aee5cad15929a839da00060b449cb8005c6d70289191e487a7c84a5a911cc12c45803190f000,
0x8a6f9400252570679f20001bd1a5ec8006bb215391975aeb5a29b5d000f5c0aa456145e00c82243ae48001b713ad61ae3b47240f9eb457338ad8648d616acb56245c0e03692f2cf0681a14e3d87ae568ac94d41cd6000015,
0x102635341190013c827abb4e4e4cd689d7acf9c001b713ad71eb02604c000132559e4aed5c0d804c000131ad9e4aec130007cc1fcdbb5d150f95f300052e290541b70d8181c990132eb5d6ac6e16ab01f30004e265d6bad6,
0xc2d61ae3e704c0025b8367ce0003e07b0d4fcd4bbf404c180791190003c92ac309e413d5da727260d84ea5a4bcf58c68811b6b34790007ce4644e89e98ee4e6e8e332e47d6a8f233c3c80035c7ac4642c2bb1bc2e1622c0,
0x98360601e4219ac10177c275deb5c7ac879de35f7920f8ce04e08a9698e8343041c22e2c2724568aca0e63606813000726404cbad75ab1b85aac0202001f384f4e4d60000f27743cd3928509c3c8001b76ba0984e886,
0x766ed9da82600002998b217324641300a000099f30260000983f88236ed75f289d6b8f58790860c2d61da457338f255b04e1ac2d62e2c24d8368422cf04c000792527c8be86a8f20013c8292b84a06787900052e29013026,
0x4c00261c632cc1d01008c4e2d21d4b8468eea9c1b46756098791211c61117cc3602a06cad1ff49207c16a3303e000f89f32883c80005b35c9fd5c44f1b0681ab2d69dcd11d6127244d0dd71f137aebdd8140004bc9d9115,
0x338ce95b8e30e6a415809ca1c07c0046356c2704b0c966a38c000776defcc3b3d47e8191b72a71482500f873520270133ad6860b538b4868ed19a21e05ac07c0005535a9c16b3a9758ea9d582d0006f4021b837242c071be,
0x618f241f04532ea18d4aee3a8334ea0005e61451980056eae46a21e000cc9911ad23200229c6390a2704b3604a01182983f50c404000770ecf50322a712840439a904962726389400118d2909c08c14c1fa862020000fa51,
0x5262c457b8503e0280001f0fc2500f800128404ea09400075263a330e6928ce2b7561438ea0002328785223346600119a7009c65d46b3934c8cc00053340b54cb8d1514bc4d3233000ef84e09677aa41de0737a84650f233,
0x55c22c342940fe1b075a531580e4cd258573351ecada2fc30960101000c8d99c7b1280003e07b646ccd4ca5315339c0699f5725d4690e01842657601f000b616a8cf01a00006b7069efc85309114202805000014cd192298,
0x3700017d9b80066e00026d2e08cc0001f63ecbc4a0860c24045589913ea391987063ccb8ca101000ab4341d40fe1b129cb5072669942b9313439602eb5a62dd198009125d53c26e08f25cea0008f61316ea713345d400394,
0x39a73003af20011ec262da63cd5dab249388414e6807398a28000030106e92480038e720041c80001f03db23666a594ca539cf2b4068ac6b61542399f6b4ae5acd0e1bc349abb5646666d691b813e6e0001b820471ce4008,
0x3a87500007c0f6c8d4c84f0b81f854a7013227e6383f50c6e00010114e2b4dc31f65e2514a07f1d694c56505334d6c23ab96b5439acaf36aed5924af213e9b969c7b202000e42f2388c78762f2000b6806af3000924e2105,
0x158d6dad3596aed5924b3913227d55a8f0e0d74001c83884099c800370c7d9789410c184ea4c75e6a503f86c5f22644fa6e09e0ea73a8007ec300007e55c9d43403f33cae4cf8bb4b4af8bf2f90002a44e0eb51c1fc41063,
0x5e400080a950f8c8d99cf220200080af2202001860a715b31d79b5d63e2514a07f1d62b14509913e9b827ce70740fd402f2000a293ab5b6b4d65abb56492bc9450009cea29adb596b4a280007c0f61a991b3352ca6673cad,
0x14e4608c000196bcd860775221ce701a04eb39dae800646ccd4b1ae0e73818600015222c4e2f20c81e88c07795cc799718e4da9b829118000c8d99a8f0a416c1b4ad0e01cd36a7d2302ad388444c6a2c1e118000a6549077,
0x5753ccd033b0e70c9488776ba0013ace76be0005489713829d790640f4d743bb1e08a13d3735d000c8d99a8f09e172568700e69c543b5507e9b64bb5d0009508c1180004618fb2f6741482899c4f02a644ce00e64600035d,
0x66694d790a79ce15447af308e8cccf99b572b4a8701f000cc54ab217321dd91b339e45d4001182ea4600035d63ecbcbaaf3528d7ccf2ba9e668039b3b2ea0005489c1d65d5472784dc1cc3a06308d25cba8006babcdaf99e,
0x3e6e00f800370c7d979d498ebcd4a35f0fe67875ab911e329372d38f66e00007c0f66e191b335e429cd608f98ebcd5ca6d19466d691b800007d8fb2f3a8a51af87f1d694c4799a08e9b95cc7ba1cb4c0f8000f81ec0fb23,
0x5a634c5d8ca590d740007c0f6c8d99a535322a4dc19b5b0b48648ca572750002734da11cdc0005b4b4c648ca5725d40007c0f6c8d99a993582a55c901336b61690ca23000139a6d08c4040017503e07c0011820207c0f800,
0x92e49c911ec6ba0019d2994da1de7c4ae3a8000ea11865e2514735d5281fcbac7b4dc9d4231180007519789451cd754a07f4a65d63da6e4ea11cea00015222c538eb7281fc41063156ab44235d8f69e13704792ed74002dd,
0x4e61486580051ea5839b5d0002a44589714e7503235d0ef2b9afb604f13002c1ad9b0cf1700ab31aa24ea00006c16cd74966c00015d2b5190d7c00323666a3c2903635c1cc3a26d5743495abed7dcd742a8404f6d74004ee,
0xe8ae9b00b81aacf1690ab70a0e93203d50ca20c82c95de2fd440004db3c5458bf320bbdc28005321de574f86be9b53711909893cea0004a832c65800196c7d4733a0a414439a7891232c001d4196d743bcae6bf250d0275,
0xeee153727508c7500004f0a493dc28002eb3ccd60d2646eec3ba880002a44589714e7503207a510750002886469b93c07708a1265724f6be64e604d8678b805598d512a200004f0b8a203bcae49ed7db0288000ccd479ac,
0x52e938548554e6a20004ae9f29b5373853a800191b339e44600009b23032c65800196750658003a8a39440630e61d244b928f69b93c04692e750002dd5a63285d0cc58ee48000eb1525d63da6e4ea119440003a84054435d,
0x4f0e6dd50d29b0ad63c8735f0160d6a895c0635d50005baeaa600559f5355cf39d75400127af832e1ce403aa000a5c54bbb4ea348cf2da7280027904f70a93c1b288728b693999e5100005488b6c12867d08e0e8a99ca000,
0xccdae99b14ee55ca0005253d94c85e56e750ba8d25ab28d3aa70098a20000a796ae54361d40001ed790cb00007df60cb03e00065b3152ac848c07c0ee194ea39f134a21ca07a7546dd3a87333d3ea4a0cb0002a445897,
0x7640002627175675d5bad65ba349d80009ed28d5bbac75e0013aa70098eb8002d55b4349d60005101fc413ac4dc9e023a7592e29c31b955e8b596e8cf51000026271756addcaab614e324ebad35ac349d600033466d6ebab,
0x5aab69d60cf56eebc003ae75eeb8002884a2ed1440007681fd280460a60fd3728609e29d389d77680014c8860c2ece639754dc1682e1ac88e9ad5b9810d02ed5f3b400029e5a86c4a01182983f50cecc002d65ba33c692b7,
0x3342ee23a6b3021a15f1d40009467b03956e378702d05841a0c0a587680013727508eecc001d4334945d99d40001f03da9951000065bb251032c00288138ebdd707f3ae9c53c04f0989454400075c94651a754e013dd7000,
0x4b0605db00071aed1c638b768001cab8d718e2dda2514a01182983f50ced40038a712ed1da000768c8d3727810c18423c970c619dd8bb4000e50cd8860c2e4831867762ed000299664c88430613a85d5d9bb40b4170d62b7,
0x2329512784f08a9b9af800574ad5af8d25a6750000cb136a20ea07f104ed06580076a29daeb3064021830bd47c86dc232fa0b4c75da4470c65f9c92be178ed000251768adc64ad365a37831ac276cf9000278766f500003a,
0x310b246dad65c034061ac87c80012a3e46c07503bb5d11629ddabb5000c8d372780ee0e024b1e65c98c600747c80001b3600b6ae8ea077666a3c690e00e61d1760c4594621318584e3230268404c4ed4002f253226c3b9d4,
0x6cd802daba3a81ddf6b3351efb8398747c9230204ee24e4e4f63e50001544617a2ba55d23a13038f90003b57ca13d8f0776ba22c53be476a00191a6e0ee1158f3e500013c2e31e50e1dc1f841666a3cd60730e8ae9310b8,
0xf99f8bf07d0621648db5ca8c8b195f426fa40021603a06119232000474afb0942c061f40003d67b4a13e6000951f2be5000f95aebd40eed80ea3e500022df2b234dc9e03b8493a93006f8b835ab95700ab31aa25f2800,
0xfa5aebd40ee13cea24f6c07500008b14efa9f4b234dc9e03b84509275127cc01be2e0d6ae55c02acc6a897d20002785a0b8fa43b9d449ed81f4800666a3cd60730e8ae9269ae1be2e1f6be97defa40050708c0fd3d3ea,
0xb86b1699759f033053a860fc63055aed6ba0015d21e6760002d05c4d6ce800251674c300036f7e6fd1b735f0c81e8ea1d40007504e09b618cec39c4252c1dcea0006181dd488739c0d813c2750aac30003b57d8f94ea1d4,
0x766114250469f00e024b7711694169b761c0dd65e0c45c5360381256e6dd08e9556228600e31100013c2e1ac5a65d67c08b14ea19f50414f80d9f324f272478f43b5000d75373b39f012453ad37b238055cbc512631ae800,
0x75cc44002f46bafb0503119ec0e428b854dcecc2284a08d3e1bb8a749ef9892b357dafc5b9b767defc1ba91d6e8c440038509e1682e1ac0bcfb5699757df3e06608b14ea19f518c7ccbb5f88ab7e0a89f406670a001daa6e,
0x6189515d31113826dd79b77641cc6c4e0618001889ac4f09b81c04908c649968730e818d30b11000b4cc931d0e61d031b926220015d2b71a83556eaba000951288520a29e12a000532cc99130c676c45860006222704dbaf,
0x34221167b350009417d05433e34c5dac858e210d0a6a61800027a713a8750001d40c619d9d3ab56cac0651d40007501d3ab56cbe86bc994c2210d0acf3a80012833a5f467c420d3176b20ea000196750658003a8c30ea000,
0x11ca844246f674cb1f683a7decd5c2afa71ae31c5b8a7129092181c66a001f311d7e2fc1c28002b93f59a800764750ea0003a89e19a9d4000cd431b5d334ad9580ca66a0012824a08ed740030ca106681cab65f435d30a62,
0xa0ad97d0d7194ac031a614c4684422cf6180018635d0c6c30003e709e1682e33576a0e9c2afa33ce34698bb718e2dc53897621a0422c866a0023a3e67dafc5f7bf070a57d0b203030e1400250494119da8000c6e794e39d,
0x305711322f038f94002506babe82385407e67831b65178a261da9c6c8b1c2b3ed11cfb950ae51085fd07be52b68580b01d3f6d8db11e83d44fd07800910c140b3e5000554a820f60a0590780066a9e186335000c30cd039,
0x7541553ab350006dc45baa79013d26a4f07e1553db35000a20430610fe208db88b3a8fb05009a66ab76790e01bc9e242a0f7ca83c003e50c619dd8ad083104e0bc1482cf940029c11ca84423385a0e35c638b714e2644016,
0x7e27b4f61422424bcf11e7024048002449fa0540d81c44e850a83f0054fc4f69ec284484979e23ce049f50007d24e49a9e87d2000f69ec27e484f43e9001299594f97540003b8650f4e644d33566a0019a8739f4be1b0278,
0x27e79c0030502c055221760013c82785a0b8b7629baa0e818dcf30c73a9c5f609a54c238fc83678e179f6bef7d20e9c2afa33ce36098bb6a8b1dc6414108e2e0b38a82ee260cc1a7d40580ea270569080e17642a541f802a,
0x24abe81f99e71a2f144ac77185fdc5b8a712fa52224248a0ac9280002a06d819fb294fa40014226c7a9c28004a0ed57d0470a80fccf0636ca2f144c3b58ea99b20560bc2397297f64c210bb15b6380580e9fb6c6d88f41ea,
0x3ce002794a6754b767c8d4560494001b71160493c48524a048001250e8201aec91498e6c2804a0cc9b092800618b75d90de7d82804d1e7072140929250004965224c9f24940006373ca99cdb9d11c21172b190bcfb5f7385,
0xe61d1c91ae4f09b82ac9722800191b3335c32c000eb5321f1af81f00007db83f214a2540901200032d98b21230a5d88b9f6cc0480900041ecd4090120000483992502400092a783cf3e52624a0a2494002b25612906a2dd,
0x1be2e16120f000f9d37cf85a8b4d0f1ac6320027b0514df3e16a2d31be2e16120f000a21af91400007c8a01f0004518fb2f24acd19219c2280003f882528271470637251ed3c26e5c725c928000f61919a3241964504da90,
0x640a59d919f10c9c53c1d40989458c8000f61919a3241961dd4989b5201cc3a39235c9e13705592e83c00299664c888a31941e4500020f668c908ca0f00021830a0f41e0004e09b75eeb98c80041e9458ca6e9f0b51698d4,
0x448252a0003d27a89891400007c8a20f4a81fc4131912ccc14b32010c1855d09b76475037a514f0ec00f8007a8f9d3798f5a8b4c5a8d51beb095d0006689515d31113826dd7bb21b09500007f104c658c8007682704dbaf,
0x33cbe831884176e692a00090ac316ecf21bc3812a35d4a018db28460a60fdb21146c4d8d0901603a06110a202f42110826a0ac884000390a0f954288a11cce0340844ae98a188325f41181fb8d718e2dc5389484914a882b,
0x11c6904232c114c9d5d14756ce35c638b714e26443d702c51c001477e2fc08e95c2e72210a14b0388c4a38007ca35c6e0be58eb90bfaba0010c595aa107a6919baba2aa52c8ea31400088d2000484f5ca4aba000941dab3a,
0x36ec444306152ad98ea3ec14026910a789e413c2d05c5ba9501d1a454c238a399e5f4e345db8c734e2c4238a658e244548802cf5d13be52f207c0024d28efb5f794700018c33bb183105e0b414826ad9580c934800153261,
0x4db3b9a1193252d055ccbe680378690e01921d83812267eaae4bb3e154189688c45d8fb0443ed7dc7b42d8367c8db9b7b716e4750841c3384025108005f86c8011d400144a1b1fc2c451c0001f662a619091852ea203f882,
0xe0aad318aa0c4b12188b8302c59eb17a2ba55df608847285d023ed64cc940d021030fb82ca1342c10d1080052c2a04b1d43a80011085109866d37a728dad08c98a20e0d055caab6803804433f67c750841c3384024ea000,
0x44200137a6d774750002535c66e0dc0003a8180dc1b8000884dc0513369bd6c193192ae4dc00012c885108004423cc288500989bd391930922895ccbe1bc1d8382ab4c622031326588605108004da64c1c0495732f86f076,
0x37013c2d05c358ae45d0cc194751a1046326d05273400ec1c19fac967c189188604bc0d9ae0a24a84056c19b370000540965562211090838670804a54000a59360a812c10555a871542211090838670804a31000700d9002,
0x5a21d9188001c12f0610c491e1d8382d14c6188ea000370ae45d1934de32c2d836118ba8ae9a59a6edcdc0001bc348700c95661d838122370bb1eb0c4196b453786292e6e0003ec7dafb8f685b06cf90dc00001e6e007800,
0x383886da292c05a57b0e40001d8381224c67b43103190d0c4aea174620002d83611857669a180387500029615025a773f7252fd8dc2d417037c65a6f070125429d4572360d2ae24621c236ab33306e0002ab4c6220314ad,
0x8627f0311554408500c129000c58ab97a4720681121328e00141a824b0164440625430c4a3b162aa5888ea140564a4004ee7ee4a5fb1d44de7d41c04950a1668923195a4e4f68313312192c2b42ba1888d99342ec096a0e4,
0x188695601600004a5379935732fa873ec7dafb8b41392767bc948001961602d8362524a400129572328a3ad772666094800a1c325f614797c1c09492900064c5d0cc5d4b9cd28884f851c000767dafb89483c28e0540d81c,
0x2b25551ba400345800029649a2a04b0760e0aac94ad417032d37b5c07022142ae234a4a4001931743294339a082189361290006e0300e4252390001295a82e065a6f07012542a822d2221711a52c0ae4948007270e0b4800,
0x2521808fa7028eb505c0cb4de0e024a83504694442e21c8000c98ca4de32c1b14728e0005409623e0e0249935a82e065b5c50a104d2a815c42208f8004dea182c036082edcdc3f67ee7a0f711f23e00269a192ba600dc000,
0x370b50658db1b0b1cc4285650104a3800174329cd1b80009b020a8723e51c0d01c4724e49d93a05c798a38003d87aca095e000c6d0c15e28e0000a81c3f84a4001592aa8558581a23e001718e41c80007204f0b4170d62b9,
0x174330312c9440001bb8962bcdd955b672444edba9ee3a8dcdba214000d70658365a8b5d2f0ba1661895f1f5000dac4413a6d4a69b48626d097a18aa14260d8b101a3cc8e4ac82f4468580b1d4000a5854096556578a3862,
0x472001559d41104e950a312b28540d16247260017a163a80005d0cc194cfdd0ae7592cf9d1888274189d2431542e95d33a74a8799189624269500015923e8542081a50688dd40e14a8000f316205686d188001960d96a25e,
0x7e0d01d02545a82e06d8d82741895f1885064742091f3a805c0d2000c40010aa1b058750004313a88e49d2e7310a0c8e84146205c0d2002740018da1b0588c400088274a84f32312c484c9d0002b25350aa394460bc0b216,
0x2d26605c2d701e00147b7f01edc1f9090148dbdf9bf47eadb87225386013c2e1ac49cae43b0700c403c0006208c0fd37b170c0a585409650c188001470c07d5f63ed7de8511026f2d0d09ceb7e7e2d9c9111e276d05cf37d,
0x30697c9d0005c725c3b00001ecd1920cb0eea4c4d86201e0003b26e23c6b4310e45a61880025349c1148f000572ad0690e40006b96986235a94d2704f0ec0015cab41901880007c0d4c8d9980f01e0000789c136a5830393,
0x7be305f01cf4280002926d6844e9a0b4067ecf87d9c0012708e08f43ea0006a8b835c9b9a1341680cfd9f13a1f670001009382044e78d2192acca380020e3ece09bc0123ec0013a08a638222b34c7238c193a00093622040,
0x5212b9bfbcd0e61d1e9c63150258a39f54dcd09ceb7e79c4e9a0b9e6faf3da03a067ee859f3a37a43edd21c0442e95e8802012221e81c174c045d3ba842803c0021408a11131a14000935e384634098d2c2b3344f78642ed,
0x945298390a0a147d80035cf9d9a077000c8d99894120290088110000443b9ac56eae50f12602200128a531e61414287700032ddd251358add5c92602200007a982301f00780001e1ec3207a668c906587752626c514b6,
0x5da221732ec5ee2e86e00500cbfcef9db1e8400081c3020001353972b251cfa817034399161da1f83f0001051fe40ce08ff0003f0801093783f00021d4260a0fa8002ba525151470011ec480a40ee3ecd62b75728789313a,
0x682d019fb3e0cc708e09111f8000028093781980005b0a40d9f3a5163ecd14c33b09e170480a40200400001013826d6d27033c040002900c4b4cba8700bc648648cd1902a04b25c50c1981f841318a9d283b74f83fc7e1a2,
0x42c040004476747a03439d538e79fc2bf7f2df1fdbfa6f6ff1bd3fd6f2ff9bc3ff8010060140380d01202be36c2f848f0380931c4818004deb4cc9100000add5ca1e24c3fc0029563e1313909b1449bd6997551cd0854096,
0x52ac7d9785119e35529ad71369b82311e08a9d5e48fc0004e808010000041920860c23f0480a41f6d602785a0b8dac7f90073e26c4e9b75b41b2370c933c5a1b393527240c1d4ba0a01052711f6d4da5b411d2e689cc001e,
0x12cb51a033f67c198e11c1222188000fc1202907f8de1c040c2f05e0001784ea7536e679d609b530184363170bc0013704608a6493aad41aa2e03105e792b082c08653025a5e1d231831144ae2110178002514a614481800,
0x3f6b117397f28e0001c85050a4e80026f5a8648848001aa2e161105000a55978cf1aab5c4da6f5a8118229924eaae4c991e7923f0003214a6188310000c42905132f19e3556b8620003ec4808f65e9bd473b31aad09a08a8,
0x6cc2744f09b4ea6dc2305307e678361146c44d49c1474b47b1f73ed1c91e0b01260d0b094e37c6f6de9bcb7844c05c0d21f1c80009d24a6cad91b1a1202c0740c1470e11e0b006844c87c0d147000a983426a5a0158ba0bc,
0x5b46783100063ecbc2899c6681847e09d5289d43631723c000baa6e08c1148f3c91f80007f86213a2784d89f528b69450e4000b4d371920c40002f32410c184310fc1203902f0001c8290720001fe378690e020ab5df6109,
0x642945298680d0000340901483ec3400065e6695c90315a260510aa4e46515a2d7224304343b855a2703828e0d00007d88f4deb4cbaa8e6842a04b341680cfd9f0663847048890300040c31062000478480a41fe1884ea75,
0x1961499a2510fe1714b2501502704b04607ea180880002204008000020178080000bc1882f0000c4c90430610d01c04e88f4eab68cf06c1fe2903100052ac7d9789b13ea507206c5f22b4360004deb4c800fc326ae438000,
0x73ce81d0ba20cc708e09110d00023d99b56e378d22c276c188000527ce1dd28b3453013c2e05e13a26d6d270340178002900e718d280a812c1181fa860bc00191918022044000116481fd4b09c12c9bdca2514a011808800,
0x640288360681f6001daa500c611a2c26f1c8002791ac136add3799b08c940380006429442627214426d37b9d0c4b4c3406c5b4c80c78620002a04b39571ae31c5b8a7121b00a81c44c1b0002422ba91436000528a3854096,
0xe00003109d1371614a4635ae69067ab70c40013739d0c49d631b305a863c31000150258363956bc1a0678d5144b5c310000bcc903f88210c1843105e000189ac0701c83ec310001f62744d9b76623ec0026f5a6e74234f9,
0xe6a404e89ba1cac0310008c638c540700001fc410860c2188380620001c04ec5852818c339a4762ade0c41382f0520b0700009b969b9d0e09d56d18f0e0000540960d8e554706833818c510aa7acb5d448c7068b252c183,
0x38c39a90494274232751f8001da8e30e838c0007f10421830c851c63913709d8b0a513a8630cebe9d8b8d712e31c538b1f6000230454eaf25268e4000ed52806308d161370e3000c852883e0c4188000626686715b870,
0xd89d59818f5a8b4c3986c0004146f8730002a04b06c72aa38318705a61a0510aa4e533156994088304422635d8bb4c18b657caf46e06c00035467ad45ae1a0510700001887db345303f0ce2b70e01cd482b013a26e87062,
0xc4178000626481fc410860c21b0310000d838c4209d8b0a513a8630cebe9d8b8d712e31c538b0d800137b5c1c80e02807697418d47084000c852886c0d80003609d8b0a5031867348ec55bc1882705e0a4160d800137b9d,
0x10e1f40000a1061b80000a2481b00000a2081880000a2201780000a10a07c0000a0dc0480000a0fa0440000a1fa0400000a26003c0000a01e0280001201e03c0001f01e03c0000f02003c00010022040000110bc0440005e,
0x9140280000a9164000000a9063fc0000a9043f40000a0f01e00000a0e41c80000a25c3ec0000a0e21c40000a0ea1d40000a0da1b40000a0d61ac0000a24021c0000a2142180000a2542140000a21c20c0000a0f21e40000a,
0xc0a3d8b89d11e9cdf90a47e6fd4823ec136b70828d21c0fdc9e9397ec4a4851ec7dcfb56646e188ba0c42838e2134870000b134e38c360700f012d14214000f71ef10a414002d77266608200052d1204e8718d640c0000a,
0x51e9bc38c5123c0008907202218147c4e1365a4820b82300014b44c13a1c537c6d330ad1598d8194b5089000196ee82d8366681a88710e000438279ac5b8440390110c112e2739321c0014b44c13a1c63591000040c39011,
0x6ce4912712a6d4da1b49300000709701a25c0011c01644488caa12e0007510c12a0001241c471248000ac94d4460580aa3824000257ac40f0fb46dac37deba4c44ba0826948fa6508c5a1f8bf023a7500b81a40047c00440,
0x461b65b26d8da6388f80046c06116a2e45608c11800646ccc8710e0004399206a2309dc2785a0b86b1392dc6d6fb06a8b81beb65f90907e6fd08f0720221814789e23e2055592025c4c13283f2d04d49c9e821c00023168,
0x2f70295a40980f020a38009712e631b8313a08d3706d8da63a5b4ae23e0026085b0a40d83b91f0e41ad4809d136b693a1a01b058082ab42524f49cb882147b1c3b86708e0d1b0160307f11581a2140025c4b98c6e0c4ead3,
0x3409396d4949b11e06fbf22c0fcdfa16908c0b81700028e5a51b24002c550fd16900102ca840a3f5024a44085bd01c5face2d20000b81a456540fd23402c51c000448c50d8949470340b90682e000c6cfe15402c8d91ec0b,
0x14425a771f354e198d0134384705598f120ed10e03430086bc850009821493a09b144a425726d0e4d0a31b41150259a033f67c198e11c11e83d00010e03e1f43c87c0caa4d9a32421447c3906b5202744789b4ea15419840,
0x16002318a813a9b9484ae6841d1a08766813407233f67c4281f19c01602c0000b5b232064ab3016000510960cc708e080b0bc41cd99c0110a242b9a20889a577c4449a3bcce8b9566770640083ba02c001ef4e803ca013b,
0x928980f4000a588909d4eea3d37c510e2198000cb77416c1b33405c1c80886b0c0a3d2e09e102aacbb12005c000881035b86b01700005c1ec3207a668c906581f0fa1e549b4596c3d00580b00002c3929013a9d64a1a0,
0x87715a1018f12d0853d2868442202e03c846aad408fd8481b49e9398f87b21e04d48eedc2680005cc90330720221ac3028f2302793b84f0b4170d62725b8dac398d5102ac0972ab2403d079cba0829953399059eba45f82e,
0x1282401702e0000b82682e0001359207f104a584ea8f4de1d4388638a114656c3b8e90893b98f8462596a42417030d6f8885561b63e0174868f8aa84d00032c2d85206ccd03f88252d215280a813a10147ad40ea1c431cad,
0xb61481b077668a4d8fa5c4d6d14480a40781343929094c2784da840b01112704d0012165c4638e92e527407688274d0383181021a1ad356d024c70c718233a050fd8184e60740f821046090011ecbfcec00509a00191b33,
0x9a00137b2d1e83d0000f44e4cb8600f40005807a103180b695a0ca1e80002613a49c428000f40623002244772e69cd5ace206001272e32d04149c8f4000c7d4704c1369c8798008e910971a6f49d150c71985a6198003e7,
0x13a2784dada5086802c04420a4f49c9ec0cc0023a4630806804eab3520e2031b8796ce18368234bee0dc2066000135922770c21983906b89c3cc480a42143d12509b95a9c9972da062110c74470771c423a5a314afd658b4,
0x1483d16998f5b4ad9598a812c31c6718e4e440c31c6c0db0cd68888172bb5750c60cc001638b95a21b54d2aa11040c0043b0e663d6a0f4000c7e3d84c5a69c8340a21e6001f385b0a41dd9a2934d6c7c1e0900cc1c9484a6,
0x22c784330003e27cc0790a000a256f88820600079a508b640d6a2d30e63cc000ca31cad0818008a83d0c72d31e60018fb2f8b6670ca2d4568328330009821342680009a198268000ccc913b87f104186214744dee7479890,
0x3e8eb1cd1fc3bd800fa0004447d3008b23e80026e088198480f30c2cd149cb897318e29c0731ce0e042d38131e21dcd81aa37e051a0186b420625017f0360703e09703c818965bc221420374d81b51b172282c048b915,
0x59c615750d90129187d01a2a6834179e42860147c2f600f164ddb001e20140001603ac18fd9541fc0012320c0343e8001592aa5352030641c54c0b02f412790a18051f0bd803c59376c00788090003e8028093acc0088805,
0x5e80e15a2841902216e279304b116f0b901200242a4e2141989c09d13c23e212944eb18d982915b91b85213d0661019a47819235a380610af1898ba845127a4f406d26212e18aa555e96c7f0051a2651752d030a014002b4,
0x244e89e11e9d58b8606686816d4a41aa37d680bf5ce36c63ab40120013729051ccb430890148c5d3ac4e012301972b45e83305d10a27a4141f25a0cc350c12c219aba56f0880120016e2ea19a375670660009398f058,
0x19ec7d6d34f27ad5de034e3ded59e0b4d10a925e13c3388f10753c5360f18010f10009bd4732d7662405218f49c301972b42c02e9740dd59c1980b23a48c5b86c800448898b706600110937c6d1e6024000050e41ac04805,
0x624b700b81a03860900ac031a364004851c89b84ec428c66dd6e0ad000015922770c2025c80720d71393ab5b778e3dad3bd71cd65df8d913c23c4d89f4e4cb9560ad1e24512513826e4e8f880500011cc710a5604e0a1994,
0x422840178f10003e90614d1e60012746f274615094ba02c0740c0564508040d0f10009be368f31c8000568720d63646c8001b22753a84008c14d328d90009b94828e65a114250460c26492731e8e09d42c0515e80e0b044e,
0x13a9d41f8460a6994720004ded7147045094939348380b32e8788000123904e89e11ea513ab305226dc5203f08c14e372dc0e714c5aac458036836ae95db0c5578f12a8540a9a401c80007884e9746152e8301e60580ea28,
0x18e36400334526a403a0631c81b65b31f65e67072000046e0c6c844708e19c3b88567238d00c34a09856603e30c99c7200049a100d025f56d0ed598c15a631d631831b2000028d900a0006cb240c23906c8001c81c8358f1,
0x8ac670bb1592aa535058f1000364220f11b2000788330803d12b2d306e63e1ec5b1e20013aa504c22a01f45b1e21cc618b55a6af0c18f1000b522b18e962259970685122404429a1e2001268d90661016a25631e60d59ac7,
0x86622144a8412c364000331e8b4cc7ab656633863ad117264563c3d0c715d47090148ba8788001b218d4732d1203c46032e56663c64a754a113a2b19c16ab086d0b95bcba4440d90009358f0330803d0c7ada56c2a2272a8,
0xc23246b4580c72fd582cb82c1b6188f10ae3914224a4b6610ccaea1b20021ea5d82e6660c2ea488908c20160300acfc0f100015e310e40009b9ce8e41041846c86d1e29d52824d07c12c2226c06e98431a8e1802405232e,
0x2347d89781496cf288e3cb79878c0a81b2da7ec6c8001c8df9be8f11004b65b3ca238f2de61e30365dd1e0f100099cd1bb76140680c94d3fc9180b0f10012146c8d90003644e89e11f1094a2758c6cc2370a4066cd16e082,
0x65e1a0382d30e00006c8ad0e41ac3fa901f82741f27508c14d328ad000365c80720d61fd9a29352026c4e89e11e9d42a833080e3cd010a71cb6a4a12b2701ce520d51be291c12d07022fdc02e75d0689422891e2994f49a3,
0x73a1a0340001081187a2775a663d6d2b65662a04b0c731c338382720da2896886817224163aea0c63054faed1101a0002754a09345408408812d3b8960e01b5360374c218d470c0974cb8420008d92c5552a90c62214d090,
0x2c028050000b80f87d0f20140280009a0140280000a1a00280015ac903f8820c21a0340000d027447c428b0a513aa914ee18c520531c61181f93a2289949a9380da7b218aaf09c96c1831502c07512a282a61a00026f,
0xa3c2684d00090d1f1550e00003c871646ccd4ca8f09a1fd9a3241961a0004c38981353bbb535866d6e11e09a0022185209a0014433464846465a0f03e1f43c80b05c00005a789806b63c2db016002609ae4ecb74d680b,
0x31d0c619b8c5a2e2e1a26906b0f5c5389484198a4877000f9c3bb345bb14c3b800664c882a86f4ee210003236662514ccad1201fc268840ea1340033464832c4800052d1d21d84d8401d031c2184508e1207002e07117884,
0x8b665c6bc6e598b40369a64d8210004c10ee1dc000770e42103fb34648a4d4800b1361dc00332644a497a09b4ee465f3b341080023a0840eec913b8820c24962126f1e8b75c92d38a618cc7ccc8d8b695b2b31401b5c68d3,
0xec0013b9258841bd37bd45c6b741c07609229c4b25049b0ec398635503016a06d5ad0c4513132750ccae96c2928191214b0de001990098a69dd6e084012000424a30a80fe292b64d2998699a60dab44420004a09367b050,
0xce1658c50de00242b240c20244106f0120003787688421037800108b716dc531080023c2dd108210000840a867c1fc524d2ad9331a61a61b5688840009412699a0a116ccb8d78dcb316806d34c9b0420004deb8c22a4d,
0x19aa884507659c6a8378004cacb0210760013e02284a5609a4931aa11c1bd5108a0de0008c8510aa1619a2dc4949d430cf8070ac09308e544228379aa4d610d448840941d82180002a07114a262e2210000f30305e503076,
0x13410d922770c22413a86f1a8ac26b1144944d41c8502745a0472a21141d8d52d018ccd96638870ee19c238346c0580e8180cc814a695144410c002dc0de1bc000470a80fd328900009d4379144944d67b13a2d0ac047197,
0x6aed5924b39086001f14e616f2a25486005c001dd0554e6024000050120140002e012024000680120240004d03e1f4048090001dd3c009012000048720d610c048000861fd9a324526a400589b08600075b325242817a09b,
0x4da63c3b8005b52516c2b519e1d80032066110a5726d31e1bc0004c0a493c34000646ccd4b4ad0e404435a8f136f88170e00f4b64cda734e813c4824e09a0003c8710f0c8d99a9651e0443588f05c26c4fce701ad6dad359,
0x71101da2387810d0dc3409709029c18238181b606c0e8faa9607c108fc2ba08ad951704867995002e617f10714e001374ae31e228004c10d09d037a730d6d6dad3596aed583b88f13627d519c813041ce69cc00e1dc004ae,
0x49f21e5c38880ed1067b87810d0dc340915a2b4001a056ae2203b4419ee1e0434370d02456a4e8de1e82baa55162b866800709029c18238181b606c0e54b03e080ae822a2e09195002e617f10715a0002a8470a893e43cb8,
0x2a05206cb042343640030f60e05c718002a0520f10d9000938259947093896cb835646dc6b0d1046e788506d73a4e152aca3d22b8079283bc65542289132bc0c2a5e76e468fb0143cc5ccbc23e19a0013a05308c6796c8cd,
0x15cac8ef0da5e03c40b96345c3cc0031b47c8fc160f1000100199a056ae21c3b8619a1ea6807454aaca7d0ae9c463c6399469cba5a69841b214e37857512264e40f05fa020e58e7620c38a80cd0004293ca8427015cf48e3,
0x3e00b96345c3e00031847e0747c0005db4004c9cb390cb0778f4000b663c0d63bcb2c6d1065e0b397e3881cee1dc33847069051f9631ce0025c388328e1e712d970c6dc6b384214e0ca29380467a836b9d088a95cf462,
0xfc298464ca2b40009b13ea8ce409820e734e600713e002694428b0d14538ad6a4f71a8bdd6a03345380019a93c258f30f41d243aa54c863c57037565248618e7328d38c20d569a3d06d2ce33acb07c156634c60b18cd,
0x6b6ef04539f11e29dc80720d6d69deb8f922d65dfb8e6aef01ab3c1784f0c4f8ad4e8429a93516a0335a734d39071c4c8011ce4ade23c578c930201a0650ad5594fa30831d74843000eed271941ce002712d99b2359658cd,
0x74b683f86163c9384d99a508ad02484d15d415ad8546b4995ac9896aeb01ab0b4164b2d768c9132720770e93b2178062fd37601c2680055c2642698966cb005a04d000ca52c83509a001ed84309a07c3e87c0ca1d83ba75,
0x512f144cbc6390004e61ba01801c002da3a0b9c570cc55c26544989598afc5b85e00066823854568994679895b4b01ab8b4164d5965aed192265571c815c3b8749d90bc0317e9bb00e01c0031e65c6503b8008f73043404c,
0x270f09e1bc478a031261e90800ccd000f4b2ad5594fa23465063ae930897cfa11c00e000c7bc65640066b8c3398afc7b00c0001fc30b1700e42927145270650f9114568214220bb0bcd5de018f1aed59e0acb784f0cc4bc4,
0x330b5a490ca5641340000c3589d13b39b0860016dad96a8030000a914a2b00380700010e44b1f65e251c80720221ac0f87951c23c26a756b6ef1c78ad6b4ef5c735977e1dc4d80700e00003876922d5de00e7214d59e092b,
0x9ee932423800b6fde59cb47ec7e80b0a70002967ba4c6c0ac85d1b8590176528a50000e24b9934c41766d9a5582294002db5ac3484f80011536d590d8186b804c8001923296d88a0001b0911ef0bc0002189c136e7179a71,
0xbc415f33f7062661fb4861da0185a0bf5dc85c7480600006cb09524783b80010b10c018810f539e018003d92f43a50b81b2a48ec768002b9278748005f66f8030060002d0019da3b84085a0003a6744768b4000e0a34381,
0x1da8ec0886b03b2d05a000909451b636d1e80024bc370ba8ed508190248d4768004f33781e484a28db1b68b40002ac4d09f1dc0180300000c9d93884f00c002488a50221ac53cdb56432c6fa4c070125321a558217530041,
0x221ad558a70bb36d592c119669526264070294003ec140fb5f70b40b4170d62db14a04435ce555617476cf74ca9f8208b40000e26b4db564b04659a54c83b40005e7ccd802d8360b0ac9c13817012cc5a08e4fc1647a437,
0x7e24e4361237e08c8ad92a034070179e646a09c5380014e7e4b33e67e24e4363f07d08c8c415b7344a82e92303407017aa13cc04813a3514e000474e55360482ec98734598c43e67d0fc5f80a7001244528a50002d04f8a5,
0x7ec7b42d8360b04a61b4d32f408812a35044000529984e09c6488a7000b596a8d8194ac8528001162704c80614a018000a54ec13c2d05c3589c56dbec140fb5f78a714a0005383f08c9ee7b8a700029c35ce55567e41b3e6,
0xd848df81e81e8df5bf380702e09590cb46456c9501c04e798030001da56c9501a05e8d47a0004788f40e8ed0007b0f592b168002488225b62d1260383269926dac134a0880036006cac85d4a55942d0001ac0bc415fb93f,
0x700df9bea250baaac4d0a78d027003000898088cdab056c2281380076ad753b0220010554406409adc1f9095828dbdf9c137e8fd5b700600c000032960221ac53bec13426df6aab7dcfbc2e8224ec1682e0ad168fc49a939,
0x34a2393f0cb000a203f82704e0003a8720c61d14b04d5102523a43b841086114238481c00b81c45e29c004d809a1340049078e0c4268000f21c43c323666a654780600c0000309412a09c0886b0ff29cf3ca602c075c1381,
0x5e2310000e0598308622f1188001b005b56aaca7d0c7114b6c5d2ca5ce6944728d1e800065a765f06b1b00365b6aca4f8ba19600065a4f5f0930189980713795aa6411c37d72ae434a32c003600b60d9594fa5b62e9652de,
0x700df9be8ed47656cbe02f56a6612785b06c7f0138000c81e8218a019622c620c40003113b04f0b41717c1ac15a999b02db082ad5590ba51a31c452e711c310004911e893d7c24c3301101c2b54c8a106f88e188b6c6c1a5,
0x14f0f5348351960002443486a29c000b71666056743d868250000470a83fd3499b99e69cc0ac20e00003847c02e13400323666a665682704e00053a8f13426c138689b01340886b188250f3ca694e255c101603aaadc0880,
0x900d40043d2ec0ecad9554068d80c03d0001341e8700589d8160000621321e8ff12829c1e8000e032c1d19b058b08d3a691c60d4aac8802c0618182c0002dc5998159c95cd383d1c69ecab9552907fe4402c0580007f894,
0x7a001e383106a001440617cf1ee3a43b12b28c3187407a0d43682c0e026d3b02c0000c42619887a3fc241a74d4b38ce83d0000d41d19b4be6281e8350000f45f8b75780f4002d059eb305e8b25780f4000ff07a0d53526b,
0x4ec590240000ca1203d0700001204a8a08f4a955788809a93c7f99808811d5aa761beb38d5b2a0de400ab9622c88fc240002b6554a5a2e0de001b005b0aaad53b1984d20f0719572aa520fe84d00010c3784800022c4bc7a,
0x50433c6993911c5a018c3d34ebc5670d71280023a43b09066d5808a31f1098e8700000892544231ecb4240000e40b0160000581a26c03507ac81984a30e8120160000e0a50318950911e83688809a08d550ff2aa11e44100,
0x1280013a27389c0f40003507ac81984914ed1098eb2d31e0d4002880c2f9e3d8951401c03587f664c8a55a9e5e82204d8949ec130282b01142e8662e711c29cd3a8d4d2150380005e2b406e8a700092a7c04707012558105,
0x47a0940003809264d412b211c4646f8d849ebc4cc0dd59c38c0008b196930a385b0b08621b02b93c32c001939bcac8471191be93d721981bab3865800136c7596aa89f02521b0490882d05b80006c0c5278b200055cb2236,
0x3f01340006504a09400025779245dea7677c26d8eb2d31e1d84aaa81281364a95b2aa9051701804a0002d84009b2302680020adb01eb7012a2809cb6f6dcdb45ba765b6bd04d0c419638d261470b61610c1fc86c0ac1281e,
0xb61015aa6b4f633c6383c356221680bd5ce1d8fe8162908d83b0002b6554a5a413f00583b00020a4e426a7616826c5b8c055056caaab5128904d70d51be0616848d3569ac268003260e16d89b16eaa0ad9551289040b018,
0x756ad82680063e3fc1a80073a11dcf32273e18c3a39205800256c780581c0344d806a1ac5902504a00012c7b3cf2984acf809aef24898f77a9d9df09b5502503b24f92a300ad95556a9046a8df030b42469ab4d609400360,
0x5942200038770ce11c18230da2204da746e03fdb785b0b0db93636d0b24a68a2172a2220003924dab4c3a0a01fe2e93e1195946584400073a64dcf2d373e1d8002887cf1d01604d06a0b0003224ec18c3a4427241c00019f,
0x89ca7c368480000898f848884b69598c01171398f06d1410cc240000e41c0eb88b0581a0594807101d87eb6c1283fe428550ca220160004e89b62109400093444088000221790740f4e4a212741fed802d8584d8984cb187,
0x9a60ae4f04d00064c1c0499bcac84700b1b636026af25581e9311965a2319768ee0e10da720e909a000ad94b6121c000387134281c32ed708319c18230da9899b99609a001440618e81202604d63c9d85144265a3296d08b,
0x7065c4b523709a00026a368e45542680002c06182a012d4134000480d02ca4038809a1200004d9229da2132d18032927ada0b610045c8c09a0019025049a22c4b8651811093a2767e4fcdfa84d4992102d8587eefda1b129,
0x2d6bb412000134bb4a823d4685ac440000300ad81084000a2030be70fe3ad91292956bd04d09b140b6a5188a1aeac165cf61a6211251050701249f9395087c8b408e26621418c3d09a62d673377103edc39f770c165c2397,
0x5b4ef84bc4e77a9d13b3bc7e4415fb93f048090000ca1b0ac815800048fd9fabf33cf298c98240000912605b0b12c094c369a60ae4f02400064c1c0495650d8d68db1b07c96d08511713a6f1331088da4f2170488f51a161,
0x26001230132c604c0015b29681c0981d09a000989423e0120001f201e21cf81e402604c000630e925c16000664b6c318748849b823c9704a0026082404800012add0480900002c048090000480d60901200009a1a05902b,
0x10911920a3f2be0710e02c0000740c20740a57c420004c408c3684d000a2030c3b90a67c650d74a00e4cd05065eb40241f201e21c099e9026001ce8496fce79beb9f0592ad5106d1569b14498b5d72f14204d026074ae314,
0x5a02105eade11c1c1492a2134e1c50386708e0d1b24147e1b4af8171cc0718a2041ca684db0011ecbf4df810020000318740e1220380007e7355fa095000e74c98380920b1cf29273ee1d70b86140e117138334a13432c85,
0x1440021db5d1946695809b001109373d408e22c4bc4e49a1b46032e1450ce6c479058001bf87204a75c458970273624038819e0402a84733e9ba1dc425b2fc87fbf37e804c0024d0589ba212d97e42561dc854a035c1c850,
0x5ce2385386661c8d8a80660000580e8180cc81cad866000cc96d87f89d2453a89b0000b16d9d7136a2032c80056e2067ad97e42dc1600016f2445b80049a254c983856437c5106d0f408d4938370ee11c30b700098968996,
0x2604c000130581ac4daf40cd2453ac4e11c79cc9a4c4941440980011cad5590cf326b644abf211c000d68d55b2fc9f9bf420a4fc941f23e0214470005101843fa929563ac4d0a04ea1542399f0a89281c99a0a0ac05d0cc,
0x8eca484d0a070ee19c238388c9051f95f1cc0710e163628685510e536c0047b2fe0380011b40b815026042920c61c15184d0001966ab9b0721403d04d524e0dc3b8470c1200028890a0d48a19a10ead8f919f0900d400478,
0x10e0010cb1c2b621c0035d334ac15b0ca06a000390763ae9b8458971380d64038880e0700e000038154cfa4f10f16c32870736070000941fe21c0006d0f408d4938370ee11c3070000934244854a00e4cd05065e2102686d,
0x49421400193070ac8f3cc01b6194428507362103d236110a484280020a9d09f9283e47c04288500075e2109706aa2032c80057245c424d0901c0c9838092e6d310a25649d02c8da980319768ab1343b95608703a060ae230,
0x1ae9352804e08a0e4cd26e65e095494ab13428036a6c64c1081828910a000318744c2b3cd08250000701606b1360700007204a070000135ba07009800038bd04281c00021c358660572456d0971382144280010a93028cd5,
0x13814405ab2327355250100001c8eb88b12e2166c48071033c080460aa67c2a03f4dc93e1dc4209c194382d9736990c3c7f5bd205c329270826837b835120c0438160307e9169510200027ea1245a528438005101861d99f,
0x7ead8cd0d31768480b01d0581b5642280c6a495109a2c6a250885605800255a6664a1d01826a05800126a5009c0e4cd45b65e35c12a929562685006d4d8c98210305120700047803804008000020bd01606b1201993aaf8,
0x708269c1a895d20c04386f02c0740c1fa4605441280049a138244854a00701c99a8b6211978d709a09436a924d826850387084a25c31a1708e0d20a3f2be58c733141ca6d8008f65fc070002880c32148a3626c6070cf854,
0x51120248b8849a114240250001c83b1d74dc22c4b89c6ccd95b202c900e220381c0aa67c2a03f49e13a290258b6c7c26b626c68480ea1042256c17a432be070001ea3d04fc268000ca1c1cd80c4c861e3fac8902e1868292,
0x142dc4935c9b057ad70b2662760060000140300500001c030060000180580600009c0f87d01602c000244f002c0580002602c05800020b740580b0000717a0250d6240332755f02702880b56464e6aa4a016000eb835,
0x15027571b1d65a0e0248130260000284c0a49dd390a303800002c450be01a662774e42e06f8af330b11774694041745f9136dcdbdb833c7b07e07101012c738058130000087a8f738c040000830c46f40580046a8ec0c807,
0xbd0eb89d04e000410670f71624eae304a000029ac00c275900554e428c50adc5b23540300000ab8d8eb2d00c9ca668a31423556c806000014d70065b828c03000038d743d824576c800981300015423ae34ee5c012000,
0xa16cd704062f1256bbd60202bc4b19819e2ce7600b0786ace7a80210245802f00082f4ea8250000152807b0bc578cc2d735c2e06a8df4eeb1057896020bba3480b39e2fce7108204010e30130000941381357613c03006,
0x900000285b8c610224ad715e66157cec1300f140035000c759698f04e0005409d026c759698f04ead80980019e3556b82c0000143d86a04a9dd394cc15e258cc0b81aa37e3480b588bb8080bf39e7388410200871813800,
0x99a2bccc0df5dcb446e856000015902501502742f32d2bc328cc2d735c37d3bad115e3757704d00004d5dab810419c3dc584a009c0980000a0b009b2066009c478354ee9c8588af330abd6b898186121730130002fc5eaee,
0x51c14850a72026000d604d4e51242c80000a2be76056000014518a15b8b646a84d0000140e44502604c0001309aae1588ca0260001604d0ac1340005613a23cf00353309c82b00000ac7596827660ad85407b0d40953ba72,
0x7804c2fb3006a09c478350000144ec4e63b1843505f000c812844e0d404c000119860180300000a01a32a520aa954410670f716147027142ae15b02c00c0000301300c0000281309e1682e0560b2ae21d0820ce1ee2c3b5,
0xac1655c43a0f6ed429272142a514709d0260000281c88a04c09800026ae158c3a0f69292818f026000028354ee9c8588af0266616b8480becc15782718626047ae60260004ec4e63acb43545d0be0000285b8942c457b2c,
0x17433037a739241496e10913c23d7386f0000145409d658c754f8923242a97486f0000140e4450cc0026181302600009a4b8ca9482aa550f617c0980000b31050835058ae15898f0be0015b2b031e0d40000502613c2d05c,
0x3820958abb1742153ba7289c7806018e2e09284280000a16c1b3174ba9781e9a535a244522ea10a0003b2774e5138cc1e05aa4105c0c3580208001ae89241227076000015f60a3142225f6bee0cc1682e0ad0b2ac55dc3a,
0x5ce21c00005142199398ad10a0003007f0de1bc0006f4969541c0470931c596af4576216670b81beb103780000a28c4484d53e3806f19215c2a99c2841242140006f10a1bc0008509e1693939306c1d84ea5e576bd042800,
0x700214438880806816a8c75ce2e44588e15a214000054e932c324a66fcdf47680705e5698908e000014588af658ce01e08b1482618fb280c822c0032b66e68c458004e69c0522a70c929935844078a08440005770e85d0cc,
0x2e06a8df11131c399a001ab54522a70c9291680c717eb9c398004e01114108e7e80f93405d0e7329f98bf306fc965ad81861cc000054e64149e93e3e62380004724822c000051462856c0cd110000d705b0a4ac5c1381,
0x18eb9cc189b7e86716c3f22b4fcd1d016030890fc05d054b350016b0de0000289b148569538646243922f16513600002a7463e2c5ea8641360013808e08812d4131806e2540001d0328d04a00000a2844419c88a9cc56890,
0x92f3b846140236db8fa36f264dc24d825000014518a10cc13c2cab887419c3dc5851c04c000060261ac3780600001437b34648a404e89e11e2152588b4aa1cd58b82702e01bf37d1da01c1789098e2504a8403400cd6a98e,
0x4010e7002000408751cf380008378004a13b9fbbf67eafcdf928c67a0edec1f81c4738011bd2043a8e003c000014b305b0a5128578200fc0941280004aae21d0270f69401280000a6b96b9980ac0f23087b0bc094af1eb,
0x7800177af01a02f575025000c75968020040000132066063c0100000a2a012a726b93341884c1801113b8af12c08005c36004ae21d0270f694001000058f645c0df090bb8d583c08f174011bd2041bce79591c27fc01000,
0x581cd3904f0986613bad73c02c4578c316a37e1c848580bd4080620789295845d00400002c630b61498bc495ae2c4579981a42cc080563561cce786f49519839800106189801c521a1cc001082043e4dc86f00073ce70f9,
0x6000e21c51de20c0007389cc81980270e60001e0528941cc0035c4ee0f0000051462843304f15a165902b88742743da8e02600008cc31020080100000492e32a5208e17d2a87b0040000281300427447c58640cc033c3a,
0x15eb5c6faee356ca82217049400c000050b712a318551622bd6baaa006260018005630e8c787b49404000005058f64cc0b30ac6ac12803686189a234668ed25a534b6987b09ecf08cc1ec3787639e0400180010600c869b9,
0x4a0003b0826b8070000051462843304f0b816558abb198b3408192318994098005b8b646a01000130c4080300600001a4b8ca9482385f4aa1ec018000261cc4e89e11f1619033015a07008003006000028034e49dccc0b1,
0x4aa11c2488b5e89a196abb04b3385c2c031a9c81e46089c070000051462842699207a9dc2882500004c0e09d13c23dc984f104ac44381c000c759681c874aec662f459a0956ab93180070003be89cef41e3bc06d3392d18d,
0x344058c7840468f54108644741880000505f298322a799629056ce705e00002cc76fc9d1be8ed00e0bcad4c53f80581780000a2c457aaa0fc2615386494cc7dbf37d00e594ad1fd4740582f8000c01fc4081c0380000e24b,
0x1aa17dbeb7e700e05c12b00c8a9c520ae8d4b604c0c3554afc2e8620003b40397c0be000029ae0b61481b2b170421dc0b8005e2c45785f0fc174314a64b2190202a79ce2901780000a22dbf37d1da01c4a16588289664044,
0x4aa18958b82702e01bf37d1da01c4a02a0ba8940b01503c8d010a3a0c8a9c520731e532e7119c0040009592d24e794398000de63c198405aa9a0c70c7992b34c196b4680580c1f84000a81500011c9c01f0444d01bc000b8,
0x95aa465db1e5702743187b0991d18f8915462581e456340018000051462843304f8a29342cab833cb70081a05769bc3dc550060003c8710f00080100000c0480100200001401003038cd19229013a2784789005e92c45cc7,
0x8a29b41500000c9480aa9113ab8d2a8630e81ec0f2b8841086114238491f00ba3e486920140210000141643b65e24551896079158d001e0000145181513b2f59807b8ee954269d797c054004568c89bd3b84602a00002803,
0xc61e9a981e00c0001086a97a27417a525c69543187405109211c228430815c43b0420023e01747c90d2402805000001c7495b2ed5c0630e908210c228470923e01747c90d2402805e00002b34648a4e31c641421984e868,
0x4292d2a847116bd196abb5680946031e03800260866104c79972b15763005d4c20420026181e0060540a80002a9480a800522c799709d180078000750e40a8030060000843706d00c9480aa9115027554ae312c9541e456,
0x76e0aa39a422e4094000052b4534aca0e05400133a6030c094000051462862b31f65e67137a7708a1192681c000015f3cc14ee19857aac02a0000301500c0000a8110d60700a800038cd1922935202404e81c0001803f81c,
0x38c79972ac15e0f22b4858a60943682a0666822bc3d56c6a0672d102a0012845b0962d53645c0540015482504a00012b170661022b8742ecc7c150250009403bc5b0960f997c6e16ab016145c0c61d06d26c578b3c12834,
0xa078508340f8cd1922908c62741a00000aa3a2d09d0680003901502a00002815668c9149c631462844e82f3391153682a8de1280a8005a4b64640c95660bc0000588a9b42282a001304330250000143e0618b42a04e815,
0x3281155a0620d4350932402b0540ab2100320000d15346888c0b06a000938b408b26a4502680000a0f828a4e0966515a0626161340d0191c8900ac150420064001542e28e9120160c400185b1b034134002ce5983141e000,
0x9e2b5cc8620ee4e9580c75d22e56117d4bd17c0c8007cec5c3107707c1455825aa1c31d6e2e97222e83980000a2c457aac0d4001250451162383100063ecbc3b84d000014518a11120954731f65ea80478194ee2b42684b,
0xb200232c67068000330590320015c43a02a0018eb2d51d3e03d806000008030020000180f87d02a018000150681ac0c8150000659a324526a404809d0320003e0610fe0640c800032c79970c013a2784784d1481a839a77,
0x6c20558a5d9f01052c86200130c2c8590001641a8590001883d8736101d81ac5d058ac41a800496928260760009c5394850e60019932202abd0eb89c068188310008929dd3904f0c400002bec146fb5f7034032ae15888a,
0x70129b991d6e8dd5bb3771109ce7b062000014098190b417040ab1874a8a7c0ba198249329e85ce1041d11d2a225186876000015dd0550131143124b0701288e95129c25112a3402c188000052b05400387300004c0c85b,
0x5629cc1600d58a35c1200009e132738240480008cad7104b70690c8562208000051622bc4e10c012244410004e4e4c8c89c5aeb70690c85621d8000057d828c50889134fb475a9e7dc1cc3127715a5a09e12226a1d9259f0,
0xba1052d8180000e02519223aac4a885f0340002d8360b899c20bb762a0580e8183fc8b00d0180001803fb32644bd0120240001883b348752d1da30820489dc27845496090000051622bc4e10c3c0245ed0eb04892e7c047,
0x1622bc4e27005a9cdd689104c2615386449463958ca403200002bec146284398907daef9f73bd7780613b0b4278064f99f0256060000190a4ac58f86424403242192032000029ad0b01456dc4563e1900d4f74961700c265,
0x15e27052b446860b12584408a63a6dab19481901309101a6806183d57e0f82ea6804c000029ae0621315898e18e928320261229ccd00405b09646085d59a0b00002654e260130009226b428ad603227d6dab119006400005,
0x8430815c43b048000028a314200d290190c61d03d82897b09211c228430815c43b048001994a302123c0c8000f21c43c0590221ac0c0180000919a3245204640c0180000600ca71690d1da302698c9d92584f030000028b1,
0x9eae1269a00320001206e0da0654931e0d41ed840267329d93b8550320016dadc8a60980000514628401a520321ec1327707e14d334525b60400c8008c92156e27691e67813000048a4948b1e0c61d03db0805109211c22,
0xf4104060733253680b01d3f67f8a98130000143007f664c89490a314204009a4b9f012558c781a438040acc4d063222a77774040000210262040980000b30c1a8a30060d0018000ea1c80c8190000659a324527190331ae,
0xc0886b02000c00005020cd1922935202408c8a3142225df3bd77804d2581608a08428b1f0f41cc0d0100000145a13c3e67c0958210006b40d2db03400002a7688a1440b0000d02c83305b0b813cd731f4fa99958864,
0x34cb380c80049a7b01f8540a00a5dca100340000b0198a465c2745b4d8358d32ce03200126c6f0a615d8a81900004d3b81032f16c1e0d60260012681007e0400001607c040cbc5b0783580980049a9982981000006401803,
0x5a23440e00002065d5983c1ac068000050f81862d0190320000c86a04ce653b27790a064000051462844482503809875b1f540e7c4d0630e8249cf2ad73a04c36c315360a0a895c0329dc8a13524206a2919709d16d360d6,
0x1420680987c0cacd1920242321e8098000440980981c0da04c0027702c0680007203206400005032cd19229323228c5086302c0903687a0340980c80001807012000039148271974d8accd30d659c0700024d8de678d32b3,
0x440003287a01808811000044114cb83c3529941f4842507c0f493604400010b9b0446a41e0c85966352f8389084a0f81e926c088002664d2108110000f81fc7581c00004d4929365c1a83d82204c1dc642b0026000028a3,
0x8028b00300000100511a04c0000200a2980180000400c0100003000c0180000607c3e8130060000c8130260000986b03404c0001a524a4c3f81a000014518a104a0685681c668c91480902320880d000044c7d9799c,
0x1792856f181032000098030308cc2f08b04c0c4cc0444faa2cd39ab5dc0a4000023da7b0a282600004c018182cd26c1280003004c01c9a31e0680e00003000c09cf749892e4d81a000014098030311141d19b4f3288c0819,
0x272259033004e23c0e396940054128190520b0dbad93362f250ade302064000130060613a03a3369e65118105800002803026060010b10fc0a42619b67a69c2b05404c1b0f89f228a0a40000503000c098a30326dd6c99b,
0x69ae601680000a04c0c00356221c4988f51cd45a834e9c6d35cc03400001622bba05a0b40000305a0982399a496aec1702d0000081306c3e47c4a2826000014010032d01b09e1f2258514f81f105c6695d82d0000080c003,
0xc174e75622b671274068d481f00006a23c1b0294969544582900000e73c7b62e0a41480056221c1b000026a754f89806a0000281303000df60a3110fb5f702d15a9cda903405c92d2a88b65aa394fb5115cd41a74e3,
0x4ab244458380929cd4128e6a424da8b5069d38da6b980680000280306c0d047b5288a40416800004e58300290520001682907c0a40000303004c0283e4969566383809222d3a28465aa39a90939c4d45a834e9c6d35cc03e,
0x6a138da700169a728e40860020000194f1161914703800000c010050680fa638264ab2440488b07012539a705040d42585d9f859ca61654100d00001300606273847038b54c702606726c1300000a04c0c0031462201682e,
0x7d31c130359c49d000b5204c000010051620d4792a80ba5149589808209c379f03e45101a80000606006ad55b031c672cd5e23045caca0820000280314622000b5288a4041f000004014768072ce01c0001303000d47351,
0x5b2cf46f029000ae15888a04c0000281800604d9901504c1f8d60935b33d85dca15bc6040a80000a00c0c2740593d849ad97b2098000021522b00c8110d60980c80000604c0c029934069c103407001dbeb7e700e0547064,
0x1809f56b191056d515c33d058000012717cd24416000006098060433249493b047052000010039400184e0268f61ec0a82902a0000980503000c1485a0b86b16ccf617928546181126b781480000a00c0981888a0b27b093,
0x2b2680d4f80ce0a4588a313802d470254a411c0e271570301ecb3c090b59aa33d3229fc1928c0586f40210f3a2754df00e008000098031d83a0751b20580000c0250fc0b012800058131aaa710580000181303017816031,
0x1c00002803026060058150092680d4f801c2c45189c89ca380906404a94a4881c4e2ae0602d66a86e19e85d322c9d960320080000180204c0a43247b9392c80900e00000d9033052928c0e07b0160000100502600c0c097,
0x8e1255883d4d00367b5081aecf546acb316098000180061fa738479465c16c4f604c000028031113da22a7315a0940001802600c02c4e01d2680d0078d0e0a7c37d6fce01c0a8e0c8030c927688ae6c090000041803fcab,
0x738024518a59b8638030000060313b192012000098180061803f806664c8875a9e5440244082504c034030000060a525cf898eac53a00d9ec334068000060ba73ab115b3893a4f6052000028030260605889804c92e7c4c7,
0x88a40409000008014049d749c9542784c88a034000040072f804ad9012000022b457633c048000f21c43c0040080000c804008000020110d6018020000240180300000a00c0981800d2680d0077053e1beb7e700e0547064,
0x33eb80170000089358402c0000140201800604d490a304d28d26a520980c65082900001001ab891eacd6c8cf04c00001004026060018051522b244a91146034318748b0a90178126a4d45a834e69b385cc09303200002803,
0x4ec6781400000a0100c003027114cf3c84a52841600000601402013030c7d9782c8470901406e0daab84982e0626781f8105b69a0cd0303f20a0000134ec67c1cadb4f2308bf2e0062000020130980ea60a5f4f29d8c517e,
0x265990501700000c0226d08a110c72d219eae210421844029294238491f00ba3e4905bc0da1a01400001813004060020b24fa0281d96f4c308e1247c47c05c0500000a00c020a304d08210c220501ec3d00c0581a1cda52,
0xf61e85180c36e9da22b9b0140000100400625c1431e65c1343d87a01402800003008028063994ec9d1cd80a000010018051631081000a0d01ddaaa525a46380b81b2423c81f85350c0280000200a7a4f51460360000c003,
0x32060d7381700001004b1e65c3004783695a92d2a88b012000028031462200482d02e66e22a7315a0240024b4aa22d7a0170000100280203cc81980a3038035cb00d0001d43901905218c3a00a0140000280300802a5ea91,
0x34e080380700001003b1e65c6380380000a00c0c00402628c4403e11e22dc0b806fcdf40387a100c7d5686815c05cc704508812d5aa848c43546098351ab356601c16cba16f0dc00e0000201304293c5681c0800cd34279,
0x6015df44e01cef64d01a7793e23407a100c7d47068134ab44980b08a1113b2840720340000404293c2880b0000100280201625c0a81a01228e2131e87c0240001304c26404800004060098031522b0068110d6025cb49a,
0xc0000380600c000048110d60180300000c0340300001a038068000060100729209a1e80700003004c0200300a28c1287f0f42024d01a63ea383409a55a24c070450889d94203901c0000224f02e02c2a80e00006009804,
0x1e2edc8d1783cc7d80a00e0000140200900e06001c450246de6084607e14c273665b2a3145b6582415c183641c206db13634247ec0e80e0000280224e49e1540680000c008028690140000307d0120000301f00e00005006,
0x812035c240a70703206c0e81f0420880e01c0000480401401c070230da038000020060600500401201c032af15c0383439b7b865025bdd05eb65cf88f36e358689de73c3cc8533832ae7631833270a11651e930a03c9425d,
0x8c6b667d00d0000140200a00604c0c4455f00ce7780f000008028060e534a44b20660d1451bdb0ca03807000006060098050080383a4585480bc090936a4d45a834e69b385cc00e00002801804776e2203b4470f021a1b86,
0x2800004804014220ca2b591d18cc2264024000050180080180381300693de3c6356b3e9592d931e31da72e969a610e43981b23c0da8110000600100700c0240180a008eec06b8870ee19c23830461b5578ae01e1a0798e7,
0x49e0340000200a0100500600e0240c01300734a44b2066028ded86592209c15b9f11e0343d2af15c03da90687b8d46683dd6a00442581202918d9e0c349899083037390e61961b41de020e48080000280200356b3e8ca2d9,
0x662415acfa56431c0088f4f2ba4c2001000028018070120600584b02824126044022a395708b15d189468120000180200a0ca1ea49a643080440000a00800ddd80d01a00002803013115398ad01e0000180a00839cca051,
0x5b03340080000602539a7415a03400005014010018070120605188801ed483400d0242b400a4f49812c0a19408830408acc51cab8478ae5086100a80100004c0a8b51acb780a800026ba1738dc16cb780a80001201005013,
0xca090368700100200000401201c0180a002a482686a0c61e8122764e8d5407000008028098013631e4068000140100480149e0400b008000008548ac0020040000e002004000080d600400800006024020070021a806877,
0xe00c0480400c008040978b4c81980659461e81227688ae6c04000006018038040120280080d7100200819465eb643287032ee6d3b0080000100500102606126a4f78e0582a9f90200000280600601c0200a01200622b1f,
0x2333e15901300001a421283e07a49b0120000340080863acb67c4d6042040000080d603800006008024038030140040429209a1a83d0650489d93a355010000028a30100200007201a0340000501c28c0400d00002802801,
0x425c0980001a028008060060100480e00ecca7b4ac5b22f81e0120000140180d0140100480700d1158faf89821940801000000c0902a0200400000600e0240400e00200c0500401a0480987a0440327d0120000040500d,
0x1ac741180001a00d470210000120482000002806a4c03e00002007012061560180000145181e0000183281d00006004807006ab80e000002c880d8000029d80d0000120100700746c06400004002a480b800010ef40a800,
0x1200b80000e0120344402d0000084200200000c050010180300000d0120385682c000028020680560000539b0540000289300a000070045460a40000401493c14000008e6413800014034022f804c0000180d014e7012000,
0x5080080001d0f40a80480001c0440400001a038078070000340a0060000280400b0080000480e002034128010000040500301c0200680900e018020220060000081602c000038090081a8180000060102682f0000380480d,
0x6008010000060780480002e0bc0c03003a1e80280c05209c0981a04800c003be02aef0010020000401580204c1440d80408a018118030040000d0160721401401f00401822019816e0e0502081101c090090420704d005,
0x20b00080000a00c0481600400001007006004058040020000102800a0000100a00201c0180900c12c1702603e0200d0440420701c89a00aa100100000e0ac0580000400c038070000080182d0140000100300200400009,
0x2
]

set_option maxRecDepth 2000000 in
private theorem checked208 : checkColumn 8 59186376 208 11 11 2047 63 2703 65 leftAuts rightAuts specs 0x480000040010ff0490000040132ff1bf3318da468d000000000000400000000004000000001160408c30a880000000000000000000000040000000054204af16fcfff54204af36dffff54206af16dffff54206af36dcfff54206af36dffffffff7ffffff000fffffbffbec00000000020054fff89080010020000000000000100000000000000000000000000000000ea50d56d104000bfbf5a3c7e80000001000400000000000000000000fffcfffffdfff80e48cf309d0a4000e68cfeedf1c6180000040000000000e800eede6024100a064efde60a4980000040000100100000040000100100000000000000000ae00fee979c7880a080b229208008000000000000007ffffffffffffe00ffff7befdfde00ffff7bffff9e00f7ffffffdffe0060e279470c11ff0120000000800000000000000000804010050891ff 0x3f80196d5120065b55480196d512000000000000000000000000000c96c512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000000000000000000005548000015520000000000000000000000000000000000000000000000000000000000000192c5520000000000000000000000000000000052000000000000000000000001480006451200019144800000000000000148000000520000000000192c5520000054480d96d5120064b5548000000000000000000c92c55200000000000000000000000000000000000000000000000000000000000000000000000000000000000520000054480000155200000554800000000000000000000015120000000000000000000000000000000000000000000000000000000000000000000000000000000001512000035448000015120000054480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000015120000000000000000000000000000000000000000000000015520001955480006d552000005448000000000000000000000151200000000000000000000000000000000000000000000000000000000000000000000 c208 = true := by decide +kernel

theorem glue208 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (208 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 208 11 11 2047 63 2703 65 leftAuts rightAuts specs 0x480000040010ff0490000040132ff1bf3318da468d000000000000400000000004000000001160408c30a880000000000000000000000040000000054204af16fcfff54204af36dffff54206af16dffff54206af36dcfff54206af36dffffffff7ffffff000fffffbffbec00000000020054fff89080010020000000000000100000000000000000000000000000000ea50d56d104000bfbf5a3c7e80000001000400000000000000000000fffcfffffdfff80e48cf309d0a4000e68cfeedf1c6180000040000000000e800eede6024100a064efde60a4980000040000100100000040000100100000000000000000ae00fee979c7880a080b229208008000000000000007ffffffffffffe00ffff7befdfde00ffff7bffff9e00f7ffffffdffe0060e279470c11ff0120000000800000000000000000804010050891ff 0x3f80196d5120065b55480196d512000000000000000000000000000c96c512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000000000000000000005548000015520000000000000000000000000000000000000000000000000000000000000192c5520000000000000000000000000000000052000000000000000000000001480006451200019144800000000000000148000000520000000000192c5520000054480d96d5120064b5548000000000000000000c92c55200000000000000000000000000000000000000000000000000000000000000000000000000000000000520000054480000155200000554800000000000000000000015120000000000000000000000000000000000000000000000000000000000000000000000000000000001512000035448000015120000054480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000015120000000000000000000000000000000000000000000000015520001955480006d552000005448000000000000000000000151200000000000000000000000000000000000000000000000000000000000000000000 c208 autL_ok autG_ok specs_ok checked208 r hm hw


private def c224 : List Nat := [
0x10a1c9b930010a92ca590010aa134260010a0090120010a20ac150010aa01c030010a9c43880010a9a93520010a0098130010a0080100010a0088110010a20d41a0010a1bb3760010a1d6bad0010a00b0160010a1fbbf7,
0x850e01c00008590b974ae90010aa0e41c0010a91da3b0010b1e4bc90010aa10c210010a9c7b8f0010a00a0140010a91c2380010a92c2580010a91d23a0010a1f3be70010a9c13820010a9bc3780010b9883100010a9c1b83,
0x8590b975aeb0010aa1625d4ba002162ca5940021542c4c09800042c7f8ff00042a85895d2b800850fc9f9000858b256480085504208000854fa5f4800858d6dad800858b1d63800858f51ea000858b1162000858a0d41800,
0x8590b561ac30010b1e43c80010a9fcbf90010a5d73ae0010b2172e35c6002153af75e00216284508002143be77c002143b8770002173d77ae0021539b7360021635f6be0021642e5ceb9c0042c500a000042c85cba975000,
0x10b216c2e6dedbc0039e852e7dcf800852e79cf00085afb9f7000852fcdf980085103a07000850f71ee00085490120000850e19c30008590b560ac10010a40c0180010b216c2e6d4da80042c4f89f00042c85ab2d65800,
0x73d0520a00073cf09e100085aa754e800858e5dcb80085901e03800858fb1f60008550b9d0ba1000e78020040010a00a8150010b216b616c200214b817020021642d85cdadb58008590b5b03600010ba04c090010a9dd3ba,
0x854e39c700085aa815000085aa89510008550b1a83500010b2172ed5da00216c2e60cc180042d7c6f8c0042c85b0b9b4b690010b216b5e6bc002153d17a20021640680c002152394720021642d584b080042a858d3da7800,
0x85b0b984b090010b5febfd0010aa1634d69a00214bb9772001cf37f6fe00216c2e616c2c00428764ec80042d546a8c0042970ee1c0042c7aaf540042e7c8f900042c85ad75ae80085adedbd8008589f93f000850f0de1800,
0x10b13ea7d000e79c2b850010a1e73ce0010b61730c6180021481702e0021627a4f400214bdd7ba0021523c4780021642d6b4d680042d548a900039e0020040042e796f2c0042a85ce91d200073c01402800858de9bd000,
0x71200215c128240021542b47e8fc0042982d0580042c85b0b9b6b6d000e79c5b8b0010a5cd39a0010a9da3b40010a40d01a0010b2172e45c80021542c4c29840042c502a040042d85cc358680085300a010008550b1a734e,
0x73ee91cf8008570b5cfba373e001cf3f174400215c2c85ad71ae000851005d0800854fd1d00008590b5642c80010aa15a3e47c001cfc2d856e89cf80073ee85cf80073d0a5cfba073e0021400f01e00214bb376600215b89,
0x53aa914804d2e69011f03b074091380600010b615c2a85d0b1fa0ac15ab69b7175376d51741cd80200215c2c7bef80e8be17f00021742d858da5631bb166db9fa000851091f8800852fe1d200073d035d1800850e31c6000,
0x11095c1b03c04a92a188008590ad2cb612eb0c00042e8590ae151bb5ccba0e69996a90bc0042d858b31628ad8480021642e85adb9660e116cc1e068008590a81e03b4c4e5c0042b72cd69cbb960010ac3f0814f817c31060,
0x4fe2212cc300781140f04b0da91e198000bf0c6188008550ae16432584b04442c312a5d45e35409619436aaf8640021616614e962194320010c82fc3186400215c2c4fea904406c4b30c01e04503c12d23c3200013c32c30,
0x1bd0d40042b85d0b55206c396c30640e161e2545e31255e6961a0008561942f9be866c30568b35450cc0042d8570a8e59a054e904bac330010ae1642d85d0ca19966584da05998a586bac4427f5d26fa190008570b12c431,
0x578abc3715647c90c12c3a0010ac3285f5442c219c390010b615b6d6be6da1c00085d0b175aee1ad0dc0042c85b0acb30a7150961a6b6d598d7cdb2e48670d21b0008570b61a0ad1670d4e6aa254e18a1a00085d0b587b0a,
0x12e961a6acc8702744d2e4866a903606e57f0cc0042e85b0b21542b86cb09b435a86f0e05b17416ad493143909b0d0b98b01770ed5143a0da5c55e23e0dd0f00042e85b0ae150623628f98539739a9061d800856a882586d,
0x8562383b88885edba00aa414ea743029153813030000135006008008650ea190008570aa1642d85d0f219ac26d0d684e89b1350de1c0b62e8d493104d8730f5521731610ee1d43a0001b0372bf87a00216c2c856598538a8,
0x87e00216c2b14e2a15343e0010ac180312ccd682d85a4810f00042c4b10c6188008590ada82816bb0c83f0824f817c3127f0c01800042b8590b4304012e8b3162c24160a90300008590a92da620720d91f4010010ba16c2c,
0x61872cd02a74825fe208008562b459aa28800021642a8569edaa3610b6168bfc3e5850f0000360780952543a0010ba16c2b8590ea1e25869b0c42d85a87cb09b41b25d70fcb9a3e4805c41dac14b222218800856a921a09a,
0x85b0b03305a0d81893cb4d1109ec258685425951d8234dc10d2996856225449b6f6dc7362180085d0b216c2b09e1942fc3a4bb0f044441584da1ad05a8702d9512a71611080042c85b0ae150a7150db56635f3846f575c40,
0x2b090e1d8008590b6158a7150db56635f384bac4dc340010fe1a09d13626a1e89b0010ba16c2c8562383bc44886b09b435a36416975c3f2fa8f9200250749ba228001510fa21c430010b2158680b70f13c88888800215c2e,
0x14f0fe1f2a70b65d51cc460010ac2d2392eb0fe1f8005d6ba4df4450010ba169c1332c3e1f8008590aa18a5f8850ee1d8008570b216c2e88b0d1613686b50dc2d4381362d85a97d1602ee1da3e544094b884b0daafd57851,
0x2282b19c31476c00472bb5688ed05c2d4766ec9d8942660cb4a194901e8bd0b1362840022009d6d4c4863b320005080833242c50ca100065ecb40ab2f000498889e58920007a90b6711200039e2480099c4470010b615966,
0x2845080042b85b0a8a13182e69041f175480a7c2d9420010b61542b54e2d8baaa648216c182396300021742d8590adcf0660b4150e0a9f51c254508b62eaab15b2393462d018031314c60720e388f1219936e8926f903b6a,
0x65a00216c2b09e1942fa7e69cd6ca11420010ae16c2c8545092fc3a2dc9744427d882b302da9f16c5080042d8570b2151424fa16d96a9f16c5d5662392dc0c5311420010ae1642a2cd1051ca6207ccb40008e0ee22222c46,
0x4be9681c83647c168312376b6595968008550b615c2e8585999686887c1683123769cd6cb5b5c110cc8e19c15d0c30c732d0010ba162eb5cc72c6db0c6640021742c8550b615c46630bad7305a0c472c6da3769cd6d8616b,
0x69f11e242eb38665d87c490010b61742c39a6ed87b075cc3562400085b0ada735b2d711c0042a85b0ae20b182e69041f175480a7c2dc450010b61585a0c4a75a735b4fc5ac4434f88200053c3465acb40042b85b0aa1632d,
0x4800e81f174048ab53815612a22121b5c0a311d5b44b5d670cd930789800216c2e858734ddb075cc6ca258008570ba16c2c0b41894eb5b88e2b5a7b6e110735b7895142ab2250008570ba16aa65482d8ba0b11329016d088,
0x89897d2d03906c8f82d0540c4a75ad8ad6dc6457344a4fab9ce144c0011062544a00112825c4a0010ae16c4c89a1a02da9d53f0905b44c0010b216c2b6a4d7cba44d0010ae1742d11c1de2284b0aa1a225449168280b9a3e,
0x85d0b4b3446472bad7317534437987c4c0010ae1742d8589e82d85a5090f9b41b25d70ec442c3878254508b60aa12956c3b0010ba16ac15d22b4598e11b6c2a1d8008761f841142284000a132d8985080042b8590ba16c2a,
0x8a01543404a87d14a288888a6704e1b0f8a00021742c5d6b99748db8a60004a8a155b1480042d8590a9b7ac63865b975a5c3451440044e11113d8c44c0b51400042c8549692e83689e0021642a856d51b097f89c00215c2c,
0x8551384444f8a70fcb98b06b6da4dbb6a166a7c2d85a4809041f4500010ae1742d6301982d05487e7054f98a12a2845b0b356cab18730513a68c63b1287e00215c2d8590a8538a88a0a11628680b65ba2625a8980021742d,
0x5ccc306f1240010ba16c2b73ce7c3bc500aa1a0254528a222227c53386c1cd90d6314355878b41402c15b2ac6b6da4e015636e911b5185134b599e92424a008fcba5750e99d3924000d259e91167a0005b4528a400216c2b,
0x110b1c92c400be5080042b8550b0a13536c10ec3f44c2484900042b85a49092985110a103405b53aa7c5992400113a288550d012a291850010adae34f2e24940042b85b0ba161245081a02da9f16c2cdb6ac53846f4582eb,
0x344391774550010aa1642b28412c340650da70e2a36f1104953ca5f4b016818031480508000961662f157c540010aa1642e85a5092fa58314b912208858eb8c568b31c236d851420010ae1542e858d517299948800216c4e,
0x8b05f45ea4187b1540042b5481b0e0c3d8a8c304e9a3190c4a2c0008570a82f9be4780e4b72410cc1b0e0abc6182f62b8005c90de2b00085b0ae154550be1895397d47c905cbc550010ae16c2e858a88b70b0478a9ce0b0f,
0x85850a2b4578aa12c340650da70da935f8a916583b5a3645080042b85d0b4b534d0b51605317d1562f58523e376094b8abc55e144ac2438b200215aa486a2b62c0008590a92fa584c40c62b8008570aa2a8962fe2cc5e457,
0xb60f818a398b400215a7e096194369c38a8dbe2d00085617c312a48b200216c2e8590ae151426a69e82d9b2508b922c9c35ca22163ae315a2cc6db0a2840021742d89c221639255c62b459c401c26dd854590010ae16c2e,
0x176b7c4500012222830060000180920600010b4922c96d65083f2c415a2c163c5124800215c2a859169a996e4b5144442844b61a02d83e0628e6288008590aa274514b85fe288008590aa15c5969c5b92fc5a1109f531068,
0x1682805b2db5861e6190000ea2222243c88612c2aac38a44900042c856d4140b5d8641f84127c0be1893f8911220021642e85a245b742f376221732e78026604880085d0b0454591362b575bf4111005771981220005a0b0,
0xbed39ad96e4bf0fe2480087f11a1f8008590a84388830a97e1e32d88a1543444a89310c0042b0ca17d3f43c0010b2154314bf10a27924868000920872480021542e85b0b21587e10b0c52fc4224a4921a4566d0d684dc38,
0x1c8d7d838b666400216c2b8590a83285f892d39adc402dccc92fb186640021642a86315a2ba5a3225b9b4c3f0010d0410741150fe1a00085b0ba1542c88714e24b2d24ad712f8b387e70d87b071ab0fc0042d8570b215065,
0x110da97496b4bb11a18b188645ce1a0008550b615a412ea0f94fa400b70c8000660d8a66188008550b61642b862b092f8a8884b322212487c9e42d1240010c9993320010b61742b8590d21f882114cc99689b5d6bba1b9c2,
0x8590aa15c3465b0fc4435c69f11c31048376da4b5a5a88a1543406d8a4a6e2444b0a2280b9aac4805581224365a00215c2c8550de22b5488297d2d03c0728fa1f800096154341cd8a4dbe1b80085b0ac3285f8786f9a735b,
0x8a6496280550d0128e1c5260ec3c6ab2d0010aa1642b85b0b99936e2481f84132d5982d85443487ea754f8686a49f6269700c497d2d23e0724900042c85416c2d44d4be9681c83647d0fc0042d8561942fa9f4fa16e1a000,
0x10b615a930c614950b652ca2756d8820002443f07e0010b4412c96d65083f2c415a2c228ac70fc0021642e8570b6151246a6d821d87e105130c288a65aa103405b53e2d859b6d53a708deaeb5ccc306f0820010ba16888,
0x6a89604a8a116c2ccbaa3d050245682db0de2d13a45905c8e84880085d0b6158a7137165522e44746d4b2b0e5426d8488008550b216c2b09e1942fc4e6c2d52202581422d8baa3a1041d560b6a2ca6f950ae437a62584882,
0x122000458821222080042d85c2442586d8a8b0db78a7150735721242cc6143145987c2b4e630e6123504880085b0ad1d165312a85849cc30a0021597106d1651d1420010b12c2590420f022a472480021642a8571393db61,
0x8702d9510b02dca9d2c26236a635862ee37ccb40042d8570aa1742c150db5afb3254425450ad10e31393db544c46d8d0ae5866002161652dc9619900085b0ae1742c85513448b686b50e0db0b62e8bb93143965a0021b433,
0x8570b44132d1228f61a3686b50e05aadb14026ca12ee4b0988c68820010b2150a715026ca136d5c89613118d86800216c2b85d0b2268916d0d6a1c1b616abb96d89b1402440042d8570aa1742c0ca17e2032d4750cdb435a,
0x6c2d504a8a12ea8ea1b2582caa8431a930eab8cc49b66130d80042e8590e80e191344b961b06336ca4d848752ca95e1b0008570ba16aa187c594529b54aeb79870750de31949a664d0bf0291866c4dc0d2c360010aa1642e,
0x6123b2003cf742f46013d2806f4e023d480b01e0440981400995812432860a694d0010b2159b618c9e43aa705f85bce33635601bc5c2de872002161664b09661803c0421142586d48e91c0042a8590b61584f0ca17cdf27b,
0x6126d8632790eabf0e32562d008957a702e50ec0042a85b0ae1742c4f6d85aa1728b2a911d1cb2cac31872a11c26d972a190010aa1642e8530ae16b9e0780941b35447412c369cd0c4f34ddc595cadbe1f3ce12a2861cb0e,
0x2e42a5873091aa364764002d6295e7ba17a3009e94037a7011ea40580f02204c0a00400595a08414018059e3654528548008590acdb0c68729e4ad0220eab357e06f38cb792b0a92deac05480085b0b215a3a06a594c4aa1,
0x5c8c391f1b529a00216c2b8590f82caa12dc8e91d96607c964548008590b6170826dcb08538a859822c548820010aa15c3648e8f4548a9000e7a16c2b8530ba1614d4b08642586d39ab95b78951430ec313cd3771661f3ce,
0x1665fd6dad05829645a06f0eb0d9521b5618c38700df18ebf21b00085d0b6158530c8a5d5305836aa858716e31a8ee1b0008550ac538a8152190a6a3d06c5c51d2a40b25340042c85d0b4b32592ea0a81e36f4e2688e603d,
0x29a190e607187ec3e2c4351d81644996e5fab451d0d02c25997a2663010ec0042d85713838c3f54e16619c3b4750e61980012a28568c3f0010ae19a3c8760001501e07c99e1c8008590ae1742d117138a6b68586254508b6,
0x5090ee1b0008550ae1642e85b0edb443836c2d85aaee586b6c388a0882192210b12e2b491e9582e858533c3b0010ae1742d5486d587b0c1c31080042b85d0b55385936b10187b0c1c31040042e85b0ac538a86db0e172433,
0x5862856d8b487612c36c5430a00216c2c14e2a12389b5c90ec2586d8a8dbd6318515b164c28008569f9b0c591670ec0042b8551382586d8a8b0c53a4747a50a1b00010a208410008570aa160826a6d813d43610400215c36,
0x85b0b2158a715109162c3314a5b8322be69c164a10008590a845c4e29ab0c508b32feb6d60a5c13a1d4b72d613600216c2b85d0b215185116cb448a3d868da1ad43816ab6c5009b284bb92c26231a2440042c8790d92c185,
0x104244410008570b21742a85a245b736058429c542cc1170f123a3d1369610c9cd5caba0dd98969c2440042c8540f01b25c13600215c2a858245a9a7a136a102e14212200215c2c85d0b4a136836cbb973991362d38a1000,
0x4740c41802a03c8ec2e063564a4c4e95a1301d524b6a37c6f4d62e461c364dab17486935d418b284008008f53d880c7d14d000e7dd2942284001cfba774c5080042b855138258650daa8c920ad2e2a811e8620608f848800,
0xe78041173d691c0042e85ac25840d64320021742d8590ac1818a47cc20d88d34f21d56d09e2de614d837360060837a704c807901800528d94289850010b21542b85d0b5cf04f0ca17d3db616a8a82200961782c052b32,
0x10b215c2985d0b5cf21936235069a790eb0956d3f113c5be11985360dcd8018218c1bd3830e4c82ac5e98165ae99d3802008af8ed16f000e78f59e100ce9c0011822c835d300073c0208b8013d4af99680023c47cfcabe,
0x1ac3054d2402d20d017b1c1cc62cc2a6423040cef10f778eeddd3b9770edc9693f4308840892d0004fca033127e0009693866688ca012d000040092252744fd0c2be000e799c90f0068253200073c0208b8013f0ce487985,
0x284005a234223c60400312638308b780018c3817e14d0010ad1d23b0625000030b6183549f8008550ba16c2c856e78a6aa315a2cc4d2a06c2dbc311cd5c880d1ec2784c5bcb80aa162b683aa790b06c5593080a2134d38d5,
0x19e3897e9810010b048a5825a4b40042b8550b216c2e25ada1ad2c312c2cd51ac109e1942f8756a8a81498b00c61489f9bc2800bc171852c8d613a0233041bd202fc5a4bc0da8ae3024b4002db6ca274c2800182605d40c2,
0x4e098cc32030010b214c2b85ae7a000ad160294b73a13024fcdfb6f1785fd2c94079a1782c858363009e72a6806f3c4c4047a2aca02bd27a6130d3c067aab01eb0ba7aef60010013d84187c1fd30a0021742c5ca6fd85b0c,
0x2b095c8c1002d47dd240f330a00215c2c1565f5602402d45e12ca6804288c0031c27e35cdfb6f12c2f1892c01802e990a210010ba1642d856b91729bf34431171a595e4bd03a8cf6162cc4d2da162279532cd2fa56120023,
0xdf015e8ad280cf49e98ba7aaf59ebbd87b200800bda3d80408311b39e539960df29a5340042b85d0b4c2aa00bc1642c2970de80cd8b084323546b098154ac8261a7446c71108d71665c458b6f5b4b00df8c12de1d53217a,
0x1444fcdf91730469d383582f00ad20117000e797e0cc5de301908d722ed0da200423c460fd9ea00c45c0039e01045c00a473ae010831fd22e00214c2b85ae7a000b02dce849f9408046dde68590b100de72a652f011e78b9,
0x2fcd7c9680011645c8b8008570aa1612d6a69ea2711722e0021542b22ea8c569715408f42ca3e0600a41ea7122e0021642e85b0ac3205330ada1618961662f0bfac14b21d4a6aa00b2160d8a97610864378d5172b49680ba,
0x37c5340042b4788ea1c92d0010ae1542c122d4d3d28489c1a8268645462cc4d2c36deac8e60aa6da2440042c8550b6158914b0988188230664b551a3d1665c1b0b6f6dad7ce60910010b21542d85613c32a4b4f6d85aa05c,
0x6dac30de9cf000ac9598ae15c00215c2c8550ba1694d5462b459aa00c4608b8a584c45c1b698d5c86ed8430a1c86140042b8548f51f0300520f5389820010ae16c2a85d0b03285f5411005812d6645b9b42584c46349faee,
0x85d0b2000b02dce8496c0279a16601bce54f011e797f80af41e8a4180cf49e98467aaf59ebbd80040045709d2be93815a7106092c19a6739f0e0db13f3182e5770c83d86015f105444cb0a714e0010ba16c2c6d0b904c1a0,
0x6d0b90d130a1b63785fae35e4bd06e1d73b23a5b6898154ac8ec80073cc899196719292cafab5144889d33a7442010031d93b2001cf0080028848c1163ee888003a73d40109033c4420013326830c75c004298550ae16b9e,
0x6060125af33166b066297442d108f1183d400c071fd23a798048023e45380039e00e005239f2008884002e439e6815930c1726f5b69cf0010ae1542d85d0b1538bd1765f520821872764d89b6614bb8d11d90010b21742d,
0x820bc97a3df7c1044ebbe17c459df1a4b7c808d33a6b30c231ab2977ca00879ba729c00215c2a85b0ba1639e29ca802c9d912c2f0bfa412fa118e7c383626d89f8b9610bb8708c85643544e95f13093960ad20565e138a67,
0x30ad4d3d28409a170a71170010aca72a315a5c5501820b25380042e85b0a61542b858e79ed8640c6539d18ad166268b8c40564ad42c8b113ca9db6c385a22f45d97d37ada172158482b8cd1045872f720730a7bb03c5fbde,
0xea25c6a8d936a6812bb242b434126a43316694c334223ecf9a400629c001cf007010004f81f823e6180042b85d0b55306c36ac386c0c663825d6005229c594a014e00095c3aa855f8694ebaef29c00215c2a85845c48871,
0x10a5ca2210010adf51e60010aa1625a3b20021542b07808422a3d69e608150750d81b931a5504c73c0042a8570b21742d73c13c3285f37c9edb0b545410e8109a214c2957293f16427c562de0de5383185c36ca4d59b0e,
0x5ca0021441f66400216c2e61cc380042a8570b1a8b2d0010a5e23230010aa0bb080010b1f12e80010b9be2d00010b2172e857c001cf3ac4f20021542c4be97c0042b8589e52d00085b0b9842470010a1cca230010a9caa22,
0x10b2172e65cc00214bbf73000216c2e60ac140039e7cce540042a85690520800856f1dca0008590b9772ee0010a9e037c0010b216ac658c0021542b858d51aa00085306da880073ce61a18008570b1412820010b2172e5,
0x73c024048008570b54f29e0010aa1625e4bc002164137780021542c4b89700039e800eec0042b782ee80042981eee40042a8570b1a9b53000e79debb80010a6103b7000e78038070010adf03ac0010a9e2ba60010ae02399,
0x100021481903200216c2e61ec3c0042c85b0b9b43680010aa162624c400215beb78000215b907200021542b4849080042a85896d2d8008570b13da7b0010b216c2e6dcdb80042a8568f51e800854f79df800852f3dde800,
0x8570b552aa50010ae16aa654c00216c0878e00215c2c6a4d480042e7def180042c76ced80042b78cf140042c722e440042c85ab3166000856fede2000856f49e08008590b562ac50010b1c538a0010aa15a3746e001cf008,
0x54ea9c0042c73ae740042c85b0b9b636c000e78030060010b61730760e002163e17bc00215c057b6001cf3db7b4002163ed7b200215c1d7a4002173fe7a000214be879e00216c2e614c280042c85cbb17600073cec5d8800,
0x73e00215a3a47400215bb076000215bdf7be001cf3f67c2001cf3756ea00214b8d71a00215c2c4fe9fc0042b76aed40042d620c400039e83cf800042b85aa7d4f8008589652c8008570b550aa10010ae16aa855000215c2d,
0x10b5652ca0010b5e53ca0010b564ac90010ae16b5b6b600215c187c400216ac758e00216ac458800215a83506001cf3cd79a00215a3b47600214b776ee00215a38470002162584b0001cf00300600215c2274a001cfba5,
0x856a754e800856d85b0800856d81b000085690120000856e11c2000856de5bc800856fe9f40008569f13e000857045cf000856a11420008570b5afb5f0010ad40280000e79c9392000e78010020010b5eb3d6000e7a0cbe6,
0x856fd5f50008569e93d0008568f11e000856d69ad000856a9152000856d35a6800856a8d51800856d75ae8008569f93f000856a8150000856a8951000856d41a8000856d79af0008568e51c800856d3da7800856f4de9800,
0x2047876b2b4963b0c5b4423c0011d2530600c926832000fac2e1b609aac9870972b43546c9b534093521b243166006818668447d9f34800cfb4002a6280165f5800856a0540800856d39a7000856e71ce0008569f53e800,
0x14a478003616de7341380039ed512c84b0da734b2ae56de2c84fbed4b4a29440750ac609530250d41ad380274c6080c011e356bf1779ae040000193cd377009e740377ae65e8bdb78301a03bc781302a058020023ba061ef,
0x12e260ad36a5c69244f8ac3146d96030e0ae72121a4d648694c58d030cd088fb3e6900188f00029ca8c5909f23c735729cf14a0816f06f0400015021937673c003bb14c294563a10400800027b6a80f0e79820de1656f2a0,
0x64f36013ce806ef5ccbd17b6f060340778f026050020028290134201a6180023a064074190004f6d51f59720b81351eb4f5640a80f0752b498ca700009e1942f9be4f6d51500a614a5951d1400540c00f0630b8a4c57075,
0x67c4e89b9383a40280022d4620519f00002c040091ce39c0019f34800c90c000070107c1a411f3e00015915a6aa0c8190001963b17e30e38c62c003eb0b8134db2b261c25cad0d51b2350da8ec318b019224349a1ac6818b,
0x742b783794e0961b4e6ae530c969452880ea1595306a0d662c053cd377009e740377ae65e8bdb78301a03bc781302a05802818cac0800a0008e8c5032356bf0e31ae61cdcc6c8d412e7c12191f1f24248d9ef3f8460051ce,
0x77ef7d8e0cb18cbdc7c9f63ee48c84800004005060f9000bc97a1d7064000138b254613c32ab24f6d502e17e6a40800008b04e028050000409608f2a316427c0500a000029501cf376b9523b091c8028003bb14c294b28ac,
0x396a811e0a6038c3d332681883ac1b8430649552a1b363831979af719e75c463245bc588190007b413c3285f37cac896aa02ca2992c34d8740702e2574d0f70b62b30a4a24d28323664249f8b20a4001539cb618c3dee8eb,
0x300ea1852fd2842980100161e3648f11822c77907003014001052021f6478001090c460953b972d29048d8005404b4b290900010da9170064608e6859396c3d500a60640002e04d56410c001702d48f4c12588721643606e,
0x4fcd50311723040c800020878a8c56b5b7e8080000711166141000010a0280500022edb9b02c20140280000a5982a84c0200e2149518b21620c92d34d2d4d493111b0967343528a510ac82b1ab304c74ca1c635cbcc5f8c3,
0x6d0260550432360005816e54ed382c9180011388bae42305fd2ca5c2dc625b4917000dbd630ad160a8c9f9bf2300008b97f4b85b8c8b6922e001b7ac63445b92e1170010f013aa306412c369cd248b955f1bb312d3829000,
0x5982605510954646021b4d2d50052d8622caa80100006a49f4b80623044600004f0ca17d5927d212171a6909000d4db027a22e22d4205c09a46c5696e546d38320630b24605717f2be905270460569c88b8006b6da5629b1,
0x22e000500520a40003285f54ea8858109000080508b60a4a983405b4f6080000660b41514a0820002d053adb0a400161b6114e2a02a86854c1982d2940400004100a014000050200140008b8200400001036e5841483888b,
0x5c84909192300048c5316958c91d2023e10a5a81183a076d7d50a703621d52d123000a99520981625a856b52480b192382f10a8ed6d1b10ea968918000401c44585223ca9c2a86822ea608f80016d0fc8f00009615434289,
0x9419436c5429c0022727b6a89602d93a0be1222caaf17a2c0a717e4805a5b41b236291ca700029cb90d8a1929c000dd9c8612c85238e329c0009c17e54ca845813a0009011d82f27000161b616de09c3404a0ca1b4e1b6e,
0x4f6d502d96230a298c317e4805a52c0393448ed729bb36491cc58005426ed84a1948e39172986000a99520b230a0002f9be2c42995097e4808ec9c0394b0588002a6164c2d8613f1d83397e962000258598bc29c5380014e,
0x1d83397e98b000a9cc3186000619b72c214ca88a7186000424582a229cb91770d648e6c5ad34d2d29051f39730c000ddb0a48e310720cf5e65380012329cdb961186246000c586809419436985248298b49864805a8c3000,
0x4b073cb51bb6d0d69239b23ae0002f93a5c8bb86b30b37ad7da917e31a9052c17d274000df30b8aa961311cf2fc4e9b69c227400120a3c05e73c002a48b262d722ee27e6f5afb522fc63520a3c4b00e4c580037cc2d8613f,
0x4eaa252388535a6c9342f23002300005f37cd6d858852c419c2d863384a51451ad34abccb10006a4588b52414789601c9620002ccc58b02747c0bea584c45a5b435a31a16d771d727400120a3e72e7c00035f6a45f92097d,
0x1342c56d1230006fd858ad1345c56324710a48d50858362a5d0186f10a00058ada0ea95d7196a3624e0918002461c44591730c4e9b72c25982c85c98b14c588f81694b0d341c84608816d38b522c60acbf2de478230241bb,
0x648314628001305a955a40270130d383979a178dba5c79cac123bbd174eede8ba1782f4e013d47ab00dccbd67aef60010013d84187c1fd24600161b6f3862144280010a494438752465f51f24004a0e81da7010a001522a6,
0x3022e49f9b237e48d608870ea3145d13a4804e01cbcd36e1612e3ce48ea5ddebbb0def45d0a85782f4e011a77a8f5601b997acf5dec0020027b0830f83fa48c000232f09c09d0005a4314de0da560af83486f52e314002fc,
0x6c09e82da841171382a84a10a5fc4b0b31789643786f000314c29258a85f43a8690988f94ba851361bc378002462f45817d48008c199382d4da160adb36421c3a8a26163146280018a6fc62800542ac42c04c49a4e0002a6,
0x5a4648ab2680fc001538a72e6da1209b436207980ae61806297b2f54ae9a0c907e000b0db0b6f58c29c5443e2cc190e62a44b2c3856999620b986f075000d69a69660de0003f07f0f4028050000142088f86f01400046353,
0x4fe17c4611f5cc48d542410c81f80017354c65d870d637ab8c918003626dd7191f0002e04bab418a000598bc5a6230001666d06c4c52e610a0003a8890e49fc2f29c0fc1921f3685826d0d8b015ccda46018a158bd97aa57,
0x31295cb1000274d693dc3e0d04e80005b87cda1619b25cc6c53f0550951489d0000b4151ad34d0de764b2b5b6d26249c0894b4b8cdb9380009ed630680951489c0006a0d753e06f0b21f83f0000fc2545b17510a96444872,
0x69a594ecb4e314184c30890e4b1d71a8a15868d712f42d09d40ea694d46480e800488b94e19860004e09d0890e4589ad34d0de96a1f1d94ba18c2716505c0bc1aa8a6b69e02382249a4e80005b87cda1609b25cc6c5a7447,
0xd013823aa718a0740005b364da0532a6164a9ce1b0f30c9752b831060900c30002d65c0eca4032e618001686b4d353d9653867657298a2d00002d9b26d0619728a63b270d533616a89f8c297e0be901210392d00002d35a,
0x6d0b046b0d52d6c385b0b52e8a9d6d8642c29013903d0ea0005443e24619153a412ea1e8000754b25d43a8000f81e80e81d0001f89d36b5880740e80003a5a04487258e2b1711866b4d352d0a62ca765a70310601792028a,
0x112b1cc335a69a968531653b2d3818830314901718680ce708dbaa75282c8d6b0e5fc3883d0000a4080449626b4d3437c3e3b29743416505ea9d20b692e4639b507a000d41aea7c0de148428590ea2253fa5723eb99b487a,
0xfc3815430c1661e80007a6d0b0cda8b62eac391f9b62feaa03d0001501e83f2e557c350db30e0f40015407a1520f91f87a000134e630e36a7297e9b019aa39718760fc001542421521e8000751041e83a8000f4dad62168,
0x1e9ad34d0de9ec5407e0c48fc4da3d0a6a50428645501e8000851665fd2e1656d26e8dbb0c10a0016336f15a6fd861ba394bf9808d210a001adb4e2ca1f8000590ba9f9adb4e5321b83d2592cada16198936a2d95f30e,
0x4e209926a4c06e0dc0027e6b6d38321825485ac548000f4224458a90f400054b5a69a968542c56dad7cb29bd4b6b8cc68a9000165adb4e4fa2a454800152da1609b688eb9d2b9891520005407e6db0e12bae32d66f5ae0a9,
0x620b8c6a0eb1d8c041b8006c30c0508372745a21e05e47e26d2b87610ea4c1b800304a90b9168000db61c25b5ca6849d0002470f11f89b4ae1d81b8370006095216b2460021e05e47ea4e2703910edb61c2e51ce68990188,
0x316001b0b542d10f02f23f89c62cc32c52745949d00023eaf8d131036c6f57198b0001d843a9330c0012c83706e0001bb6958ab18b405e0c847c3b0875260dc000a55680dc3218254848cb402815a56db7a6c3986543b30e,
0x58ab584395a4e00dc000376d0b0c5b2a6870134549b6362c25870d96023b1880ad548b042f06430c0dc000a887c170268a906e0dc000372cc4e83218254826d1f848316254b42ab4b85681724b06e0016336f04e2b4e6310,
0xe222c8f2a71b20dc000d96d0d6960c38274190db1825cf11cd88d9000d493e97036295d7398d2740005443e58adb4321233049692dc38326b8c6c80006ed69a686f4f62a21f0643049695209b0ec8fcc58a12d0970b2835,
0x47e1906ca424b20f83d0000f4d353d87e0c4a94b42a30c82146c87a0002b459ac62d0000298855282140023f4840c46c8000b21755027e69c1f94ca590dca945696e5468fc3205307c0a92907a0001481b8370001e81b889,
0x215a6a5a0fc1782faa5368138de0982d4acd2d8b12cada9b49b710a00162b6d15a6f5b51bc000d7da916a3680002c85d5401f93ea9914a95c2186e88e25d52ad31262140007a6b41642eaa04fcd394c86e54a5a0b72a3,
0x5b4728002a069c1f8549234b30f15296e47e9081f0850002143d07a0001e8e535a0b2175502991601b95287a00029855aa05be1885eaa5394000448711162144280010ada1ad2c18701642e899274a814c85c09a1ac57085,
0x17e2c9822d07d8b90b20649652e1656d26c4ddae5620730fb00054eb18c58a513010cfb00054c2a84c2b2098729529685467c1aa1d7394000c09b127eaf8df9f0000d862717e48475c0005f8b2144c2918162a6c3b087,
0x5ac21cad2702b4001531b41305a92002f0680c13a84647e17e2c9854b42c43b0875b40d000058394728001ca09a7d9529685461783236189c2f11fa0230c47d70b6913a2b8e5000236808570984040021c36d4886f585a02,
0x6200c8002a630a2ca1e1f054ad50eb8a9000a81a70a92470f15296e47e3652125907c214000850680d0001ca69a9ec1a0645466092d1680eca94ad0340005684c16a1622c96d2c610e5952d95a00062cb909f4b85941aac5,
0x2e45ad2e034000a80582a5878a8cc144710a000530ab540da5632df17aa942f9bb546609869721649652e310312391728340000d1b435a586214d8abe152134db2e7064a94b42a35827c02f1860640002fc59064734b40b2,
0x10a47cdbb4d6d46d05986454e214003695ce2b5b51bd368d492b99310a0015034e4fa48c322a7068da1ad2c18702c81a0000fc295a6a5708711c4c36a6da6f41a0000640d019000068da1ad2c310a6c5b48b054a17d51982,
0x17aa942faa34b44608d918000a81a727d14cda1ad2c136d11d73a573122140003410a0d0000856d0d6960c383624e9739b610a00042aa33049682c0a92361345292356896c4c4386dab8cc9885000a99a91701520002faa5,
0x1309641a4471642c52b87610eb681b8005486061e13f37edbcbf2404840e41a0000a40803888b23ca9c2a868094a241000006e0c8190000f40c84488b0682148c032000461b435a5830e09d1b136cb9c8c00014c2ad62adf,
0x2d45c1a6a594ae160209a23421d928ada31021d739b11bcbf465b1c6363703d0008b2a901b96a69a964f817e6c21e8002404841101c8464ea0dc0027e69c1a15327d06eda1ad2c33646145930b0686fd2cabe3120d00007e,
0x5506ed86b101c846c0035b69c2985816d6d0d69619b261a1e985c471648f95443c230000708db57c1e80003454c1e9ad2c330a2ca1e1f006ed50bf0340001a02da7b10a001530aa1301e8b40b2162a9db7855386c3413837,
0x5b617ce6b542e48f8b697c4e49d41682d00029855b6958cb7c5e95a5ca46c918b2246000d8b4d2d26252025c2d40ed5423e0be5680011b13048c1b96a2fc964918000be6edae30d0ec70d6b3542c85f9201692f89c491800,
0x69a9683f09f6d4b8c592c56da594c6a5b068000db9bd5ce27c002a64fad481a1b46d0d696093a068001a6a57152a91b511f326b9c1a00010a0b4168000684601682d00048db435a5866c4d92be6d22c18687a6162c84faa8,
0x3746dd860200000743a82003a000190820400b44488b0680800003415216dad34d4b42983f09f6d2b15719892d496c1a0004fad49af8a915200054b686b4b049d0a9000298da36969a95c8f9706b82a4000340d016d53b5a,
0x38ec3cb79230000d0410320c80c8000a7114a78548000ea5994f29d2d02080023846e26c3a8006c2d50ba8340000b54f16853a081732be6d26652e16e47036419000150599542382d026d1b8205ccaf9b49992dc97016800,
0x52248cb780053c4e8598ad53eda4dd1b761eba4609c95ea568000206d4b99b4893118a7cdfb0761e3549d000150599542382462cc56b693746dd87b0e5d239091800040da9733693502944996e5c02316989d2f49d4cb301,
0x78ae51fcab46debf1e43e878825c4a8a119431dfe2d57faf41ff802002431022073c8030c080054d1345b1740e80de2c8b1132b68be0000b218830a9c1520c8448724fe568b32382de1911c81e08a0f13496f0011343a081,
0x46e20a1786d316c414e1753987192e2fc2d66a962a90102604003c209af0d48a90302204c080016c2c44cada31000162b6d158730e330757c2545fb1430c000db1b15ce608003e115059991bf7870b15b6ba6748294e61c6,
0x13548081304c183d30530c618001863106180044d4801d0ba03e55017d1f03a0489c0d10002f81903527f5481d8b41883026040018130ca7a1786d60cc414e0d618c7197d18100013548a901026098318630c000b3181,
0x6183204e54ea444a8b62ea1d16ab6d48227d628b80600f574b6a4726602c25b5685ac1c27749c570ae00054c0dcba1860000d0c09810006045388a2e66883206a4fe1d8c329e53b0bc3698860cc414e0d618c7197d181,
0x4840c4c0800150599542382dc6040027e0d01293ec520e8dbce19c95ccc106d0dd6185a0c42a82de001a835d4f8570ae0002de570ae0003022243927f0bc17d4e15c14e5cc5484c5221d22689f30419174a412ea6658395c,
0x7caa21e23e06a091381810006195343c310a90c08000cc1682a4315322a4b78890e4604341d70fc8e0e544f2de0014f29f126230eb8004728e00f03608a9a4e50004fa1d0c0c4f4ba8e1210350469b8c0800302a78b7238,
0x95149b79c35cc7c0450af2dab69201f647d0f15415e4da9b81fa020000d41226e3ec001531885486fd82b0c1a87c0001811121c8f808a2e70c92004a2e8aa03286d516604001866301943684b5167c0001811145cd20174,
0x2de000b79812de000c08680b69f84487239e808538af2daa7e190954bab501a97b4f06040031854e9744a97206ab4d3c17b404000e7a3939e0021f27d0e8204c0a02112976239f66b89001b96d0caa99538b63020013f055,
0xe448c1680024656891800302da4ad29f53c2544615a0002a0b34465508e17492536e5680004a518a1834a9a2b448c918003ae2a0b34465508e1732e924a6dcc08000682081684a53d148b436f04070d7302d000d6da716f,
0x789a4c080005a764918890e513d2ea384847d83a35f3682d4b829e5764e81680024612a292c66de70d7315a53c5a01029d246000541655508e0b715a000d845b2a86bf1383a081470908198234da48c0044d0e820416889,
0x2cab15218006c2d504a8a116c830172192caa795616889c11d4ea5109c0a149a5d0ec8640036958a6e83a08161ca4ce11aa5f4be46e2190001d51c04e89ea4c3b20c0000d0448723025994f29f12a231018004728e00f045,
0x310000be0a71145ce19068094689200890e45d15405f0daa2cbe0006301a0251862f817c368890e4a2cbe0000cc1682a0620c22a41682d0000b4342033b28644487289e9751c0354f008937074486a794f8951180b4000a8,
0x5269340005f8b27c0b92440009051c82f4320011f23705e7c00043e54c2d95384a3440dcf80894ba7d8b8074548da8db9935ce6880036f31070d522e637e7c1748763e00002fc590da620448725166880018858c1d8b5a5d,
0x2da5e56f9bc0009012083b404001b0b5416caa02f9bc47c5b41c2df4f05ecde00006a0ed3c2402f65b56f9bc0006883405b54e2d90ca444aa178de0890e4808d100049a8303b0744866f14f1bc000a90f81724aa0002f04e,
0x1528654f85f5767c0b91880006f02a84a8a4620448724ba90c1baba3ec5c03a36a31c64d7398800017c36a8b4860016336f2da70d73243152ae8d898860cc143d18800017e1ba3e60c5acd8a9d486000de0894ba0d53c202,
0xe8204be29e2dc9091c02e0469b4170002de1a13e8741025f14f16e4848e0189880001f852a385ae5b84c2a82f80013f0890e4604eb87e2de000b782d05a0001697c3b2620168003442d0538a0114620c40003101a03385b,
0x6de2c85cad713057982a700f45e1832e2178910001a22da9011f03e04911c1aa7058e224de00054ca904c8ac5b06880027e112b1c562d8132a98b6a404820f8c40000b50c41717c000620170684fc22563a5d88e0b80027d,
0x3645f922244000a98c286505c0dcd917e4889a0002c74bb11cde0003101a02da7e39e2243901e58f11c562695c45ed53a9f14c6200027d0e8204c41c3378194170373640f9342a65502c0c4000488225638ac132b6134000,
0x6c2d514299957ca28000a6160a794400061c2c81007553a595428000620f91ca71000d49210741025b94f2a814a2616ba68000d38be1883781e53f1c36de910be0004881a1220004fa1d040a681605b5201f647c194172a8,
0x112b1c560995b0a600036149a2c85ca9d5ae2614c000484a4c56c4e58e2254a00053caa0528985aea4c0028a0d0128e1a6861e0c4cc23861c5b80e0b253c919638982f01d96c2910009c5341c2514224391ca3ae59545000,
0x827090624d61c5945929d4180013404108200163a5d2d6ae8003616a80ec2097e4baaa1af8762dc2051c26d046104002915301a0251c361eab12e08958e2b4592a85220001f02a03c915560004e296c3a08152870987298,
0x7c17c1badb000d51208892dab1d53aa6164bd0002db112b1da796b5b6001b0b5430a0f8b6a405b60002d0540c4184e0a885227655d0790ec830341c361eaf96929e55059459075040b68000ad2dc0811c29d2cab4800361,
0x6aa0022c9a22d61d9a7b55000c702d9c24327c1442a74aad11268890e475cb2aba394c70000760e8b1db68b26880002f9f02d71654e8a63e00017a2db5741e43b36160817c1b97e54caa05831c000688b6a0247cc10002db,
0x352fb4002be6de614590b9688178db93f60ac31f08981c4fdd6c16c174c88dc2b420c8e12301c7d6001e13a4786fe591be874cf15ca3c8792f29e5bcc0048110390620c0002f9f0364d54530b02dac191f1bb2d6b1d5f079,
0x1602bd442a85c4160d90a360eae45cb1c000a99f6aba0f21d95f36f3446dcbf0b227ec1586165130375f5ad85f85b0c22707de000189987d6224392c72d62b05909969ec3d6c05e1c41d1463635ce1a4491b71baad181b1d,
0x602c04003ef06e0f9aa2411120f563a751582b5712a82f22c953a7500017c2435514c2c057ae2146fbc44b4f4040f4bca757de001b0b5485e2e15619960c6b55f0d3640fbc002a730ad540031c0aa1a0251c36aa0ddf78a6,
0x63a6a43c8004ea16ce12714b61d1f7879510a9d4c1977e21782724d1121c9639d750c2b023ae218a1e4002a447c5c9f88000bec04530b053aa7c59172620d3e178790f200120a39060fbc0045954e2b45930e620388dd8ea,
0xc4208be0004feba4db87c0001f0ae02d6d6b103c8790005f16d0790f20018e1d90f21e4000790aa1a0251c35589704487258e90c560ad06eb8954198164264b82d869e1d02f2e751ad8cdb869124ae451b0f5683886eb03,
0x1ec0002406d37662cc58004b896c1f1b90007c1e11b109af0cc58a7114c18c58008b25ac560ad47cc18183e115029591bf7316ad1d33a412a2861f8c578ae51fcab0790fa1e21b97f8ff5e83ff002430f220500a62c00059,
0x790fa1e23fc7faf41ff802002430f20051f681d030e91f6001b79cc61c2a05a89960cad05f87a1d6249892f7556c50658dc1eccd59c1141ec001db0020023d87cbb5680469da1143beecc01bb265eec40b0104284d49b32e,
0x600e0c80f612a2845b17587ec38e60fb60c2fc3d3141b83a54c0020024307c91a3ce4507f9e50185249a93665c3d8002da02c0410fa262925240033045e5256d00066ace08a298000f8452b237eead15cba6748f15ca3f9,
0x5505f0000590c4a21018321121c93f86426a2b449b6a040230dfb0f19c3897f149000aa14f0a826a0017307c1121d84383489a1903517c37262c413c2362135e1a901ec29c4517360c8f83d16b60a3ec002a42d62b056a3e,
0xc81a93f8890ec21cdcb1c316209e104d304f0d480f614e228b9b0647c1e8b5b050d40015f2e7398c700017c89a17c43a7f5b40001a0890e49fc2fa030b05f02718623d0e553a412e679400074102a40c300030c0dc45174,
0x6a0d753e15c0640c80006a6d20c8f2ada0c89fc4488758cb145b032000164311ba15280c190890e49fc3e0530c86dc1044d26a1d0408b3134c3d6b0e4182585872f516a5d0732df4a4c08bd17132c9dc190001f6524f2ada,
0x4c607c4100087c9f443a5d88eda9ae18e5cc3d82a84a0ca6fe293071aa6c987a881f60010116d54ea985b0f60002083407c1040018c07c14e1f00043e4fa5f03a07c0aaa55470511040018c4322e61f0000660a8a5435000,
0x5d22ccb830f61c390a48004061a02544d26b1484088752c1a54d8fb15ada4dd1b761eba4e18fb000da8101bf5ccc3ce08fb000d6da706a1043ec340670b69f94a9cf1121c92ec47050da9ae1bd31c6b173874102be0c1a6d,
0x5ccb494f1650ea8e1ed09f04026c1c81c7b8e8deec0e77eee5efc1073c4e9cf81802e008009d429200119a342a04e8001352462243944f4ba908a4b6915a569ae13a246000dd14931cd71748b32e0c3d870e4292000db820,
0xe4a3d6325c0b07c03e0000cc1682a0621523ecec9230d05247d800292da4dd1504ba639749c261c2d85429f292000448876c2b145b15000052627a5d4705acb2b6a6b8a7cc71bd16cb99871c1292000448876c22d9b69c2,
0x89648c4487248648c0036f386b98d8b061145a22c92300048c2f8372929747b36931cda8b82a65502287b00011221db0b5f16c524003551682816e0f62da8f8918000f81543404a2f9136292ac0be1b43a08110ea6d45851,
0x1e5e8001141eececb08007b46fdee3057bae8cb58ac15a265dfc0e60cf7dd63b91bc2fdef41073c5718a312530370658f92b8000aabab754508010012b4d280800f7f05700001802e750ad00041c810019143bc524001f0,
0x720e05f87a1d64a49e314624a606e0cb004005a011427a4d99722701e4a40022645e0409e8002aaeac493aa568508010012184f08d1e72283dcef13c000524659613ce5e89093c0004f09ea1e4484a4948006504d9139d2,
0x51270c5aae6252280450a915e5b42c1b1572c18490de17e1e98a3051b85ad1f3da7b8f75dfbdf26ccd4fb914114000010014163f4059e926c000949352d05b94ea382b8624948000b06c4ae2a42d62b05689947cc1817990,
0x1a24859c0bf000004863451520021f0f60aa12a2908a1140004536958c2243944f4ba90d44a420486383a0815d29b4e183360e8e0d888a00048c4508a0002292e96b6d4d70c71bf5ccc1c6a9b261e2a44500011221db7b5f,
0x2430f234600a314000471b83140c000746f76073bf772f7e0839e274e7c0c017004004ea017000c306e8dc284ea18ab361a24707d33f1b80000090c1e8791078051b80015cb6508e6e04ba466405b0c78a9284ea18b337,
0x14e05c001f0510a9c4a8a116c955ed05e09c05d4f0ad2dc8e00c2e6384c38670e25fc05c001b7312c140c0002ca2951c44f2dc0e40e0360ec21dee36d13e478e12e63222fc0bb0c1ba0612316c18a509d433666e4680b800,
0xf8001489d95742243b20c0d070d342be6de7d9692a853c2c8b282046e1f00034e0d40b4168003106f044a7e386dbd2202d0000b44101702e0007d87c3b205c0b8001141a02da1902e05c000176d25412e98e6d45c953a9f,
0x160d930760c2e0522b96cc6ee1788d5ce2fc002a6142284000a130a17c1bbed142001b7b0f1121c8cba43480fb45080010416ce11f0510fbd53a556889344487230275cb288a000b6d7a0820001682a0620c27054407c,
0x47c17d442b90b01d8002a63442c82f9b706ec309f97e1bac157e165130fad6c1842d89c05f8006c2d505085b49a7c1442551420018205f06e5f9532a81602840008a0aa1a0251c3142298580af2dab892019817ea78f808a,
0x5b0aa04c8220009d42d9c27de9c41501e4b69c83a08107a9b01302214c2bd4fae25b028c5c15d5ba088002a7602fc51c24d044224392c74d25c811000114ae8448761421543404a386af9b78bf1602bcb6ae248028c5c1f6,
0x2defbcd681e8729a4408404ec6597f2ff1a60b4533061b672181826000a9c5931061c378168004fabd04083e03c9013483d0809d81300005a1f0110220001d8ec822044000110550d01295625c1121c963a435122b056874,
0xa28341c34d0c3c189986888e18716e06c2c949a371020817382e000d383502e4fc098449bc04c0002a868386a553e87410221d472c70a22b4172a83642c84cb075ae294170004fc224392c788f100130670b67094aa99,
0xb4150311c1510080ec82e0d0128e1aac61e97044ac715a2c9540200009c52d87410221d4a2c73842b58729e1322956b82e0000b95d08910e080100000821a0e1b5f61eaf8592d2040a783a965040001b0841384a1573841,
0x160832b40d40002fc5930a5adb7b4f112144000820b6708f82887dea9c0f1994aa13820ac715aa781696557c7283904100022443abe6db0e44f8b2172c309f8de60a5944c2385685b8239b85562a5d5942750ea820800,
0x1642e42f1b76184fc670e21bc37582be1130fdc352382dc0712316c0ea1d95c8a40f8509d43aa756c59583113521a800001218d188d1213da1f000069370c80548a4284ac1d43ab7541d8002b45566e1d58a9284ea1d5075,
0x6a4d7cbf0410001042a86809470c1b8a61605b43b2885506c983b06164b1d828890f40dc0005f3e08f8d916b60cb1e178890ec0015305106e0c4352c7164265b7b0f0e435544b070e820452ad706e0004488757cdbd44985,
0x381543404a386d7d5f36f164060530b00a2a20d930560c36c0c0003e06ecd93060a2000289850d45940c018000d85aa0410b6708f836d5cea20bf0b21729542709f6184fc6f3052ca2611c2b42dc070228470ea9ac0e000,
0x6e0b40c00005a1543404a386ab12e072486a25540741022c84ca935ae6c852b0705a0012083e0549013905b38465828a8805c0b4672fe05a0002fb0169e298b929f0a20001483d4e40dc0008910e6e40e00006eae844887,
0x36a0800000a59429db435a870074000b6150b0c0e000014b29660b0030001a9b602dc05c000600140280000a11e2180b80a0000743f81702e0003c81702e0001901702e0000bb6b5880881302003005c000183b2071638ad,
0x6bc298582c20440001109115a1c43daa329a9e9420170b219096822000029b736058472c5336c0440000501d1502d5613686b4080580bb044a09969b62fabb12c18c03a000051b50b2175762bc36c1b942022000029b635e,
0x30298b536c4c072cc62e405a000050225400994135e65a0b43887b05cdb9b02cc29c17c592a3044000bea586a6988b483029ada1ad23d5470e0b802e00002848a836c0b083204b0da5a49202d0001643127a04c00005022,
0x281a2ed39a0c80000a6d872db70ad5902201a2cb0ca12e2a02d0000881682200002816a826bccb42db5a69a5a4168000141982d0266b49e9a686c05a0b9b60ab2d2af1300bd2d4b301680038272d23ae41a80b80000a,
0x5d672da9b603400dc442c84bc5c428800014b2d3097f06e001a82810c41b0370326dc0b41b8b4176af0168000140dc442c84ff100328370000281a2cb0ca12e2a0370000b45802d00072c190371100c80000a5d49fcdf037,
0x14d41408620d81b8300b42e6980ba2cc0302ed5e018000029b62ca3965d175a6032e1800000a05ad79969734bed40beb6e6c0680300885d4a00df02d00002a1ba830c0000168660b4150288b414e2815b02d000029b61c1,
0x2fa180442ed89c70c28800014b1d2f1710c00003106c5780b40002d0300600000a030a09af32d14e5cd2fb502fa1a02dacc53e2d80c0000301982d0540c02d0538a056c0600000a6d8b28e08b6150bad4f9cb0d0a1030000,
0xb25aeb6b0a21440000a0a21d54135e65a708beaec4be65c28800014198e0b6c5d82f4580bb3840b54207500002828b5e65a5f52fb5332e1a8442c75002cc8485100002941aed3861a80000a0cc704288bd1602ec16b53,
0x2ec1fd3a0820ec0e0b682c4acae02b07f000090af23d59a194492a21040001c8360ec8f4af06559aa884907f0002c05d82d0f80011d01706ca891e8640f20000526f4ca06c3b000014989300460880e52985100006028818,
0x47a220242870a01355da9f2e0db4e61aa614c1c698d45f621c0000a54412c36a8757814044000014a0c32a8047a20dcb8240749c04380053e8dc32086000ae15e0571040003106c0dc1443e36e5982d8ba0274741c43dade,
0x1f6000052ca1ec000052601e8000052f11b80000528318a0000526517e000052921520000536c148000052ec1420000525e13e000052fb1220000528211e000052871140000532d110000050b01765f5310870e21ec8f109,
0x2464d8000a42284a5a9b604f40dc101a05c84a40006c396db9721b54f619425c54252000052d9014000052c824800005261246000052ed2420000535e238000052cf234000052cb2280000526f2180000528020c000052ea,
0xa7d510592b8000a682060ec149d0e15dc5400029f53a190a68000c41b0371cb0a2db977174279100b806547a45ca48002740814fa9d0ca4f00030760a3809d0001162001312916829c502c25862c05d8820dcd4cbe97f,
0x36c9f43e88376e2456f3320e6249f028d34adc47495d22c474871fc2267a4f40092ba0019b0f92ba000520f616c2a08a0710f6524a4800292d4db02842a02b4b895c0c85743423d292000ba0f43400c1770863980818395d,
0xb445d4f9610008e9d2c212ba574001610ca8f4b81936b8a74ae95d000a7cb0a3d2e064dae15d2c2001ed04f37c3edee15d132f755abbf0ac18defa894fa6943e8835bc249b88e51d23e4fb8fe210758b08002743586c0c6,
0x5a21e40015c0d0190ae9740f28f42c97153a1e40036d398c1e1c18d53a218b895d0001883606e0f8145b72cc2e872c5b0a104e1c43d9612ba5715c35b0ca12c2b07d47a1fc1203a2e01cd2629d51a1343f80015e574ae800,
0x292c00692f62bae9c01142750ea4690002063f080a052ba000620eb5ec524000c56de7309b00011620062ac35845f5a98650961b62a07f0004d80e94916829c500790f20003fb536c0a10be8b01e81e44a8b62fe48c3887b,
0xd012c369cc10e8f5d5b0a60e1ccc98d31ac3194606b38caf0dd9492845b0048043e4ea1d4887000e9c8190122483cf49202d80000100174e4588920b3d2480a480053ea8a1c05b09a1218388747aeac738730480e9261c6,
0x2fa988b788710e000438b62f43143887b87e21c000640961b62a17a000424830872d852443800142bb86f0ea1d8c84b780053ea743417047a5b0001b60b64e91e970292000139365dc3480036d58a1f4419360e21ed688d2,
0xb88e92585f0488f4c28002f89892d9a00fab784913a29a0009d29f29a12ce609955cc1ce30c663a4e80005b09a6d91d40d60e4e8240fb188265b10836e2dc1551ae274000be29f2d8190be0000b65251d05f2f8000580bb,
0x8896c3eade16e4e8c40683988e9851bb2740014faa20b61342e0480be2291e87304a9ad25957310000c40642d8524a480053ea88a485f3100005796d29a5340014d142378d02e74c41f56f17630aa7cb606429a0002d84d,
0x5400b8000a6156a803305a4f49ec1682e17a485b71cd05c0003c91c1102d0538a02e61fc0e88f10e074000876a6d80be88700021db72cc16c3483887b29a4e8508de1d8681b4b1f4c41f4c3ade4e85d843800292988d0039,
0xca1fc0002e0ea3395186509eac9598560c67153e87d1061e48a3540821e4000710f6a25b8b003481e40030b1be31d8d82e00022c400262382206287f2d2960beb6e6c0734d012104c0001312905c0980002e584d685805a,
0x12008fa9880003907030b29a000728e81bec88a480007c66138b0b784168100df18e380c9bc3546c699184f74cac9e2b94348f204392933eca4048023ea4e80022043a4f89480002c04915a2a28221c001140822f1aa2bf,
0x3164bc971482688a49780021a44d9d18b000f082d0207868e95932374ae9a10bc5728edde43327c04bc670e2600690c43296920408eb273d8004c480061631cc9b1a10e6917b0d1310ca4cfa1d25e4dc9f22845604c97800,
0x24022066744809f000474ac9d296e8429d1dbb327c04bc6a8ce1c4c00d20ef21a44cc79dc18e6100380139c4f8971482688b50d0131de0011813d27c4f800188400d24778ef000434899dc668004c780061631d8d0d8,
0x822f11ca3c57ef082d02074a13de1c21564c8ddbba6664f15f012f19c389801a43108010380623a7b87780027c1d4672a360013ccd1891de8e47780061631d8d18b1b04f8cc90e3d801d028012167609f000674cf090199,
0x5c64c5d2375781945e2a21de000b844046e1949d00015a24c920792f02e8a494d1de4bc3891a274c2c9f1bd1790f4778000ea3895184f37aac9911c42740008a17e2f4d50978004fa1f44180a0e61fc3887b51a12c9d0ef,
0x15a24c0b9242341cc9d17827c5e830859472e5c10a3748c138de847616ac83a93a000d391e08308a0853517a0001a0322a327c000170753308e95186109cacc9d0000c41b0371cb0a2bb8b50ef1de00077aa00b41d49d30b,
0xe21ec8d0732743d12d8440fa9ac10a3c0c20b85d1a20ea33951b0009c7115913a000c2c639bd634a8ce206657a6880002e0eaa8d5984e05c000b513a274000d00de1e80dcb507127491c3a8e40870d45997e27c8e4c4800,
0x1a7c40680035c72d86b061aa6e4002a553c168d700029a4fa270710f66b47a03908896c3e80a0e69ac10a3c37491c3a8ce546c00271c45646b40016a352164dd2396145fcd6800540a882d17e4726a4000ad12605c9f44e,
0x378c0c3c00a0fa720b517047027cd01c80003d12d9a005e8e0e40001be31d8d9bc000b9c3e8840e0028920730f02c8562f7606450620c80f6c698d98b332a58681c5008440d22890d0ad42734f2e06507a23831880103805,
0xe714001884088010380c3a8001a90f408665d1d02f2d68dc27863566720002a50cc1682a1c161a378750ec48e728590ac22822406b4d4b46d03204e0c6ad40680001a72006800248c2c420890f4728000b215845044890,
0x228720448710f6240b517069e13d59ab20c69f5469c54ae0340007d0141e17f9a45e6390e29c5000491518841130f0ea0001642b08a0890e2240e417069e13d59ab20c67153ea8d63a1f46380a0f0c08d21d421a44cee9dc,
0x2383d80680d000034e28ad1664503887b3906ea202a00d01282a28901a00123b0a19c39060af339000092084112714dd2e757c534e28004fa9f89f1c50006e45509801a0340000d0c41b0e5b0d382354670e2540750590ac,
0x2c84c9b961a6f0138fb11271c000d61c8c1cdc8003722c05d8bd104208001d40cc705239ba1baaf0411c7144c9041000540184dd24719c3898fb2114471d601d40006e4531c5382c35238de372001502a50c4714000a4,
0x2426f8448fb38e000e3b5f0d0a7cee1dd1082253f1c70003eda79be3ba000b5972478770001d738ed7cee1211c07307da7e10875c000890e21ec480fb37cd3d4596b0964b4ee000546534df1211f6224eb80061ac186b1d4,
0x58ab18591e4000708723523684851c0890e21ec480fb51231cc99a313e370230440f09dcef0000c4d6c420701f63809087b22e75ce13526be6d0d4870000c35238db3ae000578a635c188361d43ae168e39c700071ca6a9d,
0x495a7a3f47064c180f43ca000420892d0484a69e40003ec701210e2240e39b7614258461de000495a7a383265a47a1c700071ce285a0a8790e10e46a4484448fb3261c0d71d43ba1c0000703bc1c0001d76163ec42089,
0x638314ef0000ca17c62a3c4741c43dc3938e000410a10e01c0000701602ec5e9e41f6380908710f62404630a05a7942d05438e5703404a5121c0001de38ea88de84a51271c002a00b26dcf29e50001b81682d0002584608c,
0x60c2acb4ad32b29193382b2b2000e12a00bea8c83084112b149b0b23e000186a471bc7b4000b014c794f68de1d43b0ef10637c790f200061ac186a9ed000a954405b3ca0003284f18a1c4482f56066943c08a3c800042089,
0x20c1942f9bd880da8d18003da354671592b2000acaa50b61a14f0c52d2224388904708e42203c0429a4ac8003e0db4ac9590005644208958c3145913e2b2000830650c617c62aa05441c43d8900b62c9799cf6d468cbf1be,
0x4705a4ac80047f0e5f782907a9382185c1521e1399574ce0913b99d5eb055c6ba8284009bac16718e9dbb38b1e6dddbf3086f0df5f13795a0de9bd99d0002104496818a4f8f800020c1948485f18b1004b071120b4cf6800,
0x33a210449de26c484f22c51645349b000160298b69e53a8d38dd9e40003ec831bd33a000f21592b2000ac8bb17a5f4f81063da1903184e18a1c43d890118721510d436eda97189a56a2c44f17758ab543ec1471c6742da9f,
0x154260778ef000490b844069e1949b00001ad75b587026c20847868384315b688958e4185909916218c272b501a000509c21c8d49af92133022563a5d2e04d8000a42387043800001a1c0068000e0220479360e0000ac8a1,
0x529582b2892b2678949332688a4972f051e6901600019c388cc3003349d0ac82c5129582b1880002745d0790f2000ac95e49669177988012008021f22b2001a010d2247e8fe80623a7b8c4000234ac8d218f680620ac800,
0x240475079d82164a4000d519c388cc30560031ccd15920800144a8d0ac1cd4302c0000bc1c239040c146399331021c1618735e3453a2890366698d15e49cd6039af6750508010011ead08f61132088140d8006006693a02c,
0x1721e4a4c3d0ca13d1e3a52dd085dbb327c006c3f81b0001c43d82c0361d42d30b47231c1182f2521d8ac91623a438fe81b00006c8230b18e4a49715922c474871fd036000f61ee0105640011a0ec57897000012008021ff,
0xe21ec3caa0082584590410002b44993c1782e43cc3d37a4fd82879000a11a90620d81b8e5a7d6dcbb83e9361063bc0d81b00006d500540822ca201140961c43da890360009e0961782e4168790820005689329a4f05e041,
0xe21ece41ba541100341040003bc5915c37273123b071a83bc0007f5466f49fb051de0003a85a616a74de87f00005c5693e0f22a84c07f0f20009d1890fe000a817f4781654e9bd27ec143c8000c41b0371cb1de1457712f,
0x56a05c0023c25a5e9cb97f0b45e11b86309cad45d00048e7203a8b3178a815196f0c21384e8ba5662740001715a24c9f1501785fd1e0610b2a751c84e06608c8624e0e65e16a0ef0001e4778aa130624820790006b459114,
0x2e05c0001b02e05c000176dcd80e581700005c920b215a4503887b3906e9504400d005c000416a61e5770de1d4681738f406e1f4418710f62740b8ad1263bc9f0982d446839af73002e830859472e5cbf84546e9a827178,
0x27a39c003da0ca13dee29f5660b1ee9a577ef7c3e09213a2e80009d1b03198d09d000c1c73b1a1963e4fb9f41fc274003711ca3a47c9f71fc420eb07c000104df2a353a1683c80060ac2c6b0410002f43e01b0002908e0f6,
0x2c0400921102c001670735a8a34519a56e23947499c0f8ad4d598b1de3e4fb9d6216014f007c000474871df6680147a9e01de0003e11623a438ef80900e014841d53fc3d4631e022639d95b2a02c4d0a0a1f0f800099937,
0x2c0000b1dd02c000418ba47b0e418a3702c058000160967354682c60e1ccd58d81220580012d74a5b610bb7664f803e0922aab7851ac00aca24d289d22c4740b31b6343940b00018c32cc20c91ce1d99210e33877c04b2b,
0x38cc501380010ca7cc69cc60e2180004336c13449307566b38758c438c1cd7b07c0009f43e81602c0000b1c50582c8a68792426d03887b35245c0b00004ea883887b22e0b0000af14c1e4590992e009cdc8710f66f0b0816,
0xd01e4000270f209c0007f082a8cde8790002c8b815c10c1a02caa004e001b73605981883606e0a20580b00002c09ce28683840b0d49d71645a8c6b0502c000578a60f22c84c97004e1c43d96110c10cdb04d124c1d598c4,
0x388274a13a875415c00002002e9d0690213a0011ea370622180004752ef94010f374e1fc00027154260b507f29a4f8d11a90ea38c2caa3472138de97f564c89851b804e000590b12e01e43085946e190272b50fe00150440,
0x2a48d40a80069656865800750ea864800004275d391613a001b28913542e8002b56c66a8ac31b6ac6703f80010cf683204e37aee5ee44e567041ee8710f6279cf3bf5a3049efbac2b0ef1743e37c81fd433ab0e6a302ba97,
0x21c7b8228007462cc4d1710f227c3085974503841bf20ae1d42a06848f139dd0710f6df14bb9838811ddf3b80fe27968958756d58ce0ba1925080100113ae9c638e037afcc8b08746ee8011bea3a205407a1508a32ca7951,
0x6428ff045000458811ee3fc00c2280005c2896895808aa8cde8fb61635871857004e9da091605c000a13a8192eac23a970ae4587d1053c415c003413ee7d0021022267682b8000ea15185a9718e6f4e209133249401804,
0x1842ca7108aa8c271bd1f6c2c7182e12c5fd6aa390e60cc1190c05c0001715f4980fd2590c38811c39ad52b0eac649420043e5a491d05c0003a8660a8c2d4b8c737a7102389124aafc39ad52b0eac64942004004229eb,
0x3300c41ebea60ef0c5498b10e87591bc874ce50118000b61a14f96946e8e5cb8160002085081502a0000b0b01762f416b535085f47a02758a1f40a94d27c4843887b0460540002e540a882d0962feb551e2390e61d811823,
0x40af3df49e6780fb1a601903454d1b0190010e02185c09a2a439ad57560b8c2a740520b80003f2aed58649c62ba508011eb006768ed92005c0004329f72e5a51c82700037c638e0326e01f9b0a10c8f5bfba0362f082e04d,
0x62e9cf58a201cc6cfa0c60620008191220283cfa12031a7a5f73e779efa4f33c07d8f64188000040040c8d83349d0b1ba720644880a050320008b11d21c76c0d0001f282d0699f19444c900f163a7a44f3e72d2e9c81901,
0x1c448899ea01c001a4a04240434891da07e00123bba6f8e61df3b805c21813824074730368310e60656abab032000451aa1b82445f0310001cd4606b38cd9c0d019284fc064bc67527dc18804332318fa1122267680c800,
0xce16ce12bb6165a4c9a370320005989a0f2e05f90d22121203887b29c0580700e0000385897010c8f42185c09a0f4bb2b34a81ac0700058a1f44182301c038000191ac38c7230a0621cc0d2d57560fc01142192ea4fb9f4,
0x18c2458e87338ca301f8002e05f04303d0861702697615c950358310000685902c540708ebb0b0580002f9bb54691ce102c0003483887b29ca801601a0002c05d8bd2fad4d3100e01c0000701937a17d85aa0384038002a3,
0x2fa0fc000a133ae09d100e01c0000736e6c0b30160af14c5b41f80e0000fc209bd546a742d83f0002c84c8d20e21ec1f84538e4b41886d0a21ac282b307e0002d86853e114000480be05818c010fa20c3e29f3981b5838d8,
0x10c134aeab30460016287d10608c1702710c7303683a60e5a48b1120a2814280091c4810118000ae00c021eb0ae000ed1db24015c0010322440502851000b012328c13c1cd6888a354dcd7818717c9d18d1570a0001a9b60,
0x14c5b40c816000064209bd546a742d8190002c84c84506271c0c8001602ec5e9a32fae09d126202c058000160326f42fb0b5407080b0001662683cb817e43488481a02c1203887b3903506e9900ae40c1181600008c58970,
0x344f813aa338e0680005b08aa74bf05f47809c000b21325c0690450f671d1e88605208d3a1760340000d0b21725f89f3540f60656f0a32c65bd3a09c0668e41181900010c2d8230002ec5e96f0320000b36e59868016262,
0x7648c3887b23c570e630a60e3500b80010822562ac616c058000fb13e64c0a8000300740700001a0600700d000089ca81702a2204780e01c0000703f02c038000165dcdb46f1a05ce9883e81902c0000c8a62da0680c800,
0xb26d51d30606c6444fae7108074000162b827c321706b8088000171602bd4405936c171830191bc3b18f1af1a0ae449314188c1c5b01a13e0ec9187b5a21c40e8001082255f01a000054420892429f8e60190000584f815,
0x1982d05456c064000f402e05c0001d0c41b80d81702e0000b8a16da72c5b17460c6d54f96c0ca05c000170322bce5b0636a3506c18d56c158d7b20124ab825a390766844f81a02e0000e8a16da2d8ba04547e08858288,
0x5e6c506802e0000b05696b53c0802cb0725a730160002b8731853071a80b0000640c61395a8270003d04f9700440005a0a714005c0b80002e5cc0c81d0c41b03723a2da0e016ab82f21592b0170008fcbe83953c8e82c81d,
0x2466840a80002e2907b0b6150450228890e21ec481241322c41102769e5c0160170000b03106c51612cae12d2d60b00002c0628fc172032b8164b592d058000d012560ca78100310008fc1802947099c1005d2acc1d459a6,
0x2345600d8001400641601503a1883606e4745b41c02d5705e42b25602a0000a89f044d71b501b02a0001706e3961940da9f60c6d40d80047e0d91d059374a214fb0a37e0b80008402c9f4580620b2a781600014205444921,
0x2fa6818301b0002104481618a5b4340644b88f41d81700005e26b526be2d8540b502a2908a0890e21ec48124132088b834f03a06c311363961958329f0400540005a0a8a7d4484a03a0011f83908c1111d2774d21643c135,
0x68ccfc02831000464893463c0014170001080592d96d02c0000b9060c818c270c50e21ec4811e08aa7c2e01d47e0e4230444740880d98c3040b01203a49805c002774ae1e03e8a90580005099d0440002f9c75445b40e800,
0x6d41f4548785c055c17041776ef5d0bd1804f4e01bd47aae65eb3d77b03b9a30053c044c7fb2a6585300a800614334188ee2200fceb1ce22610d9504126604d0d8410004d0a0a20086001952322761040000900a7841f800,
0x1e85d01f36d24666044ae94fe6f40b00002a4704408f16829c5017302e058830220c818c270c50e21ec4811e08aa7c0e85c47e5f41c84608806cd025b4749ac6a0d53186da1c02c79a08412bce49892cbb82b33609c4cac1,
0x4b42100b00001a060130150000340701501a0000a81602a0000e8a702c220479736a01a0228c516c225b69063846f5748160003d85b0a82282249209916205e26b524ba5c00e80008a09d3f8170002d0538a0032d4226973,
0x447146c97f0440002a1c30940845917e616908eb97f0440015416812cc2d56ab11b4288e4b2404200042816160298f2b686b4b0c311b60302107dac11c22c98801d0010f13f2a339a2c988018000715500594f64f832168,
0x164b95881cc0440004112103a0740001d044074000226b4b0c2d0595402c0d70261083ed608e01c22c9880220009f80c1cd3a8098000a6156088420fb04c1682caa00440013da5a37e0980035b6d2b183105969a9ecb4923,
0x42000b417f5461952123f07c09800055386128108b22fcc2ceb9bf12c5fd57a420da0840011b0425a04b05f0daabc1080010a4f8321061087c1528226d0d69619b6164c40e69210343781100014c5a55036958cd34d89bb,
0x582c0b6aa569c17cd8aa30342c8e69d46200ac0035b6d26c416000364460d8b690342c18687a39ac2d540b2056000530ab2d2d352c8211084192b8650760f121021000d6db4ac6362b9410821000084132a523617c592a3,
0x449ec1036814a0840b00027c2cc592a5396c35880d5398b94110004f60802c8235ca9f84c084248b8c598e01c2c401080003a2206282103a0001102104200010b686b4b0c158210000ac832c10ca2cc592a80560004202b,
0x40164132e554a060e58e461a0600007e0c46e9b49654b808952826044000380540940885917e3949098697f044001540bc1265fd58aad4841a4b20334a20880027b04016572a7e108491718b316438070b1004200042816,
0x2696b8aa6126dc92b4f4705a4b390c3062446e0be0300000688b1000580b00003a2908e11402c058000160420884201802c0000c3686b40800c0002482cc592a80c419550b4f4b45acb905a28096411000044d352c85a,
0x14cc28158c7076a84550985ae0ec000620300ec000911b82f81580053e2995106203039063b0a1223705f0260001a0e10231182c98801d3ca188ee9dc046000228a65441880c0230000600e8aa130b5c0c000612c406d81d,
0x1906f86e28b34a098001d46200ec000263861281d850510c2820aa109a0980006c0caa2c2800035c2ec5eabc56c1a42197d2c68e1212510661340009f0c05c121043000034311b735ca2c5d8bd0d2ad94d0a211cb8820800,
0x256894e900f0a200006930262ccc2680001a01da29f100241cf99f921e01c00110232ce42080000e015a29fb22001c00068384098460b203a098002a236ec244c0b104e0980002304c08c000261182c9540620d8a845303b,
0x614390608cf1c2c245509816210cb52e256a908d403604ac64b004100e399321020a2914799f33f243c0380001a144f98013de02c76a233bed0c9104d4304b095a253a403c2880001a00c879f80027bc76a236861350c12c,
0x5502300c0001542616b8230006dc2fb0a0303900c00001a2083305a0a83ec118746b4d352d0a61565a5c22c413ee0dc0b806fe098218071182c9542a10c401c0000761470c0380036e63950a3b2d410c0000d544188309b7,
0xbeaa11c17108e0003404e5442a445047086000131b75420980030a6123901d80001a3ec0c35a0e80ec22a9f08619458293030000460b253c0ecdf03b000a7ce184a614228159a8086000068a62d2099a6874046a842f818,
0x7480ed50ba67f20982c05f78ae51f40fb152aa1e43c919c3884d3ca796f30012044003e0061003b6030000181aa65d2e84308e230b929e0be194e7818000a7d839c308e000068a62d2d343a02308e1a021a392e410c002a1,
0x1c2260589705e4b895aa420986a0be83908c110128416b2124e0248086010878f704c800029f11da3c4fc804000ce47e20100a444ef8430000340210f1ee8002680568c7c4c92236868610d13904c00006874786fdc11b23,
0x10460b2550a842f804000034062e34ae11c2f1b70bec281d8e418233ce18e11302c4119705e4b895a877008908d40e232e5f41c82508209821804000a85511703868ed8518e08e0000685e36e17d8503b1c8304679c3,
0x182305930655017c329be5423ecee1974ba0300030718270c0600c000030583061c23ad7a80c000035510580be2a4060e232e06d2ea422e00901d03b4dc6dc472f5604398060001f6370d400c000f84530ab2d2b1002004,
0x18a418341c30cadbc598b2550010001211f6390e18e16c22cc59310030001620b014c01c4406a2da65cec807000208d71210c470d3f00700003444872120235638071104180c3c20b66c802004000034023680e803002000,
0x8d6d3f34e1605b49197502a8f4b909b06a8fc259cd87ac40bd9cc4ad1482b0160010f0322a802a0000201910a3142a84a8a40380000401c01c00015008010000166badadce870738e6dcd00400800002007108b1c0c082,
0x1162000e35a6d0b0c4a80e02c22062973030b04830b30ca1915400e00001c020840582c0b68154749711e9b12e426c0d23f0901b4e6aaf6202e0e60d88a4c80d801800001c2c85d36a4840b0845823ec598e11c0c400b000,
0x1986493708e6b2125ab8ee67e01802a093ce4540e000544160db8a96146a066b190360015405f37ca898816d3268ec0d0001611008497d36e908b81936120600000d6b4a7c3a0550caadcbea384840cc1226d02c00006804,
0x78f02a0480c0006c80600c0000357481803426458970036eecb6a3b3b2f342c05f36ef39d08a9484ef60104c35011822025328f4601af960cf05e9b991ae361ea3d57acf5dec01c63abe86688e062d647704949006c0000d,
0x11c149ac8494903b99f80522279cfe8f70460018531919a06c0000d0e80317481b37e12832b0711469c262f91a635c6c2e6614eec580af2dae85540992e0c752123b08c1101299479b009e740377ae65e8bdb78301a0381c,
0x4765b40d80000e035e685e0be47de72b5484130d403908c110ca01b776ef5d0bd1804f05e9c037a8f55ccbd67aef60118cd04c1e0472fa4f06480d800008149ac8494903b99f80522279cef8f704c0000680463a330c9278,
0x364ba40c055094194df81b550264589704840e4230443288ede685823ef395cb0a124eeddeaa9742f44261a8804f05e9c03046f51eab997b0f59eb80c0002c0beb0a4846c4b82a10360000c01a1322c4b801b0300000daa2,
0x5f423970ae02f22ddac82e0621241fb57036908128ee4dacdcab823000090bb26d036000068bb2125f570a4211c0901d26e0300000200c16c230b901855017c32aa13b8030000680b6a78e785f0300000204502c031b4162,
0x35090a2783908c1101299479cc18d92f904635c6c3bb15eef5d0bd1804f05e9c037a8f55ccbd67aef600e2fa11cd6424b571dcd18029e01ee3f4fe01c0000341203a0369b97008e03600006807614384668c263e3707419e,
0x582da83a0160180000680402c2545b08c5a65e45c2e011c9e01c03a030aa11d85f02c0002d9bd53cc40df0180001140b0180340580001a0caaa00d81c4848ec1c81a0000680d81c476a88b681a000035e68580be6dc5484c,
0x45c4a00c80001a010a19304588a4a581800001c020841129f0918620b25d5442c602c000020191105cc0600c00001c0200c18a1a02a84a8a4dbce1816108419749bf018001631d92da0580000701a2243909011a4192e80c,
0x45c0509412742c04007945010024f39e8232499960080003fc7f1f9022000e89e90103c8e800800003402002002cf461b1312478c03005222d1cf49921fe3f9c9b920325109ca11428044981471e0cc4e814b00c0000c331,
0x2274caa00928a5119314724e85c0080064a51c93a100120000100167a300cb31312478c0291168e7a4c93937240200800f43674493801000851098130100000339f284ea1898110105119294724e8400300000801c06818,
0xca4d4b8a381b20180000d0081903184e53e5702c85d0b82c057a7c5386194801711ce59b42c113256c2922236c6d5d83812d692910b101f6ebdc001e0540f8641951b6eb9bfa4975a6b13c80670c629c280173e509d4313,
0x4840c827b0630c6d4d98910200000200d5500c983310372360632f90200000229f0ca6fc9aa8860e2ed852d31a80acab18317e03c000060b20243280f2e09091d836012001542a116003c0015c2d68ed1e03e0120000229f,
0x343204e0121642e1866d06d8da8fb582074ee00f00001c0200d47280c19306620628deae901200006801012b043a00f00200007b6a01e0000200f0b2040580bb5420b4ba2424760d807800008034081744761d81b183,
0x1c00400800008031a838a2e6e244438870e0593f89f708e0c0080100001000834246190298650540f81e2520020000380d0e424046801002000068040022d84617501eaa0310320caa85833103b83586c0c6582be43a001,
0x300000600101c0111e9720788fc3106c09672d1d07e55f1518803569a5ed2b0200acb96291cc02c000021662ea964088004b2970178100000380205410a12a2900f0000048e00e0000045200c0000105a0a714000400800,
0xe0040708b1004504a82101e0440800f0000600801000003800807020210920220c8d3d2d1720b29651d02f020000080150200000b06502a8fcbf81500048c0c018000004038181084904f972030000008160ca0551f837,
0x3f80580000e326055540625428ecb58150006f40a8150000044d0102340400000d1be31d7d2f911c7114d0150000300080d620074750c81d8294050972b6dd04726e5f46480880001c03220093374c29848e002000006804,
0x845080101824c44405b480067f0892001a004c9993b272ca51214a0040000c8130284c91881245604c0000d43885ca181228c8c00c80041481c89018000f36013ce806ef5ccbd17b6f060340778f026050024108280180b,
0x1c64cdeaa80c4a851d96b016002200ad36ec25850e00060000700101a030038040e80400a8116200744a1cb1bc3a8ca0c81c23b1dd8ac2d64697323874225cadbd262eb520e35183405936be64780cc1401f4a02fd31ba8,
0x318801d1bc3a8640e11d8eecee16b5cce840b0110000100700c0d0128281352e22b5212a13266e98480300001c0700c0080089c25a00602d8801d396378750c81c23b1dd8ac2d64d5d084e04e058ada3c4920a001000,
0x1880d1c8623960aa2031049e0541e89f02c000020010044500a0680951480100000e005aa0141084912e9720280000700c4fcb98dd01400001c068011121c84808d248975748030040080000d004230088150161d12d002,
0x6201580aa9c13e9a44703d0809d8080000020382d0700cc150010020000040380401a008b306f0e82040c0160d012a291141121c8481245d227c0180200001003801068224481245d20580b0000520f52781800001c0200e,
0x7eef0dd23237f2e99f43c478ae51e43fc7faf400caa15502945606e06413c0531052025dff8df18ebe97c88e6ce251b21a41eadc9a30d100a8040280001a170271860320000200e01a1bd1c9810e85d40f06c0dc0c80b010,
0x620074089cb1bc3a8640e11d82b0b5aa847818c2702703c0a81f29c12e56d3308e492dd0d609462ed91d4391284e41c7b8d718e2c09192010518a422967c528028000265209ca132648c1158120240000700101a01006074,
0x3c0a81f374128c5db23a8722509c838f71ae31c581232402095146424014002a12d68ed1e03e0260000680401c00437a393021d0ba81e0c42fd5115b14a028080000020380600d008ba4083c20401642ea7c8800152b80b,
0xc81955408c15aa84dd03b612c29748e00100000200701a0041a0890e4240469244fe0140280001c0100600d00a354670e232e27c080590ba9f2200130c60654e2e311c02d7eb1003a378750c81c22b0b59dc04e8f04b95b,
0x14068740200000280d10003c00002002d69b402000a000023e115003c013502cc0140100000201c0600400a0208a17524665c058842489fc598640caaa00280001c0313e2e637402c00007002038060890e42409227f,
0x10010070020480800f068a7c0b0890e4240181245d22304f8150220440000400e004078140d012a291141121c8481244baba4018140000080380102404007a9f028224390902489757488c02a0440a00000a03440812,
0x1204913f80553e80cba88c0c48e40481306027c028000020140100f008034070200b2066202a860c0c8028000020382d0700cc1500180300003c00807008050088680951488a0890e4240922e900627c0a80300006018015,
0x2480200000800e2400380001001c3900b0000200388901200002801228020000030082d80280001e00da80050060000780100e03002005010450ba92332e02c421244fe2cc320655500140000100e0100100f01c0d044872,
0x941414f00c4ba27c0a80c0000200180a2e25c12100c0000040280201c5700080000204449001000034060050040240781701400006010024004050010000300800b0024680880001000c5880d0000200189901800004801,
0x802807805010030010060040000580900801c0089f4d21100200000600405242002000078010ca0040000d022010ab004000034020032e800c0000c01203d3f80f00003007b5001a0000080701c02c0100f01216833054,
0x100400c0523b0020000100e0b2008000040020d800800
]

set_option maxRecDepth 2000000 in
private theorem checked224 : checkColumn 8 59186376 224 11 11 2047 63 1918 83 leftAuts rightAuts specs 0x400000000132ff0400000020132ff0400000000131ff0000000800008000000000000008001b714009c665d00f430034a000040000000800000080054204af1ed6fff54206af16dffff54206af16dffff5c21cef06dffff5420eaf36dffff54206af16dffff5420caf94dcfff0000000000000000000028120000802919a5124000a09f122d8cf000000000000000009def4ecfde6000fc3ffcfd1c1000040000000200000e800000002000e7e4fffffbefb00ece4ffeefb27800e7e4efeffdffb800000000040000000000000000000000000180a00040004000f80020061804400edfaf066000000000ca48800004ce0efde706680020e02bee70a79800000a0005000900fffffffffffe00f7ffffffff9e00f6bf7bcf6f9600f6fffbdfef9e00ffbfffffcffe000000000000010b000000000001bf000010050015ff 0x3f8000000000000062480000189200000624800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001892000000000000000000000362480b92d892006496248000000000000000000000000000000000000000000000006248000000000064b6248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064b62480b92da920064b62480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001892000000000000000000000322480000c89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e59244c000000000000000000000000000000000000000000000000000000000000000000000000c89200000000000000000000032248000000000000000000000ca920000000000000c892000006a4800000000000000000000000000000000000a92489200000000000000000000000000000000000000000000000000000000000000000000 c224 = true := by decide +kernel

theorem glue224 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (224 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 224 11 11 2047 63 1918 83 leftAuts rightAuts specs 0x400000000132ff0400000020132ff0400000000131ff0000000800008000000000000008001b714009c665d00f430034a000040000000800000080054204af1ed6fff54206af16dffff54206af16dffff5c21cef06dffff5420eaf36dffff54206af16dffff5420caf94dcfff0000000000000000000028120000802919a5124000a09f122d8cf000000000000000009def4ecfde6000fc3ffcfd1c1000040000000200000e800000002000e7e4fffffbefb00ece4ffeefb27800e7e4efeffdffb800000000040000000000000000000000000180a00040004000f80020061804400edfaf066000000000ca48800004ce0efde706680020e02bee70a79800000a0005000900fffffffffffe00f7ffffffff9e00f6bf7bcf6f9600f6fffbdfef9e00ffbfffffcffe000000000000010b000000000001bf000010050015ff 0x3f8000000000000062480000189200000624800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001892000000000000000000000362480b92d892006496248000000000000000000000000000000000000000000000006248000000000064b6248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064b62480b92da920064b62480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001892000000000000000000000322480000c89200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e59244c000000000000000000000000000000000000000000000000000000000000000000000000c89200000000000000000000032248000000000000000000000ca920000000000000c892000006a4800000000000000000000000000000000000a92489200000000000000000000000000000000000000000000000000000000000000000000 c224 autL_ok autG_ok specs_ok checked224 r hm hw


end RamseyW3Cert

namespace OMA.R45

private abbrev Rows := Fin 8 → Fin 16 → Bool

private def firstColumn := (List.range 8).map (fun i => (i, 0))

private def word (c : Fin 8 → Bool) : Nat :=
  lexValNat (fun i _ => c (Fin.ofNat 8 i)) firstColumn

private def weightThree : List Nat := [164,168,200,208,224]

private theorem packedBits : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) i =
      (word ![a,b,c,d,e,f,g,h]).testBit (8 - 1 - i.val) := by decide +kernel

private theorem firstColumnBits (c : Fin 8 → Bool) (i : Fin 8) :
    c i = (word c).testBit (8 - 1 - i.val) := by
  have heq : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] : Fin 8 → Bool) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [heq] using packedBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) i

private theorem three_proved (r : Rows)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : word (fun i => r i 0) ∈ weightThree) : HasClique 8 59186376 r := by
  have hb := firstColumnBits (fun i => r i 0)
  simp only [weightThree, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h
  · rw [h] at hb
    exact RamseyW3Cert.glue164 r hm hb
  · rw [h] at hb
    exact RamseyW3Cert.glue168 r hm hb
  · rw [h] at hb
    exact RamseyW3Cert.glue200 r hm hb
  · rw [h] at hb
    exact RamseyW3Cert.glue208 r hm hb
  · rw [h] at hb
    exact RamseyW3Cert.glue224 r hm hb

private theorem lexEqW3 (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex f L = lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex, lexValNat, ih]

set_option maxRecDepth 8192 in
theorem solutionW3 : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1 := by
  show ∀ r : Fin 8 → Fin 16 → Bool, _
  intro r hm hw
  apply three_proved r
  · intro p q hp hq
    have h := hm p q hp hq
    change OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex _ _ ≤
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1.lex _ _ at h
    simp only [lexEqW3] at h
    exact h
  · rw [lexEqW3] at hw
    exact hw

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2.H1 :=
  OMA.R45.solutionW3

