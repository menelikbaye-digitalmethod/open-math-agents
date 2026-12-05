import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib


namespace OMA.R45
def g16Mask : Nat := 0xacb96354eb266b51b2b6553699403b
def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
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
def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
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
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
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
def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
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
def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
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
def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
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
inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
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
def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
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
def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
def crossBits : List Nat → List Nat → Nat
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
def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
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
def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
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
def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨i, hi, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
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
def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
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
def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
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
def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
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
def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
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
def checkInstance (n mask depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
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

def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6],
[0,1,2,3,5,4,6],
[0,1,3,2,4,5,6],
[0,1,3,2,5,4,6],
[1,0,2,3,4,5,6],
[1,0,2,3,5,4,6],
[1,0,3,2,4,5,6],
[1,0,3,2,5,4,6]
]
def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[0,2,1,3,4,5,7,6,10,11,8,9,15,14,13,12],
[3,1,2,0,5,4,6,7,14,15,13,12,11,10,8,9],
[3,2,1,0,5,4,7,6,13,12,14,15,9,8,10,11],
[4,6,7,5,0,3,1,2,8,12,10,15,9,13,14,11],
[4,7,6,5,0,3,2,1,10,15,8,12,11,14,13,9],
[5,6,7,4,3,0,1,2,14,11,13,9,15,10,8,12],
[5,7,6,4,3,0,2,1,13,9,14,11,12,8,10,15]
]
def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,8),(0,2,8),(0,3,8),(0,4,8),(0,5,8),(0,6,8),(0,7,8),(1,0,8),(1,1,8),(1,2,8),(1,3,8),(1,4,8),(1,5,8),(1,6,8),(1,7,8),(2,0,8),
(2,1,8),(2,2,8),(2,3,8),(2,4,8),(2,5,8),(2,6,8),(2,7,8),(3,0,8),(3,1,8),(3,2,8),(3,3,8),(3,4,8),(3,5,8),(3,6,8),(3,7,8),(4,0,8),
(4,1,8),(4,2,8),(4,3,8),(4,4,8),(4,5,8),(4,6,8),(4,7,8),(5,0,8),(5,1,8),(5,2,8),(5,3,8),(5,4,8),(5,5,8),(5,6,8),(5,7,8),(6,0,8),
(6,1,8),(6,2,8),(6,3,8),(6,4,8),(6,5,8),(6,6,8),(6,7,8),(7,0,8),(7,1,8),(7,2,8),(7,3,8),(7,4,8),(7,5,8),(7,6,8),(7,7,8)
]
def rMask_g0 : Nat := 0xffffffff0000000000000004140600500021ff00201b05f949f00c1b09e45e1837fffffdfffffffbf006ffffdffff7fffffffbfffffffff00ffffefffffffd07fffffffffff0101000000000000000000000000000000012030003827040060043f07ffd77f7fff7fffffd349fb4abfefa7fbfffffffff800fffffffffffffff7fffffffffffffffffffffffffffffffffffff820fffffffffff800fffffffffe184f000000000000000000000000000000000000000000000ffbfefe77fe97ceffffffffffff7fe000000000000000ff6cfbbfb7e597fff6cffffffe597f00000000000000eda6623f41fc47fffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbffffffff
def sMask_g0 : Nat := 0xdbf20062880bbf2006288000000362e8000000000000d8a2006b88018a2006b8800000006beaef91200644801af2006288002e20062880005a0000000000000000001aa202efcc0a92202ef8c00000000bcc0bbf61b77dc01af20052880005e006288018da0063e80000000000000000007bc80bb5a006bc800000006feaaffb61df7dc002fa02e6c80dafa02a44800000000002fffa41b65dc0000003effc00000000bfc00000000ffc0ffff
private def chunks_g0_0 : List Nat := [
0xdc800112bf50bc235496d611622528ee4001637016dc0a6189126dc001b70278510abb8f6bed6dab4703cd3da482cc66d3f595b700053c5254fb6edabb516a9fa51e12b470596e3000894346dca78a4a9f6ddb576a2d53f5a3c2d3716d612bb65246dc00021c44a518f622c4bd406c74c89dee1a85b880016d2f263db1b630004eca4b2ddc20019eb4036fb800013ea844ee9998fa65b7c00134330ce19e33e1f9b78000740eafdad5000b4d6a2d55a80011be9fedd0008710fed1db01e03cd59b1f69b01e30c5b8bf672f6db50aa9288053fb6c4e8995ea34c6dace166beb6e0004a747c4b8da5ebb6c000c11ac375396da0002584c253db20036b07a48c921fa89d49227f6c0000f41edfa6d700090d2224513fb58006d4daaa8c3f248daa0003d07c48aa903f6d50001e03caa4da80029e5abb7ec03698007e8fd444ed20001b837870491b44006cf4360f01ea1cda00001f03f439b3c0003606e0e10dece,
0xdd41d046091a3fbaf750008510a45b6ec0002c85a0da8f7503746dfdd600129254a3c1d83b88f16947c6d47ba802f36fee9a6463e9994f677ba80013b2c3340e3336dd20028e6e6276585974c135fba00033b67a6bf7300011422c4d252a421d4488b516d0a4594531aec8f72000546a9048ee30016a9f98760eefdb6e0000a61542b6e3db60001f03fdb9b9368da6db74f7736d6db01476bed80001e03c87f101b9828a240bd4936d2ff1a6be36cc6416d4fd656e6000fd69287adb4bfa9205017e32d7b090a402f772ac916a9db73000db613c28ed5db600112ed80bc1a03c079daa1414fee60f5b6c45890a41b96156da5fcbf05f8d74edb6c000c8dceb2d660dadca0036dc2adb4bd97f0cbdb60036d8c4192beb6d800db7b944cedb0002c85a2fadce00128d1e11625f728c41903257f42b1b49c9690b1dcc0017ac771b42dc5d275dca0029e291a7db76d5da8b55b9028a240bca484508b7e9b5929089,
0x1bc95204e09eb3869ad3de60002805159c34d69ef2000b2a3d84e09e34d69ef1001b577787c5fc2cf75eef001bbb77eef0001e43ded6de00017f6eadd7bbc000780fa923770001622d939eeb0014f29f6ddb57b56d45aadda9212a6d8525b6c44eebdb00003b0777edbb400251dd5bac2ca9111ca643b254a422da9205da3823775800dd68995205311ea47758000a21756caeca39b8829a9117a23692eeb0002c859c5cdd40016caec8402e771000db091924096db00036c0891349536c0004a3b602c88b523b600005e0c489b6d800db3b892a6d80002c05a0b54edb54006d844e13c28a24977b46d36d7dadb543cd3da49b683f8805fe34d7c55fabbb66908b6a7eb2a5d800a794fb6edabdd96a0590b4db619610d1c16d4916c89513ca482985f522231f98760ee9492488f110a6a5da811af17a5d8001762f0686e9a6463e5d94fa672ec006dbdb8a4771eeadac231510760ee9276d80011022772292,
0xdabbdc4d09b112948480910e9b937e6f8dfa191f53eb0cfb900021a43819f7e800430ff2908a816c19aac2bfdf80010ca1b0ce1a10ba1c8f7480328bda4bbe0006fb5431ef72064a3e2aab12c0dc800372065df089513867dc80002704f537bec0029a7d7480270658f74945eef8000fc2d506744fb9028ee400094529874dee003676d00734ee5d83c07bb6368ef0b4dbbf7bd3da7fbe37dedadf894c418848b4bfc6ccbb000204413f6a402106e2821b6bff7e000df01e83e2fe5f4335655a15ef68f7c0004a3bb8408825fcfdb6d0844a9b657baff1a7be0006efdf01f3066fbdb5bd76def744ca90278538623729009053bbdc00524df21417b58fb1bbeb7d800592b2d660bbdf4000638c94ffbe400251ddd8337b6dadebb6f7ba2654813c29c311b94804729ddf000028051862361698db501bdc0045ca48140648db5ed63ec6accdec0036d6f3dea00186312193bd0002fedb5bced0e0ab478317be0c,
0x4a8c003a8c519548024c268a825461b01e1e00386d422774caa196d9b35178700093f2ac9df0d001c236d70a4a41d123888615c3069ad7e140038570c61425c50a9fe140005b8ba1769d78600011227b6b70b000b5e3d8a019a34a3209e61fc28002c75b82a4550ab4efc20005abdabbe163da7b53c14006f7e034ea9f708e0149384edadf14fe92d41e0bc1d8008b11c235808cd1a434d41431dfa12d6445415bbf40004c09a8738480008211c24524db5be29fd25a83c1783b0011623846b0119a34869a825902b62a70800031c64a80e0e003838740ea92443f05116235808cd621c1400706e0a22c46b0119ac438380010e28124706001c1255d322da5e6a15436c351782800277b86a1704000b01618cde06002ab5a6ba719f81000defbfb7ff00df811022a1be0200021846431c0000040083bf37f8000e21c839a49dfc0014eaa411fbf0000b3dd7be000539a774f148a92a7d5584508bdbb55eb06d6,
0x1c5d4888a117c6b8e71d549c6048a52e2e0002704f455c74000500a28ab8e00007c0fed525212493c4ca99e340038bf198f8a938671be31c6929466147c5c000b81782f53bf1b0002584ba57e34000278570b28978c80010fb584a2474921d78371800014028a2a07c0fd1105444b6ab768577ea92043c7be1948c4cc33a3e2f38b8004488981e71600014028862455c3c0002c97754eae555abd74b816d1dfdc3e5d800dc9bf785f0fe01c4f8a705e2bc4b84849a4bb690b84217e32e14c1657e2b787800e1412784a17a4a10b6d2c77ea1d614d2015bc540021643210b8a0000881150df1300010020f05e1fc482453aa4b4fb6d53f17e32d5fb00e269483abf2093480568af4edc3c0008b11c23d5984984c3613b0ac15a9df89800e21c476d30a1b236d4071200026d4f8a114694b88800df2afd6a8a91542ad3bf10001c282453aa4b4fa9fedaa83c3b87a520eafc82489160032a9070f001c38478a0,
0xe17c784da4fe4800392725e48000488934a5c9c00313657c97928000ec265287260002a85dd91b4ab015f0690d686792800e491f38284e09fc87920000a014790b1310c21dff724001c338dc33e42003676d00734ef716d1de1bbad3717e3fc869ed3fe45b6b91acab4368d7c08010821524f1f00034869a85e460017f71a593c839100054813827f19e3a0f81fa9d0d1beb902fedb5494492d0a4031b90800197c1f900000a1c3f8e03ee30bfb8d6fa197c1f8f800b1b80ac7e035edc68006dade5c60006d5df0bfb8b8000f9bbb77000a794fb6edabdabbe2d4717525c3f8c70be3db8948f1a5b9bec442490e81d92a6e2001c6f8d71a0001d43ba54e3c0038671a11919844244e340012a70c0ed19844249e340038cadce37497716e20011f38671be30a938346614228d297180001482985a444187710b28bb6ab7100009c13f8e85e8662ea13f1800021f6b09d48e9243af06e0c0038b89513426d28717,
0x934805fabfe5a2b7720000801079b6daa4a12385712e14002196f9e201215fd2517fcb46db0915bcd8006ceda00e77dd3ba7db776aef886414028a9be6a0037bf2faa7572aad5edc9c079a700e274936d7097fbc1a92f3400010020848a48ff76d706a4bcd0006ceda00e69dd3edbbb577c5240a0146328a1e0ca6f9780004b2ef8fd53ab9556c75a2ba5c0b68efee49ca397f0be3dcc044257135ccb99f00e27c5388f09094ffa5d80008010798f11e660036d305e47cc800047090ffb988004921d03b248e6000384711e40b578671b615c440072fe01c4f8a729a754fb8484aa7f5079570ee5db6b95f2f00010020f2908e1229d53ea7fcaaa0f2edb5c3b95f2f000c4f9072b57e2ff968ac15a9df970004e89d86c72d0002b056c5ee58002198d91b6a0395800e0cff8508a34a5ca80029d549bf393f29001ca380713e0bca000040083c1794000a72a454953ba7d642d208a117b776b6d5df1c9b93f24,
0x65c542679bf67fcbc0008d12493b9700011422e2b458165cac000740ea957950000a01478fa92e14c4e9170ca4625c4ca550ebc894888a8ac2ca8f03d85ec985cf2400015c2cf15e440002e862447c7c00097132955f7875e2a0038329b10c28451a46e140037bf2fdc8003725a6b51bbf6771f0594e6dbd3bb736eb816f0c198300053ce23c0800553aab74b816ef001b3b68039a776fb0653cddfbb92b084a7b4ff916daa4a13c28bfdc1800385711ddfbbb06720e2bca4272c9e18b33060000a014706720e25beb8a8000780f913f120014fad5edde22002c6e02e33c6ac7e03df1b4f772a40a3bd4290534420f512f0a001b477f6e4059c7ea9d5cb1d68b92728e15c2f8f73011095c4d732e67c0389f14e23c24253fedc800385700e27c5394f09095c8795522e57b6b9770a00010020f2908e12390f2aa45caf6d72ee140039a70be3dcc044735aa7572aad5edc9ca385700e27c538af20e25c2692eda,
0x61569400539522a4a9dd3eaaf642d271111422f6eda7dadb577c558b4bc94166f7e1626f9dda40016af9dda757eb02d4a9b0cc1b50bf3b0001a435a19b52002d3da9b4e000660d08abcf0006fbe0a14028a9be7600393736e7221a913138bfc338df25155ceb9280009c13d6473a00093d28077e72003676d00734ee9f6dddabbe37270be71cdf9902c86414028f0adc80039b292e6414028f0ae640029172adf622398077491ce0007375b9ccb99000e19c6f9929111e24523086a4617c30a2807b4745ca7ca3c2cb990000a5ccb9900009c13f857370008861173307a2cb9951ee640004a89a1369439b0000ea28d27c6212a2e5490520a6bc059420e640037202ce491f2a070ce37ccb8373411e2455183c07a9191404ea4621b72000e694d49f94a2c8ce79a0002e25e8c936be680002a85a443ccc0000c022a939504e547c6c1e03d0b2a4617f2e173bb51e72be5e4f267d343246fe9a93f67fcc800542,
0x85e2b79e80008010423848a44ff7a002c59148fa0f2e60031c64d1e08508c66b0112f163a0800615cd3a084256525c56c2f093c57a08007db08c450cd603d04000bee5bd0000312627bd0648dbe5dcff8071409212a9202c57e2b617f3f0001055fd241582b53b8bfe7f2b29a13f3254d79f80027859252f3f00022b8a8427dbc5400706dffcff80709e27c502573ddb4c28600d3e7cb079e80008010423848e7bb69850c01a7cf960f3f00036f96f2d001cf8560ad4efcf80027615c2bd3bf3e0014901673da47cf40073d17c36f96f3d000b1f9289162436856a83e7a0024473418a3293e725001b5b85f25dfe223957300ee9236b000b4bc9780713e03b69850c01a6b5c6df2de4a00020041e03b69850c01a6b5c6df2de4a0016aadc19232d8572d17dc040008614228d236ff001c04166d6e01c4f8a29ddc61090ba180cfb5800040083bfd4eaa4e0c24523086e7222ad2c7cdb4c05850d3dac0038671b,
0xe8ebfc420854ab2ec000d3e80b297bda1b47d1c0007f10420d23f3f000bfb8d2c9e8031c65afc1022097f8801089279e800dadb6b7ad5dabfb939e84e09f586b12f75a7d037200054948ba05a4e7a00379ee409c13eaed5f5a634fa02f7dc800152522e66143a02d3dc80017f71ae816915247c09c13f8dad3dac0002805159832d69da4001b477f6e4aa7572aad8eb45693a1f45e51b5a9d53ea7fcf785f3fdb5d19856ffe55d10445a200030069f40e7cb03a3000e7f48b95740e83d104430ae7e00020f00e8a001247300efd10006ffe7fcfc00040e27d0c000ae15ea0fa1000e85c0384f13e2812b9ff40615d079f80008010423848e7fd0185741e840005f8cb57fcfba080058f0caac82cab56dad3d23ab9cd980db8b756f4678d15062b457ed3194c004789156410910d1d093cfc0030711e28194ed30ea309fd422084125786d3001cf79573fdb5d0780709e27c502484aa45d010b8427fa0b28f2c8,
0x9c13ed170be707cc003138cbc338dda2523cb94dd25e44935494510ee2394c0685e8a881e0ce1a0a0d930c85d1c92679bb9876880013c2c86d1997240002284cf2b172cae2b27b199c88000570b2a8e8f0b2e489f05c8c884014949722df7cbad14cf35b2e2d10002c74ccc8ce59de786d1000e0dcdf7fe0cdc8b7219540e19c6ed17323e6a4447891a3c2c93e422173c9df78c8e8f14c4aa920b88a21603f0bea883b0775d2343a413370adfca51b09787cc0054265c6c199b8532ecd883f48000b7399a9ba4a7cc29053844184592f35de2e46627b3e6001102925ff07ba383f0ac2694c32c11e338682a2506bcc3a2ef191d22785352947cdbfd2f32c7cc001712f464a9b5506c2ec8b2f4800058cb24d0e8e00371da25236880003c07a8a3720000a01478560c001ccf850508f9c6e92f3411ea60298564416880001d03d56acfe09977832d15a6b51bbf676d0a734ef816eede1c5f7273fa7b4ff9eeda,
0x148b9572eb53d115f29be18c4c446e200014028abee18c4f85a9b111cc3a2075c1800047893dff83393da204bc2831da94288543673b0d47cd6a42c1a07cc000660da85ed1000e18af831a14524b004506a8583313e0b98a67cc006ceda00e69dd3ee23b76d3ed5df07cc12ee2b4447f85f1ee602237dc7be19c6ea05250a3c8b6fed85249322908c542195798ccdd047c0008a11626a2d46419c35d3d0b2647b6000313a6f4eea070ce37c102704fe32a4789724a4b6ab7688d125483958b923f09c343eb44e265496d8e6533c9dd4237ecfc8f80027950b731bf65c4219f732000a9028051a4bc4b9272b23e2755085d5242678200053224b825322da5e4c7b616c4599dd91f23e0014d722125cac0003d07e89f920006c7c1299722001c1b9beffc19c796e70ce37496d172252223f93da20001542d29a7d625526292b5418791000a4968a9a16e3233c099369b440009e1639a044d9b5a20007ce9172a,
0xa923d88811369799000e0dcc952524a754fa9fd41e564f29a16e959366a1d45e0c00044089e65cc800730e881d798000a45c229d53ea7fc3aa0f06001c1b7fda5e03b698574018034fa33014de9c06e0da190c004788ae4e0961605c0c0b5110bea093c0400701e654ea9f541e57cdf8a04942a85c2105e437c0400047091c8812f1ea4bcdf9db0011fc9f9b80018a32a900498a82551284260230e1073b001bf49e4aca6950cb74d9a8bcdc00740e82c2b9900058f0caa8133279832b46e2aebc8980091a3c66ebb577af55fac0b9aa5c74e6cd83b09c880049fa85cac00725a4bc8b9100018a3293e725001c284d0a0602c1c61f220000615ef42dd127cce4aae140009fd4233933b7400062424586725a4a3146527cdc4000560ad507830005395234ee9f557e23b76d3ed5df15615f9f3c1968b71025dd11ed89f0bb53c7b9829b1107cc0070ce36afa9286311a8554906c116b06188ce5002ca29ee8,
0x173bf4002a3e682477e800dadbfb9ff01b4dbbf676d0a734ee9e6f0ddd4f78bd3fe7bb697ff4018034d652f84de9c06e0da190b2429053dfa13e928258be251f508149db58002f7a4409692855dfbbf40008010821524f010011904b2527d41eb7e80023f69ad46efd9db429cd3be23bc377717dadb68f984e09eb4f8674018034d7ba6f4e03706d0c8593552ab71904b17c4c30bdac001520500a2b4f867408f67cc006d1e6047ea9d553e7d0fa2f28e03cdfa0706db5d1152748a754fa9fd41e57c57a4825e40c009d88ddfa4f1a074b0edd284cb0119a34a2a91f000af1ab9a0e960039c93ea665c0c79916ddd28003fde55cb89e300193478cdb3fa5d50ce9cd9a8bd240030aa4a0978af1500012384f48000ff79513ce2bc5024f474421090df1500011c24525e69d19838d85e8673a3f1549aadc3b99b67e4fe677150001242f220e8e0004588e49bd1800088112c2ba2000a45cca9d53ea7fc3aa0f37,
0xb45c88006fbe7222ad129253618f7e800da013827ee2113cb948b130ae1668f0b28aca8c4ea558bfc7c3ba92176a881f52312ea5f71000537ce189c65e374979a74653015c346e2e3ea484cc5f115158593261729ec666e2000a8c1e03ddc42e85da8364cba0646e2000bd2178d764e2c864456114ba2288d0dc400043087e73bf767743e8b54f94715da7d0771748e45b4c0030a17c36583f3e140b142574757bc8800741dc5b880030a17c36583f3e11e28162a9c0bc19d106e2000b1e19708a756dad3f3ec19d229f0a9b716eaded41dc5cdb95b01e4412d79ed3e4ac0048d1e085088666d3000c2ba10cf1a2bcc25ed3da60036d30a18034d8288a1289bd380da190c0b8a800a734ee9f711dbb69f6aef8dfb54d4888a525556abd5857e18f8fefd001b439aefbdc9bf54888a11823d4951e1650882e2288580fc6d2a20ed48c2fa97dfa00399a9b0a0b738dd25dfbcd9490520a7088308b28583313daef,
0xe30bf4638d81b2b257f8834fc335650535720fa180618600017e71a18eb279b80049a9392a894e680038aedae30a902704f5a62f86d8d34dfc5400050e31c7f8c000e35c579a84e09fcd38a800197c6d64f35000b4c6cad05f81a3a329c12c27d26f34000a90285a41b2bf38fa2053fd181f896539c54002fea4413827eda5a630069af74de36a2f894130265286fd0001e43d87e48bb88006d1dfdcc369f2adc5b577ed39e91b3ba1f45aa74ea9f53fa83caf9af15db5497888887fbcd3a33071b03653f0cd6022652a877114fb421521e8eae369800e83c578a800113d279a800a4bc44445242792b29a13fa6a64b8a8006154946dc973372a66393fe220036eecee87d16a9aa41102279b24de721df8af41dfbbf40030a17c3646db07a3dcf82108e442a7162867dfa0029dedda7db7400522e874e69dd3ee23b76d3ef8dc554d48f2ee8d556abd5857fc894c6fd0d222189abee3ea485dc5f133b880004f,
0x8c94969bd510ca268504528b434f76f236c647c61c77173ba79c133268cb4a2d123d54d5d51c623e00284d68e70001638435862c93ff34e371dc62f370009e9410cee680038c0b358610821a290b81950ff18000a11638435862c8660d54f5c60006ddb57b56d3ed6045c5548d53dfbb58006d0df7b4f8b0530aca4a9071816c37692efd8c9b677e8005b94938defda4bc600008fe4fc54000530aa15949095134952d503e541bf4006d6aa6a4447891aaa9312a076aafc9c0a88aab026b756fd1622db8aefb82e1a14c2970c01963cf1b82319869ed6000b0f8aed30bab791006ce2a00114aa30c9c540028457f173698da57d19b8d8634288543606b5a8341606fd001b437ded3dc88a61903e1662db89065a422816cf1bdac05791c1e0c2a682d2911229315189adac0037bf0ce2c269772920bfb58000500a2a6f69800dac054116d3b4d6a377eceda14e69df02dddb8b9a717dfbc5780881a7b4ff9beda,
0x587078002848654942374c586ff03b0a0c19c9c0abfe0c6fa60f0d161226865300122c4a0f0004a69ff9389a600c0461f270016aed3f18045c576b0b31bb48024ac30848976b00058e10c232c37f81d8590c51aa9fd8609aa3e12df4bfe6c6af867ed6277cf76b000e704d1cb39b369b58006d6d9dd0ea991fe95d340a8224ae1d85074eea1c6c65c771229304d7511151e48f8001aa35a30751000c1d850d9ea0003905a5e2ac03a6800e9a08ad2f15e9410f84300e9ec25850dde94000600d34de9c06474f001d37a774a02a95c3b0a0e9fcf8600c1615d34002c3e063346b74c4f6c1a160dc0c09e85c8c45a9d3c000420868a42e06543fd380028486410fa62c35b22aba68001983506aa7ae98002d2f155b2c00610c418a9eba5000b57b56d3f18045c579b8b11662d961842087ca51211fe36376902701a619d4e09a8c4d8fa5133277ce08f800e7bce09a32d65ce607d74a000524b0b30e7a00000802,
0x1622d98871b02b484340b950a2ed612c609e1960ae0c001d295f04eb53d440070c627c13a500057dcead4f3d001c7b6b721045c8400721a4bc9c4471bdee22d2608c6262cd88721000a6f7dda9e4e00027da957dc33822bf0daa6989888e42000598d361cc4045704000957950764a9b580047ba4408b8df0c57d83044aa4dee22d49063c1800292f1e83d83306000549b614905f0c289b060000a018c36a1583c003676d00734ef6ed3eb57b56d380b09c13f89724b55bb60f2914a822446892534fd84ca9249a08b6dd2116d4915005d0160002ca1f44fb483141e0011ee91022a81c6f8600b112a9028051e09c84058000174978f051549c5844466dfaa476fed8498a482f88c534a8774ee601600043087e3c47e9cf48d9dd0e92d53e374ea9f41edaa2ff9f74d02a0892b876e62ffba704a09747fa622908d05c6c2c223e0036b54183c08b95f15274c00628ca277481cc3aa3430780074e83c3046b73e,
0xb616bed6da712eaf94f863da40038f6d257d69f9f0bfb5b6bfa25b0db0c0369000549bdc2188b498a84466d8001b4b6c71b601cc8443091bbc402186353ea84456d2000a937b863116a7f99000a4bd115241edb0002910226c7b4a9d53ea7fc3aa0b630011ef9904308d6c38671b5436bed6da7e88b0fa66d211a2754e6d953e18d95abe19a9e8626d2000c2a92f32e8810f7bac383c25d5f305185b48005abb4ed8fa4721ea2227a92be591c6d898b358610821ed80ebb49b1800e19d29898b61a7d3d876d9617d4800525e3dc6f6c2bee6eb1c21846586c4dfe0b24fe26867b0eea2000588d31ba9c39b80008e12825a1ae42000628ca5874802104944bb600047be19c6db188954810d618b2501cd1b1800a4bc79b1d57ab0afa0f2a458e2cd61842db0a7d1205f6c60039b8b316ca1561c640861954e888ddad8e996e96c60029ca91dbb55ed5ed5b4f5630672111223449751045ca91f2560ed19775461,
0xe20001422fe0f7d317d6d8001c663d6fac18bf83dafa18b6b23d000e9eb49698cac180008fdb0a511e83c966b65354ecdb4a536d63d0005fc2cc5b2fa0f4947060dda4027e3d6d28f4002d76d5db0054116e4deca903daa1453c4832dae00014787a1fdec00390740e201e83ded854814028f24dec375696d8000a85b1accb48a938b05f53e26d7df4c597c4832f100001ecf9ed800149ab46d60012aa559c7da400218d250d02376dc1f84f1dc61e0c0011ee91022b61c6c8f9f30f6a857d74c6c76b165f120cb6b8000c21889ead60000a41502aa1f6c6002d65ae23e00368efee6047c05d53aab833a1b63dabb4ba453aa7d4fea0f2b275b600a822e55b5844a560ecff42322733a66d155210c6cfc9eb53e8cc0065ef483e34805800e41d0390b0057dcf85fd25113bdc46892e8c4ed9eb50343480568af505b60006d2045d3b6b0895429584eed2001c7b6b6d6001c83a06d2112a937b84354223580303,
0xaa955ba9015045c41c49457fc1fc41d1fe994a4e74d12ed4b0058007e408b6c7101acbe9f9000e9cbf83c87b0fcff034198db6fa5f908b68e515a13f2001ccb6ad3fea4054116e4dec8a5fe83e0f21f8cb25710420e908d85fa32dc4946693bd800720e81cfd64d8d5eb63fa9000a4408b9ff32a7fd4c3c87b0fcbebaa051e2cb706b5ac593d4b990007f94946299868ee24a2f54000bfba7051e2dd4964f4f5fe3597d07a4989536cf5300014db1aca5b2337a9000a4bc906b0dd5f41ea900814a5d38005ae0f61f97d6e7167d313ff34e36b7028f12e48ff0cc0625e435d0f995733cc8002fe166be83d24c4a29504b5ae0016b82704fe25c923d6d5e6405411710e3a66034751b1b63fa707e6785159c47a00095ba774e001beb9a8c75a1d4400059e35bd9518a2a462f86d8d34dfd3800719e41d01667320011e80a822455b63880685f5d3215d1f1663357b8dc130b3c5ced28f40003d07b4ac2504ea4c,
0xea64edc1b871d70c00013332ccb4d4b351cecf21800065c530d9d2da665bcbe4f12ca4bdd996f000038166f85b9ce78dbf25e62ee91c7a977b604788a52417d4b8768c6341908b24fa2e68ef32dc88a01faa27e40037b2921142504aa4b522281f90ba176ca1f9000a474de9dc30a7dccea03f227f4d4c9534279509f90007e55a2b5575ad95dabbd7bafd603a993b278e1df9000adb60a78f53001571492c0abd58ab0752001cca5e74e27ecbb990002664edc074e000530a84c4a5a588be1859ce64a8af320000f82e061447bd80024b52216b76ed8000246d505a5232ec001337e4fc80047a496a44502980bea482b095861bb63d00011423d492980bf1e80003c07c185518740ea24525c4d8c42805c8c85d4bc5940d08600001e1965461d03a891496cb4503356663f9f9000aa362ee85ff9770c00702001769ad46efd9db429ced62664d29d994e05bba3d701a7bbd82704fe254978dbf2daa2fc65f35,
0x379d740032d65c53d9b337201d700008f14092fad800e11b69850c01a6b016b8bb1569dfad00007d4844d2920b8185777590000f01ea1d5d8153ac000547b8c3a24aeae002b456aaeb5b2bb577af75fac07532744edc1edc000a836e0548f40004ac7a0aa169493210a62cb8b2ec2de2e4b7800b2a14829aa007e6619f1958522ca460b95d9654005945301542d2eb172c9c5948cb2a0002b2eb173d5950054db965000568b2765282d95b2600099998678552621bc66fd580003c07d0a45975502bc338b4bb860245510760ee26949061536a6b996e9e706429a9547070c0002910a6a484a89a5441d03aaa08610c000755122a884d0a45241850f29b53416baa800496a444d0a45241854d85a535d540003c07d0a4596d8123c55510760ee2694905f536a6b996e9e7063e78190ea80009999632ecd79900052214d49095134a8a8e0740eb0c36c0002684f89fb8897600218568ad55d6b6576aef5eebf580,
0xeb692f06c30122bcc5df53a47d86ca8005256567c21d5220f01f091eae269514f8001c6d6e0b316c377ac75712a26987d950013e0588b316c9b93b0c84efd63ab89a65836a7c0005b90ca92095135503b04305e62efa9933268cb06859502bc582b47a330cf0aa5352e2642789659f0ee88f4f800092e91f5b123656ca800ad15aabad6caed5debdd7eb01d4c9fd422774d4c8738ea6003a993a276cf1c38eeea60009a595ec200128015e19c582b4bbea8bcf9e5aa8f4bac5ca7f16514c45edead15aabad6caed5debdd7eb01d4c9df3832063e787600004cc9a49febe00185750e81d6c0af5e001c22f4f5de7c30060b0abd20016070308434eb130aac03754f075613d74005abe0b69d60562ac17a6f480008211909f5c00087563de21622cc5b0d3bc9c0c215e60caa7af48751229b93b0c31911880aa24ebbc6fae13427f7a89f332274e12f4800eb84cc9d398704e1087f5c000b225df5c2664e9c1384,
0xa83d7f95de958e10fa280e9f10c0000cd1a434f8199a614305c18e81dae8af4800e5003a7c042086ac9638751622d869a6e4ec322900498c4055124300005beae55eb310c36af5ee362fc65f3eebf5a136a6e1a11e2b0599ac766eb259ca0c5bc003f286010fa280e9f1cf854ad75b2308660cd4f10c0002c0587c0c610cc4f13e00070886169f9f5ab18030585430000b0381f5d0842c45b0d3ac5be007560bd29b93b29e0ea3229046202a15912430001b77a95abb4efc8006ceda14ef6ed3eb57b5769da77e53e30516f5222450e83c07dd5c2e061a3c2c90f0155b3c6f8b70ceb22da194bb861d50b78000a414f8b015eb6a602d5955b9c6cb796f0002c4598b65d89b93b0c8b2a0016e432a49502ca96f0efbb430a9a2de001258912df0c1798bb65948c68321164bb05cc8cec1d86a16dc2de00111250decbcc5db2c1a0c8459760ec3508b796f0004edc1b871d7d84001332685bfb000012a26b07736,
0x86169f9f5ab15381aa0f5fad1caebad76aef5eabf581bd010423745eb8038cea1b3361610e04b57a1de900ad734fe80af6418cc0048d2e3a7366c1d84aee000600c161581800754865492f5765277d8bb00c51957a180895134af4ce2ebec6685d513a335472f400018779b0376402b7a303e08bd00013c3001222b21499b9534baa19d39b3517b28004fea045676400148fad8cf1a2c1b040000e81d9592bd3366719f35527f81c00047096875798ac4390a42c5ea0017a303deac10f22f40002da641b512f31fd6db3f62000c2bb030112a26bb1015e42af4ce76327e4f9ac760000cf1cb39b207d8c0024b4a1d6c4893aec5274ce33cdd1d88000ae15ebad79849096ae15e99b338cf09fb55ec4000678d1c15d6c0aa81ec00000702c279d6ef4f36603d48678d15e612d830740ecac8cdabd338cf9aa93fea80029184b5e63306827eea400183b0a19f828004aca685baa1cd9a8b7a4002c0ac55821853f,
0x122a477ecf7001c4b925aadda950b78002dfd0e9cefb753b402dd3bab9b769f5abdab69d09213522a4aaf59812219445560b335fab1563b376709993429f1e4590b3a3dba84d5e872ce6fb190829e0014df2702a1a54c75b752002a071b58216d092135221a04508b1235f832cf70db689d494f174c9c592c229e0003b89aa41ba85cac2752002c181529efbe8e8b9bd1611d494f00148ec186b172b0a8f0b2b060027b8b316cb085d2c40d6add9289a9ee00162d241342e45d4f79ee002b2568b3941ace000a8560c0aa247d57a0a7b807536127b80029653e999709e25b27b94f0006fce39ca6ab7a000250a461aec1d1e1657a2c256470160c000e7b09610003a975452ef4000678cf87294b753610001c7392729ac58300009c16739afc002d35a8b57b5ad6f5fb616bebb800e602184396fa73d236755ca754faaf598bc9816bbed5a7fd7bafd6817e32f9f26d4dc34180d60b3358ecdd64b39418b7800,
0x135baa3cf1b5851985d14f0013df6755cabd1e3a4525a754fb8dd83a83cae180cbe9a0552bf317fc12d800917ebbb5090587fc0021873e1838170384108dd7113858a403298071502aff825a1c86000219524bd5d94628ca276ff80ad20e764e9cc3aa34381c0000e0584f2bf3fee8b7a425895602bcfa90d1c0a002d5ed5b4f0c2c1800b0781f02f4debc0552b8bf196c0048a6d4dc3546847813422a3c8420874786db091bb1f23c0005af8170400e5b810d6c8c21989e302800ebb81b9f608001c6ed28156142ebadb07c0e003a2f5ac0a002d5ed5e5003ad3ac09f010821f081622d869a6e4ec3229046202a8902b06744e87432d830014e76eed57e5b40b7ed39ee1d850583134a4b02adc167be0072d90aa1950ecf7001c6ec260502b1985dd1f0780fbaae05001c577ea91c0a0000702c8cc2ef7b51fb08002c200edf0b738dd83b06001fc7570796100000e05919b7c0ba176ca2c18004a895c0a82c,
0x116341758b99ef14e168000780f9516070000040180500ca46925370a89215142907c2cb6f08885a02fb08da65a6a525b837085861680049694045f532664d14c4f78f02ed7983c07ca8a3c000658338682f3ead1e23c000b290c2180000aa1950ec7a000a6e18015e19c59966dfc0b1eba99339ee22d48b2d352cf4b11619a10c000001137cdb03a1de181502b429a402c85cdaa8f514c45edeec2cb4d4b3d2c33063d0000780fa148b26462e76c08b8a781c000ce1a0a070280049693e1808b5313de180001622cc5b3234dc9d864594001d4c999349ee0f01f2ea164a883ac781769e1918c89ee0010ed949ee0001e1965750a43a0b26666f19b9549831e00043016e2ed3c2f30789de148c8860001964621a09e17983c1910a618000ddc53f7f53cb4cffb6755cabd792afde58d053c00539a76ff800577e602184394fe3cffba1d39dbb6aed3efb753b42ae05b524a4448a12427c540aa540d01944557e,
0xa44a92a071b85b1e38f4d0c10a844acf70ed1980af0ce2c14e0d8b316c877acc1b00119b6f0bb93319800257db00577ecf70000b2c20764af340004f7c10a844ac780ec1de0d8b11662d937276190ca85df5943a14f8b0158c51e00049eda13400a839e19c5829a1d8360f2148b2190c8b02f5983600000876dbc87579eede360f4298bb85318a918b252f19a180a0a843213cb2e1a06ce99cd03ca58a991909cf3400003e0c2a694da1e0b5b78006d80a7c580ac7816d6541fd218f00010ea9111981f6c00049623303af317748e3c4780001482e21dc100000702cafc2577c6f65e62ee9185f8f01df7683d8c42e5778b28615093f0d065c6ce685332c54c8c81e59cf3dc0024b658230683211650c2a132e367342999623cb4c8c84e78f000099f6186000149095134a86bf47aa4b0b616800afd1e94dc300eb81d0e854a3d0b4588b66582ed372771910b4002a28531e30381507e2c9798bb448cb36fc2d,
0x52215a168b985f0b4001332764f1c3c78001509969aa66930cb242d00106c44ed8e370b64804e09f3dec272453424948c7802bc660d80054814028f249ef61150a9a0ba1d43b8928f005548f0cdd41521532516d138642ebc0b240004d009c13e7bd8485b1e00af0c982a482e8625e82da480b2dd41d702a7f172c8a1680011a2752558400119a3c015db3bdf8608b4941d37549064a2da32cc198200291c780ec1dc5dd946571e00042db08a4a168006262cf7c00e6202344ea4adb00038dcf7a482c45b26e4ec3213b8bba460a78b05e5e9610000270595f84ed23df02ed95cf70010b6924661622cc5b5940ee9b93b0c864a2ed3bc2d000a923dd220a1c6e682920baa844689d49409c1671f9a000216c665433043b077db205691d94176cae68000a6d1e00aef7e1822d252919761d3706ea27658596cc13533040024b7f60fc4929a8f000045094495198000270595f84a523df02ed95c2d001bef69c7b,
0xbb820b780007e18976e08920002a071bdb8db05b5940ea1dc472910b3484312a36d80029236c0c42cb750740eacac663221729fe480156d80000080243d56a480530b35710daf01640e5b620f92000260eea6d82c45b26e4ec3213b8bb5e80f8312a45468742cedc00119692430a84cb8da4cfa68588f35352e2641b636c000a637b8150ae1a10f4f7000038166f892025d4c0570d087a680009214d09e1502c8cca480002dc5fcc93659200015247ba4414028d40e365be16c900ba18950c66983baa68430a84cb8da4cfa6858a9a971320799b642d0002c45b2ee1769b93b2771913400007411892a6080052425c4cc66543bdc0acc19202cf7c6dc27f5089dd353214ca480006562ee480b2dd43317503c07b6aa4800086124260d42db924000133269b80ab9626693040043092150a4800001c0b37c71f8f0a4aa1097132a61958bb85a22950ee02c54d4c81929df0b40027ddc02e4b14532af31248000,
0xdbc0004b89949495b7b8151256536fd246562ed4b83c07cbd2680b21a0bc05cd20e64baaaed97ac1666b1d9bb393dc00323dbc2e6464d0000038166f8dbf34249a92e3fbd82929143c0ff97478b54a8f97c930008891183f9a00004b8996562ed4b83c07dbd911af49a022b970d05d42c93e8b99273de498000ae1a10f6df000a442b85952e0fb7b6df8f150a684d000095795077545b7c002a4a4414028edfdb9b70005845421754f89713292b7b892b28caf6f0b2198ba81e03d577b7c0032317330c9e957dc1b78004bd9866de618008613dea14f7000038166f8e3f1e14954212e265958bb9a0234492a19ee2c8662ea0780f54cedc0009f7700b98a655e5ecc336f3dc0029165b340590cc5d40f42a2229a00013ec231726a616cd052e158d53331c839ad56ed67d340001966d81d43be079a0001c13831ff0b40033366a3f9b600085a1382796f9a13dc4ba926d8c4c588b316cc39372761a6322482d8,
0x8360029bd7e8cb4929def70db4fa90540173512680b2dd41d1bdd322db3c6a2b7d00055ce53331c8eb5bd8006f62204b899669c6d898b3df003a333106680016084f0b6a44452124261a1be86583603929a56668cd000216a39689be8b2394cd3952b737f31e0d80067ad02991fa2194d5be8002ae7299a334001bee0d89a6cea6f938150d292c45a986f60002da1352222e735323f47ddbe92f260d9dbd96de54d9c001ca668cdc87ce6000038167369260020dc66926c4c59b108360038dac10b684909a910d022f7b8659262cc5b5940eeb085d32c92600232d24926728abb3492600267d323987ea9ac9300003abf08adf0a458985be36b060d800da106c4416fdb15038dedc09c13e49d849eea4a730b6b281d43b89252216690aa30c45bc00465a48174312a00ec1dd958bb5e8341910b9dbc0553f8b2861509975443694d0f34e62db3c6a2ce600087b8fedf0b2bc059430a84cbaa214ba585b278d45,
0xdec0000702c279d16f4edcdedd249db40e962504cd7edfa00183e0612fbd8000c71b09e76e000a444ef86d32b885b66cdc5b38001bed9c1102276e29fa75d229f53f60350795ef617e32d36a6e1a0df40030ae221d46cab358c1277b0001a434eccede00026ab04d0ac5d7d6071bb4a0552588bea1b700037d7e54eba453ea7fd7e68541603cae7bd831a434ece0bf1969bace00059012b9081558c31d3cd9c000c2b030cb4dd6640052433b2b29a5433ab366a2d830000381613cbd2334690d34fd3dc00560b3358ab1d9bb393400029f54810fa280e543199f900058148af35e753f4ea9f53fe1d505be800b57b579400eb4eb027c04208758ab029fa75d2163d3e66822044d83668001fa0759836519a000a72ffa9f6ddb57b56d396fab8a49f955eb31582ccd62ac766ece133268cd044ed8e375016084f0b6a444508ba8824a0d9654261a2ca37d1329559596d176ece7796ea484acfe3bb2de00278d45,
0x59d70466d9c6fa0017cafb1b3704002a4c59bcc028500a27cc0aad31b2bf04589612e92edc0006fa1ee49aa15f56d9670cdb38df4000518f56d8000c21989e2ce0005fabfc5d3f2000bfb79b7d001b548fc7bb60cd00016fa79bf9ff6cee87572af55f5105bc00577e605bf67743ab957acc5e4668df79f5b6b4f6b6d7db0b716ea7b8be17efcba216f0011ee9153ae1d4faa0cf7000fca9d5bde914fae0d41b87caece0be17f71180cf7e2360c668d25e8118ce3fd277716c230f0ec1dd59849e58a0b7b01544810a8e13a72e685a83f20009fb6e13a5e066dcb93f75dbd800525b8a3ada06e80edd2ee280072eeaf740760ee3cd599a16ad714006fd8cd60f88ef6e1b71045ef702a24b6e433a46267962ea336c18572f4338e65d713fb88001253000e83257519b9534bae21d39b3716e200008e12d0921c0b086c233f80e8fd38880019a34987896db20576e27e2752a09ecbde1a001856f612fb700aef7,
0x136fc845a40b360017f71701c2cd7d466b34002ae59d6fa0029c9f36fb66eae6d009c13eaede3abf796cd5282cd585c55639a559eb29f30016776859b09c13ecd2cab3c2fc65a6d4dc342cd8005a6367a00155a1b7ecf000abd792afde58d167400559da1b582704f2664d2cd2cab372aeceafe0f6be8612c97126b6cd80019a34f788dd5f41e94f2d207b6740059b0f724d7d0cdb3966c002fe19bbd4072fa8cd66c0071b5a62eb860155a1b7ecd000daa47ed85282cd6ca6adb46fb572aede3abf7957bb7d000df6af5e4abf7957bb7d001b41be879328766dad296fa0017f5a8e2e038598b623ebead807a8cca78cab3f67452dcb9086fa002aced6669659bed5cb87b42aede3abf796cbd9ab367cf8dd282cce2a6959eb3a7cc002f83e67cc0007bdc40395085dc1170c002a43e60542805d5436100771f3e60014fd5fabdb41bef1b5951ec5f8cb4da9b86837d000df6dc0790f61f84dc9354290045db6
]
private def chunks_g0_1 : List Nat := [
0xdfbc9f988cf1a7c446dafd103cbd5983d5b7bc4002ffe480579ff3100014028ad31b3d000aafd102b415983f0ac87b978005ffb70412fde48003927110f21f84daff19ebf445a40e22003888d35fe20b9f8155fbb7388800a49c47888000a0147927240002fc65a6d4dc343938005a6367a00155fa20845896497c900000e059c47920c25ec22d7e0cfdb9c440071617c3657cc450fe25928724000bef6e0825f3c580008a128bd863a3f0febf04b24be220037aefd5fc1ef7100e5f56737e80019a34869a9f5b2be83d6f6b6cac81e03d56615040ac9186874282fd1bab4b7e80001c0b13f6f6001bd43dc935f4336ce6f5000bf8668d21a6bea3300e0589fb7a800dab7116bdc5de21ef7100e5f42cece6f1000bfb8b80e16634ecead95f41e86edb65640f559881eb01412881585fbc40059a0f724d7d0b3b397140071bb36bdeceafe0f7b88072fab39710000b116c34d7f8824dc30d7ed9d0016683c87e,
0xd19ccb9c8590b682030aac10547d25a57d1fa384588de76b09918b91ae993a68001642cc662c58a0b6c5cf3b000b0d638b3e720003106340eab82c732000922a3f11dea83c3006207fbc50801b038aec2d84e411c4400549d19c442ca0fa3c188592ac104b090801b03895125e8fd1c235918b91ae993888001602d05ab1de5e00161d220342cd63862e98aac3db2be220001e03d0b2aef7a80007c0fd57ef1000298538a863b81000402a7f714003d2a787cc00550c238cf09e21c2b88f0b6244045bc0055ab2d78b0260929e5bf68da6b51b58999346fbb3b685397fc650f9f01a7b716aede3abf7957bed55f1c6c65b8ae6ae24d414f001bc42704fb8b4fd656f5b3dc9ee2800debbf4668d35a6be83d0dd5640f5696f5001b56e25c55ef6683c87b0fdb8b7389b5ac6555e99872a52da3dc50017177e8b31a7be2ce80e5f41e83d8dd5640f69008185e05528dc5000bf83dee201cbeace6fd001bc69faca,
0x1d743c880ecd484cc5313a1d9c03808ec9d9c002548b60685a4d53ef48bb380016a2d97f7660000f81fa06ec800397f5d26c65507d1e331b9c3dafe1622da5a75d000d28cc52116cbf83dee7962aaee55c8eba0033066bd6bb1730e6cd6db197bf558057169ea364721f97b237ebbd912e8084701ea348351ac97baa800172371374040622dd2e7640000640d25c4bc3586cac2eba000580b416b1303f26e5ed51c59d498d21e98b54ba99d540006e0de1c388d1846cf5c3006247801c042060b01681fe605461ef312a1eabd678daaceb581055405e220016373a175d680008b11c90bac800a8f5255488b11dd180c81aead81331f55eaa00202c08179d580072fe9a2cd628b91749e5910ceeaa00161323173d34000720e74f6e2e04e5fc4403808dfd51d2a833035d377af52e1fd4faa48f0f6af03049ea422db888001642cd6e49e5de2e45d32a1991899109bea80002704f411d4c002aede3d4800549,
0x7ef87b68005fdd9bb87730002c05aed500e0220becfee20009ad47b8ddb43f766ee21eb73f6c161dce06f77a9952bb82e607a1655a081120bf17b0c7eda00294f722cfdd507936749dde6b9743b7493bb800167dd9772fb09c14030883579ddc000d31b2e79d1904eec0001e03d0b2ad040890ee82cd7b2fc18fdd4002f9b8220c5c8ba57814176f74000188cc3a41c83949b1954d48400e2821782f5d2f73001da41e83f5cddc80076fa9952bb82fe1602d3b8c0d5c6b981e03d32b319d210873c331728b95cfdc400062330e924b195ee2000588b35c2b8c1fae217231932770001db8580b49624d8cad1eede0017f0b11674a4b3f6a5c2b8c1fae21723193276e001d9c3d6e7ed61e43fd4ca95d9a90862331db0583a426c655720d942006e31f6d000be97f0b3ed8002a376807e663b4dc8b954a4b3cb416bdabb58009aa5c8ecd22ed400154aaa103da4002aba435185adc8b954a4b3cd52e476691768,
0x1de41e77b1742ed67f80000f4bbd03e07e189523d90b216d51f7e1721e9eaad105c2f20477a000837bd0b7171ded07c070b7020172d30c6f67bd000548f601986380f01c0003d0b2a91ec06380eb485c831809dec00417ef60f02c8d8548f620206359e2ec18c07ef40009ad47b8ddf7bc07b0fca85eb83e07e1642d862efc2e6030085a22f108408039de0002feeefdebbe77f0c5de45b8b8ef016e04778000a8d5205b0f4bea040d6efe00107f790103486e25def2003be87b0fca85eb83e07e1642d862efc2e45d406011b700da10efa00167ad0179df800777ef5df3be8b7171de02dc08efa003bd83e07e1895205b8102f05ead1efa00107f7b00fdec0001a0388fbbe000ef236170ae419296c6a77b000b8fbcf790000f02cf781742ed67f7a00083d730071883512df79000a91ec0190c701fbc000a95722a65caa5259fbbb5f2e4765ec7770005d0edbd9eee0029edc5edb87fb8f730f21ec3f769,
0xd6bb1730e6cd6db191b240a7b51ee35c58995245b5c9b94bd83db168d22cbc0800c258530c61ac3987bc0135ef17169ea3c7ae4d8cc34aef00008ff2fef1462d877800187f77007010f8767f800004d6e37780f7dec311986943907293632bdfd0801c4a9de0002abb9172a94967ef7e002c9959622c96cf7b00083c9b34a9622c8730e75b216d5d77ff00003bda0f26cd2a588b21cc39fbfaba09e168ee4d817abb3bd800108215a5f7f0000f01e85932ad2a588b2330aad8d0b65d82e57c88256cbec5d8505e7dec007780c4661a513632aadc41210037d6fbc000a422db88aae0780f42c995eab0380cadc0c6fec4108355bde0005b1b676d6588b25c2b885cf55001722e55292cf35cba1dba49c4400711b4d6a36b755c258530c61ac3987bb6d18b6047fbc61f80e1e43d87e46cf5c1faa911caaa03800ef4bfa03862548f642caa30f4f57bf82e80e00106f8016e2e3bda0f80e16e0402e5a618decc07,
0x89c321e3000573e2c28f8c356f1a948b71713f1a108a11b13c592ec173251e3000f2041888380a0d428874fc2533f000349696437c80003b6eea85920368e02831113baf19e300000e0210378f000161f6788f15e2fc61ab214545a5b4968224d2a02d7e0fd8aabf600083c03f87f1aade9201b105d6fc70000a2aeac201b039c3fc6800f11e1fc55f0be2dc6f97870001efc4789f142dc5c6a9d55aadb8a0f079e2fc60fc214d0449a542a8e21c090370e447c4800690d288210e701e30000ce1a124bc58002a2dc5b880068ad19a390df14001a434a9fa600873716e7ce0973710014a7c378716483d8dcb11743398b09b56c768e0533f120004178509cadbc4000f0c2ca5895168ad19a390df0e0018c319173e18000503b6ada8589b368d0da215168e44889000104adbad819036142197850004d7c1f830008f1eb807011d93c20000e41cfc134a1c8395a5f8300039873b4bf04002d35a8dadde33066b,
0x36073a9f930013f02caf3f2295049f4c91a2e6460824960640da11f240000d01c423e440078af186ac75542adb609e578d000775d9bb424e77400210a3c06c0e0b24a9234498b9497230414fc000836908b69f9502c010eb9f73ae5f8d0780f42cf8ff23e484108feb606f7545c5d91386410e000ae7c59a670f42c741db3cd50ab6d82767418d43ca3c0dd0937920001efc478bf0c2c98d8b9174c584db1e178ad8d2f4c286e23c880041e01c0478df1cade9201b105d6fc68000a2ae849a4a03607387f8e0001efc43c6f1a0027e26c81c06c0e71d9f80000c81ae1fc756e4fc001e185931b1722e8673161369ec0cc6278c003a903c07aabc89000bdba9753bc621c4482cadc81c0640d70f21c0010780722420847a4a037d6c8900056f487c6f8a2a3e30670d06504480007bf11e288720f078fd88700001a545b8b486954d88910e81e54dc390e001e27c703c07a165fb78f78c20847f5b037173752ec,
0xf98530c2abc35870ca61ec3f71ae45ca9694a45a9ceed5e480072ff03e0400660cd7ad762e61cd9adb63792484205454430f62c57b7920004d6a3dc6685524d45c995d72bc9000c25d930a407c3186b0e61ec3eab81e03d40de0400135b8cd28720e526c655575c8a3d7285977fa5259d5d05a0b6b64ee2ec9b02f60380080e1e03e07df2b4f6e2f81c0843bc910e0008d91e3d70c023c49f8f0b01695c7950001c839d3db8bcbfc924800e0237f79200151ea4f920c018b9c85955a20847f5b03206d080070109283df941622ce3ff920009b1628b91749eece324f2800155aaea421602c87b16cabd61f390c22cbc96ea036071fd8a164c95049f4ce683158ff9200001c04520e6406c6bb2611e92bc9000c25e1039073a7b8530c5c5c35cbf0e112c3de02e35ebf075a2e456aaeb5b2bb578af75f48703e07e18bc7f920f6ae450f5b03206d08059422438007921622cc5b31af24003c9793f240016e40f,
0x362ed3d8c889be68002b6104adc28aba1269280d81c411e680007b78cf180003c07a81bcb8007962dbccd40b00f19e300091d254593cb001e5de308211ead8270500c28128f8301763413d8b942206d77c4d190f18003c6171a1f54e89d55a2b55b476953fc750fc21550ab6d829fc4a9e51dd19d231e59036fe309e3000f34ad84109bf2f4785948c17233a287970001382806140947c180d02ac844b027b172e17cd00078de5fcb800f27e60280514100680e26cf320000c81b4d9e6000687d53a275568ad57e2bc810a6e2fa8ab348f2e002d35a8dac4e7c9518f2b8d735eb5d8b8db366b6d8d6c08fa5b4ba2e45dc6a8080c17aa39143e48007645401eb03a065440f7ca800a7b717c90780f21fee6f66a625afcb764f2a1e95b06391c2ce6b98ea49e4800635d6b8db5b63896d3471ee3ac79e5800612ec98530c61ac3987ae62fe169314cac95f2a000588b3b98b8f0fdc6b9173000792c25d93c087a,
0xf3be7400549a8fc6fcffa00c5ce427f5af40001502a20b22504eac3e72144592c6652c84677a00008fd2488e12491c1879e5441810305a571e7c000580b2b0c5942e172c9fcf0000e41ce9eefea8f716a4e04e5fe503df9d0b2ab1570600c420902030a3e95447bf8037e4fcf0b1166b0bcd26762a30fca00058b2586d79a4cec8061f9e000b0e9b7390c42c859f3203206d5705849548bcc42e11ec985cf9d000aa5552ab0b01803108240947c18793f3720458ac5f2806d6df9af28000590da64be6c000b917518bcd00016c3413dac51afe4c00764f2be5c39073a7bbf9575c5d05a970272ff075a3426a7ad55d6b6576af15eebebc64aa0c1020190341850285a40ef18003c6f35e6d5b88211e9280d81cf262c45b79c0c32568f8da62b188643c600092a4b793036073ce0619342ee26c62191e4c0020741016bce0000a01455d5840360710479b000f2fcd0500c22d9022b7a3fe641808211e34125496,
0x60839ec79d05c978610cc4b7e7400793f3c1803120440d014180580b42ed562a3efc1ec5ca5dc97924660d047228592f93000a81510580b21ed61c061722f60203041cf63ce82e4bc3086625bf3c0011bd8411fa3f4725b64e353ce800a9351f8df930c081a0285a176b1b9d0b958697466793000a81510580b21ed61c06172b1a020300a283963bd919a97817793001cbfd0793f42a81510590f6b0f9c8b21662504ea38e65e77d171b066f61908c2f3d673ac8a1f4a582631ab6ffcc8007a3f48568d5b4df4a0019f3551e1e90003426946afd18002ac581c2ead001aae7d6acd5bab000136272cf9a50e1f440003006240881bcf8300b02e45d2ac5461ed3da83c979246723919828592fa1000b09628b3f3e001502a20b01644a09d587ce4590b3e640640dc2e17b67190f9d001e4fcef1bf3fe4c000600c4811032ada3e0c02c05a1762f15187b58de4c5ca7bc9792466239142c97c9800540a882c87b,
0x40614829e45cd3b0c87009014f183807d0fd69ad46d62739868c5b023fb1bcbf9e0f4f555085bf29c6e0479d0c6f641710e001df3ca061eade50002a37ac18fca71bf3a1682dbd806681fcf0005a0b4c5d79d001df3ce0190368fbca000cd7b17366c6472974180b9809b18002f75f4bf866f770006530fd47b8dddf5b000a7b717b3792f281fee6e30b9998335eb5d8b987366b6d8cbd97b8b35eab086ce6100184bb2797c298630d61cc3d7317f0b45cd8b71761fb98003c9e60cd7ad762e61cd9adb632f65ee2cc5a4690f4c5bca000c25d93cbe14c3186b0e61ee642d173194a5387ee33a41c8394e777fe222cdd10fc73a32d789dc9b1e4c000b0162bfbc90005fc2cd71994c3f4a4e776ae64003c906e0def1b23e8cf29463996041542ad30bc6001ccbc9f9d0c0189022060601602d4051762f15187beaddf85cbd51b097725e491988e417211eb4ab1928a1e64001502a20b01643dc061722f561404,
0x11eae82d25503281df780056cf2fc70827d4fbe8ee051aec5ee5dceb9fe2bc61517de003b6808d8dbd50783e07e189020294200715df53d8c0036377841a83e908270780f42c8b6a3fe65256ea11e24dfc0515d9e27630001722f24a78900018031204052ae44175bef00003df8ef33de3c483c07a1650251f0522efc0f94126953c8862a43b1b63000497e8c415cfb9d72d8b0b2f0de50000b11662d98d78e001502c07780780f42ca04a3e0a45d8bcf02775e51b2a422db63789000e01c08ed20350ab6d82794f280020d04fb1b630001983413caec8b6323c080041e0fc314fcef0003b279741b484138b6f33db52a819035c3fa9f9c0c347c685240f6c886bc8f164bbfb6800d8d493c776d0001efc4dcff1173ae5f861656718b6c600157ed35e5b51b59e300a273b1b30e610019843e87e5ee2c05af93b9b8c2e66610014c7308b55ef9840016b2fd34b630000f01f3c0e61001db43c07c0fbde1e3000,
0x7a164caf97011d556ceeaeaa00155f6907fb18005c87de0209c5caa5365c5b167e23e643df7b330d287277f4a80680e1759b0a105e6610012d290998b2e003b2521ef61ec5b7117de00029053ab9576cbde3c258530c61ac39879e3518b60fbc0380904cf543d07b41a189eb059f081f5523c6001984387957de029f7800abf69af2da823fb5b3080a05081030c041729860305a179e77308007de1f43f2f7d6dde89ad47b8ddf7308007afe13ca8080c41e83e23a04ea842ca107de0029edc57de01c04826054f183706f0e01c839a0d07c0fc316d1b8dbc6e466178c0030272ff075a26856aaeb5b2bb578af75f730abbdea843a981ccc20033087b57220bade610008352851cf1c188410b2f3316e8f540b00167c5af362c356e5dceb9e777c6e6100169ad46d678cf18006610dc1bc380720e781397912c3fa96e3783ad172353cd0ad55d6b6576af15eebeec60140a015a04ec9e5c30bef0f692929d84,
0xde1c839e04e5e44b0fdc6bd7e0ee45ed7edbd64607b9220f81fa04052aefa981a038959fb000f1d23c1ff64f320215a04ea3c2c991ab51042e64648c00083c0425503206b8e71d56923c2b75491e001fb07b9220f81ff640108128f829eaaae4280514100680e24a127ba95c05981cbb3c4bf60008369082716d19ac27998c1490288d017922e48800f1de65fb03e07fd9004204a3e0a7aa8bb1792442cf815d62e6460b29f973ee75cb636fd800082eb7d540048cf15e30590fc214c9c49b419f80028f4fc0a02c95ac8d1042e64649100083690f8804f2441e03d0b347c683f6b9f73ae5f86164bac5cb1b7ec00107808f0f73ee75cbf0c2cace49117317a9005a178baa48800b4d6a08fed6eabd9f0ff71ee61e43dec6d8c0009ad47b8dd9c3d6e7ed61e43fd4cecde4a90d4a07c66102029ed918dd21951b2b93b38000f01f3c0135b8dcbf30ec60f7d54cc34a32aa9d5608112844baa80041aab813027,
0x6e44b49680029d419e517e6e6490a7000ece2c98b09b56c13828426f3406508f670012c6949592e5ce3b6800633e18410b956d09828767001699bee12dadd93cb939c298630d61cc3d01c3e87eecde4baa61fa8fe4ea654a80e00171ae6165d5000407c3fc743c079ecde4971ae616501c002ab55c1eb8e80026b51ee34070f01e6a654aecde4971ae616501c004070f41f155dc8b952d2948b52cfdaa03800e5f01e038007ed57acc37d0dc1bc38073e3981247bf6001b477f008e38002a3f83a9334153aa80b123c005a66fadf400612c298630d61cc3cfd83807d0fd69b6b766f2523f0ff73ee2fd800135a8f71a47d4ca95dc3b98b4d8c1eb8b03e33081014ba432ab906cedc91e00106ae35cd0341383d0b36715a0815c0bf05cf16001b18cc3a426c6568f6c600083571ae604c09f75797011b180076eede1e85a772e222ce57d1c04e52e460d91a6be44b4ae91e0017df1605220841a539180036306e,
0xac598d2dace09e1445da5c066847b90000b081a0306a17301014a07ee00014f2ac117d9c00604e5e5fb8df67ac55814f0580b281a7c02c0d481cbf000580b042df6700151ea497e114a782c05940d3e00d86a40e5f8002a91162394f2aa0b05f8005a86fa47c9887d0fc5fbb387a7aa09d508590b68fbb720f07c81014c051762f3bf2ce4b830c988000100cdfb2ce5a02e92e0c3edc003b3f970100d51ef67000a79eb008ec8fd90682747d19819aa10b6b405c8ba4c5d9c0017e0780f90682741e021fb4080b6a7d50c662fc0005e0bd4c2fd80020480a0a45d8bc4c65f8002367afe101f03f0f41f048405178a842df7e172b386648d2620029edc57ec0281402b80e1b8378700e41cf7f5c6bd781397f83ad15aabad6caed5e2bdd7d25b57acc48f25a003b2112f2f722f692d49494c4588f4aa0690285a0b6acc968000f6f2fc7799a8160302f67b977c2e75f1b9f7c85c14e68f3fcbf50676840e85931,
0xa108c5d0bb925d740007be6c9428e082164c758b31b19d8b8005a6b50df41f03fc25b58cc614c3186b0e61e262f568c07a0f76c11e3d60b21f48fa0e47b8bb5b01a06a85c98800c5cb445d8bc4c78b8000b917a98d678bbc5c0029edc523e4c43e87ee2fd9bc9135a8f71b1707aa382c859f6c748657aed4ca94b906cedc262003b4f11eba003b7d4ca95dcf630b4c5c0009887a0f89403fa4526b71bb59310004c42c99541c5f83c0791009500d7172620012434a26a5f80051e1642d205d1c0f76c6d99310f18c38bf73c5b8b8988004916d49adc6b2e2dbaef55559c449880025b462d81310140a015a042fc1b837870f2b57acc772809dc05ca9e7ade89308aa9a04b400604e5f3e02ca9e7ade8a6877200169ad437d0798488fed6f2a1f43f4041722eb0a618c348fa0361c0b587902a62ef9ad819a192fc0009886e0de1c11b23cf08022af660cc45f9fb77053c229eaf6704f583b90aa15698498800,
0xb2fcc8002faa4406525883136bde4c8ccdea00290f660f29009adc6ed0fbc001310fa1fbb37927df9844054cd8db557f5952620009ad47a95b18590b45fd4880c81a5c4b646e8b95fbc8c4b2f7d8c00330d19c3f98400135a5259e7e0b4a3c65658e61001356911729f800004136ec9e5faa194c3f51ea554ce642d258bef0004c4041387de1e03c8804a9d9a2d8b4a44bf80d5952620012472f26b719f783e3305f872195a3c2cbbfa545b2bb00d42c1722f46d2fd104bfdf780000283507d21ef609c1b87b16d987752ec8cc35d540815f8fbc00764f2f4845a9310f01e7b3131000ab8ca61fb8cfbc9880025a01c048260548349886e0de1c368dc64794f6e28720e781397f839f957acc48f25a0001f03fde3723b4cfceba1677aa0eeaa0695c8500a28227e0000f7cdb170b84a1472e588216573a2dd1eb9fbd7c5c8a1733f27e000817e6459f690014785951ceba20baaa4b57613c4508d565d74002b7,
0x41cf543dbd6f080f03ea9f47a2535b096e2c85c1aef55a22e45ec995f898c6e0db5044c40001af1fbd568c991722f57e2631b836d417160002ec5e263dea001a0b49355b18004070140afcaf970fa1f94f2a146e22a03800f0901c3e87e53ea851b88a80e0003d07c543984000270588341f76406b0145d8bc4c701c0053db8a4c40380904c0a89ba0e41a6620387a0f9470590b35682044848c0fdd9b8b81a5ec3154113100092c3f8834804d5a11aa693230004070fa1fb8bf66f259844054cd8d01c003ef0f01e440254035c5e038004905f80d0e526a953bfbef00156af113101501c988002621e83e2b4dce204428907de1fbb3792ed92303fdc1166bf17b0c726200246519c3f23000135b8d231356f507dc5a3f8b35ecbf063c8c001dd3888b3e2c00107f755c7c5859ef50000209b3a4ec9e5d068275cdc4459f76919230003ef07dbd43cf66ed9130638cb5fafbc0024026bccbb66f5dea000580b5,
0x2f6003b7f169220fbb2008a3fd778b0000f65ed5a17b000b67cc8b3ee80005d8bced02e7ae81b03809d0725411be05428b6ee7d7400326ee02cbc66c6214441c2773000500a1387ee000256cb0355dac002517f119ac20290a3e0645f5d001e3bccd40b01c5bae83ea3fda05d8bc173daf8b00011fd541624aede0015a32680e2cae5d1cb9c09ee7a4a4a3e2814893f02950a5954703dac0007bf1de66a0580e2dd741f51fed02e4bd882eaa0640dab50a0844bd80080f72ef85cebe373ef978a2f683a8e73c0342c92a51e127e3085790f465ec000272964a84dab50a1e4508a5403224d2597b000d0e7d10a2f6dce7f12a254001080500a2ad44db431f842959093683da4002eb5d8333b40007e7487c283ca3e341758b980f72ef85cebe373ef978d3be781ba75d000023c783e7d74805cf88f0f73ee7407b97c58003186362ca03800b4d6a1bee12dad8530c61ac3987898d18cc36c08fc0700e0241302a,
0xd4aa1620cc1a8c8449a3714b31000135273e89eb06a588353d188f8b131000236478f5c04662f1fd76033f61562e731a5b1769701483341cf60478934c0c9c6a2c40d4a78454d026dda3d21ba9885525ecbd000d21a51baed00030272f5813e016207ac41aab029eeba00303f8401481b170000e41ce9edc5c09cbcbdd5eb3123e48807012920bd800dfdc700549100184889614c3186b0e61ec3f71af5f83ad1dd2a05c8bdb5aabad6caed5e2bdd7db005ec0380904c0a90701a41a0f95df164a9d5449c91c5c2cc5b2ec8b71306417b0002e579768e2c00193328177da06478189ddcf170000f78b9f651cb962cae751eb9fb1bc57a32146e9a44910005ec05028057483b27971722f648a4a4a622c47ab32f60003dab47d6f2fc72811778164888211ead428210422066268c85d5c58d2b8834f2440076dbe17c6f914e68ed28a8f1600101ee5df0b9d7c6e7df2f1452db8f69922000bdf16568aec1f491,
0x2f60240513940dd90cb2ae574651a50e5efe5ec002022f73100382a26e83d2451e1644d4cc17e1cafbe07522b63d57bfab2b676d646597114be45caeb19c5ec004c426a651242ae011d926200026283d2403e331d909c34a1c9dfdf7c0e4a96c6165b3b6a2f2949672eb3626200097a02405028272813b219657420380935694397bfcbd0012f41f99741eae84013655c651a50e6eff2f40017b0f0201592b85740f840f8fa3db9d5d89497a0039797b00e0a89ba0f4904d4cc17e1cafbe91755571dfcbd8002f64d4ca24855c023b217b0004c50783e331d909c2046940a47277f7deae2917552f60009b78f07c659a50e7575dfc9880025a1582b9310dc1bc3817ba312f4038094784b40062eabd663304bd0140a015a06ee5019fb0ab17297c5da6098998bd14d053ca7c35207588b4c660d406684428b217c024d1b8a597a0011ebd60d41ed50ac41a9bfd3f8dc56a29594e6200006aa3bd8a933126829e,
0x32f2f4048280564e502cc4c3f464585b55f4fbd6b59c2f60000d135a442c05acb498800107d21dce7e0038b0b6abea913ef066b586859c04e9149a81a4a0ff041c9932ddfe5e8002f60281413940b2f70fbdd7c0204bd8000344d5a3bf91206a5a14bd00021042f01034956460003f16d5f7c0c00e5ecbd800b636cdf78003f14670f9f80004d694f322cf3f0fc0001082155d97e001e3c1f52116bd997d5220665ec42890480ff00d17b000ace4d8d7e6c09d7859c17ab58bd8002f615c988780f22015d03e07e663b378fa3c2d2989d03ef3549880026202405028272813b219655cae8ca34a1cbdfc988002fc4c41f99741eab95d136328d287377f2620000382a26e83d241353305f872f7f564ae04124b1165f80013141e9201f135331d909c2040525f87277f564ae04124b1164c40078f2620f8ca2ae2620025e8562f61e03c880564ae81f198ecde3e8f6e7a62250e81eb5762055e1f86ba5ec0072f,
0x140a01593940bd9246197c3f464585b55f4fbd6b59c2f60000081a26b84ad4347a71850d4e166842429da4e4ab4f041abd09c52e9edc573c65c8fb44117476622d65bf6d5f799700033ece2fb988001545201174745c8c64cae78004c473c0fccbd2116abe8fc61f7c27e0001353f0ff04277f32d47c660d55d47e00000704c0a89ba458184d5283ef1076d79976ce6cbde5973c988001cf61f7c3466daf64010fbe0639e0004d6d45abe64be97f11f3f081414f5373c02107c0c07cfbe155b51aab7ece027a3e20d2839e00081ba9f64074ff290885a40aa39b0271aebc2ce2d617ae780001a039671422ea1aa7e00017b0ac7e00480a0500ac9cb9ec3f464585b55f4fbd6b59c2f60009ab47352d08482b37f34800c88b97ae789b26b4fe2e5cf00010626d29cbd00093ca5b9eb38beae0b9e000b597539e170e78001f81616d7c92faa44fbd6b40cf1e0f8198c24ca09d2281ae6cacdfe0853f0000bd83f,
0x32c024050280564e7b26d932e1eb73f6c5b4bc5731941962f1ce9a94f02cdd1131000ac8407012f665c004c40fe202a61960f5b9fb6197c3f51ea5196000b981f03ff1f030cbae40af6c6e08b35f865c0008112caced88005642595c0560ae65b0ff715fddb37c02604f198cb00026b6c68f19632c000590b4dcebfa91019034fd6928071bb19813aeb1a69fad88003f04d4bd87aa53b9fb616798832d78998748390729365045d7bfcd8988001324c41cc39ccc2f11782f5d2cc4000e75d20e5352e8859af668c2426200018e32d7839e0004dbc783e32ce9073ada5e22f05eba532c0028ce1f3f00009ad292f62d0b3f6a9f815d538965585ec004b1a3c4d8bd8002621e83e6e72f61e43f880a99d9bc976c3f0024057645cd87ea3d4a2620029083e07e662989d0f1e9a93b45ba8f5296f9f832e241720573d6ace6a08b3f000125c4c0520b0612fb1a7be4fc0001722e973aff17865c0078e2f615cfc009,
0x5f62895d8575a030d020294b9980000bce360220283e41fd58002cee25c48006cfda0bc73066000033ad98965a015d4ff12001023ab7127ec0233180053cf580380812dd91fb2ce811df2d9af1cc00a015ed9cc40020b8b7cc01582bbd880c0cc6425ccc00016876e1728f816262cc0000670d25f96cc0019632e1ea625b30120281402b0f24e5ecbf647cb3b175312d6635ae35f3d3310000d2c0b8b80020246c8e9ebda604c0f81f89080a2ec5e2ce198bec512bb0afdf902029186972d9800988024050280564e7b23f659d022d9e1f3f02df17237120924513e00ad0105cafb4c233262000c5c97d680571983414f89b64b8b8000b919c9864e8a519892451325c5c0000d13568ef602b9a95a02e45d34212098466255144beed980046c8e9e93d704c09c1f06f12169bb200880a2ec5e2ce420331698505f628b78cc4000a89eb60707fe3ccb8000f8a89eb60707fe3ccb000a7b7148f9310fa1fbb3792,
0x2e46475d352dfc8190c703db8000d0e79e6c4109bf1452c9512a00083d5d52101024f312ea165da45cf5d352d048110b703988003248a820bc5371ed2001a3347704437ae8003526ddbff5600114fc5371d6c00068660a3fd57c51a96826db310000520b302e600013105e0bd63d310004c40120281402bec8ae849e625d42c98cf861042e5408bb191982269417086a5bf4c4001816ce31acc40026200705547baa8b2f0d310004c407dd900451f17747859319f0c23faa8c8cc0505c21a96fd310002baa4224e622ea164c67c3755190c505de60282e10d4b7e98800256caf353980000ce80fd541482cc0b310005a6b50df7096d6c298630d61cc3c4c68c5b023f3103e87ed6d9883d6600120281402b47cfda0477ceadb654f85706686498800cc001c1520feac0f81f8bc17ab473000059d98c5d0c34b9d58002d00aea7c4b2f95f833731800cc7df3ab2cee259800403541e0f81fa371210145d8cc,
0x13113f662ee5dcc0e753a154280044ea48320d32eb70e693b9800f19dc5c1b84223dc8000fc214d07b88001142355976b001dbfb481b03949446a08ea61424b0b256f4285bdcbb9d73d42e62d8de308511070844000568988a1619850cc4add750565d62e46476b2854d0ba1a5a147b670d0a00119ac22b2ed20001482c4a3cf0000ba176c7262000f1d3105b8b8b977c2e75f1b9f7ca4548a0000241402b49423d29eb60012280382605483e8f75507e2cbc51a98ab98bc676e214d0449ab80aebae4500019c34194662001dbf3103e07fd93c500835347e8f0b2915cf3c610a68224fb72b80aebae4500004e92a9209336eae1c3d252a9da1c41119140003df8ef33502c04c4b977c2e75f1b9f7c85b8b825402405028057d915d093914539a39a96844a800605b38bd028325104843b48b9d6d2280012a04c0abaaf8a353cd959093682534853432540033103e07fd900451fa3c2c89576e64826e4512a,
0xed3dcc0076e8cb4900c81a0a0823b7000036071047530a127bb7000164331753710001efc7799254024050280569540c81a40a1582ba08a402e45eab3136a045db711656717512a000c9702aea191228d2f6e6e20009500704c0a907d1e07c0fc59456034aec27208254003b98b8b977c2e75f1b9f7c8950b2a3c0212aaea0320686659c6542e7a9d7e136bc02b2b3254001918b9eba6a7ba0c85d5478042f0ec81582bd2156626c9512a00034330250254dc4950006ff414861de76d43093f74001dd05931aee7dcc0051e010957b6940a645c8c3ce2ee80018cf861042e45e92a176341750c8915db87b0f870fdcc0037e7086a6450008be0640d24b4a009c45a78ea6321780565664a80012ad6c443cc8b316de393402604fda488000915dae851101702f05eb1e220000588b316d1318e8c863c2ee850260549fa85000ed209c1627ea140008800704c0a907d1eeaa0fc5950a16f72ee75cf4fd98bb9110,
0xc698fb45eb3c6b8ff46636d1b901e3641ce4967218795ec3486e25d0144e11b07f5ea2dc5da5b26ee446f3a5c86003a964248110c048b75ea8fc41899144907d16430004d6e35c9b952b694967c8534721e4200152741547887a174375200152741547889a174371c0002d45b2f60f21ef388430a4b1c2bac519d02a3409b5ea2eb3900025b97d55e7100010020f39cbe00226139a63e58b5bc6001cbc96aae0801079c9310001142373925a00338e722200029cbfe4058d32fe8bd667cc8755ab2d789e312d0a81549886e0de1c08855eb31c72015c5a7af580380853d581fb2ceac42a855a6121c0030272f91ea79eb51800e022b04d0ac4b0560057f448db8dd47a93d9f8e0000e723c9550a91e0000480adfd428006d1e3801c95000c2465c39073a7b8530c5c5c3581397e1cea587b0fdc6bd7e0eb45c8bdb5aabad6caed5e2bdd7d2204abb70b316de3bb5f73eea9a28511000002415f69eea00013027,
0x8aabb8e8430f41f16dee7f0200104f5c08ab1fc0000b60fbfbe80026b71ae4dcaa5259fbd77d0144e65a0b516de00210434145d3bc0458da1eddd17255c1f0486e75f430926e48c8f9156ff7a0004b73887a0f7c742234a9ae4d8ba2c3165173c00004121142320a039de25a77bf1c1e83d88ae5e4b42146b11ea342f2a7efa001638b418e32d629ba5044d9d1f7b001026d877a0124e65a0b516cafc21e710f62366b9232e89e05e4d8ef400104846414afc0d81c16de3846cb41cc9e45da571072cbbd00054cf4ded46708a1189adc6414a1ee487bb94073c777858e32e5a0e61ce4e7bfc64ece00020041a93a0aa3f75085de342e86ce51280480aecfd67bd78e115c734ce98d2e830180c388d9c8002c716831c65adbb60bf780f7a0002d45b2c7ef00032ff2f0f41f145f75000afe048b6f1c235370092729b45e4b48dd338d3f6700090143bd38860243d93947fe396388416a32e5a46e99c69f39000,
0xf1000163c6d0f631c65a5e58a178612f911623d447870009655f8d21b9bd52d9374ba4e1d2f85000a99e9c6708a119052870360703df8163430862a5ef02003bd24b272d09a38fc6941f2358c719697b4ce98d2e83018260f0200041083136a943046819c3418e77a00010020d49d0482aa3e85d0dd9fc0f7a8940289cf59a625afc20c318c977b380088d350c2784001de963c6d0f631c65ac5f0802bacc465f230a22648c8f91506030ef400104ee205c1792f0c25f31a42175901082fc20004b2affbd26e0120289ca5beb22ec5e4b457c695d81a78dc24921449c902e723e454180c2237810003486e71c1149772400801591f22eee41610945f7a00090143bd38860240507b2728fc4188450d9c98d4b418a6963735834fd9c006721a43712ee72000b1c638cb58a17d062fd0602052202e4be3412f67200047f39767ef5464580b1b6bdf604f818d624d63843ce2229ede97d31a65618c55f19c400044,
0xd31a5ded89bf26003c8793415e700480a425d67d0794088115570904880bbc7af919c35d2ef90001e783079405c83018243f280003d88a11b1b6d98c15f1e80002abeb21095707c1209123582e18fe3d7cf9e0008268b045f280b92287a114921ed8070c084bce000f0e3046925ef2800021846a33d70052abeb21ec4508db669685c2f8f260012c8b7170afbc420a57e3486e25e4ba0d7c800008611831bdb114aafc400026b71ae4dcaa53e04b3f88908114234b41c039873a0a036073c6f8f6341e83db1d51e23c643a551bbd52d1ba1872c3c08001843152f78f0009652e2bfdea34dc8a5e17be340078841202405139f13e34210434140715707a0f9e3d7d0c218a97bc400018e32d2f0c24c00c17cf46f1e00155f1d06e1103d08a11ad289b24c0345d5064d8d2efd92d699d31e34002594b6341fb0bb4b85cd2f175777e240004508c8280d81cf0be1c690dc4bc32e3587c126974042c0c8b91f2424c,
0xf26a3e368451a43710480a4bbe4c0004308dd700480af101ebc388a11be40222ba0da8560b0cad2fa634caf8f260014446b1979157c647c9592fc80005411a43f8c251904431f88000f4c3f88050c18e0f4111a0986370caf0e003b3792821e07c3a8f8da110228b3412025092e35cdb9c3d08d0caaebc080008611bae1395c7d50220b2184a2c3d26f26d317c380050ef4c218460ffd7004a86425d5035781001526a5f670019c7b3f817b5467c8788f2882bc380a273d669896bf2622846bdbd2fa634ca5a170974632fdce2003ce0c2f1e0b92e8c64866126a79300082422f870f4229243db00e1810978700091417787180307c9f87001d657c8c318c977ce00008611bae139557c742207a1149049b4c518832561f940009645b8b84b8afbc420a57fe500480a425d643086a7b6229058334181a6350b951a9746689b5f7e200020908be4c3d08a490f6c03860425e500024505c97a3209319ba6547afb,
0x1149204825e1acc67c280041202405139f41c6f80cb493b338d3f810004d6a3d49ecf53bc0a0aa9e06c0e5292cfe17c7f7a54de344508d461de8002ab95f34ccd1d2a4fe3400045ef5e218d08a11a8c3bd000f103492f43619792323e45581e20002c718e32d62c3b0bc23449af9116a23c4000f0b2d0700e61cfe37c28004568b943c35f1e26d1877a13cc6bbd00008611b3aaa6ce8aaf3991011423046c3655da6422230d3006b4ba0cf020031a68bc6ba331b68d86b9c400643ce21e03cd4cc61d9ea3e2fc5be07c4793f3c82a36a8751e1150480a273e829896b31cd7c9718de8cd77218001a43712efa000010c2375c015e53cf08a11b1b836a15d2fa634caf8f3c0015007f100a323741ef3c001e987f100a1a3741ef280005f8c15fde4c00410f27e2143a8f8da11022a090144e698ae61883206496b4ba34d7d07a9aaa8c3f98de8ca3434c6cf1000021846eb84e571f880f43086226f26d317c4000,
0x124aebce0004561fd172860d482c19a0c08a1a6352e61023221cf8d000340692618da2246543b8dc0b832c12f0800104845ef48313982ef09e223506742a021058424ec32561f7a00022c47a88f1000115a870fe20117230066255058428d3e10000d2ef422636f7a0010461b645c9191fc0800ef40d51843b19792323f801a591608f7a001e83c00d858a17833a15ef400021846eb9e780480a18a329382e34ee34384000ef59c9ed519b6bdf52ca5ad33a634bbdb18422a34842417e700467200010020e82415a1743781f1002405139ce5d67845312d7e10618c64bb9c8007a0e1031c65c37060c1c49f017b1c200022b45af478088350d9ca5a5312d6695ac1a78dc32b8da5a87230c40f84ce4003397a0128b1c65a2f103d43390004129022578811423046a4886c020618d258fd6465afdf100012282ef1fe23c40004049655fc35b61e1405139f03e825a5311bd49cea7810009b8690dcf400201ac36,
0x5c435937f081b6bd7bc8001662dad45abf08a3c8f8455c614a088d35ea1fe1e5b0f42000218465c7e100044316230060af54b9e711f807013c4d4784308de1389800106260512390668e3ce00041bc23c225e19ab1218c69ef40202d8630f4f6c4b20c06291bc200005a0b91ba3f107e100025e8623360f2c4ef40006925e05a0b91b883495c2000040082a3f39000a8f527b3d4cc859080055abc4df5be800c876aed6e71b5fe373954cc61d9ea387f1018bf16f08c0ddebce0090144e7c220a425e7962fa1f4b4c4b598e7706121b88145e22f21800f3cb17d0fa54b42dc5c2fff4a00068261194c1c4588e45fe940022e50c17c3486a41683019fa100030c6325df3c003c00be17ec2bce0008696c3c680008611bae79e0120285c0c519496930ad81a1e10004091716c03f880f3caff0377a001043c0e99e1030861a0ad31a5fbd0090148490af84f1be7022a0c06019e09f08000b8c210655cc3221c890,
0x1c7c20002c25881a7210007b5e53208004b304233f9316e9715f63f51e11022a09012029090690c2a3505833e8d900000430c7d700480a4b707a3708d5831a46663f0018d31f68bc6b8ff46636d1b9017b641c85c4fbcf92f26964602f50fe8dd2e79ce10a3c2205751a2591c8310668671f00008611b8400a273e83bd0440ae16d640637a825905ac119a4d94507a74e58ce4b3f1c4d5f8400074eeadd80fd74e000ac1cb6a7e98003d8cc20cd1c3d60b19210ae47c8bde80007041a0bb8425e19ab1218f7a01016c319388d21e907bd47b00c44b2601721abd321a26fe9dc90e033ad30d73b0e10000b09cb6afe9c007a572437c7019d74e6a9a9fa60006f0e01cb6a7e94007a14b3de5478570b7e940480a4daa344b0bb178bd43fac67a82e74be98d329c3bc8004ddd0c047a0f4a00021846ef20240525bf402efc20cd5ea1fe08853c8b91f2425d1728e609830ef200106a6eef21102c0d21b9e800446b
]
private def chunks_g0_2 : List Nat := [
0x8a824051746be5cba328d6ba7b38980008611904809015debc4f8fef9e1fc38008ffe13d02fe9ae32c91974b09363c480018be3cbac8c9b1e1c002def13de8006402d082943a8f8da11022a090120290979ef41c4e8cae618832064a5dd33a634b8d3416be83d2a34c41fc19f4651a1a63671300030060f130cab1834ac8e260032178f05c6c380f085fbd67898000fe2017ff08000a8dea87a36000021846eb802405139f3c5a28cf13ef2113bd7a05fc32465afc12c27fa30304bf0509b2e40d23412d260823c317c70111ab22d170875aea0d8168000b9bc20c4ef4003c3f9418be1389800f27907bcf135f8bf84b09f17c327a3030c84309304680c6be38088d591688176f926dc21d41b4a68798fe4d22d144cb4000181e8389f13000a2c4508df21de400044c843086278f5e21b6d1215c8a0bb23e485f023449701e27c4c000090141891f2e6e10ebb848dfa302ddc7390760417898002a85899eb50,
0xce42694471cd2fa674c713001900507131359041aa3010024ded640000a1d46c6d127c4d048450bc19d0a80806b0ec60c1041610b818cbe2600005713821467c087f1a7a674c79e86fa5c1846c0d2833898001803057ef9ee10966dabefe260032009ac8202a1b209d321174c6975119000028f8db90022045412024057a0f3dc0789d19f021fc69ae61910e440a8d0d31b320000183818412fde2600020846412024056412d04d6a3dc6ecf532e4dcaa5259fbd79ef0e2817e7a0f0830862c361308cc42afd2d000380968141c4e08781b6630bc21680018ffcf2fc5fa307898004b319c5b8b857d8ff1f80013429117e41001900b41680001f43f672c7dc4fb3792c831b54784408aa1d04809166b99718b4dce1e8452f7d33a634bf6b54f533b3d474241971f00008611bc20b21668256f00a5fdd50220c218a31d4587aef2bf04b641a8f52ea6316c8200389935a8f71aa5dc9a9972a94967f0e82943a8f,
0xce2020580b141eb0c2c2b4f280b51688a118907c3800e98cac4a89e461e50000090148cfc4800c861c68520da339c40420f0b0ad15d86ae27e044508c483e1c0022d86a0b7c7f81000b0d620bee26001f06fe00e1610de710008ad162a111590c0063e46602005743c8000003809e878f8005a6b519d36b673220df721e3eb576b738daff1a5a105640a8f7189ad49ecf5300d81cb9372bbd46d50f4a4b3974e2624d18648c8f9144c43b1ac3744546908482c03808871bd52d2621a65a00009a1499049c23013cd13bfb46205de80028751ed7c2297241202ba328d6ba7b389800c8010316e82c5fa1718686e26283bd09ac820201ac36d33a634ba0c46090449c3514630e1ba2e0639000028751b1b449f7a0100281aa090bc8c21d88a1ac82c21469ef4003d077a4121793720cf3cbf61b8dd4ba34c18a62ef400004f7af3cbf61b830419c6d2d697d31a67bd0004b296f8d8bb57cfc82ff3f060833bd000,
0xf58228590b34600b41744f1989e3218004582284d23d55406c0e08646beb40022b45a0b438aaa55e1abd60b2167d33d589a13c8c3d4800f2824449e8fd1c967d4071554abc3508a86c8c016c38176331627a80008b3d409af5000115a2df020b438aaf0d5c4fd4ae2f280015a2bbc861a838fadf582c859f9411423046a3005a0ba27d9cc860011682de99e50580b55043158a794001eb44508d86c8c016c38198345627ad0008b61af8105ab0f898c75c4b0829fa9b63eb4002c3e262d7c27ac0010d4630caf1e979623061a3ea4000070108cfc380041b903c38a0f521c68ce7101083c2c2aa55e1abd522d05bc4fc08b1e982cbd589a13c8c33880063eca062f34f560004508c483ea80022b4594604889313422bd47a901083c2c23d05caa843232dabce55aa3506283031fa90008cc0382d437b542c2c31674805cf4c651ea4007a80108f41743b1782f5847a80008ce1c82d17b0efd4000c87e1c38d19,
0x133c4508dd73ea797ac3a440c0590b3cb596c3932b19835590ccf0008e1893d40c7e8bd7278ad18ed5f74a16fdc3b6e5b00030862b21cb40031a65ad678d72deb5c6f9735be3acbb8ef2f505c760005e0cc643eb8007a90e7bf92683003206bd479ef1eb0d300cbf520011c23953f46031bf6067ea3d4f9e035467acf13188c9fd480054c163d772f587488590b3f601c84a09d46f4611c7a2f63ebe8cfa3e362dd908c2f486acacccf1f0dfa678002be581c3fb10008fd257af2724d7d1fb0001dc3d195f2c0e1fd7800f5c1c84a2377b08e019fa9ef80b90bfae0008fd2501b039ea3cf7a90e695690030194983d7000586b13898d91b6c6fd68007b1463d4030debe792ffa90001c03b077f13e1d04a0dc69a2f1ae8c41e1102c643ab55701302745b8df1ce711413e118829f502c05ac0d4f2b8c5d8b34f190c002594b69705dfa8000acd5a08ace200338e43141ea3d4e8f12224f477ad0e2aa95786a,
0x8f54fd1811fe89fb568ccd8ef3386a4259973280018e32593e6600096fd40194501b645c9d1a19940023754d23f2e00099f9704508dd7223f32f2f5862c859e5a64d9a039efef075a333063c770245d2be99e0011c3d4a3018c5d7a2ad0afb1de6800199439efef075a333063f5b8ef338c4cb599400259cc999c0020c7ce06836be9ccc0011c3d4a3018fd1568f5b8ef320c4cb59940025b57c2ef3200054c1632e72f5862c859e5e0e41cf7f24aa41ec10606381c06c5cb26142feb2e00046ec4b2f09413a8e3d165acc8583d18f82854645bfa4356dfb2f0006ff318d5e640008ffd801b038882170631722f722e64cbc30993647cca286d67a2a475a05bb16c9399b26667c9b9a28365e000c7fd80bb85c2e6268a164d9780065e0e41cf7f24aa4006f2efa8cb832b2e00046f461fb65ccba85c1725ef1e96c6665e00006c0e78ff519740065b42b46431f13cb80000d81cf51e79610534c00c10665b,
0xa320b83525ee27e3d2d8ccc860032de5d99e0002084308d90e67fb2412835ebd210e21c839aab7c3e1d078440b0abc3522dd72233c1d68c768b40022d04c0b7ca0b6f59d33d9b1f12a2791822d000316d67b30010d7c0f94104b0c6c22ee40b0829a0c063e5000009015ea7d90720e7e27d90005414604508c11a8b151028056112ad55c53e23e7c232f56fda1b8b917436182a6193a1b4662c40d48711401af64000580b416be1059faecb49e3d58004568b4397a90001b837aabe3a1103dccf412835ebd210e41cdf0858f075a15786af53ae71dccf001ea413027495ea40066816deb0597a949401f757a900006c0e3fb104c986bd20011d33d5fa90019700382dccbe3d61f13f5a20a418dc49606c64c5ccd00012ce651a43712f4831719940025963f1380d8bb4b99940024a03797525fad1059700000901533c15d5ab2d57233584abd6627c72fcb9ae7328720e742b5b2a80da9580c81af5032e92ccf,
0x9a07ac007b9f740c019f0cf51a535bf9ed2baeb4b6bb4c497c647bb88c2858efa0a46b14298d0583ef5b7cf93d66968434d3747ac001da3b8eefde800584b118d7bc0a6340d2b8858269fde00095f2c4a8fbc001a1f54e89d55a2b55cf9f76001062280c1ee8000560b4b185c8baf3c96d2efa8066844170cea4a29466242136c97dc800540a882c07b1282751b82bf708e1ea053c87ed4002c2587e786cfa8066b1035228c8600321845f68fd898858f6a0a015d5ab2c8deae07b422aaaaf5989f0297db4d0f711fc5bac40d4873c8819f5098063931001edd2d8c4cb5ee0000d4f5dedc00139f46387d21ab671ed80065bf65ed40072fe73ed0003f699fec8002154381832d800546f589887bf44fd950e5bab565aae29eabd6626813100133e8c8b7cb68550e060cb60002b05a552285630b9f3c975900cecb6003c8ccf422064187a84c1e7a67800540a88220580f68dc15e43e5fce7218007ed33d0ba1c,
0x34e00098840a93a0b52d47f688ff8de85d51ed4f585834e0a015d5ab2c8deae07b422f57862a1abd6627c1badb7a535be95d7431c64a5f184b0721fa2f6c2977ffb956a4c40025b4b80cc6a6ff6403613f8dca40297db7b89a1b6c002c40d4898dd0c7193a535ba5fd2baeb21fa2dffee560b25c5c6e800696d77343ddb1d1a0c5b218004b697221833d0fa277fb201b0341302c1f73a2bd19ba704e18aa1ba001ee9b7830542f578664305c8dfdf694d6fe7b4aeba4bfef0610c434e1836d9a7000b05ea09934e9bd3ffa06522955afb9d2daefdd9a70000cfd1523ad1a5b5dfbd9f269cd2b8834e001612c30a6325ea09964be837cfa2d2daefde7bbf780012ca5b4b910c19e87d13bfd9062ef409745cac50a69fc6a2c4583ee7457a3374e18aa382f7c0009cfa31bc694d3b93f720012f2604c60cfcf0cedfec83218001282768c2387a817bdc6436de00151bd60f7e8950bd5ad07aead596ab8a7aaf598,
0xc08300ca4b105eb7c7c4cccb9700020da439a32e00041683d0801b0bc92c412acb300032e209414a968d01b496180417b59a1e3fd6edb0101abd959600156acb55eb313426800054e1abd68c218a98d6047e17ded40078ff3cb0c648cb4c6c6c5f6db00123f6d808f64161552af0f79703565c0008428f01bcbab0fd40c9f640036d858554abc3d86acb9b6c002aec86967c7f9e58632465ac20a72050601917c98f6d8007ed90c30062a3fbd40c81b42390c0020c47e06531ef5f502dd30c8119190c0000901542aa3d493d7ed3c8ccf41546815be254c183cf65d586830180cb4c133c0048f99fec92c8c5196b0e67800ab565aae55eb3123e478000881178e9eb0008ade9d180dc1bc38692d668db49eb5012028988420a415551bd60f6a8822a9ec1c6e9fb09b58358ab055eab469ea4d474180c019fa818430f8625f1a0c9498800e5fe39639ba000fd960e0dc1782506030067ea061ac60ac85530791,
0x41a0982c65c58632465f94505e040032f682d3074e680004dc9c33569637b3280004de072e000dabce72180041e841ef51ea704380dccf45c2095605e416a9ead55eac1589600b41930d6cc00008811507ccf0001bc384cf085658d3d49a8e4aa851a7000ab8d3a40f07e46cc00701190f97f783741ed63c4c49406d2588255819c58c81a40320d3800b3156aae2a79a166000643414a968d01b0b892d5388255819e6809bb30022900c819520531c9618190c0005291ed8c0420c03292fd464310496956056a40320652dbe4790c0000901542bc89a7e5fde0dd07b58e9280d8b1902c54645200cf179560821b5188d380034e82952d1a0360ac2e643f3c8301825a4be980652621a269c000520abbfa47aa76c683307030033ea3cf1a74b497d300ca1a2988d38000801155759600133d20547f07524f5fb4f2365803e5c4154690481b54a92c41060f6b342cc78f0d5eb66780091f6602c2aa55e1ec3565c,
0xceb17dc8004890e44f0dc578b143386a445f040002af66b0c63f20062831610530bc827df80041e843da82d06a83a1c8c619032a0651e489efd17082146c19838bb13df009b95c5781810594d710e04612c20ce709117b50019a1b6199692d2c7f7c00000a818a0b84817bdf800f280a9177b5105ed4007b6cb9e47de22e105e079cf781602d1352821973113ce5c0010d7c0fbe04d56aae7b9184b03d90c78fd20033aaf9a01ab32a22f0200161fb9f65ee40078f58631c65fb24bc98d8e0d1f7c0000c81b423ef0003daa3390c2c435d16abdf068c0d599747713d21970610c541ba44302a8134b005f66858270dc0b8820f9700020f421edbc881b45c20bdaf39ef02c05a40c50432e62279f6c0021af94f6a09bdc8c418a98e064c4f6a00161c0b19731131fb9000f6a8ce4386bed41abe00cf0e42d0c6194b1bdb000f280aaad55cf64b0c612c0f6a0005f0bf4c7ec80020bf66179618c7585e5000209,
0xab4318640ca45d57041244a3d57851b0713caf032ac158c19eb15605670d80020bc821482e2b0f6c0021b0260555691755cf0220bdaa6318a32865b085809cc68436001312060c81b4c23da800f64b1c600c14c7e040020b6c7e3c2e05e7b5a5f5f698d4bafd586a813590518436cca30eb42c5d35b004f69cd8234b4eec2d59aab54b191909da1b000cb8902a3f91f788baa4882f6de079cf788982d065a82cb80032e549a8f90e1afb5f720b506a0ef7c8b8417c118431062fc2ab5571600c760ff0fe27c5332cbdb665c000d05a4b4b1fdf140014d2b8e07e200026f995227c013df0c0025a4df0d84d0b7f804dcae38171041fe100058702e8e0c7196b09830bb60eb104f7c026e571c3388379f040002a062107df0c218896a1b0961349be1b8c618eb00300b7578c277ffbe000b0c63ac286e178338a0b63ef8007bf45c20bdf026ab4836ae7b918431062c3b58031fd928288e28fe0e659a0c106e2b3,
0x48fef37ac5a172984d3800a3197019fa8d1d99961e8cd1682bdc02e114f572e80041c8441765c001192cc66658e3492f55ae07572cc0004b7ea0148d04bd6600000a7ed0d923f91f789837a8b94c30d80002806083908a0cc8a0ba92e474bd92f24fb8471eb7d15680c28a02d43686c000d3fb47ed0d80de5df50b0f3343600091c1820c41c0bb22e97d7c97b23e98d7f92f4d6c0c93ee161e66d39b061b69dd55b0b5643600096f3385f0c233068212d4aae75407bd52c6a1b000544a8c2f0600f6ab28f8cc1a1a97546a96348b8000403d669c001310e21c8399a7f5201c04ccfcb81090820f86d51ea4f91f788b841598147edaad55c04ded7bc7b9f7c314650cb4d02f195131000a09428c8192369957be0009913c8b7989ee400435f03ed5318c519432d603084fc343da800416d8c2e2a5f6c00120436dabc17bc02605ab1d058520b82c459d1a4ecac04d0c8460c644f4360010d61b02d06b0e7db02a,
0xa93e0eb463b415f0fda1ba0841ec452ae54e1702f2bc11eab0d3800f51e07e1a09f9010a408c4191f25560824aec6446fc300019fc0c8119120fe4800a7151be40824ae4382308df0294013f8f8fff20007c6114237e3ac319799be400018996be3800552aa833fc600002815f81f3df0d63fa063a3213125d1a7f0c000c9197ec93003063623fa37c30014624ba49f23ef3e0fb43741083daa3f84001fb6f54c298e8f8b9f6a22c47a5f7b0a7c180607aff04000080148f24b800089659170000e623849518f6a69c21596544a8deb0080f66e9fb49745de47de26334e00123a2e4740bbe0a2e0008463d03392e971310c892e00131c64a4a0a432a5ea3e343e0800051e8ab422e45c0005bcc4f6a001238304181702f645d3db0d5c51fc8fa7f62a2e4ba2e593ac5f403521b1af3654c6839e43d4ed117000703418dc1e3a0f0d80064bd41b1d17649d55a87656a2d97ab11700034fed21b23c010fdb2ed98,
0x8092f525ad011432e4bf7484bc7f9e4c1a94186a863083322e97d7d91f4c6bfd35b0324ea9d55a7360e9dd85ab1b80003108f32ec64b31c31302630668446725e05862000188cb997418246310002929884c7ea386028db6620003703118ed0502b4bdeeb332c3f1e6200025b1763306831a6582651c3d40c1a5f5f7a24255a34c6bfd35a97606a8d39aa760eaad3bb0b567ba000169b7fa24a40a0187bac76002b463b6de0003d88a6e0a8decfb8056b0d2f7aaccc0cdea7a2ad1af9b785ad7fb0360ec2310620002a05441ec453d9f700ad61fad4bd998357aa066f53d1568d7dafd1405ad81b07611886e00012df48cc81845d8cc41c84bdeb70310601db98800069c0380947892039d47f23ef2a4a54f06236b41bac77e0504fc308547be408b54e182416f54b23506431934e001567c94b2973dafc8000aabc0fc60ce20a3fa5004de3fe12bf1adf0c0025e4c7c8c67ac5f84000d3fc292351fc8fbc,
0x58f653e480092fc6d94b2c16e2ed36a77191f20000070128f0460917b08e81302d4588d445831465f0c0004408af5d510740ebe27dd0000ec1dfc4f8799e69cf26dbf00109eb091dc62691655aab8a7fc0000c86dc3c00bc17ac23c00006150ec168ba60ef544508f45956aae29ff00003c8fbc46bb6c004381762f185370000218442a43c80004388954869c0006e0de1c1171a70e54624b9e431001c04a3c310001fb188a8fe47de549f51bd7c0a611723224084263623d5207b54262000370c7662046893b30109ec2447ac0cfd468ed19a2d0502705de07c325e1846200008b11fd66ad29fab98ec0008d126a86cc00011c248c4370001ed0dd0420f6a8cf2000310109512a37ac1ecf26e26e00b905211d17a3347033f5062000464a4a1563d0274bde806825bf01999b8000f455a1b7a0a056dc0172430608302f2b83c999bcf3271883213e1e400096d5ffbaf40ca46a43635e6ca989e476941cf51e4,
0x84fda1df9148d9701865d00001dfb3078762e98565d0842651655aab8a7b2e80012424ecc0427b0f5819a341328b14fd5aab9ee8007baf86dc3c4f87f928f046091474a842121005d0efbc4646e00003a88ef6b25db87b43741084522cab55714f370000dc11e3d601210918bf68760c32e37000001d18bf66e0c1e1d8b94c597414842458a8c4db7000023449093b3010952789f0ff251d21004e0b91608bf6a26d05e450a591f24e4b4bdde3c72bf64becfe18000eff2848893f13e1fe4bd6085eeb9ce43f222d22efba001eebe1fba000a904d22c53f56aae7ca0002e05e0bd63df240043b05af544522c60a0aaad55c53e23d83fb5186973e18004670e05e43b06a82908bd9135acd166b5ab5adeae7a80628c54f8a0f74003c07ba0e41cfc4f8799fe00000760efe27c3ccff0000038d18f01ee8d39e4db7f0fe487492fc6fe4778b4ac285d3071162391623405369400370ef1f203a88c123e27c3ed5,
0x569f282c20941419f2e8359fd56aae02c4c7bd45d30858bc0c6e2821b73f80025ef8406e7f03141818361abcd8a26b63bf7ccb5a3dfabf19a349610b9d94c23e5882553a975426ef99aab54cfe0009805c8ba186339840cc4dcaf984d1c0d420b9fabcccbf184d568d05a9742ea8d0faa744eaad15aafe6b44388e9cadcfe312605dbcfe001a91a2b8420bf34000fa204d25bf105d48003516a3d59a9351800d97b33566cdf9800107a100cf9741af94ab40b2ae263dea2e9842c5e06371410dbf9400105a5ef29f080d860c8b92f4f6c3c8fa7f62ea0d8f92750ecaf9420be5b08172b09628cdf280005df4c584c245cfcb000aa7c5fc34dda9732d68d45aa365ea9d55ab3e5000462fdc18fc300082f2085c579ee800439cba2e5628dc50407017244cba0021c8b95843518308212c8bd1a02ccba0028c3700e81da4bfc3f759744763bf230e45ec3b6e0003da1ba0842511655a53d573e1800cba8f1eb009,
0x84843e77d1f553f80065c9fc23c48b07f6a2e52343906a0c50568bd19a392e4fe0013fbd555afa28290855cce21627f0000580d61c8b946820983fd100023449d7ef75de13226af9ff4000259d1df3e0668c085a2d04a0af9dee8628cb587ee8000c419032591fcf000ad3dd067f740000e02e06a913e7000d9a09c1655aa39573c0fbe184b0063ac51b90e5824d0271eebdd0009492cc6f7ba00097ad60c3585b34007c9afdde366042421b37c8f0505d5f800282168b1eca7bc50a2ef91c990b8b0366800e7390c5a791505b30004fe08483d086ccf7409c1657e104913c8fb54c75f800035d980b2ad55c4c7bd45d308f6b6c433ac558c1946e49950436f660004169782e05ed86af362fc203626b63ecacbb995fbfc3062209307ca173b300022fad1b2f667ccd55b372e882f942e5302c558c33469fcb2b05559899a7099740038270c6e3e5800610c245dfca000ab7c5ea5d51aa5370c2186c632e800,
0xf1c23046a54262003e4a828c82345a2c7f1d5f8001c4afc95046091f747100008d127eeabf000f930ece21c4001e452408c123f39052100841615a4dd000234499c4f9c82908042568160e200038810907a109ba97b25a0bc8bb0c2e05ec8fb17e17bcd8f92517ecacbb995fbfc3062209307ca172710002b4388829080583880026ea5e38883f2586741791723e49f288bce20000b0824339c43880001382c4c6943da8829ba0012f517f85b340dabf48a334690d35842e55f7850d50e7e5082553a0b42fc3d0fa2732e8af14549a59c4a627d0ea4dd388003e84feef15f93226ad1da30590b4d16829638b11909a01382e632229184fe001f27660424215f84508ca3c2d163fd1f23c141757e0008c01655aab9c8d607d10015fbe708f5042c85a2c7163e1abf0009fc9674768cd1682be8c3b18a32865ac76103058c88a460c10138d04d13f80002e06bf384508c87232206042f8f02fe8800f930efc8cfe,
0x4b38480380892351ea4f2cc299742184655caac3decdf0be340d40e4aa2fb5b25a18498857ad8922003d92d9185e3ead2d7ab9e340001903692a0758417e95847e66f0a00104d210b02be906cd0018480480aa1551ea4f2c8198502165d08caac3decd0349575b25a184b60570af4c3848006cdf64b6462f8f05717446a4ad9a0000c81b8cd6112b6b6499b3400791f79ec96e0c018298f2e80063a2b857b1ec280012461208210c2320941f036d28ae15e8342c2ab0f6c7b0a01c4d60b46925aab55715408a49584800254c2806c13f8ff64b670a0004d7610130d24b585000791f798482140c1582b464adc63c30060a63c24002d2a6a15c2bd8f7b25b2b7062a63181848000c4192b66d2800557f1abf0001522a855b1e9fc002d5dadb5fe3439073f13e1ce222d4d42b056b086e0000570af6108b4000aa156c20e2000c25850c400045a4c747eb9311e02d2b700e41cfc4f879fd374e2778afc9a85a2c7,
0x340711e89a45956aae52211fed55404909ab2025aadc240028cf0005a2ddef84b098b23e10001602d05aed50394791eae31348b2ad316ab8309544190b1ee80078d587ce4592828ba2355504909ab185d0ce580b2031f940002d05aa82f1a0004616f55412426aa91168b16355aab8b04618ce832163aa0b05862c978f85001de30978df2810a8f0b458e2c7c2d47a920711e89a45956aae2a7c240039ce43034072a3a3da922691655aab8aa02484df3e2e96404bdb88a415794000a08590b458e2c7c688da4a1202604d55fe3400786922283c68004dcf7823848190c785dac8f0a00046091923b37e761203410bbe09aa442c05a23b05a8e6ad55c7ef0a4260b35661258c8b958d848006d558f65366800516ad321fce03412426876477e7fe482d1748a425ac8c24001410b458f48b9cd94032a145df23932b002e4910005a098da76e01b83787045d81248d181542ae4ba6100e0251e1680001c839cfe,
0x853e50006120ea1dc47092e5e8bbe188a45956aae2c0f85e50218465862ca908ce6362e193e12000024147c2463f08001baf75f0c002c7e73de0dd0421142c51644aab551eae54954fe5000612f281d397a2ef848f003fc308210c237ba1142351655aab8f867c2a809a071fe612000b1f9cf783741084a0b145912aad547ab952553fc3000027e1043f742511602bab55727c7c20008afda1ba0842511602bab55723d76bf84003c4f87f928f046091f1dee91d79408011022f85a422d513fce8522cbe7abf6462e42bac5f280002084308caafdd00058fde3668b0a4351e4882d05d5240d31af0afdc3059c583e5000076f13e1fe4e1208011022e40f0a89c0d01cf7410fca23d1348b2ad55c54f8480008c122aabbe0491348b16355aab8b04672f1ea82c059794f28003760b2169e511e89a45956aae2a7f7400046091476c8c168b958c12a2f8bb591e500004c09aabfc2800c2410421846f0be53e17ba,
0xab5571600d3fa88f444089564c906447a4f20abeb00003609d3f7d40009b9398c8fa22291655a04c09eae76b8f5f440032310c281920ba17634d6005c5e4126497d10002c05a6d5a3d51c21549f2822846a2cab5573e881a0388f4447d41782f465fd5a40b8859abf6de9e09c4c826fe50000490b0b77cf84b174afbea800fa8acc47b27ccc2e45d2790548a64e04bfa80002484df3e2e96404bdb80a914fd4001e345e0cbfa20640d829055c5559849f3e2e914a780962cd627d10008d53c886174acfcf849fa2003ca08610e23fe9f8d0388f44d22cfa3e50000bc17a32fe90b357e1615a84b5cff4c002e26481245d2c2fa400190b271722eb6e02a6482cece7d100023048ecda8f527b3d4da9ff41638b3a4406a488bd647f40000b4f2810be109a579df02605c5bf58ab021fab557be800045956aae2b3092b905d6dc0360a5127c20002d145ab40921dbcff871722e863edc03206d1f0886482cd5f858,
0x5c956aae0c35bff6c002bf5bc2dbed00012c2695cfab0002d05ac28f28003ca04108611bec7ab5862c859d1efb551fb3d4da9fc591609a47a06c0e74c65621843a35e2c002ad7d9ab8b00610ccfb73e01522309412d6e8585cbc5b8b0000360711184b93221843a35fb60010c7d1fb28b04508b1348f55a02e10cc985cf4c56a12d797da00009813d5aab93e3ec8001602d05aed55c62cfd58961348f40d81cf1a32d930ba4f3eac0022b458b9aa3044fb28f6ad089ab9ebb2d2def561601302a4f2acc5d08f44612d738bd64feac0001b03809c580b416be345e0bd19688e1404b5bc1624c7d900023048ab4092137e8fd05874880c81a45412c31ac0932333ec00042686c2c7d10002c05af540b0b78638cb58df4000778fa1e5163f390842c459d1efa3f5d1655aab8b0069fd6fa9dae3d0260549fbca00012c2691e81b038adc257d7ab5571607d41a7f5c0036343c1790fac009834d5e52310df5c0022c,
0x2cbe7abf64615c5cac5bcc0024884108611bec491001de366d47a93d9fedd4da9f79963d2216606a488bd647244007de085f0af3fdf85379059fe0bcc002ad5e2ab8b7ef25e6bc8003f002def8223042df64a34ff00006c7e345e0cb5ba1302e21ffc00000e027f1a2f065b635ba1302e21ffbe0015a049f3e2e863edc03206dfe88864a2cd5f858853f78000b216948563d22032069918bd8c82255e060e46b03ed8000ede27c3f1608011022e40a8fd9ea6d4ff29f6c21f5416df7a8f0b2fb81302685b5c42e464642176b778b000118247eef4d164b905c8ce654b7eae55a64426bbe74cfbc0002484adbe0640dab5111197ee800fb747bee04c09a16c597da190b9c5d8bcfba8f44d22cab55710eae01a00981527efb60000d81c43c129428d0f568b17055aab9f74002270388f44489a45956aae2b2fb800046091fb7bb0597cf647f682b85b1722f5637db00006c0e22709816fed21ef9e12bd5a2c,
0xfc31eb042c01a6c94430996462e45eab30ceb1bf1800fc48ebf07e1a48225948bc1969e3f0000167f83f0000114235163291782f465d5aa4157026f6b085f57f1000475f80217e1c10b7c69b2510c2204ca3e032acc24ae418e9e7f000003609d16234133f84007e010c21d94fd217bf80002b4092b085c8bafa42236e019036ff7f00004ddc278db29d1c2244ee8c475a2d0904b0c0b05640ba58c1272d8d304f493ef8001602c563fde0002c85a2c7e7210858fdbfbc2191a01b8f5821600d364bdafed8004574880ca341328b2ad55c58034d3cab309bf3fb5fde0009bb84f1b191a393be8c177a2d0904b591f6c000470901baa4e82a8fc6f42e875902e93770c58c1242f52019116c0123365221dfc831566fe84cfc2001e1d1e08c1228ea4884008811720521a8e2d45b767a9b53fe1043fbbd34592e4172339952dfab956831ab6111df3a649100179a1481b03809d1385b57e878252c5172c8fd9fc2,
0xe19f48000881328b11e82bfc80005a23c012ca60a7e208421f84ab4092162080c758df4800047091526a3f1b5902e85df0c0609b53bac6092321fc893653f08004910e88f24b807f8410022045a422d45b7e4087f96a3f67a9b53fe908a11a8b2ad55c57413026d2017216feeadf5c812b3021e922000590c85bb9085dfdd0008ebe90b2fc36716f863ab8adaad099459f48007dd10cadbe904a172b0be9000e9bf77ee800e37d23ae05758c2e8672c159018ff2800bcdf800dfe14742755d04d0b74805cac509487bf2000a482255d04c0b6877f0000e12ae84388913b25af35e6001f082084308d4845aac3fb7f83f188a11a8b2ad55c9f006c0e23410cff026e71f840011d7d9fc28b27c063132adbf1800e8bd7359fd9459ad44a099d6e9b4662c00c6adbf000016e2e2e5dc9b8dc256404a0c6b00672c6fb6003bc7dea43f0bedfdffc0b1f9c842167f8c4508d45956aae32917b48026f6bf840011d521,
0x1f93f44270934805efe9a442191a32503634d6060884e0000c81a4694944cc7a0568b3f480084e21847ab8f3613172c27000c8e910190340c05ea341328b015c278f509c000b9174c8d92886fd000043b23a44064558b917a8d04ca2c05756aae47a566125637e4001c6fa47d3f902651655aab8acbf100010e22691030e42b23a57d30002d3f17e66dff4ff22e6fd0ca45e8cba401255f8b35c9f9e2a45400021c44c96167153f3ae4092179fc81946826559fe80002e863abefce0002504b43ab905cfe18a915000136273317f30000842d6d5da8fc81da900bd56824d94fe40001242c79f17431d5f8b3a38afbf084b43bf9000709e36ca443889fa7f902484a590fe786030fa60015bac61162e9162c8051c87f2000084ad02485882031fcffd3001f911a7d203206d1e889fa6b1f9c8424521329108fc10b0069b2c17aae024d20fa40005a329a3df88217d3fa60038dfc810e237e92c716748818325,
0x942e7f0a3e5880c05da81fd60038df48fd0ad84ca2c5900a3867ea00012831ac158c33bf4000165473f27e1fd021843ab657412826d20172b0bf2000e9bf3c25278176b13f4000e12ae843f4df9e1282bac416f043f2000797d504edcb575726e3709fa4003f17d216d79bf002b4582651a01bbcc0024a8b2fa5f480008a11a8b15d02b09816d0efe20008ce47521fd1f4ae35c9fc421ae5899647f3c5ea2f0571e96f05758df480023464b51bcdfe803206c5bd47a931e9418bd190b182badefc400384f1b58d2742505710ff3d640b75bdf48000b01682d5737c200109c2084308df085afd34582284cab609618fe92c01a1c841842c84e003e12c3fa62c91608a133f43e97c20000aead55c9f1f4c0023456c06c31cf8fa40038df48653f4fe8000169152900bd65221c4eab4f840002484dfa115000778fbdf0be945458fce4210b3fc5fa7f47e484eb9024d2017aca6138001148b015d5aab91ebb5fe9,
0x179821846a422d45b2c3165f6ff0bfce2c2291655aab8b03dbd1f097988442bdbcc0011d7d9e2dc580004c09b47c5d8bc1988a019ac064e18c5cc2ffc2000174f8b3818d5b086110c9a9101a1729c38b000463de3ef521bccb1f9c842167c584522cab40a6ae2c01a7dae3d27e04f7980023abce1323d51f05c2f232716000ae02484a0bcb0069b2510cb229103317b0bef3800168ca45e0bd197c6e8f84c0c1246f25e6000ac95c2df09379ef22200320693c8d392c2211ade400010beaae21669e00d81c4f22e91ab261112440004108e122a4d47ef1f7b8dac86522ed3727719122400716922024057890e909c2004408bf0af3043fa42dbf088a11a8b2ad55c0500ad5d04da402e7172811772245964284e003f27eaa3d71ae4dcbfd6ae826beba402e7f0ae4094ad84ca2c05156aae2dfc0bf8400087113fb1727eb092c9845beb459f86ad55c5bf673f580017233a308336442651a7ec000c8e8e74d,
0x608c44cc890002f05ea830340c1197a9001c6d938b919c9c38b000bceb0c593291782f78da830608c80d5e70002c05a521a6d6ad94da82de2f05e8cbe37ea75cde4e2d79c00778fbd79963f390842cef384c09bc263d2280608c80e5e6000ae15d04909579c2f3f558034d640bde370b80d5e70002d1948bc17a32f8dde4e2d79be4278167f542151efccdbd5c04a0bcaf96f8d3bcc001717d5faa0000d81c0568b04ca35f9000118d1f0500c2f35e6000ae96f36f26a4e6629ab73bc5800060e8e8815c042fab7980004108e122a4d47ef1c6fe4086590ca45a70c06148a4880047801e44de692210c2352116a2d9618b2fb7c59fe04c09a8a019a351102651655aab8b00673269120038b08af5d96936a78039c5800778fbd48648ac7e7210859de7e131e80e4641782f6f2491000ae2f385eed779c000b4653f7c5e0bd19779248c9100013026c2bbc800248de40bcae248800923792f2000093f555c7d5,
0x8801db1ce37f0e9ab1a8b21698d06426858fce421612098137c2c9b5ce368433241148b01302743b84800491c24c67ebfd6c240003a075118247c4f87cbfde021846fb1c58002644d5f3f2f800082122a4d47ef1f7a44f160eec44590b4cbe10a48b0f912003097890ecc44590b4e7210a48b0fe2c001324400ede1d356d5e0b90c210b258e32248ecd126c65fa82e10c8f44d22cab5571600d36498480008aed68b2ae55a9220003a075118247c4f87d9b2240053fc25737444270ea1dc4709292f2242004408aae82604df8416e48809e9151fb3d4da9fc5821f54bcd79ef20bb1a0b7eae55a0c70bc0ca7b84e0010efda036073e451f1768d4442b70950bef38c8e2c00109a3ca4201ee35c9b9724421de6bcf0ac682dfab956831a1e0329ee488001722f593de70002c9710b9fbb7980021d0360710f04a46aadc4449100122404c91bcc10c235e716ab0c597d345822bedf16f52c9c672c00c6ad843522,
0x57f4806465a000aea48887621244000400ec8af20787f31f551384c0b7e150f04a58a33bd5b0e1268d44361200099220076d1da33207874d5a2c590c84d13082604df0b2606d6121148b01302743b30800324cbe21b0900044ff7248fd5162c66610000e81d446091882c4320789f0e2cc0c81a62689fc28881128d654800913c5b0904308dea61f807011f203b88e124c445a8b6586c4a54fd34582284dab609412c31ac019c3428ec2c061224007d6464ff026748f308d44da2c61b968660ce830dbc9b4a9347308a634e952003eaf45eb80bb59a65d6badfeb000034071367d50008cc3b31116a2d961b12f91f4d1608a1328d019ab609699c6842cf90003e404de13e63f188a4682211655aab8aa3e4000f9022044a347f80cfcc26ce000bbe40007c3f0c4508d7f8073e3a65f90000590b4587ea400778fbd8483bb11880024590b4e7210987fe9c2400309009f121d9888b2169ce42130ffd384800264,
0x9061245dac659012c61aa558014a6100011423692c8955c10a4e8b6587ea590fb765623f3149100011896842fbca9e8c81cdae01f04489000106a4d47ef1f7a8544a84e0029e22ba7da3f5cc278692242004408bf0a54c910ee2384949745cae82dcc2013d22a3f67a9b53f2d0b6f31f55190308822191aa2b001d53090431148b015c7acb400109c4016de63eaa3510c22189cc200130821e5a01202bc487655d737e90b6922c4844089468aeb84f98922000590b6923d23cc23410c22189c910019685b7d6e2c1d91e2ae92e01fe40b262422044aba0b68d109f98cb40024884d0b7d22907981aeb082521ef900032078744f0fea3f9809a16c5954bf0a8782554da9eb086bae2e2c002207540ec2c6a7e40f0ff5aa3d4b44f537c2e5a0013080480af121d9577e2c242dbf065a0568b04ca346242255d798e133080030f6222cb090009842db092ae92f96989088112ae82da34427e62610001652442685b,
0xfb9968003199061243daac105f600da6201492fee000495b5c03fd8000b196404afae000638c919724563049094b205f481084c6c414831b8aa83dfc80369ac03a4afac00125bfa015f200065af91f48610d258610d63e5a0009696055aab9f48000c719232d63049094b205f481084c6c4108b5542355405e57bf2000491f900240565a55c109618c24b4b02ad55ccb40002324958f30821716cb4c7460b291269540c81af039680052108cb1e61042e2d9698e8c165224e91019035e07e40001883232d65a0001ec452a70bc1815608f579c5800319f9e23c498c0182ae16404acb400161f0319b5712d55a984000638c9196c745f2c6094b224880025542895000a7ff2797fc384e1efc2c919842dbbc04308cb0d537e85902e85dac663e14d600c284e002610090154292501bcb4a995748416eb2025aaf0b13080004625bf27c2842fbcc558e8c8a40125562c6105e6b2d0008994842312dfbcc746431e,
0x9d80012cfd818e32e48ac817cb1824cec4be3412d55aab8b067600058ff48618d3fae32860c49fb00038de5a591de3ef0bb63a9b53b8c8fac0038dac816e2e85df0c4b6985630498903218dcec11c8d814030e8e88029ab11322851ce5a000926248c86373b11b0280608a1210941328815a85c9d80004588feb356959d5c9d80000380947923c000720e74f495547b8de0ea4c27b93e172d72ff861ee7648f16dde02184655dea7cc7d554c1615784b45402be4082a40c986bc27001b5beb04308ca99572c3909484048b191fec1338c2198c7e47800f69f782131563bf600d8c863d20c248da5582092580a8c5f580008a11bae5b7cec16dde021846faab0fd4d257f8024050d565623d930d78bd3b000716086119572c390927690fa90122c6e5fc7b9d73c6aa65fa6cae8f84b11eaf9930cf4cfe33d8d3137a63a97cec3dd3b0007b4fbc10a42716e2c0012ce5afadf48610c358610821ac71a7f5c650c1,
0x11ffa3d6fad0002ec682c159018ff08009d99685b8ba176985630491912042131b11eaa846d25034fe7f0000a6df5c6196ff3cb06ae55acb40012dfa803206c5dac80968a676000a339682504b16fc850921c58cf7c5c8584c40a418aacf3c9746775964026450a3998400020847091526a3fd69d930b97fc30f7de3da7de084b1d88c40167f751fc3c46e2504e8c80569dc6d272565a5d1c43df45a634d69cd3bf80a8b8370844488800674d0ccf7e00002344776b574ae02f7dd000967eea3647ff8163fd2185308210d21a6b21888c8db4c3c3d89413a8dc15a62471e8959697d31a6b4e69dfc2ce9a199e984000a895a709f84000c719232e48ac817cb1befb1214ac6fee2bd132c34680a14be0a018239fc00002f7dc4beb0468fdc00034bd02c1ab5573ef80011c24bec2c7fa430a610421a4ae95c30f0bddafee8000500c3a3fdc00032f337d80009267672f375f7963c4912890aad0ddab8b21600d3,
0x19784508dfc830990e5e0008d91baa6038163e9d2513bec32f522cbc0004508da4a073d7278fc800163f39ef1f78210b355cc77f00c8fc82f141819035fa51b030fd62e869ac00b817972fe00009f7f58c3fd8a9c2e05e5cbfac0009463947c25897a47fb0002c00b817912c82129e8bf57eb35e6c9c1940695fac0038095c503f58002a2565c1fea00022bb5fdd0b920c24b17186b97f4800fc48dc0e52513bf8c5d0d3580b182f7e4000b23eb84b186a9560852fc60004508da4b227f100062a22846f6b0a417244d25178b77f0000a33c6c5bfde08cab96404b4248702c7dc000fda7604c09bc2514019035ea31cef54c298c5b8b919098018236c6f8d71a2e5094c6c4588e43caa02f7ad00130bd6a36fb9ee3d44ec037ee83da379d8001637d70922ed2ffdc0500c153053441f70000c3f3cb06ad55cf70003d6cecfc02384965a1742ed308c864feb40004308d9d5177ba0f622846968a4b277dc77c
]
private def chunks_g0_3 : List Nat := [
0x58ec34000c719298fd92600612042123663622c4730d1a6aa83db1261a003d6843f741efd70c9197245897dff5a00161fd2185eb8007ad18a32865a6158ff4860ac3085464680d14c4c3c3d81bc10a9e337ad00196bdc2c6cbdeb563fd21a7eb4000c9923207ef8426241ed55c7f0bc30960fad0002f8602c7cbc003d6f2ff861ef2f04c09bc27d82280320688684308cabbd4ac3167ebc4508df8feb88680046c8dd537af26a4e7d1faf00022846eb98bbeba0c36f26d318e64c7f5c00163f39ef1f78210551671e95731d21a434000bc17b793d800091e4351b2a5a340ac4a09d190a9e15e971768e34c27d8a5e8b4d69cfd5a77b690d00022846aa78c800c158300bda5d5608e11e93229520173a63d1260d35cbf4e7cbd3bdb4acd3231b4c5a790d21a0019d34e347db4007dcfc010c232ae587ea459e5e1702f05e8c55060693c76d46ca9be9c4b1288e3d17afcbc0000208a11aff015a38f45dc3b6f6d,
0x166546b41300981342ac7a0360afd7a2828022846aa7d2e8e21ee98d35a734ef6d2b3ce0b918d9c8434002a587825064238bc8368a027d280003d68dd9128dd8581b0380afd796078e4c069ac00b90f44a2a52600013e9874cf107a38c35582869184b2604c0001352732d0a8800ad0d39e3aa51288e0a8b3fa0868a9998076c4c098000704e0dc210f69c0019d34e1e03c00068bd5da3357e8ed61a4358e91d64f1de38002845825a1600000c0affa228061c0021f44a178af800fd457ca0142e7061e821400005d0c74e4f5e001a55292be5cb9c15f000d05a110620c0004508da31dafee85e907a5f044890360ad5631711e34dfac41f45a613ee9ad39a77f533a686684a04cb912003d6a37879ebfd6800587ea459b12f6000163f39ef1f7988d190394944efe31a63696005ca3febc0008dfc4ab82149d16dea5897ad000967d684c09bc2514019034c34650cb4c3f49310d161a00131b0dfa5eb8218d3,
0x1d03a6651a073661c002484d54870222e08c2b0568c933951a905310027518f1f49da7c9798c04c4f00c4980001cb0986142b2329949800f7224ce4c533709c6125aab557175159000600c38be300002901590921ee4499c98a66e138c218a96aad55c456564002ab55c10a4480097f314754270005645f0bf652600ac800a855b6c150d61a001752f01868ac0015918c32994980181e63eab26104980c388d127eea4f18700092c140304b43461604b7c9f2024af00b061c000852c092849c8c4aa98c0c98000006c0e2632c000130d202b2127cc2621a2968b018008deea90eb6114c88ac80093d4901382b126ca462a683000012502b497484412ac55a583e294298c6fa981f49d67bcb00003406f4e0b992c0000600c14c4ca40c81b4954884995900125e47911260c458e8a9280000570af4c24c0000ac15a984888004561b83787045d09e4bc8f22243586f2ff861efd8042086abbbc7de58f46620311,
0x3dc34bcc755cc47b80025a05556aae7555d6124f7ced3dcab4f70001883259548bf3061c24aafeaabb33105c5d661c000c01823492d0260549a40d2639160013552108c2b0568c41926713453104c0b52a25a63c30d9509377a1ee5f99a2a54bd761813e93a5de80077a06faab28183c8dde8007cafd0210585d8ef40018015c2be8f84b63cef59548b0f72243049a1a4bae460c4a3c66e971ee9da7bcc0000f31f552a755127f182124b54e26e4d00018034975b2409220be3042559230000c719297e8f19ba5c74cf74ed306ef5de80065547e45f98faa61c24f55455988302eb916000600c11a496aad76f2c092aae0935d61255604291719abf48b0009aa908ac15a3106499ca3f4c4f952f9da680fa397334bb0c00002b201c0498015c2be9004963c8ae13b2af3061c3df5555810abf1590002f85f8c94d658213800655e63eaf5555a12d1504633861cc3800181e80152624560024d798eaaab0cdb4a,
0x11423d46aa70bc61c0001b038a14f7800191a35d2e8c1762f345a87e2c20d7f987000600c38b6ef010421846587ea4f73e101202ba47018dc3157b08fb6699d60063061cfd481800004d6e35c9b952c6949362cf1726b9743dc000c384108e122a4f7508551fef44a01202b80a901068fc4571cd33a634bf6b30e000c3d19163f7821846a43ea7f37aa7b5a2d7b68cd1a61c005c6e5f1aee4dca63b210a88464c9ea42168dd19a2d4388a11ea9d4685e30e002d97b00876d2daf788804e6550e19686000010db4edc03706f0e08bb021400e41ce9e92aa8f5269fa59f075a2a0f85ad55d6b6576af15eabed8161a5640400a300ef4570af63c61c3dfba912670f751e08466d5557e104d2874d2e3df4c0d0b9a1a49681302a4a0564000c4193f3e45af30c1268f700030f4782119ba5c74cf70be17e31e138d24b409815160f64069d6a23096abcf89ef78061c00046338d29fe943eaa945d43ad298eb40032a,
0x57461c001870881171f5210144e698fc2e125ad5d0809ab104c69f1000a3e35ed6f2410c230b4a4202a2a7e642a9bf4be99d3061c0022e30061edfd3fa7b25e47bf675ae949ad47ecf53aa7cec3e213026a2803206bd479e4bc34130a601900c11e1369626000004108e122a4d47faceb4004ec74a13026dc63e21eee4dca450c740cb1af50310f8800e13309d280026b71ae4dca908544232364784d94788f51bda0f88004b296b46e9918430f46698d17a5cc3c34a7861c001871a47c4208478da1ed7cf8850c26d440a130e000f887b5f31a7dd04258be20252a7136a18f88005f91b42378854c7c400187082122a4e82a8f24561842d0ba198d07b50fdacc380030f72ae4dc67b4f6fc42f911461c0031a63be103d8c958610943aa711461c005abe5ff0e3591f0f6602d877db6a61c5b77808210fd4d193dc6000031df5210821987091526a3c4a01202b8df018dc61c002aea324d65a0e61cfdfcc3b15,
0xb6b8f9f0bad0144e784f0174b1b862abf0aeb14293db13633933830521c84c3800b656d1d68005e34c46296b57f8d359f9674a0009adc6b9372a425292cf354b9267184afc2bac519cd680028b8d7e3bbc7de0854658d4842a2990638c258a1796f987000602a6630ecf51f17e2d30ee96df8780f34fe9ec9791fd238dc6e75a11022b5af411b57f0d858df5c24a15c8b91f2470c473f9418180000bc690d382734e5de8404b74c45dd3a59012f9090d0608f909634c6b8d9ad35a0003232d0bb4c2ef40028f8d74e29fe720874e94588da7d6111b1390f53b1ad54cecf51e988d8fd0b1964049e1885722e47c900c11cbad0005acc735a6bf35c9718d47392093b5dc8f915608971a6ee7cf2f56b40012ca5ad1ba64610c3d19a6345e973e2e961a53c74a0003c079186a1e368d351e11022e3e424133eb8cb5f4ae846ba500010fae00a5841250a9f10016ac3c07923fd98c39f10881171f5b010148405709,
0x4d6e35c9b954a646167934362610bb1b696c04a361218db1ae345c81255f8dc90720c0025c0325cd1ccd6137308003156352d0a889012239d1d636c6b8d15fcb31722f466a5e0340b51c88bcc812a3549a00031c64e8dd18b934584a91830bc781a472b7f22e48c8f230002f995f459beb5a35f9174be47d319234ccae9180012ca5a9161e83e68dd3230861e8cd31a2f4baf978010023b5a7800021a53c9160003d07c5f31a4212fa192f02e55c9b8c2f9edafb12ef00002e4092129ad04554c22c472a87800014478812ea19ad000b561e83e11ff1deeb73987b61df6dab5a080122a4d478d62d625009015c6f80c6e30e0028c935a5259dad04408b2105aafa74a339628c257e15dad0005bebdf22e48c8ee94002c7ef12125a1511cc39fbfb5a57ec571a635c6cd68000cbef65d66c35a00061c20549a8fde3ef31a8944e65a0e17324d9330c257f8d3a9635c6c61c0046d30e11022aabf84be9ad519,
0xc9191f22a14010b0784cca0009652d68dd3230861e8cd30beb45e9742484c0504c19685424ac6984003b67c278000145a8f086e94001877816fc3d07ca7feea9eba508011c24483ce51ad4584251026e360bb91836fa9636c6b8d12d80757e34e0e18700031c65e8d583a306168b6b4be646000c8ba5f23e98c91a678e48300120c220453d6e96460b717172ae4dc6c7cf840525be12b23eb84b172975ef8a2198bedd2800a324d6949679342ed2dc8c0128ea460004b93080c81b47d2680025b00e02416b635ba13113c8c001a374668b54c243e7ba57c34671f00a16e2e10904ccb4e9400135b8d726e53a518f4a4b3ae40932306178f0348e7242dfc8f915d28005f334c45a395505c8f1b5b9180017d3a5184e940028b51f1ac21483a322dc5c48c4b926b2409bc8f9163604b42801d7ae36c6b8d1094830008e5ed8310661495f04a433268000c7d1ba33eb84cd16f6848212013e14516e25f7e3c16c8c,
0x8dc7ba610b75901295609613e9081700011a2751f9ee0004d6e35c9b952069496730f702e11ee9aa5c91ca3e12cab0ba1ec6ba61c002594b431064e8dd32bfb46698d17a5c692a75f5e104528730e00147c6b08661e8cf9317cf192cdc0b849731fe34c6b8d97b2379d29044b09847e0278002e4bc3378984a096ab41700000e02019a39131c256404b7bf3a40068def2f6b4668b78c0009adc6b93728c3d29b8059ee177c3dd2c4721364708f40d898deb2c8c380019236e4d1ee0009652d0c7193a674c697510c6c4b187001d9bc951930e112408b2169b9fc217bc8ba5f23e98c91a657b97b000a9cbd88a50e5ec0028f8d62d3c20b33dc61c001800f861c3cd4cecf51f393c6300002d5dbf917328000780f21e9d284408b8f9e04c2b81709e368dd19a2d0921301412c2671bf3cb23862c60920c10ae4547391f243c600096c5d8bc994f1909664096f180005bc69acf1afd71b18d9e33c6000bebbb8cc,
0xa9952ea397b06611022e3e30f702e10304b7ea1e3096c9191f228bb17885004136e1285424a8d8d4b05640b9e42330687a674e39e7482e001a34182fed19a2d092130141338dfa077abc4180004b296a6168dd3230861e8cd31a2f4ba120987c54388a11aa24c380051f1add284308c61ee05c2060f184b098c9022b23e4546ebda339b4f262f92e0334281610a93806a97ad98cde2612a350b99d258cd11c067e0cc0039274e3827480000e02019fa07efd2025af4066002089b43680011c23900e0cfd43c600033469784368000638cbd1ba3345a130120290904c58df5c24f0c42b91723e480608e4180004b296863e8dd3230b46698d17a5cf8987001d9bc917b30e11022c17015f097f2e6ea810cda410c698d71b7a12f60006468d4e105b46049187a2d43a8d8260c3a31b4000a3e3584308c2d3c20b382e02a2a215c8ba5f23e98c91a653793698c6d25c9870005ec1704408a61e8cf93c7cf7804709,
0xe41cfc2c911a4b1a9201c4c00841174721a0012d311624348bd800586b1c210d20600c00072ff865a2ac55754c56423519fbc56400593b256415347d08df78b4000ab1752fe55754c11aeb5fd25a10963dd7bfdde3ef0b363a3201810e0e41cd5284b098181600d3f92b20ac80092f23c8723803e08d3e10e0002515284b098171600c31a7f8c5e283032c704bd2321c00019bf4060070392a50981710f8300008e0180945600c00001f0469a4198000b8b00618d369c668db56d798758f94df06000087616cea620b453a2b369ad437db6fb5adcdbbb7b328c007d0fd9c81707a74a11022bc00678f8c3d3fa7a0c12dfa836815c2d8bb178b2390831472258bd8435140b800212cce12cda0000ae16d46ac812dc8418a392f60009ad47b8d52ee4d4cb940cee05c2ef94a4b397b9342ed2d80701289c2605b5ba0cc0078f5f51a4218c91969797346d1a45ec002594b43097d46908632636ae61a40cc0002e,
0x132ab11c0234508a426fd717297466a62300e9c73ce94b20012d30b880337d123861e228e0000ab1e7aabaa608c701fb1f1cb5c248710e0002dc5da5f4c20886474758ac77d01f1000968bd8c219032563fae08434c19a3d4c4f780d9c0001cbfe190d25a10c232a6f5223c49ac3f6022859a38047e8a90b26bce3393d92d001e0c951b4001ed3ef0428fbf684508f54eab02f12d001562abaa608c4b563f78fbc2ce8cf832a31008690d0015a2b556c2b20c2c9d92b20a982347d57f97860abe09412d5287292f23fd0320142c2d560421328e011aa94528a02689dfae2e531525300df9c414a30e000b19a2380cfcc0000ab1752fe55754c11aeb5fdbaf7f81851925525e47f9ecbdc272d84958b968608300000c29fd3d92f23fcf3f621d9785da6119097c1174758be818e830001f5cb004c47a08d1490e000c74870c821a0012d0c221ab1fd70421a434c198307e8c68b00c1060000228c319232c8697b,
0x92f23c870300015a01856aad80c00072ff861ee910232b26d086a38114a98237de8fa970005682b35aab61590004b43dfbaf872252e1b492f23cc3abff40c3447893380fd9de935a339795f04a5581095492d0004104db2c16e2ea5a1394784da4076877a0018ae5e57cc80250a1552ab02130d0015a2b5575ad95dabc57a4b2afec9d92b211f72f2be09412d5287292fe81900a1552ab02125c001562ea1870e74f6abd7d2554fee325ab93758615d7a836058699c68573ee75cb8fe1098c8c89029640049791fe78c3bf63e39682604d45008812a6030e0012d0c261f0f80f8d087e3213098700061cda49791e4b48725908dee95308f1148e3d110426af849680057fe80e03f64b223c49a5b913487d12381149640025ba322dd5f32c096f7c4ca382084d9edfa41e06c92d80026a4112d8b71745451e136901da12d80057ccb0b004b132fe12d8004704d9a1b486944108200062a2dd5f32009412c50aa5,
0x9840017251e047d1e4d00058fce4210b37992024000010c21c96ac7e7210859bcc56320240800900ac04a30f64a34d6005e1742ed72c80000130302c01a748d6448003e08f92c800008511e81b90000025ab0128c3d928ba176701e600009618ddec5445008811825e40f18002c0586309de8005bcb8e90d50084029737c2a440881182519096c4a09956212bcda25bc89700023156012c4bab14b60002504b5ca700000b11662dbc21590002d065b2925a001602c11964380058bba17eb97fc3b1d74afd90d2b24340006e0de8b896a5c0601efdd48938043ac82bfb2564cda49761a96445fa04b79795f04a55810954830001464a8a5b0008e91e01f4b2000c39b4ad15aabad6caed5e2bd2593800001810eb2164ac99b492f23d8688a117eea449c00600015ffa0380fd92d892f8c1095604ae8e0955f0d34bc7000023847208d8680054d1f4232bfcbcaf825aa50e525fd03201328e11c82321c000181b4,
0x90010c23159a422d561c8193422848a3a040cafa610d000c318f8d0176b0031abe934002ac7b377a09431d57a4428d58c81001de3ef440a429715fbc6560af048c8000012c2606057c2e869ac0168b045eadf084b8024f9f78c002ac55756012c2606021c30d2e02104887c21739e409700025c197ce42121f04009792a5c000b19640d3e8e08812ac7192a012e00092f23c86a5c086118acfa9624f184508bf86965930ba57c18e400b519cb00868005bc2c2a7d4dfa151ea5c80000a9a430b5b9bf6de32b157c2645db1f78c00025863580b74683c6000affbc7de167f69e308a1178492e2be09412d928995729700030b4b8af99004b132ac1e30001742ec69add098181600b4583268210bdf3e1257025c00156086d574b810c23159f52f1958897132219930c746208a9110d001de3ef481900970590b358e31d6284a56225d9325c00130a9148004425c4ca319000005a0c793410bcff4704408c12f20,
0xf302e99225b000aea4bc8f4f60951af48033268005244b61d03ac815601332078703889d2d80092d25e478b21912684ca5b0449ec682834b60015884a096ac1628941869ed2c8220460979081b46a21d89a2509a2ea0ee50cd394735e52cda9f72a66f9164e64d1499805164d000670d34d149a0015a32ae70a0d22c0052101202a40c95190f304408912aaebcdde47980003a075f132040048692b54059497190f3158886132ac12d822098a0e208da5902f1e600009412d582b712825d87bcc64a2dde6000a7f22e4000021a2544dc8008611bdd5cd56c128258639032685aac019c3426148f0e9e2c45c8521a00212c2c045308002de91d484048b0b96b02e4dc6199c841142c934001de8b5a424b43a075f1320400778fbd2015f8b3fb4c3d928bb5baf1a40000ab155e400cb25a1d03af89f0e8e81078d9000039792d1124b4002c7e722cd87b251a6b005d0bb0b87015885e5cb2000010d0e81d7c4f87,
0x9a3386bc1d9d600153486b9b3083a075903903c3d47a97536a7ce9562af84db0c63e2ed8600009412c31add1a0b7c592c21aeb824d02409a89e7480092f23e74888132c318f8bb57c12831cc29840015884a09618e6fb0c112aeb84dc6b9372d6e8d093435d610b24ce08e8f4e90013096e8b717172d5f5c9b8dc27f44df0002f0687e19342e784ac2b8c2cae4dcb5bf308002bffb42c572000ab155d535cd4b610cacae40e81d640e40f0f51ea5d4da9f3095889b10d3292d800626cafbe7b3176b126500009418de62df190b824d02409a89e6100018430d613cc00125e47bcc5c8ac44308812e26518822984b90003136579893d8bb1aeb11930b2984000250635c9268610c3584b90000c6190329632e4b97c26e35c95c80013dc1d04609426a1f9340024abcbea8254595cbb9371b84aba10ec4c5b8b8589908318c3582f30003cc16c96c4408912aac4252c518631a4d0740eb2051d01f0408d7207b3,
0xe72108599f1a3c3213864bc9391d2de453e20004a099f36c300001f0460cd396dae8e2e5631f10001b83792a92f23cbdabe57f97869c444e03706eb1d582c546d88a3749685d70c044b1a9105e127274bd800ab0436abf9e2f68e00f82330e12510228442170bd80058ab1b6d1870005ed5889713226d2382230e32465ac8cbcc6cbd80058fe80c3842587eb862fb559061c002b792a1246442e30e000c387b128ac03010e18496c648cb5907c4bd97b000b0d638421a6b238deda0660810fa5b001cbfbc7b4fbc109638b363a3213864b4e407c10238c9391f22a1f21a0001853c4594fa4010d088117e125b5c810cacb0c115eeae6bcb0e81d640d2147407c104a9c8151ea5d4da9e89c264e957cb745d830000f2e4bc8f98422e4d0861102651882262798995a3b03f478590bb4f6af8250d7584f2c002b609412c31cdf9d62255d709b8d726e5add1a12686bac216499c11d1e9340018931310e2c95d2c2,
0x18430c96841086f30257ac25a003bc7de4e2c6de58b41964b5637d709234e9202b47808e4b0424424b4002c71a7f5c657250329f5e580003a130268c2a8c0051453803206811d39e40b1c69ac30849f46451e6360016010e0981351402304bc81858000dc1bcbd97b0005ecf88c218758ab025f1a03452d842086a9c24549a8f2472d2c7db47c4002c25881292d8005804382604d18e32d1426004a7c40072f580ef42104318430eb1560fbca9ea4d474e25ec0003008010423848a9351cbdd3c4594fa40778fbc4355f2bf16634cf88ba4b720690ef803e081378b4f521096005e58dcdc1095f21a00059c9791fc339b822582b182485e90c2291405c91c96c0030b61e228f8800ab155c868740eb20690f874edc17218200843210fe45c8f9272595f0429c08680092f23c869f156225c4c89b10c8c41152216831c65ac892a1096304964dd3c0fa2121a000f88b418e32d6431158dd1c1170c3e200163d50,
0x4b4380760ef4f3c4f876168b04d25c08210c233cb042093d9ac3e404b40031b197153c682004a885e580058630862fb30400953d8c644212426ac66360015825c098c6d2e000ef0c6c65f9479610a920b386208210b1b000ac39c8420961302e2c043e0918db1b00032f6a81cf1af2c002c777a10869a1f59008012f256360000e81eab557394547a92f2fbc31b6160939017b054065188a0a44c2c002336160a91a17b147c800d23b6160002195977bc800e6f9796003bc31b049c80bd8190548c4505226360000f2330545ec5a0c7a3dc8012842f3e12510b1b000b01638c21a69f8bd80021a0740f55aab9578bdd3c25a1d03ac81475e1f94547a92c6c2184677a2d69092d00151ad5f78ab56a185824abdc81602c7e7210859d621a75813f7d403348851a24092129540878c832a4e31b0008cc15234146c2c4a888f0aacc8704918430d3f2c51a6c2c0077ce41ef8628ca4d0ca85e30b00125e47b0b,
0x1222e11ea82041c000e4c2000affbc7de952af869cc2169b56a3a6aa92b905dadd78cf18002c0e721082e7ab0bcb9024549a8fc14102279840002504bf572a40001d03d56aae48008210c237a92b3245602c3198c443b077f13e1e6104b95209242c9914024d1931100088d5f02c19e9fe610004660a911a3409412e4c8a010cab65480062202a4b874475218463110002c05aade922001602c31992443a48f934b7a9082ba9ec45408cf57c1290b547a962e2a6aab13aca588800c0b98015a3c04688c25c2c934002431f101323d1d08c9220015331f90a12c442b190c0015ff78fbc2cde58d35802d06ca7100951ea4adf085e7c2484a5c03756084c5ba2ed3400a8a9200002214440662a00057cc2c2504b44c0ac1627e7960000482a4fcc2c00231466238f8800ab155c96a5c0dc1bc3810d03a07aad55cabc7c43907325551ea49b49a0a942610e54e109540497984b40049791e7c4f8800a792029f25c,
0x25a0029c53905d546c5dd0bf54eaa9eefaab63ae95fb25ac443706f0e0436ad55c03a07a4012a08210c237ba0f6a9ac8592b266d24bc8f11b26a90f4547808e2a2210921346c3fca3bdf04792a0000afd123d934001602c3e063312fa6119d484158b9885150002bf796b022a0722546d2a3d93a9364ac84e92540024bc8f9d737e4d0428a88e91e0231291f85fac109a8862a0000571526847e180af82504b44d150002a71293412cc9a9340002454958351f6d4eb00137e74842b2164ac9c544748f01188a8fc2fd1084d58337c0002bf448f43dbdca383596084c09a898254548a800152c7d0979795f4e9000a9e6849a47422952c7d0962f95f4df0000afd151e1b6890252be934000668d21a6f2de5800e5ff0e400410861183dac02d0b0f819b491e3324d5210568f7d14800014f12e31121a1d83ba2c12c26bc4f8778c10421846f5256648ac39849996006357c2e85db28622000666624d4b798fb2b,
0xe8efe451ab19be00069fd709013158744f0b26800280504084110d01a4b142484ae8e88334e6bcda8e03a23960c28c502b192e00163b1b08518d6005c92fc164d0760eeac04d30419520012305484226318004748f03a07556123e4d00001c0824b8760ef2015809a8a00851205e43612113c970008f03a07562325c002c3636093d9b1b0002544f3041bac164780001c083d9c805861082e2b0622c118409b613f29330da622000640ca4f5200000c218634869e6e58610a318760ef2037c273183f5c2404c560a97a24630008f2205210e81d631a3a4e6307eb84c09aac04f2bb146cb23180001c0809685c0bd9a55866b4499b410822452908440898c71905e189a5e4dca934e8c60000702025a1715809a4712011205e85123c6448000120112049094aec51c9c91e000112294722822a5d769c4e8a932f9000009993765edb22a000ef1f7937d210bc321120214e0c4400169302625db9890008510f848,
0x98a4c21463000c454984b098a524b90e0b8c6c648cb59197937b1100012c610c3cdd52e76e4358925c410d160d25c00020048094c384944017110d4b0013b561e4319232e4bc970001703212d9da000394df9d800162ac709212864ef90594783ad2356628e7480018234bebb0b099d22318248c60003a07647937c002b0935c7852c6300118c388720e6c44638c9197b566fa6fcbdf5c2404c54ac440064bcdd269628499be09012a42c9391f22a209be0039002104490b36a20cd79a66f80058ec6c214df58017152ab008e12188f0591e9144d444cbc305643110000818889a44f200af8218a0c44000c218634b374df041be139c9a18337c0012d0b99a552e6b0919b513a4204257e6f8008c631c648cbdab37d37e5e4f408012025fae1202604d44210a8f074561d1152c6300192f3749704009012cdf0ec1de4d2c5093d1d10645c8e88421649472281830d1fae1210dcdf0008f03a075934b142484a,
0x26ecd4718e51ce4e1e691e3a8b7a908c195293449bce227295e700042886410822cd39af36a420e293448a3892e0016184242886411669a459ac48893cda93231800526a95582be0e222181b20dabc1721fabfbcb900701d08486411214a448a4503118a8e10d13833663d99719c744c6c0013a28a54997b11001562ea557bacc451001d03d56aae74552612c2655e21c30eb1294dff5814a8490d8f30322c619748812a27440000398750ee8f1108004408854984b0984382eb1b19232d37ac817c88000043e8a0818d8c91969e91080018430f3746352612c2629492e080120259d232d6304944017510a200009a69172510c287ebfb59d200276ac34b63476af20044c18410971428e64b80008210c23745040b0961a5b09212868ed517dc801082260d46438a15cd39af36a3910c28158c63000c440e81eab557382d5e8c6b008704809832d5874054bd118880018430eb15604e39792dc6358e32febce9,
0x128e8f93778c000d10c092e9be8f9371b6b759a84827128e4ceeb04024d380dda4a688002be08e128d129909aa5c4588f578f3811025e424dd9a938eb31406e889a4a688003c6a4e68a8e7140421090a1d2a5891038a3af57284d79a20000381016ca58515c61a27133a49ba1a0448a4d10007162f274ac2172c1045aad573d1274800084850d7b8e94222cdc2ad57349444ce9001b5721fde08546438a1904548848a38478f19e300063612d5f497605b5721ac00b8c6c002b090b25d5f0476362cd52888606c6c000dacbc9be4b80057c11c252a5110c0d8df78636000668d21a79b95f04709412d8dd908c764ac99333aea6426a9711623d5e3ce0440979093766a4e3ac888112c906ed253ae0011ca4d7ee1c732bce00075de71d7000228467aa0e28e23180092e10a8e08a119ea838a3879c0000702092f18f6ad272ca5b0e9bb73aef381121a26fc555db3509a38c728e779a7516f0c186275c00229,
0x4de2de4300052721420843e8a08152871e98b0f6ab001762f15f0636062195d84d582c6c005623aec6c0e81e096132ad2beab9d14678d38e1b554a55eac1bfd4ad2204a1b1138644540b3d4a7f3ae000eb84b098af8678d11a6c0b6ab1f637ea64329411026d8a0b74d69052102104828e914789d2682a5882a3a1254a86244e6c4deb312bae698d800957b86a580096b324a4ce90001042374501c0813fc860420884d522508281210897d3152b4697d7da635fe9ad81a7360d6ad3bb0ab63cb33adfdc294690c00279d6d79600021ced048a504409b484c6c0029390a1042184619834068f45040a9438ac3daac0d80086178aec26c313ae0015f9a203a07aad55ce0af2d6074057c11c2504be420ab8a471532135608dde6cc277fabc344000ebb1bb2118ec95932666882584c57c3024ba6f1b6b002e060c86c206e0dd862096a5a67174688001a2166359e349757dd301002404a1292224e11fd115c9a2,
0x3d56aae745abd5814a84d0d8a5849d7a19e34469f40a440964c84b657c2c9c33526e8a8162816360015f04be42f3a4cbc6dab5e8000cc1a0c2de70008c6c6c2584c57c33c688d379d49cb2ca326ec1847d7ae80084112556360022f8222daa05dd16eaf40036abcea9d488110259dbea55a0490d89d13f80e16f8ca8e88b4318b717e314884e19a8e21c8cc48139a34cd19e700011e24449a9b6502184da41a9c00020843e8a03bd4a6b4fe0885bd2212346438c5c4708f04d3ce000f395f0cf1a2f1b6ac9911f24824a99082c6d8d80008e12831d4e78c3306857a5321343629711623ded87179c08812f2126ecd471c9f1790c5e700008611b80784040b0c5fc3109b07810abbe2b5e8006d5636a5d4c84d0d822c47bdb0e3266910251983418843117953800043e0056407020587ea4662dd93224449a6b1711758d8003aec6c0ed5aab9d16382c0daa75c0031b096afa430da1b6b018105df52c6c00266,
0x526ac162bda7c41c46904246c22254a14d3db0f4fec5d41b1f50eca9e632f6ac9a3ae0011031be0bf793b0c8b03a8b65b4e3353ce798002664dd9acf52706263158100075c260649dab20650cb58e34860a7301cf9416a3f0e28d8443e413527024a240634885045e69c6d89d57a3ae00099c5eaf42f0710e636ce5e2f00065edb2bd0008bc4e198b3566c41e2f000526ac1f10423aec6c65ac8090a97a21d700088293933334d398d8002ca749dabb676e4bd10000589b5782f78fbc0b53b12d1919a75f66bd7f9b7606c13af5a1a713a35fb0ab556c79675c0013326f1519a9384854802484d0e22211b3e4141489128313ae002a8d8bba154f77d55b1d74b68cec442880d11d7b2164ac99336375e80e81eab5573a2ac0dabd015f04a0971c445a97344002bd2be90c3686dac00bbea651bc61c46c65088b60ce285d57a00011c2504b0c6b028d88b8222fd4bf45040b0426c1e042aef8ad7a0015898d81d,
0x10c28556db200149eb6d820004ce504a4271480d65810001482a05559011d0a4f3001f5d2d8558bc001638cd1a49b93cac30a41502a8c159011c252140528651480018430cebe92d67a4f5ae94d6fa575d2291a234d63ac5daa12429b0612c281599d700096c290540abf5c650cb58e34860a7301c8a6ad55eac00991fa4a1102254b2209e717a900494480a631229001a5b5db4e2753ca798002664e26633166a41e2f00042887c1684747e9284d08893948c24a24063488502298bcd389d1b6af48a4001d7ab53cc688d3ab8b1563849dab57ab0306140acceb8004b73cc2584c0c9f5c650cb58e34b7b3e51829cc1323f110f9014c9c092892798007c409b82b0b79c34962849576c18504f300075c688d3cbcb1563849095b57a030612c28159e97d7da635fe9ad8017909a1ed39b0418bf94721c51f882529996b469dd855aab63cb3334a4e8b442aad90c1d083ae0011b2400e32680025b3ae11c2504b,
0x1a128e2f137e4f900002644dc9e45fc5e172c2652138a401242685859011c25a190536c95e74413690b2000057cafc2384a0963493226e4f22fd0902ac7e2e584db2b68aed5e74455a22facbdbd2e8e74c69accb5a34e56ad3b5b2c113b69ececd0e3f000b1826abb11e24d83e3f000b1d148cd1a4af82384a09699137279587f7860a1205518f1f0b96136c991e3e000b198de05c7c000610c3d1da3345de41a234d63ac5daa1258308b11eaed59d5cab518c2e2b4bc80012dde419232feb84c09b814212bba3c246f200058e34af231bc0bf5c650c1b7e22846c63ab55714b5e4000c6591886c240002604d533814000b1dd76ec072761916fe31d5a04d5710ec7a0c9daef2000632c8d92086b7e0011e2480e36f40008c123652dd80093475e8d5bb1a234d63ed560475c00229daac09818cc1a09b93c8bfb760a81623f11092add8009e6b102384a0972a6d95b45761610c8314736ec00071104ab6da000,
0x171c24000c11a49bb7080018430f2d0d11a799f38692d67a4f5ae94d6fa575d6e1197b55830a0e00f30248535679c0000430ba1996304952bc00002c3cce10c290540aaa5424eb6194b1b7080065599c5029552c1b043a1b47ec7b416a5d0baa22a696d77eef5b000eb999d49e05096a53380cbdabd01830a058c124412950c5572ad21e0628e7380005861754a849c84b1b3800012c2699466700032b216420009a1398b7cc80012d8430ba19beb8ca1979082a655c7e3406932a1419884d295092a5843a3f52ff2534c5469d0c2bd1b6cb4000076550978f99229a5361b11382d13c92b2a8005321243622752e0b44b0a0494a599189ecaa0014984b5298fb1f8d01a4ca8430a1dfff2534e62136a541886c43d908002684e62e31f80001d7901302d9db8f80023f494222f20003afa3f5cde4c7c34469e5e58fb555fb6f2669b6519373ae0031f6d5c7edbc99e4019928de304b0984df93ac8c7c003200ce,
0xe8a0b692889551c700071609813702f4501c995790bde2c001f4f1c52bc582c716000148298620c7572ad76f0b0a68447c9878904410a35302795a71c001d140702605a9945efc9112ca850454ad0fa74bebed31aff4d6c0ad5a7360e9dd855b1e599d6fee15c38ff7d20038e5b21983358144bdaa2c98f89a96a33932709172a0816f45c0ab202384b9301b10c4b5001dd7eb848099264507858a822226c92ef72d5bf15b96a000d51ae70ddec00709eebdb702a950b1c5bba800082118670d0e8a03bb6a65170703b68000a414c31063ab956bb6e05ede1614d088f930f120882146a604f2b4eea00002a2758cc0a12428ab80b6ad0b6e3e0c6910a0530227e4a4206a9afb7800083d14077d14ca2f7e4888939db4000430a41502af00e2dda00071c586b102384a097b5581db25761b3e8db200010c290540abc596404709686d4c86ce3800370f091a0c7c4d29552c1b11388913df2532fcee2c0013226e,
0x580c631ab40b089e127a98ebf38444240001482a7a11122354a86c44ff3bd400011e24f33b28edb817d376d000a594c053f4c0002185d52de84005bd118247b400ef09b57c3f9619d4842306cc0aaec25ac8f08003ebc5e098331e3796001c9f848d026f28fc3800edfdd467264a421b24d8b9f08003ebc5e0983324cf75001b87848d04ca2f59576f0008e922871ed00015f75c08e12d0986c5333a0000c2187a3b4668beb98165f0d11a73a2dee67ed032465ac60922f94ad5cab511c38a3897c00161e670bbc03b40caed000333f1c52dda00008c1233a065ed558cc182488b569c0274000586ca995c9909632963049e0026d4d4e8001f5d2d85d19432f8b71cb7aa584508b648c8edf89a53012460d20dff30caad3097c6de9a1e93073a25f00011a24d91f1c00023048b23e2c0024d670a352d4678d11a6c0a25ed563e26bb47a9e2dc7026499141152b4492ef74a8f11df7739c0002c609214d4a841,
0xa4599fb780e0962f63c1c552a176ae55a8c6ad0e28000921b109a1e0580c7416858c7477baf96113c2c1aa27f595a2b556cb05ea53a68737ccc59ae89d14409a31c5000684df1c57346f800138662cd4710e420441d9b34610469a4ffa9735eb00029653620844697f0868521698d35a709c32ed3be580033166a6c7c20009dbe841af0beea0004789112799fb6f4501c9e01302d499db40060552ca602555cab553bb6800b7a23048f6801c9953c02605bc7fb684909ab1b8f800568aee76f6d0002f7b7b08dabc7c004e86de4cfc2424dabe1fcb0ce4c82e652138a40134362c808ff4612000849c7c672644f22e7b6d22062caa4d84d198b0d644f3055c861200011e24449f6d198b0c2acf3e7826bd0f6d001db42604d5e5db4002c808e12825a985e411be8f6d00117bbaf9611e244498b264fc7c006e1e1233868667edb48bb780e933d142584c657ea2122b30b01b14b08d11289fe742400014c3171f,
0x580b1eae650cd356b28e6b30324a5f4a9ca59b72a66f59013645c5447e21a4e181000c1382e43fbc0398b8878a582016cbe0002f0608c55861482e2b01350f622071924001840b1167be39c8520b8c7838d1f00b152b41c556026a4913a70941cf1981a5f4ac839810015e8a93841e641d9749200075e127d7090133c288760fb5782e43581572ad055560f884d02d8a509000077178314650cb580b1d2d8c1ab95682905c5602698bc3d0e309000306dabde321fde5809d82e0c89241264c1d700158b371d7ce1a3f5ccbe84833c688d3eebc7fcb76d38bc002484d58c7140008b13598bcb000567c015a55cab518f800004c89b85bf75001db4e2b6f267e1e4c84ceea714006d5f0fe1c0032b93348b33f6f01c12fa2fa8eeaaceae55a8c6ad3ba8000b01b11182c06289c1aa42e162214df75001d7333e0538a2fb6af40611040238bd4ca03bbaa1e0c41b1599c50000a418c637d0175f6f75000ca995c99,
0x90c2e1647d718d2a58242400023c48893fb0b0163d5cab518fd64becbd25e430c4190b0c2e31e0e28e24c049f572f80076d97d2f80004809924838a130bc8e3d5fac000b23eb8c69532fa5f000182314655bfeda002de88c123da33800e21d573e7d5a4cc9be430b84f40b56404b43b0900049a303468ebb02e3f0933876df50b23ebca9608361320b93020005e0bf87910c38fa8000b002955c5875686a0d5591f5e54b224cc2e7b680017797a1e4430e3c7c0030310c28e21c928482fd60ac8ab92a6ad24184800024785924001602c70a6306ae55a4832a7d584c591090006d5c86149601d70006072f1d7ce043aae55a92f218640c9654604000a03ae36a4ba76ab5573bc2c021c120638cba3221d839d700075c5d0c618eb018431e0e35738280eab48dc4d43d3ae000c0e7021dc0163d5cab5092492c8fae31a54b22302000638cbfafc000004c09aaef380006552642584c194b2212000141090630c7,
0xce1b372f775ef1ebc6c8db90d56aae2c1fa1ee3e1ac5092acc45b06176357d71810003586eb08f5c2efe180001c099368bb1aa9946eb049a04cd8c87194927c71fb8001b376afc8e122fc6c7d0f8603bdc2bf58a12429ab3116c185e0d5f5db340008a11918d8255a1bb5715fab3ed6163e8000591f5c25fb0578c118489bf900005ffb84ca2f05eb08f860006b0dd608c21848bc6321c44dabc096af9b793394927c71fb8000b0163d5cab518f66cbe591f5c25fb0578c898489bd9a0005c8d74c9ec00008f12224edefaccbddd7bc7af1b236e2387160c2ee1ffac000b01638dcab8c22ad497f5e003d66d5f5ec1585086953249647ac0002ff5cf091b0c185e0d5f5a3755fac56de4ce5119f354e27d780087d11438fae000c1184886114c63d6800580b1eae55a8c7eb15f1d797cb2249086615eb00004709412e54a380e2ab7d60001823586edbf97c0034768cd170925f67021d572ad463f9fb353326f,
0x58017431063ab8b0ead463fa53a029fd3ce0b215a0d51adf442085865489c5eb2b4cdea532c75f9c223e900011e24449fd309b248432b5fa60014c2b808216154ab510df4c000c5d1cb234668bc0bd73e90009352f3e46d517c3646dc86ab5573e9670582439817a897800050306fa02ee21871601f48000cb21cc1e49087fa00016005dab8b0ead4861b5ea462302f900025e6709cfb5780302f50b05640639780016005d0c757161ac8ab4317d64e700028273d1a979b558130310d24bd42c159018e5e00058126829063ab8b0ead7ac5918164907110fd140723713509099d683bb4a8d41ae9792f00057a8495a0eed2a350cb87a3818480006ab02164999378b8f58002738c7197b578049210ec1e738005812682e863586315646059241c443f45eb803b496b3d27ad74a6b7d2bae91b89ad9a4ceb419d78e798fe4e79ce002bd424ad1a5b5dd6a9e55b6b66cd00038996b2e35109000181d1fae6127ac
]
private def chunks_g0_4 : List Nat := [
0x197c0133492b61c23d6800c8b91f244a19a593f2564cc9d90000699d31a5e5e0d11a6c0a36ca378c12c9be8d47fa334588850d2f0004bc4b6c0a338ccc812f0000c2187c002460542896c2125b000b1c668d2e0671633a2997800061e8dd18c6f45e05fae32949e3f6138f8e2800da33b1109c53032f347eb9f5bf4b6a8be1b236e4355aab9f4fede70583f684508b60c2ec6afb8f5c6040008f122c1a238711770ffed800d1c43b46605d17d73e9800580176ae2c3ab518e430daf52313bab08f603718308b11f48b38499568125630bd4cb1e251ca1363f48007d2dabf5a7436f267eb7387d3583f684508b17fc246c3069442f06aa5b0871c98c07133f27fd68005671c420846fa3f680005d0c6b205fac41ab28c9ba6dfa600047891127f4fd685592421984b0af60c192d8d5f5a001608bfe12361830bc1aa96c2a76bf5a3753280ef5deb4000520a618eae55a8c7f4fe9800d1dc0346605d17d73eb000,
0x97c000610c3d33a634bcb5eb92f865db209a19a3489452b2d4002c68dc1244223652a262d90008d6ef4334bc50c11c252130d8b1a3a0ca97c000430991449065e00050f2d4648cb97834f2f2c5094a185108888f2d400700090f68440895ff2f0002c358e34d8dcb5090f6844744194c265a800faf2f84a09d52d2d4001c59799016010e09831d49f5c96aa1ce280018430e5aa87eb8a4c2584c50d2f065f001a31b842a3660c27e5e000098b0e358a1c7cbf2d98d3faf8fe5e0001488d920081110a1a3504a96a0025e75c38b8172010e38a00233ca09a38d31ee35c718f31d25b001a674c69738a96c678d160528de304b26fa351fe8cd16c194308651025ce28004b6c0a8d0cc1a1132d925b000df4e28d160528de313777a8ff1862f0c98b50a1c50011ace2af58ce21a5aa4038a000610c377a198e28d0fae329841c50012f3202c08d1ebbd6c861b72f0002f5f5beb400097136a3e2a08647feb8000c9,
0x5812f0000c2186b0e3504a5211b069ac70cd8e0004b5c71903c42c08d02671e4861b72d4002be61212bd846ac780034cda8b5ba62d7e97f118e15fe3c8d7d714408a133704662cb096af867c6a092a6b1c0001272f3056e1e12338682bf8d5d7025290098b2f1e00096b903c42c08d0264638c990d1a82546c96a0034cda8b57a634bf8896b4d8954b50018e8470901258f3202c08d022bec63d57d2186de3a001a674c697c798e15ff5cf5aaf8678d160d8f00004a096a5fd680018430fec2fd60d1a9de84909432868b1b5a58f00063ac81e21604681158f31eabe90c36f1d00008e12825a14514a5c2163d00031c87670fa18f000699d31a5fc44b5c70afe740cf1a2c1b1d0001a434f70a644dd6c3bedb5e118e0000c2187b59be9338d41257c88a11abf4653e79484e25a8004b7a374668b38b2fb4c8c3d31a5e5adb28d412943099978a20e280010227d1b5b200190160468130264648cb46d218422ff,
0xe12b0426c1d2705aa8763d0011a824b5d582bf62f04810bd311ba1506b8f40044b26e5a697e3a0002fc6eacd8239c9ae8009a38e86c709582789da3bb24ad74959250011a8efe3a001a674c6975106005f0d35ed10c3c980000bd77712a1364cd7b5b319a9b93cee1d0d3cf42a8bd041e90a0588bcb13d804a0968549c2ad7241fd1b980300000638c9197a35ad04809b1ab462fdd1621452a130bc8dd0a8354f4a0ad9e380019c1ad46796b2f1608bf8878c317e2d8232d400052c8aa2f2387ac908e120c4f1b6bd43fcbc001a674c6975112d65e0be1a6bda2187996a00268cd43be77c002c85ea26f70af69780002384b428aec2c4b500031c648cbd1bc023768c58da2e4304ad3234f4c697918279ad2fc6b4002d5d27b5a596d79c5c6d8d71a63a96a23848092c792f31c6405811a04c248c618bf16f508202fce28001062651c63c00182b70f0919c3415fc6aeb81294804c5978e0007d88d72f31c640,
0x8202fd0a46af601096084d59a600000cc19aafc2186659612e76abe17c9b5480844740b7c8000c8ba5f23e98c91a67382be08e1282586351eafe080790f62ff7128b4822405121226ebe04223905a9089c2fbe98b2c2121972237018a79ccc0031ee7057c11c2504b8202ff33288f1022945ac155a1e547866c7a00031a8f0f2ab44766609aaef330001b721b3800057d8f42386351f0403c8bfeb3f5c9c7b0724e34d9e66001a674c697511e2045666516af82384a0970405fe3d1251b95687951e19b1e80017c33c68f75b661e58e66600011c2504b426aed5686c0f2a3f1e80018e32465f796b4120264b50cca3d0927adc40b5ad00011c24049666c7000061699d31a5d44788114be65a8003012d633e38978a204caf51b7218c0000d33a634ba88130902260791a4bdb1c000d1ad682468cd16f683ca8f0cca2c4a09df212d4004b5b658e233980978a231e8db90c600002f5136bd892965c758f46c7b0,
0xad55b326f5c58e6043a076e9ef8dad582cccb003021208e874072c8db4604007286b4039ad000d17abb466afd1dac3486b1d23acb1ee6658014829e4558791c620c558c3193df4ec9b93324c4f0eb1432680018430d61843334b1c69b4eccc0027956dc7a001f175c30212d63f4f59031561eda01c17276a4a581790448c327ef909f34e334cdcc08002664d0e2f2801ccb4d10740ecd6b1e8b358e11b7508811292c0af2157a688002c308410c292c7ef1d3df3094132c971e8007c7d710eac77cbce7bc0421102cfa78607cc25192b5a001ca0c080e344929605e411275c231a865c18c4d2bd3440029ff5f38a000610c3e90b0c219a96c6b1c69fd7e374a1106da01c5c5cc1014942267b1a2000f8bae04b58fd3d640c5e36b0e946da01c17276a4a581790448c37c85c4b82206d46040012a002008019a23036a36b37d2667177746bdaa6031b635c68d6b1ee66511e204528b130266e0f90ce0af82384a,
0x842cd0e84b25c1d03b608591c6fb5b0f25c0029f9c5a83caf332c060394334e51cd794b36e54cdf22db08001662db7c73901c87425e08580b2061f1b4404b899e6625c001b0d6869c6da7a9d63d0ed5db3c225c4b8001349e275a7a8e636ce5db080034475f772298d6a3f393a508dd17ae00ed17a3346af6fa3612370bf1bb058d10000f21f9202290014f2bb9d7001b477f730a7c68a8d64ddabca0071d7344000eb876898e54eb800897791b0933ad08a468ac03ae10cceac3166dfe859a83cd418eb8006014ff2680016dca3bc00e08611a270881133e031abd72a00225b95ad15aab656db05ca0075e445234560052586357a656eade776953613515c1c093f6c20009a1c565bca0075e44522ec688da58075c2084635086cd5b9572a00226815e42b206aac308614960229452000c08c7197b578053fe9fd000aac609212aa0f2b6b42237a0743446880024b7f41ddad0001117909e5e9344000d1568,
0xdb598b1fce70000809d7b3586175c193b419934002c79ebd3d646da9ea0003086a4173e00000e040843d98645873d4003c218e32e2620cc8ab1b2385e0be83c212c841d9c01064ba4b9252124d10ef080002204bc822600072ab1ce2ba50e3d3d216da488b204aab00c21a905bc200003810210f6610961ba500010fa2820587ecdca80053ab1cb374f3449084aa4401c081087b3084b0ce2800111d106530934400382e4301c109081660006000200500d4d801003a6f4e7a453a01653cd168fd724b8ebeeec6d8d71a75c72b1ac638c9e0197a5aa6f25c00368efee614f8973956de4d0e2ed5e50038c08435862cd3c16625c00161cf80c63306af4c5902ee941662e2775d93b43cc5980075c6c2af95fe5e1a69b64bb9500011c25a126c2003bc7de4dc6040068ed19a2fae12e18e32465ed5e014ffa7e5ee818e00aac6092129378d143c179fd0887ce22d8907460c4b8002c7e60d8782f4fe73de0c080e,
0x90b3e15f0b7175ea459fc863e269ea697d7da635fa74044f634d6c0141c634e6c18a95a34eec2ad55b1e599d6fee14a33c2000a74b3302176c0cf209b484e9400558ba97f2abdd6bfaf08e2a915261c67c065528209d2821049ecd61f2038a001212499f026e2a5d7cd070dd2c4c41c038107b3e2746428a1174a00161bbd184314d8b8174a000e2821049ecf903952ccb0c32ac774aac177b1b18631a47f68134c10e28001a7993d7aef000714638c9197b562620cc8b91d7787148592725a7a041d1507065488255581c5000f617784108c1b54e0a07c0c1c43aef0008454e80e41c1090785e5dfd3fa224212a9117780072a715d28714849104aab00cab0fd982541c714004f578539d48871492f0800021049ecf9015f586108322939ea0010795f2be001e12915261c67c24252820a2a09bad175eff56aad98f6738cb89883322e4759192725e709ce0027ae4d9cff20612c30b819105ce7000b22738c2,
0xd8b446b46a8f7b5aab6582332669c21b3a53aa61b6aad8fb2be615f0004cc9c41e1b949ce91d4662cd4731afa234440000e44d99588d68a0e5b0bb4dac9a00099938949078003a5b2118ec95932679355f96683d9c838efe485d652200e0404dd9a8e342084411042e80afa7c3336d9c555a38957826cdcb09a3a2e5d2800a30f092200e04084108822084a878ae7200010421846e8a03b26871dfc4dfacb357c0ccd549b9c9a001502a11228e11e89ac9a0015f96683c1c68c3c283c0012224926f39e51c1e00069cf27ca1722f5850d360e22d82bc2000f0b6ab0274a1042374504107a3b87154b1f67c0be57ce94000bb178afa0f431fc30780030274a1c5214f5ce0345d280057cc0c4dcf85613d40047774ae94003c20e290a7a84108611ba2820586a963ecf857ca9ba609a180c7de100057e599814e7488255584f857c34e4bcf500003810210e9810961ce70011ddd284308dd1407020538b0fa6302,
0x422f64114f0e2b2645d8bc50b3aa75000485e384d4f000022044f15a4bba69918f9d53c0f54ea000a4549c700e3b567c242528af9d289bf9034469b1f8ee0032185c0c882dd280074a084122efb2118ec95932664e38ab3526f39d508438eebbc002bf2cd1de3b8000e3cfd23b3611641d98ce70004e28c527e2aa859af0c78491d5f08b3a53e28fb31e9840a96477000bbc2084308dd14074e78ee1c552cf857dd0161f4c605ea4aca6b5de00273b021762f15f3039f1bfd5d86d863f8673800dabea4acac34ffd305d48557d3e27380057e5998174ca221c577f4057cc0e7c4f556020b9faa5ccb5a2b54e74875b2c148f1a4667e2a7e2b6df8a43846884097780062341cb61769b539c002c39ce10977a0b57cc0e7a882f6d3e15824391e3431f95f5de0014eb001762f15f3039eaf537f9e49f1b0f6285f54ba975464d2bea86478d05842e60f568d8fb2939ea9d55f32888000020d8216a5d8683e4195f,
0x9cf46150ef4533c315f51fe982f2a764ddab444e280057fca6a74a4e883712388b74e41d98d4e001c178af7874a039523a720e899988677ae26aa7000522a4e3851a8ee1c76acf8de80914a2be74a209618b3e99ed58f89be56039068600d8a563b8008ef64231d92b264ce7554e0e3bfbaca4401c4dd9ab33e313e37a2bef6ab2795cea001b57d4a6bdd3cac002975326e78c000a3153b26abe1742ef7d6f454223d8354e00018e7c20c532b2c1286c0da2f3f0c31c9a0036ad1157c2dc5d0bbdd353bacfb5a9c00326ef454221aa706d5355380005c0c882f7a00016634d602c30bbba4002dd93221843ed3c9a00031cf8418a656002204a1b036f159322f068431a22000588b682f3c0002bf9d41c77f137489d640702066a84108822667c56782c9f6aafa7c29952e6e675000c873c0322bc9e00028c4ea78490922249eb20389bbd99462ed5f09a9f0a65eba970cf3a8000b316db577c64374a03810299,
0x41a83d4b093a44094324991a1037e4c31e160015ff05a9d9c89c64d593c2c38efe26e910454a38e2f3b26800524f0845244e160019a9379cf461e124711623d4fe72001b6b2687148823046b0a48c20b26800a319c8463c2c7691b2680091fd1549c70daab02b156052a1b106a0f0c923c002bfe0b53981303dff93438882e7e0a9e74549a0c106e0dd91e09142c8f0009136d28558323c12ab041c1964780053aa7c4de4d001562ea511aaf75a3ba930c81950790e18430eb156052a19c362c6c7eb146947700010821f28a9c84016477049c81602c72f634a3b8005de1c77f2448ef1dc00740580b1c69d4e0011de060c41909f63b800f931de752b0bae19560ac8cd0308db1c27091dc0020e77b132888002664de2a08265ecd7cd0fe200e427500012a2798508260a30d83c77000a768c70b5dfd01602c71a6bbc001a2489f244ab0a53fbfd7780038abbe75477042092c8463b2564c99938e2acd473137,
0xf9f0338c27a505cd1628d2c9a001ead18085c6105bd6dc617848fcfc9bf393d282e68b146964d001d11e10ba58b934003d39341c51fbdad4baa23b8460c4a4e7c6f40a2a51de8c7daa438410c2588c1868c77000828077058eea4c304f8de88314a08277b150638cbad15aa3906752a26ab65822784ee47a2206bece05ac4f6b1dc00031dff539643572b670dc448f0011dc1ae65ad1ece47a0b085efd618c719232d610674f4a0868306104281f24f85771dc0005e0c1a7b4ffab91faa7556a3d43a824030491e00139c4418634962c8f0009084b09a561150304f8de8833e03bd18e32e3b867445efc1895b2b9539c4477000b19e61c3ce0e0483b888ee002a8d8bba17eaa9d55b1d74afd9c503a07aad55cabd1de47d90b2564c99e4de8bc2f6af4057c14164f18e560938a93866a4de73a92ac1589608660db9c4e2800b44b3a3b08dac4912b0071525cac000bc17ac238c00058158ab029252a1b036871,
0xd29adf4aebac9b93400166c9a82c2105877a31c648cb1e61c51ff9041a3d04b09a60d152b4696cd15aab6582336673d70d0ce09e8ae38171041c7a000504eb8ae7ae000909542b3a36283416a5ccac1b42e96d51aec68276f763d0003d4a31cac4b09a60cc1cd38bb47f152b4696cd15aab6582278ce4798f47103cc0000e0efcac38a3f05a9e9410d060c258502b3f200011bbd4135cac000520a6f33858c418becf2687147e9bc16a0d0c1ead820c6484b182d665d2daed57e82d4ba17547bbc9a001612c318fc2c00518e3193506bd50c1ead8289e5482815ce4d0000391b89a608c14d3c8005a8ff268004131de31e4deb818836299de8a55de88b56824449fd88ee0010500ee0bda326f0b0e3f3bd9d1cde8a6433c7388b9794b88ff9e209848ca9003414164d000f5637ef4e30a6433f0b52422d4bf0b00017830473176a5c47efcf9fd13e727a50434385800c9a1c7e77b3a3810b7a20b0bdead20891,
0x2664e3c26cd0002f384fac4f1dbc500ce8a95a1f48f4764ee9dc1267d200321b02e3ec0de3a0d41c183d5c770e2905210a35761602d21006bd31617b06083413c83144b1dc002387ab460f20a3485c61522bb0b01684f21006b4963b80001c84108de405a163a62c2586b127c2bbdffb7018bc70018e63be34d17a4b59e35d19a4f5ae8ed29adf1bc9ad21a575d0f378e82c2a05877a31c648cbdabe43a2a0d5333e14a896134c1b2687147f15348e6837a707d70d021d9c0e1b8171041c79800416f4e8c72b176161622c80a3d301aa15c9a000290530c418d0785841af338580e188317d982d90c8fc38a4abc82696429a11348e4e0c63442cc7a27f062f60506cdc9b5a0cebc778e00099ecdc9a000ea9e63f8d947a0001e993505a0c0a816321a9977a31c648cb52b3e04b09a8e8a69830f30e28ffc8454ad1a5906e68ad46f4e0d6cb044efd70dca483424013c06a88a478f300014b19e92d6790f49eb5,
0x5333e247800daab0161f0363e331e380052af502087155078000643605c7d81be947f10de3f3412c26a2a568ad55b2c113b3c0b1fd444e2792e0de474f60b15c29aa37800060f03378a663a06a1b89e5644242b7f16478e93c0000cd9e0378b11640cc1a9d321252e146aefd715bf8a3a6479bc00088b6e4da386579ab7ae000e05c31059b4000e99e09b4780004f855eaefd58a3332d20d51bc6fc6f00024156628f9a00067ed4c79477000df9c41ae848000389e47d20000720c78f7939582d105d3161ac40d51515dd68dfe0c6b56dcad96089d384378e09e38000a414e3b8620c683c2c20d01c3d1813e947f10f8982de983d00007146ec00440bb606fa4006d5f52b0ecaa6589c269f48711e83d00023f48510fe482d16f99564568e69e40fe50c35c731bfbe900022044a9a7d3eb816a78b382ee26c9c1729fd640f40628e450790ad04ce120f40014979a74c1e9e42b463af5c001d93b877449bc8000,
0x370719c210f6a0f2000042334e12839b33a478e6deacd55c8f54ea8d4b6d10cb09f60e08ac3c2000b2d844181b9997d826e58d5a36b77557c9e6b556cb04670afbdca3833741685d0eec7449c6d14d11a31b36fc3f4af80033457c66bb138cd19a80e82be001c44da762001d3fcb2b1c50af95f0008e550bc2177d3247d68ad55b2c113b84863d637cb31e0005cb04e2da6b606dcd39b074eec2676d3de40f5a1863dd892731e0009993883c37198b351cc41dd3c8f000f1dbf0f220acee120001f63f9a7bc700090565b026110606e743ccbec048a6e58d5a36b7754f2aeeb5031e29a0b52e85d515b2c113b335a1f54e89d55a2b55b5038d430f54fb78400038bc23780028d49a1e882d060540b06f0f0096134f1d8148f0e28fe21c54849138077455333e3898cc1abd301aa150a2b047a0001803065c2998e8373d84f8f72b22394242b79a3bdc24000107a282d55fd327c2c49700028c72b01c2f3a2e4d,
0x1e8000798f4d7318cafb6f26678105a0c0a8160c787156823c48893b7a90523031f72f19606d57843cc000d2f2cf18002c0814363e4b0778400029053c8b91cc78713c022f24e4b552f083120f0b0ad0498410a2a60f0000c86f083020d41e0382c211568245232481340c6927b91b907a903c2000a294bab9f56f184dc979ba4c584f4c1e6b0bd83c200014829a414842449c33166a388d42b40b01690786230307bd838958df24f0000542f54070914708f11e89a31e00104c092bfd703106c5333e37a2be3c022d5a29af6a218af800414afcc080ee31da0de7ce48857d05a0c31e2ed5f4f8e994722284253219fd5a41122f528dbdbd4baa391831487aa75548fad020be50b9d56b1be5bc8a187a8fb3722be001840dcf60c1bba88b57c1aa8d8cd59610a8e18f00017830697d7da635ffab4822455d95f177d30c7abe88b47247d68ad55b2c13c252e20be50b958df2de450c3ec7a9dbbb56f04bcaf800,
0x53e23c4889353c109defd868a0002306c52acdc0007134a22f0760d580438638cbdaac1ecc1a70cccc80029253e21c4789153c109defd834a001e9c9a0e28fded026055a0b429009a025a2a1000003d0f0051414401de8c719232cd2b3213c91332d68a39f38613048e2a0ab50dc58a19d598a0ad96089e199f8a5368597fa56400002b0664208502b37c819c352c5798c12060dc4eca081ae87cbda267568af88ec4e334b6640018345431f1c7e014d386e059900060ac1c503cc0cf6c4d28000a21954984220091332d68ad55b2c1199334d18d28a0567f3e067c938d430ee1ea9f64000024368a554d28002015a2b51a5b055b08000021c30cc7b08194c18502c60cf6c4f0000526ac04f19a2be30b0698fc1f842839d29b8d94961a5000345e718f000b01828cb2be00099937ccb150410a0a4eacd97b357c819c739002be194870c330e40000293560278e89d23a8cc99b8fa34af3caf800e0bca036295,
0xa54788be3b91e80007a20d41e1507a0000e2a494fc3c10c439810bb60657c006d5e5060421fd921c0031c900c69a4b59e35d27ad74a6b7c6f26b4aeba2bf83a68133c1ab00870c7197b544b454af48fc388e2944cb4d70fb71c4000015f41e1502c2b377a280638cb41bb541323f10ec1caf80066e598af95f0008fc130f42cc2822a568d2daecf010e0b4a5554682d4ba175456aad960bdd999664598004aef8a5359900018663d831e0000a7d5985a3c059800071524a7e8c1a714059b8c15f186c1caf80041240199345c1d34099e0d11422d6010e18e32f6aca260e24de10510cdf188000041403a49a43488af0a638e2aacd4e1bc2000cdda2a0a01c0b07a3c279eb00638c9196c10afbce126acc33fce58aa086e34500030861b061a03477b3cf0002304695ffb0b1cbd8d279c0004108ff101c959867785f39e70c218ac10632c5f7c371e100088b15f2f3ce000234af8c2186b14690d3decf0800292,
0xdaa4384508b2be1698c1e06659c42aac1e30b282185a0001603620f66400038d18e30b042a85ab31d43388860b4000de1e0630363d841e2cc0a924b18000c19992b40aab045f8d5630c60000010ac1602d210582b14070dd83c61d9900012224d23029f723618330717e3558c1e00001c5f4d1834fc63a81bc00082604f182beb07ae06c0ccb37d82b4126c1caf800414afc0702c3785986e24483c57c0030294146a4d096b03ea160fb035d2887db8e21c0007a10ed7257cf036f266f095985841ecc99b8f400023c48d596fa919108292ccd1650b04299ec2513c20003386830668a0002b0584200b0b31e2609ec1628dc664000670d258a7880020966e8295f82c2cc3486e3043c00013cf752cc000c090e52acdd04a0f0b043800071524a7e8c08610e23c87718f95ec18395f00146a4d15f47f10c1302a1e8c0a1a98f5802f85fb04f611356085a566aa050682d0ba1f44c54ad1bff453b1f8a536959ae,
0x266f4c4188497c30caf9008d419d7e8ca83cf9c80000128261e8d264960c49995f97c57c000c25f734c6991be80ee8af800510cdd439002000008715f4b78dbc4092c6b8d204db0efa781a2ac01b0c197e8bc21c003849e03c000346e8cd16c604709012457d607d82be001e9db210a57d600c7196bf58c00018430da2b07196edb1f96c2be0010590e4b78dbc4635c6882604db0efbc60f015f68ab00450d88d59c033abe5fb3e049a8b084a64870004dddd6daf083c000144091126905f907f2be00346e8cd168248715ff10228e2ac081431c648cbb61df537afdb6a2008700018430d7c9c5000f4caf8465273e1430970ff1511f95f0008294380e1349039b031345538af800510f523433718430d0500e21de20488938d419df383549843800287200be5a2e3f13cbf487000141d5418a4034553880000d2f9034c6991e8002a8dd0dde3cc006d19d8884e28f3ab5826ae55ec164007a4d0267582b12c0,
0xc745aba60354a20c4b30dca1cf08000cd1a6b11ae800dc2d74f0000412783ae15f0d90263388a116a2c320665962f160c6e1243315d899b8257c00098132c958c000414a3c076e23c0000638cb2bf8e1e9db210abf4af8002bfde65aac10cc8294780edc457c003d3452a1c2306c2bea1a7c0507b4aec400945171b83315f0001fc412fc7b5bc8af800d2e43b1a68bd318d746699c6da365e10e0008243120a51e03b7110e0016ae93dad2cb6bc7a20c2da4388015f4b78db1ae34f102404963c812fc85c410c5b8bf1824149026080000d1ba33459e011c2404963cfb0b00611c5128ed88d95f8d8ee86995f000f4ed9083108a18af89438ab00638cb5fa780002898d030f050cb8d5351de8663db35869ac72be0008025bc6de231ae34413026d8083108fc85ec1e6122ea35067a404000068dd19a2d04900f1057c4a1c5581028638cbb602117e90000082d443d48d0210488c38d419d4afd877a108af800,
0xd8edc000b6b29ba43bac80a08564e86c71800043087537b4d092140d4780002c7e0bde0d39e4fbc03869a1d4ed1e8320c8eae87cf01a512a269929a500000d48d7708688163f301a457c999343c84978dcf12e2cb03bb6a8c45c0f0000ad0d3b331549ec609dabb676e4bcaf8002664d29417165b3d8aa3982024940010ea344976ef5c34e7915fe064dc3486e27021c0036a9810ba18831f5c426afacc21e02bc33698868f64940010edbbd70d39e424ac28628cb58eb0f6d00ec104380074f24a055638c758a1782fa1e24a0036a90e0ba18909fa9587a0861685d0e9bc87000e81d3d63925001c172180ec104380005ab51b59be8f32664037746bdaa43905a0c51057f1a68bc6ba331b68d452a3c2a0585161e84a2f63c0f0a7c05042a4e15ddb23579c1609252ca5aa877b08d5e95c639335c400000cd1a434cb30314a203906a16f4ae30d5ba73906a9a99ab000d7560e700a2b117a89742a4e092965,
0x1a2b11e700034e7918da6d4dc78937a701a835d613c20018198d8bf58ec6c003cce1631062a6f637d140738160b94b36e54cdf22faf8b7e88c28432a18cce3000087112a86c238100069cf265e614c6c006d5c87ea4310635862cdc63c24dfa1f42e82431f44072781abd318dd20702605e72b511423227981000218442a18b8231e700089c6055abfa02a2553f8b979c6040013427f5a1c09dd351415c080094d29cd43ce000332ce00e4da86343e82d0af08000c2c729bf1be87d0ba090c7d101cc6cc0d2018cd680aa7f7180003a87754113f75095636000445e40e9170c080021c6076ef5c34e790f02bfc0c9b8690dc4e0438001a5196c2ba875ea9c0554f88b12c92cf0000580b1dde8c2187d3d8d9a5001b55601a5302edf41685d0e9b5370d0302000610c377a697ae3b70cca4549682d0ba1c2808a1167823df1b59034469a7502a8783638c1122494d328132694006d37182204cb2b71800109a15,
0xe7e0553a8000ff8c317e068218b4f000034a31c65f315fb5380a882f11d7944096496694000f4ddc60431213c5b20f17e303020014787bdc403945e08302002938f42ca3d0005abdab1af77125001b477f730d1043b1a6353024976ea207d269cf031b4da9b868497615c6fafb03d72dbc870000821190afd1440000d39e43c0780006d5580495102c31989b743e85d048510a85824a0002a2c04168529b682007a1743a6d1a09b91000018430f1cbbd0a81571bb63429a0b42e8724a10c2815f8f7c6d6305659034469a771909d40ad1e0e8d684432b24a00043087da657c002c7e0bde0d39e401c34d3b0c824bc6d630566594803b92500001492a92eae2544d30f24a001101252be494000520a794334e51cd66076eb8c78418fa2bcf01ce05e74244f035582e52cdaf472a66f6142efafc8b3020006b305ca59b5e8e54cdf81936b0a917d7c5dc24000218442a18ccf44002c2586b106cbcf000d753c59c,
0xf3722c9b93899096c000c31a792e8ee494588c04f0826486040022fd92438c084108611961fa9167d30f020c580088f98717c390595b1fe2a438003d712c26a611f300018f61abed8bb1e431e0000affbc643fbce942120b41fb0f62ec70bc9c3d58dd8941c6321a7302001caf3921c10b63a0bd8bb0c87000a767cc92800fbc9bd380c821c0000080200640002806a6e02ca790eb51b58999253038d345e35d198db469a5ddc8a57b28f3c07bb16e2fc61d48800004288542c1ee00014829863c8ba5d45e47d301eb2469979e35a27af813a352259e000149d2d96534a000c09a5ddd1acf075c76f8b74162fd0b8c3437350a0146d246e5827b868a6d9186040028f0f21ec3f6e245203945f8843a9223d06412085341685d0d12a248dc57fd04e2ac13c000293d773ae5969df01eb869633f8857e783d5275580a22348d65fbcc46c9a5000108e941c9a63586df31510003a85c11ac9dc000d21a7b8705279,
0x1189a9810d421c0006355886f55c412ef31600117ec921c82d0602204a10aa718157e3706ea5e57d3e27ac63e2a3355e641136c948700077b130c0800d87b1763a5ae3097810025cb81082e20f0bdeafb408a12aac087000dabca00e82021c084c0a3208210c2320ff52b0c59f4c1e2b00951f30e2f844d32be2ac7c78800458f6c3892a000028208440c79174f6c33c0afb23e9fd8bb27ae12a45921838ecae8033c68d19d409fc5bea151666ccec0e758e687898b1c4e99d79491e2002b46a2d9742cc5d003160015ff78c87f79d284216682d07a76c8ba7b61e47d3fb142f2194b6a2d3afab8941c5f4f2912a69d1908b90a36992a3200192f506c7c928b038ea1d94a209c3356639979f90766ca2c00568d45b2eb53cbad8a2000199334671d125b001563d9b95586b1eabf78fbce942120b41e9db22e50cd232158647ca39ac2f1814ea256df8daa3e96cc080045911038a750002544d09bca59b72a66f,
0x2f60009881dab5572a755e2f0afcc0b097d25ed824d012e8c7329310003706ea604c60a85ca828709a06a18100033469562ac09a185e3f4c02e584eff53fcfcbd800e41444212c058e840160d22f65e00018bcdc5e105a0ca9c108c0abf19a3495f4f85864c67ad90b2564c45a31379994988004588c095071263cfd81d90e2b18d5e592b264e192e72333de89880000b99497568b2764898d6ab20ac18188213d5b2c119913690fe2fcd2a541da2148a0a5d898800c8b9a74f6c3c8f9af4fec5cdba8363a2c0e27815f8cd1a434f50eca516af8309782719946f0e0e7ec246eb44366e9cbc00001002ab46a2d9764ec9590da2a94ccb442913ea829783a2d90bc000187c81302c786e208650d36127800023387243820846e8a0741022f31792f24e47c8a830111e012cf5c38be121c0021bb45173034f00004b497b8c18b0004380e81e0555691a55c7d3bfea7244316afc6e0dd4c609585bd81050dc5ca46,
0x4b7642c95931168c73290e000a998f89a4b60011825b0da8aa7c48593224d180000c79155f6474648a836a5bc9392d3327a17599c5eb2ae2ac7dfd89b464001162300e27455525b00006fcc0ba4fe8c80008d13cc7ce880045e6f10640ec8b91f24e4b4f49ec5e9bc000064117b346826d95b1fe2a6f0007b358632fc692a001e47bc7bcfbc4c48701d03d56aae17857e2cd3427ef93e35600d321c0008712a57f1f6c8592b264d49c4b31baa0942eccde92086d10e001563907b3aaea9561ef42f600038be934fb6c9880045e8d1f489721cafd6f0b38fa22a3f842de882c2f2ad254002ac7b3aaea977a10e418b0c1172021c0002e0605c6438006d124a3c4870210484c420846e8a0750798bcdc5eccc92a3c0af8351bc7c2745188961e2000678d16050dc459e00006f152e65b2164ec91d10001c5ebc3412dc621db4510eaec36c3137800031e6957d9ac68e6d458c0a1c071b2164ac9e6533200390395,
0x3028300c8223327821d263e31035a289725400117aa8a361b5154f854b642c9593ccb47c682d4f930c4cc800cd266517e6bcda60400071b9a8b1ebdcb5bcd144b178001e3c950715868b22620ccdb9a73592a001e47de7812d00740f55aab85e03706f0e08f3c1cd08fc7cd5fac7e405a0005172625e15fc7d3e6b023f4d01168c61b8d9ccb0e4c0978000334690d34fc7cc000cd1a434fea1bc001e04b406e0de1c11e17b8fb643c1d92b265a000558aaea95530604180881297b2f6003c098b2639b8952bf1a434f91c3ae310d15f2de9f0abc33db42d0000bd82104483117e69cdb9ac9500021c1b837870479cbfc19bc25556aae4d05501b153557b21562c9d9221c000b4558254096aba0c54c18895000b265a101d920c56415316800156095557de8a949500058fce7c8f78375ef059a5411aa942e6f403ab0069a7e3780009290e086118acfa941a0741012a922b0fa61bc0428c9060195808c0f9871,
0x4ba2e5224051766655ffa065824d4e8a52540012f69ad31a5d0602248c9838609717233930f4c64a610003d2084f541025e877a6b4c697b308314e82214a9805cc39302003bc1ba0dc69de90426522d39c96b0004a8c086e0de1c11c2497ada6cc5ef4a3e2ec21203c8b94334e47ca39af24e52cdb92d2e8b9ca99bcccabff40af82fc8b272b19025312d6611dc9ea76a3519489214aa7495000191562aba9c53a17852ac51b8ca4cc800316affd01994bc0972e18b00034f4d698d2e8301124711625d90199001562aba9d0f6295ea820b58b0c64c5d316001163d2871e26408bb7ac108b429ddf88c4110928760810718100026c52b0a2d0003bc10e0dc1bc381ba8c6a743d92a000f4bc4c810eef58217a9f68ca4d390e0013b1108f1a8f71aa4dc921c5a09501d2f14ec9286f0e17151e53d1e20002184641a5e00012a0dc1bc3823c2f7e0ec9d92b20a98230624064a800517086119068203179b895178,
0x8c6a80950002540740f02bab484108d5c04a43aa3fbc3c1524b58720e81da8c3d9302fdb7aa604c22e487000f686e82107b24a6040016bf0262c378703021cfc1cd08fd8b9544840ce8983206aa22afc69abe2d6001ecd180f7f0552bd50c8604001810de1c3da1ba0c81edfc16b001bf9ecd18e19c6c870740ec5ad300b93081b83dbd50841911324680d8ed4e06721c0021cc3b14a610007782d62504ea9f659bfcb580021c980c206e0e01ec5ca477aa1083263b80c8114e06721c0021df8914a6100077821c1b8378700f66e88700025551fc8fbc3c1524c20720e81da8c2381286e9fb6f54bd92d308b9c9391f22a0c044980950000dc4c4f0000309e04c586e0e05ed5ffa08fb640a8d92b2661000438f121cf7ac34316003bc7de3021b83817b2a31f6c8593b2461000789902494988730eef5bda0423020037f518e364a83a076470f5b4de3c1285acc086e30808012a0c7b191723e49c96f577a042,
0xe01dd1997b0008e9eb85e21db8b7e2b921c001162337a41083a895546438000f10120288722fa8f524bd81d03d56815d5cabc604390740ecf591ea3024a1b83dbd50c88183629caaf642ac592b264e49ab4a68e6d4788000861190729c7aa0944a29fe2a8c0001810dc1bc3823030200118073f073415406c54d642c8d93b248c00023d7ad4603dbd5f74198322a5a3e2f10306c58358ab029f1a024e4ea300008ccc0873302000b59842f61c83a0763165ec0017b0e01dfc497b0008c03706f54caacbdd901156491c593f065ec007890e68b14e2a01148c0006fea304a83a076e36f58c581d03c0ad1ea2f24a1b92307b7aa1931da9c0d88191780008210d073d5b440944ed2545e0011c16b3082515018b0004a80e81e0566043706f0e0925eb23d48e1ec473d5086a703606440c4a80012a2d66103829c54118c9500008c189019840008cde91f108c1dd4e18100010c2ea032d6001e97890861183ba9c,
0x54a7c7c19680014605d8bc2d01b837fa2ad0780f8a9c54b52752d47493aa0c0968001642c8d93b247c40005e3021ec529ba37860400652cdb94f2a66f916780007b788baa7556a3d43a812e8b958d0d8d7d073c6ed0f51bc000ae77e1810008b1e97899021095189b14a5a3bc32c2d0000870430ba198b5d3bc124943706f0e182cc0872dfd51ea4d3db8a6d26872f580a9c322280d94868f8d021c001ebd180d88183229ec1d835602c1e5efd8c08004224380f55a059570c08720e81d91d3d7128a782106445019d0210e0000b8bd9f103951ea89e0a93554c08734661bfc1cd054e19152d57ab0afcf9ac0e5fe063f1810008ea8c1810de1ed4efc1e5eb01639bc3020037f1810ddbc123efc3e200119bd23e21083aa9de6ca78c0800418170870720e81d91d3d71282751606e0f6a777e590b2364ac9936209e90781b221c001fb97b21d51cf054954b64047d9157eab42f521ef1e8087000dfc43887000,
0x26f6455fa97116cd4d0f4604439d1206b57ccb869b3ca366bc8000025c4029b53805d546c58f3aa7556c70f100e0200f82341c438988430ba5ac9286e0de1c0ad6fea8f524da1f19a0a98362280c8a9c78800f45340f8a9c53c190362282b40010882b41817328669d3d94735e9f2d01c83a0767b14609886ef455a0f89e053aa702f07b374fd8ad7912c09785d2c51a64c40024230229594977177edcde6a8659a9450a1a558568781af3652fcad00028e6d65f95a172559c115a0009893e0c92b4df8ad0006863c07800096d2fe670fd45e001687cb332003d01e24bab146b98100090530c050461085ca5f58ab1a167a0332ca46db1565828556682d4ba1754687d53a275568ad47a875025e7626e0a53472ad416841772ee0000fa0c458f484ca0eca47809b139ca7e8821087262a8b8d85e67c384c0a5d172c285dac5859e83f30db262003bc7de7482d21630c3020028f97b2d01c439efe46751c37d49,
0x8e032d60b454ea00098a1709261c5cfe78c29d400060ca19a50c521ca39af16e2f3748e52102204b8c71923287ad755f8cef669c52d80021c126900b917a3715f8c85008c8001e04506e80000e0406e82597737808918231529642c8abf57cd75608c01ba9c0bb80012e26e923f16ba12560d201ba8c40024252d46dae889a488c000168528a6c48dd547d7515f2bfe8cd7444e70883ed4de0002b46e8111ba001917286692ee08b23e51cd66e8258607f9484de649c96781145d5ba8afd5f0dc4e0300bb8005291504ba2800090844d241a4372281bc000a4d4c849baa8914bdd40d6afc45abe6bb0f6280dd58c2e8dd0002b45a0258605282315b17700028d1ca3e1365a00029353212448a97e8c568001004742314984b0b81927682552828d0a23912a25c98c40883b56380cb582d148000021c12434520a422f5608dccc44c40075a30e2e05c8ba57c3153910e000038104ed526a642488c123640f8933,
0x52612d4a0a346008812a8f21ca2c4d177462b0024d201b8afe2631321c0013426a16431238231000180dd24221c2221eb5d57fc818990e000439190498622f69010e0008e44b1ba4611076ac7019232d60a6a68a8c00017742e124c38b9fcf18518000ca19a728e6b3746e8001bc118246c81f12664dec8abf477b6b7c02204acd676a9909238cc3f3d93e2e8de00052612c2e0649da0954a0a34288e44b177883b56380c9196b053534537800087049a402e45eac15902ec69e672ee0000702026212e769bc0445deeadd457eaf9ae8c04e03706eac10c10c49880052856918e50cd3947359ba2ee001212300c02229235d8a03706ec312b400149a992b408824dd5ba9ead5fa240d6af869c3d8a0375630ba2620011e1002ee8ea31a93096a5051a5b5162544ba75044a3c98c40580126900dc57f1318990000061cf10d89d6c4d6000042c8603428f000f9e8d8496baafde628b0008e44b89b4eb10220ed5,
0x66a61c0029326212d4a08611095411025899ece76ac4e9fc31899bc0000380e8202b5756ea2bf30e22fd6abe18034d380dda4a21c44a5504494cad0004702451c822e42af869c3de1861c002930973b54a0861109541115a4a625cad0002000740f02aab5570c3d90b22aff6d1f35824000029326212d4a6ff21d34114187000a542498718631863b2221c000800714846f14984b5284384122837426c98dd4bf975afedd7bfc8c3416a5d0baa3ddc49190329647b5464400002664d43733123200085424bdd30e088618c7583c951800001c0808710e001643ac9f12664dec8fad57eaf99ab6c1c639fda8c0892371ca1bc000a4c25ced5286e84dd246bab04608dd8924380010021c8e04d4a947a038bbd903e24cc9bd9157eafb7c0d39472186d100000a4d14131ad1752fe5d6bfb5aaebdfead98f49e339698680bb80057f1c37c1310004c4de10e118246c81f12664dec8abfa39be11d825947d3087000
]
private def chunks_g0_5 : List Nat := [
0x18ccaa430da2ee001870d19924eca4b2f464000ad568baf7fab556cc7a5dc38fbb4e230c6332a90c368bb8004608c84d977a483486e32a90c368bb8004724c7d9f611a4371912320000380e98730e002c87153e24cc9c5912b4aff90b3557c38ba070c9cf27f821bc000a4c25ced529bfd18187e7e6f04b89b4a661c002be588b2062a30001c321e8cf1a234d409bc000c44ad1870e2208de09b375491aeac1f923586eac4e80999950da30e000de2bf8e0d76220b1378003907b321cb1228fb56ba9b0de00030e26cdd23ea48d74872be8e1b5560c861ba369951870008e4872bf8e1b55aed1b0c02d9910dd86261c005d4bf9c83d9dd6bfa438870002664dc9c3352b4001c1d68baf7f89dd6aad98f4870002009277f15a30e07aad609ab9c870590eb216455feda57cb0469900000a50988861109548760e89983560edae36c4c87000379640f8933b22aff6d6f830e22e3b087f5a954112bee1927c710e3,
0x6128e4411bc00105214c2a182b8c002c757caffba8d316c372430da610b1c0027558e26e922c0586310640c9181849638004eaa2fe7ac3a485dd20a6bf92b22430c358bb7d3f968062b1c002c01a721961800591c03b6ac000021848a415160014d29b09224fe7a7558a30c630c790cb2062f1c4ea0013a8d390c9d400475e016513a800526f968d49a0962694a5e42ee0b71f24146028cde1872d00c79025b900c88de0001863453fb2a19096c00168105ed535a6c1925a00021edbe181e651b378000600d388861c00088112a6cbb80018034fba8dc4e04c400551b17742fd553b1d74afd900042090de29309661d4a6ff263752fe720bad7f4bbd5aab95792df3f4ea25c4dcd0ac1589608ca4a60b11506844a1911841edf1c3189900000a5424a250c88c38630e7989d40002a2b48aa6806844a191e62c1194c892d800f673b547a30c5ba0b52e2fd0baa332177e7fc3134d4b3408c84ba47c638c9388c3,
0x8f1a1f54d7ad13aab456ab37ad20abf389fa7c1bf00065cd68610c31a2b15a20490d090b6fa1352ba9761ea8d8bb1f656cdad1f33556a94e2c7041031472d10000712ee8e5a234400121b380c8644d68000cf1a2b1595f40dbe0c5a200010c28d20b2e000b23802300b8190628ca9da0d50a520c5bc9424e2f4e49f562c781878ca8d897c62926bd1b645056dc231b001be1860d390c3206d30861800164230db53b41ab0c000f944409a48228d8631b2d0cb818a1edbe1828d8c358a5a0006f94b72186432265c00164700460170628caa36cab1f8d0636000c3ae3618001182c00b82794b2e3000038de026ab5571b0a1d5c6c3046893636afd5f77518034d608b6f706f0007cf5df49044a6b852191180ba58a127da88b52ac6c0029653622c4da98dbe0a77bb0c000235600d3582314650cbe38bbc00294bc8b8c001bc8c6b1c2384a0d7eb5b082d11623ed4ae3f9eafe080b1180305637b0608788b3031,
0x47f5ea2a14dad0e02b5157a0c5f2b656d9e8b8c0027d58e26e6815a47e1c44332a178c4d6380064421850a3ff929a4ad5688615e8a6cbaa56574bfd0b58e000013e5bc80a84409a52cf6b6fac5d4a278618c618faa1608c5489f24ad26ba3819136317f9e281126a9d550c355d7a29b4acbe97c6ea5f4006f84eaf94161f358232a38eda9a10793a8001351c5718d34ea000b4463ed09d42384a0961afd688b11f6a561abfdf1040600c158dec1821f30628ec413092d0003e7b7e828e7860ac6186319912c3000b1d3aabe57fbe3ba8d31b92186d3084ea0013aac3636df9a238190c313e7d1c10df3a76a75000a6424a9758beac478c318c31d9137e000b23800c5194c9191dbfe3823c5c269dfea636f8316360037c2c0586c306d47358600149d1a93412d4a168618c6da2096134e06436701b4df99596800033c68e67702000430a3dfe8fded7b5d05a962a231d0baa331486ce03206d267062c7b6fab7,
0x36c8fe2a15b708c6c003228a146c290a052e6f05d48618899f66d68d23aca1856ac7b5b18b800df0b0d638961351c8630c7610bbe430da5de00001ac8608c24789bc0ae3176d363e3025d33f4383d5a34883546e1c6b5297cd15b2c113b36ce0d77800608320652c890cb1c000cd1a434daecf3c7eb0c0000e4ea5f5628c3a485dd1f82da36149139bc0c0d68502972fa0004d7ab4940b50fa270c09d40017da36148de1876b42814c0872fa001622c818a6f0000d36ba149b1ac005aa584f5842fa000de168ab5826ae60b2fa9d42384a0961afd6b6105422c47a9611bda161abfdf07ce389680009d55f2bfdf030069ac18e222be1a750009d56388a11783b06f68582314650cb135490166df531c713a80052aa5824ac518631863ac118bc7163800df0bbd4b08b8ec3294c0498e89d400293a3526825a944ea5f4166df58a30c630c7582315638ba4d31e171b229a02584d45447e1c58997d00021850eff,
0x18c31f476b7583a435d0c572aa59910a07182e843a3f4d30c22a568d23aeeb563dad8e94000961353414c45447e1c443b2a178c4dca80052cc8843a3ff920a934d23860b8dc6000df0df86eac3610dd5ba800582b2069b7e000314656dac7e34a0f4719a0b0c0000e04c8fd251774ea000bea75586b17d815beea7885d0d98781c532c861b4c7c4d51b6542814ba4206a89c3017d000b23d870919c363d62c46c6c084b09a63f1385e43c0e28fc1aa674fb1521848aaf456cad800608c8a8d852140a616208716499be4b02001be161b026eab22430da5860005e0c187910c38b750000393ab7558a99627177174b23e4a75000c6e8d852689dd45b0dc608dd4002c4590359a20001a7b85ae855590c6c0068ed605f7486b15deb14618c618ec5c4b09a5314918d8ba90c99e3c0da65421d1fc54ad1a47594f22dc5b5dd17d00000d645531e26f02905718b545b1835429d0f16e2fe4a9c93ea978f18cabd631,
0x79c24de88006fcf0b848b68e92938c0e3358e25e7800262b17d831b604366430da65423c49a98604001647b0e12361d65bd60422c4d2b760400048f161aaca9d600019c33d647096360018dbc2758b23ba93116d07898800183c245b27083ceb00049a2fa11c25fad432a66548a075956aae02952cf3cb31e279cb15e897d000f3d628c318cef5e78007a234f803cf79e00160bbd1baf44000c21867cc070268bddb44f24a79e0010a052758ed562bceeeaf2dd600019c35ddebce0009e7d80314736d181ed57974a8f0cb73934c9e58003586b665bcb000f09de8d376aed4000ddf60b19e1000608c8b6abbd00034b70a6e4f3f5c188b1f608e44130976a001e635ae00c88630ca58ceb00017dab49d6ae37558ae97d838c17433c6cac18781c51fa6572ac8850454ad15aab63a6278dfcd6b872fa002bd14d701418bf9ad7758f4f0ba6000b23d870919c361cac71644e306ac4b0551345951e146e30000c3,
0x31905291526a524d0600e2b0462fc98149a63c395644b8d71800df05a1e8ac3813e778c168001072ad55c582b0d618008c7072430c861036a0e00059032fb6c1c000334690d359030539bd1000a4549d1a0c01c5ba9682d0002a8d5576aaf95f8c01a6f460e01dab55737c37e593c61da8004df54231e701b43c5f48dc1bab060e0688620837c6fade88360e00058c2e964ad4a3018038c44f1deae0e0004e0ca810824e2afa4002918e01c45b314176369353d1001562aba91526a50388822faed42e064de807907868dffcfd628c318d152683bd76a001187b581e039068600d102de60c5582ed40016803b56aae6f86fcb0cbe800de8d75180c090c3206d31e2d0003029002d015c2ce34d17abb59e35d19abf5a97dd738df1cb6f266c082384bf5a8644588f76ab15e71660520c7a32390e2569ef900000f09da82977a348b33b5000c0aad55c79eb17d831b583c246c3acb7af444589a56ec08002b2,
0xd95f2de4288276e23730f26360009993766a394739c675cc08003d37b41c563800aa2b0eaad57ab0af8600d3a321c68c0ba176b756381d03dbe1840dc8261a20bac3001047380607d23716f2c7000a4549a940ca1c4415196ba2c4602be588b0c0e81e51eb0c007b304009012a180d11c8630c74f6b0c001680ae166a9e34d17abb59a0f42154407635d19abf5aac358ab1f5ce37c72dbc99b022d00024d05a58fec18db7505956aae1661b0b05c60ba5b746038a3f594e55de8b2141152b42698f15e8a6d2b2fee00d6d2a3c2ee963800417ec18d86052feac503bd6ea000618c618fa3b58690d62b1ead3a5ab8b1c0020b62e183d5ac7001be1e8ac7d72b0de136f60822d4b86083cdfb6d2c300126971a0b0c0b1de1304f56b1c0055a6eb57171800416b1c307ab58e001daa094140383416857eb14618c618eb8e1255aab8b0462f1c838a604508f77a5a00046383831062ac890d09000323e3823d4c41c,
0x60a003e7c0cefc30c6330460a00149ac703d3e181000636dd505c639f0a5d4cc73d2fda047e982aa084112420e28e4aa800424c09648bb178555820dcf6059818a3949a1c5ee15a762718e51b86a0554000cd1a486f4d1f31e20c68e69c472936da15a6122e74e9992b0555d39c769e55400219f9ec08694143e630418a4e06aa09810002d013c2db0557f561c6551aab55d48a930e21968cbb579003a0781d0402dd627b32d00010c28f03c0841106858a31863a7b790000613cc0d0b105ba0d01d03dda8004128296380e0d0b14618c6636ef447891126a5c32fc758902c5d38c000b0d04a0a58e038346f8636dd582abe1810418280005956aae1f38e2dd40008a116a5c32bd57b81c58d8008c7da18db020caf55ee07160a00109297533eaf0288f608318640ca1b9203e748660a201eab02762728e31b86a0c08000c218634869bcc0cb1ca3a8961408494ce3ff9e2091da92d3db0f4fec5d41b1d816a1,
0x2d000058b5d8fc554006d1e874e49294d00000401cec443b47a19002d01383486b42003907da92aa16ea9e8bd67547466b5605269822c56eb56aae02c0b5ec0b31e21b0b05caa955241c51fbce1411c7e4c0c8a95a0592698f15e8a6d2b2ff2e8d652a3c2ee82d00018631863e8e0b4e942cac1d2013862b95524c14388a047ea5fe4bde4d31523c6911475e8e13300b40027c297533eac503ce60bdd5e5b7500030c630c7644c14006f86ea82e7c05252feac50305784c10699f3062c0d1cdb4608001e630418c32963305001a3f5cb057180b2ad68e6df570b330258a78bd82c11b0f3845c9356eeb18100041718c293d57b81c5c6000df0f09baa0b8c7078292440e2f558100060455582abf58a30c630c777a22845b1b52e181918c55825540008f122f5838aac60a0037c1556eb18e7c29711ec14108224881c51d9550000b2ad55c3e6b05657186ea00231cf852e22c47b05592f09821f30628efe55b4,
0x4f6808000b6f40e300024403a08120e3cb58c918c1e2900c60003d2baa1beea2be57ef585b8bae180a28c84ff55e3963068df419150028000e32a3dc669752552aa6b921a03020303a0ad0806b0c8dd69e9b4b8b340aaabfba9759e65d78fd72ee75cf682d08e09c1000a75ea87b6ea000f8935273e0deb5180d6d28720e56ead2da5800493bf9eb5180d7c6dbaa9c53a1edc673a16e2ee2438c000f7c30064406f700eb8c00023aeadd4f6aaf9ba800f00495820009d8884a6d47b8d526e4968a7211022d3a6081bc383f32d00029e25cf28b92ac55760812825aa556022044b304480781822c952c10003046ea89c0e6ec1643218130400013026c9256022044b308523224c49c1b4dd40001b0388d5980001662da140c860489c2604d924ac0444981b52718200004009012a7c6040026794da764943706f0e08f29edc5f067c552aa60d018101cd054e1ac3215557f752eb5d77991fae5dceb9ed05a11c1,
0x184310629684a616aad4d026757ab05632342e69013866a6f4e1ccba6055cb51837515967a16daceecc2d0006f74c8c29f03f4f148d00042885537a7a5141102d2022bc2c5720b92355a2861fa3f93bc2d0002664e265d302ae60cc63351c8ea27a5132054088d11a000ec4999386f6cd472350750409720002bc70ce53562bc002394741728080002605a5a0b400057d0405b9c1001ecfe7bcc589218b40000b54e017551b17742fd553aab63ae95fb2d00240517b0514e42004408b4e8e086e0de8b814000902971721c1aaf560e08000ec5ecbd800b2c4340f02b7e82211204a562704003040dc1bc3822ea76704395187ac1ac1420253a1ed4e06871880f28669471947359e02724d5a534268e3f014000002024055903e36455f2bf16e2eca88b61b898501000e360a14e29d0d01edc620209fd6814000a322dd5f20214ac610100003a079023750c8e30002024078f03032c408788c0b8c58bcbc110b9,
0xc41a03629966e228459174160740f51d4321395f2430e34605d1170001903529a57c26c8b84f5305784991a8140740f3ea22e000678d11a6ca0af000177d69010bddaaca88d0005521c5ead1803a2e90ad1d04245c002090c41a03629966e16905d5aabd34099d60ac445d48c9a0e22591fc540b40004508b22e4682786555445c0029858224fe4ad6813f3c8d0000e2f5a8c091405b56dd91a09c8648b8b2e2c2f7a686558245c002df170b058d80e04c45d1f2551104e19a9c266c45c001171734809c3351c870e65d302ae60dd414b9e85b281117000a684db2b1762f15f2c109e197e7a197aa0391f1171734809c3351c870e65d302aeea0a59839e85b28111a000dee9916d30a7e9b33b978a45c8b8000c81a94d09713616845291a34b1c278717988c11ffb54513420505a0001688d05a000aa427a30f6b025e62c118a32a4691a0001c4433d5a30039016d547dd36ca32b1768c02785a0b40015f230,
0x1233248b800a302dc5dfb5116a4a2455cab5997aca020001c507d502be5dde951817646a39ca30c84dd06f0c01c088c611a0001c76ab2aa304685b6f80402f61891a0006f68c8b7a3056924be00da4dd9a9b966620bac81d536235221bd0001c6c5d18b1c2dc5d9f1266b743220d01c6f4bba3d31808848f40e184de51cf02346f40006d586a684308831808ba032b37a000b404f37a70964ad4a31b54ad0b6386a5c3220d53003849a6b1b49b01151d65435cb4000105d640eed311a910e18000424e0ad3359ce5680075af92708000712bf4605df5a17bc636ab2a37a000b41bd7c34645b8c0a307083220d03af6e053812d00014ba997bf6d03688bccaf6c0ea9b11a910e10000e33b0de80e41a1743229252e22cde8000bb57106d5a01d18cb41bd55222f66f592d000038d1816e2ea09822318220bb86d5346f40023d47c244c600052ea677d06d11f2467811a7bfd64ad1680001c4bbb2ba302ec8d000,
0xe385a00010e58cb205d1170001682b8590b754f45b3241f5443168c416a56ad55e9a04ceb056258245e4d0965311511f871a304384385a00022845a99d1ea6347093e12439652d6a301c76a8b616499407493839ec28ea44270cd68e26936d3026195722e0005e0bde31b559510e00016ac5dd0bf563ae95fb22ea454987121c13827a941045a107864461ed50680e81a5f6386d516c9ac5926c045cfe2a568622e0e839762934a82d0002fa9ac640c91b49b0116ff6545f4000600d0cdce109b235bd11840a2bc5a00001e9a1cfe2a11a0014648720f0d01b1f0021432438000640d4a504111a41a0380e8202d0084dc8b717c3037ff3f7bb0362a3114d63693632a1ae43a380b27066edc110e000af9627b3372001212497c01b44d9ba4602dcaf40a2d00003406c7baf801091a001640f8933b2245d0786b57c5a0de84f234808ad24926ecd4e1fb55930376ab333766e54c86441a0385b26b1b49b011246,
0xe270d8c1772ec1254ca9a10cc6d8888a58f62ec71f1266d9b6ac9f34038d9a976001104beb7b04b0c5b300042687a9cac71154e32fb666f7b563a7401b80c62100e476b1c0031316c3723a37b001cea747d62fad980010e5902dc5d0bb63622845b06651b545b6f88636501031b000a56ae55a47318d8d82204b0c796b2a6563718d80043c0c53a72d654cafe7a6e1b8c6c002c322ec458d88a5305dae85d2ba8af8af1ba627104be9bdab956812a668623686e32a2ec00109e5f2ec578dd31337b5706e55a4ccca86d17600022d88b1b00011c35a1b630000bbac7ba174aea2be5c9d000f022472c440021343cb1d727400520c51cac7000c39898d35c8000678d961cb58002302ede856380021c8090100011e24d4c2c3000b1bad0ba4361ad642020001883406c532cdc2588a1165dd4c29a10c45cde9ba57cb20b41c3000c4cbeb7e37a0006ced58e46e800310626358be800e753a0b4176000314650cb,
0x17db57a002948461d32bb52675a09e3856ff42cedd29348f1c7f00079cb18b40fe6443713282c48499a8d85d584f15da8b21fc00069f6f01c911e2b31270575bfb851fc3f800133278dfdc2b871fef1400527b04cc49c165ad55b1da80019c35d913a5000b59633a5b17638f893337dd000f0224726f80030e621104110251a234d13a2a72a2c93580e4884e1989be52a1750c1be00023631a96ab5571d40006202c93f9be01c0b198a167b6174df000426879d2f400520c51cba5000c3a208d11a6ca86576f05890bd54786624e0aeb856fe3f9d2800662cd4813466a0691988008e727e519a072a001182c7f42e30000620d01b14cb3758612c4508b530a688b89b386b1d8895e37ae0ac5d8e3e24ccad520488375958da03a998de80052f97caf168637651958d51b499407323486911330d79a04cd34d1c270cd6619b698055dc10008e51d06bb1b000b05630cf6220015f2c82d0b1c001ba57dc00e1800,
0x48ee500032a656371b60001a59899880052aea02e55cd3d569212aa30fa974fea8d9b5a163e5f79c67b381be37c002c59f1b1cb1c0021ecbee94cf2676b4994070314866f8000d1d40c7350ea9d47aa8cf00057cb21c608ae00314653232d0003dafc95905740000310422cc0295718ea02e55cd2fa7b61d5aeb2aa91ce98d3fb14c3ecd3e363ac5edf063d009743dd41b1f50eca620309444784ca4b80003916f8b22269ad41b1c9769cd43b2b4eecb5104ed9d99ea53404ec92e000b0c8b95d53070c46ac71fc5a2c5dd0b1d74aea1f12666f8ad2494880389bb356d838c73b897282d935a6c1b4ca81151d1ae3f80031088208812a4348f4740e8cf26fd31330b29466f80021ecbe5a0678d7646ca86d2661ab56aae3112d000163472a3a0a4188b62d09953380e78dda0b400037c3fac5d8e3e24ccad2424880747f000116e31d41be104a6c7f58bb1c7c49995aeb29100e95d00084d0f65f79cb18b40fe,
0x8e19c2ad55c58232c87000627104c07432ed52cd057a276d5a648da4d4685bd9760008791bd1a01c0b1861760002e85d90e60cca36ab6cdf003a18a37040438002be5908c03270021c89d89c4104a8dc07035db45a00015a2d0b59726d58e1d0065ac6092a56ae55a47208818a1e2b40005d90e22e1254ad5cab48e4b47400440c50f168000cadb60d3862095ad51a2d00015f2c84601938010e19489ddeb138820951bbd101c568000600d01b19b91712e70d89c416f6df93523101c8dc6e82204aca86d2300c889497000baba3cbb1bd6303f824a995344b847891b7a5777f9681145696002937ca2f380fe0008ab6f821040911600000520c533a8b00034dc09be000a5545d5aab85a0002be5908c1c6064115753800ca44f74a905d0580878188354d85680012e2d0574df08a136578ad740ce007814a1e25c000af3946ccb1c9995a4894800e8204cc36995b6c1bb0c4ad00043d97caf36c1b49981482a,
0x62c18412392b4000b415a1045e6ad01d03d5714aa31092f3a8e95a000908c382104891e76c54ad067933267a36d686d4701653a6181b1f0852295d2a3cc5e5dd17900033c68d1d092c194ae9ed87a7f62ea0d8fa876519ed51a950c00e4d69b059288ec26780021e47f4698282a30ed68688c26543213595a01c9a4ad00061d1056b0d11a6ca8ad54b464680b400043c8fe8d031190328152424fea001a95a00012c5b8ba177ed48020209215c4109763c3f94ad5c629569210c84729d010831dbe400002be5908c02e064f93c00628ca44ec091fe3e4d3909de8971368a2b456a25d5b09700020f6089db8336c6ddab92e0001803406c66e45c4b89b25c70c923112bc5688d2661b4ca9958dd2480004da3fa3432a2a15e6553406d4862b40015f2c8460314652d2a4041c8d4ed0484900023fc7c9a134eeb8a95a198c30ad55e8db384ad941cf4107adb419b112420e0003888825c568b40972bc438bb6d5,
0x44a89d222450d84e19a89a6362d5b60d55886d934b231aed40abcc320e001d4102248001a23cf0a441c007ce44e1899b9020001c4bb90020422cdd313262f3ead55c2000016b2e458db5580f8720400164221200228be8b593e38871b35200001d417ddabe1d809000003f94984b528400430a1147bfede95d2044399710737c46b380fe00099d4582243c4680001e0528788700057cb2118064e003146522760487818e3e4d241c000600d01b19b9c313441d889be204078112672040011fbdaa34314656828a9482b46859a0999338daad4c786056cd0fa2745430f8b5b487771204e00abb48204001c1d072af3d0c19856d0ecc9410e000af96423018a3296952004241c8380021c490971002b425c4d95e235b5638670ab557065ac1200000af1762d05e6ad55c234468002664ce0946d32a656db2188dd2f20010f23fa340aa430da190ca8b40002b43676af408e032d6304952b572ad242ce034410a1e,
0x248002ad4d0ab84c40012e4c90f2218be180f3963265204f1498882531152b41d1f20354b72c20a4a559ba2706a908fa97f6c84b80029a1e24c46a95a26eb0ab4790eac7a616d2a3c2ed89880065ecd4d615a0004b8650cb77a3459512e000b198292e000b2094096135152b456aad84ba218bf1829940731f1aab10294d0eac56da71280002584d0c519432f476b037849029297d21ac748eb2cd19571e9b64d2e0c9d92e0004a13243c8862fc60a652044b8989d153020894000534a6c361d144ff38988001a0355d2ac40a546c15523105153ab34e25c000628cac66c15dee5a250000389778788df4700ed204904b128374c4d71aef248003803135deb8c94000248b59720cb58c490002c8e00315873134d034892000d1fae561e8e6de4cc8010000012d8c06c53241c001172509913280e2004908388a116a63b47ce44e6e83106c134c45c11000004c5e7d5aab84a0002c820e9940712411422d4bfce,
0x1fc0a911a34111f27f442816508480000c824347f000098137c2dcdb96b796e8d013c12831adf164b806bac213c0015f0bb1b5e611181d4cc278000010073b110ed1e8616b029071fc15c2cd53d17a4b576b3aa3a3349eafd6a4024d124140a6043a3f2bb152b456aad84a0dd09e1344c4df102886301330da63e1680068ed61a4358e91d658f48116837c999338c4ec2408000d35de4e9332671884edc1902000a60ad9684c89940710213c578ad55aab8c449709e001a3b4a6b0d6fa434aeb1d75a4759168c7a5d862f614d803934968000b05630c6ab95698b97600030c68bcc0a4b18656b62d0000c3a755c656c002c8250992218bf1829940712e1344c58f8d558856fab34e250003d310225c568e88d574c9a63c12e00090a8d8350c489cad0001403428d102f4c7449700018a32865e8ed606f029690d63a4759655c7a9a7b0ae35de4a0001172488fc9412e12c26a2a1be3744c5330da654db1320c8,
0x1fc1c9eb18b03a0ad1e87b7aa1910306c54c7c49c935694d1cda89e000d2d52aa60c41b0c201d0563f8323d6f06a9c988fe0003f839a3d7aa1ec7f000550aa83dcd047a6d07f000dfcf5a8c12a0d7c6cc581d03dc8b862c813c0027622129b51ee3549b920c03706f0e08f117539f067c5530620d861098aa80600018253908611022d3aa78970acf942000c11381a04009119fd513c18c3484b54b736e5f54fd02f07f48506000392bcc5823f8002234600a85d0bb4584347f0966502780004c09be144f5cd20572faa5e606012831bcc5be0c000798faa4098988610e8d481000bcc0c043087562ad45033020eb7eae650cd356916095ca39acf013521c2e85de6706000137c9ca466e4120c60368cc9bd7a1be6753fba36985188700019d9884d27f4584388380020eb7eae55a4593281809a060000610d0588cac440895622699822c21c96c838001102251a90200155eac09e44e0680e020049f551998c,
0x3c6d70c29fa7724380006b2508e1ea07ad2e4934c777d3228a366702480003fc6c1a6bdf381280008e1ea518dac1803d133c8ba5ce0a127ab91f4c77760b92b4c937f9e32fbf35ac989e8874d2c9f939c71ca6adb9871924000594b490e778ef9e092921c000c91fa6f84380052c13c5947f09e0006bcdc38e200000f19ea7783f8004d29a678c4f000b576b47a20b0d76bc181000b5bd37d09e106212360fe815befbed19b6a1680005a480a1e33bcc8d02682d000a2d6a08384fb5745d1805a004209457aa0b4001edbdc11441c0029352e2084f46c13c0003fe3050d1b317e2d0b5bd37d0fe5942de0890000030c69ac51fc0014bc731163463409e000a304546819e34d6285a001462d80300000a02d53805d546c5dd0bf554eaad8eba57ec180090145ec4f040088114218fe6092069d51e45c1c52e10d056567e123d112ae83684ce9151fb3d4da9e40af30280001b8f58fe0014e49286e0de27aa3d49,
0x197c002621d05aa08920000c19174ba1dc8fa6016e48d328e11c87a5ef0f7381240d689018edc59fd33bf0bc8d23f87f00057c32465a7a2480037128751b1b78b88b11c8e11c87aeee43a341e219a34cf9a73c7fa1b42e825f62890a06b7a213026be72708489bb562c2729c990e0001834be98d330f73810ec5b20f17e3021c0010913721d6a418edc59fdf8268bc1fd1a50bf4c270491a7b50366e4cd1b4020643800162392e4c9200057d1b3f38a2197c00268fe51e85c9c356394e40ab90e0003f8b296d9a478dae0fe0003f8873bc77cf04948fe000760fd36d21c00104a0a01c1a02d6eedc4a1e36a8ddf022c47124f55d641a987eee4384146c0d682c9405a00018241d19180befa67b35964a0003d430e1834bc83a33a605fe994249e864abe0d76a48710e0018c317e2d24882c30697d308674caf74259c0870805f0306080cb2480011c23987a6c01887adb8b3fbf0bc20027ba603549e288874d2,
0x8e1adb092a26f91723e485efb573815a0f3465ef09017e490238002bd21b382f711592323e455f44c4342130903115fac11ac4c4002be8d84397b88a25c1a17d21318bce8af00050e8a4ae800dc4a1e36f172b7a674c0d3d2e4a9e88488d82090986851a56c0015a11792146e470921a322a13090b346eac12b60017be7021c11c2536126ea3440924f2632e0815a000be3840844844e1ab77f1ec3ddc9924000afa3607f10632f80638924438000fe426c602462dd0487b17e85c61a1a4190e01c5189215a57dce8612fa1963f8000d357f1b46122938abeba00311168e4ad00057cb4b9d0ca29a00137ac126212773acd1903755f924001b8943c6d6fcf46340d6115114870000d0438071461fc4a8989e22504907f000c8ba5c7f647d31b57246995ee3f80007a0f68f4a30008d04b94346c90d9c0452fa188afc60411090b046b13100025c4da8d25c0002386b4284a8000cf1a6b149400057c3097d0c9,
0x592a30e0faac5b8c31792e0011b0a687f7b6490003d37a822e350c319eaf87f0008151a02d0f48d42e45d2cd8d82644d87ff2504427ac151c217e485a00020845a861e8001e9db011647d66c6a1721680053805c0b80000126616823dabb5b49c7a1652556bc7f12425c34c940688da84c2484f2b626f7da9a10a11c0029552c214ad80057d1b09887f10430dedc6a29a12497000b6127c920cf1a23889419f71e490002be8d84c51c32e1448e5ca8d02da9a864cd5248002340fe263218920da2b4b049704959a3215f8dd1fc0016192e50c4b80004c09ab2c642d12b40023612e0921a10994d26200098a8650e26c92000b6099a4f8e21fca1a366701b499cb6b951308f26a8911fc0004b89925c67d998fe001bb8ae8fe2b603823e99d31a5c9510e19e344699280d0afe368790f61f909848184920481c58d222d7d6d51b7d649c2891090a43221d26ee3cddb5608e0015f46c21c1fc617aa5f443800131,
0xd0423b42e864da4ddc7b8b1fef1cbb00018432d7d179000851ed8640f3e4de64102ec0015f0c2588be8330cb5905a000468235b54b40f42f31b04c89b0ffc5fc926f822123b607a164b06cd1372edb7d2328b1786269791a0011a8bb1760012186d6e70f62284a286b35e483f937823324d24b22f20015f46c0fe26c6359af244de088484e0a3842938997dfcd217600100201c68dac600799332344680011a23f6c1336e70f6518077172d0000b411a0921a10994d234002436701b45696096859a1b109e2dd058bf42e30d0c9c09c39126e9b4622fa129120b400017a3206eafedc403932968000afa360971331a8630c759a134362135838b7410c5c5fa17186865f41e8452702708fd231372342f1c891a00018909e2d9078bf180fe000824310680d882c3585a1fc578678d11a71a84088225db557f07b5f4a30330c2812c454808417aca82d00057d1b0410c38d4578000cf1a345a3508259ea1b7a3cc,
0x190ccdc90f21f600104a0b0601a03586c0b44b8af05a000b2966c682fe2e63505a001bb82d12a2343ec246d521c33c688d35fc1e43d87edc48a77e9375f430896a4805a2dce084f120490343fc109324d24b2090002351c210421148124000afa3615e2d01a03d87f10430d09f9221d4c8dd9a4960438001d93d938487000248438678d11a63d235068426bf024079d0426f42e865202118e0480011b08715e0921fca6bda21c000920cf1a25d82486842612341289d0a20042085d0cf9c9c44826ee3cddb56248001679760981e920a891005d8001242bc124920001f7b548fdb025a1eca300ee2e3ec002fadcfdb059ee201c9ac968001f65e4bf8cf1a234e35068426bf34107bd0bb884de8638ab2d4626d05a190968fb00022c4ba862fe0015f46c2d01ec4b8c2186518072c40ccbf1e89790008e11c82e0f45a0678d11a65db6f831e80be8616fd26ee3ccf9bb7163ed9d8fb000b3e3504c58c5e633976,
0x11bd64781041c26c99f0470000a2d46d66fa3cc170010064cc23828001d0c238570b216f1a68bc6ba331b68d0b43cb77214d2fa6114e995ec12023800b5669479000c5bd4b17e300b400029645dacf08176472679217bed5ce0d1031a8db651409c38d7246cc2400008e3f8245aba4f6b4b2daf0b44a87d8f221c33c688f40d084c278492b65fd83083109bec2380059f1ab6b04c1024cc7a2c6512cdc42213d05a15844a3d0c4dc6526d1e8000af10e21c002d849f23433c688e21c6e55c78f233f1a8bfa38144a199b08e1e40015f46c21c30861ac40cd1a850f00883354b691a0011a0bf8fb23521b380da2b4b04922672db35497049dbeb346446751624d486ff1f6001472c310021042a3f8a84b8000ba17ab36390492480015f46c26243841c6a18ca5c262cd0d8a3842a13d05a174341e4e0468000490d084ca690e0016c01826693e388718fbce03693396d72a2604ca3c50d354488fb000afa3a899,
0xb96410681e2094a0c642b110c2239549620800160adf09a321701040001b837a2e1fc0018206e0de8b8794d058ea98342a70d6810320fbb977c2e75f1b9f7c87a5180e70095406c2aaafeea5fcbad7f6ebdfe9f23c80047d8fcf307d80016f72ef82beb9d7c6e7dd4be57f2eb5fdbaf7fa7c8f40004d49b783474f5e8c0680f6d28732041e41b0e40f4ac55815386b0c8f315f0ba8083ed610f20003d3978fb4f82e45eac10cab087a0001642ce630fb000b36020b91e80014eaa30d622aeab43ba85115f0b7176e7079000aa3bfaaa8f0a73d239084008bd1690d3a7c21b92e6f816aafeac55756221b92ac8e19104780007af461820450d01bf8671b409ce9478640caa7960e0dc1c3c0000486081b837847a8f525172031e07c5531840c0a943923a0f6a742380026a4dbc1bd74b21883db4a364a75a188a1e00037f6e2ed0f5cc229d58e4d8238470014e69d10d090001ebb0408a1b83787b30880d4e88a,
0xa8f71af5d49b937b87853d36934163dc5e5ea98342a70d6810320fb2aa9b07a0a5001463d14d058ea714f0680d6810320f41f63c000002dfc8ba8c7a2e19c6e682c7538a783473a408858320a50001218206e0de3f901e50cd3947358f2a8f71af5d49b937b8528723687c55306054a12000518f4478163a395381783006240ca75ba87b408294f11281e030866abf14a0018d3251423d035aac1e000052f2ff1c9ed628b914a0012ec057ec2e45da5e1e0297bf3b12866e0e334614a0037f518f45c6cf02c74848e54e05e0c01894eb750f6810528f03c44a39d3296582855606b57df1c640c94f83c8003211e1cbfc727b58a2e4780004bb014c08b9190350cc95645e3c00004703d56b04d5cabd82c78547b8d7aea4f67b937b8795390881147f521a754f12e23a16a2d886d4da9e4102190219c3431702c4467002380054c8b84610d001734815cb5be2c93e0bd58213026de62040015fd58e4b55d535cd,
0xc580190f0152eec4f8df4ae743c800212cb618036292134c4ea05248f150aa241b2db3bcb705a00075f770470ae1642de34d178d746636d1a8a42d1eec8ba5f23e980a59234ca195ec0557b84858cb086b0470003676e04800011c2421309da0b42e8643c054792412fe918238001e43ed20449895d66230d71e4000528f21f6000340481f69012407aeb23ca3528a205a0b42e868951246b8480008490a0642040003f0a513e3c92089851a8fddb84f124a387d8001203c51fbda144139430f20009092489814a0003048342412000079c618bf16a124261a32d8600d88503595d8da1914688b8d0d742380005000803808a700baa8d8bba17e87981f04754eaad8eba57ecbd84709156aae01e0562969c8400881147f481a748b838a5c1e03d3e12ba099d22a3dc6ecf726a6d4f1e4b1d5886944c10cacf54c5c4081400010c2211f0f40004d89cb3e6aa68c7900010e2251f0f000008d8206e0de3fa9d8a5,
0x1d03aa97a3e3c84479aeb63ed25fab60ab5a268f200022c46310e763ec003f801dbe23e0b9175e684bf3b4fa3c8002910b43ed0984e09e45c790b6a421dc822921156502d00010c21f7d9170002db7c00e833d3d1805dc104100006820813827ac32ee4236c298116a4ba30fb1f60038df5a210000300621f68777c00e1f60010965b0c01b10a2922041ac4508bf3e45d5fbcc18c9ec82088112268bba54bd042082000162d7608917000afc6190817548c0aa1621a45c840008f24206293427fce0fd535210001cb39bec6420840001755038dd239764389993a70ecf0771170015120d90e000594b616d766ee88f3792564340010421a055620b3a463ec431040002e867c118f82c4868004a2a3c071040001d03a891e556ec790680b41382797762645c2d00042596c2d0600d8851492bf58a3ec35888112318bbbac6ce4ee994cb3f471a9a85a000c4e925408f150aa241b2da5ba778fb00084c2704f,
0xf4241ea89e5a22ee90035270b4ba63925f6289ab1c92080005c8bd59fdf85d8f51983413f0314336a4caee513c278001001e4e39c839320a3d4001ca67ad407a8f2000bec2d0a21a0a09d71ca2c8d5c4f0002002782d00005145aa3550ab38b319e441e3522a955beceffe00555ab157ab10c218755eb03da0dc1c6a6d4f08e034079ff802960658f20227f8218660b54dd1c887f4211c002134e7048342c63c41987900042811c081ff0881ac2d5374722194a04700084c238470014d8b78f100011e9b85a084118ff40101c11c00292a72168004ec442cdcff00e8241083229308e000788280080140353600400e9bf43a72ff80594f08fbfb68f30a7db776a85ad1615c2c85bd183cb1684ec5f8c7191172ee421898b316db614c6fb4ddd3c4ba920a4b10140006271f0af8fb0008510ca1b02a14830062f3e3ca8f2a31102254c3a91f692c3b077a3e36a268c68c43c80008b11da3f473ce4f22e96b0fb,
0xa361ebbbed52342428d1c5b64468002b30d01ac8d10418633d6611a000b3fbf0bb178330682cc192bec51356394eb8820000bc1884f23646ef4e8d00e326ac38b8984708e43d0a2eee31d6792e176befd983520885c4f00087b0f86612e0004211c23913c1e8482a457864fbb8a2daaad08d6e6208c146cc10091e4d65afb2c3d30b139313c00167f7e1762f17d8cce984019e962720e4c879040004104f19313c0004508b5722604ca3a01c0b51f3f10624236af6c210000842fae99ecd65908001704242cfe98420002384721e848777daa4688409e1722f567f7e1764a00702da48371416e5b520c54289e0008589233b67ad008192800055ce53902480021ee5f19c3416791a0004205c8bd13c03816acf1774906e282dcb6a418a8513c00168d201764e169392366725a79080002e45e89e59f493bf0bb1ea7cc18a1a00af64c9ee6394e4cb089e00082a8c03001c47c8208a116ae51d0982080011c239,
0x1adc206041090c310ac8002aabf7840d92ac0008d2f75fdddc3d24c05a334690d3e11e4d3991a001b54aaf082343656791a0002fc65c102aa0017c7081a24680074020831c6c70817e9b882000827d005ff082080004f21442a4e0ca91a2088d91bbd3a34038c9f1706a2584c7b329a30c8407ab66bf19f9bec7e7cd410c82c6e484f00059b200a680018e32465a7a504c9869131000be57d0c72100004508b209b57b6104000410341315f4bf8668d659b044602ce2101995a09047a0d7a67b3596410002a45781284c23a5980b640108000420821315f4bf8668d659c1995a09047a0d7a67b3596410001315762404923d01c0d51dfd88202fd292fd0900c4988001302651d5c105bd33d9acb262000359045f4bf8668d659bb946e2ce4f40b41aa3a47a2404c3ae394d588200025cb3d7c8cc1a9d301aa3d1209988210400031c6cacc25c00167af95f9df882066178b346a2b5132371ab1ca75c41000238,
0xcf011cc618c001698bcdb92f2003089883100030891022000308999c44664006113199dcc6000c23880cc800c239d8c6000c2262f1198b0018471098b001844c3e1530e00308e1330e002a855230a002a8600306002b456a302002b4575300002b45692fe002d36d62f6002d35b72f2000376592ec000376302de0003754c2d0002d35a72b60001b5f42b20029b5382ac0029b5372340004f07f1005750a9382345668d1565fc57b8479382256c650d25f41e84a2e75602f17163f05a9504b0ff36ee8470b971c2001a63546ae3fc7f8002b0d4c7c1b7740594002d272472daa35721e43c000c01a7044af00018431062f081809bcad80018e32f6a9561022597f95b0d092fa06701a2aec4a38f2b0d35ac3521fa55800215a36468342b37d0204ab2feeee1e92602d06a7cc18a512340002f0622345668d2b07ca03b8b8942b6bf97d0c5f67c201af4f2ba000638cb59fc23380d12b60004508b2acbf97d0cd
]
private def chunks_g0_6 : List Nat := [
0x2503c9c838e20bd00a60f20006e0790f2000f5494193250001c7390726414828000bc18aaede359eb42b0de55f158cb50bb1ea2344eab01ea0011d23b0b43507a89213e8dd4e993a3a760abb90a5a5f080d2b2a0ce47a800676d00a81d8001460c9ca7a51594e69d8aceed0b50001eaa915a2bb326400b50a247b478cacb967e5407a80049f48c9c3513674acf19e59ad40cb516a0003d5ea9283263d40051c0b41680018534a00cc2800aa1544f3000aa1614f1000aa162cf0000aa1740eb800aa1760d180030668c01183001542ff9c8000006a3001000012a31c600151aa39c300151ae31c200151af59c100151af99c0001566f11bd001566cf9bc001566ad1b90018b32b1b60018b3411b20018b3529b1001913229b0001913619ac0015a0c0d6c302002b4180aec600005682ff5acbf8001e267aa89a50003c4cf5ff3460029b0f105c678005a62219d088000b4c6333c98c00169b39847220440005a6,
0xa0334690d30babd38dad82d40036a924e6a4a0272d053e17ca600043cb4c0af40250000638d88324900004f0a2a90790004260f81f9984240149b89e1e556aaf826055c5eae9285fc7cd668dc1ba599670c61903d4342822488d91b8985780d50b86613c000038482aa3d43412446c8de8d0961303257e1f359aaf1670dcb44a081a92800022845a3a5fa2484c2bb24800167ad031e3d51b23712c263d58ff2a0e38e60f500022845a3a476bf68e892131ead5dda2270491ab0f50002781302aab578b8b8f25eebf8f98f2000120aa8f51e43c8000f20f45191e1280d0a7d5999313ebf446d1a193478cab3a67e5407900000eb3d1e98f5f0235e9d1a19264e8f195674cfca81280008e91d8f246ef4e8d0c93267609406856627d7e1f359a3713b28217c588828f2000b3d6818f59a4a05f7404ec4915989f1b8bf09400020a588e528556627c6e2fc25000079068566238492fd1e400167ad031ebe0492b3,
0x298beba67b359647ed83ad2d4000580be5f7d33d9acb2980004f0391e47a0a61ca5fc5a802806b3453cfaad33e28780af4f593c304f0001adb68072fa8cc7d40003e07fbeb061f10008268c03007e47cb50ba3d65a8006d525c5a802806aefbbb687355a16789405eb70728002097a74601f08a116bf3bf2f90bc3346b2ce2d4000b514c39453c1811f3d2bdd7f1eb1a653000006a6e53ca78004134609703eefc1783429f3d200002826054825e9d18e2e0f81fefa394bdd7f1f3394000638cbefd8e02f0685667280016a3940f01f20943c01403015298bdd7f7770f581e8f0d21a7064f5f1701c3229025113e530001ca00a0189a1e95eebfbbb87a1a434cf5f1723ecd3c900eb609b93b1ee191482178154a227ce5000a43b48f70005a4b4c6e9eb001b54a67510bc1a14f9e9000138282a43d000104a387a9460180f20f447c2f062eeea902777e25c7280003d07e3c90480500c5317bafeeee1e94f2a3,
0x3e6b386b1f1001460239ca07c7a43d14601c8e11e3d60b285d523d80c42284b035262bd8d58bc17ab44d580059c34cd5ad335600150bd501c165058624207a4000520a8850e50000aa16d520625439851e23d01ca7d0b88a1282581a8ff3984a0150485f8540f9acd17ae38b500042811c98af60784a05e0bd5a24a0001051a7c8cb1b9325000166e701724148280013c1e43d87edc48a4072481205a81c994250be8e511fb60cd1d6db5a5273a6a9d913c000e51f14087a40314feb2809502240b8b3866d9c3940010e8500bab3b7d0c2448000628d51ac9e1020004128281f0500c5be8610c559c7a40000504c0b50483ee99ecd659ca0009236a9ca3d2018f894f493cd451759b828089404eb86b3866d9c2500001f21d0a0189676fa38a8080004fb6ca84f88004128281f0500a218b7d1e911632d671c53d20000282605a8250503e0a16906c862df4f5045fb35f272800213a320fadaef11448481302d,
0x25043c860bd44cb389400019a348699f32c6ead130000a618bd596600016d5e0623984a08280020a0981523a4761207a9572cc8982b9f156627d7cafc1ac3d4002cfefc3561f22600014829acfa38354b30005a0178342ce3e27cd7e09f56655c000550b685e8e13856827d7e1f31acbf44923706a3d429acd1b859864a821ea0010b2cf1ea350ec2821b855dc6b902a06b99c8f50007288280e46e8f51f09056815c2c85b42818a92219062121680d61bb2348280042e8e91dd1c20a898658d51adc246c2cf5f815c4fab420a0011304a0bc1a15a2ce5a627c615b3eea898002165a00c42422600016d5a09f404414628d65f8363849050008911b835e996b17b43c19ae2cd710520a0004809247abf41a848062949120000a61890b03157226024238120b3d1bf4c06a808005182d483c2a05941a0391ee612d40001f03f2d46ac1302a091df82985753e7c43d23c12cbf0f9acd17ab38b50004742597cafc,
0xe99ecd7b0cda36262259ab001460b507a28c0381aa3c7ac0f01e8540b2655521d841a6603129f1142504b51f1768c8161ab20a5a800285db8bf2d9acd1b88c8001052503899f9050008c4b520f0a81655096a0000f81f9d82d40391ba3d47cf64312320aeb384829f116aec515c119b670b5000435df8188484640002a85b5428c4001ca3d28bc0023a7aa1482a9ca2d45a8000b8179054ec00059d98c6c8480520b169ed9b52a7cb500000a4dcb503a07664c7aa1b0a81650c00e46e8f4a30905683d4001981ea1e8a300e4784a01555abc41211422f46032cec2fc3e6b346e8f5000259160573b1df8d6b893b0001672d00d07cd7e22c46000029de35a1797bf0cb7146a1c4a2f0001542da27458bf1140bf8243591400012c27d59a2c000bf17e88d13a7cd5e0ff2a0731c722800014c3155dbc6af167d5fbca2757c0bf824355138004718cf6b1ca1142504b21706a5989c2140b24c47fabc5ed0f0af105,
0x1ad92167052360a842ca0fc8c8bc9400000a01b68105001b547aed000c4e0b503a07664cab87a28c0391e03520a4c49421b0a88607a80017e32cec2338250f02a08d7ea4c4005254042768fbf72504a0000570b2b428f0d41b036569ef6470598951280001542da183304145fa33824414001ab20a0b0dc9bd09089d162281c8bf17e89d67eaf0a8723398e38828004704a04a0961c84c61e10520a0004508d4700b17c1bdbca1217ea2cbc66ac0022435655d0d8540b28600723747aad04815700055d0100e47c55c000550b66ad0c2b401c8dd1e89035600065f273b08cdc4b8a9503e9120004041282f2ce5a62fa0a8d14040010d2d0062121010004748ecab9d84670f8ab8002ae0c7a07215a655c000482ae55c000550b6ad0d580e46e8f4481ab0008e91dd1c13e8cd1223706a6ac160485f8335012cd46436d410dc35600029acf1a8a086e38d2a06a19ca02000808d59ab0002fc6ac154660011b835,
0x8edea8520a883c1f03f1ea0c7a02d317ab487a800a30120f8a9fefc1a07a8001ea4157f1280740ecc98fa0f45180723ce2e5a84a0354361510c035000660b30353563586eacd1a58fc1a80059c34cf982c5a61290a1ca0b348818a163560002a85b42f26691035358374d5835000bad760cd3580006e2821903506d28574e584b1b403560011c2f70587ccb50005f5db3bb9b019a358cc55fd93b20b51ac59c14829862aba6ad1b23a4795680733c5a0241fc09956a3e8aa74cf66b47d80fa000e387d1b37262ea430c47123e80021b0a81650c00e46e8f55a090360000b52ce0a66b0d5a3ad880b56874cb58b47d81ac000260b31ab0001542dab42d40391ba3d1205a800217474ad04c2bc9321886a2cd1b8a081aa3747a240b5000a300c08f9280f45180723c7ac0f02a05932aa91069980c4a7c4509412d2645d8bc2aecfc710ff2500009890c398b3913157000e4c8496371c7cc988005f5ddd188cd,
0x2cc7601f1ab3583e969ace36034ece1ab00013828210542150ec0005a7e742b8ba53ebe4459b0000098169e96c66b0000520c484150859356001f0d1907f6d7788a25541482a9ca04caa0458f523f6c1d696a0003d57d20459c336ce0f50002fee0ace19b6707a80006a0e4791e81ea0140313429e6acb56d523fd9bc95b066815c2cf6c0f49b93b6d81907ba902b813e0d40016a5fd830f58c01a69b86e2702d4000b571b3505a80059e2d414d4fdb82d40001e83f0ac6af6a91feccbfad859aed81e859a9e0a4b60d58002d5c6fc99a85fc3586e97d0f49c0fa8d253c1496c1ab00032f93aca712e28d41a8000b4169d36dade746c9335fd1ee55f4f35ae24b5000a300c0b311f1eabf8f58d32d43e81e03e41e3d4002cef3a14cb500007a0fd079660005987a87a478f581e03d1f4b4fce85316e36d3b7121ea000072377b2cc8b30fa0780f907966000b4fce8530ae2eb7929f116bf0b30001782f5688fa,
0x3cbe10d0c359e63cf88000c4a744508d4706f6f1af8bca7b80009e01c0741023d47cf64110f50c76a550bd40ccb38d62fa898b2fa00d05f62884bc3133094c9b9ab3b0000610cc5966b0002fae0fd0165afb14434142ba7f4e6ac0023a476f544f02204a6ae189ac0bab38680d2596bfa2609e000a91ecda94543d4161ac000660d5ace3606b0ec02a4341a14fed9356000161ac3b0001180ce19ea14d8000416f51ea8f512c26035db338aa91659be198a15d3961dc038bd39ac0001742f2a4f3b6a4d58000780f90d96a001beb907b35f43d40023b7aa088128650cca907d5a9df51317d0c45002e45d2d213c000cf13306b6aebbdadb5f6c01819393e0d4006ee13c0d43c87b0fdb891480e490240b50393288c47aed523f6c19a3adb6b4a4e74d53b20d4001ab00a018a7a49145d64d603f0aca82908521eb1246baf9408b407a800a406b07ac4a1ae3717ca0459d670d60000a570c272b5358001ebd18,
0x42c4019e949713c1ed630eab557eae9000008a1152d1176b34d651c0ccb48685a9e42bed42abc31fe7114000172a037284ab528b28ea2a0001783162bcd2664c621ac4b9ef1467ecfe16af29ac5f578ef162ae0fd017daccb52af04c0a24708a0001f10559ab362f70b5c1fa02cb50a351400d80b40013d15ae981684c7ab3e20028c0302cc47c7d1d80f45180723c7ac655011f141a174332ce44e078161f35fdd016986b7b00954f8968636ccec00042ac34120968636cd138000c4660f8ace35858c16230174b4cd80250d6f60f880042a8e0120962716ccd86645a6a0913ba78ee58cb180018632168392f4a89c0029d5481ac4508d471be8162f83e6bf864c5d98f318b2202000660f71f10cd6881082427085947a2c44cb345ca805f8808160c85962ec6e2853e2002d99ac505991127a5724e9c64226000b31690c844800166c1129a2dc5cacbdf4bf3a67a51b8e9d0100053aa903406b114235ea6fa,
0xeef57c62280abab346305a000586ad05a358beb83f4059663d667210b4000d855dcd357d7bf07e80b30257210b4168002cd4546c000161358beb83f405963417daccb52af142f9c2c20013d15a176890251f159a8a8b08003304000701d0408f51f0222fa6acb0a7a59c178312d07e26c21e896678515c4c4c5f5ecc800001722ebcead1b523515e0a25f66c0000fa8845f4658d67132a0a297d0006ad191615f5c1e54145712584001ac5f5c1fa02fb144b32d4f2126eaf0d59ab0009e91915a176bed120a2b52af0312cda362e57c8972c20011d23b450088129002c21790b21a87c6b1c51af67a525c4c4ceef57eaed5af66400002cea4a3ccc99b0358bea8e707e80b2d69da9e423417d97e054e9fce161579b80b08000bc18a92a1a5a1e745c8bab52b455e17e131ddc6c28250a350152fb1448e10d0001f50f8628d55968a00022887c6b1c5232200b34a2389188a00631000009eba615a4640002f0f3,
0x4358fe0906629a8e00f0d04e2bdc6c1000008610d86632acfca6a38674540d58001142515814d000660800210485341659f2c26acf9afee81c1d65a851a0400002cd3e21990b04a3568694043f1726ac000d42b486800412847d00602fe3560011c5501142504b100270ac0310664288582514d44c5340027a29ab30ad0da29a0010e5a22007c40f5e2bcb78cd59000006c15809413abe0f88001142357c1b000063d6595a186b3c344584586ac0005eb42866d199567e5419d1610008558685e129eac800002001680701d0408f51f0222fa6ae189615f5d33d9acb0b4000d59b03588c8d58005f52a0a2c4c7126c0001b03586ac730e75f5c1fa02cb1a0bec515215996a542abb57827d7c8b9725e9cd58004f48c8ad0bb5f6890515a957818d66d1b172be44b9b00008611d23b4500881285a8625857d2feeef57cd62ce1b8b46aed5ae98168000d8e80b416984a2c20003305a87c6b1c5232ab4511c4f07,
0x3c008829054394b3b8d2190ae7cd4f82a059b64a60000b40e4ca5180605981f11f2981e43d87edc40741023c7ae660802fa68e515a10902b413b7d0f50444211c88b0b40015dbd80442897df402b4000791e82985300003c07c83c1f000df43e8a607a5a62dc5d0bb478b44642764e80786e2385f8258a600000a01a9b80b0160028c0302cc47f7d0fa5a62dc5d0bb5a23213a0224768f80714c000414b505a0f21ec3f6e203a0828ca3c7c20feda9501445317d10023f6c1d685a000a95578902a0003a67b3596400001d807664c2d6d5e2e038a376c0b40002d07a28c0391e1002b407aad59f0585850d99567e5419d55f12d574b1b8a1f4b382d000b666b37b6642c6000b0963f263e8d59acc7e9c467161000b35c50dd2a12b0d580059c8c0d60ce19e9f8b1800470258a695a430174b1f9382f6ce0895a000b3913963000188cc21432a56bc9c11b666b31f95a000b38d61632b4000d5900f263ea1f95a,
0x5685304f9633310c46916159c4a00014c42ab38af0cd270b4d7a8a25f3c845c9375783fdc91cb2980002b85943255c0023b0444a02905459c34d0cad30944a00028f5684a0940000aa16d5a12801c0751ea3e0445f4abb8928acf4a494900055c4f9612c6660af2f512f4846951b2ae0019c33c28a58c000532c22e85dacf2c20017a8a257818831ad2a42370b080029855caf157000bd4512535784dc7f9cc726424e5ad2172be466b8e2ae00029bf1a3a18c5c8ba5a4530002174308ea8e1e20420904f8cd1ac662c3216b0e12829d8859a371410d4250e26941cd9a3626c51280002e4ef9cd3a04a10a14ce78a17a015a131ddc940002980aa8ff0c144bd4a600050afb85115a298000ca9cf79a4a00051825059b6a8fa2981e8a300e478f582a05932aa91ec022e80834cc06253e2504b1571c4388000bbe81264ad00067e3fc710e2000730989310008c4a601d3948bd07aa10b25300023a476f54239c8,
0x4794645b9502002897d89e0002783d146478f58ca8f203a08101a381285344b25e0c76cd411be448278002021c40781655a1e43d433408048095ec06b40e3c80020d51ea7cf70f50002504b55faba3ca0402459d0185c9f35f83c800066b4409147a632b43c80016b3088347100013c074102034bc4017d0e253a61031bd7df43d4111c54722584f0001c4b2f7d05f0c62ed522fb0d76a4113d647222c512b91c4002261081168e47100026602c2d58dc05acec7e03d69ae35d0e20734601816607c47c7d0f20f61fb7101d040f5db19e90b40038d0f23d1bcc29f9d1e4000b50e20f21ec3f6e203af84cc22f32658c710005ec3881d993251b578b80e28ddb0710002983e89407a28c0391e1312925840f02139485c9400042c8642a16100012829ace5a634ca48000aa16d0b82104885829a2c4a42755e15a262cfc720ff262000a4928250001c4d2839b3475e6bd2980007d12801c0741023d47c72811157,
0x47e003536a7474000b3d464700029e53d46e002ae55d46c002b156346a002b9573468002d05a1466002e55cb464002efde0462002f7df0460002fb5f745e00313e284540033ee7e4500029cd3a44e0028b5a644c0033fe804480029fd404380009ad464340029fd41432002a1544430002a4d4a42e002b25664040029b5783e2002bcd7b3dc002be57d3d2002bfd803d0002c658d3c4002d591f3be0029b5ba3b0002de5be39e002e3dc8398002ecdda396002edddc356002eedde2fa002f65ed2d4002fa5f52c60030de1c2c20030ee1e2b4003126252980031262629200314e2a2620033d67b2500033d67c210002aede3abf7957c0f5001c202d15013c000418845fe16800035b177fc2d5aba2f6b499dafb611bcc9c9f06a0037705aa6d8631261aa300c0b303e23f8730f61f1f42787907a0f6519eb0597b008812aa44c02e45d26305880d690630b400118c080400951d8f20002783c87b0fdb880e820,
0x22200009fd50260005391114e00038f0863600009f916300005379214c0005476662e002d37936220001bf9706e0001c7640700000979861c0002075361a00064b9e6180029b5c560a00066d9c608000696605de00065f255c800049f2e5c60002df335c000034edf5be000fee113fa0004ac665ba0017ada65ac0017b5a65900017f5a658e0028356858c00050f5b58a00100e1140200101d36588000ffd593fe000275a95860003347a5840002ee08582000ff6113fc00100559400001e953658000047f4657e0017c5a657c0017bda655400020ed353c0029cedd52a002015365200017dda651e0017d5a651c0017cda651a0017eda65180017e5a651600053ee75140017fda651200285d6851000282d6850e00268da650c001e4d684fa00283d684f00026a5a64ea0026ada64e80026b5a64ba002865684b80026c5a64b6000380fe1fc00065e384b2002a80f34b0002d83ad48e0032be5848400341e84,
0x29c002d35ae6da002d359a6d8002d30476d00003e99632c000d4f74352002cf1c66ce0037775e6cc001e51816c4003caac0580002e37116ba0030899732e0029b7996b4003b70016b00029b0e26ae002d33c06ac0029b65d6aa000237d16a800302140280002d37176a4002ae0f56a2000371b4368002a315169e003b821a698002d34fc6960005f776690003b523868c002c671a6880001330b616000483ac678000637b06760029b370674002d33f2670000414bd66e0006ab7166c0004676b668002d376c66600008ef66640004a7266620003474766000020da465e0003905a3600001d03e07c0004a94d29a002d31b02cc0001d9660760005022c656002a110e21c0003f8f41e8000400f01e00004c1be37c0029b16b6500029b1843a20001318f31e0029b12524a002d31c538a0004e9d113a0005422d150000097bc0240005413026000037c81646000061606380003f9e43c80004c7ab34e000401a7,
0x696d2c000db690d20005a668ce70005a6688e5800559616c2c001c46eae540061b6fce50005b5efae44005b548e91c005703e27c40002a5debbc006113fe7fc006114008000061108ee4000550704e380061144c89800550702e30006166fadf4006166f8e28005ab468e100056d3b0760006443fe7fc00644400800006333fae08006333fce04006752204400061c646df800617c32df400618c34df0005b57dedec005adb5e8d0005714687c40056eade760001793b05e4001803e260000539234ce8006814488900061f2b4c8c005744688d00007163769963000004451010000fc450928000e04508b0002ac451ba847332dc31212522800078b2322a0007f370b4c11c7f000a2e3c73ab7008e440adb3a228002a156d431436a28e0001592b420258d59c6f8002284548b5682ff5b46f0df1c0f406f000b4c56ed586e0de1c302375001844c461600200801ece6e0002e60286de002d32774ee000a7181,
0x27625d83f4909000180be82767ce9206a65c001f6d1c277c385f06a7cb06a19d243e631180f2653e9656280015c2a03a8774b3324d033e4b2001ccbae27ea7c0013c6817a4f9b01e96cc435000aa156716633c89d7109a14718038210160d4e380af140ce8540c200098a7f8ab00f67c816c816000a7d50aa412aa7c0021202c05d00a0058a8540a216094ef38ab00f67c816c81600013433f1477805162b2e2aab736d2c5000ef79b3017b6cb843e0a65c0014eab98f824f91b318a4ef40029f549cd9de0009d888516a6a1582b5843b7000edc39073a78ff88d1c445a9a8560ad610710005b052a46a6fa2145a9a8560ad610edc005a66dedbc0056829c5380019e002ed4000476e0ed00019e6d8db00061132c658005683526a4006d56ccd980053629eeb4005466baeb0001976e0ea4000016b4ea000550016e98000016aad54000416a8d5000536280e8c005a66a2e80000aa08e2a800070368e7800238,
0x2761a875ac5834c302119b4b288824000681d2dc73bd662055f888b6023497a0970c01a80013c090120005e965cef5c70970d43b0240480000549f33e60307c9fbb01b14744589760032699b0c2e13666f1d312e0003a72a277d2dde8000853b49fb0c6010680a93e7603486c301117475c7000680cb89df2a65c0010ef4475c0382493c5781d03b5e93c8e38ce2f41a4c04a6bec3c8002d56ed75d16c570af856eb8000d21b9075de0001582b615bae00148b873a70014ddc77449ee2f9c70005797a43a0761807919733167ee38001f3662c059880002a4fa9b11a52acf9808999ef334574251b0cfc000cd1a508061ba767c0019fb401d8cb8000420876990ed1e0222b20c3b7a6ec327b9e4000444f26065b82f85fb0a222001f2bfda483009df0e58b06a19d23192a7d973011329652c8001843494f8ad192e5cd0baa65c0000aef7116c058262e72eeac9f2c50014dd00ac565c00a7b88a8cc121f206a,
0x2e0002919f30ee269849a215ac0048be6336e649f5332e1366971d327c002554cd27c7cc00525ebc67d5e860249c289d9e4279d8092000a42670921240002bba113b736681d79e400026850301c1467c004aadd0490005832797a44b80043aeb8070492797a4240bf5e62b0570d511cc046886a338af43b3e2123478214211240004a89a61e2380052302a1a87539927d3343b0a07e01a8003977564f835000615497af2f315c3458089a93a672556e8090001d38be17fd10f203a01c4e9f2d240908780aaf4dee3498088b0740003019c58b06864e38090fd04630c092ba959f0d0900002119bce2964240000754df9804843cbd09201515dc183503a0003486e3b5603b6835306a3a1243b3077c74804906a00022c4b3e30d40003019c090127a393b0d4f969208e1d6b160d0c9444108f9aea0900019719f77afd02119bce2239a988e0004f169b40bd350dde2f4e961da989d49b351435000090f95fed24,
0xa74a8633301608bb5770af082000e99d5a0874800075982ad04c8005493dc5f0bfa75d229f54112e2493c84b53eff49daf415c34980c661323ad9ed434b2680b6a7d2365b0e936e3ad4bc3b3ec124001a074b77a8884cbf4084ad84c800278cbaa1bbd444964b73f333674e8229f000af1d70580e81d9f9a79000670490606123ac9e279778161fa0740ea8b4490004f32aa989d4a869653c80008c1d83bd36495cb162a79504a7ccdbf4982ba986049567c353c800c66cb80154377a8892c9d4a62349de0490b0c068f0c9600adc45b09001366a2a590001d83bf4b27695511000578eb82b0580e81d9fa30c01c4f1802b765ccc445be60a4cfc49000eb84469d7486c34faa083a10c21f030971244905f9f357a1d83b97045a68a0c83a0001804399c38c058999f315c2bfa11e41d64ec9e204730681d51a1a41c79767624fb450eb4d93a47cc0013e2e12aa989d4a87366a29f30001d84d0a060233c68b06,
0x72aedc02806dfc05800550ab38b319e441e3d710a3da718108077aa7b80e8005b076f4ddd301600a01baf981b05cfb9814f07410443087c0c2484b8582234ea9f2190900580004308dd151035401c18c2c07733e5c2900af408bb82c00056cfee908155bac0717058000b73a40481330cbb293bbd4810650581d6e61d51a175d4803b9f357a12000087737d21d35434b2264b6d15eca3288dd122746683508e340ebc562ec0b10a42c00001c4f03508e0967915e8760ee5c3961a26002461419b73550d2cd2e3a6264002f375c160560ae8502380019c74c1a8472f30967cc3500015c3446ab0111c2380033a0d412c301e427c1a8002f375c124560ae1aa9f80af210d41a80004809649024000626ed04bd41b4d4fa9d2dc08611ba280e5b367180c665401d9254601222b1890970002fdb30920013dc208920820005f0bfe88248004f71241042184617c677a2a206a80399706343666c4c9d24b350ea0d3e,
0x8f02c875eeab381d660a7a32097089b500d4000b68de0b01227791b2dced85926f608120000b10b0160000b116eee88d96e76dba9820757664ae60bbb264de02400009c13c8b977082a442c848082000241330d42c4470480001a9254650e9d845951e0d40000713c8f0e1f951ada3c2c9bfa7c1901a80054221ccb46f1ada64784b6f2aa3c2c8240b10b01200046501c5b93e4e5190120001170824389986a11c12232c301649bd820410004f0240bae18cb9c293d090000598b6df04e9c18e81dae88470001622dc24465277d85c38ebdd4c103a88ce9c425c41136a01a80000e2791e3a332ee5d4954c4bb5be120000de09016020c652db3bc8dbb61649bd820410002cc5b6f82d8ed88c11d786160000b116e1063296d77446ddb6ea6081d4463b3256eec993780900000716e9de470b6f2ae8dcb94c1ec6f4104004ec4420ec1f299074002d46d606a0d4005a62b6dd768914708713a18160e21c83983a,
0x1f622044efbda6b701a8001622cc5b5abdf003ad426e4edd3c640585b2b05492dd61e1dedf8580001388bb10090a496e85800124160ad8090002a071b082120430872be1609988e0d41d21913be710c059304ec49e82080001c4f14416e0e84c8c971e6d24acc8f366c81d00036a256645b2f360e80029200e2791e1c3d34dc9b8d48f33a4a64a9a9016724fc3500021d5b46f181328160350922304708e96ddc90c80716e1222ca8f0740ea25de80e61cecd42c0001c83959a8970009f2110b9771e409312f19147848a910a4a484d377122001dd001236478b771b76c2cace3b38520f01e92bb55bb590b795ba2480052401c5b9dd5342dbb9371a91e67494b253524edacb886a0000e6910481102254f06a26623a18478164c121483c07a876d5054542256278480002c44708e000438b6d6d1bd4c8c085877446cb73b6164c121483c07a6553d162b5531c350000904389993ba641a85888e090001c3f61,
0x1149306f039593552a8ee14e0b349c39271a6cc6f0005c5058121ca820378002ffe10168412bb5fa31c6c26411caf0438500a2b4c4c80055af7c9b887042918481501ffb187c0f972621c0021510e14c970870002445f8d61bab48272c382cb88109ca2aa25c007080b42195788110aab42b8695fa31d660910003e91267e2501a8bf091ab5789a88920b4aed7f8815fa2e568acd31fcfc0f029e481a8000be1a636d668dc4ec2480053f082bfe9ef080b42095dd3b5fb4e05c8d8266b484488e578141ef93710e4e0878910001fb710208c82380002e1104cd5e0507be21c9b93821e2240007e452241240880008555685f10e0002704f5a62180006a0e9d002081e0d40038405a0e813827ad30e80015788110aab42b86951831f7d0740001605b8bb1b6b446e2760d40038405a0b013827ad30b00015788155a15c342130b000069e700820001aed12280e8028062344159d3fe016a569f6d5e60eb420858,
0x6222d258e7000378488bf1963e8731c83cc39e8c83909cb302cd54aacbdb7100e41683e078621bc0003c87f3c0bd5a22c9596b303486b1aab0c108225f61e89506357eadc738004c8994070d81cc0e5648570b2b3c6aa0b0a502c7300082015ce52cf1aab847300017c3646df40ce0345678570d01a5658de41284c1c8de000084110de88e1e8e2881105d1926896562378000790fea2c40f4649aac44b0de0001a86f55abc4398bf0e717e32c6b0dd1f6990692cd1d638c3500007265164852816098d40e371ae84a58e30000740f2731b09c47d8005c4554290eb000e804928958c209460c71b09900e81e48c1e9218e70003985f8cb1ac374738e600039d690dbe5a07875839592166060e7000b8a0a1550a83ac0004e586079716e159b040290e70002445f0d9e801044935110007814d1909eb416f8e60001044b97e1322fc658d61bab486f07f10420e8c8505781ec3f2f98943606f0005eabec3d556,
0x1bc0740f1c83c1d03712c312232f8d2cc1bc0006f0bf1963eb848d84ca038166e25be4042caf659ebf0410d51ce36e06414072378004098200e4808008af48c2706b5c30402d85266839c0005817c3646df40052b7d67ad009e16c68d190f21fc404140d6bf17c08b7c8378000de2fc21c5f8cb1f4266a8d8bbb17fc758795ed55aaa2cb1cf9c0688870014641c9945934a6c6dda39d63eee17d95b346f05e11d60003c87f590e59658d551e1e84524c04009012a681b0a2d5f8e70009913280e1b1b897b2fc10222d59899072b242905359e35605899000554290535cb0486a89900039c438d9e80bf410822102fe4438005ffc202d099104aed7e8d8172239692bc0a021c438001ce2245f0d9e819c17e8811054641c8d159e178738005fe168412bb5faced690891120003c87fe102f86cf40ce03457e081576b3c2f03982a4dc70853566250e52b41ce001099981c2384000e70a61790485e00083159a2c,
0x59b57d1b0fb000b48270690d6b8a0b5191004e1c91c99962055b866570378000581bcbf83c87bdc4038136fd110bded1a33132b38278b7a322640005818034d7bda3466b346e7754ec3206f00013c3e86f2fe0f7b88072fa18a9944f0001823586e8fa5a2be83d8c45a434c6d2661bc0002706b5c5464402144367290915d1880002c06a5fc1e43dee201cbe8440991742ed67857359218622cb13c00132a6bf9e264001b010cabc438000b034e430da5a2373ba8c80d40003500500c4d08280b6745e4e7dc0e0253c43899e622f86c8dbe800557e8811049bc688d313cb4028acf078b6c1e00013cfe82fbe765622d2589e0000f41f8565b61410f09e00013827b671320039a9a810e0001d83e0d421ead5e21bc5f84cd8bbfe0740f740dc5c684f0bf1963ed658d50d40017ff080b42095e32f48c2784f0001ce2fc658fa132264003511ce367a00295fa204415b156622d258e7000bff92029055cfc73800,
0x10e000608d61ba3e87dad1ab4a383d07b1bc34c6d2661bc000438eb5fc1ef7101d040beba61000ae1642dc0801cb3c5d2250449b04380018034d7bd5f1326e6aeacd59c16c6e2761b4321658eb0009bc6d2d1190b2c2b85b59e2e9338251d620292899001c202d08610e20442aad5fa15c34ad218cb30438001325f8448fa1eabf83dee201cbe862a65112000608d61bab457d07a0f6bb07ad5abc4404690d3bcb78cc79091ea00169332584b7559054425d6028109000bad5555f46c404000e113c174282cd1a6b487a800a322784f000578251262aa1a58fc073f405bd60708003948489b8e113c00044afe0f21ed14afa11126d9dafd56822d7b9ac5661484480011356af10f513c30069acd1b9dd53b0c81120017ff080b42095dc995facec442cd579bc8c7bdf13c000448d390c369688dceea32044800e102244480013d56acf8991f43ed7f07bdc40397d0c54ca264000c11ac3754707a0f637869aaa,
0x20042d193291249c4b310c002e103cc48421142245200f00013307821c028062694dc8280b6745e5ff1cfa7b7010ca18e0253c7017f9aa21a9116da8b4341e00009c13cec88611cb1c3dee201ca39020860003046b0ddb4db684480e3d6a381e87a0f69c0691f5090f9847000a4a96c430892e2b1c3c87b0fd4377111d304dcc4300018034fa7a6d4de368448000760f844d51b1776043d222fc0881288e1f43ad7f07b0fdb88072fa03a3146ac99106402aa5daaac6acbeaf36c6bd47d8f519eb3d40937716e3cd5087001028868f51ea0003106356c3ec00193713434e6de050d7847a8001ac3764da8e0f4205290eb0014946f2fe0f7b884701d5f5d30802d10aa35d5a2fd102238000de03a6e4758d35ee4046e2828c836a4c8981bc00144ac61049483d2431d60006f0d34f4bdc6d2f2932372320981bc0017f85a1052652974c0f4be86f00010e3e86f2fe0f7b88070205f43146aa6c044b2cabf19,
0x328bca4d8811b49441888eb3a3d56ea410fe3842852311c003713521f60029b08758e1e43d87edc40828ca8a51cf84e8b7bf670302cad510e000588b3df13c010068a32a38e887a1009312a1a710e000998871622cc5b6f801cbe83d07b4ec2180e8201f6951265ae11425010822e204dc4b10107213827994a4a375fa8591fe5379baed85e624dbd2f7446605e40d10c0010acf00d01895c9010002004208511a9052451932825923021e024dfe28fb0009b86408604d78a332f71a7796f18fb07213827994ee6164caa09330e88a5b430ff48e4e0814a20a4430004241642df691f600144a8c104310000c410c3ec698da5ce65047086000bb44f039328238618f58cc9056087f93948c40a0b4a2164caa09414660b2d3330d350e71d0a203ec0002d26e9312a36311425104a0a330259d11b71fe3d4002705542284a1386d80b49bb9f7429504b1031fe238005a658e1e43d92d723464ca52939c7653a087,
0x14669499405c0005f0bf1220980008410aa640580008225c03000da3bbad46d63180f36a91f1f609802806a6c4159d19401c02f80badb880e4172fe0fdbf57badc0a01456b89b0c4af4028001660b8282fa5babdf6bd9d1bbd601700009c13e9b02e5fc1e43d87edfa8a57bafa4094944409beb2af57e83f331481a39541af3381c8001662da9b0895f57103d07b5babdece8dd4821fe9181509094440be607b480170000760f81301d0400ba9117e0442197f03901c1e43d87e5f5891be394e98bcdf098404c0006f0eb10c001b687b514a3859f4c5e49ad3f8b9072000436246f8e504382e0000b80713310d488bf08e04c0e57f07b5f44b77eaf740966c130001622cc5b559b2a5f9472c1584eb43d07b5baaa869ab3102ac8ca854e788490e83932814104998a461fdd114b6860e40008e5fc1e43d87edce4b4442bb93620d9db7b4de9fc18efd05a95c470001622cc5b5955f41e83da6e4ec2781c8c8,
0x8239c658fa4d65ba6b8957705f1d935b24c0f0006de07e248243a007e000658d61ba3e8242ca1c6120000cb1ac3747d2ca592b88290480000f0240dbe5a0a4208e71963ea0626b01c5ba6ba50592150522b40780037dadf8286e835881534104002770782046da768e83701e00000c0f420d1905c4608ccd70b1eaa218cb8ed360ee03d000d70b62451342915a35b56678c2c0000fe1602f0d9e5b9c068acf083d4065ca2e4e4dd65b8b354104004d6e1032c7d26e5ea2286c2652dcee09492f6b6178000481b3cb7380d159e107a85c119728b939ac26ee2cd5058000bee3acd6e1032c7d0d54dc3613296e59e7b5dc0480002042f0410001041e83ff5510c64a6f4ec3481e8000feb186ec75b33b787d0d88e82056505f8e40fc0003c05c4608cb5c2d8915afc4519a3584d2be07a0003fac61aca3c1e00017c2fd630c418e361bda64072000030260731d82c05b1b39c1048681a2b3c030001963e873039,
0x521600008210628c2a473fb09b86c0d060e3e9648535941040003cb161626a9182385b69105e1f42181e8410c55693383c00034d360412dc1040007f10420c2a0570d27b149b74df43299e0860000982c0741b3d000f0210459c068a0c7f2207a80cb59e14d65858000a24658fa5ad63d649e20e80003f8830a8a663985805c4608cb5f1362912444a120341498538e2160000be17edee3b4a518831d649e2b1e6ba500580000982c6fb0e836e0a0590d6a6840f50197be8130000e832c7d2f5b1eb24f10740001fc2a0570d346427c76197be82c000079354b6d220901502f0fa07a162ad06219e3456783c000b295555f46c188002670b09b0b70410b00023b25b3f4178000d30d499c7d05800020841a970a80002b868412120000cf1a2ee0f62cf0820023aa5d3f20f40003907b56af103ca320b88c1196be0fd4c883df6a68ed0581393586dc47078000522404902401f8000fe0f01f85e1b236f96829,
0x1f43586ec74102a620b4720b64e1714109cc30d653aa71a6bc148005ff1d83505b1a66e4dea12054d47adbf25940c4002260520b8018fa01c995648592dd0306d2d1f20cec1480018a329688da4d6038b73ba2da9a4070008eb3581e86b7745b8fda1005c0023b4d80bc16ddd16e3f8828148000fe208418a30a8a663984807e0981711823311c6a0da9aeed8b62731a03716905f59a0980039181c0a4b68261823566b91b76c0980028c186318130da57d68d66a663788cc130004c8b2429b455940a4000c318cb482facd04c0000358b04c0a43a0d9e8007811670418345678530bea6840f50196b2c0300010428f7f85403c08bec20c0a617f7d0290000e42080606232c7d26e1b0b242c7400c4b2b380538e5d54148060003479393759ee2dc79aa0c400181c754ba23e392753da1600030aea02046cf40eb6a6814831ce0345062cf0be0c4006fb00c1228c8582aa16c82029531d6c030005ffd43a075b,
0x3f8ee893bb86b27b4170004ed1906417a50c0b8006fb0623e81cdd305c314655d15a23698100ec0d03035c16042a538a80e000b24e5ddcbba5f6504d1bc28c41c8008eb3581e82e0820fc170005ff1da6c05e0b60e4188541a66b1dd11b76c0c4002ca5f0266af9b9aba150000ba176ce040a9a59e1a41c80016e301dd16e3f903c188000fe20841eff0a8078108220530387d42e60e2e4148000ae1a639a93df5ea8e2a674f62f1838c6052000130290620e47d40e2da1202c3ba2365b9db0c54ca098000d31acb296cbb376c78c2c0008eb3581f8415b8ee8fd848000334693b62d98fc20800594eccf283f000bfe3b4d807f038b68395b8ee8fe03900034d652f8abe8d8dca6f1b4b446e0390720005d0bb7e420568f5b534b3c1c8dc0bebcc289fc82a0a9dd16d4180fc0026e4ec3201c800c0c0c45c40e2daee88d96e4caed862831000bfe3b4d816eb720716d7747f018800a4dbed1304805381899831,
0x9aa48090bbb052000580b5f1a0910313702c2ec170299b05d4c550f02c000400849640b80007f1072c813000e114a6cb975470495dd920244d7c0b000a300c01300e0de1c11e00e0016a36b13523e3e80581616e2e85dad101cb3e6a82e7b00681126001c0002b8680d27b107bb92427c37d0c87880b8001672d343c148000f81f51e02600002c5d0bb59e059ec01a0449800b0000ae1a034bd7df4497be44c47dc800d82140e0580016701c0380016000c02ca30f2476a3c0e8203589780580016e2ee029372d343c070002c0018a323e1368ec0ea390160000c81a4c60180001608ee41da1993100d402914a798a5ff22a2345301d83e0756a0bddab7084cc05d27b045fc1e00604c68ceb9e0052038170fa073038b68c576c46c243ba0b0014002ff8ed3601740e2da0c56e3ba3f80b8000d3bb0b297c039abe8daad2661b4b44640310002dc5d0bbb51bb9f93b411e281795ab7096c040acf05ca686e2f3
]
private def chunks_g0_7 : List Nat := [
0x9aa0f694b46696480908396c00fc0b00010420daf1ec55a0fc000791015308821758ec5d9987a16637606a6803a08101ae23081492614d07a00058dca31871800b110f21ec3f1cc61c04f3d28a51c3541cc0c4a895c41c990b25401e000108215578390000b81c83a9aa0f294b462433604208555e0b8000791015310ba5b58ec5d998d324e9a86d1665cea186403c0008e29487962f034cc1d0a200e8000b1b942983c87e398c38098394ae21042aaf07200041083136abd5508519ea301c800e1016817529470d1a6aaaf10a4866c02e0002d05aa6a062000580b1b94298e62af61c04c42a8918826d42aaa19c0b8000161702f05e8315cf52aa602ea5259da37320fc0e5af920242d800b00024448db0039000974b99daa460d40008304c4de8f83100021042fc905c0000b02916e2e85d82ea5259da34d5243208424d802c0003c880a9885d462c762eccc69ae55542504b499a421a017000e10dee94a38,
0x302005daa99a700ea949d9a774251bd400782d81cbba61a06ceda1037ed28769d8a847c41c800969484e383c000100279a45334c8ec83116ce1c7c0f9284699ac25c0f6841c40bb3e138e710b22593801d0009c9484fb8310002c518232b9d7c7b735a0721ed045cfbe40640d804008000020b71700c41d2b59382e41e284054d8d942105d1f3d3f82149decfae9b59fa7c277189008000683b10782cba601e4fe0f000456eba0747e90c4f5f3dbf83c0002084df8a74a0e8682eff1693410c58f9fa91a190a693324dd83a000c8a2881d03c2e62b0b28b00e80001a038080124650f69381c8008b7487b71ef0d01ec5903150ac962a81903a26d0282149a0c40002004b1563287b062002d46d626a47c0b0780f81f79902e4a80c41cd9716df540b000163728e60134a80e41c8006f60b92a5292ce0c45eb02165478cacb10620004202e05c0012a25b2ea0c400085f04d28720e5efe0b8000160620b81e03a,
0x9ea8f01d0b41ed581ddf46d88831440b600128082f15e33b885a000150282f31a0ec42c0b269c3f485b410a80013d28003c1600020741148c10851104a01798b21a0d3bb8f8c0a80000d020049e442820641c81cb582a0800002703a4a9d4c0d89309016420498a400846849c105e312887bee3e281d000172100590c890b21c410d0ee41000020f4200f40f1840900013fd1e03c1642027a1a1216d634e1fa42da0840001173750c869cc7c683b11fa42da08410000701002440c81e900b9054389085240821ec593eb0740e80027f0800fc4789364e1040038671056020000294571a083f000d38dacfd3ce7c1db03a00116e909ef1640e52a2851260e81e8120a07440ec550f694450b201912701c80009e1a10283d00007810a06a407445cd240f6d3a2a9456825481d000040091034550f6c2e921d10720015d84e09e0101cf991662dbc745ba421a1340204a823502821a40c54640040001011e7c9,
0x1002a048080000b98123b6eec90bba090000ecb0d2e6ee891bbb080000121750801390350c40e5cc1f88f777ed41f800dac4501e0591742ee6222111e2858f048628bcc28051190a000f2080365ae2e07b56a0f00005970e3e07cb880b20007b0f771016400282a422c98d03a0f60e80004e349d4c0d94170fce07c9d9090164f8388f6a285bb1f756212000024286100272064b85d503941314e205dce30780005b78e0f6c769083a0800c6949d9079ce0188004a824d8a8c863d480108bb50a7bc1ea511420482849c074000a1840348970baf380620c4000b14608cae75f1f3373ef90390720005b8b8a816001c83a0809504985403206fde0500b72606849c104bac2ef7241c077a60390002e5578510821ec2da7f16432102b4e0bc0750196b56a20829f721a12142d80041d14c509a990e1780001e042abc282062d63895a882f15f14a905b0001505c8ce5d7c3c2d8b25d9dc8410525601ed92054,
0x17c2fcb00060769501ebf90429806c26aa42118300ad7faaa24e09b0760001eaa608c180ce3fd0783613001e4b4fa06909b84f21c1e80011a24d174890c06701e0d84c00790f8427d022ebf03d0009aa988ad3a87c8fa3bf078000100244aa9383dbfd0861195308a49a88c1503b000a955784955b6d04588f9320c4188001582b93503a0002a45f0bf55f4d8891a5aa6019fb8310920e92a7b211b224ce02a49a085300d844a66e66b4a2820c400020048afc152e36582be3103a000d540b016001850560ad63c0e40004602ca980b00054a059aac82c282b018800f745e01008d4a805800539520038000287694e5ff03b07c03a9edc502c1b8378709d8885cf5683007babeaaf2d4733978040720c41d03c008000598b6f1c1ed3540d4d0074102034a824cc231519148010ab007a1496c83c001e65da03a001502c07c93020c41e52907e9504983a0802e85db1e62832258f710b0309c18eca84760f8831,
0x60c2b13595e182b60332d300a00038d171e03d0e2475b600c0008035375671664409aa683ac3f1b65793600e0001b8378707b4f6e3188b48c0bd0a86c0da8015590205ab8d2207347a26d5e805000016a31c0382708e19c6002ed4ab1a5228012d33759d88848b06e0de8f27f39e3020e81e80e6e05647f55307205913a37924864700310960ec1f013a4008412254126a98ce060550bac150c107ed28750ec684521a389d184ea8020004c030c670cf2c0c804109b4a20a80004907804d2a09354c180ce040336d281f8c01820a80980043e8940f0400003a074b9b75e6801f8004c6c386925e03c0a912842336985a514107e20b9e07b5520a80034d9985201f80004804d30a2b0260005f0bf2c00fa9002104927041254126a98302a84a226c1f0000920f06c03e07e0841226007c00130aa6a408ac33c2790e2098f87b55810abf03f00023c49c9407c0029099c0780f00032a0760ec000ad15e9a81e800,
0x310df3cbb94a32f788a87a0f96a0efb91818a28028008057169ef1b01cdf9be18808e2a855a6101c0028c8a916e11f67f977ac1bc3d07c1e40584829c0fc27d4e82104b020076610cc0380023b03a0810a0634bcb30e28210009112481d0402890a0a551eb002e10002c000370780f3540b7da6b506312c5cdcf9d93cb988cfcdf1bf01323e0c18b8a6101f0a0a3560f42c9b78160421482aa0303afd412a690260016f0c84e4c080eef42d6930a6821001c6d630bbe1807a0aef402c0020171b448f583d0f202c8f815a3b041020098904bca714e86d80c2e44fa8b51a3340980004a03950c08da81980b0004769560101d0402891c898541bd2028bb200a3c098000440960470c5869805cacc80c1b50879e0560380019e00604008d59c598cf2218b44ce40adb757027fd0a06b7040148d33a7fc0578106e0def69ed88b48c01400005468039ed3dba322a445a470e41cf14e28298b256522d18430e39068,
0x748eb0598e41cb2bfbf8fc73a32d789dc9b0084004027ec891eb1960f4e700707e69fe546c0061770177a01e4be0180000b0de1c01253db8add414764f2eab8058007ac50014037048002d35a81e65ecc6135cf9d93cbe7e01647c187c20434795707d0fc2c94531714d4a4b3a74ea8484b90164d20800808410a9540580002c2f05ea8302c0003d07c5f5b9e0637ba528e26a9212e40586a8bd506084004d80522105dc5f02c002013f6448f58cb07a01c1fb8e80617701432ef403b0200d23b0160000300b477bd00e8060001b83c0792d16a3b398c42f9f3b2797cfc0388f83062e298407c26ac1e9638b3ea80400d01c604375632561a625155013000fd42a8650cc84015a4c29a040004027ec893be0058102e85dc054c007811065f2a9791c9be01c000b000647c0140000576800ed30f12284548b06ea14e8c01800006042ace2cc887fc2221400600002d50006024055362ac4529cbfe026039ba847,
0x5483a440520540000e30242014028aba126bd0168290014e0c0028a775ec148500a27a51baba3d08701081b126a117a0d00622e7aef72105dc5a52b62d6538140004f69f00e8310002e42082d0008400d82b407d4c16829062c912782a0520004109b499e28499af687dc41880041d2381527b50634016800172321a71452a6dfc150006c7bd1032b011e24d5d78a370970f53723ec0a40001a03808107d466042e464210a380242805169ca117a1b76fe528683b10500000c81a048840108240009540c81aea60850802b40609bccf8e0f6b655e6f404c003e482404c1ed5e49e0b81845b2ee176ca86431511423526026000c67c77cf172d3294974f20098000b116e8befc7b1bf21667f98d31cee8120000a01450402100169afb5a82f66309a939cf99fa9496700c47c18021a3c2c85a39c0fa5445b35d0f6d287202ef332bd5d1dc1f8d092d88f17901c130351740180007aa520e0108b416a73a5a07e,
0x11aca460cc6006001aa846f74a996a2d8b4a23462b290160029cbfe02602ea4963ec9e5c0306f0e1479eb0a7a7b714390731642d1cf56804c06bcc8b6f1c0803dad802024c110210325ac0ea6900c0010802b6c7bd15802200008012a69040003e48240340881407b0522d815021036a105d8d00b20c45c8c8a5276fc801a0008401502b176a0c1d0c863e0a8000290a01455d08d5e8c545d8c85060a4002100360ad0183a0520a400319635e1bc708f1723218a0bb1a016657cad7623f4140000395a1810b919084028aba126c518a8b6177e40edd290b20880001903408ab471504284015a030501ec148b6ee14a4b917477406800315190c785dc62104adc2985f56017177029001e3bb87b1684d1da50fc050000588b745e092fc5f90b20a03d82905414028aba1260840da845e83401882d0480010801b05680fa983a054a0c188391a00a80008a11a9301d000055188412b70a617d582ee0b80e4000c8,
0x15ac2003000538a815108c0280000a8140308000580b000856d104940005d0b0156c28040a800c360c0098007b441c04800012f69edd1915241c4508b02690c0fa130d0914380760ee9100a2ad0ca018030000220bd0aa447181d43b86c55c07c000640d6848fe813026001010030060001980303a000a3803034000118030320000380300e0001900302600004003010003008040080000780301e000010030040000f8030200000680301a0009b00301400037071468a569bdb08de024089fe1e03d00502f0171d8aaa694d981a080c5012000260660068490b04a0647f40580042b68824c765c8a61802bf0140000304c09a026200ae15eb44048000ec1df028090000183b07745a991340c218ab3803000935da04508d52c018001830060100000430a00ea31c038671800bb52ac4500480a00cdc1da5a66eb54cac8fe22c1b8378a7261478213a363ae78c08a901689d1ba191c066e628ee338a9a4487b,
0x2a0024abb400c02405802010038ce37598acc00d2ac11f2d97279e5e00500004633a00c07495f7466d5307b11aca460cc60260000480b0040200380301e040370780f25dad418c6d0621b867a7fce281c037026908db0053bec5c53030f84d59638b35cc9f06eac61a63695545f128038001c6002ed40480b01001c01a9060a8ddfb23b0f40145da6115611c07228cf86303819700a0000480b01001c07b7e02277d8b8a6f840c1ab2c7db4b99630d31b4aaa2f894026000030090160080400700603d4830546fc6d1f3d84761e9512a3b440440f70c058b4c34ad0172988088000160080400701eb1031a39128259698ba176a2e2ffa05e236c088002ac00808000a6c008078000060340180000e034038000100340400000403401000aa001806800032018058000200180480033ced40680201f56716633c8861d133902b6dd4ff8066fa110228fe70884c08b8108602438db002602c0a0760ee2a16d0ac,
0x1c0680904e0f6ac4417c5217e280c80006c71800bb50120780a81b0380ae908b641a0840f85c0ca0640a80001202c04007a3e2ec6805903423c49c5a1729f059496e6dedc0f8005600240180e0f61680d00057402405808006060592e34f82e4644880f6940414530320017549601201c018ce1a01ed280828b20600000b01e05c0a84f0a28440a80057402c0400702a24d2a8150001382800b01e8440b80056201c0180e10494fdaaf40f62db17059f15e33b8815000719d43b51660740a0006ea0340100e60a8ddd1813000dc1da0090160340100800e00c0780e45cdd4020a7260e8c39073dfc6d0c09c02b2c7454a5502683821b550080000300901001c0800ea75e151ba49a82380098150343a8cdc95338050dc81eab8a9c0b81b057cda4b0c0182c700980001601c07b3702e2fc60a6c02e0017532901202c0400e5c6d365b342184e5c778170013140480b01000c070ee338a9a4487b5c6ca6630c1,
0x18000588b316c0240580801cc558ea7c190054000090160200380c86415d4237184c2e53e00c0000300d81c04e0af6b1c60101ce90a050ac8340c0b2a402e4641a94f077a16a87018000e300101202c040070060380aac403205c2785141cc600905c42347c5d81f11e24c100b316d257c707b4f8adc2f8c85d2048000340b2024058201983413e0b98b4d38dc4ced5a080004520160200714d4f62e7c51b8762080002b0636024040030f7e392785910426fc51afee2d0c0f8005740240580800e00c072e302e1400d2b1105ed57a0b65081646827b173e33b90b2ee3e283db2602e0000601b0388200d00001601c0180e03405d58882f6abd05b5240f6a102c8d0f15e33b88170000300d81c08e7180480b01001c0181001d4e4892080c2ac28ff530f62efc724f1048384d859f146bfb8b43034002909c60020240580800e2d906b570b947c5d8d00b29ec5cbb103223c49aba370d38595e703200158003,
0xa527380a07d0fceb0598b67382d1d21396900d441a560369f8050000060100680c0402d5ce0140f807c0a00001c0480cd2169e08000009016020070040240280c81ae5f2c4170b25747713e0bd4b607c0000c0268a809800004061c5018000008099490260000800c7fc0400000201001c0b8370340000100800e05c1c0190006200b8180006640b813000ed00600c00000809e7a01a000068120140280036800805c005a80080540018c00804c0017b008048005a6008030000090160340100800e00c0781001c1bc38004a72ff8098470700dd571b1364ea439073dfce7ab423760bcbd1d23f4aa053e48125c0ae971815018b102905341c1380d2841761657a0d04f62e5780b202e01000071372719da80901601c0f00c0a0069420bb0b2bd0680df46a05c593710a48d9071ddac0c5bdd9447006b40600001202c0400e4f82e5a73b11fa42da08170000040480301814829a05038c60275240f6fa8412b6,
0x8034060190340400080600400c028110020000780d03000cb0b2300a0000680c03404000806004014018000060083d8020000240580f0040191d80200000c068190340083e07d544018000130044c40100000200b158020000080680c002a400100000c02c0180f01c0100a80d0320680c1df2c20c0ad00af84004fc0b17220745926c5b601c3e87e14c0040000200603806819034f8415f1d65001c001c66eaed40580800e00c070040240050d07d0fcb1c530b3a520751c27424205800800002ed40480b01001c0180e00803406019034abb8e87a0f948bc728e49c241532e00a415d6201e66ca100e2050020031637501202c0380301e0380201202e0280c194728708e65ca
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4,chunks_g0_5,chunks_g0_6,chunks_g0_7]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 494784) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 494784 11 11 2047 255 5812 67 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 494784 rows :=
  refute_of_checkInstance 7 494784 11 11 2047 255 5812 67 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro w
  have hc := OMA.R45.glue_g0 (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
