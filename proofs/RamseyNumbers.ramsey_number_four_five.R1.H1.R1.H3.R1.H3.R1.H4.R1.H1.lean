import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
[0,1,2,3,4,6,5],
[0,1,3,2,4,5,6],
[0,1,3,2,4,6,5],
[0,2,1,3,4,5,6],
[0,2,1,3,4,6,5],
[0,2,3,1,4,5,6],
[0,2,3,1,4,6,5],
[0,3,1,2,4,5,6],
[0,3,1,2,4,6,5],
[0,3,2,1,4,5,6],
[0,3,2,1,4,6,5]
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
(0,1,10),(0,2,10),(0,3,10),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(1,0,10),(1,1,10),(1,2,10),(1,3,10),(1,4,10),(1,5,10),(1,6,10),(1,7,10),(2,0,10),
(2,1,10),(2,2,10),(2,3,10),(2,4,10),(2,5,10),(2,6,10),(2,7,10),(3,0,10),(3,1,10),(3,2,10),(3,3,10),(3,4,10),(3,5,10),(3,6,10),(3,7,10),(4,0,10),
(4,1,10),(4,2,10),(4,3,10),(4,4,10),(4,5,10),(4,6,10),(4,7,10),(5,0,10),(5,1,10),(5,2,10),(5,3,10),(5,4,10),(5,5,10),(5,6,10),(5,7,10),(6,0,10),
(6,1,10),(6,2,10),(6,3,10),(6,4,10),(6,5,10),(6,6,10),(6,7,10),(7,0,10),(7,1,10),(7,2,10),(7,3,10),(7,4,10),(7,5,10),(7,6,10),(7,7,10),(8,0,10),
(8,1,10),(8,2,10),(8,3,10),(8,4,10),(8,5,10),(8,6,10),(8,7,10),(9,0,10),(9,1,10),(9,2,10),(9,3,10),(9,4,10),(9,5,10),(9,6,10),(9,7,10),(10,0,10),
(10,1,10),(10,2,10),(10,3,10),(10,4,10),(10,5,10),(10,6,10),(10,7,10),(11,0,10),(11,1,10),(11,2,10),(11,3,10),(11,4,10),(11,5,10),(11,6,10),(11,7,10)
]
def rMask_g0 : Nat := 0xffffffff000000000000000dd3cfe76ea2ffff5ff1d97fffdff00ddfb699fd7be900fdff7fffdecfffffff4ea1fbfff9dffffbffffffff9007ff9dee7fff01000000000000000000000000000000000000000000000572b5c23ffffffd77727ffbfff7fffff7ffffffff7deffffefef800fffffffffffffffffffffffffffffffffffffffffffffffffffffb7ffffffffffe1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdf7f0000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffbfbffffffffffffffbfffffbf7ff
def sMask_g0 : Nat := 0x54000000000000540000000000005400000000000000000000000000000001bd600000000000056000000000019d600017b600014f60000000000000000000000000000000000000000000000000000000000000000001bde00000000001b5e0000000000005e0000000000000100000540000000000195600000000001892000000000000000000000000000000002d6000000000018d6000000000018d6005292400000000000000000000000000000000000000000000000000000000000000000000000001bde00002940001bde0000000000195e006d7b61df7df70000052000000000019560000000000005400000000000000000000000000000001bd600000000000056000000000002d6006bda41df7df70000052000000000000520000000000005400000000000000000000000000000001bdf00000000001bdf00000000001bdf0001fff
private def chunks_g0_0 : List Nat := [
0x6fadf40019933466c4ed900001deca59011c84e2437da5ca1e9788950a2dd15236164df40058f0fd134618c9507650001ffa5d4bec7a2d45c322c78009372764fa3646e2cac78009213364c8530c45c64c800b1e13c28855b29190f9466b2326a4bd8d88cc8c49c441612640049592f2664b800b28c8c3b87c33d650000780f4c76222018ca1fccc8778982c465c67455650001720cf63e6b58d64911a6c4da8c919ac88b2b26214cf0740eac96c780073f1688f4687871aac980072b19ec88009232566749795526655cac95f63ac8b24b24670cf07c4ff63d3f0943fc202c78000ee1f8d39fe4ff63d3f095b240003c07ab20664cd19b13b644000774ff63d3f07d1407fcd4895b200005f0d1b1e3686d9d345c2c6c78003a48b458d8f00084d0dc481b436ebd096af28b9be8b16fa0023249a960e56c70000e41cd92d8d0001c83988f4376300058a2d00f01e969b160001f03f2d36280003606e0e0b4589,
0x4261fecd0000f01eac8077b25660278512e763ecc000b2b65827059b3366060a8718e77ecc0004528ad160b9b32000658d14588cd418c9b300002f0622e765c00595a5f4b8ffa130fa1f84744d932a1d3f8c9b2c0011522d45c2eeca800b28a1c570b216675ac90006fa5d0278512e364a32466b23651a9c4c1602cac9d95644260f90533e2278489a86fa000479f10a6154f9444127654005920db256c7d92000c899187cb240003c07ab201de26204b291943e87e8cf2651505392725140229502326c7800196345424990000f81fc996fb35ac6c469b136a324dc8cc7c674cde9c3644594e3b1e144b885e3fc222c84e79cadf40017264819c48d93b1e0024ac979552ae564afb1cdf6c78516461dc3cd906fa000b93240bc19ec799c33d6404db2513b63c000760ee1f8d39feb1f64844d8f0001e03d5900eedf4278512e217993c4c141651024658ce8a8658d1508df4000af1622d0e9d940005c82f067,
0x9ab406a0d4971b24c00589b160e631b7d0780f649c648cd646ca49493525ec6cd3b2763c3a07564adf40019e354216c780009c13c2c9f19a73504319e0e81d4fccd30007e8fd8a39a8000d3b82898224460b03e47e43a05d35422e224d30002b8590b33ad250004da92735a6c493001256ced8fb37670d3d929276602704f0b3656ccd9a50e3422489d890d6c6449300124e69c949a8a02cd59e2e61402885db3324248a7fb40359a635b1a924c0022f460d2869da00008050a07fb3e0002985fb33678000c518e324f059a00166828a044381fd098941046aacc0000f01eacc4939a76403bc949a96494058f09c13c2cd9918a31c64a33178752c7800b1e5cc2ea01428c703fd8f00014c2fd90b1e174b2201b323242887e89b63c00597b3166ece1a7b25674278514091943fc674554be97213b3a002cad9a09c16433d991828bd180cf464322ce8000ec1eccf59c0001dc3e19eb36000d3d92b2b4be971ff,
0xc25c2aa0009a60fcba0510b481232c67455406cd229b4600288d54a2154d4059ab3c5c828a040fb194d2c674521483fb1caa8002cb0514081f6329a58ce23915501b352653fcd3000df66983c07b34acdd9c34f64ad0da309c13c2cd99a5166a93a87b49656cba801286783f1fc9a4000658d01a28cc5f9d3b48002d10500a3526cb85db3e22c4da1b88e1fc4ec493f814ed00d51ac8c9cf8b9b460010221c105688001a2354252d0800b2b5244489412a678d559d0fc249024470a033d3f59a466e7c5d5490001e03d5900ef64a6904e0b3666cd283a02308619da9a4002cecd20a36542ea0188967c3f44d63830ecf4d20005ce694d2001406cd5980fb19633c994529fe3d47bb3a00100a040a0152ccd980007fd09b1b1075240028350e32e8080092413c289719a566d91cd30001e03d5900ef131025948ca1f633c9945414d14d9a506350ed0c29a4000b61722e817a4900092534a965776fadf400479,
0x9f2481e059b3366941d01b4b660002014081442ec920780f6cc59ab2b406cc00022846c8f2b9b3a0024a28350e2c6698009a534ecdd9cb2568eaa465b3a13827da00572481e03d0b36669459aa4ea1ed21fdb2b6942eb4b18c321198be39f348000c218676ad28002ee0f81f8672e4166ccd28b34a1e93da4b2a7f4315a000081028051b4b2481e03db3a174312012ef68143da4b4d6740059ab3367a485a01ac35e48a336989fc6a5a0000a01cfc5a124529de3ee173698001ffb2b524ce5a450f676cd0884ff6740002ba585dc1f8623ff4ba97d95b4a0003c07ab201dec95a3aa919669d9d09c13e4903c0b3666cd283a02308619da9a600100a040a21764903c07b676cad9d00119e34d54aa80008a11e23eaf6d18007d11aaaa00005720a86d2caa134c2704f2ee0f81f8672e4166ccd9aa0365642c8650134c005540780f669d11b3b4414059ab301f6329a58cf679148540fec7269800b475501f05c,
0x7e19cb90593e363674ca333c1d03a9f99a400272ce79460024ac979552ae564afb1d6626900d0375243b8790f966eceb89aa91965184e09f2481e059b33669418c0b4ae24002019461502ac9294600251d9a452fa4974b17992ce5a4a3000e7e2d12e96295a59cb49460024dc94507274580b13bf6701e03db4d29250b8909c13c2cca3180328660cd89311c5059710419d8db214fc225c48003b4a02d28991a711c4121d0cec843f8898a44a8972db1f84012e4a300127e50ca3942000e79d61996980045ab4c328660cd4a8ef0280a071252a2db8900073ced0d316c94c6aa3789365ed300073f27ed00006a724828d9c0001eace5980016603c1a7b400f01eda111626d93c470a01459287f13b69ad3d97b2b524670cf0b2e051959918d524001fc89233a66cce4fe369191d017d69c0049b928a1e4e8b493ee06280d822ae7c2ca9482c478970c66b248d2cda6000c8e49051b4000269d9daa9196cc04e,
0xb334a2a559a6c549ece54ca9d53d5b11f35820a268c3190772ce000b3813c28a04b500027383c07a5d427059b334a2cd287a4f690fed955012183148590476c640da6b7670001722e80f81f8672eb39c000770f21f0cdb89000080123899ad3626d4649b919a6f4e1b2325271ce76fa0340dd9cb2734aa4c920a25c6d39f111a23e74ca3338df4000530aa7c84989840169c0004e09f2481ece59a82184c997b38001bed939a5524ba59cb1e278ce1a810edf40007311e284f88550b5634fd31d1267c830d9c0000f01ece5b1e1d03a9f9a920027380d037526c9cd2b381ca729a9924145d00b413d1267380034f63c4f59c00013e490599ca69cf8ce911328ccbd49001651bed9374014028cd22e80f672d8f0ea278ce1fa10939c0044c740e800003c07b6367280007c0fec6d8f0e81d592cd2000e822e11f8d0f0e353a000013827cd26fb2481e03d0b27c6c6ce9947640441976fa00015b7d6fa000bb83e,
0x6401890187fb64000690d83b88cc6ddb10001e0d237e11c3511723317d216411db1b473c610d270a258ea8b845215c292940fec72d78008956b2d5dae0a2811964658cf6c03c31eb201543e87e452325445ae0016aed75af18e32623078466142c82040fa1f9445ae0016aed7db00a16b51627f8f51eed7800407196aa11f7bef98755b00001e2d59a4b202393fa7eb5a1410207db5e001965ab0a16b6d722c4ff1ea3ddae000314639dfb5c002d5a3317a3506d9d2b5a0005e0d71b2752d5800b380340dda8b561e6d684e09f39c1e059b33669418c0b4b6700044ab5966a490512ec5c4322018cb19d1485a2da14ed68000780f4badac0006b2d584e09f6aa4903c0b3666cd5a9b56001960519ce0f01e975b560003c09213668ad5000507406d2da9001252d40795062c0589e419434ced5a80006b26987812426cd15a8000e26c95a88cb19eaa114b3813e2559a4521542d16eb380027383c07a5d427059,
0x1928c2d90002d8c8c315b100112e4c8bc1b273e48800506a1e80da93b6a02cc8961a92406d23089b244410b7529240005ac9b05d0289766581e43e064403196aa11b7b4f6475bda000e26c95ad09c13ed8db2b6b6d22303c07a166ccd28a4e31464a8546019ed99a3652256d680018e366dadb50001e0d208e4fe31464db30ce8c2da00050f690eda801b68cc5f1cfb62e144909612e69ad88008956b26c5adb69118638d9b6a141965b0b5a001165b24ff1ea3ddb50001e0d208eb676c828204659196aa07f22847df32b65763f6da0004fe3165f28597a1fc4e9fcb66002d25ae4662f06c9cfb640005e8db3a16b800051408cb232d54b601e08a1a423e1fc472bb256adad680007c0fcbacd800135a6c4d6001256ce01e71364ad704e09f6bed5db2b5a8b23d47b4ff670000c9b568ced900050f69140486b5f6c81e03d0b365642c823b636d198beb3273c635af00111ad89e370a2484b0db3488b991067,
0x822998755b70001442a85ab4e5b8b880db4e002db050406e80390b4b280362489e3536d8004910a2168fd2030e76d8005b43386784f5b50001c83999fb68000420853f72440044ab396b42704f33d28ed90599ce07aca490022218439fb92000101a9c717244088110007c674db2000808088110001d03a9abb5a000390733576700001107c0fc310678bc034081f28be24a31d8d70b1985cb208ce256ca45b246531e543c222044004912e0174f90923561cc3aa029220001f03f0c419cf9092b1ae145cb2089625648800348dfac807316128e230593e33a6480009b56626b495b3804c0e5ad01a07ad43da09c13cbb83e07e19e480770f21f2d9491b68166cc8c51928c1ed0002d8189a9b571b2d762589917ade067373b680024889934628e268dbb5c345acc91000a0ed91e4194348699dab64000658d43b68cc5f0da6f16c8001acb55242d944c0c45b02cd9918a3251849000019e488a0b62166cc8c5,
0x22ad660b11e24703c79a5fb4000101db907e809270940ba7fadc80049b1202e88c3407f8495b9000f6a4783db70001a985143a0fc3144816e310ec0ca46d6d800287b2534ded48f01a0fc3c0af1622d2231a739cc883f8c6128a0068b770fc9382ea129ce0003b8790f966d41ca4160658473783a8ddc6ac9000164a6980d0f0c8e4780050f64a6980d0f02bc5a1a739c7583fc4818cf680047791f2ee65cffa4b51e49d89b1718631b7d7b51923359192926a4bdb49ad3726f4e19c728ed94900260727388410b6d427050b59362db05a2ea5b430b7d0005d00f594478d72dbc5d1742ecf1db60012442785a3f53603ab2ab6a002da19e0e81d4cfdb400112ace5ad09c13ccf4a3b6415c2cc461608081f4e710c21cfdce700080d85c760c4014b61f203cdf8491f770a2546c44b9ce002485b59ce13827c91920002d64d8b6a21042ca3b656dad3ce792207828594478d72dbc5d1742ecf1ce7000490a6bc3,
0x42cd486605d45c30c699d8b880005b8c41aa761a90621948aae2000652ca81fdc3000308691d8b84000278514021543216ab8200143c5eb756f2dda830f16f406dbf07b700eb0d0500220491a0b7e002df1d7464362e000088d6f8eb8d8466fb91903f1745d1f40f0246490b58564b96fc000c61b473adf000196a02ddc86b76002d228090d6ece91d31b56f4000be17e8cede0001a88b9198be90b208e78c21a4736dd80009e145025ba0004508f416b700024dc9493b39c27050b401dc3c87cb36e2406a831602c4cb08e6a60f01e96a4281527380050f64a4780d0780f4578b11685a8e71d60a8319265a000139c3b8790f966dc480d5062c058996b3a238cf8a0b4004d9503f65339c001df921284415b60780f50ac48188354ec0d30a85a8289e28ba4909c94b4ac4016dda0000a1ec94d301a1e0578b1168738eb0c63ae362738136b40fdacce700069ed03dab700f428ce79ce0024fda0b720f427c50,
0xa42e514dcb00030061a3045c148b585eb94000610d21b28cc5e9cdb92002e44658cf5508a11eb46af4738e91d8ae43c5c909e1459183c07a5a9938811042495b9090aa9d889abeb90002de4b45fe3406b0da454b9d7f0ef7e21482e05d2d5724005bab792d2e200db8a758680dab901e0eb9cf88d2081ea32b2a2e642c8652d720000c71b37148a11b39a739198d6174ba6282e71e17140059db8a758680d61b475d411cf3a804e86dc7b900fcb5856b9000116a328902e688dc6a20a5ae4000460fac5d120262bbee3800118274d00a0343718000c71b3700e69ce466fb86b22c0ac2e9f40f07d7714001d23a636ae2000196351198d745d6ac09a300a6178b5cb40016e2aa465b7e1382845a73f2c659a040f32d1c480d506806e0dc4b84d4c1e16a0a92cc000cb1a8fbc80a2e0a495ae2000b7e1dc3c87cb36e2406a8332d704475bb33e282e15c302677ee203c07b1210a8c40a9666df8006a77122403f,
0x4396895ca81125734005c80ee1e43e59b712034cb59daa91944719fb82282e5b781ad70c09dab509724ea5c8001722e6851b7519626554b47720005cbb9573406c4c80c7586b2857041e2ced548ca75009dc670c33ae78ba73a175155cd0008b91985d172e76e780039ae18500c9460ca6e785670c000638d939a73919a7f1aca145d0ce1128a82edce22b0620990321301a030007d0fc48ddce000748e98d63a2a1409dccb9a338e7dce07e5acb80564602ec2922ab9a000b7d950a4174b5c4cb4617ae3dce000736e68c9b468c2aa4657df73c2b16fb9d7340016b0bc19cff88912ac5ee78000a815daa124296f32e7000704e183c5c6140696e680018e364e6a3369c339160ba0a48aae6000b9275ae500d1aca14ea38202771ae603f2d6159180c31a6736e500065228192b8607c3286996b46165429dcc0002f05ea33b96000eb0d63a804ee583f2d65c2e505639a34d185ca0005bee51cd19434d19d95,
0x156aae55a0010e51e4689664508f4111d23b1324051604922303c4a8b88848ca5cb688000b1b288e6345c89670e4003e68c919ac8d5e92926a4bcd6b693726f4e19c764c2704f9476c82b8599cf0e6ad55c7cc0021cda215e2d2ca00db90f0e599d68d0a66df5cd3ae362dcbc4240c821c8000e4228d05cd0004508d91e5d17200029c8d12cc8a11e8783a5745a20002c058c460e41ce1cc39000218439fb9ce0014e2b319434e340b94a12cc8a11e16f0f21cae522642576c39000f0e354b300136a6b49592f2aa73cab9592be59dc809c141f35cdba21e5c480db3b55232dc17cc001f30770f21f2cdb8901a65aced548ca2390099f14173d420d75047fc44be600081232d5422847ad1be61d30503c3230780f50e5a21025a8492b70a84253b11357cf98005cd0f2e2406d9daa919500dcfba1709a983c2d4152e8800196351175d00001482e16ab9e001024658cf5508a11eb46f9a260cb1a83a515061,
0x2736d82cbf02004056dc9000127e50c5087245543d929a60343c0af1622d0d61ce3ac2484da801a36f9c38c19202762483f354491ac9235d246d2fc3900069e0a9209200003b87cb372400999611c6ac505c38720023249a8cd25e6b5b49b937a70ce39476c80888410b0e427851b593602a85a2eadf8b700d6b82d224da70276d44c1f20c20440049109c142d64d86fc5d21c8b4892278fc05f3e42621c800478d72dbc5d1742ecf1c3900080dd007211f650069a06fc0022559cb5a138278570b3118582029ce0f9018623e4044578b4b28034d609212f6f8f18d855a0440038b01adf8440923ee25408813342044003e6b3119233591abd252ad49a92f35ada08410b3726f4e19c728ed94d209e1442a85a8728f2344b323d0447491f80a2c1a983c9cb526d10740eac95f30003f6138284d24791a25991423d0447491f5d02c1a983c0a95252a0ba8ba990924d20002c6ca4390a9721e1bc7249348ba4d2,
0xc27fc44a82ba0d4ee138600172dc34b4b89714eb0d61a0368eb9d402673ea4b9d9b05ac29856b2ae1800230b8e2e88a11b8a048173d490015266c38670c002dd079712036e0d5c00172dc30770f21f2cdc491ac658471ab140ca809dab3a972542386000812e53863a6359429d10265c02e9ff1282559538600013ee5d490ee1e43e59b32cde06b08e356282e1813b56752e4a84a92002e53863a474c6b2853a204dcea301937313f8bb1186903c29ba920002b8672d6e740000d359132031d61ace083c28514075009a84b8ce18670b973a175153860011282704fb7e4520b0e61d724143dbcb76a0ede80d2366b0492801a0bfe690000ee1e43e389236b52480008c919ac8c3900157a4a55a02336acc4d689525c2704f9372761cc9015e2c45a59401aa0c3c0793ac6b0408925016f9c38d10ff12c099a7022001438770f21f2cdb8901aa0c581e432c238699ab70e2044144d8bb70c09a883be2e4920c4,
0x842404a5aee51020050c4618c6a0ee813abe000658d4842404a5a815dd43e86da59a4001ca0bf1a888c215c401b73cf4a201a3348498999327a40032311e284d02841353480007e104244cacb4000208489a080c0022849f7cc0024d55f9b7582b0c509bb37dc30008c318c08cd5a8335eadcd9abb36aaf439022002c5be60230e66d5989ad255c34658cf5508a4d2b2301827050b593625a3892e8cb08fabd1d43ad331244f60440004f0a36b25a38965847d5edb00f06903fabb11c3f55b5910000348db2ca932d0005cb80d2d2e200d2375260a1ac125644638d94527386b0d0454ba573852b9c3c2030003ac3406b1cf3a8b9e09931b22002033898317287491f3a635a0a0783a204dc15cc80c0000691ba9372a264140f0e0a034060001dc3c87c57239875ad4a920020b44a09c13c730eb920a1ede5bb5076f40691b358249400d05ff348004d2ab8e1827050b59361020770f21f1c480d892358bb196,
0xc96dcf394d112a186b9da1a4a2040c47b6c001fadb5218991f8901296bb8638c050343e869dab6a0005e8c9ac2bb8e69ce1ac339778f81f2fc42141d11a27dc68524fc3651b5c30007bed15a7b7f581625b6b722f464dae1a073ae08005270845e5b9b896e40007d102264ca99733023adf80001b06adb9eb7e224c7da8e5dc31468a90526202dc8000aa190b55b700032c6a41a9a499d77bf4842a044c909226a206ba860feb1edb0007eb6d562561842432d82c40001082aa1f47631eda8003d69904990151cbb8605b0000e52b00bd1936b8681ceac00024150d90943cf45a70001f84108333f688003f592f26ab000db22e505e8c9ac287d62042476364e69ce0a47a04c8ce5de4261056000021c4e0a3335644000bd18634ce6d6100158162042b9e7a11d893132365425600007adf889313840c862c4588002e123b0847ac4e39418634cec56000089dc8bf49687a6692230841543216a01b7105f0bf,
0xb722f464dae1a073962000196351498bc1b273e69000b45716e355fb8370dca4219a56d5608550c857d608000861191c0d65202344f09f5276ac099a1b6a002da8cb9a56d82186b50343e86a641f659177139b4b348005b5086118359682d259006869b85732e6893502301770fb202992da8003d82110520b14573400382b98284f65cc00168ad3dc1086118b01683d6594068582c414ed82381ac88ae0800ac3086d80cb502220490933416c0005c2b9824ed80fb51c301775b0000e084509a34173000082116270d05ca000899140d7b92001fa55fb4410c232232ca036695c7842404a5aee18088242482b4b57c000c31a6762e3800088114b45c600010020da2abf706e1b948436d6db2c1b6e036e2dc4178a204cdbfaa154940dc5000b042adb701a79c4688fb882f1430d6510210ef0133397140038f7e23ec8590c4cebb8628c7296a1846b83134b056080019706a695b64cea05fa10ca1f43532055,
0xb0588b484b09814ee48bdac2d046b22270c0002004108e121c89ef0ee1e43e38901a7ac21196b9e7a04cb921ae22560a825820023249a9610696200070c7a66dd989bb37d624e1b8d69e71ce47cc7ac211610a4170af9e90001e0cb888124655f3000080106ae3913de1dc3c87c712034f584232d73cf4099112b05420d7504b100056158232d10ac1000d4ee12c10012724f3e6ad568ab4ac1ac1719621e9b8757d440d7b5604d4308d13c684f48007e87a4218462c05a1119659a40342c1696b01a4f25c2b8e32a109015dc31140dcc50c200f60933d2001c8da2b4eb10218462c05a0f596501a1619407f2c414ed82381ace4162000080106d12c43d370eafa881af6ac09a8611a278d0d600002104f8a150c3146b0d733804cecd5f00089dfa1e99a488c215b701a772e20db17d08480aee510284634463d2000658d444108480c845dd208611db18873c5f28613ea22690003dee46d15a7b7f581624d2,
0x4ce3a48f9570a8992af8005836c01e03db5847adac19b6cba074aec4fa3c46dabe13f03877abcb60000698d44a96d8000f21e69f2da8002b85740683e23f3608f2ec4fa3ca0c8bf1a9712d80000a01448a39cac00f01e9fbb582048f39917434d740e9472175760dbb2a8c867d660005701f8622b07da96595a5f4bab000058934a72dac23c99c7491f2ae1513255f000570ae91f9b047933ce5000df60c8f21e6e18ae03c07b6b08f27c9a40001f03f9b04793e3860002f464d6139a7385d0d64523391505266a0348d95d07ace46dae71df011be8000a0145ce0bd1927ec401f839a7385d22919c14d152c400112adc2c1000138279fb1007e02b8672ac7a40044093e454005b40de0441e03d9ca6483a0753f20440015c6160f81fd8d022000028068bedf408d899ab5064bcd7ab758e5544e2284566cd5dacb59a55cac3d318a572c4b30b06e35a7722e18f7879712034f58422c373c03000086118b0168,
0xf02bd0c4460ff122df5d20004520b0e61d724143d9215e2c45a11b5ff24000440ab84564ddd1b76c36e283c07b736e92040f2e2406a010a855edd8000a0188a980e3fe8cc5a8b817311c4b097318648ea83111cca6e900016c2e85d9d7ba2000ab30c0a81f0ad20101a1e0c9dcd000572e183f0c4560ffd2cb2b4be975c50005750200d71370c0004eb77714ae067b8772ee60ba192736dd800b9a166e0957610035c4a87b76222d2280b76000ae15d6160341f03f0ce1e1c4dbbb982e85da321708bee68004608cc6bdcc000a0d43dbbb760001e03d0b255831067b3365460a301748bee28002b8c2c1f8620f0a0ecadd050ee24068c0194762e1800078164ab067b3231464a30b82000ae30b8800f81f8620f056296550b2b4bea9d2eaac7fc33d58ab2adc8f1912370506523116e8be4e8009372764d800abf356a0c9793513c8a44eb72002c581192b25e4d44f2292724f115b447a6afd66b61396d611e,
0xc455c06dbdb40001182331823105c22e462a02430d890b208e35d20005701f03f0cf682e8b36b8170ae58c9ac3664e21c501a7359a8ceb2a14ad000050e1e5c480d50770ae1000b79702e00004608cc5c3361b08c4620d53896800049493774a2545abac0f01ebdaba7756ea051b40f68005d17b575543b37168f680015c07ef6aea0512bb23c06b89bac002e8dd550ef6ad00310a01886da371a2d65ed00089b174a5dd400013827dd20780f42c9560cf74eeaa87b2534c068b4666f6aea1573941886dc480fed546c359050f983eb3418316e2a93dba40003cb8901aa0c580b139775400287b2534c068af168738eb5be8901fceba8618236140288102220d05d4001282e8ca2ba61dc3c87cb36a0e5219611cc962408116ea19440b9112735400c0ba600143d929a6034578b439c75adf4480fea185c288102304d028011174c0015c07e19ee90770f21f2cda83160cdae899611c942240b7ba400143cd3,
0xac37459985566b708002881ae366d583150d1183c07f34b708002c1b840f01edc0ba28f1f45d31b7700005d6b6e035c4a1c50e205445c0b80002e221c50e205440be1a2a004959f50c2e1f45d31b56f8eb5d60001dc3c87cb36850cb08eb88000ae15d01a0f9c4a87438206e0288b6c2fee25c20002f868a80124258d302b39e742df5c00016f41e03db5970ae05d117a326b09c4452150e68d666a03467595b3c7146dc480ff73ae9c552363be025bd0011362edd4b80142daa67218534ab8544c97000045ab71752e8be8ba636d43b8901b70ae10007db1203f8e11de3cd5e5d300072ee15c20005582a15a4720346a5c7ba4000ae03e07f362dedd2ba22f464d613888a4e68ceb2a188ae80d0a4cd6de80089b176ea5c00a0576da94d4cf748002331af6ac18a860fe20194dc000116aea5d166d7085f8d4b80140ae80db896f40004e09f6801e03d0b255833dc1b33748618c8464a0c3ca3150f6f067d95,
0xa2e1ae8ce51928a681c7aa0504a4047d8fee180039c832e181e03db580801211eb6a99c749134c8156afdab510200509a870c0017440e9ca2dcf028611a309cb55f000e72afc77ba356e728c945340e8147a8252023ec7faba0019c56623d6c1fa4e50011deae84f0a2b05f1c19ba232514d038f540a094808fb1fdf180070c0f01edac0400908f59ab6a99c749137c61fd32054350e58473e3000572728f21e6e19c300073957e3bdd1ab6b0464a29a0740a3d4129011f63fd5d000138fd8801027e02b8672b88a41e528a4e7cead800b6804436011001356a0cd7ab71388a4d9abb36aaf44f9a4002dccdab30f6a6acd79b2f680058b9ad2564bdbbb44f6ad05bd0a3702e103c07b6b2eb5d11935859985566a0359c8dbb9d74c8a4d27b4002eb00d71287040a881af6ac18a860feca4d289250233d09a2f0bf758005b7b888722608151035d4307f1a285140892bac000ae15d01a0fa6c389438206e10c9,
0x17c3451528090d216411c61b07406d3377140f84b3bcb5e0003e880102676cb80089a07812389acd6b26c15cacc00027233acc35ed581c50c1fcd21ab34624ab3000466a1ed781cb48a00e38b8172a19c287f34824ab3000881746af84fb741f186b8901a0818603e3aaa204c9ffb2f57c0044dabe092b330dabe002d1440ba368027dba0ee1e43e0a361b66dc481e040c301f03f3aa804cfc4816e154501e05083186922bb40002afd6661b714100240780f4eaa330a0812cd07914766d00c4816e151183250be8b85022b50832ad000009c8cee60671736ac0e0202b8c301e18f88e25ab3000abec362d2c1b8a0801e3ef3aa4b9198504081e5008544ac9607955f0002d45c0b93aa7540004e4662d45c0b946019d861d5038081c289631f57c00494936f8c0681b03c456d15a80413943b879baaa0ee88b0941288f04a4b4d574004d30f069ed0ce5001649c4be30011de4d44f9384524f115b44f8eae84f,
0x1d247edba647e20005e8c9ac2df4e69ce1748a46722a0a4cd48dbf16fa000410833f36400003d07e572b30000780f8ae55f00135a6d4dc9bd37eaeb860780f4fc8730ea649c30000e41d0c955d0005718583e07e1c8399f970c002c5bda0231de4acffa4b25dc3598abb682afd66ba364027851b2c32514c7a8f76bc105ac9b057008800b5765d3f5af0008f1608db7d174c1e83f2b9658005afb216b26c15cb2000010024b2f6401ed961928a6d5d03a049fac800000512a2d2c17d001ae9bda19036d14a870f24ba81a83a056401e0d37d904870596000570b932492406c1f878a58179c4d90b2d6400004eb5f6c064a290b340cae336a040fc6ca321b69fdc480d036560ae862b5e002d81c7454a024148690b6c0005b001a730680d11b6cdc1fa32b60002d238950f6c0000200496bc1e85945232064db87d174ed78002b85c833daf00159827851b5f6b26c15cacc00010024b2ea22d59d5b5f6bc0023c,
0xb76001beda07e36bead8500a27edbe8001928a6d7c7a8f76bc00338b6d6e48f2be7e8ba0748f14fb56c0004fab6fc40028873906427dab3ab6e5be80058857ecb37d0aa16df8da0b762f464d6166a035210db38ab10002396703508f5c723ebb2dd800511065f8db0b722f06ba8667e1fc679fa0c68a9f8800670479fa5b5b720005a8b967f6c00007d102c52cb000739682d837d582ce08f5960a88e46a2ec23f71dbe80017a325be9c467f1043e9fb19c18d1537d00015c2cd5f3f1582d007f6fa575cd00d19036c8f9c41aabb08f22f1a6726d80003d2b1160db00a2fc60cda06704791e3f41b6e683fabc81c3bd620007e24048f15e01a47cad8554c29cc793f1000e72d033823d659fa5d2b6b6c11e0db7341fe070ef5796c0000500c47ed1508173234ee40ce3916c0000ba1768c6d0000ac05741a91f64828533a7db6a3c55f596000b11beb9c832fc48f15e01a4048f95b0aa985398f2588002daa67,
0x636ad3210b8189900005b2ac19ee05c25108a6e928190c8aa42c8238c36063231ba6000608cf45f7480007d10020506dc2001282515af5102e05ca2fb80000f4dc0b4103ae155b192df4e2229b90156e655b0017208f15b2bc036e40000a4150fb22a2b14be9652eb98002e407f7343699c91f4ce9f6daabe1e37200039882b679150d067247d33db51e0afae40000a0144fddc200020040b991a67de070c938833acf22a81c0019c5b923caf20cae87e83a477aec81c36e0700073906428dbdb72df54307f100a21cd0d93943699c80d23efd4795b523c404ad8554e7700004a09456bd440b51702e518a860fe7e91785f3ea2244a1a10520c8ac831b567512a5beb7a0003e880102a42520b71707dd1905f45a304661ceb5e000628d6388df4000115891de92d7303f65dbe967b7b682dddaf6716e48f2be7e83c078abc0fee686dc0c1a6bb074ae858800144419b56756dddb9b7a0002b8684527d2bad76,
0x38080acc0e000759c50c625f04aad8000fa200409f9520e66520b71707dd1905f45a328663781448705099c040578069d381c00027bf1739681f8800ab6992d056081d6f45e8c96fa71114dc00ab732e45af4c8001cc5cc23d678ad8252b37300007f3f4e68318db38a034fa8894fd6aed7daf000e620ad9e454340e291f5c83e47e275b98002e65c00a68bc69a41b80000fb22a1a14bce291fa5d4b0ac91e5c8ba87c8fc4eb70000338b724795f3f41e03c55e07f81834dcd0db5d03a5765bd000fd6e1560b7a16c64a29ac0002b005b2ac8a4618c87341fdcc0c1454188ab80d23e7248f2e85ca3e081273b7a000fc1fbabe1a83fb9aac0320e22292bb730068d545e34d9ad6000015c339567ea001ce419ba6992dcb7d50c1fc40288734366d59ca3f4368e580d23f6bdfa8ee1e43cd3926400018c3295b3ea0c4448943436bc004a0b7b70032ca2b5ea205c0b950c1fcfd05f3ea2244a1a10525648f5b5,
0x1a645c4da3ac0000af8590b6c2c3c0a06292743b95d01a646d1c0e000c348f2c443626eceab97123a55eac400024051da331ab100004e09efd5182331709900049a89f2708a49e22b6416226497732e7fd25ae6986b040eab72fa944bda4e7cc409f4b5e326dea61000a220cdb918f6ac0e02038c566e905fb5e002505a0833289f887d81ca205a8b81728c54307f3f418cfa889b5e318ea01c0405660700047b04a66cd199f342d7800ac1682adcbea5032064cbda4ee683f9f31036ecfa3980d4304b301c04071eb00007395802dd5ba5149cf98815107d03533618c8c46c560001282513f10faa205c0b950c1fcfd22f0d158000441948fc4003f14c3682adcbea512f6938c93e6206dea61000e720cc760a351e0755b97d4a2dccbda4f52862a86100a22a65ab04153aa795e23e985398f24c200114ccda0733e814129a3342ad80094128a0728816a2e05ca3150c1fcfd22f0be7d444894ab63692a5ab,
0x2dc5c5af0d4fb48c9666161e22409061016ededc8001702e422f460fac2d8b961022e0b8f020a43d42256194ae5730fbb800005b8b8b5e1a918bed82e5998587850832ade85b6102422413a4b63c483ae620095ae4000b808bd183eb0b62e4ab15f61022ee42ed7dc1a8b35cc2ae034c893c5723ec85a5d1de95ae00000c6194ac30a04b730000f020a43d2bab70c42544b899433720000b71716bc352317da599858781416f42db081211210787727496ee015d28cf3479aed1e3700000630ca8b5d88cab80001f7dbd0c63cc8015d01a95985052b7a000b0a2e050304661d9b7a0024aa64b7214028befb5f71519dcd172fb0311ff1e48b9e61011a29582a201b8822cc609450b6ec00204b86e26e200d0a855edc80014766c5021b93a0008a2c47eb6e5185af0d4c2c3c56093a575620000b64518408bac055c32b0a237526ce994b720005b8b84656bc0006a6161e2b015d0c7274ac025614196d1800,
0xb56319de09b4028ac2a055b8b700005cc40970c3cc9d402151420c21a48aeeb0000a014519dcc0002dc5c5af0a08c502079147275de8d63c4a10695c000013827daf4662d45ca300ae19d18b0c0f9664631d63a8070100da50a250c7dbb000b12dddc061b6e6e65d60ca806e207811626cc630b4377343118d01a274b2285bb40d6ec9194ba968703cc20441d7c26d1eab1000415bb3764000b5172346d83ea7d8cec995da00175eec0fd34e7815b41218c519f6dd9000f32e98f05db76000031274795f68dabae001183efb8b736e985e1ea404a59ff45d4be9752c2c57588ca5d1e442d2b0544db758005d616a2e468bec8821dc7910b4ac1520c1134db758005d67d83c885a5720eb8c602e9bac000650ce3ca52a0b897132ba48621b120adaeb0007996d6e980016e2e2d78637da8b4608cc3b3721f78655f08044d94a7983c5f15cc0003cc802f179852ae40007eb702e42307d616caf9184ba3f12c5c0,
0x8f68063d0657df74c973e9bb00013f0971329fc6d1e5bc2f30703e2bc20009714a5e37840022c466fb83286ba06806810794fe368f294a79838070a5dbc0001193ed0c6464ffa2da5e58a9652ebbc002ef0633ff5eaf00c6bbe4bae9dd85d77600022d462fb65dd7919d5dcb11e525b77c63cbe82d2f4a52ed1e695af00007d304a81503bbe001192330ca31900a2c1171ea094808fb1feef00022847ae9dd85d7774000b71716bd18ddc0c68103c8a393aef46b1e21a4a12ee0003fe8b4608caa5f4baee3eda585888c92d7d340e81412bb80008a11e79974d768f17c42484ba84bb8002e2dafbb62d45ca318821dd178570cec32ccb4118d7586d1d4038a144a18fbb6001192330b68b2940c6a4f75aed1fd0ee28dc481e3c007d8addb000196ec9e003807cb200d3281f0b10626197680001e046592ec800040090f05d60001a03530b0f05980e0202b018cc880d2bb714005bb61a080125c03c17585ca31,
0xb8a0005c5af5117010207c81ce2ae00000c6194ffa010f0254d45c0001716d7a86b7a2d45ca3145e15c33b0cb32250635d63a8070c7dbd0008c919a880b62551652818d49eeb18f036e26ed1fdb7a002ddb0d049136dd0790f8c3100b8a0ab03aeb5b9132a205ca3145631adc8003fea042f0ce45f6e4000b8198a054409981c002e03cd61b6e6e1c0e0c47fedea86112250c63cd000572e6dc30002dc5c5af0c6fb6ef22d832304661d9b916f40011423d066e9c0e000fd60728645e8c02d8b92ac57d84089502328675a331c63d848780c455c06b893bd581f58312cc1a9f70f0298f35e680004a0a4ef5a30002dc5c5af0d4a20b330b0f1039f6dbd0b6c2047448233064799004ad0380011481d68e070004c8c36dc8518bb752e9dc0000b123bcffa4b702edb0d040092ee5d6b862e518db0b571696092e18cfb08c5df588002eedd840970c3cc9d402151420c21a48aee1800bb1778635e00c67fef088b,
0x28e9752f1074b57014307f100a205a8b98b0734632500b2558ab8627b40005b8b85111603e87f1026544759b430165938622ad7000007e10420e5221b09c13e534a8b7a06c0f5c0b502e5592a4b8a7500f9981132a54eda80002c06328353a22ee28006bb716d45c83a8d44338b04aaa0c3c8b450f6a00001f3317203ca831322c0e7c5b28715c655c8000a1e698781102d0cf35b95219c4a5b10b315495c52b90000105d6160d4433a830f29545a287b8a0005b8b8b4c2c1bb81f77c201508783397000020f7eaf342008b50734c581d6b72751280592ac53c06c902af6f45cb768ae189520802304dd5d0f120e95ede800b7a0a0e78ca76b11e2b8808b650ede80068912c4c8c05016f4000b7170331503be1336e400372952f340044022b26ed02c479b496dcdbd61a0801244db80a1ae2a8816b1043bdab4081950087832425140a871a2b10000953fea06614c197e6383c0a040286c2a8651188103ba05,
0x2310592e1014b8000ca9c466f6f812b778b065c4a19c4321889d334183156e2800941289ed0b61742ed29da848e1382780503607ae2dcdb54a0e6987c1602c6cd8c365619cea01f8901fc472518aa188ac059257149ed00056511e2bdc00ae19c3f91882d0547e90e21e9d2e6800b4c2c1418780f36a8d13249ca07c2c9d0182221d45c5000fd402dc0103716e42839a61dc3e0b016230ecd9cd04a0b4ea25143a6583108e8911618d8898aa4e8028000f2249402871a3720003be89716c3fc458aa4f6e2800564ed43fdc00002e123a53b800141282d09f698582830f16aa2bda16484609b85982c53e482e91e243dee9014ac014001cd88e30461a8050624ae000010420dddda8000f69f88770fa1f943cd30f0a205c5b005a34543280354251ed000b50f680d81e89a13e250209ca1e43e283160e2aeb40e7b4001ed44a8b5750289570ab71143cd343820544092500345ed00009c13e483f589b17416bda,
0x9ca07c1001189419da01c71a213827b240b2d656ea584b250c08800256f71ee9012310596e800389734688c13d2909a04410fac159c3bd8b4b043f9a72790548cbfc4ba3d4712dd3d200033b3d60a1fe2c11982d05eec3f91e8c14004554ae1a8aea180cac140044b8b64f52b8003d28e59c3bd8b4b043f9a70624f20aa570a055cae8543d2001acc4b0fa4652f4261e895c0000100400c2704f0ce8c8f4dd38aa8602c9570c5241828f020a95cf480081e3f086a5960a46d828008911609d5d80001fc403beba60014008812468012b340c455caea1c0b37340007e10420ed40d877b1222c06741e139df08034e07ce2219b940943113a8aacd060dc5000972d881b03d1367282067071c6884f5101f620a5c000712d88d1182a2040286b62001408881246801282d354cd02f062128866d88000fc2084188bb2067a20a1b0ce13827dc5036078cb89434e8643101fb6368a240c60b2cd068a3392114895bdc,
0x89a5883299c0f0238ccc54b3afb495119824f740007c7130380f38a7ba001ed2860fe201440b51728c5178570ce1a115d28a4e31aeb1d403807d08894346f68000b8b5e13834288b84f680007e10420d0da0f07213827daf4662d45ca3046215c33d99a5149d5208018c7500e01f4226604a2590007a52cbda7baa183f8805102d45cdb08821dd17b054262244a1a10525659d8d150f6ac189e90002dc5c2315101f440081b2d7090db0545a304660ca3b20a4ac1592c40c4ce07811cc3c2a1998a9675f69198330487dbdd0009716e8b8172a1ad587f1008bd82a13112250d0828062565ed0000a6178ab305000a22e607d10286d0e07cb36658472dd00112a2d5d40a29714307f100a21de8b51729506d5be3ac970000b717094d440814381e5418995003292e0007ea992e12881702e517a590001f84108343683d321e90012524dbe301b241ed5d59a61e1438af1622d0e53374b836ee29e903607ad55a1
]
private def chunks_g0_1 : List Nat := [
0x50271a4348290b76c005db510b76e1305454304661c45ba001faddc7ba8bc69ddabba33c6c22a66c165148c938d2094048690af740023209c1aae12840f01e4b35dd0fea145fa1848285c32ddd0011222c5d87d77745e9197f239873abdbba00196b7d4b28c5ee86a1a6cd9418780f2361438bfbbcf740023209c1a921340b8459aee87f42e86032dde001162ec11982d05c7a1114df774005c1bb68bc678d8454a06431c6905216ee00019a96515231502362431c6905216ed8005117082704f4677040007e10420d0da0f7ea13827bdd45e8c069dda4643619b5c15061e03cb75b78a1ede00019036ce222919c71406a2a66a14aed000004df52ca32abe335152315012186c48538d209ee800188354e2259001680f4d254b2f69eea860fe201440b51728c50dc90b57128121d489a31ae422bb3e154f480003e081944900002dc5c476b5ef7518a880fa20040a1b43814031a2d182332cb0cab4656410024,
0x396035c4a87b976ac0fb750f066ade0004631200f8231b0782de0007bb6f0668d745576d18a811892191485b89a09242c8238ef74005c10ae1a114a321896f0000010061f841083b2083ede04e09f32e7fa3319a35d1528090d216411c61b08c4624478af56c8c3dd0016f1eeaddbb978182a2f1a7774678d8bb471a4148590ca0064a290a56ad9adcebc2fae0191b5ba000779317db04c8a5e10008aaf00c81b671406b8950a1fd09a7f1137800023119c710e50c777ab043fbe87da38477c15bc0001178d3bb48caee863454338e20c9582fadde87f88b77aee800bbaa103c07943824af007f77b1222c0c93888a46722a23305c29335826415f5ae72377740021788b156ef0c94521519adce1de3c1f6c172297800044a8b44f2ef000100205410794337740037d4b2b05debe80fefb4708ef1e6af2ee0005baa183f88051176d17b054554bd098d11122529752c32c1dcac9a150f6ac18add00033c6c22a,
0x112e6025098324238fd2c40008c4670d345a9082955b000a19ee9f97d0a20fd04a45e33d408891286324800012a280faa8e31d30a5fcc17d00004609d318f7400087588e696e8c7394369b8c1823eb10001c41b47160c11f5ba0004818c31a2748fabd56caec7eac4000dc2dc26100135a6d1e90e01c4fc9e9001574fc8730ea648f480070d57eb349592e986cc2c40227a6de2dd97732e7fd25a8f56e5f528a952f693bdda9830c640c946305aa754f5061e5438bf7d0304670cf66e8c8e401b03d6a9080620a11043eab521e5620a87f77a1a808800454a004948642121431c8238c8c86c3e8000f75f45c150c1fc4049051176d188c6bad6ad9c3dd00020841a1bb82000620c5582ef5f407f106fb4778f3578fa0001147d038070a5db78001eedbc50c1fc40288bb68c5178570ce1a114b37a5149c630dabac72c06b8942225143dab03807cd1bdd0001f84108341e13827a300ae19d14b374676f0630da,
0xed6ecbea512f6939f33e812ae928a124258c801b38c360632315ba0014488f8f6dba3d0d8456b74003e8920b11cc04a3f4e6d6e8c846233c6c36e11e7d029a2d5880014488e324db8510d8462b756e8004b2b1118b9b09434cfba84124a28608cc388b1000286510b124800011a278c63e80003352ca3151436116c8638d20a42ac4000985624779773fe92d73b78fa05e8c95131ee8147aa0b41e843f61cc39d720db734238c92bd1449840055b50d241f40c797d4a0e536e97b49eeb0da3e672c0689a322fa0002891122323d9f95031e915be851033df4000462e684609d512dbe480c719ca28499c60366424800018a3586b9ca510a244347b8f48aead8d211472006993ab600043dbc512326485bc00022c4847baece6a3d57545756c6d37183047ede000394348e441423756c0028918a31e5f36e97a7ceeb19401a268c8c90000df56249017a324e228967556c6dadd10c7148faea5c83e47eab7,
0x120bceed8b517273915a310a615c6d28511284d798005e612916233bb576c0022f460fae4adda7d23e47eab91f6adc44a82194bcd798000aa16d0a5da0002dc5c5af0948c5f6dbc31b04a2100d1f8401f7aed4b61542d9072c8b9865146576f762209b4376f00008b121122e5dbc82ea10655ce1ac764a52bd226425735bc000ef60b06a1e843c88a6fb9c002de0d2506358ec8312cc59c3521b12e2801498eb78000c899401b72c005bc14064e230350d4789de8d6b780010dd5b0d4358b31d93c40d4ca031b7800280a2d50018c4aa19ab600248389a9246e480005ba1e04589b32464c8fabd1cc3a95b0fd202aec4ea1b5d76bc2506a4df240005603284795cabd1d2b7400494936f8c06c9fbab34c3c1935880024d44f9384524f49f942fc53088410ab123bcbba4ab75cd84a5112425f52897b49c619f35082484d192514279cc0c14c20014488d11f1ecc91f76dce623d22b12c3494518e036330e4490,
0xbc19d09de00008bd183eb1737843c09bbc578c4ea8588a8643296406a4e9f68c61b478af08004361a8b344618d762f1800464fb88290f57a5315b894432a14328da2c80d4f2de200172ef02edbba4f0a59e0b3430941de100041487ddd56e251730c0505780000b7182316d784a45aa004a0960c6866e7000116242e5dbc16a2e05ca3118c8bc251d667c7506d03150a225cea140a85810985eb78002addce0948cdf75da2c16f20a85e0ce22509dbc000faede2ed7dd7749e14bb9c318f05ce000ae55e90cbba0001282d3c4338ed5dc000fb6245d82cc1a8a3bbdb357380010521eae55eab7112431410c05cd6f0000b7182316d784a50173a0b897ab756c005bc5e66353fc12884036ee0b5172739188da5e6002ee09bbba1282ba327dc368eca1b7bb0547eabd299770002307d61542d8f91f85950e25a0c577400191bae12829a330ab76a223dd1970547cbeabb8001183eb0aa58cb2035baf75c0008b,
0x57a398752d01e43cd39549000e26a491b7dc00179914b78bd6eb84a0a615df70b9b60461f62f30008cdf7055b897804598d01a5908ca5a4ba41df7000bb4240c680d2c84652d25d20f7800022f4601542d8b9baf712eb8002bf76c8c2f54b0974802f50008c1f5ddb0aa16ef008b13663406a1b7ba591429194ba461935d7bae002e5dda120f74c6a8501b75ef00002be4612c25d1f976c000b7b5e129f68e12325a48c44812028d2d8fc31a0352c16459444df7855b78002482f30ee1e43e0a3b36e240698c8822d507b164142820ba84b7976ef005e18082044c1520afa97980045e8c0695da2bf772f000016e8c4650d245a176ee5cfb7800179dbc31863406dcebc212af00b51728c4631d63a836942bdd1297884da1b0ae19cb02f300172c18b9d42614c2f160bc4001192337dd7803c09bbc50544a09d31c86c15b9dbc00008290f57a5315b89473a871428651b45901a9e5bc4002f0415128276ed160,
0x1b2a0c615ce0013442522c46431a68800a0733e8155b0008bdf5c451a4a0d420c712b77c7c8fd56f344000b71716bc253ed9a01e04589b32464e6780db9d77c8012d7de591080659a00005bdcb040091189679a177c62dce320a0c695dc9a00007e10025c96d76c161ac794a1cd00013366741299f346684cf000bceadde150cf76eba8191330a445e0228bd6f12300b77683c21331d2fe60af300014c2ba13bc40020cd49bc178000077b78a22208b5bc2002f007831c64c06c82aa1216a982baad562aca5a227060658d01a277af0000b9777480dd4bb4961f48c0217052f0000112250c65d70002dc5c5af094a22de55b228fb4708e32325a6241184b63f2eddd711c634069645941562e913ab6000c9ad001a44cb245d0ab75c00419a92fb479900226af6ad87832573971ad022356c000770f966c5018c11c83ede00056caf6e591e297752de55bbb4fa6ad8001182395d93c3516f0003ee5ba1e0c991f,
0x16e2e2d7a31660ae03b8791476f1420ca45a149052b80017943c5a9570464de4581206341ab320b6810158632a0ae0005a9378ae1f789031a0d5990550b68055c000bb579df7ddd7de002f32b8570000608c545a14831a80614c3a434859040bad4da90006f2f38907bb0487eab85763a55c0008b17699903528e650a52edbce0015cabd1d3798005e1bc82dc5c5af6617943c5e62331604718d06acc82a85b40378400419bcc238c68356641542da01bcc0022c5da28f136f3000326c2c1a86a3868103182b2a1794002867bb75d40cc2bc48c02ddda0f07fcc74bf9837900047629f1e25e47970d2563d4bd8f72f9af4d1001242adcd00ee1e451d9b71206c0f44116a83d8a81f140a12e723116e78268c90000328691dab9c002685ce0f022c4d992326035085e009578c5a8b94568c4631d63a8070c709450a36a680004588c91986518c592ec81f3c178c002300ca58cb201fbc0002e5820bad3445ca2b,
0xf02c45a337b620981715089a1482da394b8002504a24b82d85d0bb4a76a02704f00a014005bd4b813c2b85989a0b6f74d30f08604028817311ee425c0001dc3c87c507290582506f103af70000fc20841dc109c13e524a69516f6de8008804564dda04c97b2e20520aa542961ffb2b4be975ed0008124adbab982e1183053fe8baeb8d150b7b0002b88cb7a6f0c9493779ef5cd30f0a1c578b1bd436d210520a8154a852c4814be972125700003ca83160cd82a059b897ac000af16872a2087d5116f9238d8bd40003f08210683ef4800941289f88770fa1f9438af16875adf2471722e9445e7000cb633de10011008ac9bb417855c5e70f228df7ab800179c5a8b945e8c4298573ff75d428dab7c75af3800bce1e04598d6161502cb0dbd00b81a964bce000e01c30637a000232661796f28007de241ee98d504a1465da905cc2829055ba179c001be38070c145a900176918053bc45411752ca5f4b9f7800,
0x16e2e2d40ca77c265405f00002c859aa2b622dc5c5a8194ef84caa0be00015c5eb0f09dc59287bdaa204008150c2dedec4a03113428a1cbde0005c8d1b90a00444a953b7b40003670711a358010300681e0540b256caf0500a20b62e92884e54c9c9474ec9dc88a770017ad41a871637ac000b21677345c0c53c40600d288100204ec9ac05a0a4a80520a6864ad062bd60014307fbb56c6cf8520a8542962134954be975cd0001e43e4979372815c0b216728a534a8544971440b850c1feed5b1b3e1490988953d2a55c0000ae165285b1000a0c5825c5102e14307fbb51340c44a0ae165282b800020040899502a185b8c019503952a9e54c2392e000b30ae2f6c65bc32524dbe300b7ae6987850f6c4588b466e9706ddee0b216edeb2405c346e68050008e4290540aa5411bd774255e6bd5ee000138278570b374d0c5bd0001f8415c1bd615c2ccd30f022cae19632a094a806232e8644a5b10017ad43cd3,
0xb801e03cdf24a6a1edededb80000590b31931182a05954b7c4ec817032e0858a4d0a057af9000170a8c3f89453f1222c0d1704464a3418be2002e007cbe2a0c58a87b80000590b31937c6f907fbe62e0ec8170337d05895e0a0a1040a9d11d1182a24dbe20013fb8211d7d00028250a2c6f980042886c290964277c80004e0ae166235f11717c04729d1029faf880069f7c43fa8250a2c6f88005431222c5d816301c8c8fe8eaba8892fcbe200214a535061382b8591602c46195c88d7005c5f011ca7440a7eb80001ddbbe1037c00024f69f700310812a00a0d31ad030068129e4b80000008b2166326362a28dc0d858a9e54a53c4708f54d1222c0812331d61490d224ba85c1d9032761df04e428148a8029852002f78821077042704f0ae164ae5f0be21e045ca988c2c9438b453a2e53f0803b2864311506400a2f7800be22c059283be2001aa5b10342dcaeaa1b50189250cabe20003c87cbe0a0c585b1,
0x1002654f8b05402dd412a00006a80c01a4ef1448b1288329dc002771602cae295e0a3174944251f64e6220520a854296212a5d4bd258b718ca1846c244ee0002b8590b71749421884a236548fb849714005c08804564dda0b8a1e03cb0b0b2c340b8183862e05ca31bc826d0dbdd778a146c8da3c5700005c50ae1642d95c6640600d1914602e0ae82d0c4540a8a2e1820a0de5c5000805868180aaccae28008cb7864ddc0bec2c0595eb0f01e5438b4388cdc631c8bdd706f4da81b013ae28262a014926dc00017b82c85b6480600d02d2ba189090923597b8001ca66c164598b43977040c81a50e1f0d6881132ef067280bec000580b25077ac004a0945702f4dedbd61e03cdef1657d5438af8a21f5440b8172a183fdc848a15d0ddc000045a0b4191eb7d40038388c0600d0540b2e08ad82d35820449281510346f780016c2e85da47bda002f5877948ae2f58008df51a385458e529a3a4a8bde2e85dda8,
0x300680f0232a656caf0500a4540aa029bf20002c85b2b89dc275f88537000001a04654caa15d0c454014c29001146f6c4d8ba4a13b80029e016364b5a857003b07a0f664a32de19369dee2c2912220841de996f2e2f90b0bc97defc33802e8e4290540aa540aa8504782d0ae9c804c0140004e09e15c2c95c2a45540c95d050540315f80000600d1c9b940b6fb800394cd82c8b467005c0c23c0a0144aadf20002c150aa218ca746a8d8504a10405e40006a80c01a6710a6148001642cce55c500015c2c85b2b85759b0b01648603108011a540e482d2a268414429001282514a494d2a13b879b7a234489aa030068441a78522e85ddedbe494c2b8590b68613b800502a1a148b82bc304664490c4540141d985200254a7f53c2d2de8000ae1642d95c2ba8603108011aa22548b94242494ec29000a813b8ba1777b637c728e90a52985988c2c15087fb7a2e14127700020841891952a785a29d1729fc6727e,
0x34078119533481fdf3ded50c2e14407d9491448b1288337340001e09c13e7dd462a93eaa28292a129a543e711d5dabaaa316e2e2133810f8e0858c4449219c2ea84102865f3800166330edc260012a62912f8ba2e85da9d102ea85c3e724c50e05c261f8f9c004cba0752e8154aab70a64a3e3036078a8053b9a1e03cdaabdf7042c85b2b8188a901f2a64622b8b94fc2010cc29001684d4219040188ae44a0b37bc002839a6f8ef58770f82c6523f132c73ed301e194a74412510c414595dcd0011b27bdcdb837a42c95c09d7e214c2900132ee68780f333c8b27f15f7f2f7ded8a21f53f0b81a2a183fa8112486ee68009f77e4d54fabf42caf78ba176a7440a7ebe37bc000570b216ee007d2b89f9920b81730a427245bf800235debbf81f63827e8de2e2f6dcdb9a00235ca48ef32ee0479bf42ce67a9e0f84593f8b18a37eefc9e2bf80005d0bb53aa843f8814fca085c5fb00112a2d12525d092fd000,
0xb9a1f841083b837a6d44a4bde138f10b3168a0d43db93c0070a81da19c3015208042a9202edb90002e85dda8b500000f023048692f7800b9a9def7ded3c42cc5a44abaca1e075cd0013eea34faa8b29af7ca89537e8599e253c1f2fd8b14ff7bc00576bde1f2badf43c42cc5a287bde0005d0bb4a62cefa08e42886c4b2a11629210985dbe8002f8df40a0146f85f400087124081162a12fa0002aa926e98170326a00e1502bc18af80003542390d88135a05c0cc4a1667885d0bb2bc142f85ef0000600d01e04654e250ae2b65799407f0ba194a80292a8142f6a861709dc3ea884ee002e6def0ef1c237ded3c42cc5a287b9a002524a69517bef69e28a22cefadef00013827c4d1742ecaa819be17be54dfb162922fa07c65619ca901c2a018af780011d5daf787caeb7f2f7800543122f801f1622e0efdf0000e0af88b116974cd381c492935420671025402ea19bf8000d532b0ce238a944803f7bc00018,
0x3e0822504e09e9202e86265620ccc09942d6e40046c9ef50adc8780f29dc3f082b837a6d44a411613827ca64212a254a7f168ea05ca7e1009543115003869c0c81a2aa9dc002771602c9438af7fd7c2f8dd3894081de87f3509dc00247bda2e6fac510faa22f880009c13e7dc4d9f574c4409217529a544a953b74c001a2500070689a8ba774c0001e046090ee5f00002dc5d8c650c201440b91a372140088750ff800277354e0c5b0ba1777b67dcfabe2ff9298b31937c02821c1256a80e4bf3501fd4fcc298284d3b800ba77c0289a8038870491a2be00002704fba6554d4019038540d1382b5422058a4d420175ff0000300680f0234ee54dc10af1622d1c0df47fc9dc0004e2a80a4a83fe7fc002f6dcd8a21f5440b81a2a0543094be80008b1288337340004f9f73e9ff45d2504bca24274b0374740ea5fe3b15ebfe0002e85d9dc697122f885d0fe3252485e4322062d92628709e05bfe1fcff8005eb,
0x328064df30d19c55117868b3e00143d011b46f94050d45b446884790001f0c830c71406e0715037c1786722f8520000f024322ff800465bc326d3bdc57fd40ea5d02a950a5f181b03c540290538f21e5438b1168cdc315aa47216ca902038e3453f0804329dc005eb38c7299b05967167c100cc88b1e40046bbec2c23bdeb0f01e63ca87168cdce401b03c54029239bf17a6f74290010a541deb7fc2c4e53e3036a1c3e15038c300650cc46a1743106342c20040c478ae4620b1377b3054873fe0012d5ff3fe0001e03ca871622d19b9c8036078a8062b548404408b3450a400283bd62c4e533650e1dc3e1cb032069ff5c1bd21a8aa84f7fc000d51ad1002044ca80180328663a811ca925c4b741eff8004a09450a53bc947c606c0f150b721e03ca8715e2c45a5aa3acffae0de9b5022d0806209ed6d3b800345685ff08835007c102100ba18ced8d149aff8002839a77ac3b87c163291f89cfb4c300651d4,
0xba922148001742eef6c480fef9c580b23b8f9c003817ce2cd29be70009de2011593768214c790f01e58585961a080125bb16e7013b8007fccc82a85b4031e40059f8521e03c99261664edd8b78f27000e02061a63835599128319428da3c50a400231bca2e6dd8000460918686ab77666ec954a500ae939503fa1763c8007fccca14c79b756a1418c71b3664e1a84b7206d8506561c0ae148003c51e46b1c0bac071869be1a174cc7a850cec304a4790005402f8634081a9858a02cc080c78954336e4000ce1ad6a64e8000ee1f2cdb8985206c51b0c2a06f82f5d33c56a1bc0b55082824edbb41f0a4004b5b3e1e03cb0b3260640d1c31707000f82061a1a8aa59f000ffadcdeeb3f6a1418d938605c0c994b3e0003b87c146640c930c036540df05eba678ad42831b2a8a5c4b741e281425ee0003306722fba600214d9fb50a0c6c9c302e064ca5b90003086922bb50000f14608c31e6af8d63817580e01f,
0x2b8cd8228c772336c000420887ae68800a07416498009b73763c80022d1b27bd428dd3e6a24517ce002a5b08a99535c08008ef3fea3c934ee0001b8382b86a8004618c734402cd570c0140049592f2aa55cad95f63a6d0059af36402800abf59802cbb9ff496a3d734ee1d83d07bb312d67bd42325196f0c9b7ce1e63cdc58486a848882bd32de5c38116167d084bd97c9fc5a29e00a000280512aa05c0c9c9036540311cc66e2d2cf800be4e040ca100a0144aab81001282514a494d2a2de88d1226a80d3811602caf80b7176a1a3c800702e085a381000f9ee2c2435420841891bd351aa2de47022d0e58198528f0280512aaf9c0004e09e556148000300680f1c93982c61200094132e514a494d2a1501aa0300680f0232a6f9ead9168a3702fcbe7000f9ee6c2454a2d214b827ce000580b28a2a885a1dc16e3194308011aa205cc2425f17428a48848001528b481ca183f88011a77d4431d9520705c950,
0x138e4c20c41354000610c618e88c2104344f63a415509095491058e000560dd0c11a2c15c807f100a4ac70009b6cda6e842180e3e6d80018431dc784344f36cdd2209052126d800183264402829b6001c8c4eb4f36c210c518e324dd3e79a2300e50d066a888e5b053d02204982e6d41f94289432d0c0005988f2e466fda788125186ce1b1d38ee31eb9a210cac1ef6161dc3e38960a632e00c71b25742905c11d6eef28991406608cdf217434af40b78604e2fb0e01c4999330004e69e93e8fdbec000ddc572317c8001be6e62daf70005092646a1bebca002cfdc0b800003c07931c7bc20dd79c91045a8b63380c4e1dc60007ae1f44e9a210cac3057ce14add8d03c42f4eb5c000087d128c5b76000df1cf16d67c0058e0f01e4f7b0b084118c982e2b5638001eb9a210cf795d7120bac700008171aa6800394cda6e842088300670d0396cd5118c905cda8414b423115e8280038d20a86c84a1ee3a6e800,
0x9a210c681ef71272d415d73d08941705e6a8120b440400163a021eb9a210cf787c7130c0628c9a0b75c4cb90094a08601cf16ae4a0200031e7a28282d05d73e828006a97a0240b567d4140050516a2e4dd9cf05b0c218000379416828008606f05a8d143ecf8240522d90c0000780f2638f7c460821082308812464eeb9600b05941759f8089fd428c5808000658d1809010000c71b26f2828780f2638f784108611aeb88812464dc69684fe5942c02e80832c6a1beb1c0011204a0c6589110b72330109c58e1c038968404000b616f2e11fb638001eb9a210cf78770f8e2682d8e05a0bae79e82c211dc9099a0a000df5ee1322d9c944108f6380043005a0b8dd8ca50973c4c9e8a0a0013321f0a4154b64300003424c89989263cf40319241202f1664cc000d54d5a8325e6bd6387d13a6cd654ef59df3d4d4cd26a4e49e22b5aab49b99b70c2c71ca66c10a6e8c01a088e82b3519272c3482e4482f1b507e,
0x94916c7000a308510a0000f41ecc951d0014728eb5288d7003e18c3202390a21b086282e358e3862d45c32a0949110a00003006816976b8c0028cd1b2e870c5a8b81729112384a1b45ad42dda7bb70000017032d4cbb49904a0b4ed58e001474610c75074740051d5071280b8181a45d0de0b51707011eddebb4f760ad1d0003668d0170334643b87c3231246b20b0865d816974b5215468345a3a0008b517a3346ce18b5172fec710e44e3470000180346528d80018e364de51a00005c0c994a320003c505032068c94460f670c5c8d9b90ef28c0000ee1f0c61927a6394473d2a2e0003c079327414004d5a8335e8bc9787d13a554d94ef46255cada32f9e5751aa9b0123249a960d9602000b311e5c8da79294760251b9c1471be9b9375388638c9394300681cb8607ae688433de1ddc4a821000b9420bc6a812220c040001e03cc953de10542ce432e6784a430001010dc9ba6fa31c648c0394db83c1eb,
0x1a081abb575491460005193862e06c9c0a02070df5170001e03c95ca0b4600c81a88d638e18b81b27014381c1a26f9de800428d4a23078a386e6e05c60ee1f28b98c11c6410584341e281dede5396064131ba198ca82524f4280005f0da74d79400116a2f45c00519a365d0e1dc650f404dd50d17ca011fd11a21718000bc18a9102516bbb4f7429a821808fee30001863254cdc00017b68e5c00ee1f0c619011c82c21a0f140ef45a8b874c369a98196541292251c000a120bbbd37870c0d02d18173edba4a77a0000c9266a6f49e98da77c12886a6f4e0441de8004286e4610c618edc00b8182e8a0c3c079a0aa1dde85b2d612ae30be17e70d0a00048491c21a17bae6394b82619c722e3000498ef4218557ba5ac2521777a002f6a14b1c1dc3c87c318648c808e41610d078a0b8c2d45c8d9506308dd82d2e816d1ea14000a10610d2378064dd82505a5d02dde568b71800519a365d02d9c316a2e05c96b,
0xf1414e4243086154135aa31c221083bc0008523bd7377b089ff1747781dc3e44932006cdd518b8082c218ce1a015524214001465de5c0b1d7baf90d46da06cdd0d07780014aa9c17b1ed1ec7abe4000670d3374db40ddee00070dde5e550e2f06b9c003808142a4409463c4a095654ef0000be1a26e80e23f9047006ba9790b21af28001b036541a87a022f8611ba036a00c823d0b6259de3bc0001e03c95ca0a0640d1926dc5d28e1c384430863b70040a1ee335a0947200d98e128c82110009ff63ae327f50e2205ec7b31d1ea81493a0e8f46742283049e843f68440008b3f6253088700e14e5088000bf1a0368dd1c29052fd2048598321a624c698e4588cbfcb8c00209cc798e002c72955382f63da3e8f5638000bf1a88f82aa43b1c0006c0d950f7205f24777816c6323da38002f6bbd7fc5d28c5193862d45c517380070101be1a263d2204a50a2504ab2a77a0003b87c3211240da0b086154df0ce,
0x778b668ec77b1ca1c638d917a9fc4447b8f48f51f0d21aca143f880896128671ba48210d91c5c24efd89abf91f83f56d3bc0003506dd18086ef591dc60347080f9c80366a2d0d8e0006e68d0c218ca1e11043646069de974b8c154b584a39085c135a1a3a0000cb2308708a8c1b950e2f46cc774fe2223dc7a47a8f8690d650a200671ba48212a2d9267ecfe09a0fa1f6b656c80017e3506da42a30000610c618ea1c5fa42844001913bc8454600c01ab9ac8c0f0432e0f44252881b347143a181a225140bbc0005d0e1d1ca30000dcd1a18431943bbd386a200c01a102724169ac8440005f0d848eef400017032c8c21bbc372ef6e6bd151036543dc81a26e8149ac7780003e881358f448c144832f440017477a1368e3bd000a20405c209469d4301c3446f84427f19832d273bd000308630c750e9085f288b8412926bbc0014750a49b93f286e2b700305d1de0779491448b41624a8500028715e2c45a283,
0x7f4fd8a35084e43899600017e3406a0da374a0c6b23f9052fd4107f90b3062445890d3108ccc698f7e8000193962fc680d41b46e9418d69052fd4107f4811222c48598321a6211998d31ee30007f26e63bb2cb8ca1c5e8d94ff1ee3d23d47c3486b284100a15960001a836ddedc65097082535ab8c0000b8196589fd438bd1b31ee3d23d47c3486b284100a159600017e3506dd18086a0ddeb2c508202e12820ae3591f32c001474e558e7a37e1439cb034358ba2860fe2005e1c0bb49102516b65207efc80017c340e328147f43688d10bf00000b819396340e328105320a431ac102a22428be47f638003f93731de65cffb1d475e88d81b37d45f3bd1b48f6adbfb7fa3928e800386a200c01ab9af45e880002e0668ed1d0009fd438d98f6a223d080b84129428d64936380051d1a2ef46d1ba5020a6249ac12d474002888c020630dc20946b0149ba1963412485765893821d1d00030863a837f20003c446,
0x954852324ab9352b6574b06ca8500021474d196f4bbc6597168e0770f21f1914491697ace5a0bbf88500015c50f1ac008af1622d0e52838c01e0e446248610e0203b6460640d17404d472d0b5a42e12a8e0008cf7b64dbbc0ee1f2504499442ce525f58a2ef0003bc6a42cc5a287778000595edbd61e1438af6457d62887dbe85d14451c7780003d07b644e980032c0ee1e43e32289282c21dfc77872dd35f86580000c81a2e8154d688140c23907dfc000342fc281510266fc0007f26e5de4cb9fe9ddd35fcbfa2050788e40c154ba01803556c8b45117a731de00034c6b40f5fd00020040a8274a349d280002e064e60bd1ac3662891624d05c40081504e94695fc0002fc680da74c2392005240ce98003bcbf2a0c692480aa5d00c01a398ef0000d61b2a1944080bf2000680da502ef44ca88778001de5f965872ae35fa50e2f4649b93971de7f8d64ff1ed4287f100910255028f524e83a15086ca62e127,
0x340a8362416955b4b856fae262efa086bff0b6174530c78022e26921843a01e030004c49aa6f4e0ba8715ff000aae3051b16e318e1c628cd7fcb5c68c0210e2645c24f808449820366449ac2d25c9a47646a580b0000400270645be020c0400217c321fa43e004000011122a01b25460844c00c024e0ca0207018040043487843f008000957fcc86010871310c88930409aff8007611504498204c4c2260638a7804005ff0868662645c1286089393585b801348ec224b0eff8001fa3fd37e00000ec2224541286081313089818e29dff000606fe5fc0001cc3a992bfc00107a1bad616d08043bf845afa571adf5b5210b718d1492084a69c4a9742e91e97f0005fc4d09a6290c649b1602506320c4353526c2157f0003bc16f7e07c0fa254d3831a6abf800136a6e1f839573df800045ab95f4000c822a92ba380022445825aef0001e23cad6e2487516a2e50d85b48e3191f3a60001b4373226580024ac97,
0x8b649a9a42ca6a9bd38110a6a0007810f57f01474d350004aafc534000d4a2489e160c7521b4c036078578b52e9130c401f8902dd2704a18c18e2a92b2da16e2940700010d0cb1d63a000c518b03408cc988f302e980001703264d9382911e605080520aa15cba0232dac740021ba3346cba3a60b62cc5a2b3172339604463b57f04531d036070f00b78911615508980e10e2645c28cb000017063812a038002d612a9a0b73c091127843ada18eb7d71be8c74ca53580e9c13610a63a0009893c4d49ad728e3a6a0000e026bfe9ad8ec53bae4ea2ab1d00058107aaa8911600086cbae4650c8430c66051fd341114d69b6058798013426921a9bdec10aa68000891134dcb9881e050005a0c0a054213540d81c0875acf00b72e11222c3bc0c6f511f919adb5beb8df44d2448832ca1e6b9afe0001617f16008811422cc11935542dc136048b810cb804ac06b000012726b0b617113202b0c76269c0800000819,
0x555162fa11918301d3490d224baa038001f840175c0700015c2d9712e917421b4c25051c9ca6d778000578b1168d4a2489830490c21aca31462c0d0235b08f8633bb17368cb52ca0001482ac5d25051dfebd74e44196c0000320a014c471725c4255e247c319df2ca000b004208574c05c0c99311e606038b316913021aca03c08cc4c4816eb622e96e0b6ef0631dfa6d0f45a8b95602790884a488b000012627a50d832684e43fa9b00054f1485cbaa87a128931434e43f1383bc0004a0979444e4b6089ad80005d1de5365942dcf001c03e624ed0ce54f15d5809e23050d0884a1809105ac3d216ba5650000b61b66a9f9a6a2dc1b9e003807ced32519d15cb68530c650d220b58b74d80024c4a62e4653be0c692e9a8001614d5650b718ca9c5cc5275412831a41adb5beb8df4bf03e07d26a778001ddc488b0ef00f8ce7a8464c409e7aa448832ca1e6b99650000b6931a681b16e319538b919cd2029863,
0xbf82dddae080477bc49989052609da800303820efc46050228c8a1505a18cf20ce68d820000c6c102d45ca3dc1000304e0a3beed41401f30424cc49913b433a2bba81804de2a3b50002c06360a094854499820527905c8ce8b6499d508a2690b6171112029a1658f1c1400120d6dadf5c6fa60a30406c0e34ac14000499917602269a452c14000c0bb518d8205a8b947b824001df88c0a0451823b48542508919ced5da80016181c6744705260844215c0c12b04000c0e8562d888114498c113485b0b8889014d0b2c78e0700012831a41c0c60ab68288a75beb8b4abe84c2019044dd81c00093baeec3030005642e4672aa77c18c499915562c1a35dc05006eeb987bf80002b85b2e91769b0b776f814c10280537f0f20b92e2f0831bc200024eebdefc0a000c13af052338f25fc0011222c147a6c0001d352892260580b23040a01498988e2e5de4070865c4253be18c925de000486d300dd6d6875bc63571,
0x160d340d98212685431c54690339ab45726eb280009813c6081402930e9ac0021b594ed4c518b030068119817782cdd796b094edc5b90b6a6d146310b00010c3194716077d224461142d6b6991ade0b6b89e4be833885c3d7b89ae298898aa4e8858004838185ad6dadf5c6fa10b87af72298ce8ae9a88814700051d36a7221642c0010520e9c1ee0005651629b0b919c4655543dbaeb98829077b8edc000570b717494147a6c2dd393b7c0a42ca21e419c9b4293af75e001a94491302c05918277810de134318ceec5c9de05a5a9de0000aab605ac5d3b34d8633c200090e0385b16a7662e8c6a6cef000017032ef059bc276ad4c585fc16e319240b968a339d5093bdf001da80030406c0e171322129d545b24c4d216c2e11444480a681e2b2dd50001266470404a75516c4492631007cc4c0025450d344000005c7044018a42262a93d8670f4866080004aa1943324d80304000556ac8498ce5557f000043,
0x10e42c9b98a3160600d023302fa04799288c2c059098304b285a1475b0319ae3450ae16d0c10b000eee2c5361723388cbbe0950f57310520e4253d2d800010d6c0b728f12c5c97005a790a380009418ca3947000eec5c8ce75aef831ad8000b296c35c750318ecb4316af0921aca000eee9b0b98ba16ed196a75000021a436980b45a9873b2d68318c6a6d761d68c186ab60000af48610d6c34318cef4b55a35940000b8194d664a2488f1662d0c0aca26ed4c583a818cebc499820500a4c48232e816d0884a2e24dc001908d60793b83b2e816d08a488a41285c92a2e207cc492b866498a1be11fc9bdd78007771200f8b92e2ef8253a800010dd78b726e24cc101b0380a4c48232e877c2d8b0422129a51370006400d81e2e816dda9df03e624ed0ce8aeea09bc541804dc000b018d14a2a12a76a001ddc480462e4673be0c6eb449990036ab2e73af000d7021d355942dcef81c03e60849a150c65b565000,
0x121118528b0165224d89b0060598250532be0b6220436f82dc5c1b40dc2195a0b48b6528a1a6b4361b8002e860838c72bde4d60010a0f62069a1818fa224f790d8004e6bb07c0fa606f7872a1400064c1a1d215f170a494c29b03d3a2df1fc1b80006c0da1b90706c00121a4acc26be6a8000090145a4a38009ab5061f44e012029f396926e000029aa8c50101b0370716241d03b8d74cab5a14659192aedfe8cc83e9990b6cb714a393710c21d3598b030069b8424302730588b46a4fa0478dba3010ddd9c905a3622584a4316dc8580026e86c4208574c4dc0021b53946c588b42e946021a990b67210808811464c1318e436000a388610e9acc5818035090e60af1622d0e51c43920b463243a6c10e2e96a0aa51c00017032dc0e626b168dbd3580026e51c4208574c51c0021b53946c578b42e87282d9e51b08f9590c628e0000cd196e22bc588b46de2798ea4326e00233ded2162a054bbb21600160086,
0x2c810e2e14929ae99f0ba85da9d1a1b061c4b0000107220c09d400068a426458e34e83f1833a60011222c536068515a9b4508722c708e36a49c5672781e8d700020f6261c96c000658b60530b4912b019f4460e42d4d81b19140c0b304a0a657c1694316f1222c034a6cd4c21bbe10c515a2c8b1c2d493c14a59c298000f820440d3a1055bcd48002e660438da28003be0d1a29640870262e0868b650ca53e15d838ca1800292530a6a745dad0d830e21c6f85a28001f23f07eb021f4b6da18004d6b616c00010823e230a5161224d81b1060598250532be0b4d90b7170ef996000580919290a416b768afc8963a768d848a0605981684a5b077c5bc488b14d8a2c081c722d732d80000d16c1648b810d6c00010c21c4c2b463a000a494c820b60001b25562dd6500014a2c155c8916e318d81b10606bc171b2580000578b148c90c2923e18caac423bd5589ac000730dcc4c3700015c2c859a4643600039875,
0x2e5d50d01b0b6edcf08b956833a000432e212908c5b24c4d2173aa11a62097ac04d2469728a6000d299604a8b70000009212e6280b8192ea64c43a1a0b6edcf20b977810d0a84a76a225d83c2000c8a35bbc1128462904a2e24ade10fb8664997391a7bc9c0883bc000bae1e9264de9c0713c2001111dabb5000eb5d784a8ab4720093d8670f4863bc0002bc5a23e76e001240b94af0be1a8fb219005d7800310df00f3ad00010c31a156b8000c0c60ad64de310a63051981382a8ce64e4d08610f25cc521a02e5d42db421725a821ab419ccb22d84a0c6906b6b4aadf5c6fa4532664c1370a60004989a42e580b948d2694dc3ed96000202445342cb1e2b000008811225cc50170325d4c988743416cb504342aec0250a600051e3b4812c320e604859826a8364648cd19cc098243721c440890dcb61960a65802d13586e0005856033e88c1c8520b5912768d848a060598250532bf12c4c82d6b82dcef834,
0x858002fc6001f50f0a4a7186a00042095640ec28e0201111282dc52868000b7b5d17311c4909742cd740024e6bb12c4209512e2d0c38202ea16e1ac52a6849c95c346ba0004460186a001aadf017301e021dd6b212a1788610e62e1980032685c44895718216178924208702d96c2e40c0ed8ce8b25262e0af48414a1780055a2d22e138292f7a194332230bc0001703264ced8ce63b01c000434849312686315e5b1a38ce8b2c742d91a326ec844149752bb06090e5d5010001811182410d3aa04e0a8c9886640128c40182ea16cb50437843190b0886842e55a44b8b6339963aa000935aa8b9784000c1088754f085b8c676610c2ab421736dc0d18b10cd1025217754001d83b20942d10b08410c25dd985b6882e5583b3000d545cb59094c80181db19cec821b1d42ef08000170325d4c98440b621a230b22d410dd90b442c128f23b016e338edbaa0006262407416e319070a67846081382a3262184398a,
0x14c00192c481022dd440b51729142532902e064ba8573c82d11e8c648cb000058d0d911a320a516119a340a60ea839d535d04e0a8c98a310c8680dbad16e319dabbc086154b884a76e7845cab4422230c444b8b63389313485c4bd3491a580b9453000694128b78172dc15ddb9e1172ad06740077800049c44086155de3b5000772f8017316eb4001828662dc633b56ba129d688610e24d0d3bc0b65d40b818316d74003b74902e5de18b03cdfdde000032ef1de00032685c0c81a112255d598b10aeb4578b448a2e5543ad000f062e05b24e524b605286a9b9648e98d4eb4003ab76eeac0035d10c21c49a1a42c155dba11112eb5d7b5d00064c0c81a85912c5a8b96ba8f4290552d8d740008412a25e238b94328702bbb74211704460285800021c2c10c21c49a1a8880790b04a31605dd80892ea16ddabb500064c0c81a6ba12831a4115f5b4b656fae37d21a18b10a2421ac5285816ca4975040d2937138,
0xa361f0bab4f40c15e8e00075428d4409931e05c0c1c3868000e08b9384eb682bbc8661e83da0e86600141d19146329402881330cc000760ef465de00064b1205bc3486aed6230d975a8383e19376a0003c07a14082821bbc04e0a8df9c01737bd420d276aed4003bcbde6f8e003093263c4b4331b2a11d6dce6aeef0003548661554108940d0cc003bc18c364dda841a4ef0003b5778065420b5652129223bc0001d83bd6eadb4668d9c31b311850244094ca61a8006bb0d01382a3814140c17541410cb88572d57bc3d07b41d0d00043431c8384b4340001e03d0a08bc82a3004350642e198c61a46fc181753777bcdf4994a29202bc34000ef2eb5ef2ea6f865a4f6a606594868866001da81a37d738601bb778001a9db71b4949da800032068e1bad0014068d9be7540003b07750f4668d9c004e70cdf0d16ba002324665800010d8a692b25e4d49b93f7a6502c09441fd430b7170a203eca4be21e83da0e
]
private def chunks_g0_2 : List Nat := [
0x3170cc001478ed204b0c83981216609aa0d9191b2a1b30260a4d48714c22044c8938c2c0e38302cc14cafb6d5322441698876a0024b49814c000370389ab5049b84c0c10fa27009014f9cb15d1aa15491086e0001b81d04b099356a0caa87d1380480a4ef2ae56cae960f9ee8a2816a2e05cb94882754138306801d83bda244c588e685318ccf8c79cf9a234445a853cc25437000bda4dc1b86e8d60240556b14d19d6006c92b195dad1c16f0ce994461b2eb4c98770f8838370000f01e847532a682d45c9bf88e09c1817548a63c2b89640d4c8005330f828d0320b5102804cc470aaa05e00cea680028cd1b3874cc00077adcef2b6d1b38009c181c31725d6238a048a128c785712c846990003822e4e13ada0aef21a1930f883a8e0000f423a8c87c14682d44206132155408ce7810d00043316ed761a20e0f864c153ad17311cc70968660003c07a11ca0e8e0277550d0518b58a37d61a00037e7000c0d2,
0x37311c4b0da8ee8f54a47a8f6a500049b4372860236e16101e5220e0f6dc22891624b05a020000ec1deb7193506dc2b6818054a1c5a18e110249218434201482a96c80e0003c07a8d6dc1418b150e1de5245122c4960b404001191b2c9a43725ec6c46161010634070ea839c60d888f0ccc102a32628c4321a92c62c0c175848d082db8c00005e1797576e16e4b00012425d4c29910a2d21798b035090e2c33000e321998205464c430875682d2179cc03062dc600011024d4a0b452b0cc00298532210428b485ee300d42438ae3000017032732178003121d1074071b10bcc102a3262184398a02e5d50d1cc76e16e0380012425cc529802e0645a1e485e0020398205464c4308731405ce62b416901c0009212e6280b81955a2d0e6407000d56240751b083a0202705464c518865682d0e60173bad642501b302c8046404000609b746b14b01ceeb598661284999303501217c04000a614c88410a338e3818,
0x41c1ec3e5f58a22bd43b5d0001d83ea88bd636223dc88080003c07a5077ac58a870ee1f0e581a054719aa20b08630065055490d7400404528db9ae8d975a64c3b87c41ca500035d41c1f0c982a75a360c744712cd74000776ba64c153ad374335ae8000f01e94a43386a1f28dd331ae7001383037433e2389631ea500020b0870d41549618e364dcbfe0366440b9c386a000e5c98b9f6dd294961a12580001b7fc646f28173872600023f4942fadb81b7fc6440b9c392c000dd43518e364dcbada66ff8e181731e2664ca84194d5e1a80086aa60660ce1a072c0d2826a8154df83040c63c44c35000300650cb372ff9243540ab0d400077add5b68dd331ae365b71c06a809c18175374910250cf88e16cc7c351402384b21186600141b7002e060181c0386334dd28005520a434855290cc3e28717c25a238d247ea500020b0870cc691c11aad5dd38be866000e5b54b6f796198000ef5b943d6d47e900610d2,
0x16836cc9d18086d56240751b0a604998204eefc251715dc0000c81a316e300042f3160600d1cc6ba0014cb7002e060182ee10e22c4da9c1b711e8c0431b0d64251724201557700031062c430953260a8c12ee000e303649592ea52f4c656bb1a619c465dc3654407d41c1ec3e3d15280017720e0f61f2fac5150ef445f2ee0001d83ea885dc36223dc85dc0003c07a5dd0ce4b07c7a235c6ca860fe8284a28186b0cc002887a2eb40b881358f440020b92c366fca887802042aa0f11c81a4b00086a6e940c8290d2151fa4a0aa2f10328810223907c960010d45e0cd1a272d430190fe2012204a6530d40028888ceb43e881397708248d04a41550788e40b0d4000770fb5b94456d1ae3654307f48c9102558e6530cc00283beafdd774517a61f143d013740a85f288102f440b9ac5dc0008d4168323ae351015dc300dd1335debb800077adca1eb6d01374a024148690a901fb8da266ff5fb800436d7623404,
0x88c5c90707b0f8b6543a1b17a3246cc5122c9fe0c1b99fe3da81493a0f4217197200036e8c043890ef44eb23032830253595b20003b077add5b6038b218e364dcc772e41f43f27e8f71e91ea3e1a4359420ce3740a9918435b312c252412e4000c9d192e40a8e10db31c9fc44172000a1c6a0dba3010e2432377a064e135909501d0b87f80e0003c07a2e50d64b0bd19286e2891637332e7fd5b47a8f869ba111cc96240a01b6338dd284054364e5c35000a0e1987c18634c6a20b086d5c0d02a4901482a96c92c0003b87dadd5b6198c94366e67fc351b2a1069a7e47b40e814350009186b5c6bf49113f84a11cca61a800506a1c6a433001700b90bd4366e63bccb9ff0cc3bc5122d56d1ea3ebdc5c800169867466f723e48d1e86c47b52a36ce1433000d56f90db86600141b700300c0698d450e1dc3e20b0876d9240550ae5c8b90008c8d964d21b92f636230b05dc8383a075312bb8002ee108215aeb8c,
0x67538800166627118180769c9259b80b218e6e67000080e598139610b8b656c8002be59c138300b0584292d96271183b4e492cdc0590c7373260004e09c5258005eb7f26e61a8000f01e9c79eb5dc1156c8770f882d6c800726b6431ad90002c4659ba5dc002585d144ce505b8b8b4527d1404b93657cb38270b0704b09bd18218c290ca71e1e03c88b31c7b53f0952e40003717207412c264d5a8325d4a43e89c024052777cebb830162a1b54287d5271c1b8002ee08411203c350ec1ed8aa0b7cc09c1519ca0a1fd770003d6e443cc3517a326b09b916690e1a800728ed5b75a286a0003c07a9a301c002ee6271183b0775b2ed5dea874366e463aee0002fc6db4077a0011439411626c6c0d950e2f9a00c66f2ed4000780f4b643bb1511c28cf80a032abb8002d94510cd0d9b9192b64002d91783659f2d9000a1e808be9ba361fc9cd5b20023249a6caa500013706e0e1dac6b01202ab5a945dc1b24ac35,
0xa617c35ad911423e4c4e00df1045ab1105a954d89b6199388001826140b6971b1a61380000b61742ed9f2915642ca4c000616c4c379ee0001c8399728ed204ac52d3dc50c540a914d269489430014c4a194300060cc482f068228ae987112609ae5973dc000f705c2860bcc2c481774b8b253005a6c4a18002cc14d6c88a41450c37982a5d4c18502db34ce85b1b1286000c0b0f0deb640020a0de6098514305b4ba981b11742ed4894300083ef686f3026084508fa5d4c0449b105ac282195d0686462403016ed990d9433dc0000480a3125c800476902560c09829062284788990b21e449b00605982985f30f228a185c6140b4d88ba176ac8a180041f7b4d882d614b28218b0162574e783416b1205b94365221a2e14929ae99f0ba84e8bb5a1b061c450c004620dc0ec2484d9ab5064bcd79550fa270090153653bcab95b2b9f39725291e64c04b5b3380220589c4e443b30f11a244f706e0017245e8c9,
0xa035740049a93927a4fca094538a35809015700b936816e2044155db1c6280c95d37e09cac1851242590d06b6b93880007f107638e08b7176a1ae00001722e9b52880fb73652451b1c000c4b681022084d0b71766280c95d086a4c5c9bf04e560c28960c685aae8007e33800480a0fa1fae8a881702e4eadb004ed9cb0a860fe170309851242590b4e2001204b0c83981216609aa9c00027506c9d93bca1c6b930c2c380712e450c000720e65ca4c0003dc1c8399432e51da409589074b642c981502a45349a52250c005319c060cc482f06823cae96693017c359873aa224c106f9e310679cf4436954579b516e33155498001388c2c8791322a7006f9e3106798b69e886cd882d3600c0b30535b2228cd4e00006044408911f260d882d9c0148c8830a6b4c90d9bd16ed9a700001fe390729485c14d4005354c0994710e31feb807f8001be38070a694e2b807fd3500122d72ae62974c80002f068574b3043,
0x1836cc000cb1a093afc0000c218d0cdf100014c2fb089776cc658d049d6cc001663ab4d69a80005457421a0061406c3e18dbdc000ac0530bec21ff5f2a6a0007fda2294281441d5b6009c181580b8184d189642c9800019f3560c03ea883aa5280049f9363fc5014a086574151580a4172d82842bf7bcdf499b9c301240ff00080100b0a0f825aaea6004e0a8b31d50d065225c5b2685295bacc5b4384a50003460c0b35ab0ae1a142215be40b8ae86b4aa358df8ca1a46f46d1df4c0000cf9ab0601dcb31d5a6a0a8ae843402c282b8681fe06cc6a60bdd7c47f8002b014c2fd35be4090afb080b8c293002ebdd7c69a80037c700608cc4937c80015d3521ac44a55826330671bfbe200100448a6a2dd301bf3800b8d48948263286724ebdc00130108290af530000bb0982f2a694dc3e1300001da3b976de5000981318fa4c000132a711da3b976dd80004687f8ff000995388dfb8c000708e34cb71400280,
0x2b01482e5aa420220459a2c0a0003b07b41d808000780f58005b0ba1767050db878661de2891682c49700800bfd6ccd5881104a205a8b8172a18df8272b068c4b089c0085829211c000002f86148b8000049b436a0e500b1944a1c3bca48a245afa88282c6ac92dfe000c2e4f8780f526efe0ba176706fe000b677e85a8b81726acdf8272b063c4b2000865740d0520b86f8fe0895048f4605fc000eb69987c2ba10d005fa00005c0c03038070c5c5b30013800480aba298185b1388c1d83bda20faa205a8b8172754180d950ca1ceb8c6894345408da1288691f05b4c00003c07a4c023ad98a0a6b6883fa88170a193000093f7b8ac49ba6a0c0c78963f8800295350016cc3f88350c2dc5c2880fb65ecb0277e2562515f994126c30a0b0f86f460a7fbf16cc0049fbdc5624ddf9400c2a9a8300f8650175b316a6f99f3f94fe346d98000861482e3140ee842fc8004001f04e99405c6fa80db3be37e13fa85,
0x4364dc0030f666228610c618eaac7f8000db356a0c979af58e1f44e01202a6cd654ef59eb491a7ce50e3ccdfba338671ce48822d6730ff08901e745350b04dd3007b0d3389c906013e670139620da001844e9a6a001e5bd31bf388005a79a2f99300006161e03d0ff08a118ae82a2b0c34181660bc3fc000ff11c6569a8ff00126ab549c22b278a180006e0e0a1c9592f3893046b01202afe06d6178083f883bf42e85d9c143678c180183501b400286170a203e88141d7b83e5b375a6b2fd0000f01e84706d16c2e85d9c14370cc3b9e38a245a0b1250da0003687f106a185c2881401f6f75b375a57421a0b0f86b03680093686e505f58a328a525ee0001b64fdee2b12564ddb3bf42d45c0b931f473000963f88002906d000e162385c1b28012307c13a369586000017f300c46c058005d0bb3837ac3ce06c0b7f0006000f3817035b3356204412881b3723000001602c9438af16890f030000865740d02a,
0x385982be080003486c284bf8000c4b68134318dca8c1b03667fdfa6d436eb5027054574b30430366fc6aa342c815afd00003c0919c1c9bf4070b31bf1aa8d02bdfa000bbab55fa00169c3f88ebf57f04d3671a4360c198704e0c0ac1ba19c8e0218520b96593f0c7392078c309342169c003f986b7f0e0b6710236d3f27f14436700027054620121ccbf8000ac1ba19a9811a8520a685830a51c00000690d84fca0c3e8bd8837f0002866d57e84d18330ed9c138d21b0078ac288b2ccd42e5fa000fe61a81e0497e840a8819a35c6c1ba38209c6a9666708d02bdfa00061db38271a4360b0a938896582e5fa000625b409a140318dccffbdeda86dd6a04e0a8ae96608606cb23351a4158df8d546969c0015830a6e84b26046b40c29053a04a306c0cd42c18528d6a00010c31a164c0000378700e21b0b946b8ed204ac1ee9072147f8532cc0bc9b8a5156da09b80061e3fc478ff0000bc1818590f224dd1b0,
0x331de65cff2ba10ed3827036cd4691bf1aa8d23d47bab64588d27e1b30bc5f3fdb4e000c2da712569c0015830a259305a70013800480ab4569d8987dad41feec827054574b304334e2890d06b2c806cdc8c218c31ce08d84721a126d6a000560dd5d9bf9820e0c7b932318dcc778f48d06623550a980515d9000625b40c63733feb5027054574b30430365919a8d20ac6fc6aa34ad4000c29ba1255aa4cd6a000560dd609bf4248c360b03c093061c118c36f068520a6862ec85abb20011a23508635542dd91441ad0d60d000328671c966a14863a34c18000dc8c0182318639c16cc0c067238086724175cfc160014829319b824003671943391c0430a41711a0c618f4a0afd25a4f7c0c30934217e8005a711e286fd07fc10269b38d21b060e5d9874fc09c630c797c560dd0ce97a8e021df00b861849a10b4e002fe1c118c6e53f0d9c1036d3f8a2c0009c1518804873304000520da8120cd1aa6e91a338,
0x375837071c118c6e63bda706068c490969329fe3dc7a4c08d6ec800bf98202905c1256a8d195f049838001ab06059829e0c38231ad3e0d00033b0405c4697e4afd28a4b49f060001602caf5e060a41714395f76e31a92d28a4f7c2fcdaac000003c07aad57adfcc35bf86ea3bc99b4e0c0d19ab12c9811ac7ac011ed3f5d9000598df8531988d2d38000fa204cfd6a0011ae7032000126ab546b01202a8f5a70fe20d8002705457421b6630e204c4018bb2269901a714483a905214341af060c21a46e4e081b1aa56c2ba346000011c2421ab830005fc3823106a9b903656d8e2340af764001583757670638c2bb82421863c10704631b98ee36dae8d96d22f62da7e8f71e91a0cc24cd992bc152349c5801106000003e881418d9c298ce19f8202195d0328d0631c2c18000475d9719824ae843c10704630db4fc365aedd900032867238c100003e8816ce328672380a417102dd90000d8c4b68102318c51b9,
0x17cff700000100204d49a9000560dd600383848218524683411ae0000183f08c994fe23a3dc7ac21848000770f882f088004688d4662600f86fc181a3c1c253080000fa2010587c41214d1a60ec1e000676080a48d300000c1b80af5879c0d816fc800b4569c1382a2ba59acb843bb37e589e020ee69e111c118c6fcdc81b2c81586aa34b4e000690d8c10a219a81b37231d404220d62510d4220001e03d5fc37e705fcc350365902b0d54697e40060d6278083be06bb2000ac5d9c001fcdd5f96278083b87db4f830e08c63731df072340a51ea3da385dca1466a7eb4e0006a8da50b838000ca19d7f3040520b96a91a0c618e57ef860c001103061c1b44318dcc77b4e0c1c28d95109fa3d8db50a3323d234b4e0030460c0a5830000780f4239fcdf91032653f8770f881905852bf2002fce0888f69c1806170a3653f07d4161f13fdf8bf200306b13c041df006000001e03d5ebc1a002b55d96278083be00,
0x3ae318e78d17261dc51b280f4dd4370000dc1b6204df26f356a0c979af3ae1f44e01202a6cced4ef3be78c79934469f3cf337368a7ab000841126dbf39bb54aa80c01828e464a860fe5c8491850da000610c7446fcc0033618c31ce08d8384c00228462ba0a8ac3380605982f300001716e30dd9ecbddf98ce374bc89a3000000dc1c33626f2564bb20012029805a7bf38030160504e0a8ae8438446e63bccb9fe06d9a8d23826ff078793523551a47a8f756c8d1164fe9f9fe8be26e003089a70fe200d201734b83c000c218cfe43c9c166a06cd39a9b9508a110002b06eb07843c0a149fca341a08d7028000f381702800c10704631b98ef83f08079c248e065a348f51ed3f0d950f83c000cc1a18383f9bf4fe0c0449a3c240024ce114ff1ee3d234c201ff076100001f44060f0f283029e0e46983c000780f569dfcc358ef32e7fe0004e0a8ae8430378459a8d23826a4df8d54691ea3dd5b2344593fa7e,
0x8d92ae56c222341b89bc40b4537e3cc9a3726e8600c160031863b38060da03fb660da0019b4db08488c64a860fe614b9092600002b4dd12871e66fc9f87726c9bb00084e3df98d23764dc001586161e8f59ef7f21dcdd852bf8c205008e33ec00001370853460387631ce3dba8b5600300651bb26e000de9be16ec01800000f2f983b204876000f5b0a05c1ecab95e3260c02c0993d81a4ef8da86c38871c3b2229f1800002b0575858780f47bd86b910601dcf5852610238cf8a03340bacfd9a43f2649b80008e122314ae0dca51801370dc0024150daa121287d5271d088003003726e8610c618ee443b0c1382361f339213ea09800001602c913b910ec1ec578b47cca89800009bb54aa813708501db75a23e01f6dfb937cc32dc79370011183c07a3dee443b87c3d64dd800bc17a8a09b800544300651cd600000598cc19c3412784937e0c0b69750b84dc004b0ba28a1ca0b51702e4ea827060898249cd,
0x9c13d180b84673740033eb14c1c1382a16b5dcae9669bb68acba8860e0008ac9b9bb43c2b86829e06d19b0a0cb374001ff402196bd22eaf343c0005d60053d8501b9ba000a830760e0001e03d2a736c0030b0f01e8c7b0d8dc53dff33200a1702e95d65e2e5d680500016d85c608d736cae80575b6cc048b51709102f200c22258fe88e356014000620c61af08954a3336c000520b6cc80d46e2bb1b8000ba176706420000c418f08d19a3655637000b1574583b3e88c1e03d0b58dd2cad10ae15ea22cb05c50f8458380093f26d8014fa4b5cdff1da8761702eb2fb9ca10503140ee7f693d284596e637000c230ecfed76aea8b030b2f194a12dcc3b00018ce1c60459186f95f81828001898f50a2521d8000a414d803000000f01e94760e000b330b0601e03d30ac228042db323280b98000090254241cc090b304d5137000c1e3206e0001b41b040083356a0c6e92f35eb1caa87d1380480a9b35953bd67,
0x7fccc827b0d0608042e59e2a25440030004e0aabb95d2cc75687da2b2ea21800006164568287a936fe61dd0f0ae1a11650f00014c2fa2c876000a830096568b06dd9626172d807d510c000000a61727c3c07a936c02a95737f2ff8df58a87617197dfc141678b30306281dcd588e3fac000061187636680c3b00017431a2cc2236680d8a00053d805520011183c07a60f5481382a2ba756e649b93f68acba8860e000a855296568a4dca094562adf84f0a369c2905a2a6186ed07f50c2dc5c2880fb65c184a439f128599d749c32aa90004a4d50598b4bde1fd4328781d6fc005a716a2e0ea82039ea183f8801a268d2785f11225108da70000f81f953b720014407d100206cb83050d290e7b260c230466249b4e000a7d9f0a75a94458a16a2e0e7c9949f6280007f11ca185c2880fa204cad9f000144312504a42cc5a40e50f6280049f937374a7bfe3b4cc827a0161a0c02e5d6182546cf55200014829a01,
0x29e8cc5c057460c00000056012c90de0dc057ac3ca87c0cc1c1382a2ba174329a765e1f90720712801400212434251978002a01482e05d29e575db81aa4b4a2d5527420c1c0030b93e1e03d49b908fe6d9b0d322c001381b29e6ec2bdfc1406ae8e0b765cc000015031f1b8a7bfea2f8444c85cbf8cbd8000088c1e03d00596526d0de0150620e500b1944a1c3bca4bdc2e85dc5122d058f192500a0024fc9b9096ccc8b0d00a09c0d94f0ae16d2946e69e928660050005400280500174583b002a209c1515d3ab7324dc9fb45628a88002a0546595a21602ca4de0db140c2504a2aa41e6cf0760f665e5208894d2a2de951000a1e2504e09e2d12a8b9b90e16cf0003ab65d4458a000a0c3b07b32e86a520512badd2532a21692a2128528a8168a98612711704ca16aa40000502629f49687d528290962a05c49033afe09522ca086a9d084a00095138803548004a9a5149e8780061727c3c07a936fe66e94f,
0x2a10045d0bba2f1de92d0fa782068e0520a71ea3ddfb1629f85c27f0f8859278508020029b95daa40643e51ca380029ea480b81850b5520002c45a2a2a7a00219d1c0be2ce9d87f5422c62e127292ffe044281fd470000500a21750b07ca6f4ee9b80053aa984753c0017ce198b31709269d8000fe2010b5ef1285540b9a3a6e000a7b840a414c40b4fa2e0640d15206078c598c92aa1428e07c5442c54f08e49e2e1c451700147058aa1bf623a8e00049e9fc470b87114700015d8dc1403e216a2e001c208e6f32a5c2000866324ec0b154223afdc6e0011b8a7d25a6f43e00b54b7e20ef7c0100013c2895d03476a8e0b3a2e1f14f2a28b22c48d539a765269e53d8030040044a8b57586612e290ffe8e000a0347059a49a2e1844121ca2e0005c0d14ff75af987f11268e8e000492a202f8801037c68b8000a6d3d293540309405bc268dc0002885a2a65740c8612a8d3c0049f937212d9b0d09c13d993fe,
0x2ba174329a765e1f9072071284b800313b441f4970270545742e86534ecbc970002a01482e05d29e8d19f8c6a4b4a0e8527c1884097000962546364b500ac0237cb78e12ca5c49b941289c20b0165836534a825c1eda7879b7a2450d0512ba0a80d46e00a001512a0a7a868278512ba0681515069e68a12c440c8952fe0805042dcd40303b8d3c005eb0f2a1c5a40102e060971502aa0a8ae92e0016785d0bb3c7004000170300c185c468c118e14c012aa53caec6505519e92d0f1651b94f07b8a44ba2d12e000220459a28dc000280512aa5540005369e54a008006161e03d300600002230780f4c025949b94128a534a880209c154bfa1a57428051a2f4705d0bb7091de92d0fa782804121d0f90cc59c6e8f51eefd8b13be2e13f3840009269d87f17077d508b18dc002373840f82044121d708001252526a8060598b419c7928e00098344661510988a0059a5298c2e85dcc722c46a045c51c4c068b800,
0x2166bcda9b78ac2dc5c13e27f41a820c12809ca2c0752a2c0c3684389821a2584a25cb34821084f4028000dfbca544001034284b80031c0da1284231f0da000578b448c42c0031c888128589b563e25c4c8b7170b847b40f0da0003907311eb28589af36a2dc5c5063714122c0c027e5169b27168a02821c4c10c21e048f687a0280031c094c7c4cb524f03d07b43c0140008586d8c318c374da00b3566bcd900a0026b49592e4dc0480a95536edccab95b2bc02b2d880cd8580b2c1a4b98007e10420ed14b596f2e18387b1237903cb4f2a20a8aedca2aa05ce481b00a000a83842ba06614a392a22d11e151000174aaa3885e2d1c2000bef091a7800356a0c0b8180f2a1c5a2382aa5741515160e001800760f6868278512ba8e41523c15e2d29e8792a2c00002830f2a1c5a2382a209c1515d0a2174d3b2f600000a80520b8174a7a3418d496945f0a4f6a90815100180af587950f818578b425cc1c1382a,
0xa014b444089a054b80536552886c5312e2d20b01916290b21db6c891602c4e38309146656545627ca6c4c1405c48516e2f95f452481acd01400172c8b5c40006f8e14e4b700007311e6954e099594000d7b7110c21c619883141ce2b13e2814c86e8e34e437d7d0f61eeb210a00005e0d09715f30f4103a50635e2c45a29825c000161996da2c0589af36a6ddb889813341a820871806206206d08685039c5627c4fca02726064b9652fa210b34970001be3b56e2ec210b2800458a6c4fca2c095c49c47b2140008598e04a0da00233ded8d12690d8a6014588b482c06521643d31a60590d88433600c02948a3334c8368b03682e1be00a00042c36c561ba38871940772218438988d4abc5b8b88961298192e59a4108427a0da0003907311e6962409916e6d622c5c094524a6ba67c2389d43064e8d0c3680005e0d00515fb6059cc3d040941d04bd0635e2d1df80a0000b0191990142c0d90b83680280000a,
0x86c0c0e99110a7710d0c60b6edc5280060cc7c9db03686319db8578aac0c000a58d6c1d8e01d322772220431082146337c43416dc61e4172dfdd784a8aa4ec95bde22e4f5718a500042d652ca0001d03a9722e40010730763810d8fb45032e304818a638002265b710e869a28003b678e240901723395a3430002104309742f11c25057173465ac8c6688c7c00175760c002508410c25c2bc477842e463519688c70000b760621043426765164219948b85258380030e1d04bb0060610e228572d40640d1881206298300016e2e156c266060010b3b2094ec05bc266000000b81806061c4b9881206297d0008ad5ad651173020741112c2eab890a09412a6450708577416deaa11094912b6d6fae37d1341105843a9760ec5f20005bc4884c1d5dc2e20002250a0b78901d4483b884c06018188594001572af13021d0721400061c3a0977708583684a26ced1ec8cc7b0410872e525c00235c76902604c1483,
0x55ab08662c20001282b96a42c10d65000080772244811205a4c421a0b65a821a608a84c09b1395cc459352c20011588591725c10da292e00060852b65436aa0c081d044dc042085392bb9ae8a500022044afa6e021042b5d1622d14c2a800119ef6c9a4362985298103a088baac21607705b8c65942557cae712424e238b95502d06730664f170a4bde22e4b215909222b9452800086905a556dadf5c6fa3038a416d0d085a3346da7063692c180012b2589bd8180009415d08af900001cc8c444ee0e821885434e302da118a4128963de2345cc95ae75d63ed738005942484998788e2e581b060ae16d0d45510b46d7ca5759400108c520944ae2ab06000210ca519a36be4b7c2c086c0c0004a8ab7c49593b8a416e150ce692be4001916f821042a1a0b714895a110951556500077115885ae222e4b17c892428256238ce20c16ed8ac2000f51ea91020cb08752e520c000440895942c17d17514a2d22cbb2,
0x58423046c66313122340b760e5d4ca08610e868c52e70b62c0633b73c22e55a0ce6385cc2545b268505ef42d5971a87586d00010d964008b618e2993068645974b1c00005c1118a63e10c433071603198e08b434d15a705b8b4500a43de60e001a1344172d380004a0c6905a556dadf5c6fa3437ac45ca01365d0d14001302669b9a18002d45cef131f000eca224541684c09b1e17bc338a442d638001dc456216500f0bb908633a1e2a91370b4999037b2c1c002c23108680c3072eab9c5805b6397c05bc45094319db9e4172ad225c5b19c4989a14185c4bd658f14d0b080016a086c722284a784319a10b956912e2d8ce658c70000b7170771212b478418c6656dadf5c6fa4532664c13731c0002104351b60e00154ab1216790672e7000214438908902de22b80217788633b75840004408930ebe84b97558406c368432e6129738b03b8df05b86d00115885a1417112e2d9415ce000972ca1611145b8b8,
0x11ae3b48130260a3c160bae2223d47c8fc294b49010e81d44c4473c27105a0ce3600ccd70d853823d4d8a50002e45d1ae0666c0650ce39c2bcd78356b6155d88b749c129d81e1000c5a248b435e0d4809720666c067370122cac2db5620200099a9c108214d6972000218439ad266002d85ed35c6c4198cc19d11c393560ae85058251086ec0808000580c8b2990b2810c290550e8260b144c4321281a97714a001b2c670da0000500701051e4c172ad6838528270541b5b2a1b2026040e8223982c4e480a000aa080975398b08998af1602d10d1c903a16d218432d440400017030089071012662c0f088c11a6284337115e2d18f843486404001881162454c9e1000a594d10b198338f09330002257d10100119ef6c6893486c5306d30206c111755848682d933160770633b7753148f2129258f788d0ce5ccb948086d000ee22b10b22e4b0f23d519c4cd728ea8d4afc9980010a21cca2c200118036c62,
0x7b62dc86c025500022b12e05045c9b16b7b2129ec13121cb949700002e0627bd6b9f20d899972898404218b08a84c09b296890240d688450e909e156d0c69aafa56fae2a58001823c26040e8222ea6404909388e338e39db1ab7b45caa812abe57d0b018cb880d3068b88402d9276a2c0e1590957e45c88ae53c200137a711d83c15fabf0009422b05b20cbe80044c5848682d9068ac2c0633065c40008b92c20c4180003a55c2c0632a8032b890b857420aa00004360c128b82e20006522608460cbe554000110224f09e10001d03a989428000c820e8920745a1e185e5c80c01a398784005ed5500640d1333c285080ae23c2000581e142e1299508473af04f0800086a59aa8ce3c2784003b920210c808005505d4f22c219c868ed85b16e5a90a043160c0042086328aa0000170304ce260432022c14b35519c7855400016e319d804a7665dd4b00068ef08319e1000aba2b0cc22e4d8a03d95d8b9484101,
0x951162a81c2d418e299315ce0001421a09b1142545b24c4d0a0c2e5963c479a725ca001c5c4c086211542e589612831c532609b2fa571adf5b5210b7482aa00026c4dc4113600002e0a0bab8016e90926863adb14eb78682615c6fa26e2089b1728003b82ddc001c050aa15400052d7b4e642f0345c9710002780640d02632022c99a9652c00173ac22780000b8180444ccb95ed20222d0d1883162114b0b0278099570cc19cd54633420aa16eef16f0951548080057e85c2196f6962dc31bae0b780d5700089810d5413c19c761aa8c6278001572bf16f1549893c85a4f00004a2d6e7429bae57e001213c209418eb6c53ade4c098d71be89b1570002ded2c2506316e318ec0ce8aa4c629aa8000aa5570cc52c000c80262022c1b8c4c08210e3420e8a84c09b3de596f593046a1083a475c3c2020004408932006c132962ea730f22c219c8682d96a0864b8584542604d9ef2a8108218ca12e000981653b0,
0xc1410cb984a8b64d0a0bde85ab2c75c6a2e6000b5043c0e62000456278a580c81a04c2348b9906e022d0d2a926616c673b90865c025244a4548c5a863a48d400e3421817fdeb8fe4d0428882e92e40000b8180444ccb90bb1de2c06318804c64045a1a550339a10550b684de09700c63bc002bf4d8f062e05bc08aa0000432e180c2d86375c9b0001d889810c672bf4835b6b7d71be86213642d280f793790e3100009826c4d8000b834a0c714d361314e0408c4000773158219172810f22d18826ab316d1135d63bc778003104d9742a819c76060188000aa61688b210f65540002e06402508b4349115485b19d488ec523a48301740fa2149a0c40002025d5710b0310730131c9202002f6aa8032068131903b822c6321a0b64cdc6084310071a10ce55c620001e45842e46721a0b6aa0432e70365a821afa16eb959504a0c714e22c55262aa00024278412831d6d8a75bc98571be89b17d0003b82dd72b2a,
0xbc1a12e14ac4080de9278d7a5f30f97a404000881131ecbfc7a2be5f01693c0000c8afd03a9740aa535e25c00242cc1354418004417e32864d8ef97d4a25ed2761e404001ae3722d4778000ef5b8bcd6d8f75da3d575674294004b05281b40006c8c8b000506d437268530a500e020b4d8d4291245a51ead683a901e11de6040e8222ea6400e10120c2c0e4ded3b83546312e0320689e043266eac2b85b6a2028001706941289e000398791610ac19c8682d8b98a44a49642e596400a88f24e44b80010603206899bb90865c0250637583306735020c000e613cbda4180009212661e2389519cbe4808b03927706aded69410e2601a42016da8901000a6ddcc56bda4182da1a10a92a8cb2a0c64040012e20223046c481aa3bcbab70bda5c8580c62e606413190116868c50860b6620672486840702196f094d4077800c0917021a6c0945c0c4000324650f24605842185c8ce4351882d98a8cc0a234188,
0x932fde199ba9052168ea3f55c0010da8716842dfec041b6ff22407f1ca434892bb52c0028cd1b3c2a58b997f4dc5d5544779ff5ce3d502aeb24dfb5072589c6840e41ca9c8f0800a349186b244094e7554000045469233fa1ac45ca02440945dd5babd2d640c840554dc9b80008890c5cd36283a025ca4148547efe4691bb2e60024da1b2de1e04428793e2d085a806e1818110431a2711ad04a18d1204621752c0003d6023c80003b0779f55b9de4fcadb46e7e9aa3c2790b9a943280a8c79e10000881851a48c358e00c99086e54a0001112193651a2e720a9652e90b4bd1f973000074111914d8000bf8887ef0ccb902a3296ccf200093686d43c9f168dc1fe9883c20008b4fe3540008d14882c6200028050e344e11c31b65fc00088113182358052de020b951a48d8386b28537a340b98007550ccb9000bd686d4390b2de00235c769031e241cbc98140293548ad95d0831622025823d4bd8f72f9af101,
0x5b40002532902e064baaca5940028cae58a2459738d9a354cc111c232849c6dc185ce001233a411c35907a4409428194ae70002f05ed335ca000b98790f883941a6c11c83e240a0598b8844a80180328dd973000b688b5f482b05ab8d701e95b5d184a21cf95710007a4f4c7290d82ab68000b71886e56600050f4668d97f1110ccb9d3317c5cc0049b43727e50ca46e11448b41624aab8000779f55ba7e56d9fa6a8f087d0fd1954b46755cafd662e25b51de7fd738f540abac93a0efd896271a1039072a723c2000dcb7d18e3256d028488a182507f652b68000275b46e565c778f4fd89492c4e246a09ae2000314649bf502a2067ada0006e9658c518e325222860941fcd1817652b30001b98ef1e91ea3e19cb2c000881132195f9ba9052151fa4018e6e7074778f48f95f800932a14608cc3731de3d23e57e000a9a878c001557280aba1e0680d1510ff46dd187f810ce10e522505def94155c00044486,
0xa025c8154823192144b23f88e348b90000449b04937088f7b6998b957e0000149b4365bc3c2878c127c8a8b4216dc1fee06045185b584318cff07291282c501ef9e10011eebb1e12e7196f4ada8ceafc3c87c41c23992c4810384421acb3730d5660c8594a1844a8193293cb980003a088d22cb000b9d7d45122cafd800c95966ea413a282722e42c88914afc004191ea3dd5eb000002215f88141e239d20c73731ddd28d68f48f95f8001782f5e8afa000a1d714331102fc6dd18086a02289161a3058e10191e8c9c40c175ce002fabd117d14571000436b683c87c41d7ac4728321683e2461108620571089500820600ca0a49216d0005c42dc6aa468b30bd94d6d0955c2b8df47a4435e7ae200001143c972de1e0440af168a0228aae22c34503c161e83d60b880b8417d5e10e820b68002ae2e6b9c3c87c41c9b04720f891844218a0598b296d08941173c0cd1a4882f05ebad2e6001d1adaadb7d2b8571,
0x3c29b83c2a81929f8dc8d97f445e0912c21a00140bd11b233c68bfa4fefec603b9086429fc2a80009b8649b94fc365fd11725904937000502a206cc9919e9fdfd1177f6300854144dc00262aa85109b83f8d71b2c94491e1488129949e10003253f27f1b6b9ce0aa800005c0c9753582597c9e15961fd370c94fc35c6ca443c2001433d11ae9b8001b986a315221e1000a1cf0a801a03453f2887fa36dfe4480fe3047290d82a434004c53c224a23ae751036e8c04364e064e11e10001f5fbc33511475232e71b491cf0800a3346cf09722fe9b8ba99431e0a95401c60e3253f8db384365fd117259048bf8003814cc6bb07000a513726e00063cc882660c0026297f12511d6d2e73854cc64a7f1b65fc001b95ce32699abf0009b28d3fa22e5fd6d1b91934cd7397f000fee238972144415d17f000a1cbfc8698aafcc697212511d6d2e738470c6d97200033c6c1ba9888fe5fcc15ce0005c8baa66b6800283,
0x32af8409ac3c20010d97250e1e43e206bd6a0f088434de1482aa1d09493cf0bd38b37d469b551aa5c800081132a02238ca4de000b4a1d09493cba8c31a77b53f357034cac6698805471cf080049494866175000004578b192e54d41c5193445afa8db82d1383c4480fe0dc7a0f524a5d55f0814188142b972000ab8938790f88190726cc22630290552e51448b3a73c23593789914111c673a224e0013704a59428d0ea6f00091122dfc4dc0020b0f41ea494bab700af7b5768b8172914f0800adb5c2b8df47a6468b90bc17b4d1078a04fca11fca4a1805c800416310438bab700ae2d45b26fa68445078a082e5c800519a365fe289162e47849387874831e8d3a199733c938004d863493b0624aaf49380098a785374cb4d824a67a053c2000c6d1a57e49ce0a46830369370005b47062389212c25c5ba6c48a6314a1755f2784002e550e2f85fd332fe0003bcfaadd3f2b6cfd3545fc3e87e8caa5a3390d,
0x1b7744e8370060341a0a6e000899ca08ba025bd661bd3c2000578be17ee44202265986f4658d0385404188783287701735b2349ed388df5a03dcb98002c45a42584c0b859080c4121a5c943879c22404000be17e8a0b90000ef3924b12750e4068c22831a0b85f0d16803692960637c4040021b21a49c64dd137249c002289aa366273fa81437c7a8f75a249c000bc17a8a08680050ee461f563aca9de8c22872959c4589017ca0e240da5dc2e6b404439a949fc9010000d81b8380740ec0549592f2aa55cad95c1b4f210100e020b4cf7ad65cc86927bd3194b94673c21e43e206c2210c2aa6e4df1448b4cf9966e54a0c901400226dcd5280005e0bd7803594408050c9bc002834de8742529474f146fa8d33829b86aa6e000a505f8c31a66e53f42f4a2d5efe8cd3740a94a0005111340c01a17c7314a0003c2bea28916600324dcccb74333cf080050eb8a1987817e36ce0c5122d059d20f41ea4946c1c2,
0xb44e50618d31a8b7c7b9bb1610dcf3000098134b49e10002f464d61ba26e5218b32e60009384909a160af84bb9249c001622c85a42584c72822cc6a28b92ed4868d705c14cb01273cc6f8689c050a0c0c789524e00059c9b48727c58a9b24e000f210109213493c417e25cc3c87c62c46938a7bc2210e2c8f73c37445fc35812404002267283306ada294326cde9e10005cd438bd21a12dca5a24dc5cc000bf2e412dca5a24dc5cc000779c92593704b24ea1cb997267a786e88db3a0341a091a4e29ec6fc231ea49c002283c22e0669d0188dacf08002ce5cd0da6e67ea51135d11926e5370001ac919a08301a4468c7a438b210cf68945280005e0bd87cb951339418a359661bb37a6f01898f3283293727e12a7b421b8f0f0f6c9ea944e2469ad82e2ca9b8000dc1beb417c0f75280004409035625d5626e000a1cb9a6e528899661d0a021e0683412349c53d8df5a03dcb980016926da0c9f060dc14a000,
0x24e00036a00402c281605b0e855817987202000218552ac0d0ab86d0011863100a9ab5064bcd79550fa270070113653bcab95b2ba111170daf9e3c90108e120200413c2434b98760f41ec93dd11926e4590b354a0280022824e35c6cb930f3158212a313e7b09380044ee443b07a0f65c8938d41b688c211d01a0de08d2d61bea883cbdf59f689f00f73c20011439424e244689d0442dc82f22618849c001ef0ee1e43e173193586e89b9166a88b9800729724248a3330265940336525cc00228728244689963a03688d45924e000f090108a118939733de1da208bc17a434253943da2451309f18a9f8808000ee1e6208ae1782f48684a72828ccc09944c315661bb5086f46517300089dc8c3e89d1803b07a0f6016208bf22e5c825b942be5a6d109132c1608d3d01beb3c93800202108224073cc5cdca5a224e1da2090d09657cb4858202000f587924e49c002237229dc3b07b416c5801879234b586facf
]
private def chunks_g0_3 : List Nat := [
0x188aa9550003606ddc28cfbf0ab000181305100b9d0a110224c382f2acc3080898a174314a0b535c0ccd83853280d5ad8ce550000e69ce172338d7033360a50001450e01c4721e60005cc720730ea808a28000580c8f306f0e01c678c419e63909fa94086514ab3160a4c404c2a866ecd0670d05664fc000b59e82bcdc035898aa00003428ace45f1b45dc5140015a6220bc1a16328acd54a2ee0acc3cd788a8ac3094a00016b3d057dd8284514db9485c05140013e27eb19700ea27e0002b06b2aea5800163528cd5771af18030a2b08a668b6429a940002d67a0afbb0514da8b78b0a500026e1c4392e30dd58c390000de1c8395630e4000388725c61c400072dc54dc000c09828805ce81088112c282186d24e2e05c9e651e798000af16a6b8d7ae35c8531058000580c8c8b0a08649c5a8b988279843c4d8bb7521c1443cc00159b0e069650f300027c5021c1e10001c83a2022e6000d71b806b418abd04,
0xb0192aa0df3c620cf355c2d85faac06856821b1613c8f1faa0c11e284c22ac000ab8ab15a62c10c4f06d0a4afd9bb341a08f19c8357eb13448a0c1426115700005e0d1570430da55c292bf6722f8da2ee55c0005acf435c6d0580c0494afc00163622ab99aaee35e300613340a6c3d54aae0002d67a0af35c6d0da8b016e30154ad90a61582ba4b55c0004408a116aa55480030260847888404c2821898406aa80013f5501bc380718822d85faae05860e813145545598b337a094195f83335e0d56505c0c25dc2d20a11022cc313f000c419a09819cacd65000360e14672bf000ab01a1562b4c599b852620cd04c0ce566ab8001af67210c61b35558002201731742ed590730ea8095400027e7995406f0e01c678c419e660e813145545598b504a0d41e8420b66e6e4579af06a6c467385066acc4c3100b8184c308b2ee1690513f0013d105a0b0000bc1a19db2e2258805c0c2ab019c4b17c6bcda8cd,
0x882ab05c9e1060558c8052130ced598d13c2000d72ac5580005c0b9364d98f08b0162acc434560e6628f08003686e06033b90b4ca43c8a5580005ad6d35c6d0dc506a53410600c22ac0c0ccd2aa654aeb7d71ae522a43c854d2928321424d0a50000080431ae40d00a1240480800ac429a4d56428759eb4c400e01c493a3a1542ad4893f0002b056a9124e0009fa1b2021bc384f18833cc5e4f43726e8628c7474339b38326d2a3c40101000604c13652e65168108811249db38b917461c179566182628250635c0ce83d085c65048088f27af6dfab052b2404001942020d64eb5b2020001603261410c938ba192a3c5c1ae24e000938b8172a3c938008c73683720b0000dc1c06c3cc4fd562940de1c038cf18833ccc1d0211a23cc382f2ac832825067eac142b310a0f4204415906682d0504335c2f91e13f000604c14409065cc4688f123428c382f2ad42e8629416a6b8199b091321e429597ea16d0c294,
0x30a1ff04c843734a293983180304641c1505820322121341b4003107e35eabcb34941288c100028a0c81986d3726ea5f4bd2ac0bc1a0c12ae10cdfe080da002504a27e21f43f56eadacee97d2e3025ec1a86d35e6de5f4bd2ac0bec50c90da000658d0932269092430da1b4003671722e9499810004fe208ef97d4a25ed2761e5140007d8f15b8bc56d8f75dabac7a6744fc004ea9ad3b10583606e0e27786c27e404c0c7628a404000074286043807131260400202619260c08008d7206805263cd20eb61450de1c038cf19e6616209890580c98a98a1006684c8885b21582d20c624604509824362f0d71b4374300a28003041499a1e13682f9598cf304000650cb5667840015a66a0c1771b0567820c100016a2da7a0ae35c6d15f9b890b21c601b09154c8c080030260a20173a0549c4408928a850c4a020e65140002c064515852aa3227850da9435c2e05ca8f28a00062d066cd4101815652800154294,
0x3832186c48546cb440002b066b29440bd17e731680001782f8e62ca0017450a441b140a03ea881706283fa8657e001564410faafcdc9ba18030565033314da43f8cf383824642ac000b296618530c1fd412861903244d1c1392d00676080868e99b82e2af82c2d21259400049096554a10679d767e319222ae2b25882b068422b3000183312d9c3f8cec10aa82188e30c8e9410c73937e817212b6eb28005d1302a205c0b9b606ece0a860fe614c503312425863089488ab8b11590ac1a108abf00017030a1655c002302143726e8050c0182a503e881b2c60db3e08554171882ac000a501998a6d21fc679c150c3214a000528ab0492849322f0679c1392321b51cc05ca500018530c1ff048bd17e724171cc55800044089504aa8001836ce33d4228817a2fc441c930c730172940002d45b4a0944a225207d42800235c8197940293548ae920e6051fa5b5b2bc10628a0c8971820fa1fa905210dacee97d2e,
0x57d05c689286d4d74649280001fa7d4fc9fa6a94a18a6d21fc679c1190a194a000032cb54a07f6d03191d3fa1a0ce421b357f04d94a00050cd9864c2f1a03459bae582a4f60ba940001f4c3186001486901865282084198940e00040a0703460cc4883554618c3000100204c1a826cf8215504311573d03a07001282424a2b80625b40811042dd0a36ab1c628dda8618c6fee682830a249fd1171125055d2b51f43e8005a255920a5fabf372b662087d5c0610c53690fe239688c838233c6c2e798b1588bcc698eab000028066b80618c8192705b407f67061db30c15dc36173cc598d31c8bbf27f437d700005082484d2e25cb05c9a4135dc0008b91ab8cb94001567ea16d0c2e2000a216887f6d0310631bf19ea064348546cb80002d00fa20040d97ad409c141836cecdc4731619c28906305c1c7086c2365b200168184314da43f88e5a2320e08cf1b11588ba3690b306434c498f319680005218246228e,
0x49481c00078116c21da0530ac58968000573256ee9035ccab00010e2817614a0005ca60cab1620b481c0018f61a2544b8993562418460e4a416cd50001f430060a8612a63d8483330c62c5a8b93aa7046303060a910c580038470c6318383252d5babd30862c000770f266308852118c20c30002064257498400045d729568acc14290784a016d00983000a0c3c45622e5020b1280006f54089516ea187d0008d71e240d4890730296d4a6bd1ee3d106612ce85b52e1114bc778333625f4171570866003e2001de0024d49c93c45436807010ae9564f7a3c3e8dc9289052fcc1ad05c0618d51846d2628c5cfd9f93eae68c83822386c3a40da00170186314da43f8cf38382464186000b80c53690feb44641c11b0b9dfd4c522f31a639860001f44008137260cc4b6730e09c1408e66e3390630546c3186c1c2306000dd0c018281cc32948a2458941280002084198957400094126316da468dcd192d7494000,
0x11375c183080aec356c8005081e03c89b4042504e9ab308610002e540e31aeb98f5280cd038005044e03c938000a19440b5172346d84410ee75c63207832c020c10c8281e101094612fe02e2b7000b94c1b09bae81c001bd37c2dc6320756e4e45a9d56771043ba46488c17072d031e0c0c300082e4e56818f61304ca590930caf49c800112251013080f080029055494b40004155a041487ae6572ab2c893927200140a865102d444a3f488c2029ab700062d689081803049c09531ec2419a9418c60cc20b53aa0c122305210002f414b56eaf4c2184000704e10b9528000630c7384a1c689aa000a094288b1a0345680c618e635841c2066c342b85b88b154ee02e27ad6d72c161faba49c2b6270000de9be16e318d52075b225584c1321052c5a9d5060910ab0532100015eaac0f040c8410940610c31a78210000a5a945d652c00415c1cb41232ac16aa516c8000ee264519985a20015eaac558000c1a07,
0x3080009c8955003146393898f31a624c13fc7fc3c0a047e9285ada90b6c204619f3561dd5614b272000c20332722d54a0c68821dd2360e2720018698304e0a8ca0770f88085019d308000ab30c0b61f0ca02b529839039830000cce11c316e3189c4152964e609cc726331a624c13fc1e0502ac0ee6749c80013321a882bd90aab04451331b4568b2e629a4e4001175ca60cab24a8ac1e02a85b4024e0001083762e4de03331ec349c2884fc220485fc356a10651bd37c2dc4b30c5ca4e48400012a25c4c9943564e0650ce3082418405b40eb96090fb298af55d8fd27000174aed1f63ec0035b05c568c88430f080d03800308b960c9860f0221840570b6860c20008297747d90c576b8c879860005597105b0f06462682e308000de9be1f40b8480b7322c202b87840610e22c552b4b960913d1fabb4a6abd270000841861803055b93840e611700b918c704840003082d4eaa445b263d848300a655970000,
0x47e9118294b0004e0600c13061e43e14b618fe6d998f61aa11550b561015d221380014668dd332fe344e01aa50a9116c98f6136cd829830001f04c98f6196cca580000e4588bc405cac303e17f5b4705fd0c6272000de9be03431a8d879c2210ee7db74944e0001089052fe86d2caee4e0dd8b93780cc15b0d3281dc3c87c404c3172991c2210cab85bb9e4c0652841406acca88e260001250d2bf82660a1308264c0002072724e05a8b8172754139c118c8fd223052700014413882e52d869834d470a258b718c1a0c202a3281e52805bc2210cab9380000ac9a1948261e5683f94d4000c18270546516107962415f088432ae60c0003338470e258b718c52d352d08264255e879b22ae49814b001054783cc0d061013c454d400172938384c30158330f86509c00016e3189c13800030060cc2a5f5e660d2eaf87f8ff878afcfe4c20275ca754df8ce8295fd293c90b657ca88646149a89b2070005582ddb1,
0x97b1ee5f35e2960024da1b941288980070104e0a593916c2e85d9e34d51443b96f0f0a1c5a10b7fb818219882ac1482ab2f5c51690b9400acff1ef9122600008b12582c9a80017f3541e49c98350e9a868a80272000c19841729a8005fe2de1dc41dee354000440926f261000288937280a5ca2306000a5939500a22f707750e3449c8000fa52ef717f0004e4a5dee0eea205c0b950e5bc4910b18ca183fab22720003f08210686e521ab8a245a0b1252960003e8999485bc444a69532a09c800b45745f88770fa85143d8a2de2d1440b968372018385270001b146bae80ceb63f127e4c00044022ae064d8ef00e022421302706ec5cada0ee1e43e20275a6f019b0dc2210cab85b0a50d0d58a0bf8a106524a1de0009c93897f4b2a814b18330a97d539834baab1fe3fe1e1fcd58ab261013bc937e2e4bf9380014cca887779c5fc0014b0f21f1863f905584421dcfb6e928a5800a66b68bf8b8382318df827,
0x1726ece09bf18c9100b87e10420cd5833b665596d2d9112250d0817000a183fad018005d6c95604e0c0d18170002244a28817005cd5a441246909b3fa22cc003ba060ac15d9401700045c9b41426c0000b818b666b40b800510ab041083356bac0007d1002056d3ad5586ad5c8833766b03c87c132a070884319cf02dbae00002d45c0b9548b68003ad5586ac419ac132a1860a815720000b818386ab0002ac00f68ae8d8a572a205a8b81726ece0a860fe319222d0a5e300a52d92ac09c181a32940002b5e25b200044894a5d4b0a51a156e0c4a50000605296614a0008fd408530be2244a2115a00003e880ad4a1a20d9f16a2dce0a0e5280a01887c4183e8608ca56eb95803d0282b8c7dab9000fd58295956e0020c98630c00240cbca4d5b2ba4839814b4a283206641ad15d12f54ba97b3b16a3e9442ac00002235c789032f29357490730296d6c20c5141997aa5d4bd9d8b637c0d4c0079c2210cabc7a,
0x4da34540cc55ce7046323a1b4af00028718a31d1da85086911369177e4fe86fa6d0010620cc4e1ee43089bf81803093683d5a09b4000bc17c4d8a50000fa202cbc41290a186493617e520000c1188314dd1360502f8e11480012065e526ad95d0dd52da5e51419d2e2f4514000088d73329c4cda725581a30f0ee5e49280093686c9b0af1622d08582700e0219bdebc1a1e51c0435cb058a414b670b80a50db24ae1c3f9e31b085c2bb332ae0a8e3c1721f05460827000621353fd2960003e88010285e288f41ea496252bc70a360870688204940014b2945280007e10420e28925356b80005f5295144a50000fa20628925bea20cd594b001106d113029436dde9d71b105c7a1117beff4a43870fe85ca49570ac520002888081906c5c8ba8e14a500050e1e61aa3bc2210c9b0000fa206b544115e6554387c11c838980006c51ae40d7406720e6056caf04189f98204e0009814b2951ac03c845c0bac5a8b8,
0x4684d8005d1428afe2087d302a205c2860feb2cc28921de0024d21b9367908a86d94009e510ef24a2e85d9e30da000c19aa172e16e4125000204bf8ba70a3bc001c91602c54387947610f0886d0012809c4a204e000369e41de05c139b999d4e8929458d601ca414a186320649363822fd418780f2700e103370e20d6801700033d73a8098a700002eb2948fc3f082106b82289163560620b0c518ee903c1c04880c0ab3050ac8d868a0a0868eca50008808fc9b14818e9b43ca3b0878451f8003748d940c8290d215520001a26e940c8290d315739c118d2151fa3f0001f44008129030c640c93824d85fa830f01e628a6a748360d6019384520002b9295144a4083356061350c518ea91d18cf3800c11b305290001435f518a5200014500f688a42bc186320649363822fd418780f2b4068a8098ab9ca280000e70941a88066e1e254840fe6e5712e582d05c87c151826f54002b1246b16800051052a20877,
0x26c514870bd1925fc6a0db3a43bc000ed1ae3651d84366a34ce0b6737e070c1a850feb2c491852fe000dca7e294ce63dcff0871e8ad502926b960bd07a10fc1fb0ed1da000e4b3818634c6a1cc50ed9ca510e2fe438000921351794046019a6fc0281c03a6145121a0b68d4219640d65fc001a465a1fc511aa374334df90e22e3897295a0868d42bc55b8c4ac6f2f021c0020ac162fe16c9590e21eaf87aa6921c0001502bbfa6a80023a47610c6a95a2c86fc0e2e50d65fd6589330a60c0007f14486a0a88e257048bf8003729f9b4c7b9ff1e91ad0208724cad5075cb05ca65085c85280028828a35c6ca865481fc679893486fc0e09230a514001c965b32e7f8362705146c1c12943699ba345cb56ca2800398a1ca407f314b2c1589330a528002a428a32d43945000a43048d53740a99b948000a90668cfc121fd6589337e070c2945000300612a427000040ccbb2e071b39ba194338e4a3a66eb96ad8c7,
0x4684bc004a0908851b54a2b1d700c49c1b9a2045ba863146fc0e1851128fe0c92f306319fd14156a438000ef21c4d89c14817a324a50d31a8d9c768d71b26fc0e23b08656cb22440d61a10e89e3803bc001d266a10c6d8ed1b28eca5000392ce0618d31a8704e6367294520dd0cd37e7003f88d13c628bfa3f8244ad81aea298af87b94800045d370e2b8c37963af427a8fc002859968fc511c046a15e81c55a0556c8b92b8377186f1c0000616658963808d42bd038ab40aad91725706ee30de47e0002195a2c81ad72a1a82a23c95c123800000e02a37ecdc6a948000a21b51813825206b8d950ca90468d147610cad3355ca4e0c1938000726659382907306d3375ca8d2ad9480005204698322f7186f42125f06ca400019e36152181000076e8a1457edaa2087d302a205c5b050c1fc4689e30a2495733b21c60c8bae52b41922e92fb8d06c6f10e00104a0c92f3060002b8684225fc000c0598438000ef,
0x132e7fd970386e8608cc66eb951a55b1f4002420e21f47045b9bf0384383f88350c388001a3356b2c4910e0002e5d6aeb0fa204d58833581e43e09941d8454088e19c819e00551f4002d158a038388e08b750c1fcd21ab3462487100017332e7fa880fa20040d961f4328672868822dd4a0c13b8438d60e2ab69243095930c1e1060681c40008ba6e1c57186f2f727a5316f0e20001e43e6114de190870003231003c079908651012030865697282a31e220490941de2d45c9c170b8386ca461de00077c12259760a4abb57a3f47780097d52a5ed4ca9d53d5b149791795348ef00127265c9e22aae87790e25ee309b13818634c6a1c16ced759c8432b456d72d5b17a8d06a8ed37e0706ca440d04ae0a87f30a2484b2161da0009593b7e03c13a12b0007259a843192ce46db680fe4e11d0d946940e8128c270000680d6374d980e1380005149c13600020040ccb6ce61c0e1ba194338e4a3a66eb96ad8c7,
0x65c3e8000b51726fd2224606014c2bb0c0f87ff075d71de00198aac0db6447695097f4b2bba0745c1542d1641da000298634088c02d8ed000a194418b12b2fe9657750281c368003766f05c82100126d0dc9f94009e5113902e0001b83802e074108228ec01e3bcbb9973fea386d1da7907792b1c43e8021c119036c9d8d537e0708707fc1c1e43e611086ce51ad5b5cae242a81a656010000d3392cd4218bd1924ec671ba25e4e0020d85cf316634c722e459fd0040000113f2840f01e4dcc7b0442223d2351b67080c95e24d05e2da6e0d085c4643a0080009313428304d38afd1ca4980023466eb949b13b0001f440b2d06e6ae2891626c8d11aba111c369073a41b2288d60193844e00047a8f704a3ec808fe4d8001d28821dc6da35a069fe8112f00132c7d1c125e3106ab375cb56d1a0fa0006fd4301c0fe4389780010420cd592b00132e7f98151020040a861f4eb4d6099502ae4673375cb56d1a0fa,
0xa4c58a802a1de001419280f01e543bbdc0c1482b21865e3bc000b61777464249b43727d354510ee5bc3c07e50e42f030520aa5429621265f4ba97a180ac900768000dacb62021b1f43bc768184d51343f45115ea1c3cc355078442915004c8d8e28c00da0002a85b4722c543879c223e8005a2260a20768fa39a2bd4387938a0ba26855c223b4004601f4a180287f0144383ca83bd63030885246c3e8002872df720858c6564438000c1189180eb80515ea1c05079bd7844292361f4000778184d43ea2687e10714457a870f21f2f59a57a6620ad052132b64baa501de0002a85b2b5168a01884e23e800460b444c002a881da3bce68af50e1e5c497ec22156ea4165ca3bc000ef50c1fcd287950e2bc858c63ae3bc000c118875c57a870ee1e6f5a360a4c447780019e36085a3650e1483ce111da002588175280845bcb218c3bce1aac1da1b4170fa31a22c483ef0ac1691806d0001dc3e0a36180c18a856,
0x2a8568150632a0494000190440ad361500ba18c369640d68cc5c9c1c1c3652906d000e14368b966218c3415065c0708b00050c3bc4a0ef0002dc5c194660a503582b2a08cc3190e00063cff281905226444851de0000c82b2a063c2e863124e145c9640d68cc3680093686e4f92b04e496f707d04e000a786d02e3e996c404364ae250570b63bc3b8790f8a0c6a1ccc22148a802a656c580d0170002e85dc8443678c7d00002ecb62021b2571282b85b1de1e61adb1c22148ba817000a1cb78782168630305265e3bc004b102f2c9868570b6cc9180b71707054a2331f41e43e2021df844290a33565d4505fc02e000ca02b05c540c88630f080c7d00061b1347686a3280ac171500c66443c2031de0003e40e7803b4000330da3b596c404363e8778184d4439438770f21f21aa83c22148a85c7a58f4cc4236a5e09995883a5c699e70805b2411e786d0002bc5a337296438005a21de2c5438770f21f2e3e11,
0x1687107f2a6552f98b80c27641815005476058a843521b4000270fc20841da20312921495594d2a036879bd6389290b31689aa2d140815024861135a609c0005abb43880006d0f022ee54a94fea745a0b94fc2010b8533b25401506d0017ac0b8b34a416aed06d00009c3b8790f9292f586d166f02248300b56295c027000a0c36dd44b91682721d0da0002d283bb49703fa88170a183680004e1e0368b2775158278550b445ca041957a43089a7604e0003c2871622d09406dba886a2d04e0ae8612a8d15002503680009e1542d07950e9305b8c650c201440b91a2a00c206d0017ac0b8b34a4168a9954bb41fd43061170314a82883b20c0151a904e00141a8716205c000048c72bc9b8070101ba6ddb93c805c0e82204f10196a1b256724580b150e1e43e1cc4778442e95046c329c2881354010000fa04e388c8b0d0f01e4ca2024064387789b35627436a9422c49518068c1ccc5290d904e0003286b,
0x250000281553080694f9ac3b020468c4b24c000288550b454caa15b2bc0983095024a0002704f0af0a40d1d84302004a29f8963448b000032504c21ac3b0a7c408d182e428000e2032068aa8fa0ff7cc5c1d905454029a1711c9fefd8b11c4000d61d81022c55087f5097cc5c0e20001b43b8790f9292f58ed8942cde005a5623895c59f0da00027db11da3b40006d1642cd2904f0a21542d1532b65799407f04c540298612a885c0cd9f0da002cf0170da0001982716c2e85ddd10311b27bc6f9f50a4aac728e8494368790f97ae9e8fa2142cc64bb811ca78138004a8a0e2d0c328171e2b53c1026b5571500544280006d0f04588506d00020841aa624a000590b3192ee62b0b122e5023aabd24ac04852fe2140007f1125f8494002878b49a8589407be439f010c226bf88b0000aa1692610e0017ae198b31923e83fdf31701b4ec8302a414ca802a8982c5421a90da00150aa6890158408b17102e1278fa,
0x22c8690e881132a00600ca38ae14199556f20684756a1f4002d112b85e060aa91600087440099502a18661130002c859a3a214001438170f02c45a3374701482a950055729090881246807d00096209e424b21f41e83da0204e0007d0790f9374a8200aee1547ba2e3ff5eabc8fa0016e9990f7408c36f651bb980c0ea8fa0001382ba304662e07b80093727e504a204e1d83d07b94838a534a81f41e69eaa043413c288550b454c7b8bb8901fc870b06b00cddc1540c2a8d258cc04e0007b95e6b04945ba86032235e68f70000cc7b8b02a81852644416e54063286100a20130b93b03dc002b18ac45ca040e50d0643faec1ee43089ad31ee002de88d122868278510da4385b8bb50c3e8000b2166ee0710001602c5dc86d00009c9586d16c2e85ddd19ef3e8f18b2166324710790f8ee14f53d3b00640d08e2aa3e8138001c41e0c22a58ac45c8512622cee4929280fe84829a171c4000d5881124a7dc40d1,
0x102e144c8ca50005c004a0996852510198f552e3dd4aab645c0b8770f21f2f5a9e1671282704f1da2e90ea9d10205c0027f92e05c570b11642ce4dc5693e1e20411a2b4156ca4f79f494afd8170000643b8790f8692524a695143c0d0b31c4239d48190011282704f4342390eba9102e145d1130340000103602e2b8590b38c118e32c680329485d0bbba2326364f78df3ea394740351588b92c7ff1d57d9105c62e15187f8504495e8ea8d49580c8000f14f040acb04e2385c27e034000278512b6190af3261020685d0bb1937467bcfa032920589dd17009c3c0921a2a7c0c800be6b2c3f827000a205c2860feb2c3c092502ee46881a0010040b81700053c13b2d8804288b0fa0ec1e83da1a10420ed1542a8a24415079a7b0bef223b2aa0600d1cc030000278510aa8e51e0b122c0008b21a80d2d00c81a85255436a3c1688e4293372a00a81500009e1442a86d472458000fa0f21f141deb1628ec28051,
0x7a037c0e8003dec34198793d6a502905516e5882b2260340000c81a0881603d96262a14c4eb0d066a505bb90032001864e2234068001e421006400143ad26e4dd3659e368a798c01833d40d0180801040c8c7192a183f88030a625440d1124e3c2123b030000228460323254307f100a206898a0668942f1590340011e338066344e136910036d480190000602138fc10705b38c850c1fc49185030002e32e51bccdc674f6382fc86301800126a4dc799be4540b8002032564bcaa9572b4020368c73eea313700e0225786e9b76e40c01d0451de7fd25a8e05d96de18cb2100c87a0f680802000322c342704f0f01e5012331702e4e08ef1366ac4eb851b38392901900126c8a8170ec1e83d8e20327259c04f16286ad14248530bc0b80094128a524a69500643caa043413cad8646ac2e45d288100265430b73b8a04650190016f446891434144369dc16e2ed430190004ac0b90a894138279c9162a1c3e21d,
0x320016533e1b26c0db8d1030000c79946e13144ccc338c31c6c9af5262f68c052674028003135b01cc040001082154980700086cd81b715e2c45a489217106438d131c63c39884486149db8c66800bcb304a77c0140045e8c0014050049ab5064bcd79d758e1f44e00e0226ccedaca9de77d674170888bbe702e0623ccdf88174670ce30321002081a03a1d83d07b04e469f418c04210848a86044010002cf5ac37c1380016e2e0de9c1510a501989f2b21786538f0f27b411000406f286fad6234631f40915aa411430b85a4265440210007bd86b910661dc3c87c3d73454a02116f46a2b01d147645689980441482aa21180a10ea8305546300e8002aec20172aa1806f81100050ce502ab0811c224cc01d0000683b07a0f6c308d3cb1beb580d0003dec35c88330ee1e43e30c9a2a505b91aa340c1e5c591be6fc6d0ce5a90248190c604068004e49cd3a29a81908a1180d07a03a160b11690c0064003ca,
0x638c9d101262604c82201029a4e49e93edb8550ab46202000008b40db8170c935e3646a28973612844a981ace60040003606dc6a0d05300b80002e6dc02220aca52628dcd0c662a0bd4488933802000087010365498080000b989c4116aa4c51a0a62a0bc2a19c112c3c1700010e021498b51b36ac17962a2473e8a02e00157aad02a88208af6b6e1602c8db8b4530088000ae15e6dc1500010e020590b3562088000720e67e40c0003606dc680d163a020000370700100d46b8ed206c4c83980020078100de58642cc15840145349a93927a4f82203001c151c53983240280017e36d9f0aa48e0a80000a38e7306882200063cca370014265498bd1927168c052674060000bc1b2cf80500000a0840c00a10801c0c96605eef4d79b7192014005ed03a01c5ab3e1b26c0db8d1042000c799498a24c4ccc33226c549db005a0740000400200ec481a0001282981917a3259d0190006c0db8db1a0a483abbf,
0x10082c206629a4e49e93e1b44e86e17a324e28db48e2a8562460660014986e10c1b8000bc1b2918560ad48e274001c73927306586d0000b81986d17a324d7a891a836e8c3bd05ece9b6888114154c79b210835d0d0755240cc003650da1b8432931b31588e41a8423b8790f34e41b40018d32801c468d75201b8000739020c04329317835c6ca904881283602f36a3454509867622429a110da000b4b290641b0005ed0660cc0004441c1c839a0f08a0003a07541e110004c09aab081984010ca4c5a8b8172366d8032520ee9232474881286d1b505e588b24c103a15446b17066000c699400e2345c29008000039073060219498b51702e46cdb0064a4523244094368da82f6520cc0018d32823c180003606ccdb8cb05c0024d21b008298d81b31602c4600ca36e040b01652d010d2a05749e330669ae8921d2238320440026d0370701b004000008014f481800603c0846b8ed206870080e01c4fc805,
0x1983394d901620c582f0624a240400084202410840322660d4b105e0c4944808002bed582c908000580b2854208001da4560081288e3c6220444a0b9d818404000fa1642cd588fa0006c0d98b055eac4660fa0000107d44f2381b620bf194327a4e0a605c2f05e90123a630c80df62c22045b10738189480c535c0c8af85b2ec1b4002cf5ac54480800584010809030da474c61901bedbdbe888514a40648d038a1b4002cf5be3b8790f34e440c005ed0081004329316a2e05ca901be47567adf1dc3c9fd90100157aad02a05c2c859c41584a6af6ab11f40003a0753f23bc000370700882286f066580b28431be1482a9621c40d476ded1de2f5beb416763399f8322ee129228e200071ce48c31a6352db057388331288ef000d25adc4d10a21c660ce1a06444dab01da0016109d0dadf5480bd192cece21c51a03880049f13b2781749c14c274003e8bae63c6f800bdb1362e86e172366d83ba0e45122b89d,
0xa5c7d43f90c8f75da3d5756744300035e1832f9cc4bd0947d0860000dac409e35e61f52aa586d0015bab6b3ba5f4b8fa87f6c2305af50267540c3680092f2843682f069269f8d6eadacee97d2e2f4638fa88411cd78609b567a12868b9b0680021f80f0db640853108834ba97a2d1c4850e30c66bd1ee3d2aab5042c0056e27e0c6b6b3ba5f4b8fa87f6c2304661ce2140004489432c40c000b617e320e29010002dd2c8e2001285f8d6eadacee97d2e31c7d5ee88e6bd2fa5e8c01827cc4d2820da0026a8040720e81dcd60100140100c01d1ae3b481a003880c0ef0da1c0389f900a0000206d020630c80dfa042204598f20313c8e11f2063787590a216a40840847e32864f49c14c3146b0d77140d4b483235c1b4000bd193681b636f675410670d04622b683ae4a1042c0010a93f6814729093d2705b8a63668c46510a000db1b78ce1a08c5760ad21400147609210002af594ab43eaf6b6c6de2ccd98b0,
0xb860109800091e01097800ab801096000ac00109580074001094000baa010930002280108a0002360108d80023e0108f8008bd17c928008bd2b08d0008bd3b88b800112250d09120007ddcc0921c48c6fe06d0011ae3b4816400de3c48397930280526a5b522b6574af0418b10342221b6f49138824418835e8f74ba3d52f2be6c0440bd2780becc36405a5f41a0000dac42209106bd4ba3dd2f3611e8440892be2f4d882d2fb6601797c0da0000200fb30446f49136211048835ea5d4bc890881128b4712862164440056e14a0d6b697b6775e6bd1130012524dbe3008036f38a58822beeaa87224000b10040dac4220ac4220d7a975d7a5e221168e26c20c48590c06a6c48880097d4a25ed2761e440001ae35e2f88600017a01080c3301ae2485800adc2940256d01acee97d2e31c1e1b00c06bd1ed9d47a0da0024d49c93c42c1a590218c4220d2ea5e8b4d806d05e2f47110350c0d00007dadd5b59dd2f,
0x1702e6d845727c50922a968ba9947913e000c522083216a6b8da0c0360548082b71be834a90000e61d501153000c52208450642d45b10c18a31cda0c02a41582d2502a4000abb08086aa58515200014c2d250042000ac15c6161ce6080f0205742186306052e4f14f9382981086b03a540498984000740018f3300bc4796661014ca800010c21c0ea1d5262e04f29003a0005d0bb52253c0049a436298151b71622d12194b000b60430876b8229840532cc0be240a916e0841533e160904108004c2010020005e6010a5000a92010a4800b96010a40005ba010a2800588010a1800920010a08007dc010a00009a00109e0006fc0109d800b700109c80023c0108f000b260109c00023a0108e8002380108e0000200100800001e0100780001c0100700001601005800006010018000040100100000201000800b3a0109b800018010060008bc0180300001a01006800022010088009a40109a00058201099800,
0x1300c09f03532a6e01903000050808044054110001562b8adc6f85a018569060526124f8ca83235c6d0600c24945080008811e6449f000020110ac30b0b80c0a8093130800220000180b82230927c55d84043614220220000ac1689f08912aa30628c74a04f80020c6240bc180933344f80005c0c2c28199576101ac4408b4aa358c788d520110000560b458d2a82f1ac67c191ae4a031c1980003b3726f4e19c7392208a716a2da734e8a6a0cc0700f70c074000330301109f44f054034080df3186407d08b0660004e8540b2564ad80d018638af0623268004993e000c4c8e3ca7a05444e80007a0fc2b05a2e654cfb8df0200a9180b75242544f98f0660001b8382e654c0e80c01c08a4f14f938298a913e066559862b71be568218526122610c81d00127c0849e5840ba4e4970661b85a8b81722746ca4748c368da82f2c8154329570660009f1562b4c315b8df08614984a191304f8000105840b8370b5,
0x3683006124a0600022011503a0f01f1732a65541800e01f57c0e800081104220b516c5be70ce39cd3a29a8300200aa2789d23a1b88e1580c2e6d1985b61a28418000b8d760370002b85081800c2b45882903000139271ce12de548082c208053d0d94b0b80b8ac00c0800003705c2961004329316a2e14813e018028d81b71a21000030a05c24c6c98f48814c46b0827c000ac1596120301721b0802610106e16a2e06c93e61015d2206e000571862b71be030ad0430b8191848982a8548a90009b9378b780061c548a90001502a45349a522554000b629eceda0d9476c330aa0001da0d4a95944366cddb175160548001511702e54795200001cd583235c6d0600c24945440044114e2d45b04462a0c00802a05e5442e061414549840532cc030b18440002204598f11aa3afc1af520304a90002b2820a815761010c4420a2a20002b85b6242244aa9216ea32d88c62a0000ab15c618adc6f80c2b483029309,
0x2aec3c21b11552084003340dc1b800156acc1580615a41a40c293100800002000f0200cc198002b810007040000290539274742a855a91088000150445945082e061a620cd89b361fe14cb302f3314ba981b017a2747d833000030adb1166a0b85e83361eccc600c25520cc00158620cd00613e0646b8601b4284000ca99f05e224ce93e0002d45b0442b0575898430c34c44e8fb05e59829b0f11482835a5527a0b6cba9216e6d46d0440006c4db0cc27a000cc19f05b4b8d8d301f6000ac15b62350c1708a13551187ce03cc14c2d9634aa35ad88c735ca304028b8aa3489eae31f62740000c0880b83705c0c256d8883361e220459985260bc40290b2e0c8629ae0880002b8332c6590178330005658806e2aec3c218886221b80005b2a00bc1803233e1b80015c62cadc0615a086170323102062610606e14e10020000668cdc660d076c1b8000b516c0c01919533e23cd6035362d6c660d076c100001ae,
0x2bc0cc004919ce6501600070c030072b71be0841e1f70e41d0c80921367e0278512b6152d94a32bc0cc538b516c3e9cc28e182331c503535c0cad6021000adc1082c2ac7c4fbdb20e41d25199011022cfc04f0a255c198a716a2d87d44f7304722b28eb50330da0329b0e281a821000dcdbc0cc19c341288330000441603f902adc7798c320220459f20a456c279f8058000b99533ee158fc82c0000f95b95a6185cca985c0c8564f904e3f05544c0215b40b05b030064654440913220840002c1742ed5302c0008cd2a8300642cdbb1b019c0b0000855846444402117453eca2a8192a9c108004c83b41ad943560c8180b8172ac0108000100740e8000020080181a0220440046b8ed2066052d03a1bc380719be5bc1b83888211019b1441e10007810054084ac1eea625742186b0c60b01686e17a2fcdb81d0006c47d82f36c4f52a8cd0dc000170bc17a274160000580c81710c1782f4628c736830037021,
0x6d368b7cdf8813867182101e040198400583ec548f70dc0f40c0ef150275000622ae5782c81d0003fc0615b05c2742c89213663cf888d1f42dad00b2166a944e8007383e87d0003f22744e80031c64c498ff00056e3b02e0b27c44408b1186396d10c1743262383235c2740006e07e1783115d2bcc380630a1fe63e6a09c3f027c370002e654caa8eda622740630b0dc0b4ca93e31e23c370000a4174ab8f7000564f90ff1ee0f42c8181de2a0f88881122a44b9fb3f4240548003f2b68481fb132508c980c152000540a9ab5579188a80000b8860b6b40324d7d3d284001198fa2180001f8671fe25cfd9fa9a8634480ff0007dc4489531b3507f8002e654caa8ed1ee3dc0003c07c5cca99551da3dc2e53113a0318586e05a6549f18f11e3ec0015b6140b84e9f1116e70590b34a4274001582b27c80613e05c0c84e9f10602256d0f70002d85d0bb54c3b4000f71642cd2909d0001382815e08000027851,
0x3e83b80003696d3ec19c4f96f3ea5c11c23a9953d8ee1e43cc4ed2fa5c7d8410835ae2740022a45c2e85db0113a000ab03807c0fc3715f2c427478b1088244199d2ea5f7b4818b53620b4d7032222adc5420d0dc002b71130fd5b59d381a943c40049a9392788a982add5b59d575aec1f49f90a064564ac1f40d4274004fba8c0b27d5450dc03acc09d09e144ab80d7128705435f32e1e109b60180d784706e0002484b19b1500004e80d2ae2a0281976be1e054a839296669452732c1f0bc89d000300659af152002bd57939f656f58791105e4540007c765697d2e32e1e1b00c01948ac4e8002b213c3700cb305e9b157aaf36564a06e000e243717a6be1eccb37811a330682850dc002bd103af26c2cad9450a2cce70c50dc0024d44f9392788ad9005813c289572b247c8f2674fb6d4700f183368199d28a4e7cc40abe058000fb595af35e816000a0752e8154a6bc084004d500b35808c6b8ed2069681d,
0x4635c769031e241cbc9813e280526a5b50ea456cae95e0830210dc03c081572b20b0198a588244187b10a5d4bd9982a16a2d8440890800dcac00c086c44160004588b832868412100000369f7518198409f5514770f10180b84e83f1e45e9af87a0f62a5b00792f349e945991642cd528330015eabcb34b2b26c8aca094529a543cda1e220d7b601623c80015807a3c697d2e2f465c3d0f10006c0e7d951643c40002e1dc274bd35f0f41ec54b600f25e5b1d27a50342cc8b254a2740057a13a0f6bcb34b2b26c8aca094529a543cda1e220d7b601622740003c07c5600602e13a5e9af87a152d803c979424244770002b15e808579018275170c96bc220d7b60ba0274000b2166040e7a52018325af08835e2c5b009d00126a4e49e22a3b816182adc57eb687d6754a29393f0645601b86a3e80b0000360580f41f95813a0b00003c07c5600602e13a6083ed6eadace99dd2815349c628c767810d22068,
0x50c3fc004971dd27078c9e1f68ad0a1c73923007f8001f4a4c5b0d33923ec000b519e360e30fa000ce99d8c03a633ae984a4627d0fd0c8c12230770000a81644eb10882c44818a811024d0684a1dc1bacc44a9282f05ea321c5839435e93c431ca51c413a0008f91456caec7c8fc1fa9d47700013a3b83b31a63d12a4a0bc17a1e0440f218e9f83e94a6d6274003830fcdb8a50f20012680206e0fa1f878b4869a300770ee0002f05ea931e2001a68ca19694c1a0e21dc0019db3c18032ce70cc0681b83b077634c793f88813a00227c9a0dc0008f9145c8ba87c8fc1fa9d41a0008d71da408348f120e5e4c0a0147e9352da915b2ba5780180388302125c5881981005c0bc20521a40440d70bc0660019d33b152304d90400005801c06e0800cc1a8a5066001884410815e8575793601000049a0815bab6b3a6774a297d27a5c5e0bd0840dc0022091035c8ac5e0cf3601000056eadacee97d2e2f45ec42833
]
private def chunks_g0_4 : List Nat := [
0xce1a868ce5b431552b9420001502cc4a9284baf6d181927149f800510334678d11b2a183fa2f7041283c21525c0024d0049396424f10c214150898ff4283c9440bf3984280033a676304888c8462e683f8cf736129cc113000a230487fba4128fd1110001f4405c20951047fa321c4a188090c00037c788ff5116828c1cc2140005aaca1fe0019d8df180305210c848212b0487f3f437c001ce1a174c251c53f56803fe091be0001a80d2082747fd98712f8c6fb10882c3c818a8110646f4b1141a19e250bd4391343289d000428860df0fa1f87928717c2fd440df0002f05ea881e4000c88df0f03c916a311f4444252321be000630c81e43c8000c018374d428bf390528888004571087d22c0d4c6a250bd110646e707d5084300033a676300609d3678338685d309419d18b1a190a146f87d0fc1fe26865225170a314c7c84280049a0081bac811f2283fc3e88010370825310882e644c8fa8302fd190e2,
0x50aeb93f0b21a8c74430f15745e0bd294db5160c0284000a10bf29451116e0e3b47106314200032c681c828800142a8717adf4a5142000f76eba1327e0019dc412181f49fb3a180304e98d0ba619ce883150a1fd099122180002a059678300659ce1989fd4287f4262249f800218ce8600c13a6342e986750af76eba132180002a059678300659ce198a15eedd74264300049a0081bac811f2284787710a0fa20040dc2094c41cc8fa1330605fa321c4a18770001e2bb05f0bf5104280033b8821f4770540b2cf0600cb39c3301a0ee0002748559827e3fca11442be51af490c1e4a222506a2028c84e800329414c8dbc05aa12d414616c2f5b8146000768a51cb932518000ae15f26ca19ccbce510000540b3128575c43297a47910c2840019dc410ee652f487d27e57cb033a182508a20c819291e2506a19e8c89f800300a20678d150f1309706589b174a23ec7f6c008a14400164a4a4d305a1e143c4a,
0x1700d06f80013a3b86fd982a17a4aa10c25c2f85fa88101708252861c48c84e80028c1dc3cb102982d45b0995104b8001626771043b87d218340689ce3ac306df0c72728c8253ed67afac9d10c000a1e2610c38a72c6390c0016814412e0a8196d816089a4301690c0003146b1ce2aa0024a49b7c779c934d30f0a1c578b46771043edea3883468c0542be30416ce50636862584a0d577a2a954001414a194a298548a85d7886340e21ca7f25400007cb78dbe4c8da45a5480015038c8b46d3f9388540000cba02a09be950000714e5bf9298002d014a294000e71d67f25080049a0081bac811423c37c8994217e405188d35d83a5740df0005083f880510e68710fa3f412917942000a187122d4638247d5c20948c8a100017b25c78880939279432146fa44c004410041f4b08df2261506f80006a034820eeb30e25f190c2857a4a30be17ea20405c20948c8712861dc001438bc1e4202e104a50a38919146,
0x2048b02a45426e0020a5df2544a8000ca272cfc8a1187d84e4001942900764a80d2ae3ec600cb4fe5fc00494936f8ca1de901b3943bc4124c8509700093532c0206eb20452ad93a25c37c770f22b6478850e95d05fad41c61be000600ca26c8acbf000398b285fa932b60003e8801027e4ce08e2b67ce5f4bd2740001db3b8824e83e87e2364e60a15725c56c60b3d094e6c640cf4624b80039626c56c0008a8dc55c001d13a63307d80023e0349d0df23c3ec851501be0015ec16274430790fb00132c6f93aab63b8a80f138e7247da2b18037c000b516ca4caa0000fa2005099c2a00019d9393a274c6613a0003006513647a4e40028822233c9b22b25c002658dfab64b8400813507e4f988e1be00078c4a1f61643522b3e95d6bb12e0001f44cb102180024ba14939278770006771043e8df196340e98df00132ca38dfab63bacd5ab73612915dd319474c6f8003931282c8c01948f477000b40a21ed111,
0x1f0000e395b01a5f8e48f8000318641cf22237c001612c42763bcbb9973fe92d7303e08c6fd9825c4b6f49390f04dc7c114ab6502f311e2fe3c89511b8285fad413c13a0022550186671ded17f0001f440199254000a292a1f0e247c0002329692e9182ce12883a5e28a002ad981278fe6d40f81f0000d45a12720019dc410ee1f49c8fb01a4dc3c283b56a109b80034f6849b80026e5fe8292d228500a292d0004b4951194b49748c16709441d2f12d00156cc117e5064aacd12a0008b49e5a818c4a8c1000a025facd0f8302001c492d25a00006b8925a47c8a12b0f055cc719257a2515b2bb1fa5fc0012d2329692e9182ce12883a5e25a002ad92d45a4f2d40c61f04b4001c63b42d89e0002fc4f07c59aa021e0d45a125a00115be925a3e92d25d1f041d748f80005fd439811162f5b693c2780013fa87b34604000bf2884f0bf8002c2cee208772723ecbf80da0aa0ecd5ab26e4a88ca5a4ba460b384a,
0x3c74cd187f1aae60888002541b488d982804d87d17fbd370879288bda2fc6fdfc0f2a1c3680029437c6917f0f01e4c75d7110249b58c646418d0c97f000a0dfc9c46faa0ae9b6cbae5fc000ae15f26ca1a87bce498a000093401037590b844509b0f21dc37c6911123c42874ae8222000e31caba637c004410db6603b8df26c5f8ad9370a4174afb3a1b031863bf92808c83521c1256a8169d350174c3680039e75ae997e000cf8633f90f0d0191835b5455d0814000164a4a4d350e034589370a41702e95f05ac60ab8df0012680206eb217088a1362b64dc2905d6745006fb9a0fee62d30d8182e6e0b86a0db04c83909bec1b4000ca1a473cad80067d13c690d8bf905c9b85267431863b9a0fe7ddcc06d134306099057b8399740e87b6500002414843889b80045e8c4711360011e89b47b8fd1f4968000a6178b012a0005507c0f800071caddd301a710e48c02220007c11e2143a57417e38c30ad4136,
0x3a949c0f820c1c4b8c79a30fe0780009412a844970002fe3611623218c08c0017e25e1f43f12eb505fc6c5fc0f0078c08c668007c1193903c0011627e1117c4ab8230481fcd198100024ad501e046090e9b403461ff0701e0011eaa592d8f75288a12e1b09f89700025f6a0bf8d8266605fc948040599160634381a8978000f1414c719201acf02e894432604000a0bf81e04918e2660004b8a031c280000528f552c96c7ba94450970d21b09fd2133c01a64cca0204fc5982c8da6821885021c25e0019fbec2304b80059292934c0f2871684b810341b5455c3144a25e165081110012680206eb20450969111f0206e13993e75daba8fa8763e0000f11f03e0004410fa444251f47375dabaa2b19e360e79110005fad417f1b17f1cd91126607c119573e62689c911000d02c58c672c234abb9805a354e9933000444b333d0d44cc63b961ac55c0f1d322200115a3118c5fc0001f040d006322b72d7f044157,
0x188e60ea028224080001ce19c8b59db971c4cf5cc0282240780009d0db1de92d47ae63e2cc01e222024250530bc082f48df1f48ca1d8c4190a204028601200115a31a503106452750c200792115101f05f2871be0023b0231be51c7d22c4654a2938c4191758c792e50c0803b87c62c0800022b4631d8bfd2828e31064527bac63c972860401dc3e3161be000ca28529026c5f00d42178c1000003e024088fa04170af48f25102d85f8dfbf81e54380900039410077b368150788e0400001022c0474a06f8baa4e8402eddc24c08000063040080000a026637c5b288136ff9420ca27839400210432870350892cc080c78200008ad17a31188044000090a51eaa5c97002044969188f75288a2dc4b6975f606d1f43949300d1f89fae12f114043d6487c7c4164b319404002400167b1607c0f8002c65900f9260002b857c9b286a1c3bca424d282511110011043b91103c1282985e68208ce7da619c91d1ed28,
0x464394631d6c1c4fc2b8672c0098001ce67415f0713f1ca000678d83948b59da593a98389fb9d05037c0024767e0a5ce93fc1c738eb0c60680009b03439450a828261a472013000ba68b46a8dac1ccf5b8dd78a64c49abeb8304501a00092926df194328009620de90ee57e69de70f0a1c5a1d6bd56f92052fa5d4602a0554240800049a0081bac811403c3b81004a0681b51939b1c4201430bf1907106739750a2640f00016a2f8678d872e72c1302b23f0604989813269836800462e648a0811c47e9cd87f17ca1a0a8c820247c850fd5c80d0005c226c5501029306832116b9a0fee6060820000711465d30da0d0000be19e36116b970da72d2c82b730250d08200011043e81e0947e8fdb9b0fe0d118b3f052389cea86190ce81005503c000678d83ac8b5cb8e250c34f070935040d0002471c4a1af6d181900d0e28200004d80f02051032116b9a0fee606081e0008b5cb8891c4e603680019e36116b97,
0x400000f598040098145e91be404252311f0078000e21ca5183b879216a183f903410404000bf068201430e50017089b0f20685183cb8901aa0c69a8816a5306f80017c2fd440340005286f8340943941422d202710e50c60500006d60e6e24fc15b9d20200116a3219e3e0002311ca318e50dac1cdc49f82b73a394001c445615f0713f1ca0009b02845a9641a0340001e5c480d2a45306f800068318641ca45cdb83c0dac1cdc6eb93f8a616c95935830bd41a0003880086d60e38aa1eeb93f1782f629a2e26a16e0c1147d68b0351312cc0d0000ca19c710e51c801b415fc8280011043b826bd21f41a04a1be0a1445a046512c158c81b67141300048ecfc148e273a37c642860fe449098df0007399d60e0fe44af10df0004d8142881a64dd420780688b46433a4fc1502a8884240d00052fba74bad195f0a81550903400033c6c1d645acf8711d4c1c0a03f9125023219d2130b20a00014a04c1281a0df,
0xbad78cc8d274202484da81056000140d53a675869028000744ea0d2050000670cf0460a015a2c190650121e20480023d54b25b1eea511428a5913f8551b76911706d0008c41355b4565fe9454a18832293d4ca9c782eb19132953c3c36e56c5060c94d0520008a3ec28a460b482600058cb3167052150088260508b43686e1be2dc6a9c83956a00880017a2fd4e0df0017805bae67d45245b8002524c92c2684e639c5b80016e2e45d445282a05440950dc0008c1147d44a52c06d000328670cf3bc0a00033d04a9006a9d33ac3481280089e012c811425a4e8144c1a2330a884c498f31802000050128fa39b0475dabaa2b1f02e4369ca3a835414000022098aa06d51034ce4284ba68b5cb8c872c2201400067a095168d53a6758690260003287d82500126acc3e30400000f4c1a224aa6151098931a639140dd661404940417b540de92940780037d00408177bebbb64c4b38252cc150b182000038070a5d,
0x3e08c18a27726090129ec724334678281382f20ee091927348c0261f8bc00f80011a278d08280007348c2f05e83e47ea7504c0003e8a132e094000931327b012000196345120230005400e2277243440f80012a4480f000b56541c901c00006c301562b81600d8002b01082c06901255833011036e38498993d806c0001a1823350f01b000889128cb034000f39ed11a044001e83df344498090000b01c83a0760cc0080200606804c8297f4369601e8ef2ee65cffa4b51eb981b0380800259871204642cc190d30a62280b5731a6391403e14c2f1650bb0ee9452719366940de97fc8404d8040004980f85223096d2ea581f807c00011bd20901284a1f00a01306db5e08c6a9ca02200072a8550e20079026001708128f2068a1c1280046325c0302625a8ac4e97f036310643893a8a18400e55116ad438240000441484a1f00a0368230480aed78d53940440002b6dc37c3c5d63220ac000b917408d16528,
0x32c01c6401c0003c08290f4c40cc00093132e3e100c04fc2260e8f020a43d3102b000e4c658d0446e3c158250660a4189d97e6778649d61cb2d0f282d052000468911e2738840c9066000440920520c4ec9de192035939e505a0ac001504fc31c649ca3a801e504a49440a4000cf1a289dc98bcb560c40f0250510754788250c324e68262303f17801e00024c4c09903ca3dc7882180698069ad3b00b40f000182330669c439d2805b4a200f2900f8000b125cab49c0cd2788a81a18233199b8d1227387701c00006c0e05c0c01858281f0536624e49e22a0ac120257247b04e28105835d13a231a806c0022244a350160003dae4c3f89e89236a244582320ac001eb3dee441209c5022f4e78d96e6e4843029000068118cc72638a248a28911608c81f000560ac8420d2026cc49c93c4540fa20668e380e03194007a51029170555c9084948070000293d8e48490b951e0a40007d102a3e520b944856c14800,
0x6f436a0f9193a00b0001eb3dee444989c5020b05e955056000290f701a0cecc49c0232788a8660563883042052428d4406d50824e0e1072137d8088001863510f86d000264128660002e06b9c644eccc5f0d83a00d4611195e507c510a35ec381fa58f14240883afe5903d43000044ae403f82b17c73edf41f232740158003dee45c4dbb03d2724f115056e407115522628ec891983e0cc0007f101081490db5261f84159123240d632c320e0ac0002b3dee441481a3d65543c89c9392788a913052000290f701a0a41480087d6624e13493c4540fa257200684689e13e32c680422ba034cb0853a60d0158003dee461f3894ef6ec658d09385124f1d322b28089887945290148002b056421009b312724f1150388819a38e94007a510292aa44c42ca403800014c200670744490300e3253f0290002104a897948a3e5315b5552a1e68290002f06c9cf03c0000e01f03c0a4158258400ce0e87f11a2793f292,
0x1160008a87d100e41f8b7d94128837000440cd19db8e03c2d8149ebb312724f11500efc6504a20d200044092126634d04df05b1e64e13c7e69fa4f07d9492825102900006c31b050460a6cc49c93c4540fb9013e7b01201b0007adc88298f24c26f8290012724f115048304aa9131162713f829000889c80c01947601691883c2084d5a1048000ac96223206ecc49c93c4540f8240d37a43701c2180a5445ed38a72df981b00034072b410dc000678d103843014bf339677c18ded50c0a01480004607086024620e483f0cf052301f9a233be0c4140c950c090001c504c2d41480050a2344fa7f7e60a0189df038000f41eb722f9c01809082118440921266366fc793404616341e19c20da09130360000d81c60a0a40882bb312724f115058388198603da7a833420127070829072129e8088000fe201490600002e06b9c644e2f86c3f33a04657b11839a0cc002257210fa2707f11a2788a1960fc394e7bf3,
0xb821b8000693d61b8f78931387a04092a034df4aac9f2261a400047090e50118bd1925540d05343e2040004108c580b296801a1603706325408c3f49f94009066b92944fc43e86e000714e5bf30fc000b11e81102484991931a6808c41e19cb19a08832261b8000420867bc0d8520b8094955bb1a00a64fdc293227089b3e18ece8348003887286382900011c240251a23650f8c9728d4c06b54b220d41280043c8a064825000584f404709024c4c0997252646c9f010ed4ccd80d0360024d4947236600b80002e0442084308c558ae15a01a1600d86960a18c375981164540e3924482104f8818827a812888052718ca9181a50780880003c268f62230382e0e33f338a2fa8c4410fca044409b038001c807f11a2798b07e13607049a8d50230ce28bb0380005f0d439ea04ad892184a2c4d8004fe071f98ff39e0700007d100204129ea8823e84441e2306544d000722079c906e1171e4984df0dc0024e49e,
0x3c094f78770f21f2cdb893d73440688132c026208bd11c148955cf2313a416966b773a09e0c79cd2583499823263c189e51ac898268da8b002400099baee42fe2f01c4bd8719191f84022404d4f21a400041086118f58782c05a0b280d0b14164b4e48822f5f311832e2481693c04a18d1210d09834a2b825000589a484c2329c93e0f41eabe0128000d27bc3b8790f8e24f5cd101a6580d852b9f3a41282d8822f05e92ab76342744e692c7953301b000104218463d61e03c96501b4164b4e48822f5f3197110248169030d212811c301829fc3480041ae40260cc6b61a40008b0d2078371ef102024950950561482e15f23170a105f61ec4260e0935081b53828821e209f102b00127d4537d72175c4a80008e121c9086132435b98810007a0048992c211dc9009000104218463d6580b416501a160370637244a84087d8837082610d0dc0024fa8a6fa255c8081000cee21cd5006220498bd442130c6913,
0x3818dc907db84132208bd4500700033b8862f510807098c584f09641a0700022044618c9501b038e4842441b84131145180fc2d80d80093e7194541a1843487028911e64a0f0960360000d82404a0a40f82b0341242512a046e4c3339219e2f22088504c068000422c21489522572023468b0f0c036c0382b00127e50be8834df5f888410a381c8049094b70261f0052001138cb1a0345118422c24a82902503ee4046b0f0c036c0382500127df41c47203041280008e12012227726434aa8250cce48679f01052d08c41e0480024ac9f7d00a46728f1407c04889c5123014102500032c680d12e408c21392108284e980d32e26591824000104218462c05a0b280d0b006c12c9f03f282513f110821489b4119c340130632547b01201b0005888c826192a19ca04c0fecfc8c2c75e89f0878260000a43f0d004a001118c019432c3f49f03e7608c41e5e02097a0fc1fabda0604c176e500d8007220ae3c81b,
0x19a6b8193850e41d21b01b000f0e59c6802e05c000ae166738e98c0034000d9a9c6e0e54654e7160044f905d0c45c0191234be3cdc287273c0f52f01700024c4c19b022000928040120000ec9592e0126bc3e89c004010039b29dc9a4222295340b8110136604581a0360700f81e05208c2484a254cec8990d0997a402000046e4825825048314aa9131229f81180044a0b012024000cec5e8f24437a4268250008811392a03e08c122231a80b07102517c0d041a9203e000e7c410596f80383304a0002905c2be462fb02406821448b0f048000e7dbe3a0465792f62123617b824000200331ed0460024fbe83daa284c18c32423c0f80008e1200e01e7244344209f39e8a040b932aa31db98d46e4a084401c00089cb91cfb7c7408cc1f03820cf8394142351118420ccc901ab230380024fbe88343817b0d85eee48500f058a07000041086118b01682ca0342c01b03c0a40e04a254cec89de90984340d800,
0xba18a01a63240090003860481743157daf65c00981404ad30661b2048000600ca03a73639c7132f6d03901688f2481e0250007c81182436647a1e0e923e07e190240002c0f08a90e447e1e0ea86e090004e702208c003c39671a00d8b11a365006a9903e174315f8036000f9004110248499f10b25b00a9a003e0014e39f88139c0d80d152a644989c3e4f1c3112432e228f88592e806c004d503a044cb9f20c41cccc0162445d1e283d0360000600e03b6500b9b015c2c85995539c324d881502d6b5bc4e409f6c6d94a302e0000d1b336e2c0600ca03806e724e69d16c82c85b02e4722b0723c2044f905d0c45940b80096605c31c683e4a700881700013827cb703606c0001c8d12cc8f91c8120f02ca480380011aa3b0b20700001723e4700d8dc1bc0700f9f2972174314ba2e00c9c28720e809c0d8000392e65d0a8022acc0f80039a0740a0152ee0f81f81884f0de7381c000b91760021d63f5750cc,
0xea55d5581b0000901280d23c6bc8d8275d10c86f01f0524a2738261260900005d0c401131a781c2c10620f0246e76018290002c2d281d05a73c0b4738e36d0138007872cc0ec6852ea71cfce7132f18818f0246e75e202500009014c68250094e7cb316047a1e0270480027382304c0a4000e91d847cd7ae88643180f85d0c4c1070a6304e0005b47303a6c63881502d6d01280052ea70118240015e40d82715e2c45a0d1b28090069d62376f81281fafb5ec134a3b6414afc03f49a06c0038625139c1309813208c069af9a80fc609b5026ca81380032e0743999802405a4903c07a060130007872ce340262502bc588b41a365006a993ac07ebed7b04928ed95be0a57e01fa4d0480027382412608d4c80d1520980019703a1cccc01202c489e283d9240900001b0482bc588b41a36500691b3ad6f81281f0ba18afc01b000aae190751d70c41280070c0908d80d35e6dc548c123c6d409ae8864e746f01f,
0x580002e8620580f0b83560640b0000290820701a0350380000e04115c2ce2084e6f01d04f0330380002785b9cd6ca740410000988183309c1a0351f707c5a01a8000e41d0cf03400001018b9d3ee7e01f09132a5dc0a8330000100981433a0c40000c01d6500e01c0013902704f9220a400378056279518240006c0d99b71603006501c05339220ce69d16c82c85b05818cf90110491a25991c16a6b81902b8ac0700001d04a47c8e4560560c8138153e4188bb82c00013827c9104a47c8e0290467c82e8622e00c815c56078165a10290001c8479950560021b87211ea9c148001500461b88f54e09c003c3966012340240467c82e8622e048d2fbc61423cdcf03d4bc0940029553623c1200002e06e4a44a27005c0000c01c076250ae166068e70c93620540b4d8b5b1240d80002f2500dce49cd3a2d90592d00f81fb1303005c0004e09f1bdc301b360090578b116873edf1d002405a490593e36ca51b78,
0x80a15249024000010129b33a63ec6711e0249520883c23e6bce935318c094000c01940112a03c0c27340a96c04a0001303420604494031046094581b45b48dc31824048000e781d04a14031a3768c0f05b1b102ac501280003a0911b8b63620540b5b404a0002e8622e00900002336833467ab0046000600ca35cac0668230000300701db2808c128ae1642cc0d15539c324d881502c092724a3b641542d16e034000d81b336e2c0600ca04e096720514791a259a542380f08fc0904a000138849c81452a4a30780fad905a3f454c1380004e950288650d63bccb19b2ca188f908804e0001e03e0c85c0b9832062234ca827000074118ae1642cc0d1ce1926c40a816b59361290230006c0d99b71603006502304b3902823c8d12cd2a11c07847e04823000094319f22062a00883135c33558025000950940610227c8128009220b0f90232500948f91c04e08c0002c4789501e03e0b91a25991c2e00ca2b02b,
0x250044f91970e623c509f10b4060309fa02e000068270582c058b5304e000161af0660b0000512c25a031041000d4e260c621c7c44799733c2601980015e2d0eb3780eb6f8871f12aea84160001092ea723860a32de51db20aa16a3d4b922d1a259826b280b0581cfb4c2a4ea01223f044b711e04c000d991e80b0447482c00046c0682636073c5811e80a098000a921c0b05a1d6b7c098003860480341308410b39248c6f94614238db28e71e8209cf1600ccd78c63a00480b034924090000b4b7c010e8034066058b60330002a4160b41a275adf0340667c81a96c05a4ec20800126261568350000f42a24c068000290533f09301f89e8920cc001af36e8f22601d1831a23f1b58f92cc8d81323c686028521307c81600004c0d0128272065b0ba03e0bc7dc1300005a0740b5b404e0001e03d0303bccf025001651c30249c924637ca30a11c6d94734791a25982536073c5811e8223a48f9af18c74009016,
0x380000202705815c140331803294588a3480480b04117ad6c6b1b604e0019e955082000020331782f4da0132a26c80b0cc6b60cc001551f6011278131b26d0198001960a0140006760105e0bd362058a882c000340688043a62f5ad95102c0a0001593fe810438931306900b32b04e000d81b31c80b80e81c1151f0600ca196691c281202c0ca3fc8035c3357211f36d078a7c50242070000250de1c188316882278088310462f05e83004c000d81b304632c118002e60740d88f142070124410560505e0bd060094000852c001078b3b6825546728f13c0a009b2b02c5882b33d048000d81b31803294581c0007f90120313006c005944366c0d98b01803291d81a03615d278cc6825d45b01a000070378700e20680d0002e654c0d08410a070e68b66f223ddd01c0000100a0156360a0d6823130070003168823b44f0b50620c00d0009b53c004c612df18e70ac087338c0b81c0352501202604a10413d94,
0x2d80b40b01a07c0fcb681f5443bc0d0002e654ccf81a0000680b8170011067201c0002c85981d39f5e4548170780f40c37510a0a4bb02d029134649af1a26b80b8006a605c688170006c0db81d1622d2a9d791a205c1e03d0303bc0d1976eb55e9ed551107c40f9760286b863034034000420859460a6d92b41b60d00d0002ba05ebed7b03465c3988f3e214cb881233005c0008410b2440e8290be184b897602404c0a9ae345134398c8710068001582d87c81681602e0ad0189906a05c000840533601aa032e623cd00170000740b83606e0e2c4808018038b047a2ca10c290550220681d03b2c40880901608a070118243646d85e8410955840a1770220006b15517ad6c120003606ce250040ae300650cb2ce050d725119a08c0008410a4100eb2b89a0983a09e642090d984a1a65dc0a4470380000d0250380680006f0e0c42209030220c4118bc17a0c0088002e654c0d81c04ec42208bc17a40c18830,
0x5e318871f111a6700d0000e41cc4781d0567c40a01522c3b4dc0220002641a81f0002be51db20aa45a344b323647602aff1cc068000170341400f8b216673c548220780f40c0ef6eb1c63a29a8d12cc8d91d86cbfe3a8dd02e002230242d8d502e8621926bc68a4e044000d81b789408c588b494739c68db20b2088f901f2d80b4d607412eab40f8000342c8e78250780f40c3759476c82a0594085d81688740224cd101a000d4e2346b9aa074680d10485b1aa0bd192cf8d7039026050b885e39a2e91d0250000b40e816b38090001b036f128270b11695e46881a0780f42c9f1b6528c7796a05b4f4ab81a0005741201aafb5eccb873346048b88570ce7c52a8db114aac0d0002bb28e73a03b6415c390732e26b00901302ae1c6d9b80480000b85092208c593750e623c5082b05adc8649fa07ad500b8003606dc588b41a2088f901a0780f40c0ef6eb4f4441f16e41506324d0460002e862bf008800158,
0x4e094589af1929481f03f0300940037203a0ac6481536209c004910080a4128d7364048138c935f6b812800362948024d802a09c004d5152099b90c94a40f81f81804c000429b39220101494e04a344d78c94a51340a83e2ec098001b40645d8d006103e7c81280073d15a3411c96608c001cf03a2a411050922dd43988f1420adb90151927e81eb540440023581d0340f01e8181dedd4428292ec050da0d135e32558822000575a9c460e423c689b43e204c0a1710a6680f901f0340000601709e1440d5ba8942c8599cf1520881e03d2ec0b40c3759476c82a88740224cd1017000575a9c460e63441201f3e468c09171b3414c2f05f4920880015e0342c8599cf1520881e03d2ec0b40a0186ea215c18c935e344d701a000575a9c468d60243907311e28468c633e30e42d0ae0307e8309f203e5b4091a0028750609ae044000af1b036f20c588b49123440d02232edd643c8503e80c1e03d2ec050d716d,
0xb9e0600a81800136804c618c70e40e0000540740b83606e0e0044410de86cd81b705c2c45a00c29610cb0b3e1a21482e33ab9e0500a8c60340eda002f2cc17e258866461cd8c1574d605c00153034210431fd55655c0d00071112c0205f0245980d00034480c4381800136a7801d013184b7c639c2b027181c8de05c170b216608ce78a90340f01e8186eb28ed90540b25b817dab368050bb0510440940b80067d1180180f0201c839c7690209ce7a3a8d12cc8ec081ba3a17fc758e91c476a520a20680f81a000098118274751a25991c23b0201180007c0fc0c02700073c548250780f40c0ef6eb1c63a29a8d12cc8ec361ba3a23aaff04a002230250e41ccd601f0a139dba08a32a09400004028054da354192344d7825000575a9c468ec344da0130285c4d601f3e4b64f8dcf8882280f800044098118250a01cc478a1922dc8649fa4a40fc110000780f40c0ef5351a25991c23b0d8130000461c847826,
0x2104288f0449186b24404c0a14805313c7f011000676010670a9364a3c4f0123f8158b10260008080e8279820941402605268cd5cc502b30cd88250000100901627a0a4000c935ece8290d46780a00033b03610c54b3c04e001230c71b28f8d7032358260e69fe1a490c290260002104289e044919cf0d629ea401280018e364d7a9200e36c110002c320e6a80a03a0685ec8504408c3982403f670090162cc14cd88a92be172cd4428882280f80000e0ac120000080500a9b80460000e82304807cdc01327a07c0000703a0ac1681437008c000243632240fc8703e00189c4600831c039ae0286b0430875260880033e01401063b3a0a66b8b3013034000d81b705c076bc80c15234068961afb5ec0d0bf03007c0399802c6e00a02b030000d1c7601a074121b80242a40a1660a617d2705c2be07c0024348d1040e8430a48fae78c60280540d01a000638cb8184869382f8bf2cc01c091a30300002198e,
0x9f207e322c004519c0a8231ae364d8a4620d1a454b3c05210c68a440951304306c0e71588e41a8d40680015f2d2010298122ce0880016267601054829024cf0201b21ae154119670949540f8001920101416235ece99dd1802410c689ae06459cbb057034000b080a0080685e8232be5a4090532cc028001b036e0b80280c152344b0819a317e01184a2d2048b301900010c29005b9e08c0abbd0245980c88410ca658c1570320000e8180de1c038cf18833ce7a01f1782f411b1433e4f80b3100526c45485c470060001b036e0b85f0bf0182a4681610468e021dcf03e000b995303007c060221782f4118250486b0131956284f8453106221700c000404010129ab3580a413016130c50d89fe15217030a4e04a000430871e20980009e00e010cf99d0240940044103a0941102648c35813b3b0500a4d5815362088000d0152010d933c086048d19a489824c1380018e364d79ae0646b04308752436d49826,
0x6ea1e8e7d2f2f54b8208000040040302706ad883d1b0a5e65e9704100002c0700f00400c140350814a01052701a6583e1790800000580e01e008019ce0402d0069af0800026a81d0053aa6b4ec22e0285349aab55781b0080720026ad410050f81a8000040066403400000800cb6066000010019180c8000020031b41880000400e3c0300000080348305e000010039780b40000200d300160000040067c02b00000801d0005400001001a3e0a4000020074981400000401a9682700000801d3804a00001006a7c0900000200350c1180000400ea401f00000800d6c03400001003ae8064000020036000c00000400ec1817000008035860220024080200c0023b0020060023580100200000802006010030020011ae3b4810131b63c4b6981546bc01101e0400b81c06c0dc1c0080300e81dc629e53c56046708b1a40c80a0180685e0bd04c08cb48070526b03a45923b1aa0d00a00120e604f80080240d462,
0x5d1183907324f0207542324315c69dce05c000550ab1840740302805c32dbd8893b6048d39a810e0b80038b00c21843b240b6689240984c00b80008410a234478a400a0040180788c2a855b240446a0788128901d529bde4c03a02dacd24302e068e71fc9a4038008d40660d02d0012a40ca89052000390737760a0000af17c2fc038070005cca98440400026a8018821bc102461582b40d03a07691c0d0001542ae6a81a0740ed238200005cca98395220680000b01c03c1ad890160000100100c09c1482c05e0d41cc9592f2688302e03206857521a406c18852fa5c06400002002018138358821d99dd2f2f54b80d000016038078020060640d02805a0c01a82001a294200af2206bc0c80000400c030310660d637cb78e12e0200410180b8590b30845e8be87854a221af0c5128a8c170000f41ed528420000080080300c6cdb107a0f62c0d802e020301af37811a3315182e0000080080604e0d4208b2,
0x16800c82600118c048250000c81ac8d048002578080100001a0359920880002b06b3e8108000320291482000009c1ad2e03e00012835a720740002406b4fc0e00002e0d6c20170000441ad87022000020082340200000200c0b01783500a4180d00000400c0f82a06a01403821014000028070112ac0400000a01e55008001254028070013540e8090040041ccea9ad3b00e00b06c0dc1c1170100285308b03429c02bf19421c038c648c4110028000de2926a80900200e5082094a0e81dc6294eb0014c6905a0140611c00f15839073b1849e040ec23a580b28430b69485fc0900a000550ab00200c140077bc3b08e9650865802abdf10e868038000e81d5dd80700029002801006018b41610204741101402a55c0382e1782f4130310611183935424f76a040e81d4b3890adb1fcb8473a6900a000558c700800624030024598180000ea230480398b235948031000128298036880c0002996e112803039,
0x805000016008058000060345b02e000006028b585b0000d81a8360000041ad890b40001d035074002308090120000080301457c2c80000200c051600b00001b83506e0001e83507a0001e0350780001f83507e0001f03507c0001c0350700000301a2da15c001ff034158000010064b02a800b040142a00091c0142980000200ccb0520000040180a61e13400002006014bc00200000c05442098002c4005096000010052f81280000100c73c248006ee00424000004014be847000008030052f41180000200a01db1045000008029800880000100300a5e4218000040180297b084002590190820021c81908000000803b7c0ec000010060299d039000750008340014e802833001104008320000640d22a0620000301a8860c00000200c01cd882f000008030073600b80000500ea081680000a01d4182c000008028076c00ac0000200e6cc1500000401cd90290000080180735c0a00000200601cd7827,
0x540b8260c00340000d81a00c0000080603c004000490d60640c800002018ad8820003001c8810001ac360070d80001c8621003041488000030065827100000258720221a4000580d20881100004e0a05f07f0001dc2a0430300e4318170ee000048400800001984d03a1f8000aa00b7f00280000a01dfc80700174c0c8190002c0055a80140003c0470fa0000485a0ec0000301a68c1d4001fe0341d0000190348b83980003206aca87200067000871001660008700000942004000166c0086f000064055990dc0000080339a00c000190148ac3680000200ce706c0007580086b0015500c86a001328028690013ec028680014bc028660015000283500008c1ad45046002a30050ca0000c035b020600058500a18c0000100c0699d8620000180d3190c20000080632e1800000100c0698805f0000040301a2c41780000100c068b085d000004248cc3ac04c00013008010000120080480001500805400014,
0x560342907c08600c0005d0120900c01b042004078150081e036007098238050140aa1700b0031040ac0684804e0ec008000980083680a19c0b06b0301120b4050000b01d8110490260d40e0340081582d84e008001910580c21d80f0061281402d871008054000580740543204f4020500005a0ec090090180c01bedd06900a0002284605406c3a80118e1304402808e0340a04413200c028010000241207a0f68081080004606c0d8000420600c0000ca0480d8000d00480c0000040240903209a17c3f0881120805a8280280102c83c0ba030250120001500d8240301dc06810072160408c107e1780902902400020002048000010090100200000201209405800012008048000160e01b8360b0174060100480081904d0be1f8468880fe010250020001500d8180540e41981d0040080004606a070150000181102304712609000032100210020020040002e01502a00029858048078000540c40600d800,
0x41e400800004010218020000040182b002000080040080000300318000c00018014008290040001300100300018c010090240100280300e020488170840583704e0ae008000240101ec0500000801c2300800007c03807000198030070000140180600c0001e8030060001e00300a0000482400800c0283e07e0181a8110381e83a003000008048120080c43904f04c0bc2b81600c0002080201202c0402400601000c659621a8100312380cc0e82a0f406863c5600600001009048048108040021142302a08e1f4030880a21306487300a00006001002000070010080001201b0060280083c07a0340880f0080143c06c00e0040003807c0fc048240360340880f00a1e0360070920d40e0560ce0640500000e02803800054008048120621c8278260ae0bc0b011000008048240240603d07001e180258110d213c188260ae0581780d000104010090100900c4b10400c419835038074300780f43001500f,
0x12001
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 506944) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 506944 11 11 2047 255 3807 60 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 506944 rows :=
  refute_of_checkInstance 7 506944 11 11 2047 255 3807 60 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro w
  have hc := OMA.R45.glue_g0 (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
