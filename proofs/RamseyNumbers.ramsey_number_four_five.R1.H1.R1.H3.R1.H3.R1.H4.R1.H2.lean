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
[0,1,2,3,5,4,6],
[0,1,2,3,5,6,4],
[0,1,2,3,6,4,5],
[0,1,2,3,6,5,4],
[0,1,3,2,4,5,6],
[0,1,3,2,4,6,5],
[0,1,3,2,5,4,6],
[0,1,3,2,5,6,4],
[0,1,3,2,6,4,5],
[0,1,3,2,6,5,4],
[0,2,1,3,4,5,6],
[0,2,1,3,4,6,5],
[0,2,1,3,5,4,6],
[0,2,1,3,5,6,4],
[0,2,1,3,6,4,5],
[0,2,1,3,6,5,4],
[0,2,3,1,4,5,6],
[0,2,3,1,4,6,5],
[0,2,3,1,5,4,6],
[0,2,3,1,5,6,4],
[0,2,3,1,6,4,5],
[0,2,3,1,6,5,4],
[0,3,1,2,4,5,6],
[0,3,1,2,4,6,5],
[0,3,1,2,5,4,6],
[0,3,1,2,5,6,4],
[0,3,1,2,6,4,5],
[0,3,1,2,6,5,4],
[0,3,2,1,4,5,6],
[0,3,2,1,4,6,5],
[0,3,2,1,5,4,6],
[0,3,2,1,5,6,4],
[0,3,2,1,6,4,5],
[0,3,2,1,6,5,4],
[1,0,2,3,4,5,6],
[1,0,2,3,4,6,5],
[1,0,2,3,5,4,6],
[1,0,2,3,5,6,4],
[1,0,2,3,6,4,5],
[1,0,2,3,6,5,4],
[1,0,3,2,4,5,6],
[1,0,3,2,4,6,5],
[1,0,3,2,5,4,6],
[1,0,3,2,5,6,4],
[1,0,3,2,6,4,5],
[1,0,3,2,6,5,4],
[1,2,0,3,4,5,6],
[1,2,0,3,4,6,5],
[1,2,0,3,5,4,6],
[1,2,0,3,5,6,4],
[1,2,0,3,6,4,5],
[1,2,0,3,6,5,4],
[1,2,3,0,4,5,6],
[1,2,3,0,4,6,5],
[1,2,3,0,5,4,6],
[1,2,3,0,5,6,4],
[1,2,3,0,6,4,5],
[1,2,3,0,6,5,4],
[1,3,0,2,4,5,6],
[1,3,0,2,4,6,5],
[1,3,0,2,5,4,6],
[1,3,0,2,5,6,4],
[1,3,0,2,6,4,5],
[1,3,0,2,6,5,4],
[1,3,2,0,4,5,6],
[1,3,2,0,4,6,5],
[1,3,2,0,5,4,6],
[1,3,2,0,5,6,4],
[1,3,2,0,6,4,5],
[1,3,2,0,6,5,4],
[2,0,1,3,4,5,6],
[2,0,1,3,4,6,5],
[2,0,1,3,5,4,6],
[2,0,1,3,5,6,4],
[2,0,1,3,6,4,5],
[2,0,1,3,6,5,4],
[2,0,3,1,4,5,6],
[2,0,3,1,4,6,5],
[2,0,3,1,5,4,6],
[2,0,3,1,5,6,4],
[2,0,3,1,6,4,5],
[2,0,3,1,6,5,4],
[2,1,0,3,4,5,6],
[2,1,0,3,4,6,5],
[2,1,0,3,5,4,6],
[2,1,0,3,5,6,4],
[2,1,0,3,6,4,5],
[2,1,0,3,6,5,4],
[2,1,3,0,4,5,6],
[2,1,3,0,4,6,5],
[2,1,3,0,5,4,6],
[2,1,3,0,5,6,4],
[2,1,3,0,6,4,5],
[2,1,3,0,6,5,4],
[2,3,0,1,4,5,6],
[2,3,0,1,4,6,5],
[2,3,0,1,5,4,6],
[2,3,0,1,5,6,4],
[2,3,0,1,6,4,5],
[2,3,0,1,6,5,4],
[2,3,1,0,4,5,6],
[2,3,1,0,4,6,5],
[2,3,1,0,5,4,6],
[2,3,1,0,5,6,4],
[2,3,1,0,6,4,5],
[2,3,1,0,6,5,4],
[3,0,1,2,4,5,6],
[3,0,1,2,4,6,5],
[3,0,1,2,5,4,6],
[3,0,1,2,5,6,4],
[3,0,1,2,6,4,5],
[3,0,1,2,6,5,4],
[3,0,2,1,4,5,6],
[3,0,2,1,4,6,5],
[3,0,2,1,5,4,6],
[3,0,2,1,5,6,4],
[3,0,2,1,6,4,5],
[3,0,2,1,6,5,4],
[3,1,0,2,4,5,6],
[3,1,0,2,4,6,5],
[3,1,0,2,5,4,6],
[3,1,0,2,5,6,4],
[3,1,0,2,6,4,5],
[3,1,0,2,6,5,4],
[3,1,2,0,4,5,6],
[3,1,2,0,4,6,5],
[3,1,2,0,5,4,6],
[3,1,2,0,5,6,4],
[3,1,2,0,6,4,5],
[3,1,2,0,6,5,4],
[3,2,0,1,4,5,6],
[3,2,0,1,4,6,5],
[3,2,0,1,5,4,6],
[3,2,0,1,5,6,4],
[3,2,0,1,6,4,5],
[3,2,0,1,6,5,4],
[3,2,1,0,4,5,6],
[3,2,1,0,4,6,5],
[3,2,1,0,5,4,6],
[3,2,1,0,5,6,4],
[3,2,1,0,6,4,5],
[3,2,1,0,6,5,4]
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
(10,1,10),(10,2,10),(10,3,10),(10,4,10),(10,5,10),(10,6,10),(10,7,10),(11,0,10),(11,1,10),(11,2,10),(11,3,10),(11,4,10),(11,5,10),(11,6,10),(11,7,10),(12,0,10),
(12,1,10),(12,2,10),(12,3,10),(12,4,10),(12,5,10),(12,6,10),(12,7,10),(13,0,10),(13,1,10),(13,2,10),(13,3,10),(13,4,10),(13,5,10),(13,6,10),(13,7,10),(14,0,10),
(14,1,10),(14,2,10),(14,3,10),(14,4,10),(14,5,10),(14,6,10),(14,7,10),(15,0,10),(15,1,10),(15,2,10),(15,3,10),(15,4,10),(15,5,10),(15,6,10),(15,7,10),(16,0,10),
(16,1,10),(16,2,10),(16,3,10),(16,4,10),(16,5,10),(16,6,10),(16,7,10),(17,0,10),(17,1,10),(17,2,10),(17,3,10),(17,4,10),(17,5,10),(17,6,10),(17,7,10),(18,0,10),
(18,1,10),(18,2,10),(18,3,10),(18,4,10),(18,5,10),(18,6,10),(18,7,10),(19,0,10),(19,1,10),(19,2,10),(19,3,10),(19,4,10),(19,5,10),(19,6,10),(19,7,10),(20,0,10),
(20,1,10),(20,2,10),(20,3,10),(20,4,10),(20,5,10),(20,6,10),(20,7,10),(21,0,10),(21,1,10),(21,2,10),(21,3,10),(21,4,10),(21,5,10),(21,6,10),(21,7,10),(22,0,10),
(22,1,10),(22,2,10),(22,3,10),(22,4,10),(22,5,10),(22,6,10),(22,7,10),(23,0,10),(23,1,10),(23,2,10),(23,3,10),(23,4,10),(23,5,10),(23,6,10),(23,7,10),(24,0,10),
(24,1,10),(24,2,10),(24,3,10),(24,4,10),(24,5,10),(24,6,10),(24,7,10),(25,0,10),(25,1,10),(25,2,10),(25,3,10),(25,4,10),(25,5,10),(25,6,10),(25,7,10),(26,0,10),
(26,1,10),(26,2,10),(26,3,10),(26,4,10),(26,5,10),(26,6,10),(26,7,10),(27,0,10),(27,1,10),(27,2,10),(27,3,10),(27,4,10),(27,5,10),(27,6,10),(27,7,10),(28,0,10),
(28,1,10),(28,2,10),(28,3,10),(28,4,10),(28,5,10),(28,6,10),(28,7,10),(29,0,10),(29,1,10),(29,2,10),(29,3,10),(29,4,10),(29,5,10),(29,6,10),(29,7,10),(30,0,10),
(30,1,10),(30,2,10),(30,3,10),(30,4,10),(30,5,10),(30,6,10),(30,7,10),(31,0,10),(31,1,10),(31,2,10),(31,3,10),(31,4,10),(31,5,10),(31,6,10),(31,7,10),(32,0,10),
(32,1,10),(32,2,10),(32,3,10),(32,4,10),(32,5,10),(32,6,10),(32,7,10),(33,0,10),(33,1,10),(33,2,10),(33,3,10),(33,4,10),(33,5,10),(33,6,10),(33,7,10),(34,0,10),
(34,1,10),(34,2,10),(34,3,10),(34,4,10),(34,5,10),(34,6,10),(34,7,10),(35,0,10),(35,1,10),(35,2,10),(35,3,10),(35,4,10),(35,5,10),(35,6,10),(35,7,10),(36,0,10),
(36,1,10),(36,2,10),(36,3,10),(36,4,10),(36,5,10),(36,6,10),(36,7,10),(37,0,10),(37,1,10),(37,2,10),(37,3,10),(37,4,10),(37,5,10),(37,6,10),(37,7,10),(38,0,10),
(38,1,10),(38,2,10),(38,3,10),(38,4,10),(38,5,10),(38,6,10),(38,7,10),(39,0,10),(39,1,10),(39,2,10),(39,3,10),(39,4,10),(39,5,10),(39,6,10),(39,7,10),(40,0,10),
(40,1,10),(40,2,10),(40,3,10),(40,4,10),(40,5,10),(40,6,10),(40,7,10),(41,0,10),(41,1,10),(41,2,10),(41,3,10),(41,4,10),(41,5,10),(41,6,10),(41,7,10),(42,0,10),
(42,1,10),(42,2,10),(42,3,10),(42,4,10),(42,5,10),(42,6,10),(42,7,10),(43,0,10),(43,1,10),(43,2,10),(43,3,10),(43,4,10),(43,5,10),(43,6,10),(43,7,10),(44,0,10),
(44,1,10),(44,2,10),(44,3,10),(44,4,10),(44,5,10),(44,6,10),(44,7,10),(45,0,10),(45,1,10),(45,2,10),(45,3,10),(45,4,10),(45,5,10),(45,6,10),(45,7,10),(46,0,10),
(46,1,10),(46,2,10),(46,3,10),(46,4,10),(46,5,10),(46,6,10),(46,7,10),(47,0,10),(47,1,10),(47,2,10),(47,3,10),(47,4,10),(47,5,10),(47,6,10),(47,7,10),(48,0,10),
(48,1,10),(48,2,10),(48,3,10),(48,4,10),(48,5,10),(48,6,10),(48,7,10),(49,0,10),(49,1,10),(49,2,10),(49,3,10),(49,4,10),(49,5,10),(49,6,10),(49,7,10),(50,0,10),
(50,1,10),(50,2,10),(50,3,10),(50,4,10),(50,5,10),(50,6,10),(50,7,10),(51,0,10),(51,1,10),(51,2,10),(51,3,10),(51,4,10),(51,5,10),(51,6,10),(51,7,10),(52,0,10),
(52,1,10),(52,2,10),(52,3,10),(52,4,10),(52,5,10),(52,6,10),(52,7,10),(53,0,10),(53,1,10),(53,2,10),(53,3,10),(53,4,10),(53,5,10),(53,6,10),(53,7,10),(54,0,10),
(54,1,10),(54,2,10),(54,3,10),(54,4,10),(54,5,10),(54,6,10),(54,7,10),(55,0,10),(55,1,10),(55,2,10),(55,3,10),(55,4,10),(55,5,10),(55,6,10),(55,7,10),(56,0,10),
(56,1,10),(56,2,10),(56,3,10),(56,4,10),(56,5,10),(56,6,10),(56,7,10),(57,0,10),(57,1,10),(57,2,10),(57,3,10),(57,4,10),(57,5,10),(57,6,10),(57,7,10),(58,0,10),
(58,1,10),(58,2,10),(58,3,10),(58,4,10),(58,5,10),(58,6,10),(58,7,10),(59,0,10),(59,1,10),(59,2,10),(59,3,10),(59,4,10),(59,5,10),(59,6,10),(59,7,10),(60,0,10),
(60,1,10),(60,2,10),(60,3,10),(60,4,10),(60,5,10),(60,6,10),(60,7,10),(61,0,10),(61,1,10),(61,2,10),(61,3,10),(61,4,10),(61,5,10),(61,6,10),(61,7,10),(62,0,10),
(62,1,10),(62,2,10),(62,3,10),(62,4,10),(62,5,10),(62,6,10),(62,7,10),(63,0,10),(63,1,10),(63,2,10),(63,3,10),(63,4,10),(63,5,10),(63,6,10),(63,7,10),(64,0,10),
(64,1,10),(64,2,10),(64,3,10),(64,4,10),(64,5,10),(64,6,10),(64,7,10),(65,0,10),(65,1,10),(65,2,10),(65,3,10),(65,4,10),(65,5,10),(65,6,10),(65,7,10),(66,0,10),
(66,1,10),(66,2,10),(66,3,10),(66,4,10),(66,5,10),(66,6,10),(66,7,10),(67,0,10),(67,1,10),(67,2,10),(67,3,10),(67,4,10),(67,5,10),(67,6,10),(67,7,10),(68,0,10),
(68,1,10),(68,2,10),(68,3,10),(68,4,10),(68,5,10),(68,6,10),(68,7,10),(69,0,10),(69,1,10),(69,2,10),(69,3,10),(69,4,10),(69,5,10),(69,6,10),(69,7,10),(70,0,10),
(70,1,10),(70,2,10),(70,3,10),(70,4,10),(70,5,10),(70,6,10),(70,7,10),(71,0,10),(71,1,10),(71,2,10),(71,3,10),(71,4,10),(71,5,10),(71,6,10),(71,7,10),(72,0,10),
(72,1,10),(72,2,10),(72,3,10),(72,4,10),(72,5,10),(72,6,10),(72,7,10),(73,0,10),(73,1,10),(73,2,10),(73,3,10),(73,4,10),(73,5,10),(73,6,10),(73,7,10),(74,0,10),
(74,1,10),(74,2,10),(74,3,10),(74,4,10),(74,5,10),(74,6,10),(74,7,10),(75,0,10),(75,1,10),(75,2,10),(75,3,10),(75,4,10),(75,5,10),(75,6,10),(75,7,10),(76,0,10),
(76,1,10),(76,2,10),(76,3,10),(76,4,10),(76,5,10),(76,6,10),(76,7,10),(77,0,10),(77,1,10),(77,2,10),(77,3,10),(77,4,10),(77,5,10),(77,6,10),(77,7,10),(78,0,10),
(78,1,10),(78,2,10),(78,3,10),(78,4,10),(78,5,10),(78,6,10),(78,7,10),(79,0,10),(79,1,10),(79,2,10),(79,3,10),(79,4,10),(79,5,10),(79,6,10),(79,7,10),(80,0,10),
(80,1,10),(80,2,10),(80,3,10),(80,4,10),(80,5,10),(80,6,10),(80,7,10),(81,0,10),(81,1,10),(81,2,10),(81,3,10),(81,4,10),(81,5,10),(81,6,10),(81,7,10),(82,0,10),
(82,1,10),(82,2,10),(82,3,10),(82,4,10),(82,5,10),(82,6,10),(82,7,10),(83,0,10),(83,1,10),(83,2,10),(83,3,10),(83,4,10),(83,5,10),(83,6,10),(83,7,10),(84,0,10),
(84,1,10),(84,2,10),(84,3,10),(84,4,10),(84,5,10),(84,6,10),(84,7,10),(85,0,10),(85,1,10),(85,2,10),(85,3,10),(85,4,10),(85,5,10),(85,6,10),(85,7,10),(86,0,10),
(86,1,10),(86,2,10),(86,3,10),(86,4,10),(86,5,10),(86,6,10),(86,7,10),(87,0,10),(87,1,10),(87,2,10),(87,3,10),(87,4,10),(87,5,10),(87,6,10),(87,7,10),(88,0,10),
(88,1,10),(88,2,10),(88,3,10),(88,4,10),(88,5,10),(88,6,10),(88,7,10),(89,0,10),(89,1,10),(89,2,10),(89,3,10),(89,4,10),(89,5,10),(89,6,10),(89,7,10),(90,0,10),
(90,1,10),(90,2,10),(90,3,10),(90,4,10),(90,5,10),(90,6,10),(90,7,10),(91,0,10),(91,1,10),(91,2,10),(91,3,10),(91,4,10),(91,5,10),(91,6,10),(91,7,10),(92,0,10),
(92,1,10),(92,2,10),(92,3,10),(92,4,10),(92,5,10),(92,6,10),(92,7,10),(93,0,10),(93,1,10),(93,2,10),(93,3,10),(93,4,10),(93,5,10),(93,6,10),(93,7,10),(94,0,10),
(94,1,10),(94,2,10),(94,3,10),(94,4,10),(94,5,10),(94,6,10),(94,7,10),(95,0,10),(95,1,10),(95,2,10),(95,3,10),(95,4,10),(95,5,10),(95,6,10),(95,7,10),(96,0,10),
(96,1,10),(96,2,10),(96,3,10),(96,4,10),(96,5,10),(96,6,10),(96,7,10),(97,0,10),(97,1,10),(97,2,10),(97,3,10),(97,4,10),(97,5,10),(97,6,10),(97,7,10),(98,0,10),
(98,1,10),(98,2,10),(98,3,10),(98,4,10),(98,5,10),(98,6,10),(98,7,10),(99,0,10),(99,1,10),(99,2,10),(99,3,10),(99,4,10),(99,5,10),(99,6,10),(99,7,10),(100,0,10),
(100,1,10),(100,2,10),(100,3,10),(100,4,10),(100,5,10),(100,6,10),(100,7,10),(101,0,10),(101,1,10),(101,2,10),(101,3,10),(101,4,10),(101,5,10),(101,6,10),(101,7,10),(102,0,10),
(102,1,10),(102,2,10),(102,3,10),(102,4,10),(102,5,10),(102,6,10),(102,7,10),(103,0,10),(103,1,10),(103,2,10),(103,3,10),(103,4,10),(103,5,10),(103,6,10),(103,7,10),(104,0,10),
(104,1,10),(104,2,10),(104,3,10),(104,4,10),(104,5,10),(104,6,10),(104,7,10),(105,0,10),(105,1,10),(105,2,10),(105,3,10),(105,4,10),(105,5,10),(105,6,10),(105,7,10),(106,0,10),
(106,1,10),(106,2,10),(106,3,10),(106,4,10),(106,5,10),(106,6,10),(106,7,10),(107,0,10),(107,1,10),(107,2,10),(107,3,10),(107,4,10),(107,5,10),(107,6,10),(107,7,10),(108,0,10),
(108,1,10),(108,2,10),(108,3,10),(108,4,10),(108,5,10),(108,6,10),(108,7,10),(109,0,10),(109,1,10),(109,2,10),(109,3,10),(109,4,10),(109,5,10),(109,6,10),(109,7,10),(110,0,10),
(110,1,10),(110,2,10),(110,3,10),(110,4,10),(110,5,10),(110,6,10),(110,7,10),(111,0,10),(111,1,10),(111,2,10),(111,3,10),(111,4,10),(111,5,10),(111,6,10),(111,7,10),(112,0,10),
(112,1,10),(112,2,10),(112,3,10),(112,4,10),(112,5,10),(112,6,10),(112,7,10),(113,0,10),(113,1,10),(113,2,10),(113,3,10),(113,4,10),(113,5,10),(113,6,10),(113,7,10),(114,0,10),
(114,1,10),(114,2,10),(114,3,10),(114,4,10),(114,5,10),(114,6,10),(114,7,10),(115,0,10),(115,1,10),(115,2,10),(115,3,10),(115,4,10),(115,5,10),(115,6,10),(115,7,10),(116,0,10),
(116,1,10),(116,2,10),(116,3,10),(116,4,10),(116,5,10),(116,6,10),(116,7,10),(117,0,10),(117,1,10),(117,2,10),(117,3,10),(117,4,10),(117,5,10),(117,6,10),(117,7,10),(118,0,10),
(118,1,10),(118,2,10),(118,3,10),(118,4,10),(118,5,10),(118,6,10),(118,7,10),(119,0,10),(119,1,10),(119,2,10),(119,3,10),(119,4,10),(119,5,10),(119,6,10),(119,7,10),(120,0,10),
(120,1,10),(120,2,10),(120,3,10),(120,4,10),(120,5,10),(120,6,10),(120,7,10),(121,0,10),(121,1,10),(121,2,10),(121,3,10),(121,4,10),(121,5,10),(121,6,10),(121,7,10),(122,0,10),
(122,1,10),(122,2,10),(122,3,10),(122,4,10),(122,5,10),(122,6,10),(122,7,10),(123,0,10),(123,1,10),(123,2,10),(123,3,10),(123,4,10),(123,5,10),(123,6,10),(123,7,10),(124,0,10),
(124,1,10),(124,2,10),(124,3,10),(124,4,10),(124,5,10),(124,6,10),(124,7,10),(125,0,10),(125,1,10),(125,2,10),(125,3,10),(125,4,10),(125,5,10),(125,6,10),(125,7,10),(126,0,10),
(126,1,10),(126,2,10),(126,3,10),(126,4,10),(126,5,10),(126,6,10),(126,7,10),(127,0,10),(127,1,10),(127,2,10),(127,3,10),(127,4,10),(127,5,10),(127,6,10),(127,7,10),(128,0,10),
(128,1,10),(128,2,10),(128,3,10),(128,4,10),(128,5,10),(128,6,10),(128,7,10),(129,0,10),(129,1,10),(129,2,10),(129,3,10),(129,4,10),(129,5,10),(129,6,10),(129,7,10),(130,0,10),
(130,1,10),(130,2,10),(130,3,10),(130,4,10),(130,5,10),(130,6,10),(130,7,10),(131,0,10),(131,1,10),(131,2,10),(131,3,10),(131,4,10),(131,5,10),(131,6,10),(131,7,10),(132,0,10),
(132,1,10),(132,2,10),(132,3,10),(132,4,10),(132,5,10),(132,6,10),(132,7,10),(133,0,10),(133,1,10),(133,2,10),(133,3,10),(133,4,10),(133,5,10),(133,6,10),(133,7,10),(134,0,10),
(134,1,10),(134,2,10),(134,3,10),(134,4,10),(134,5,10),(134,6,10),(134,7,10),(135,0,10),(135,1,10),(135,2,10),(135,3,10),(135,4,10),(135,5,10),(135,6,10),(135,7,10),(136,0,10),
(136,1,10),(136,2,10),(136,3,10),(136,4,10),(136,5,10),(136,6,10),(136,7,10),(137,0,10),(137,1,10),(137,2,10),(137,3,10),(137,4,10),(137,5,10),(137,6,10),(137,7,10),(138,0,10),
(138,1,10),(138,2,10),(138,3,10),(138,4,10),(138,5,10),(138,6,10),(138,7,10),(139,0,10),(139,1,10),(139,2,10),(139,3,10),(139,4,10),(139,5,10),(139,6,10),(139,7,10),(140,0,10),
(140,1,10),(140,2,10),(140,3,10),(140,4,10),(140,5,10),(140,6,10),(140,7,10),(141,0,10),(141,1,10),(141,2,10),(141,3,10),(141,4,10),(141,5,10),(141,6,10),(141,7,10),(142,0,10),
(142,1,10),(142,2,10),(142,3,10),(142,4,10),(142,5,10),(142,6,10),(142,7,10),(143,0,10),(143,1,10),(143,2,10),(143,3,10),(143,4,10),(143,5,10),(143,6,10),(143,7,10)
]
def rMask_g0 : Nat := 0xffff7771609fffcffffbf269927ff5fbfffffbfbfffff8942fffffff7ffff900fffdfdeffff0100ff6ffffffffffff77fffffffffefffefffffffffffefffffefeffffffffffffffffffffffffffffffffffffffffffff80affffffffc0e000fffffffffe1800fff77fffff9f680efff7fffffdf780fffffffffffef8087fffbffffff78007ffbfffffff7f88f69ebfeffff7f8ff4ffdf7fffd74eff6fffefffff77efc0cade77ee407ef360dadfbfe5911ff60dadfb865937f360daddb86597ffb6effa7fe7c00ba5fcfe3fffff8a49d73fffd7ffefffffffffffdf7ffffffffffffefffffffffffffffedbbfbff99ffff
def sMask_g0 : Nat := 0xd76bb5a00000000000000000035a000b95a000000000000000000000006bb7a0000000000000000000000000000000000000000000000000000bb7a0000000000000000000000000000000000000000000000000000bb6a000000000000000000000000b95a000000000000000000000d76bb7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035a0000000d76b95a000000000000000000000000000000000000000000d76bb5a000000000000000000000000191a000000000000000000000d76bb5a00000000000000000000000000000000000000000000000000000000d76a91a00000000000000000191a000000000000000000000d76bb5a000000000000000000000000a912000000000000000000000000000ad76a91a00000000000000000191a00000000000000000000000000000000000000035a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0000000000005a000000000000000000000000000000000000000000192291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d76bb5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d76bb5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d76bb5a000000000000000000000000000000000000000000000005a000bb2a00000000000000000000000000000000000000000000000000001b7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb7b000000000000000000000000000000000000000001d76bb5a00000000000000d76f91a0000000000000000000000000000d76bb5a0000000000000000000000000000000000000000000000000d76bb7a00000000000000d76b91a0000000000000000000000000000d76bb5a0000000000000000000000000000000195a00000000000000d76bb5a00000000000000d76b91a0000000000a95a00000000000000d76bb5a000005a000000000000000000000000a95a000000000000000000000000bb5a0000000000ab5a0000000000b912000000000000000000000d76bb5a0000000000bb5a0000000000bb1a000000000000000000000000a9120000000000a91a00000000000000000000000000000000000000a9120000000006fb7a00000000001b1a000000000000000000000000a912000000000000000000000000bb1a000000000000000000000d76fbfa0000000000bb5a0000000000bb5a000000000000000000000000005a000bb5a0000000000a9120000000000000000000000000000176bb2a0000000d77bb1ab76b96a0000000000000000000000000000176bb2a0000000d76b95a0000000000000000000000000000000000000000000000000d76bb1ab76b96a0000000000000000000000000000176bb2a0000000d76b95a000000000000000000000000000000000000000052000a95ad76bb5ab76b96a00000000000000000000000000000000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192291200000000000000000000000000000000000000035a0000000000005a0000000b72491200002d20000000000035a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a892000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a89200000000000000000000000000000000000000000000000000000000000007a0000000000006a0000000000006200000000000000000035a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000530000000032491300000000000001000000000000010000312000000000000520000000000000000000000000000000000000000000000000000000000000000000000000189200000000000000000bb6a0000000000bb6a0000000000000000000000000000000000000000000000000000000000000000000000000199200000000000000000000000000000000000000000000000000000000000000000000000000000000005a00000000000000000000000000520000000000000000000520000000006fb7a00000000000000000b912000000000000000000000000ab7a000000000000000000000000191200000000000000000000000000000000000000000000000000000000000000000000000000000000ab7a000000000000000000000000191200000000000000000000000000000000000000000000000000000000000000000000000000000000005a0000000000000a0000000000191a00000000000000000000000000000001b120000000000000000000000000000000000000000000000000000000000000000000000000189200000000000000000000000000000001912000000000000000000000000000000000000000000000000000000000000000000000000018920000000000000000000000000000006fb5a000000000000000000000000000000000000000000000007a00000000000052000000000018d20000000000000000000520000000d76bb5a000a912176bb2a000a91200000000000000000000000000000000000032a91200000000001912000000000000000000000000a912b76b96a032bb1a176bb2a000000000000000000000000000000000000000000000bb1a000000000019120000000000000000000000000000b76b96a0000000176bb2a0000000000000000000000000000000ab5a0000000000bb1a00000000001b3a000000000000000001b1a0000000d76bbda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019120000000d76bbda00000000000000000000000000000000000000bb7a0000000000000000000000000000000000000000000000000006fb7a0000000d76fbda000000000000000000000000000000000000000000000007a000bb5a000006a00000000000062f8a3b120000000000005ad76bb7ab76b96a000000000000000000000000000000000000000000d76b95ad76a95a000000000000000000000000000000000000000000d76bb5a0000000000000000000000000000000000000000000000000d76b95ad76a95a000000000000000000000000000000000000000000d76bb5a0000000000000000000000000000000000000000000000000d76bb7bd76a95a000006b00000000000073176b8d21de5dd30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520000000000005a0000000000000000015241b53de4000000000000000000000000000000000000322912000000000000000000000000b912000000000019120000000000000000000000000000000000000000000000000000a9120000000032a91200000000000000000000000019120000000000b9120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb5a0000000006fb5a0000000000000a00000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000520000000000005200000000325bb6000000000000000000000000b912000000000000000000000000000000000000000000000000000019120000000000000000000000000000000000000000000000000032f9520000000000000000000000000000000000000000000000000000b9120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb5a0000000000195a0000000000000a1514ab61df7df70000000000a9120000052d76bbda0000000000000000000000000000d76ab1a000a9120000000d76bb5a0000000000000000000000000000000000000000000000000d76bb5a0000000000000000000000000000d76a91a000a9120000000d76bb5a00000000000000000000000000000000000000a9120000000d76bb5a0000000000000000000000000000d76ab1a00000520000000d76bb5a000000000000520001da41ff7de50000000000a9120000052d76bb5a0000000032a91202948a400000640000000000b95a000000000000000000000000000000000000000001000000000000000000000d76bb5a00000000000000000000000000000000000000b95a0000000000bb1a0000000032291200548a41ff7df70000000000a9120000000d76bb5a0000000000000017368a41ff7de50000000000bb5b0000000000b95b0000000000000b007dfff
private def chunks_g0_0 : List Nat := [
0x1c91d325f4ab17e1f54ad2762a464832c4b30daf581395fe36035d4d4f570002242b433e4fa4ff4d813913900033a33b33c51ff5800066515c1601caf55f570001e430c62c661f560004ab4b01f46650001e030930e66166200064864965c64a65d64b65e5ea65f661665662664661000b314ad3114974a4179f5500028e28f4aeb310005bf627b300006fb7027d370371670471771871bf518a63a53a7f5309654e0988a6000071072079b313b0b303ff0904560d10d23d55c90b18a6000f4f6fb7027d370371670471771871bf51073075f53b31b30072457f5461d0793ff8a68a542e0aa0ad3d38a50000cd0d43d2f54000f5070270371670471771871bf51f5454c072074f53f50000073075f53072b31f5261cb3007961d0cd0d43d2f540003a23a33a4098f530004040720773a4f5200062470571c5bff51000f4f54c54d08209e54e06f3a7f5000006d06e54ef4f000084f4e3b03b1082f4e00006d06e08a41bf4e000f4c382036037383f4d000038039383f4c000030031032382f4b,
0xb2f573d347f0bf7c29aa9d79ef44b7c59ad9da9f2b88b8eb89b8ff5b14f1501bd1c124862b662f5d15c25f2602edb8ab316651e4204648b8b4ae1f42974b23106611794fa2b44f91a85f77c2000f5df5e1ca2e7b314ac30b62c497f5d0006651e4210648f5e4ad2a4f601f47c87c7f6133a33e4ccf5e0005f85f92bcf61000f5f2242b44f84fa1a4f600005f75f81a4f5f00017e320b90b914aa0daf5c33a33e4cdf5e00003003304c06806b1c91d3267f5d4ad2762982a43f264849b30b4ac0da1395f834f2bd4ff2d24eaf5d00017e320b904ab1e44aa0dab91f5c2b433a4d1f5d0004e25f7349f5c0006806c99ae9db9f35e2f5b0000c744b0b03d1ac0adaac1adbf576806c9ac2adc68269668469769869969a69b69c1572d8f5bf5a15c25f2606652045e522848f1f45e2f5700017e28ef5bb311ca5e42275e2f5b0001c91d3f59f5b00048d5e31821941a41ad4f7f5a00017e48c4ab123f5900062a68569c66169c00000200503804e06e08d14f1501bd1c124862b662616617f56f57,
0x1174b30da7c24b23105f411b00011b4ab1601caf550f04b330b32c4ad62c28f9d733a33e5f43605ef11b00017e4ad11b3114b3f580da7c25fe33e5f411b00035d3604d47c200004f38c051f508a504a61654d8a67db7dd7df6243feb86b8cb87b8d626b300a00a90ab139f533a709654e070139000080082abead9ae3f4e3b05c908f0906283fa7c25a59efac0adaae4ac1adbae51396806c9ac2adcae668269668469769869969a69b69c1572d8b8815c260b8b2045e52282364e11390004ab9d71f5b8b000204210492b8a00017e18748bb89000f5ab8817e1874f71ad1b84c4b880001a41a84c4b8800014f1501bd1c124862bf561391390003d13d20ce9ef00066213915c2604ab17e1821f59d721633a33e4cc1a41a82285ed1734f91390001391c91ca4b01f42019ef4ad2762986489d722433a33e4cd1a44f813900011d28f9d733a33e4b20da4b310862c5ed5f42369ef0005fa5fe2369d70004ab66517e1d31f54ad2762a411b6484b3f580da1395fe5f81a44ce14413900008d617,
0x3fe6160bf0c0caacac44bf5e0006243f13f2626b30083705f53703f4ef4e0000d10d242b45b0a9f5d0003b054c04b07a54d54e07df5a0003fd5c604a70a70442b0b242c708000072074f537060007067087040006fa7c07d29a69d39eb9a89d59ed70413913900005805c38bf550007047df7db6fb7027d3f55625f5a616073614f530724570aa0c4627436704000f57f5a614627f5307242a4570c4f5a0000730748a654c04b54df5a0000a9b875746140740b04570a83d1f57000f503fe6168a63b13b308ff55000073075401f500000a90ab439b8700004906238c7dd0007db7dd7db0006243f2626b30705703f4f6160a961408d3f90703a7abead9ae3b86704000702703704703000f4f6160a00a90ab57461408308d08e3f96170700bf3b040304b0900d138c0514396280b03d1ac0adaae4ac1adbae547f11b6806c9ac2adcae668269668469769869969a69b69c1572d8b8815c260b8b2045e52282364e1b8600014f1501bd1c124862b662f5611b15c25f2604ab4b01f5b8b33a33e,
0x47f3d1573b86ac0adaae4ac1adbae511b6806c9ac2adcae668269668469769869969a69b69c1572d72d8b8815c260b8b2045e52284b11f65e211b00063e13938e04904b38bf657ec7df7067db70254c61c073075f53abeabf404625f540780794600ca459641640f6657c0ad6274361390000d10d23d54370b1f660006243f16267eeb307057037db7e17e37e67e87eaf5308554b06f0703a87ec0007ea7ec7ea00004d04ff6570654c61cf5e073f506146250c462742af650006243f2626b30f5e61c08e093545f650000aa0ad575f5e0006243f2626b30705703f4f54b54c093f5a0000380397ddf55139f4e7df7067db702ca3cae703c9bc9af5ef5a073075f53abeabff64078079f60f5df6304a61cf544601390003d43d60c50ce0cf44bf64000f60456f5df62000f5eca0f62ca2f53071c963ff404c9804acaa084cac3b03b2089618092f633d44360b0f5e000f5d42c45c0a9f630000730833fef620003fd70804bf5e073075f53c96c98f6057e0c245ff54f5e0000bb0c045bf60000,
0x4290abf68000f63048049f69f53071abeabff6a708f6b3d43d60ce618f6c089f630003b05ac0870d3618f6c000f5d42c0a90ab45bf6b000f603d43d60ba0bd0be45f0ad42df6a0000733b0f67f6870808661d0876180b40d45ac45f4290abf69000f68abfabe3a70986180bd0bf0c13e0f68000f663d65ac0ad0c90d342df680000bb0bf3d2f66000f66f53071c963ff404c9804af64f607080843b2092f63f630000733b0f673ff083708f66f660000710763a7f6700008f3a7c96c98f640bb0bf3d2f66000624f4e0480490623f13f20843f73f809208b3faf4e00004e0536fa7d211b7df7067db7026fb7d3457b8b6258a60736140aa0c462742a11b0003b062407a8a654e07d3b34130768a6000f503b08a63ff0710763a7b8b00008f0903b34560b78a6f648a60006243f2626b30705703f4f7ec11b11b00005805c38db86000401544f530700803b37ec00008308d08e3b03f96170700903a7abead9ae311b5ac0ad5ab11b0000020050060210280380a00a90ab0d1b8762844c0bf0b0,
0x456abbb2d0d24588a6000f50b8b04dabab2cf6738dabbb2d16404b0cd4585854300cfb88000624626b30705f5e703f4f7ec0f83f204d1640a95ac0973b306f0703f90f80005735745750ce16400008d08e3b03f95ac6170700a00a9b873a7574575628abead90b09ef573ac0adaac1adb0f86806c9ac2adc68269668469769869969a69b69c1572d7b8815c164260b89f4e1f61f54b10f800048b5e21941a41a84f9f4e00014f1501bd1be24862b662f4e15c25f2600f81f51f64b10f8000f6e30b30c4ab4b10f80fa2984aa4af3101094a20f800049662cf6e000f6ef4e1caf6d30b4ac28f4b1f4e00062c4976611e128f4b1f6d000f4e4abf6d2fdf4e00017e1f64acf6e0004aa32bf58f6c5f72295fbf6d00033e4cc4cd1a4f6c0005fb5fd35bf6b00030c3324ad62c17e496f4e000b8611bf4e7df7067db702703c9bc9af63f68f53abe071abf078079f6af693d43d6f6404961df5445f0cf11b000f5d45c0a90cb42bf690000733b0f6707a54e618f6807d08d41304961d0b40d45ac45f,
0x7ec08d08e55013900063503803913913900038e04904b38bf65635000f4f6161393fe04cb8b38913900013908e0930943af1390003b054c04a08f0903af61b08d0d16171390006357da7fe8438475b711b000732f4bf4d033abdad8ae2b2f62313903603711b0f8f63624706b887df7db702bb0cae625f70627429f72f71f687337344580c2f6f0f8000f68f53f6aabeabff68000badcaabafcac42af720000bff6007361807a3b0f71000b8945f0a80aa0ad3d3f7000063e7328a67df706b887db702703c9bc9af63b8b640733641734458b89f4ef57f6f0b6f630003e03e20cff6f0003d43d60cff570000c00d242cf4e00004a05938db8b0000a70ab0ac3d6b89000075f67b880003f16267eeb30705703f4f7db7e17e37e67e87ea3a706f0703f98a600004e0536fa7d20f87df7067db702abcb2e6fb7d3457f5eb888a6b89073f53544abeabf07af6404d5430f80003b007a07b4566180b70d33d6b89000625f578a607354461462707a0c442954342a04d8a60003b08a6f6707babab2c,
0x389f730007d23ff7d3048f4ef57f6f0b68a500045845f0c40c90ca3de7d3000caaf72cac42d42e0b47d200004904b4046fb0006fa7d26fb7d34578a503704e05340404a3896fa0007dd40404b38e03803905c3ff8a58a50008a5f736168a50000497dd38e7dd000caaf72cac42d0d30d40b03e50b70d13d5f730000280f80f80007db7df6247e16267e37e6b30b897e8635139028f5e03603704e053f4f38904a7ecf6a54e0703b3f73097139000404f68f7300006f0963b3f6a00054e0703a73b3080f680000a9b875735740b0f650007fe05005438cf5e0007fe03838e04904b04f38905bf5e3f243cf650a961606e6180b00b43e07fe00057457561408d08e0b49ef0ae40340406e09c3a80805b6f65000f4f6160a97fe3f204c38904a4036140973b306f0703f97fe0007fe0933a73b30827fe00040304a04b7fe06f08d0923af7fe00054e6170700d13a758358761b0b307f0d44727fe0000f81391390003f17ee7eaf530853a706f0703a863500013903603704e053389f4f04ab8b3f2,
0xf79f6c0004cd4d0341f79000f76f7906e09c3faf760003a554b07007f552f7900047261a04805105338904c3f2f79038f766150b054806e5b15b1000f4f5486160900a93dc61b0b00b2579f790005b561cf7704a04b09909a3fa06e3fb0803a7f780003b03b206df7700008f0903fa54b06ef760000a80aa0ad3d3f63000139635702abcbb0cae70371671771871bf51706b88f706fa625627429f74f7261a0494587d30283b507d0b961d3dc0c16fa0006fb6fa028f75f6303703938e6fa00003603838ef750007ef7db7df7f17f37e17f47e36357e67e8635000f7313903705005438c13900004905105338cf7300038838f03603804f38e1390000211390f8702aababcb22bb0cae70371671771871bf51706b88f706fa625627f727d3f74429f7303703905438e0f80000c00c2f6ff74000aa8b1e7d3aaab204578a542a04cf7338904805b41c07c07d4560b5459f54f730000c40c90ca3de8a50006fa6fb8a503703938e6fa0008a5abaf73404abb0487d3f4ef57f6f0b68a500004a057,
0xabe11c6806c9cb5cb2cafcac44a6826960a93d1adaae4adbae5ac0ac1684697adcae6698699ac269a69b69c1582d82d79aa15c25ff59665332b311f45e42bc2c24e936051911c00048c5e21971a41a94fab310009aa1c9b3118828e5e81ae4e25e42c29aa0004acf61294b31000f595e31a41ae4c39aa00014f1501bd1bf24662bf7d3d444a4500c7b8e47eb8f9aa6629ad11c15c25f2602ee66530cf6e1f41f54ae11c00011cb901c91ca9afb314ac2742946489b14ae206f612234f711c00017e1f41f54ac11c274648b912bc2bd4fb11c0004f95f82b1b910004aaf6e17317a20020b30c4ab6480ddb90f5f2234f72274fdb9000028fb90b91f7919c4f82284feb900000a90bf3d147e662f7c15c16525f260f7b1f46956946914ae1194af0dd66530c62c68e66168168c689683687f7d000f7a17e28ef6c1c9b310f24af31132c332f58f792bc5f933e5f2f7c0006806c9cb3cb5cb65e3cb7cb8cb50004aaf6e17a3104a2f7b0004ac30b49762cf7a000f6e30b30c4ab300f58f6c5f71a4,
0x5b561cf7704a09909a54b06d06e41d0803a85b100058211c5b1028b8c3f204c38804838911c00008e0930943afb8c0005b1b8c048049051b8d3f204cf551640a961606e09c3fa5b100008e0943fbf53082b8d00038858604a04b04c3f208e094f530823fbb8c00061a0515b10a961606d06e3b45b10005a608e3f204cf551645b1000f780285b111c11c00003605338f58200011c04804905138904c3f2f76038f4f54809909a3fb0803a711c00038838f58203804c04f3f2b8ccaab8df7604a40343c06d06e08a09c6280a30b00b43a83aeabead9ae311c6154870b2b8f0a93d1ac0adaae4ac1adbae5b8e11c00044a4520c7b8f0000a93deb8e6806c9ac2adcae668269668469769869969a69b69c1582d72d89aa15c25ff59665332b311f45e42bc2c24e9360519b8e00014f1501bd1bf24662b662b8e15c16525ff7b1f41f56956946914ae0f766530c62c68e66168168c689683687b8e000f7a17e28ef6c1c91ca4ae11f4b03004af31132cf58f792bc5f933e5f2b8e00008fabd619,
0x7b3b407d460f6c0006fbf55f5ff61caf4330b8f54f6100011c458badbaf42e0b8f54f61000b90b91cafb9000045ff59caf43342c0c2f5f000aa8b1eaaab20457f5900004804a404f550000b50d2f57caf0004324330d4b9100061a04811c458bad7d2bafb900000c40ca3dc4330d411c0007db6357df9a66249a8626b30b89f6311c037039050054b31b8e06e0a15b104804a09c38b02843cb8c3f204c5760a95789aa0a100066554b06d06e3b4b3100006f0703b4665000b8e06d06e09c3fb0803a85b10005b10280a104838a04c3f266506d06e3a83b409c3fb0800a100054854b08f66500061ab8e06d06e08a09c3a83aeabead9ae30803f80996190a13fb04a43c6289aa5780a957604c3f26650a10000b00b15b29aa0000a93dc9ef0b0ac0adaae4ac1adbae5b906806c9ac2adcae668269668469769869969a69b69c1582d72d89aa15c25ff59665332b311f45e42bc2c24e936051966500014f1501bd1c024662b662f7d0dcf7c15c25f66530c3324aff6e1f4b9000054854b099b8e,
0xabead9ae30c30c744c3e258505c3f2f653d30bfac0adaae4ac1adbae547fb900906806c9f77ac2adcae668269668469769869969a69b69c1572d7158f7c1cab8af7ef7f1f65172292284e7b900004b151f1f5229517f7f0002362414c8f7e000f7c1d5f7e1f65e22282294e7f7c0004b10f81f5f7e000f7c1f648c4ab210f7c0004b30f8182210494f7c00014f1501bd1be1c162b6628a44b36fa1ca1e4204210648f7db90182f7c4d74e133eb900002362414fef7d0001a82295005fb224f7c0003da57204df65b2b00038638c38e058b2a0006806c9b26b28b295e2b2ab2bb280000f82244f84fe228b900001e130b62c6618a40004b14b32046fa0005f75fb2290f800001901a8a40f86fa0a1702aabb22bb0cae70371671771871bf51b88706f70f61625627f72f6cf76caff78b9004804a5550288a545907d07e3b40a1000433b9003704904b054f4e55502861661b073078f53b900000b6f54f78000b9004938838f05fb9000045861a04804911cf7600045ff59429caf0be0c245d07a,
0x5fe33c3605fd32c7c20da4b37ec000021f730a320b04b04f05443c7fef687ec08e0973ab0a300006e09cf4f54408e3fa3f205bf680000a9f6504d61408e3f2b9000040108e0973f204d3abf6506e5dd0b00b43e07fe000f75b2af7c03704e401f4f08e0973ab20b000b90f7c04b04f05443c61c6280a3036f4f7ecf68f6a0a30004037fe06d06e08a09cf4f0386180a30b00b43a83fa080abead9ae33e00a9f650bf5753d15aa47eac0adaae4ac1adbae520b6806c9ac2adcae668269668469769869969a69b69c1571582d72d820c29d5e61b82cb2c74941965e71d64e70a30004b35fb32f33235a35b52020c00014f1501bd1bf24662b66220b173174274f8033a33e5ea20b000648f8117930b30cf802232252b133a33e4b30dd7c220b4b431120c1605f520b0004aa4cc1f51f92284ff20c00020b20c52c20b00062c661f810005fb35a35b5fc32f4b34ea0ddf80000f75b2a03704ef4ff687ecf6af7c0004044726fb628f75b2a03704e401f4ff6a4890a20b20b361d3f9070086b2b3a7,
0x662f85f6b2162b333a33e7fe17317a30c4b32eef7a28ff792bd4fef6b00027430bf81f850005fbf6b1e331133b35b4ea14b66117a4a81714d5f6b00061a665048b8d3ac06e09e3a70813fbf8400004904f05438846c000183b8e0a93dc5b15ca04a0bf46c08808a08c3fb07f3a5183000f8358261606e09c3fa048b8e388b8e00003703905057857c0c50ce3dbf8300004c04e38757103905057857c0c5b8e0000a93dc0b00bfb8e04805105361509909a3fb0805b10393a706e3fa5b100057604c04e387571039050615088099619b8e06d0c747eb8e0004725b561a665f55051053628b31038039f4f3a7403616abead9ae30a00a93dc5485a605c0b03f25790b20bf3d108308d0905733b43fbac0adaae4ac1adbae547ff826806c9ac2adcae668269668469769869969a69b69c1582d72d820c32c32b1835fe36035d52018300020f2105e81bb2332414941cc48c1834e62675e918300014f1501bd1c124862b662f567ec33a33e7fe30b4b30da7c25f43103114b4f820005ea62c7fe000,
0x63513900007807b07c3a6b8d0004390c43da42a45804d0cb6350d35b408f3b10735436350003d743105b0b74326350000b8f5426900007907d07e3a818300045ff59429f741390006fbf55f5f139183021f61bb1bb261a3db0d44330b73cf0bf0d111c3d50b042911c000051aa82690bf430aaa0b011c11c0003cff830b7b91269000caff7843318300011cf763db0d30d443346b0d10915af11c000f75b2a037b910b70caf543cf3d00d342e0d1f6658505c40442bf731390007db6357df624626b30b89f630a313946c183f84b8e0a00a93dc269048051b8d3f204c6140973fb3f809a0a300057604c04e3873f257103905008e093b8db8c04af5308043c586abead9ae30b06283d15a53f84020c7580ac0adaae4ac1adbae5f6b6806c9ac2adcae668269664968469769864a69969a69b69c2d71582d8f86f7a30b32c29d64bf8729328f4942694922690005062bd2c14c826026948df8700035b3604e9f860004b35fb32133235b4ac2605192bd2c14c8f7a00014f1501bd1bf1c024662b,
0x8611bd1be1c1708139000708216222224c86bb2bb11e0c87708000f531e01ef1f16487087080006806c984d86187c5e2861000bb11e420f21064870884d86187c6352414e1f5300014f70823324133d3687062792974e62675f17080001e47febb20004b31ff31a4ab4b015dbb100020f2105007fe0005006351a824085084e4e17080002332414e94fc23b7060004f85001a863500062c7fe62e62f62e0004b35fb1e420f21021723223b4fc50024128e4ac25f4e621700058561d06208657b7080ba1390007dbf777df62411c09909a13961c0a80ad61903855059b06d0803b311c00004a04bb2a0373fb0803a73fa06e1390006fbf75b2a037f4f8a6f735c904e401f6a6173f90700870b20b311c5ac0aa44c0b03e011c0000a944c0b00bf57b04d3f25720900c747f11c0000a3702aabb2270371671771871bf51706b88f7011c183b8d625627139021f6c269460caf61a0b70ca42af763cf0d1f664295af05104c08d3ad07a5430a300013926946061d049caf0b70ca3daf6642904f054,
0x224b1c3281e01e4c82216000b1dc8220421087c4fe34e3573286fa1ff28a4f82b84f32f44ae3280002ec2f54d032800087a218236241c83c821e01f1309316f7d31f328c8428a4f82b84e72ec2f549a2180004a74be10d27f30249a49e49f0f9c840001e487cc830004b31ff28a4ab4b015dc82000204210f7d87c0004e92322b84e14e615d87a00057db2a04b70e00070a70c70e70c0003cf3d60c58790006247057037db87b7e17e37e67e83a687987a036037f4f3ab3b30933a600008209e5c63a887b000b2a86104d04f0503f2093400038f4f3a73b308287a00008e0973f204d3ab861036037f4f87900038b38c04b8610003f17ee7ea5c63a63a80873a600006d06f3a75c60000830850863ab13900011c702703705b8870445f0a80aa0ad45b3d60733b07083b51391833ab3b308f11c00070a6fbf555c9f75b2a5c6037f7313913900008d0963ab7080003d045808408f0bf46b5c60000ca1390d461808709844d3a73b33fd5c65c884885e879c8284a85f87ac83c84c8584c86087b,
0x6806c9b1bb3b7061da3093452332415f917f4c61a85172f80007064b05fe17f2012402414c61a54f870600020f2104905e617f2404e62336357060002f81c11d91da6806c9b1bb3b30934523324151c17f1ff2015fb23b4c615d48c2f80004ca5e81a82012404c315d51718249034500020f2104943090002f86806c9b1bb3b3283454b320929b5fe2415e61573092515002935fc2be4f92f800020f2107fe2332415e616070617f4e61d348c34500014f1502f81e01e11e44b32f800064830922222433a343345b1cb1d7fe4b31ff2095002934b02f44d62f84f92bd4d32f800032870b1ef1f13093143165002332412c14f928f4e62f44a02f849d30900070b4b35fe20924127a29b5002934f92bd2be5fc26149751e27e70b00020f2107fe2332412c170617f1ff30a4f911f4e615d1d34b12f84a817c49970b00023b2404e932800043c21604b21600070b70d21800055461d0af0bc0ccb8643c4535425dbcaa4370c6456089cac414cb008454acb2cb514f1501bd1be1c121821633a345,
0x42942c0b3f6fb8b0cb45c3ff0942f8000f75b2a037b91048b8b3ff09445c0c40cd42e3a6000caf70d07434504970b40104f05f42942c0b3f6fb8b0cb3ff45c094345000f75b2a0373a6048f7342934534500040104e42942b3453a6b8b3ff0940b245c3a60006fbf55f5f70d0002f870607407745b0c40cd3daf600cb70bf75b2a03761d09e42e6180d3b866192f800004940104f05f42b70b0006fbf55f75b2a037b910b70ca3d00d30d442eb8658570600045f07445b2f80497ddf730360373a6429f600bc3df61d09e6180bd2f80004015c92f80360373a604b4540c30cb0cc3da2f800034504ab8b5810b30c342e3a60003454314320b23450000b00b43e14330b2345000b2a70e04b05f0cb5812f80007db7df624626b30216000b8911c3a67dfb887db0720740777027037043a745b0a90aa21611c0003df70e03603787970faefb18b37af0b19b3970caf1b1ab3a183b8d2183b621604804955461d0bc0cc3e4b8658161706254254a07a4150844562f81bdaf22160002f81be1d21d7,
0x5713f809961944f0a93dc0c747e0bf58000004a7dd38a3e3b180565718a60ce0c65847dd00054b55309cb1800006f0994878a600038738805687a00038f5800370397dd43c40306d06e08a09c3f10503f70999aa6190c757104c5760a944f58000004a38a0575710c70c85847dd00047261af557dd70e036038b3170e000037039b317dd000389f4f8a605105304c3f26160a95a608d4890b23f761b09070e000f753a6f4f8a640358270600003703938e3a60004046fbf55f75391039f4f8a64030532f800004a04bf7539103905c3868a658211c0000a300e01c11c216702aabb22703aea71671771871bf51b882f8183b8d6256273a670670e07407745b0c40cd4600b75b40d33d00a300070d07345b0c40cd42a45846061d04b0b73da3d00d3f604295b404d08f54970e0003ab3b03b308f70d00045f074077345706000f74caf429ae9456ae7ae83a600045b34504904b43c34500055461df750bc0cc3e1429b8642aaa8aaa0c64563450002f8f74caf3457060743a604940170b04f05f,
0x3cf3ac0c708742f0623fcb1a0003af55361b0620730d04710b242f87b00040470603603838a6160730573ad3ff57c0cf45d09809055370600038f54f03703938a61605709b3ff09155370600045f61a7d30480498a52694330b73cf0d15af08d0910923af2f8000b8958000e01c11c2f87dfb887db61a7020480493a607445b0aa3e40c30cc5a261d09409e55211c0006247057037da87b5c6081f4d7db7e13b67e309309d7e606f3f26657e80997eab1904d3f83f705b0543fa2f800011c7dfb883b55b57db0aa70245b07370811c00062470570311c7db5c67e17e32f87060497e67e807f3900367ea54cb1906e05438705b3fa11c000f635767dfb887db702f700720740773a45800006247057037db5c67e17e37e67e87eab1946c580b8c3f287b08104c04d3fb04804a3885760370a943c61606e44f9aa57600070e580b180485800003f17eeb190005c63a806e0703a75c600007f0803fbb180000900923f77dd00058003603887a7dd43c40306d06e08a09c3f10503a80809aa3fb05b,
0x54f0386190cf45a45e7060b6599c8600061df750b661759b0cc0cf45ac86000c85f753a6c8404838fc8400004904bf5005f390c85000391f753a638f062c84b1b4300c242f4290b3c8400005338604c05c58157d7060d25875c70b3c8400045b61a0480497063e33e40cd0d359b4330b7b390000c30cb0cc3da7060002f800e01c3b5706b39c82c8307c61b04804a5552f80006fbf553a6b91c830000cab1cc8200061cf5904a04bf753a6f4eb1b39145d5ac38f0624300c24570870883b555209bb3900045f61a0480493a6391062b910b70ca3db4580910920d30d461d07d5523cf4300b10bf08b46b7060002f887b7068a5269b1cb1d62518307a62742a46045e0be07c42946c43304805b54f2f80006fbf55433b1d0000b50d23cfb1c000f5970607a62545d6270be4297060003ac3ad3b408d87b000f55f4eb1b45d706b1a87b0360386160733ad3fc0877060000be0d042cb1b00008f0983acb1a00087bb1a07309b3993a4005c96c983cf3d66170c787b0003a75ab0cfc9645dc98090,
0xf8620c32b32c52035a35d4e9b1700004a04b3fb87800004d85203605b3fb04b38b85200038db8b04b3fb852000038b8685100084d84f8505e285185284f00014f1501bd1c124724862b662f567d16486f9f584b32e74ab1f41f871822722b4fc2e70002752764b47d100005705c54554500006f07008f3f248905705c0b20b34550c74810b03df0a957371b0004cc4ce34071800030b32b4b4f811036f90002163f205c40206d0853a92f800008308d3a921600011c06f07008f3a93f248904c04d05c0b20b34010855ac0a94550c75730b048111c00011c40104c04e3f20843a959f06d5ac0a94025a50390bf44b0ba3e10c711c0000a30830853f25ac04c04d05c402037f6511c0003a959f06d08d3f25ac05705c0a90bf40203744c0a30006346f97be7d17fd84685d87811bf4bf4d621abdad8ae2aedb17b2fb366230a10a301301e11c216702aabb22703c9b716c9a71771871bf51b882f80720740773a73a400e01cb39c86c85f753a6c84c8238f048b910a10001833b607b07cc86049,
0x35a35b50af5300014f1501bd1c124862bf56c871e01f1284648f8117930b64964a14cf510fdc8533c64c5f464e65014c00010e3103114bf0fd1704c10fd0004a710e3103114be1704bff510000da4a710e17b311f7d4be17060535b60a1b950114c14c0007ec2b2c8630b32b32c62c62e19b33c5f419f34034152a19512852cc870004b32f9c84c8519b33b33c51319f3403414f41700fd4f6c860007c2b3bb86513c850003103114b4c840003403414d4b86000ac0b37b51f82ac1b38b52b3ab53b17b54000b3903603838b57d6190510a00a940243c06e6289efac0b37b51b38b52482ac10ceb3ab533e1b1714f1501bd1bf24662b662f85f8033a33e62e30c4b3300b3b5f33113104b4b3900035a35b4d4b3b00038d58105005140143cf4f04e6280a257d0a95a54020c744b9efac0b37b51b38b52ac1b3ab53b1714f1501bd1c1f823f962b662247f56b2f30b62e33c33a5feb390004b3f580db7ec33e7c25f43103114b4b2f000680ac2b3bb5468269668469769869969a69b69c2d72d8,
0x3414f40fc1704f26dc000648f8117930c64964af51310311c846dc4bf6dc0000fc1706dc6dc000c8533b33c64c64e513650f5100010e17b4bc6dc0002462d762a68062b682684685f816db0006d814f1576806c968264968464a6d915915bf6b5e618c1954936da0006d930b32b32c64bf536dd4dd34034150a6d9000f58f61f6a64bf536dd4dd34034150a6d900062a62bf85f61f6a6d8680f816856826846d80001bd1bf6d762cf8162e19b1e033b33c49e20c2245f319f3404f31700fe4f56d800017930c4a74b310710ef514be1700fe4c06d70003f70500513f9401f4f04e5ac44b40214c6806c96826966d66496846976d76986d864a6996d969a6da69b6db69c1572d82d76dc15915bf6b5e618c1954936d60001b21b94c9f6b000f6b30b32b32c64b64d6dc64f6dc00011518c493f6c000f58f61f6a64b64d6dc64ff6b00031032f4a7f6a0003113324a7f61000f536dd6dc6dc00030c6864a768868af580004dd6dc6506dc00035d36050a6dd00017b6dd6dc4dd23635d5086dc000,
0x4a74b3f6117b17d2854be170f905002b3f8660af910001b21b94fff900003aa48a0850c7f8a4800a93ddf8d2d82fd62a30062bf8e680f81685682684f8f0001c14021be8a46dcf8e000f8c14f1572d76806c968264968464a6d915915bf6b5e618c195493f8d00062a62bf8c680f81682685684f8c0001bd247f8b0db1be402f560fd1e06f97ec223c86f8c000648f8117930b64964af51c841f00fd0fd0006d762e19b33b33c4dd4e919f2b33403414f31704f44f50fef8b0003f70873f9f7603754bf8a0002492d862a68062b682684685f81f89000f832d72f92fa62a62bf88680f81685682684f830001bdf871e0277c87f88000648f8117930b30c64964af51c842840fdf87000f8214f1576806c968264968464a6d915915bf6b5e618c195493f8300062a62bf82680f81682685684f820001bd1bf6d762cf8162e19b1e027733b33c4a74dd19f3404e92246f94f31700fe4f5f8200030bf6a6d76d70003f73f9050f7a00003803954ef760001bd6dc17317462e19b33b5f319d19f340,
0xb8f0a93dd0b06da4040515d914c0006da402f83f896da0006db6da2d82fd30062a62bf856dc680f816856826846da0003f7f7a05006e0704035836160a93de40214c6806c968269664968469769864a69969a69b69c1572d72d86d915915bf6b5e618c19549314c0003fb61b0b248906f0963aff5e000f5ef9461b090092489f950380a20b3584b8f0a93dd0b06150519ef404ac0b37b51b38b52ac1b3ab53b1714f1501bd1bf62b6626d8402f89f822faf886d8000246f856d80ddf8033a33ec84b3b5f36d800038938a03938a0000900927dd0504890a2389583f4ff7a04e0700b06160a93de4023d1b54f950000ae0b10b23d5f94000628f92f9200003805b38af930005810b20b361b0484015b6f8f06f0705b23f903757d0a93def89f9114f1576806c92d768264968464a6d915915bf6b5e618c195493f9200062a62bf91680f81682685684f910001bd1c0f911731741e01e327762e19b33c7ec2235f419f340341c8632b52a19512852cf91000648f8117930b30cf912f90fdf91000,
0x1ae4cd2940005fe2bf2d34e24fc2c2ac20003aa3af0835a70000a93dd5a70830bf59e59e00071b61a46cac20480810823fb71b0005b570e028ac20001590130282e747262811c71b0000810828528783f208e093b392e700061c6fbf77f5511c05105371b2f85453f20840903a959f06d5ac0a00a94020380396145a50bff66ac0adaae43faac1adbae557f2e76806c9ac2adcae668269668469769869969a69b69c1572d72d8f882dcf9232b5fc35a35d4e911c0004b35fb32f35a5fcf92000f8831a32bf925e620f5fe35d4ab1c95162274c6f8800022b2404e951635af920004b35fbf6a20f34935a3091d34905161f4f8800030bf586dc00014c081082b8c3f204c04d87838a0485c9628f934014540b20b35b66d8f92f8f06f0709aa5b23f903744f0a93def89f9114f1576806c91582d768264968464a6d915b159f6b5e61954ca1bb5e91590006d80a90c348006ef4f0379aa5786d80003dd3de5730ce6d80004726fbf5562838a04c04e3f2f5e0900924890b20b36d858714c038584,
0x6d81c72d52c22835e62c2000ac229d5e62d36d86d8000f58f61f6a64b6dd6d85e61952a54beac20001b92cb4f36d80002d55e629d2a54b32c200062b225680f816826856842250001bd24663d2d52252742771744a7225000648f8117917a30c5001ae2251f01f24f928e2c22250002b12cb2d34e92d50004fc5002bc1484f91855012384ff2c20004b31084b025fac22252b15004fc2bc2c212b4d94ed17017262f62d4a9225000f9461b0482945a706f07009959e0e09aa46c5b20b48a6f763f804df7a03657c0c744a0e00003f204c04d05b4540b36d829400059e5a706f07008f3ae9aa3d4f76adaae4f7a03657cf890e00e000009f0af4865b6adbae50e062a2940e000014f1571582d56806c9adcae6b390e0f661952a55fe2bf2d34ca1bb4b028e4fa0e00004945e61881971b92d34e62bc4faf66000b3929d5e62cb2d34e9b390004b35fb2a52cb5e6b3900062b662294680f816856826842940001bd2462942742774b3294000648f8117917a30c4b32944b025fac22b133a33e500,
0x3af3b6b8c3f204c04d38af934540b20b3f8f2c20008523f226508e265000048049b182a5000628f942653e15810360380b057d0a940206e5a42650000a20b348a0c72650a961404e04f38b3fb9ef04805061dac0b37b51586b38b52ac1b3ab5344bb1714f1501bd1c76dbf4f62b6621bff85f8b300f8033a33ec84b3b5f32650003b34020391c744b1c1b171c70003df57d0370530ce44b2650000a96149ef04e04fac0b37b51402ac1b38b52b18039048b3ab5344bb54f76b1714ff8c1c70005ca61c0286280e01c70b10b28a63aa5a70883f204d5d90e000061b0481c73f204d05b4540b32250700999aa5d91c70003aa48a08808a0c75d90ce4800a93dd22500059e5a706f07008f3ae5b29aa0b45b68a6f765d904d485f7a03657cf89b8f46c1c715062a1586806c915b157ada1c700022514f1571586806c9682649684ada1c764a2c22656d82a52831c7000ac21955e91b91bb4caada0004945e61971b95e9ac20006d818c1952a54b028ef904ca1ae1bb4fa2a50005e6f662b16d8000,
0x8a4570c84f8033a33eb3b5f369b00069b62e33a33b33c5fef564021be4e969b00030b30c4b30da1be402039570b2f69b00059d5ab6190390a9f760bf3d357057404e38669614f1501bd1c124862b66269769b69700017317427668168368768968c68e69169469a1c92e44ad4af28e69b000695f6e69a000648f8117917a69719b1b81b96996984a916f1704d669700017c17d5016990001711724d669800050071b1c92242332414e66970006806c968269664968469769864a69969a69b69c157158adc17919419564bae44ca1b81b95016960001ba1bb50cae40004945e61961971b81b9501adc0001f52044abadb0005005a422424128e4f93464e171b0002bc2bd4fb6d80004fc5002335a40005b511c11c000702703705b8845f0720740773a42c20007db5c606806babead9ae37e16267e37e67e87eab1971b07f0802a587843c6280e02c206f0700990933f204d3f8054f7a3fa05b0e00002c20283aa3af3b6b8c0883f204c04d38a3f846cf934540b20b3294f8f2c2000586265013,
0x267ae45001b81b962f6994d616f4a9ae50001bb2314d1ae40000a95739ef1640373a640269614f1501bd6db62b662f8566162e17317917a30c6484b32f64b130f4a862f5001ba1bb698adc00029806e3faf760370506193a669614f1501bd246b8f0a91c062b9ef662f8566162e17317917a64830c4b32fd62d6152f64b130f4a862f50022423e5fb35a4d42980001b81b969862f00062d4a8adc19e19f69862d00031062d4b462f10f4b10f74ac28e4cd6d862d00033a33b5fb6610006970c757269614f1501bd62b69b61603704e3cf3fa5700b01be2486625a871b2fdc8429817362e19b19c33c1e127633a4b432f5fb5fd34112c51c28e4ac0fa4a819649f16f4df29800064866117917a30c69c7c2b86adc1085112bcf790f725f4af2984ae2980004a80fa4a34cd28e28f6d8adc00071b30c32f33262e33a33c4b44e922912c4e14e625ff6d2f25731ca71b0004b31e1648f8117917a1084b025f69cf796d828f2984ad71b00019b19c50069c0000a99ef66269b0dc0dd1c14020371be,
0x62e33c33a62d4021c1f565fe5a6000f856db66162d000648f8117917a69c2f647f6996984a916f1704d65f60001b91bb50047f0001b81ba5002f60000c769b298000f856db4b366130c62e16400008308d4890a20b30f761a87b05306eb316160a93dc0b00bf3d147fb540f700029804c04d05c6190c7adc3cf3da69614f1501bdae662b7f8662ae52fd0dd0f717317468162e33c33a68368768968c68e69169469a1c849728e0fa4b41e32763fa0f700010210451c12c51f0fa000648f8117917a69c0fa0f74502f60fc4a916f1701641b91bb5000f70004d34d61ba33f5f61640000fa17262f500ae40fa00030f3104b20fc0000360373f716430a62d1f60f70fc6d80fa1c8f7b0f70004f850022962f13c4a90fc4f10fc000ae41701724a96d80003107f94b47fa10f6d84b20f74cd0f70001be246402ae600000100502108308d08e0a70a8ae517317462e19c33a33c39e0804e95fe10410548912c4e625f4971f31fe28e51b13d51634050eae5000648f8117917a30c4b310869c4b025f,
0x485f4f4850001c1f565fe5df0000a00a969b3f20900924890b35df6d85a55a30b048206e6614040517dd0384025a300004c04d5730b03dc574039619adc69b00008308d0904890b35df404051053f737dd0386150b06193d23dc40369614f1501bd62b6625f61735a262e5df0005df6615df0000c79ef6976613dc61a87b053b31b5466100069614f1501bd62b6625f617362e62d69b05cae66614028a4661000572f733a604cb2b69700059d61905c0bff7606e3dc6975df0003fbf5e013f9411c0f7404051053f7340306d06e3fa48987b03961969614f1501bd0c71c062b5f61731741e01e368162e19c33c6836875a25780b03cf56f04c40048168968c33a68e6915fd22a69469a1c84971f328e1230f70005170fa12351634050e1230000a962d9ef5a20007f80960f73f248904c04d05c5df0c75a2adc5a006e3fa0374810b05780f70005455a66d862f61606d56f4890c77f800004e0534016d80005ab619038039f4f62f0000a94845a661404e9efb2a69614f1501bd62b6625f6173,
0x4030364542981590003d348a0af14c0000f714c01308108287811c5c90480493fb11c00062811c11c00057615914c000f942e711c06f0700933f204c04df7614c0a97f80c361705b3fb0543fa11c0005735750b00c548114c00014cf8411c15911c00004904f05440108eb903f262f04d7f80c50c745403644f14c0003fbf8411c04862f20b69614f1501bd62b5f61731741e068168368768968c68e69169469a14c3f204d05b4540c77f811c00008e4016d804c61606d56f0c50c75781ca6171bf1e25a908459c49c2e449728f14c0000a95a608e69b3f211c0004726fbf5514c0136287f7f9411c0f706f0706654890b3f764550c7f8969769614f1501bd62b5f61731e027762e33c5fe33a9ef0a93cf0f70000f75790f700070e14c14c0005a362f6613f204d7f80c50c748906d6160365795790005a006e4810b0578036037f4f7f80000900924890b30c73cf48504d3da7dd0366150b061606e87b61866166100069614f1501bd1bf1c062b6625f61e21e34b466100056f0360375700b0,
0x68368768968c68e69120b69469a0f700000100300e0a73da56f61f7efabdad8ae2b36b504850210360840906237f169614f1501bd3f16267f35c67f50537f6abead9ae362b6625f617317462e33c0f70808784540fa0f70000a00a9f6504d57461414c0bf3f29efac0b37b5108308db38b52ac1b3ab5359cb1714f1501bd62b662298f4f1bff855a216430062e30cc84c851640003fbf7c159b8e62f69614f1501bd62b5f61731741e068162e19c33c68368768968c68e69169469a2763f204d05b4540c75a006ef4f03744f5a10b015900020b04c05b1c84544970c71f33cf33a5dfae640028e1232262764034e2229276000f4f1231c01e322a5fd2760000fa4540361bf1e240356f06d08a0c544f1ca47e4872e449c49728f20b0000ac0c761f8a70033cf56f48503603704e0530840901be1e133a5df5700a10b0571f4f4005ac00e08d5fb12c3aa0133f92482765fd2c520b26049728e71b0dc0fa49e0fa0004e4f6d25f20b0000a95b169669b14c14f1501bd9ef62b6625f617362e5a2,
0x4540361bf1e256f61606d08a0c544f1ca59c5a92e449c49728f14c0000c73cf56f04e33a4005df14c0000a00a969b14c3f208e9efac0b37b51614b38b5204eac1b3ab5312345403840206d06e08a4830bf59c1230000c757169614f1501bd1c762b6625f617362d62e12300061c0f761b29459e5a706f0700999aaf768a65d904df7a03648557c0c70f70000f706f070099f76f7a03640312305446c6180b00b45aa69614f15024924662b5f61742772744a70f700038e3f805087a69614f15024624962b5f61742742774a712300015904f05446c16462f0f73f20fa4030364540c75a00f700006ef4f05b3fa0fa0000f70fa45403605b40306e3fa0f700000504904b0ac0ad0b30c761f7efabdad8ae2b36b503cf6237f15c63da6267f30a17f5abead9ae369614f1501bd7f662b6625f617317468111c07f62e19c33c33a6836876895df40008eae668c68e69169469a1c84971f328e2763fa06e6161e15fb1232290fa000f640af0f70c53e069614f1501bd62b6625f617317468162e33c,
0x2222244c65e61f820f2274b02014f81590006501231f850222722b4c61230004905e61f422b50212300062a62bf560f7680f816856826840f70001bd1c12472480f71e07d10f7000648f811781790f711c7181c94a54b01f15a41b81b96990f700019a19b4fc11c00022722b4fc0f7000f632c27ef7db5c67dfabead9ae30e06247f17f37e16267e37f57f67e67e87eab1911c07f0802a587843c6280f701358012314cb8c3f204c04d3af3b638af934540b20b3f8f0e000012306f0700999aa8a6f760b25d904df7a0363f259e48557c0c71230003aa5a708a3f204d4030364540b20b3225123000f940f714c12361bb8c2940f700006f0700930993f204df7a3f805405b3fa14c00026512304f05446cb90f683b362f69614f1501bd6160364540c71be62b3cf5a008e4001c16625f61e1f564b31230003fbf7c123b8e62f69614f1501bd62b5f61731741e068162e33c68368768968c68e69169469a14c04c04d05b4540c73cf33a5df40008e5a006e0fa03744f0b05a11230003f208e14c
]
private def chunks_g0_1 : List Nat := [
0xf700014f1561572d76806c968264916468464a6d915b5e918a19549022500062a62b20b680f8168268568420b0001bd22520b1e0277c8720b000f8117817930b30c20b20b0000db1c03f9f822250000fb2f9f8720b0004a7f616d717d4be1700fb4b80fb0003fb5d70861c70000f70903f204c05c6194002f80360370530a3087f4f5ac0866180b03e15543f915914f1561576806c92d82d768264968464a1646d915b5e918a1954900f700062a62b8a4159680f816856826841590001bd247ae61231731741e027568162e19b33b33cf802246835f319f34068768968c68e69169469a1c825b4a31fe4b152b19511f529159000648f8117817930c6496d70dd64a11c7c2b3bf5117d5291b01b94fc1230003fb0f73f204c05c4000860963a90f70000842163a959f6d806d5ac0a940203803905c0bf4845d73fa57f0c744bf730f714f1561576806c92d72d868264968464a16412315b5e918a1954900f70006dc64b64d64f12317d6991b85e92585e61ef1591230001b01b94c6164000f88,
0xfb1290003fb2252250000b00c51292490000b30c761d1290b057a0500fd12304e4000fb22500062a0fb62b20b0fb00044b48303703906e07054b1290000f70810828528783f208e0936d838b57d0500510a961a40104f3fb4841233e10b058103861806e4020f70000b30c744b61d0fd12312300062a62b20b1bd0fb402f5a6dbf851bff8b3001231731741e062e19b33b33c1e2f802b35f319f34049e33252919512952b1230000381c10fbf4ff76f8c0fb000680682f8168568420b0002d82250fd00062a62bf560fb680f816856826840fb0001bd1c12480fb1731741e062e19a19b33b33c7ec2235f419f341c866f90da4f31671704ef0fb000f8117817930b0fb2f90fd0fb0004a70fb62c0fb0005b561c6fbf77f550f70f70000f761b0903f204c05c3915841c73df5ac06e0b00c54810f700015906f070f894890c748122520b1c70004002f80360370535830bf0a30873d83f91592d82251590000f706f07008f3a93f248904c04d05c0b3455f890c74810b03df0a957b1c722520b,
0xf894500b05834810907dd3f815914f1561576806c916422b1c715b5e918a1954900a300025c26c22b1951f85e222648b2924fa22b0004905e618a22b4c25e21f32c04fa22b0001c718c1951f85e925e4ff19d3585e22b84dd1c70004905e618a22b5e925ef9030f3295e228a4a71c700062a8a762b20b1bd1bf1c02461592742771744a7159000648f8117817930c11c1c71591b01b94fc15900015917d28d4a729e4a11c84d12262bf2c052215900016717025e4a54b07181f122622a3104d01d14c01c70004be60c29e2bf4c14d12631590000a90a306f070f894890c71591c73f7481f830a30000902164820b05d51590004000a30a300004c2f80531593f80a30860a30003f20900922164896d80b3587225070f76584f7ab8f0a94826da22500022544a62f0c72250000a91290c76d603840206e4826da2250003d95840390bf583129000f940f707f0802a58528783f261c58608e0931293df0b057d03762f0c544b0f70000a94842493e157a0500c722504f1294000385d7f4f3b30fd,
0xf8117817911c2251591b01b94fc15900015917d1f94a720a4a11c84d122622f2305221590001671cd4b07181f02262b94ba1d04d02250004be60c20a22f4c14d11d01590000a944cf8d2d82fd62a30062b20bf8e0fd0003f244b08e0b04004860fd0fb0fb0003f804d0503f208e44b0b04860fa0fa0000360384021230000c712304e44b4000fd0fb0fa0000a30810828780fa0ae0b23d85810363d757d0bf0a300061b04858615904f05440108e3f204d05b5810b35b60fa1c73aa5b30c74800a9f8a44c0fd62af8d2fd62b30020bf8e0fa00006f07054e1c70001591c704c04d05b3f840145408e0b30c75b622506f0705b2f893f903757d0fdf911590003aaf8f0850874805b2f8a0fd62af8d2fd30062b20bf8e2250003f208e0933aa6d857d0843f80501233d84540380bf5b206e4021c70003d95b306f0700933f25b205b0b40bff763f90374521590005b561c6fbf550a30ae0b23d848906d5ac3d70bf0a300061b22504c04d05c3915840a35ac06d06e3a94890b30c70856d8401400,
0x7056267037db5c67e17e37e67e87eab190a30f70a80aa0ad3ce3d60bf3d70d108207f0802a543904c04e04f3f28780fa6180390506190993f808200006e07040348408e0fa0004705c90480490821290133fb0812163f204c4388510820000820860963a90820000f707f0802a543c8780f70004725c90480490810823fb0f70006280a30a80aa0ad3ce3d60bf3d70b20b30fa0f707f08048a0700995b2013f770a300008108248a0700933f25b20138520fa0006fbf55129013455038039f778513f22161c70904840f70000f70130a307f0802a587861c58614c3aa08808a3b61235810b20b30fa0a300048a61b0c70fa04f0540fb04d3f70fd48657d9aa48008340015914f1561572d86806c916422520b15b5e918a1954900fa0001cb1d822519528c5e222648b1fd4fa2250004905e618a2ba4c25e21f32304fa22500020b18c19528c5e91cd4ff19d3585e22294dd20b0004905e618a2ba5e91cdf9030f3295e21f64a720b00062a62bf5620b1bd1be1c12472481591e07d1159000648,
0x4907c07d0890cc6856d568764d6895525e164f24615b25115a2471d91da30924823b24051f28a29b5fc35e4cb14051715a0004ca5e620923324151c51f2c93255ee2480002472403281d21d75fe20f4e61b05e918a4902470002471d21d75e620f4c63544b05ee32524700024720920f4b324700022b5007fe2934b329b4f92be5ee2470002c122b2904f922b00068a22524600014f1501bd1be1c11c720b64864964a2461ef20920f4b320b00015964b64d64f22527f22b5007fe1f12012934f92be5ee2f24b02460002242412c14f92874e92b82c950422b0005ea6502250001741e11e44a720b0002223281c700064b62e16400017827c5a415900004cb55b560fa0c33d814c0000fb03703941643b04a0fd0004144150480fb0004364370530fa0005c970c04870f3d659a0ce3df0135525530390f700070a1832180a30a80aa0ad45b0743ce3d62164580ca0bf0ba3d70b346007b45e0a300045f07207407745b70f39f3a70893a859a0b00b409b45e4600b23d80844580b90a3000624,
0x397531052092a1739ea16a06a0537c27400052e7eeca0ca126503a03b3bb0b20b33713bc2492490007e97eb7ed26500001702724903c03d531075089372a16a174040723a1249000f50397083caa530cab02a3be24900022b249a0daf3a0eaf439507724803b03d0407e9f5039637402302a397caacab0913be0af0b347322b00037052e04037124839b073075f5003c0893ef07239902302a372a16af5a17af63be0af0b44762490000760773ef24800060f8aa2477da84370370770989b60e89c11b89d09770a89f89e0970003b958a248854af4af6ca1cab0b90ba853af3af5ca0caa09700900a39207c39407a3e658b5ba02b37306309700037003f0403713733e709700739207c02d39309700037222b03c0974230970003ba24863e63f24800055e5b88048052480005b92480970970000c00c256058c02a03c55f2480008a78a88a92470006347fd84611b11b00003e03f37622b00032815b64b22b20920f4b315b00022b5007fe2014b022b00017815910b4b015b000014037048,
0xf5039c5310360374310b00b442f04d36a3ff08f0910285db45d3c30d33e20d22760000b20b355c3c36fb0178b48b629400004c04e04f36a3763ff039bb0cae7d227600001802937e2490007da8437dc60e7de11b7df7e07e27e46107e67e827522b007008249276294a0ea0d37103b2657ee22b00039652e074077af3af43bb0b22943bc45602d09437803f40004c52f5b885385429400003d040400294000027276a0eca0a0dca13bb0b27ee26503a632aed631aee3bc02d373a16af5a17af659527600000852eaf3af43bb0b23bc45601702d39e09252faf504daf63bd0b039809a5ba276000249274a0ea0d370040371249000395396077274000249a0eca0a0dca13703bb0400b27ee265632aed631aee3bc02841f3ce0c70d33bd24900039552e076af3af43bb0b23bc01702802d39e09139824900022b00900a249a0daf3a0eaf43bb0b23bc45627427739607407709440003f27622b00003c03d3772770005b9f500c33975b863e63f27600001702739e09b2742740007e9a06a05275,
0x3b409e5e02c5000ca0ca23bb0b20b33bc02d2e729407512336d0370394022940000a239d5337df0510530550747db4300b055a03940040204c0893b442e0c345c09b2940002942c500900a06939607407730c2f807553103603736d0690006d83775312f82f80003c15590380b03bf40002404c36a30c0000b20b32f80150163c32f800052d53305105507343305d4300b042e55a0390c30c745c09b3b409e5e02f8000ca0ca23bb0b20b33bc01506907553103603736d0690000a239d5330530550743774335310690893b405d09b42e0c345c06900007607739d2e7000274ca0ca22c539b5320380730753996d837705c36a0223bb0b23bc01553305102536b2c500007607739c07339d0150163bc6d80b10b237603827605142f2c500001701829400900a02736a2a505b5590b355c05436d29400036e36f0542a500029439539b532038039073ca0ca23993bc0230b236a04cf5005543155c0b42940000760772942940008b28b48b629800029427605555cf753a60b4431294000702276,
0x6541b39200039155903603853107337600a3c10b03bf01a01e36a2e70564003910000b20b33910772e701e02139c53407355c3c00600670b053001936a05d43239100039100a01d39b53207385136a39901939100033a33c0730753fc08940035802155c05f06036d37703739100039a3b401901c09b45c70635800003803936d33c00033c00935807607730c0b30b439c0736d837603803943130c00039b53207307539901936a6d837705c35800033c55903603837600a3c10b430c29433c0000b330c29400a01d39b53207385136a01939933c00029403803936d2940000772e702139c55c04f055f5030c00033a07307540004c04f36a55c01902139a2940003698b7ca5ca42980690070082940170182f85592a50383c10b455c04f05b36a0230273740690000b20b33c32f80003bb3bc0b22c500029439627407407733a07530c0b20b32f82c529400012336d03703940233a0006d82c512336d4020392c50000150163c32f80005330510554300b055a03940004c42e0c30c745c09b,
0x202f802836aac63beacaac83940733973940000170182f83f200000a02736aac639407353103603736d3f100039401c02139a3940003be70645bacaac839801e3c0b1b05905b36b39400039455903603837600a3910b43c13910000b339139201d0202f802855c04f36a04d35853103636b39400033c37603603736d39200000a02736a04c35853103603736d391000073f5005553001c55c35800039139200a02729436a33a33c0734000565590b235829400039b53203807333c01d39901936a36b05839200000a02736a33a33c0730753fcca0ca208940042c05605935801e36b3580000b30b439300a3c139100029400a02039b55c04f055f5029400030c3910093923930772e701e0215343943f10b443103603837630c0003c00b04310360383763f10000673a639400039b53203803907339901936a4310b005842f3930000b20b33920772e701e0215342f802636a3c005d3be42c0ba39200039b53203803907307539901901c36a05c3775343be7060c745c09b3e25b4f6042c09e,
0x36a04c04dac637553005507333a076398ac8aca3bd0b00b443027600030c2940093912762f83930760772493580b443103603837624900003703937639100001801c0200215338b239a07353103603742b06583f83e3fd24936e02636a0572490003583c001a01e36a3beb32398b35b343580000b13c302636a3be0ba42b42c05b3580000b20b33f28b2b882f807207407739b53203803939901901c7063be0c745c09b5b409e40f2f80003580735312f802002103753306542c43383f83e2493fd0602f80000a22f802636a3973bea16a1ba18a1a2f800035801c02139a3580000b22f802636a3be0c7ac6aca3e2f6042cac805905d39801e4040653803580003913930760772760533765310380393580b44312760005332760212760000b20b33f2b8835839b53103705307753301e0212f802636a4043c00b005d43239100007335804c04f36a55c01902139a35800029439107639455903603853107337600a02736aac63c10b00b40563bf01e53001c398ac8aca3be2940000b33f1392,
0x3f3e83f10002e735801537a3c300043d5640170457fb7fc4780cd38504041f3c20003beaf6cabaf5caa3e803a03f39339300007635839437a3930170af7fb7fc38504404543d0c25d00914450ba4583c000003a03b24839400037a0170188443858450440453c30b144539300003f04024835800007207440b33a0000450464282f80003bc41e015041045379276000a17caaa16cab42156f03e04738724900006909737a0170188448453850440453c30b144522b00000a0273983c102b0b03bf097000091a17caa53da16cab04642106900009722b8a72478aa5576236277df8ac7db7026258ae8b08b106983dca324900700801b01f33c30c33a0760772e753306706700027606701a0282f80b10b23bf0670003c255b0630b05582f800036a398b1a2f8091ac605705d374ac8009aca3bd0b00b445d3be0188b20d337e0370672940b25aff4e45206700007307539a30c00007607739839a3fd0832f800005705d37e43306729400027601a0270285320765330515580b00b13c2276000,
0x3be3933f248003f37a3930003583943c03f237a3c000048322b48548203b041042632a05631a064280b23bbca1ca03e63e739e09439709b4820000b30b43bb3c1ca100aca03954850007da4813bb483ca1ca039500a3c10b00bf3bf02b24939707509748200007635839422b0b30b43c000a3c122b0004813bb22bca0ca122b0000b23f23792f8481000a0daf3483a0eaf44810093950760773583944574823bc0af0b40cd4843820187fb7fc4730913970735b904f38e3bc00004e05244248400063e80485363f8058545b84830004830170183bc3be0ca3bc00038203c03e37f48002a3be4830000b20b33f23823bc02603c03e48037f0293be4820003bb2c50170280b20b32f848239500a481a05aeda06aee59448100007635839448100a02f3be38248003e48200038304304705237baf5426af60b03bd481000af6cabaf5caa3e848000003e03f11b37a38e04684443d84547e0003583c33bc0ae38504543d3c30000b20b33bc0263c339b0730753990293be0c7af6cab56caf5caa,
0x22b0003938448454740c761304c04d40922b0004833bc22b48509703b041042632a05631a065be4280b23bbca1ca03e63e709e3a10940970004834813bb3c0ca1ca03950970710754065350180403beaf6af50b93e707440703c5b9097000a17caaa16cab3be0183794210463c00007daaf3af44833bb2c501702d0b20b32f83930410424283bc0003830430474260b03bdaf6cabaf5caa3980715363930004833933bc249009274ca0ca13c039b0730750893990293c103a3f147e2490003eb48003d3be0af0b43ef56e0720cd4783c10003943f13c33c00002764853c02f80b23bbca1ca027400a2492490003843c003b3c00000b10b27da3bb3c14833bf02b0bf24939707539824900037938403d0407fb7fc33a39c07340b3c00000772e7396ca0ca13bb0b2276276000a0daf3483a0eaf43962740090723bb2c50b245609439707509b39839e0153bc0004833bc4820093c039539b073075ca0ca108939902a39303a041632aed631aee5bb48041e0d23cf3930003930af0b30b43c2393,
0xca17e7af3af6ca0af52750b90ba2762c522b07607748003e3e703d5b907354009700003a6323e86310753a02c500000827622b0426323e963107e3a127600040603f0403e73e80740754075b903c22b0004830973b92493baaf4ca1af3af6ca0af50b90ba22b0070082763953933bf02b3982c503b0413e63e707445a09a0970000c70c846f0743e703d4220444243930000b93bf02b39807107540603f38740703c0434222c50000773e703d42204304454109842445d0ca27600039722b03d0753e748003a03f07207740622b000805caa804cab3ba2490004833973ba0730b95b922b00048324900700809722b2764852c503b041042632a05631a063845be2f80b23bbca1ca03963e609e0943a10970000084832c5ca1ca039539607240603f0403840462f80b10b205a4260433bf02b3872c50000083bb5b72c548302d0b241e2f804437938403d04084484533a43e0c739d0883bd0b05ba2c5000a0daf3483a0eaf43963bb2c502d0720740770b20b34562f809439809a22b041042428,
0x2c500963139f22b00040653503f0408443e784507439322b3c60a90ab4270ad47922b0000b9af6af522b22b000007069069000276a17caaa16cab3ba0a784584439e39f18307c3c737c04304702b3f00453812760004740ac0ad42045703e03f07443f0a940e07545b3ba0002494740a88454578440743a153604c04d07a3ea2760000ac0ad45724903d04033a2490004275bd03f0514250c533a04c5b82490000084830695b77ee26503b041042632aed631aee41e41f1835be0ca0d43d0069000ca1483ca02c55352760760778443588453e703d2493b90690690000bc0c244345f0ad3b90002494580ab0ac4750733eb44603e2490000416323e663107c39e2c500040653548303f0408443e78450742762c5393276000094a17caa3e6a16cab0444200ac0be4790aa4253930002494595b805a07d4052c50000bc0c24274790ad2760000b90baaf6af52762490000676218aa6222477da8437dc71660e7de11b71771971a09762471c58a0970007e04830976257e26273b97e52493baaf4,
0x696107e406900006970c3bba0daf3a0eaf458d0690003bb58d3bc3bd7fcc967fbc975643bb00070f3bd3bd00003b04139441e41f3bc0830ca58e3bc0003bd07607735843e0ac0ad45f3bd0003bd3be58e0833bc41f03d04040b3bd0003be04043e0ac0ad0c545d45f0883be00041f0ad0ca41e43e03f0443ed3ef0883be0000743bc41f03d04033a3bd0000aa0ad46f3bc000ca1ca07152760727fca06c967fba05c973e703d04039358e0b90baaf637aaf500a42204337c3bb000a17caaa16cab56539300070f7117142760007e57e7275069a0daf3a0eaf422b2c52763c40ad3c545739f2490170943aa06900000900a2762760000760773584570a80aa0ad44303c03d04c2480514460ab45b0733ed08f4072c5000632aed631aee59422b00006922b5b77ee26503b041632aed631aee41e41f0ad3c40090ca3c60d13cd069000ca1ca022b0760773583943e753503d8448452c5caacab3c60a90ab45f0ad44322b0002c53c64580ab2c50000b9af648003e5b9af50735402c500022b632,
0x3be00040e08508a3af3bf07bb8c5cc0c50c747b3c300037455f0380390a95d00c340f0870fa04d40d3c200007c07d3b63c00003c45d23bb3be00036a04c04d3c03ba0710723bf3c400a3bb3bd3c50170183be05d2a53ba0002c53ba4570ad3bd3c43bb3ba0008b38b53c10002c53ba0a70a83c501701845f07508840913900840c05343c05d2a53ba0000760773bf3c400a3bb3bd3c50170183be05d2a53c00000ac0ad45f3bf0003bd45f0ab0ac56100900a43b03603736d3be0000aa0ad4383bd0002c53ba05c05d40b5d20ad3c50170181390082a53ba0003ba0393bb3c40ac0ad43c45f0530885ce0ce43b0a94423ba0000c50c74513bc00000900a33c3bb00040b5d20730ac0ad40e05343c3ba00007433a03940907a40a2c500061070a2490007da8437dc88c70360e7057de88d11b88e70448388f7e08917e206970a8932187e57e727570f276249ca1ca07150690003bba0da0e22b2c5474249a17caaa16cab3ba2490005b77ee26503b04163241e41f6310ad0b23cd3ce0093bb000,
0xd61c90380393bb3c40ac0ad3c50170183aa07b07c40f07e40d04d0514370c759c0073b30755db0d60001c93c44740270a83c51c90000ac0ad3c545701702733a04e40e0753aa07c37600709445859c0c71c9000a5ea85bb33be0a70a886a885a5fa86bb43c586b886a61a87bb501701802302786c887bb63c43c00d603803940f07e0893b300700833c0d600037404c04e04fa67a8cbbb37640e55400707e08508a45fb8cbba45b0a94580c50c7df0dfbe0440843bdf2dfde06050df5e00e09617488df7e02e0b4501520d60d60006806c9df8e03e0c5e31520001511521bf1c01756488701c90d63c33f13c20d60001751e21e34b417500064887088a3c33f18898883c22ee1f42001c9a66227a63a64a651c90005f7a8ba88a8a2270004af5f91f720d2272334f82000001f420030a31e3274aa25e49b1f40003213324b42004ad2eb4af3f100086d86e86f3c30004b328a4abbb9a89bb7a88bb83c20003be0ac0ad3c50170180230273c03c204c04e3c30385d00c75cc08443705140d,
0x4d4430a90aa4574460360372000730834750c34450b04471c900040940a07a200000abcb2e1e24570aa44304c04e4460ab45b07340708f0914730b240c05161a0153d90090273a91e20001e204cabab2c443abbb2d0a944603747507308940a1e20001e20aa44304e4460ab45b0730834071e200045f0ab44604e4431e200900a1f41e20003740220233d80b20c33d95cc0150913b51e20005d20ac0ad1c936a04c04d40b33a07340e3bf4570830885ce0b00c54840a94751c9000840abcb2e1c945707433a04c04e40e07545b0a943f0c50c747307c44405161a0153aa0090273d81c90001e200900a1f440e1c904c07340b1c900003603736d1f40001e204cabab2c37440babbb2d0220230863d80b34591e20001c904e37440b0220230835cc0c73d81e200040e07307508945b0a943f0c58428414080504441c90003ba0d60710720793bf3c40093bb0273c50aa3bd04c04e04f43a0ab45b0732164120d60000d60760773bf3c40090273bb3c50aa3bd04c04e43a0ab45b0732164070d6,
0x393bb3c33ba1e204c04d05c2000743c20aa61c0173d90b10b24451c90004414420b03c200036a3ce840cae3c20760773f240807a07e1e245e0b13d901702646007c3a91e200008f091caa40fcac07e4400b045e3f20003f20ab1e204e47e0830864085cc07a45e0b04474840c31e200040a5cd07a07e45e0b04404470c347e00045f0aa45b07308308640807a40745e0b04843f20004743c23f204e3c20003f207308308640847c07a0a94420b045e3f200040a4790890a947c3f20001e20a94790730834073c20000ac0ad3f13ba04c04d05c2000743bc4573c20b05d107e0834593ba00036a8403ba3ba0000760773bf3f10002273ba04e3c245707440a07a07e45e3ba0000b30b44473c30003c207445d45f0883c200040a5cd07a0890a947a3c20003ba4573be0740a945a07b3aa4560170260b23d83ba00043f4445cf0510750c747361a0150163c03be0001e20a930a0730834073ba00045a45b08830a0000b00c544022700043f5cf0898424088411e20001c90760773bf1e236a04c,
0x4820000fa04d05c5630173aa07b07c40d47e00036a0facae47e04e0534370b94390fa000407caacac43705140c07b3aa02502636b47e000ac3ac547e1c956100900a5d2ac40760771f443a0a943804c36af600730273a90914071c90000ac0ad3f11c91c90000a70a81c907607745f47e000610723ac3ac50691c904c04d40b722073720ac440e05205303643c56201501605d36e00a3aa3c007b40d1c90000fa40e04e0534370b94391c900007307545bf600b90fa0fa0000d62181c9071072078079c96c983bf48147e0380393bb3c34470b044504d05145e07a41308408f59d0d60003ba47e04c04d4430a94460360374450b044747e00036a47e00900a0271f44460a90ab44304f45b07321641247e00047e3744430220230aa3d847e0000b20b346048100004e04f0773ce0690013764462471e20070a90ab8aa45b07336a8404128418422160184400b458547e00061900900a1f44460a90ab44304f41a45b0733ba0000370500544460a90ab45b07341241a41808f1e200070f1c9038,
0x45b0a943f0c54440513be61a01f0273df1e20000fa56100900a1f443a0a90ab43804c04f36a01901a8403c901636c05143784284140707307545b1c90000ac0ad3f145707433a04c04e04f36a01a40e07545b0a956001f5620513cc01836c0fa0003698b7a5ca84ac329883a869884c993c10d6ac5ac47150fa07107207807983b83c3bf1c94811e20380393bb4853c34470bd0bf44504d05136a84045e07a41384184208f5ab07343f04e4140d60003ba1e23b904c1e20004433b90b94600b145908f45e3b900036a1e284047e4433b90aa0b945f0be45908f45e1e200004e04f4460bff6007344084284141247e0001c90393bb4853ca0a90bff6007348444204c04f36a8404408428414121c9000561ac3ac53ba00900aac41f443a0a9f6007343804c04f36a0273a90914121c90002762181c90380393bb4854820fa0763f13ca0a90bff6007348444204c36a8404408428414070fa00047e3ca0a90ab0bf0fa04c4420fa00000700833c4850000ac0ad47e47e0000a70a847e07607745f,
0x55433a08c45f33a0000160183cc3690000741e233a3cc015016554b8c07e40833a000017018554b8c07e40833a00000700801f1f440e0750893ad29800003739100801f40e0750893ad1e2000aa8b1eaaab201c96110a8f590740771e23bb3a401936a04c04d2c51c900040b53c00a04c36a01901a3a307a3a21e20001c90380393bb4851e221870f3c32984740774570aa33a04c04d3c21c900036a5cb620019cae0670aa3f24085cc07a07e8a502636d02045e0b044261d04f33a0000ad3f145707429804c04d2c529800036a22701901a29807b07c40f07e45e2980003af4560260280b23e12980001e23ca0a93c801901c36a04c04db8705320007340c07a40f7081e20000ac0ad3f14570741e204c04d2c51e200036a0191e204e05340a43756201501607e0c73af07c3b30755db1e20005600a93c945b015075407b8c1e20001c921870f1e24740760774570aa44304c04e36a01a4460ab45b07340708f40c05161a01f3760273b01c90000ac0ad3f145707433a04c04e36a01a40e075,
0x36a01901a0b02274403b102033c0c30263de1e200040f08740d45e05822722700007d07e40f3f20003c13ca0a90ab3c801901c36a05c4350a85cb13945b0763c23c10004790730863b33c20000ac0ad3f136933a3c040540f2983c10000150173cc33a00008908b3b329800033a21870f43e5cb0ac0ad3f13c11e240bb6a05643d0b20b30c729800900a3be0841f440e0750893bf09448107d40d0593b401561b1e200007308340e03643d0b30c73be3c100040b05643d0b20b30c73beb68b6929801b01c70645b07508c3b32980000040ad2986203c107508c62146009436a5453b301861c29800045b3bf094b8c70601502046007e3ad3c100045845908c3be00036a3be01901a2981e200900a0271f440e07545b0a93df0c543f1e200007308340e5cc0360c743d3be0001e229837622703630a0a93c33df0183e01e20004340ac0ad3f140643536933a05740b07308640e3b900900a1f433a0003743b301b3b900036a01933a00900a0273cc01f1f440e0730753cb0a945b33a000374060,
0x33a36a70805605741033a00045b4790763c10000730744107083690000190273773c90151e233a0000ac0ad36933a1e243c04804936f22700004a04b36f1e2000aa8b1eaaab200fa56100a474077f590aa3bd04c04e36a01943a0ab02733c3c901501637704a2a50fa0000ac0ad36933a0fa00a2a504804a43c0fa0000ad0fa3c147333a0c71e204c37401b37605343c04a04b36f0fa00036a43701a05105536c1e20001c91e26110a70a870f2184062273bb485b882c20193a707336a05c43545b0a93c60b91c900007607745f40600040653c00900aca0ca24351f440e07308940b05736a0193a32270001e283f83e7152762182270383bb48540507c07d3c13ca0a94073c801901c3b3076f607081e2000073075f624070000ac0ad3f136933a3c03c10004060760773f156100900a1f443a0a90abf6007343833c22705605740537701802770822700001b01f3c933c00036a40701a02708f0913b22270001e20380393bb4853f23c121870f5cb43d0b20b348107b07c40f08945e40d058,
0x61704b07d55440c0000b00b430a0a93e040b0000070081f440700037600700801f33a0b30c73be3c10a930a0b03dc33a000b8f04904b61a0753780175dab8c3c10003e33e40170b03af3c007b5a933a000aa8b1ef59074aaab2033a00900a1f42a501601801c3e40b20c74560943c104c4580756140a94752a500040704c04d2a540c0b20b30c745640b07b09470645907e45a0b04762a500047307c41645605b05d0b145140c00001a02786140b00001b01f6140a937546c04836c01a2a50173e40b30c73db4500b02a500036a0190273c101501f1e23774070003e446c0b20b345607bb8f0a93dc0b045a3c100033a01601801c02037404c04e04f3760073e40b20b345607bb8f0a93dc0b045a33a00033a04c37401901b3763910360533c10b245607b70644c0b045a33a00045447304a07c4163c100036a01901a37404e04f37655400807d07e36c4730500b20b345607b6180b0b8f0a945a33a0000fa22756100900a43483f83e1f443a0a90ab43833c3c107307433a01601c3c90fa000,
0x3c100033a01601801c0203743c14570743b947307c41104804a37833a00043507445f61c0570883c10a93dc45d0b03c100040e0a93c105605761c4480b30c73be09448107e08c3ad43500036a3c10371f402636e04804a3783c10003760073e40b30c73c13be3c10003dc30a0b040e00071583f83e40c00033a4570743b947307d3c001501755404b4480363760073e433a0000b20b30c745607b09445807545907e4750a94760b045a3b900033a807856ac6b6a40c07307408308645f55404b0883b905645d0c53be0b344833a00040c37639129803640e43501d40b47870644804b55407d47d40c0006180b00b440b01e30a0a970644804b3da55408cacaac83ac43500001a80485380685540b47640e00000801b01f3745450564480b30c73be084b68b693db0b045e07e08c3ad40c00036a01901a37433a07408308645f55404b08805f45d0c54480b33be33a00033a03603740729840b40c0261e24480c744b04804936f33a00040c0b20c744b5d404804955408c45f5de09440c000448,
0x61a0260484490b27084733920001e241036901908d7d340b00001b01f61a0493dc0b45853c10003c137404e3be0083763be00001901b37603605370861a0151e241c3c100004e04f37658500701f0b30b43e33be000083ba9458bab0ca44904861a01501601f7d301913933a0000ac0ad3f12a533a00900a1f440e40b01601801c3e40b30c73be6410830843c164063e3db0b045e07e08c3ad2a50004575b763300a0741f43b947307c41104a44805b36a0273e401f37740e00040b07307408308645f08841a04b45d0b00c561c0273be0b313901f3e340b00043580785640e40b43f4500c770630a0b03db40b0003e30b00b430a0a961607557e61a04945000001501e1e240b37702744b70645b07508808c3b140b00044805605b41607b07c5ae07e0893b144b00001b01f43f40e44b0a90b30c73db0b03be08445e47a07e08a3ad40e0003e40171e244805605b37504936f44b0000278048533e48068550b33be43f00036a0190273c101501f1e23774350003e440e0a90b3b8f04904b378,
0x1e20174490ca3b50914753c10000673e20b30b447307c0914560b10ca47507347607a45a06700000801b0776203743d34570673c104f5850ab0b343507347307c0914560ca475067000ba9bab43f0730834750ca44904804a4501390198a501501737843f00001b01f3783de01745000043f00801d3e20b447807a07e0893b143f0004353763e20360b447807a45a0b144945c04804a07c41c43f00001b01f6300073ad06c07a4777020b13de0173b507c45c435000457f593be01801c37461c04a4490b10b205736a01a3df0073e13be0004353be07308308643f3763e20360b35ac0171e24483be00001b4073745da04b05741243f00000801d3763e20360b344804a1e20174490b13df4350003923763e23910360b30b461807a44804a45d0b14493be00001b01f4073ad07a08945d0b15da04a44939200045f0aa45b07333a40e39201601c02061a0480493dc0b44550b20ca45809147333a0003be39200801d3760363b001740b39200007b08f4564580ca40e0003c137639203640b015,
0x4e825025b4ff27e2894a119300027b29929f64b19223d2cd41625c5092b74e11920004ea5082351920000d51a01a21921934b325c81f4ab81b81d81e0d500028a29b4ab4b420325b4b21930001921935001920000d54165fc29b29f4b30d50002c92cd4e94160000d525c62a62b16427b5fe2cd4ab82c4e082b0d5000474ba9bab4164790a947c0750893be01601c3ad3be00007307408647c0ab41a04b45f08861c02736a45d0b14494170594160004790a947c07508933a3be3ad3b401907c07d36a7063c144805605b4163be00004a04b41d3c100001501e1e237702736a70644b0b00b43e03be00001b01f3ad33a00061907607733a0ab3be0aa06701601801c0203744353c14490b10ca43f07347a08f4750670003ad45a07a43f00004804a37843500004c04e04f076ae7ae84520b347307c07d0914560b14120733ad07a45a3c100043f0673c13e20b30b447307c0914560b10ca47507347607a45a06700000700801f4350733c14500b20ca4730914753c100044945004845000004a,
0x45204f05436d61401936a44e05b0d50001551921750ab1a001f40e19315500061a0484490b20ca4585af0911a000001e0213b05480273b107d36a4730b205944919300061601b01f17547a07b08f4564750ca1750001920ab45b0834580ca44904804a61a01601f37702713919200061601b01f17547a0844750cab1a0274494351920000b00b14493dd43501717500007345b0ab0d507a08945a0b144904a45c07c4730b345241005b36a01961405f15500047833a0d501e0210b00b43e00d50003be0760774060ab457f5981682781882881982900407308308661601f5da04a04b4490b145d475b1a8534128568550040003926160890d501601e0040040000044780b00b43e00040003ad3b40190913ac0d500001501e7fd7ff1e237780102780236a70644805b4490b136e36f45d07b3e05780b43ae82047d0046806c981a82a80381c81f81e0040000010040230300331511551bf1c017564836a64964a0d51f26e36e219219323d2cd22e41625c4fa1fb4e12b74ff0040004ea23523f,
0x1ef6a16486e36a26e26495d364a6a322e2032954fc2322c34e92d02b64ea4e025d20300062a6a462b16422e00024b2d96082c32cd4e620300027b29f2a24bf2d949e1fb0003ab3b101a1a200007a07b4606180b41a00000150163ab3de0191930003d606707a07e45a0b145c07c17536a01a3b00183b119200005805c41917500001e0213b11550005acf590170183e20b31e24480fa0000730d50a90ab45b0d500006707a0894570aa45a0b145607c4730b33e201c3de02636a05805c4190d50006180b43e201c0213ad0670000fa62821827640cae92a506700900a1f40040aa0d547481681747907307447c0ab08308641a04904b15561a08837801802736a41713901b0594490ca4590b43dc00400001f0213770273ab155000076077155ae7ae80d50731750ab40e19319201b01f61a0516150b03dc0d500001a01e36a61a04804904c04d41844e07d0b24731930003b054802704d36a19200061601b01f46c4520b347307c0914564750ca17500045b0ab0d507a45a0b145607c4730b3,
0x7a08947307c45a0b145c151000457f590fa44804b05c08936c47d0620914130fa00036d0d51510a90ab45f45b1921991a161a04836e02636a17507c0914580ca4560d500001501601e15507d1e240b41cf731a10000830861551a201c3dc0b00b445e19900008f40e0864580ca1a01920006160fa0aa19215119947a0b145607c4730b33e217501836a01a3b015100007b08f4564750ca1990000830866346377fd80e82183db5fb664757ff80f82283eb600ca63683fe501a047a801810823b611930b06181a201801c802811824b628a502636a05c574e51e58e571753dc378e52e531516806c9803812825b65b63b641510001511531be1c11c720322e2356481991a11a36e21fb18e18f5011510001e11e44b32350006e41fb6e51fb00020920f4b322e00022e2c34fc1ff2884aa4b325d1fb1fb0006082d92f74b26e631f4f934e4d222e0001995fc17629529f4b35fe64820922f4b01ce4e22324fc1990001992c32cd5fe1e41fc4e61cee565f8e54e5519900004804e07c0b10be1e0,
0xfa00045761c01808c3b31a00001990741a019319900008808cba947abab0c54484750944811a00004575ac01808c3b319900045f07445b0a915101d02019961a0153c01e219329841b15100004906236c19900036d0fa193ba9bab1514480c345809408448107e47a6180b01510003b945447306207c4560b145119300008945fba9bab4480c345809448107d41b04836e0150263ad01c70615100004a05c36a36e0260fa000474ba9bab0170fa07508847c0a90ab47919901700001d0202983c20a90aa3e20b30b444804a1e201747d07c3df0b15de0170000fa0a90ab47907307408308645845f1990ca1a00fa0005ab0730890670fa0000760773f10d53ca0a90ab4063c801901c36a05c45b073139708175369b1eb2040e0d500062821827640c0d501d0200fa0a90ab45f45b0731921513b107d41b04906236c0d500007b08f40e0864580ca4601930b461a0485de1510003e20b30b40fa0aa15119247d07c07d0914757340ca3ab7325de0487334130fa00007a07e3b1192000073478,
0x8f5b40160205510180000070080070000a70a845f00a00056b00900a5690363d74460a90b04433d501a05636a00900056100900a1f443a0a90ab43845b33c01507354d04f05f434ca2ca000800800001c0213c901500054d06037736902700800083d4810076193ba00900a43e83f83e1f44460a90ab4434110bff6007341a3e301e01f05f06036b37702736a05900700001501800700801f4074460ab45f5af0913e30b44604580ca0070003763910364473c30b046045e07a08f4590ca45f0ab3e20180200670735ac01800000900a1f44460a90ab44345f45b07301501f5af0913e30b44604580ca0150000ac6170914580ca4600b43e301515507a5b201500005605f54d0160184120913b50ac0008b28c78c80170001c98b269d6de71d69e6df71e69f6e071f6a06e10040380393bb4850d50172273ca0a94793c801901c36a05c3c2474b20b1e36900400021827640c0170ac0ad1510750fa0203b307d08c4570744733b901700036d0fa1991a00740a919308c3b301601c30a0b03dc,
0xcb44fc1a56081484e10f54d10080002180042767154730b357261d07ecac59acb0cb2cb51531bd1be1c114f1c70171e01ef1f164800950022433d3610180180000084d452a5ee0d927b30b3114a701800022e23564864900964a017224bb24b330b5003234f934f64b5ee0170005fc0080170001893204f94fc2bc00900034f35a4f94e2cb6cb40080000040070ad3bf3f10742c201901c45b00e0a93cb70621870f27640c8793df01d01e61a04955407d07e3a147347b0840070005616190772184060a80aaf7027601901c45b40c0733a008f0911393a501e61a0495850b347300700061e6200970698a72478aa62187188b8ac6238ae8b08b10047db7df52d6240040007027037057042496250d681582683daabb22bacca3aea0048ca0170710720780793bf00a0070080383bb485b89f7045f0aa01901c36a45b0733b33ab70817508f0040000084810090080000070380393bb4850183ca0a90ab3c801901c36a45b0733b33ab70817508f0070003c34814470b044545e05806207a413,
0x4f90092012bc4fc0180000250570681e01ef1f127827d8a7648702a92caaa91cac649cb000923b64a64bcb24e92bf64d4e264f650cb4cb65030170005005a428e3524f90090000040076110a870f00a0742182c245b00e0a93cb0070000040070380090ad3bf3f10743a72c201901c45b00e0a93cb70621870f27640c3cf8793df01d01e61a0490623e43bc05c37201747308947b3a108400700007d0b900454261d0b4caa59acac089cb0cb2594cb51531bd1be1c114f1c70271e01ef1f16480185002242412aa2c14f931e017cb6cb44fc3561a56084e14d10f501700022e23564864901864a027224bb24b327a5002934f92be64b5ee0270005fc0170270001892904f94fc34d0180002be2c94f94e2cb6cb401700000970f00a0742183ca45b0a90090003d659b0040770a94063d345b01901c07300e3a0caa08f0911393a501d01e61a0490621753723b54190183c7caccb0cb2cb51bd1c114f1be1531c700847b4730ba0090000171e01ef1f164800950022424133d3524f900828ecb6,
0x1d37c08f1750070006110040a870f00a07470c2c245b00e0a92183cb00800039124900400707207807945ff703bf00a01901c0aa00e45b0733d63b31393abbebcaad09d2b70870d01d01e61a08f3b500856b03837c175007000048049a8d00454d61da8ef750530d4556a8f3d0618a900cabedcacd0bd2d410456beccb0d0dd2f44d0bacb2d0fd31cb51531bd14f1be0175610621c15d81c70080080000b30045d80170dd2620670970181761e11734ac4b428028e3174aa15d15e4b12050ac2a62ab5ee1af5120170005f95fc1af0ac00064800901801800022223723b4e25fb31a3464e715e5f70970002052094ac3173234b1d3415ed33f5c2244fe1a64f80180000090183230090001e01ef1f1648a92a9100923723b4e23463524fe1804f8067000017bb127b2912a20671761e16814ac4b40d92e46836874aa68968a69569469168c68e01700064864964a64b06722223b4e92bf2d050606700063300401820520914f4ac2e4d124b1d1116a5062ae5033124fa34c4ce1b44cf067000
]
private def chunks_g0_2 : List Nat := [
0x1611784af0a000001201902504a04e06a0a00c81f163d4feca006918518b61bca215127b30bca4ca615e2ae2b92d00d61364f8ca9ca84cc4cf25301200015e4d034634f4d44f82ff31d4be15e0002ed2f04d460635a15e00049a1622ed88349e8823314d235f5071510002242410d61280006806c90fa0fa0006480046490d50fa18c1be17964a64b0f50f500085a8688815e30fa0001541c100414f0fa0f55ed1621282013234fb1aa5ec0f50004fe1512241280001b10f51285ef2a24b30f50000d62412d04fe5ef2a20f51284b31510000d52013234f94fc1aa0d50001f10d510611411518c64b0f54fe3684ff0fa0001ab1b15ef28028b4d02e44992534960f50004e92323494e14e625a0d60005005a41843524f90d500007c07d08d7084580180ca09737104a5de61b1920250ac00004e05344c09700059a0a319202512904804a37104eb8706700037754d04b01800003603837601700083d00400703303403500807245ff703bf00a01901c0aa00e45b07356b39c0797083b33ab70d,
0x21855e0ba0ca44dcacd0b47bcb0d0dcb2d0fcb51bd14f1be1c11530a064864964a13e61a1c70d600901800002c00461b1291541511b21c719b41b19913e1a018b4fe30d19313e0004b41893204ad4af25f1a00001f113e13e0002242332413523684e93494e625f4e12ea4d11990004fe18b19927b30b15e2d060513e35a4f831d4be2ea4ce13e00049e5ef2ae32049a263d1249fd1110d50319900000400918c0d617941b64b1511801b12d01934fe2242334fb1894e935a5ee1510002103394b34ff32b35f5081930004d40f531d33134f4d02e44981800001151f10f51b14fe4ff3681510004d434f35f4d0cb44facb60f50001ef22e0d600004b3a04580040220ca85386487ddf0dfbe0439e3b544d59985586587edf2dfde0685786687fdf5e00e090d6859867880df7e02e0b0670255561521bd1be1c114f1540a06481280d519b1b21c74130120670000d50f55dd1ef22e0d5000b8d1925de0d60001e02350a00006480120a04fe2012104b331a4b025a4ab01200018518b0044ad151,
0x4b328a4d41b14ab25b4d213e0005005a418922424149e3325fe1510001ef1f10045a41591891ff49e18bf6125049c13e00045348800405307c07d370415057542caacaccb0cb2cb51531bd1be14f1c10a06481c70d60271f15005a431e2c14f90270000b20c73cf4580945de61b0b03d402512800037605c3720ac0223cd0b90bc44a0d50000c30cc44a0ac00037137704e05341401800045ff703bf00a0040aa00e3ce3d645b59b073ac50bf06704a04b0180290ac216458df0dfbe040ca0ba3a085386487d44d05785586587edf2dfde0613e07b07c3a539e6173b5ac4ac337002585786687fdf5e00e0941245e859867880df7e02e0b1291521bd14f1c11be1540a06481280d519b1b21c75dd0120120005de61b02507a3a513e00007d08639e0ac0003713770970670000ac01807e0865dd71504839e47d2760220d12183a056108fcaa06244d17541937255ecaccb0cb2cb51bd1c11be0a06481c70d600901800000401809737037104a04b61d05c06708308fcaad092160223a5715276,
0x1c100415914f0d612813e23333d3681511674fc18a2795f11280005007fe20130d3394fc64b1b04b01675f113e0001ef1f12780d536864b1511675a418a5f11280006801bd1be1c10a00a00001ef1f15000d500037654d02905c41221602700000401207407739f3a745b0a90aa3a400e0893cb21801804a04b70f59b0d512802761707c07d3d80b90bc4580844600b145e0120000220293cf8793d40270b461d07d41b05337047b07b0844153a113e6801bd1be1c10a002700064864964a13e23b2401596826d36846d419924c24e2d62d81c71c53096051ff20949013e0001bd1be1c11c715900013e6826d36846d41931992d815913e0006856d568764d68964f24625025419928228d6505022b72bb4c91990004935e927e2892b02bb5021990001c51c65e61ef20920f4ca2242332412d44c61d22d668568751f2b851c20168951728d5e90e44a868a19300024e0041561517fe5e81f12014b01590002242332414e61510001531541bd1be1c100414f0d615964b13e1512012104fc1af,
0x49e64b3315ef2d04be2ea60534935a4ce0f500027827d64b64d22564f06700002722e1a02a200923b2403284b331a1374ab2ea4f302700006206507107207807a08d0b80b90ba0c70c827827db5d00464b00100361561b1802ae2d002c0273d300923b32800e1361373b54f32ea0676052a249e33118e50102700031a32b49806700011520920f0f52d04be2ea51334935a4ce027000033a05a3fa7f004391249017ba8ba7ba5012072b9d45fa07a40a80b9ef703bf00a0780790aaa09a41a81b9f00e45b0733ce3d6a0ba42a82ba00bf06704a04b02709737005c0a064864913e1bd14f1be1c164a12808d2160220293b355615308f3b002c61a0621590d619344d0093d055e4811545d81991a12242334fc1ff2170120005007fe20130d4b331a4fc64b2322bc4b01d325f4ab2e64d01b14f11a10001f127827d0d55a415118925f28e49e18b4972db49c1990000ca0d13c75d80b11930004580ca44d4605de61b07a3b002502c3ab61a128128000a0ca43a83ba1ba3ba213e0001bd1be,
0x3ba0006c46c53b90006f46f539200072d72e36f00074074136e00075275336d00076a76b36c00077f78036b00079179236a0007a37a43690007b97ba33c0007cc7cd33b00061e7f333a0008aa8ab31a0008ba8bb2d90008db8dc2d80009119122d60009449452d40009669672c20009879882b00009b59b62aa0009e19e22a50009f99fa282000a2ba2c254000a3aa3b253000a59a5a23d000a74a75237000a9faa0227000ab5ab6217000b9ab9b205000ba4ba5203000bccbcd1fb000bdebdf1f4000bfabfb1ef000c0bc0c1e2000c1ac1b1c9000c2bc2c1c7000c3cc3d1c6000c4dc4e1a6000c5cc5d1a3000c6ec6f1a2000c7fc801a1000d66d67199000da1da2193000dd7dd81360001801a02802a22ae2d05fe65265565412800017617700417349e0f500064864964a0270d70670f500923b2404dd2ae11527b30b60502700064b5ef64d28064f22511500020920f4a72800f527930d1152a933b6050f500011523324135251c60225f2ab4cd11500015e1b12d04fe60511a3494f8115,
0x1af47e00023235a5115ee18947e0002912a250349ad11d1215b00015b00400400061e20b20b00061e08208200015600415600015700415700011c00411c0008ad00447c000ba700447b000cbacbb47a000d16d17479000e27e28474000e39e3a473000e4be4c455000e77e78452000e91e92451000ea6ea7450000eb8eb944b000ed0ed144a000ee1ee2449000efaefb448000f46f4744600001100401100001000401000000f00400f00000c00400c00000b00400b00000300400300000200400200000100400100061e61f44300000e00400e00000d00400d00097997a43f00095595643e00093493543a00092292343400090190240e0008ef8f040c000ba600440b000de9dea407000dc6dc73f1000db4db53e4000d91d923e3000d78d793dc000d4ed4f3c200061e0e00e000014f00414f00015800415800017a00417a00017300417300017800417800017900417900069c0043be00019c00419c00019b00419b00019a00419a00019800419800061e0a10a100061e65e3bb000675676,
0x3c101203638406d0000370390125c904902707307445f3bd21654c3fe05702700045b0a90aa40640043b0574360ac0b93d802700018301254b6160770a940645b3bd54c04b21605741201200007345b0a90aa45f40607257d39f0893c107c3a8012000008702007007000b987db7dfb997e17e3012034035b9c20500839b06d06e3f90080007e439101700839b06d06e3f901200006f0703f9008000703705b8870400701200807245ff703bf00a0aa00e45b0733d63ce56b03803939c0780790bf56a4424470d130dcaad0908308d4602160220293b308f3b017544037bcacd0b484cb0d0d53fcb2d0fcb514f1c11541531be0f564864964a15e0655de0270070001803790220293ab30d00004c04e04f41218000041b61a02c1800d761b47e27927b30b30d1790091b219b4a74822412d015e15e00060523223c4fb1104fd48200064b1152ae2d05ea2804dd34949e3204cc2e449a47e00012827827b30b4b318000064b64d1802ae2d064f12827d15b47e12800047e5131ff32b5115ee,
0x2092332415fb35a51c5ee2950ac0000a96856d50ac2403281d21d72f95fe20f4e62c34905fc2950a90000d61d21d72f91510ac0ac00022e14c15a0d60001bd1be1c115914f0d60d515a7fe22414c0d50004b31ff30b32b4b04fc64b2662c35ee15a0002107fe24133d5a41512662792954e935a5ee14c0001f12780d522424164b5a41512662954e935a5ee0d500006f23b24051f1ff2094900f70004c6bb22c34b02955ee0ac0002d71563281517fe4b04b31ff0a900007345b0a90aa45f40607239f0893a809b0f701200018300406d0a80aa0ad45b0743ce3d62164580ca0bf61807af7101301203812904804a4391803840040006193bd01203607704e3b001338404a38501200045f4060723a706d00007345b0a90aa45f40607239f089b576183a807c0fb14c06d03838404a04b5520130573df0bd0ce3d63d8aefafab09af0afbb0a0c30cc458af1afcb0b61d4374360a064864920baf2afdb0c64a6826d36846d415a24c15624e0041d906f23b5fb1ff2094900040004c64ca23306f,
0xf700007a07e45e0e00000d6c820ac0d541c04a04bb910d600061cf5900704a04bf4eb1b3cb45df5f01d01e07b6180b43ac551b1a0844300624110d60000820270a80d20ac0d541c04a04bb910a800007c07d45c0cd4600d5000048049b910ac00038738841c0570aa0000780794600a90000a801d020f570b6f6f0a8000f7801207a07e45e0cf0d03ca46007c0b043204804a41c0a8000f59027027000cafb8d4560a30000070270c0f4e048f6907c41b0270000720773a408200000701201d020f570b6f6f0270003a33ad01ec96c98f5701200007a08945745d0be007000b89007005006443621f4d623a05a3fa7fabdad8ae2aedaf9b08b36b500a10e000e0827dfb887db7027037040a30270045c904801206d0a80aa0ad45b0743d63ce2164580ca0bf6183d71290133b044d0870983a7a07a40a80a09a41a816190383a9062a0ba42a828513fe38d0a064864964a0d5a0ca43a836826d36846d40a91d91da3090f71562661d26856d50ac24023b5fb32b1ff5fc2c351c0040004ca5e6,
0x15e00042f4310b415a41441b05707c07d45e15e15e0002050c00d224e0ac0d541c04a04bb912050003c561c04a04b4320b443324e00020520b0ac0d541c04a04bb912050000b50ca0d0c823d663e0d34310b242d64064120b0780794590c20cd45a07a42904c0fb20b0004760890e00c259420b0003cb61c00704a04b0f73d6f570cf45d07b0fb05715e0b20b343320500042f4310b415a41342e08408f8428413aa84002c37315e00005106237015a00041308408f39f14c0000b50b64330f7000aabb22bacca30a801901c00e0d607207714c15901e4350f7c820ac378b9104b0a8000f57f6f0b61590000c00d215109414c01d01e435f4e15914c0003a107e15905337237637705c15900037337804b05c55415900014c048f73f4e14c00045645c0cbba942bbab15100007b07c41b12907e0b60e00cf5b414c00059759b0cf1290003cb12901d01e4350f70f70000f74320b443304904b3780f7000f57f6f0af1290000b10b2caf01e4310b442f4350e03a109455105106242bca2ca0411,
0xb223bdf593bf00e15945d07a07b45c0120c042b0cb0120000beb1b04804a4292d741c15900001201d0201590120000720773a74110005ac61cf5904af4e3bf0000b50d00d2caf01d59807245d5ac07a00e0123bd0000730a815e00e08239120b0ac0d541c04a04bb910a80000d220b20b00000733d0c00d245738704804915a0f73ce0cf45d07b45c0cb42f39100041441b2d73c44290cf04c45d08441338700020533d0480494324330c20b442c56005333d00041441b07c07d2d756004e4600c242933d0000b50d0caf3d645d07b0fb20507930b04915a42f0b256004e4300c242920500030b0c233d08f5a702502c3cfacaac8ac637330b00041345904c0573703bc05833d00045708441304c42942b0b230b0003a459608f20504915a42f0cc43020500041341b04c07d37005842f0c30cc45920500020507207739f08915e30b0d220b15e0000ac0d541b30b00001815e04a04b0c00d23c54324330b415e00007c07d4604810b44312d70003cb01804a04b0f73d6f570cf15e0b20b3433,
0x3ceabfabe3d90283a030b0003bd0c045708308643604804915a432f4e4330f71803ce0cf0b442f0cb55f3bd00041341b2d73c44290cf04c04d55f0cb42f4360006163bd0480490534330c242c3bd00041b07c07d08d2d73ca4130cf3bf04e46004d55f42f0cc3bd0000b50d00d2caf45d61607a07b3d659807930b04915a05342f0b24300c242930b00041b30b08d37441305842f0b20c755f4590cc30b000aabb223bdf5915945d07a07b3bf41b04804942c0c243315900007d2d74294600c23bf0000b50d00d2caf01a01d01e45d5ac07a07b598b1c00e0790c842f551b1a3ac3ad06208d5dc3c13bd0000123870b50d00d20ca616c8263e3d65980780790d34310b242d6406414590c20cd45a07a4290fb04e0120000ac0d541c04a04bb9138700001224e00e20533d0c04573bd38707a45d0cf3c42d741c04a4320b001200004804915a0f73ce0cf45d07b42f0cb45c3bd00061633d07a45d0cf1593ca0532d70b043204a41c33d0000d00d245d20507a2050005ac0c00d224e24e000aab,
0x1aa1ab4fb5580005405583aa27b55954000064b64d64f52d16256e55755c18429549a18b5ec1ab2265042ad35f5024ff11352d00055c1857017004d01b14fb2c350827f3316504ff13f50255c00027da92650a912250d856c49a5ec55c18b1ab2262955025ee35f1184ff56e0001f37015027002294e256c00049a5ec18b1aa1ab4fb55c00049849933055b00052d0d80dc2fe2ff22506754018455a1c86d26d113c1f64b118b11049f52d0004994ab5eb1103354f95ed13c13c00049a49b11355a0002a62a919a51c5590005402a62a75f916125a2664895573304fd3654fc10a0f85580001f31f64ac5570005402664ae4af18b54000048948a33033135e35f50154000048448a33033135e35f50c52d0006806c913e5120004d24d41b148a0004b24b418b4890002c32cd5114880002ab2ac2ad51e48500049c49e18b48400029932f49c482000aab3bd0ac43641c04a04bb9143700007c07d3bf460aa80c2aaa456436000cafc8201a3bd00015924e00e30b3bd07a45d0be0cf457083,
0xa920670d8650a9156e56c54029549e5035ee1ab22635f5021181194ff56f0006b66d26b56d150356e00056c49a50322655850211954000041b6181541221e01e168117317768368768913a1625574ac1844af26649e32f33033127f49f0e64960f125a3aa5595ef5ea5f11351350004b118549a1611c84af29549e25168a68c49669569469168e13a00064864964a52d2782795401625571222a62a713a18518b4ad1220004fb5581b14e313a00057056e1857017004d01b14fb2c312227f4aa4b40f31134ff3663684fe1fe37817960812200056f3aa27b5711223314ff13513a1483664cd4ce0e60f34f53043084c11220004aa51e0f32ab57113f4d14ff3083373394c057100050d3633644f86081fe1795555710000dc2662ff4af18b4b027b5583b34d04d11b757000056e1857017004d01b14fb2b62c34ce0f325a4af57032f3314ff13556f56f0005162ab56f10b27b3b36081911374ff5700004b050d3043633644f556f0004ac4ad10a18b5584f93664d14fa3063083313394c056e,
0x4cd2ab2ad4e25f81852295f70f25163304f75fa13257900012257638f17911c52d1611621c86b66d24af6b56d14ae4f93661191254b00dc4fa3314aa12200055752d52d00027f2804af2664b457600052d1aa2265581854fc3634ad12550d5172ab52d0004d02ae4cd25114518552d32f3303315754f73654fc50d1492d03b34ff1b052d00013b13f4ff5750004ce4f735e5720004b21695714d130852d13b4c03394ff52d00035f3666085710004d13084c033650d35d36360852d0004f93664d14fa3063083313394c014500064b64d64f14552d38f13c13c0000d90dd22506727f2805201451c86b66d26b56d14cc2295064dd2b93aa2d01450004cd5ea5571ab2264cc0f25041455ed1105051450002ab2ad2ae52052000056f5711842955721621c86d26d113c1f61184b118c4fa3664f913c0004980d80dc2fe49613c13c0005575705720005711614af28065056e5710005575707017004d02ae57127f2804cd0d849e57100065254065465557100049a5ec22628065050257000027d,
0x5700001aa2262314fc3654f83384f757e0004d01450d82ae4cd57000064d54064f13c28057018413b56c0000d925d5eb2262294cd2ab4e25400004af5ef25a2b95eb13b00027827da920670d964da9164f65056c54028857013a0001221e01e168117368368768913b2a62a757b1611621c84b10f85f91192883aa2a913a0dd4e61220004ac5571841850f84b15f92660f225a3aa5591212a24b457b00013b57c1611621c84b118513a10157e29557b13b00057d11949e5202515ea57e00049649825157d0000d90dd4b368a1041055ea52057c0004af5761195eb0f82262ab50357b0004ac5571841854b113b0d968a0f20f82ab5ea13b00057613b1aa1ab2265022ab51a13b0004d02ae4cd50225113b13f4d13063085093313373394c013b0006505026522262296546554e213c00064864964a13c2782791220d90dd15438f17911c5791611621c86b66d26b56d14b032f4ae4f93631255204cc2294dd1220005575791aa1ab5581854fc3653664fd57a1104a45790001693064d357a000,
0x4d02ae57f27f2804cd25149e5120001aa2304fd13b00007a07b08f3a041b14c07d7324600b60d47337344761350000b50ca0d2cafc8261663e6ae6ca6fc0253d65980780790d3a07a40a80a8eb9d431a09a41a81a8fb9e0b242db9fa0ba42a82a90ba06406b06cc6fd6414590c20cd6b26ce6fe6b36cf6ff42904e0535121bd14f1be55f00e02213512241c04a05c54f3a955313a1e01731e168168368768913b2a72a651a1c81610f82885f91220004ac5571840f825a5f951a00013b1611621c81d14b118551a5402885eb2262b950613b0004af0d90dd4b068a3364a854000010f1195eb0f82262ab50351a0004ac55718418554013b10157f4d01aa1ab2265022ab51a13b0002ae2b950257f00064864964a13a64b27917911c13a00013a1611621d16b66d26b56d157057e18c3371794b14ae57f12413a00049c49d2ff57f0004f91b23664fa3313394d357a2ff4c057e00027827d64d50364f65057000013a55756c27927b17957e5700dd25d4ab13a0004d05701fe2b92d04f8517224,
0x1914ff58300064d64f13c27f58322623050513c0004d01b11b74d12ff49e10f1135095830001f027827da920670d864da9164f6504352262305f00e648a2c35022884fd4350004e25031f32295024350003a03a763e6ae6ca1353a56406b06cc6426b26ce6446b36cf4356456b46d05e31350001bd14f43543500004a04bb915810000b60c20cd0d400243143204a0b33ce5940830c941c4293a042daa263e67a059aa3476aa404c417aa51be64067b55f00e64267c43564467d5401621d01c816164667e64767f5835811794f93661b257e3084d343500064d58120a64f4b11105036505810001f058110627b17857e3044ba5830004995f022328baa749f506aa60dd2d04e158100057f55758054027927b13b5810dd25d4ab5400004d05762ae2b92d050d5810001fd20a4ac5800001f054010610717813b1451f31382292b64fd2234e257f0004f74f823c1384e21380004f91452ff3664d114500064d64f54022623013b2884f75400005ec1f35120d94cd22527f2802ad2ae50a540000,
0x51222623050513e0000d925d68a49613c00064864964a13564b27917911c135000135a07a40a80a8eb9da09a41a81a8fb9ea0ba42a82a90b9fba013e1bd1be14f13c02263e67a6ae6ca6fc38d64067b6b06cc6fd64267c6b26ce6fe64467d6b36cf6ff43555c1c81d064667e64767f1625845701794f93661b257e3084d31350001f6aa7aa64cf22323c51858400049920a4b10f82ab11050357000055758056f56c55c1784f72b64fd55c00022323c4e256c0005ec64d56c18461864f15455c55c0002262304f756f0002780670d964d64f56f4350003d070802915438d13c1c81d04355835702791795841f6aa7aa64cf22323c5fb13c0005845861fd5872b64fc363f904fd22311f51c5840004f75f72235870004f94fa3665860001913314aa4af2665840002262304cf5830005701f6aa7aa64cf22323c5fb5700004991fd20a0f82232ab4d51b750327f4982ff4d65700001f02784995f01f323057043500043555758013c2791795832262304f713c0004d01b11b74d11671704b818b,
0xf80004414450cc0a8000a05a3fa7fa8dabdc9bc9a0a841101230b4371220ac58141c07c07d08d2d7436aacaad3bf460aa20b60cd0d44314324563c40c918042aaa3aa404daa555f00e3773781351e06801731bd14f1e11be6816836876891002a719b1211c81d00f82881192a65fb2295f92661615a035a4e00120003a03a71612a91190dd5f92234f01190004990f82232a63a03a747607a1612a93a51624f00dc3034b14981262956030f80004ac5575801212a65fb51a2293cf0f825a35a5f92955161210003a03a74761842a951a13c2235765251212a24af57d25a12100043513e1c81d05831001f328851215461857c1000001193d05120f61774af51200002216138d4af1191624b11190003d070817749e5063315071b75120004990f81fd2ab50310068a0d849810000055758013e6181541775ef51222623050513e00056c50513f4d12ff30630850c3313373394c051200047613e1c81d05834351f328b5062b94cf22323c5fb4350005eb0f813c2232b94d543500055758013c,
0x2453443525832634d51a74d61cd4cf5840004d02ae2ca4cd4e20d75830000b05611c157d64b17917811c57d00043551257d2632ec5830d75804d41b44d557d0006fa57c29e32c49f58300057d0d75804d04d41af2c0cf5cf411527a1784a32814fd57d0002ae2d035b4dd58000057c5701821f64ac3bf32357d00027a27b4b357c00056ccf5cf449a4ac32c5700004d05ec1a73234f856c0003133153bf5120003523614d41b44d02634d54350005006351f53594fe3bf00040542c0630893a51223d902602c37337800004d05942c13e0000b60c26113c30720784294566376366343ce0cf10042a0c70c942f45d07a05108441313c00004c04d0a81000000b50d00d2caf6110720780793d65680f80e045e100122135b1c02545908408f3aa0f80000c784244515a41308408f8418403733aa02c13500001a01d37c1220008079a1ac61190c744504d1001000003cf4598048061190000c79a5aca4459a3ac805837001d01e3ac1000000c23c342904e0530a804d42a0ca45d07a457084413,
0x73089cb0ccacf2cb2ccbcf3cb514f15339f0075370293e21be1540f564864964a51231f263262cb4ccccb6ccd58a17927a27b4f91b835c4d52d06050f800058431f27a17958b58c34fcf54d4cf44ac0d72e256c31f0005833424f950032358c00031f34e34fcf55eecf43104d22db49731f0004d05ec2ae31f3204cd2db49c31f00030e31331550034235958334f4fe31f4d42ae2ca4d22f751429c4b758b00034435258358400050051435c57d0007fd9a89d59ed1223a57ff9ab9d89f00733a29ad9da9f201901c37237337c3e23e55365b461d077ce3cf0d0941c457f5b15314f1541be0f564864964a5123bf42a42d0b03bf000ce4cf1d0bce5cf2d0dce6cf3d0f57d4314323bf3bf00064b17917811c5120005845123bf2632ec2f0ce8d12ce7d1158a1794f935935c4f13bf00064d64f58728028149f58a0005036505870003bf0d72e256c4d04d434f3bf0002ae2ca4de56c00056c27a1794ac3bf3233bf00056c34fcf55eecf432b4ac56c0005ec56c58318232334250056c000244,
0x2bd2602e42ef48a1b42ad4cc4d534a26000056c2bd2becf54d4cf41b64a31ea4fe2bd0004cd4d01b634a8c58c44a33174f856c00064d8c364f22543d0000c23bf4566373780cf3c463463642b0cc45c3c801901c13937800043d3ce56456c42d0d445d37808405142f0a80cc45c0731803780000c70c944537805156c00063412256763604442c43d0000d00d2caf3d65681225640533780ca4400d33bf00045745d07a0844133780008079a1ac613c0720780791190b50b60a91190003784600d00d2caf0e01199a5aca9a3ac80c842f04d05837a01d01e3ac1190000c231f45613e6373780cf3c463463642b0cc45c3c801901c1393780004455671000cc56445c01a08337837800056710056401d01e56a0d445d07a3ac3780000d0caf10043d5640c801ab1c31f0006113f20b50b646007b07c45e0be40d13e13c0000170120f813c0a96113f246007b07c40f53a45e0be0cf40d13e3788009a69d39eb0513bf3c43d90260b043137237c42d536caacc8cf009404e373caccc9cf102c3a5,
0x2af0000b30b443128f000ba847b2030f80330342d98bc8be8bf8c01190670b50b60a93f246007b07c40f53a45e0be0cf3ca40d0444323c4122b1b9a69d39eb3a50730899a89d59ed9ab9d89f03a202202937b37c5360943e55b49ad9da9f2007f5b14f1bc1531541be8c20f564864964a28f2623bf2a819a64b27a1782af2c04fd2812924a30670004d96012922af4fd2af00043d37827a27b2bf1783bf4d42602812924a33bf00006c0a50d41a72ae2ca4cc5131ca1ea0e03576043bf0004cd4d02ae37800058011527a27b1784a72812604d42a82a960528f0001af1b44fd2600006110720780793780a90d00d2caf3ca5681223bf0e045e06704e05341341b41408d06700037937a0673c645902508408f3aa0670000c70c98423cb42f43104406241341b084caacf0841caccf184037c53e02f5ad61dcb0cf2cb2cf3cb51531bc1be1c114f1548c20f564864964a0672602a619c2a864b17a27a5fb6060ed56c3502364fe28f5180670004dd4f322156c0004d94ed2212bd00043d27a17a,
0x5ea31031149e59c00004d05837058b00083daabb222e70b00be0cf43143213e05d58b07207407741108201901c5b44d909e09b40f2e700040453406500e38040301e30c58b00058b2e704c04d43005553301e401f5007437d00e39c2e70002e707241109b40540f0892e70002e742f59c01901a38037d0573fd40483e83f42c0652e700059c58059e01c02139a59c00070645a09039801e3803e0f4e05d40406559e00045e09039739845901e02109b0c73803e05b4f4e09806541b59c00046059c58baa8b1eaaab2045658b000074077b8853208201905842f4d959c0002e758042f45c4d901901a0cb39a0213e058b00007308639c3fd05705c00e37458000005813e53283f83e3fd05737401c00ef7401e2e72e700045c70601c02139a4d9000610b1d07407741153205805c08200e3776d837101901c3bf0cf0b04314320485b409e70645c09b41b3bf00042f43004970645c09409b41b09e5b40c74593bf0000ae0b10b20d2caf4313d642f04d0585320770d337001a01e45d08f398,
0x29f50322f5135b30004ce5021ac28a2c92cd5031fc5135b200031049e5ee48410f1131621ac2cf4d01b15095ae0005ab27a27b17917a5ae25c7182b82bb5b128d5292403645005ab0004a130e3104ab4b52e25b100028928d4ff5af0004a7f6a30e4b32e02e24c05ae00064d64f2253105ee4841621ac3404cd5ab0003cf70602f3a33ae61802c38061506508439742cca2cd7d01ca4cdad03ca6cdcd055a61531c114f1be5ab2a919b2a62a84e92da2e02584dd3404f32342bb3415a34f42e860027b5ff3104965a30005aa0d70d9b865a059f5ab1762352865ee1b549e31b49825e5f15ab0006485abce0d08cded075025ab0005ab34734a4d45ef1b431b49818e3254fd5ab0004ce5021b41b528d31b49e18e50c5ab00059e2e87182b72b82bb34734b5a227a1791735a02586486072024fc5aa000b8659e59e0006806c9ca7cddd065e25a600031831b31c5245a30005a14964983105a200028928d5095a100027857c5a000030ec8459f00059c27827a27b17957c2e04a73103114bf59e,
0xc30cb5a30266ae6ca8049bc9e7a0061b6b06cc8060653804033ae9bf9e8a0102f44444f3e26b26ce9c19e9a036b36cf5b31531c114f1545ae41940f0f564864964a5ab64b17a1793be5a30005ab5b70d727827b17917a5a025c4ab28928d5b835d5fe3423445005ab0004ce4d45755b800064d64f5b731049e5ee48416218b1ac3544d05ec1b11fa4fb5b700065056e5b65b75ee18632558722d22f5115b70001ac35435d5031fa5115b70001fc32f5ec5ee1ac5b60006806c99c29eaa045e35b30001531541c114f0f564864964a5ae64b17917a3be5ae0005ab5ae0d727a27b17917a5b330e3105b52cd5fe3423445005ae0005b325c25e4be2a15b53405b25b30004d448a1691b11b64bf18b5285b50005b33404ce4d448a1621691b11b62b852618518b4b75b30005b24ce4d41b62b85145b30002c92cd5135b200064d5ae64f65056e5b225c5b35ae0005b225e5b55022b82bb5b35ee1ac4d15b300028a28d49b1fc4be5b50005b22b85b34985ee1ac28a2cd5031fc5135b200018629b,
0xcd7d0159c0d7cdad03cdcd0559f5cece0d08cded075025d000042c432f4e3da44fcd7d01b86cdad030d3cdcd0559c0d73de59f5cece0d08cded075025cf0005cd3545ce28928d31831cf904fc5ce0004985022b732534b4fb4fc18c5ce0004ce4d434a5cd0005645680c05cc0000c30c79a5acab00b0f9a3ac83d33de02cb03b1238039706509b1be40f42c432b05b145ab5ab00045e0840874590c30c79a5b00b0f9a339739807309b3d33de399b03b1240fb05b1402c38006542c432f4eca2cd7d01ca4cdad03ca6cdcd053e25a61531c114f1be5c61982a819b2a92a64e92da2e04dd3403414f42e85cb27a27b6055c600064b5be28a6051e464964a5cb0005ab27a27b17917317a5a00d72e06484a73102f647f4c06985c60005ab0d92e87185be31731b34634a5065ab0004964983105be000b8659e0d759f5ab2e45ae17649e31b4985ab000648b07b16649b06b1564a64d58764f5ae0005ab34f4d050331734a5025ab0004d45ee32034a49a50231b5ab00046008608b39939a45c530,
0x34ace0502cde5ce00031031149e5b70003804035cc02c09b40f4190845a20d75cf6ae6ca6b06cc6b26ce6b36cf5b73de5d06185ce25b48448a3101861ac5875a20000d3b8659f44f56e5b65d75d00005d03104845ce1625ce00065056e5ce18632f5871ab1ac49a4ce18b2bb5a15b82864ab5d00004985ee4841ac26a35d4d01b15d32bb5a15ce0000cb44f5b73d93e55ce02fcd7ce0d01d08618cdad03cdcd05b8659fcded075025b70000d35b76185b70003d93e502f618b8659f5ce5ce0005cf5d03de5d125b25c4825d561859f0d344f5d75cf000c8532b32c49e5d700002f48448a35d3da32b35a6055d50005d131059f4985ee61835d48426a5d32b72bb5a15d10004cf4e12b25d30006505d16180d37c244fb3b5d249849e28a332c855d100032b32f5135d200002f3da5d128928a28d5b835d35a5131fc32f48226a49e5031902305141b64d55d10004985022b832b32f4ab28449926a51348a35d5d100022531049e10f49c25b7182b72bb5a25a20000cb70602f44f618b860d33d9,
0x1312b84ce4d225b5e100024035d4d450014d5e00005135f40d72b82cc5a025c26c4cf5ab0005ab5a20d90db1546185df1766815ee3405ea68a6896876835a20006485de42c64906538064a02c64d64f3d92250d33105ee34044f35d35a4dd5df0002e8d24d267185bed28d2ad295de0005a21761e40f53a349e5ee6183405b710359c0d75cf5dc0651be42c5d025e4b32864be5a200038002c3de0d3c8544f5dc0000cb3545cf42c06538002c44f0d33d95cf00031b5d02e52e95025d15cf000648ce964964a64d64f5a20651be42c432f4ecd7d01b865b7cdacebd03cdccecd05ced2250d76526545ce5d85cf3cf3da02f3a3d1b18f1b5d1cd1dd1e5f125e5d545a0845da3973de7c232f5dcceecef5a12c84e165550c2845a20004ab5022b8d214e9d205dc00018e1b45015da0003545d55d500049e5d031bd08502d075d800018f3255f11701d45d150231b31c4b85d500034a34b4ef5d100049849e31b5d00001ac63e80450364080618664749e31b64250264434a4d06465cf0004d45cd,
0x60f0004b671829a2b72b851d6030004a727a53106542c2e8d24d265f6d285e10005e1b865ab3103114bf1dc5dc5645676110c0278c840d71692e93d60d345d7182bb2b74d35ab0002e059f5dc0005ab0651be42cf4ecd7d01d24cdad03d26cdcd05d285dc0c70d37c245d5f40840d75fa3a340f61109b39763e6406426446034d45cd34ace0cde50d5ab0001ac2cf5ff5111474e93425001b64f96474d06466030001fa2024fa5ff0002784b35fe1082b45112324b01d44f35fa0003d63e202f3a32785dc14d3de45a02608f3975dc00014d5cd5fa3253544fc51124014d0002e52e9ce0d08cded074f850d24014d4d43544ef14d0005f60d74aa4b431b5fa0004a1718d29d2a5f60005a059e0d75dc00040309b27a40f5dc0cb44f5ab22f2405004f91fa3554fc5ab00043261802f0653804035cc02c09b27ae7e40f4192783e55e0e7fe80e815e15ab3105f625e25c5a02e04bf1134be5e10005f60d7e82e837182b851f5f60004b45fe57c10f11326c2b25d34d55755f600033e3404d451f,
0x48448a31035d5ab28928a28d5ed1b251f14749d1d44c66200005fe2c635d5ee3104d25ab25b5a12bb4ce61f0004825e116961e00024c24d15757c64b5e15fe2c635d4b328a4ab25b4e860f00020f29932f5e61b22434b225b4aa5a15e1000ca2cd7d01ca4cdad03ca6cdcd055a65a600065050265265b65465a6575ab0001531c114f1462a919819b10117917317a3be14600000506208608c64b3715a21761e468100e68339a6876891010d90db15461868a5f43404a73411031e140338028a4980f249c52a18c10100049e0f510110353b6182a65ab0651be42c5d025e4a70d75fe2864be1010004035cc2a851351f60528428634026c3136081dc4a05ab00064964a5a20005a227b17917317a6485ab0d90db1543a3618cf62785e131031160306542ccebcecced2e87182bbcef34bcee50034a4ab25625852a4d62f61465ff14b4fc3474f335d3de1460003804035cc02c09b27acf857c256258419cf9cfe2e0cfb4c03014be28d44f0bfcfd3d96030f260f35a60535d6030004d26081b2,
0x5004fd57d14050211711700027b2912a249e18e49a26349f3bf0000ae0b10b20d2caf4313d642f0d32af15a3ff53302c2e745e45d07207461109e45ab8c00e01804b42e0b942b3cd6d83720222af00008408f3952e700001a01e53306239853207708f0914872af0008079a19ba9e69feac6afeb0d2af3bf2e758b14607407753205c08200e3773716d81460001460b00be0cf43205d3d940453400e06538053102c30c14600042f43014604c05540405cf5039c37400e14600037037952e05cca0cd5ce9cffd2237140400e5a35c658008b39939a5301466806c95a642c56406538053109b17502c40fc96ccecf66826d35a23d9c98cd0cf8c9acd1cf9c9ccd3cfbc9dcd4cfc6846d41d92dc2fd61e6856d568764d68964f24614600024c15815751e5fe2404b35e64ca32d36444f61e00020f29932f4945e61b224033644f4e951e35a51e00060f6856d568764d61e68964f61f1d92682466200e96225ab3104b218c5e61b22434c91d900028928d4936220006206180d3c8444f5d7620000,
0x28428631349f4be16f26326749a28e4b85d30006485a25d327827b17917a6280d72e02e24c03104a95d300064b64d64f11762a0d76282912a287c49e32b5ef1a749a6fa1d60ef5d35d300022531049e5ee19034035a10f4ddf7d62a0004b320a32b32d4b41811902a42f66352455016280002a249e31065015b15b00037406042e5850c762200039945a08f62000042b4319a69d39ebaa8f599a89d59edaaa0d34569ab9d89f00900923e541b45e6179ad9da9f202637237c04e6d807339b39c00e3a5f5b14f1533741541be1c10f56483bf5a2620cf10c4cf2cf33d161f64b4355a343364d64f6225700d725622531149e18e49f5700004b31f620a32c57026349f57000030e3133156506351f657d62200027817917a2f63be61f2562584d52d24d661f00042e5655a327817917a2f63be61f2562584d52d24d66200004b31f66352413445fe61f00064b64d64f1174870d725622531149e18e49f5a30004b31f632c4ab5ef1cd2d02d235b4f348700028428630e3133156502f65012452c4,
0x32d64949a28e32362d2f664a00010f181190f7d6353445fe64900062a6320d74b332b32d49e1811906352413445fe6370002842863133152f65f02635012d24d434f4d063200027b2912a264b49a64d2ed64f15b15b0006806c9e6ce9bec2cb56826d3cb2cb05a26846d4cac42d6286856d568764d68964f2462dc2ddc84b3bb865ab1815fd1b62d04b432b51f21051462800024d1581576285fe241f7e1d65e81964ca1b85e762800064b50664d31164f587631000210b8a1d64945e81942445e76280001541be1c114f5d30d86281e11e46811736834a768a6876895d30006485a262827827927b17917a2f63be62d2562584d52d24d66280004b04b320a25f2674fd2bc2c44d162d00064b64d62864f22530e62d25625862f2142a45ef2d249f1944d62f66280004a04be20a62f0004b320a32d62d5ef1b62d02d25fe33e3424dd23c50021450162d0001131811902f663524550162d0002042102912a287c5ef1b649a2ed42d4fe35b1314dd6280005d31771e11e417349e3104a70d7235,
0x57005106206343342cf4e3e083f01c83e3743fd0605700003ff404533bac021caacf0d093e0f745700cb62039c07315109045a57000000e3d162062207308308de67e96ebd39b41b45645753108f45e64a02837c3a5e69e98ebfe6ae99ec0e6be9aec15d342c4324339a69d39eb9a89d59ed9ab9d89f09ad9da9f2f5b14f1c11be1546621731e41e11776816836656876895ef19b6752352da4a768a62000028431349f60a16f6750002d035b6056650006485a266227b61f66200064b64d66264f1174870d72253115ef2d034135b4dd6620002102a287c5ef1a71b62d235b4f34f81de1f66066620003e58a50d342d64a00002837c6281be1c114f1545d342ed0bd0dd0f64a1e11e417317768168368768966119b19c60d2352da4a768a5d300028431331549f16f1dd60d60d0005ef2d02d260523c65e4b32562584d666100028428650c65e0006485a215b55a27827917917a2f63be62d2562584d52d24d664a00064b64d64f6370d82ed22530e64a25625855a29262f2a449f55a0004b3,
0x51264969b69c17927827a1784b36371b82c05a43234f955a00069c29c32b49e69c00060523669c4b362025649e18e49f69c0002842864be25869c2b22c04e72ec4e269c0005f065e1d62b44e769c00020421087c6974f32584e92b269b10b1785a43594fe2334fb69b00064d65e64f6556992db49c32b4b169b0004dd2256516536990002b42d24d44e91b46376970004ff5012386960003bf6762a82a964b27a60567600064967627a5a06371b46052d04d467600067649e5ef2d032b60567600029c6202846052bf2d04d41b44d02635f06760002ca35a4d464900000e3993d355a1771e11e468117368368768966119b19c60d2350d74a768a55a0006485a215b55a27817917a2f63be6374b31ff5a55a43425fe2d05fd55a0002562584d52d24d66370001812a466210820a5a41a84f75a500002e0c30c564b00e55a64d64f5a56370d82ed22530e30f64949a66120ad34d334cd33f49f1d65ed55a00011366220a32d6492562584c16490004b34be25866200029c2a44b32584be620000,
0x65231049e2a40fc2ec4ac5012926540006506526546520002846976970001b82442c06062f05001824d01a74f869b0005f065e1dd69724160669700008f09141b5386150b00cf3e542d432026cacd0b37ccb0d0dcb2d0fcb51531be1c114f1540f56485a25d339c3b100e37d08b3d345645715b5a564b17917a3be5d300067669b27817917a4b332b2f64b45a55a50006324b31ff32b32d49e1811904b01d34ab1604c069b0002e02e26371b41b82444f5676000089f5006045661d6765d300053207708f4046150cf62258500e39c060f5053200042f4310b057000055a07407753206208201901c3ff53301e3720946d8f744d942b55a000b1d1225700b00be0cf42d4314320638423ff404533021caad09d2bf6f0c33e5841cacd0bd2d84037237ccb0d0dd2fcb2d0fd31cb514f1be15455a07339b39c00e08308d08f45645741b3d3e67e96ebd6223a5155e69e98ebfe6ae99ec0e6be9aec15d355a00040145c6d806009009241b58561d1c108b45740555a39c3b21530f56485a2676399,
0xf7f1f632c5fd35b4e72285175a30002912a287c3bf0e85ef2d235b49a2624f35a300024d15855a4b35fe1f6f7e1ca4ab55a000b8a87c1ca4e92294e155a0001531541be1c114f0f53bf6485a25a327827917917a2f63be6374b332c4b025f4b418e4fd2bc4d01b62d05003425fe538000b1d07470b6d843308204a00e3773fd00083daabb2255a57010b53212238c01c02138005306543337d39a07442c83f83e0603fd10b000048049433532000f6f53238c43306538c000049055380f4e0655320003ff53301e021caad09f6ff740cb53210b07409445c10b000404b1d3803815d339b073f5045c06009009241b42e43043361d0c7538cac3e5cae37c399298457cb0cb2cb51c114f1531be1540f56485a251264910b65417927a2784b36372c01b869b3234f910b00064d65420121332364f2605ee3102252db58734e4d265400021065410b27827a17869b6375a43595fb2b46974b418e4af1d36062334fd10b0001252a44ff69700064d64f65429c32b49e65400069b6376975fb2b4655
]
private def chunks_g0_3 : List Nat := [
0x3996d809152e08b41b3fd000372531073853f5085514042e00e060f5214000012402c3e50d345d07409e40145ab8c00e1400186d842b06042e0b912400037237706085342e8551400003e0f7442b3fd53842e433b85cacb833726d807307408308d37c3953a540441b45d5a92740d34563e53cecb0cb2cb514f5851be1541531c10f56483bf5a214012467664b17917a3be1240004b332c32d4b41244b025f4ad3232f63be62d12400027828428630e31331564b2f643564d50050164f65014057d1f64f714000004f401f5007408308d39b3a553140441b45645d5a9c96ccecf62740d300e3ce3d937437ec98cd0cf8c9acd1cf9c9ccd3cfb5386806c9c9dcd4cfc6826d35a26846d45a32fa2fb1cb6546856d55d36971d51da11a3335fd3614c32284c853800048c49249411a11a0005feadb2d05eff7d1906970002042102a287c5d31da5ef1b64e12284fe5d300024d1585d35fe2412d05fd1905e86540002102a25e85fd1b65d300055a6856d568764d68964f2462dd5a34871d51daf7e,
0x1171771e11e46811736836656876895ef19b6752350d74a768a1170006485a211762f48764b17917a3be11700048727917917a2f66374b332b32c4b025f4b40d84ad2924fd2bcf7948700064d4870d72e02e264f6371b81ba2253115ef3414df48700020421027b2912a287c64b49a2635ef1b62d235b4fe2284f31cd2584e92b24ec62f00042d432cacd0bcb0d0dcb2d0fcb51541be1c114f5a91771e11e417368168368768966119b19c60d2352da4a768a5a90006485a215b11729764b17917a3be5a900029727917917a2f663762d29700064d64f29725625862f2a466120a49f2970004b31f620a4ab1ca5a92b22b462d2975012970005fe9d75ab2d010f5ef5a900027864b64d11764f1170003b145e02c0cf3e55a3000399401f526d80823fd09152eb1d06041b42e61db85089b8339c37c02f3fd00000d00e2740834016d837106042e0c345c09209441b39c0895380004310b045e12453800e2740834016d842b45a3710b942e0601240003fd07408352eb1d27402f04e37e538000,
0x68a5ea5330005d75b75380002a919819b1011010006485a23be5330d90db5df27827a27b17917af6a6035330007c2b3bb8653353827a27bc8559fe8251fe835330005b75d25d733249e53800064b17917a3be3be00027830e64b5d732f33249e5330000223790554300be0cf3d93fd0003ff533858b812e78571405383fd074083b1d52e27404e37d37e02c02f3e50cf64a45d14000015a3ff533858b81caad092e78571401245383fd07307439bb1d08308d40452e27441b04e37437e02f5a355a02c3e50cf64a45d1240003a5f6ff740cb45645756664a028e67e96ebde69e98ebfe6ae99ec0e6be9aec155a42e433cacd0bcb0d0dcb2d0fcb51541be1c114f5a91771e11e417368168368768966119b19c60d2352da4a768a55a0006485a215b5a929764b17917a3be5a900027830e64b64d6322dc64f5ea6505a90005a91176806c9e6ce9bec26826d35a26846d44876856d568764d68964f2462dc2dd59fb3b5ab1f51f65fb1cb5d351d23651f55a00055a6542fa4870001541be1c114f,
0x3de4b30c745925e4be2861010000c34591015eeb865cf10100002202952f08308470645a3fd000372376380531073bb0cae0255a94303fd05530c3995300820603775331d91d90000be0cf3d95a900037952e5cc089ca0cd5cffd22e67e7ee96ebd1d91d900008f0917d2060419533000408c96cf6d1be69e7fe98ebfc98d1ce6ae80e99ec0c9ad1de6be81e9aec1c9cd1e5a902f3ae61809b0b04300604195d544f0c03d90c74595336806c9e6ce9bec26826d35a26846d43be53868564d1d92dc68764f68968a2251d90000d38a53d93de459cd7d01d245a61531c1cdad03d2614fcdcd05d285d51761731015ee3405d72dd0db5aa5d500049e5b75cf5d70006485a23be14d0d90db5aa5d5000b865d527827b17917a14d3103115dc4bf14d0005b75ce5d81b55d55d50003e564a0c70cf42d42e45906045d44f0cb45c5336806c9c9dd1fe9b6826d35a26846d43be53868564d1d92dc68764f68968a2255a900024d61e5380001531c114f5331761e46811731016836875ee5380d9340689,
0x2205011d90000cc0cd42bf591460001243805670650cf3c841c00e39c07345c09b14000001a01d01e39d56a0d439800e45758f08312400042c4320d4f5910b000caf31f12210100061001728f1462af10b1245701405321d90530654320b043337052eca0cd5ce9cffd22379f4e42ccd7cebd01d24cdacecd03d263fdcdccedd05d285a614f1be1c115310108308652f0264590c30c73de01700039939a53008250306037110108409141910100052f02661b10110100008708b45e5030004085033d63de3e20b94595ce1761e11e46811736836876891010d94a768a1010006485a23be14d0d92e85de27827b71817934734b4fc2021086625ce0000c74595031761e11e46811736836871010d96894a768a503000648d24d265a2d283be5030d92e85de27827b71817917a2bb34bcefcee5f63105001ae4ab2584b51654d15030007c2b8650327827b1795335f40d75fa503000310311c840d72564bf4dd2e95cd4cc34a14b4d55330005b75ce5d81861ac50350300049e5b75d04a70d7101,
0x1ed5e724448b49517f4574911d33395e806e0006506525df17f1825fa4c22444c31d349121329e57d6030001a51a84fc5fa00048b2846555ab5df0001d22fb5ce5d75cf1ed49120131f5d80000e45d82ca2cc4d50e40005de5021a51a74c72b24e55de00017f1814af4b92845de0001ed68b49f68d1132a24a00e462068f0e40006506525d85ef2d02d25d52584f35d800018129c2a22a45021a85132414be3063084ca5d800049f5ef2842d04e96555d50000710730780b30c324a24c24d1571565ce5d75a064d4705e215f64f5cf1ed31f2013395d52ff4911dd06f5e936606f0001a51a84c65d70003fd5cf1ed4f731f2012b22cc5e41af4e92d04ea5d50005026505cf00017f1824905ce0001a51a71a84ef3fd0004f74f824431f000cddcdfce05e2ce1ce22af0000330350570b80d41531541bc1be1c114f0f56484405a25126491d95a06372202444dd2d04d434f4de2f04cd1d900064d64f2251ed1d929c2a22a46052412d04d435f4be3085012204de1d900049e5ef2d02d23314dd,
0xb8659c20100038c044051f4e1d900040f53a0891d940545713e9a69d39eb9a89d59ed9ab9d89f006f3e59ad9da9f2f5b1bc14f15314614600040d38c09009841c53653c05c1d900004404d37b37c536b911541be0f56485a251210027a1791785fa12414053c1c14a720410b15d1604a61460003bf1011400001ea1ee10b1ca1cd4bc1240004cc4ce1af21d4fb10b0004a72624a32922604ce15d1604a610100064d64f2251ea1ee0a85b80e417f18149e18e2601000004985eb22c5da0e40001ca1cd49d0a800064d98f64f2250810000b60c228f61107206e3c456458d0cf10006f59300e45d2e708741305142f0cc0a858f07308618006e0000c90d342d06f000aabb2210114610b124044f573803815670cf56b5911400653c801901c00e39c39d5930730d405d43156a44245c56506009b41b09854a1d96806c96825a268451206f68564d68764f6892461c35d80811ed06e5e724449f1810e41da48b15d5e820149106e00060315d1605ce5d75cf08100006e0810890a40be0e915f603,
0x22622c6c05f16bf1cd4d035749818950932a5fa1400001fe54a1b43b217f5eb1cd49b4f72921fe0001821945eb1cd5052c04cd2214d154a0001fe1af2601104fc3594fb3b20004ce4d41cd3616ad49b6ac1fe4f81fe0001241f629c29e32432d49f5fa16f5eb15d4b81400004be6651cd4d41b44d50e417f2564b32842601240005ea22521522164f64d5a21761e14a75ee1b42624971f32924961cd4d122650510b00004413e37b37c42c43243306f0601541be3e53b21530f56485a251210027a1791785fa1241406191c14a720410b15d1604a610000027b1404a76130c41c144e1400000680890a50bf3b26176340900980cb63644e5915b46131c198a63898b98e63954a2ed59c27827a17917817364811c5faf793525d81ea1ee66221063563c63b4cc21d4fe3b20004a34a720432357d21d4fe5d800098f59c64b1985a21e11e44a759c0005ea0812153415ef1775a259c00054a27a17917817364811c5fab3bb8671815d1605f33114b854a0005b720164b1985a21e11e44a754a000,
0x1b44d51240001011c14a727b59157071815d1604a610100044e6190c40cb27b57010158e10100010b2a62a864b19819a5a21761df1e168168368768968c68e12405c37c1540f510b00044e56b5f36190c40cb2a942f57058e1243014a83332f531532651b3611314f112400049e3bf33351f4a868f2e212400010b37c1540f56485a264d08164f98e98b2251ee98a5911241c144e0c461326214022c1a74d46716c01b46706bf49818e50c10b0001401b41fe1cd6ad49b6ac2924f71400004cc5eb13418149e5da1fe0004ce4d45ee1111cd2ca6ad6ac2bd2c050514000014029c2a212412400049e5ef1111891a72ca2d056c2601cd4ce14000005ca16a7944e6190c40cb42f57058ea18a7aa1aa7b10b1df1ee648a1ca7c1402f51fe292a1ea7da1da7e4cd22150c1b44d213210b0001fe35722622c4fa1fe0004cc4ce5eb17f2212605da11049c3570001c81cd49b1fe0005ea22510b21522129164f49764d1c82634961f95a21765ee1b45072264cf10b0003bf10b1df1ee6481402621fe,
0x42c0443815cf1ed4f71011c31b45041894911010001791784902bd00064d64f5cf1ed4f71b42202442cc5041894911dd4de1010001bc14f1003803811531be1011000000d306f05d4321470003e510105d37c1540f56485a25122bd27827a1791785fa1472f51ed2604d44ce15d1604b818110f4f72b231f10c51d51f1491010005f32f52205851c14a710c4a81dd4cf15d1604a62f50002ca35c4d44fc1471470005f32202212f52144a81dd1de4d62f500060710b1de2134a82f500064d08164f98e98b2251ed98a5911401b42202442cc4d45ee1122d04de1dd4dd1c15854a01de2bd0005f014016f1a54fd17f1893fd15d4981400004f75f016f17f1811822604ce15d4b814000022022150110b00001c42c43243304e66a6a76b966c6a86bb66e6aa6bd10b27827a17917817364811c5fa1011ee2bd46b61905c5b457037c1541401b4c8463710100009827b6152bd4ce1400dd1cd4be2bd0001af2601104fc3594fb2bd0004ce4d415d1603616ad6ac4b83334f81400005a06652564d4,
0x1460005a8f6f0200b00be37c43213e05d41914600046011210039a39d30c10101a39b0860964566160be02861b0655a841b0981010000c045615108611200010039839a30c08609639b4560be72308f7224105a801d12237e05710100001e021f6f1000000d0caf3bd01a01e45d30c39b39808f0e900001901c00e39c39d01e073caff6ff741d915109b41b41c089457146c961473e51006806c92bd42bf4e04438105d37c6825a268451210168564d68764f6892461c398c98b98a5910986150e90e80e80000e81661121ed49149517f11348b15f49f0e800065065211215f5df17f1824915e41a521329e4c224457d1120005dec9dc9cc9ac985652ed1125025df1603fd11200017f1815ce2f749a11648f1120003331ed5e71b45ee18911249115d4950e92f518148b0e900065065230115f5df17f1825fa4c24ce1b43330002f51815021a74d44d51b430100049e49f18e2f50009a69d39eb9a89d59ed9ab9d89f09ad9da9f2f5b2bd00024c1571565ce5d72bd64d5e263a64f639638636,
0x1a732853f57f6f02002837e38315304e1662940604330440655705510985a80cf3de42e0c316600015d0be83f85e8735a883e85f87408f09841009653b5516180654338608754597348550b97333de0c785757016627927b17317a6488592781a52a72a92a651c1660001a51ea1ee3332e83571a41a94ff21d4fa85c85b4cd1a50004cc4ce1b521d4ff3570003331a41a9f7985b4fa85c3330003334cc4ce1b521d4ff33300015c863862f791ae4f83330003331a50dd2e84ce8774a18761a50004d41a534a1a50002c32cd48833e51c3330004ce4d434136086386250d1a500098f1662a964b19819c5a21761e11a50dd2e849617e31b31c4971654a729949c26a2151a434a34b5231660004eb4ec2ce21500049e5d015c2e931b332f6126849718849c29a17f1a434a34b4ee1a50005215222ce17f0005ea0812153415a21765ee1ac1662e849617e31b506166000f795d015c16600042b42c06541c55108d09609845945e0cf0c33de15d00039761608308d08f14601d12237e04e294410,
0xcb37d3c83d361506098a58598b1c198e42e1241240002a62a72a964b27827951c1d300008127827917a12430f3101a51b463762d1240004d41b64fe6092f033f34e4cd1a50004a54a71d325f32d5a434235935c4a92e02f74e24f135212400001e0213571be1d912439739b39c09009241b41c1a91541553a508b4571473e51171530f56483bf5a23be1a56e904e37f1c137d04413e4336eb6ed1fe61f3d30c456511700042bf4e04405d0cb37d3d30605851c142e5a51a50003816171a50440cb3c83d342c43243304e37f11711700007309b39941b41c0891a51a91531544570983a21473e50f56485a23b233304e6e937d37f0441c161413e4324336eb6ed0c46133bf1fe27a1241240002a62a82a964b27827a27b51f3b200064d64f2251ea1ee0a85b80e41fe6ef6f01fe00037b38013e35700042bf4e04405d0cb37b37d3c83d30601be98a58561d98b1c198e0816765a033300037c2941a90003816170440cb13e37b42c61404e1a500010039a39d30c39b5906161be98a98b98e146,
0x5f52f000045d61513e64a21500009841361804c0d36b0b5813e38042b42c4304576b2b590cb1be45980f0966b381081158f98a98b98e2f72a919819b19c17f1735a23be17f00064b98f5a22151761e14a70dd26830349c28929a5be15c49718817f1a44da3414ee17f00033233548225b26826a49617e4971652151a45103415232150002f71761df1735ea5ee3402f70006485a208127b17917a1170dd2f01ed1ee1241a41a810b4f96b56b64cd2f700071812415c1240004a71ff20a4a51ce1d41241a42bb4d12f00007188148134f74f81ae2204cd1240007c2b3bb864dd3031173103114bf1170005135d232c4bf11700011739839a39d30c09009239b0834570aa01d12213e1a94190aa0003a53571be0aa02037c1a941913e0aa0003b11d941b41c54f0aa1531541473e50f56483bf5a21d312404e66a6e937d37f66c6eb0441c166e6ed1754324331fe27817a2f01ba6372414355653445fe0aa0002f01ea1ee4fe6621f62284f82f00004a71f64a14f86706712f000042bf4e04405d,
0x5e61a81b81dd4c229400008908b1552150003e52150cf16600009209b39714600010039a30c39b5901460aa0001bc14f1660c00aa01a6ae6fcb5b0a739a39d02813813e15c45717f1473e502037e29406042e0a700041041c05105338017f00008308645915c00008d09645913e0008a5f5942b0c30c73de1380000211d90a741b41c1240263e50cf1474575030a70003816170440cb42c433060f591473e502861407339c12400009209b73239b39cb5a0283e50cf2150984136b06fd13e37d3803817331531be6b26fe73445909642f4305670cb04c42c6b36ff58f98a98b98e17f0a70a70000310340570650760a70ae154bac0f564841c5a21123be08127b17917a1244571381ed1ee31010b15c1a74d42cf2ce5010a70004cc15c1604bf4cd1812304f715c0001383033044a91380004a71ff20a32b4a51ce1381a41a74d43404cd1380007181604a44a94bf1812e270170013813800080f8108112f01ed1241a41a71a84d04f96b56b61240002f03034a91654a41fd1241a71a84d4340,
0x46009e11253bf6f01d0aa0000e80e91010a76806c9cb56825a284f6840aa01a73285386487d15d0c012407339c0281380fa15c4572bd42b0cb17f3de1470a700039939a0211d915f41b41c09816602612412400009109b39c0281381660984139ba9e69fe9bc9e7a009bf9e8a019c19e9a035b315f000f6f10002039a39d30c02837e39b61604e15d83f84883e84c84a15d00042b15d05706042e0c30c73de15d00008d13e73485586587e73385786687f8598678800fa0fa0000aa1460c015f39839a0900832bdf4e0444191a901d2940aa00001e0211d941b41c1a92943990982152bd42b0cb15f68564b58f98a98b98c98e08115f00015715f15f000073397083caa2bdf4e04405d37dcb2060cb0cac42e29400039935709824d3a216621524a457ccecf62bd42b42c14704405d0cb37dcb2060cb061d3d358542ecd0cf8cd1cf9cd3cfbcd4cfccaccaa39724c3b25a02f72f02a22105fd15f29432d1945fb23c50b15f0002ca2d04e92f70004b35fe62029e2d032d5e61b850b2f0000494,
0x8442f4300c73da0c0f4e56406537bc98cd0cf8c9acd1cf905cc9ccd3cfb61c45958e98a98b0d36185d615d6806c9c9dcd4cfc6825a26845120e398c68598e0810e300024c1571560e31661cf1a932d5fb35c4c622d4c40e300048d4901fa1a90004b35fe24032d5e616600020f3365e624035c4940e34e90e30002993354905e61b22022434ff15f0001531541bc1c114f98e0f56485a251208127827a17911232f33613848925b7182b72bb4aa5af15d0002e02e24c01380002b22b450112400010125c26c7182b72bb5af4a11ed4b61120004a76621ee1010000e90bb0cb42b0e9000b550e837bb5604c04d41435702c0555a94300fa0003790293da7060b942b0e90000b50d00d261107256839c0730890e837937a022b1c0c842f0620aa09b41b0aa00004e0534140e80003cfc820c845d61c42f2e704441504e37a0570624130aa0006346686a56b76e772080e83d84685d872aabb22bac0a70720740774116110b508201901c53c0aa09409b40f09e5360585b40cf45942f0c70a7000,
0x5806241335700033341b06206541542f4300b20c758f06041908445935235727b32f15d42d49e3323330001011ff20927a2f035435d4fc23b6021d456c35700027828664d2f01ac35435e64f22510d5014fd1343254841624cd35200009115645933341306242d42e42f30c7c234e27a27b10133300064d2f02c92cf64f4f369925865541634e00005842f43030c33327a27b1013330002942f02c935d10128a29b56c25e49833300027828664d2f02cf35e64f22510d50130c0004d45ee48a1621861b11b649a18b1904fe2f000032f5b61624842940005ee48a16218625b5b818b49a1a900027b4825b616215d0000c873442f7330624131560003cfc820c845d42f2e73970733990980e837a0580624130e300000e274b570aa0e307207441108940f40a09b45c1560228403790fa04c40884142e8420aa0000e904c04e37b15600039c39d0730890e30223790fa43304438102c5a94300e300004f0554140fa0000fa37937a0e902945c09b40f41b072c96ccecf606238c02c5a93e545a,
0x10128a55b2564ab4da00032f48226a4985ee35ed2ad294cf4da0007c246b66228a29e1245fe2585f12bb51748800032f33249e46b0002782844155ee32f46b2e84ce2b7ce24d226ace1cde55b4150007c234e46b00035435e65e2bb4fd3184f74150004d45cd25b34ace04d2cde2c852234e0003ae15639653e04406541b42f4300910c74139ba9e69fe4599bc9e7a009bf9e8a019c19e9a035b31531bc1be1c114f1540f56485a23b230c33327a27b1011560002f034e2cd33300063eca0cd5cff5a61531541bc1be1c114f0f56485a23b233315641b06206541542f4300b20c758f59306f6406417d317545915d43510127a28a64d2091ff64f2251ee1a935e3544fc34b5eb25b4844fd33015600027828664d1a91ac35435e64f22510d5014fd1343254841624cd43500009115635742f4300b245959306f43544e27a27b10115600029410128a29b5ee2c935d49825e56c44e00027828664d29464f22510d3fd5ee29b3bd25e4be4350002cf35e5013fd00048a5b816218518b49a3bd000,
0x48b49149511811800052353b29a33050852300035435e4c754a0001b12c84d553b00049149f5e718b2c832535e5085230002102993325ef1b11b64fe52100051b4ee2683002f035435e4843304354ee0005211682e84ee29a33049c4ee0005224ee6551241ee6524ee0004ce4d25ee2c83253474fd5220007c22f035435e4353304845d026a2e54f052100048246b16851b0002842865e924349526a305f6c5e651000024a24c24d1581573095a041522e5e64944b321429e3281244150002842861243284ca24124565e2cc4e94150001531bc1be1c114f5023521df1e11e44a73520006485a264b41539641005c06037e4400d315445d46b2f035435e35210129e4353520004fd5f026a325484435000cd5d22cd7d24cdad26cdcd2841515443541500027827a27b10150200064d4354da64f2251011ee29e4884401751241a94ee43500035d35e5f05fe2564ee00029446b5d44da0003524355931750d344043500037e6180604194154da27a27b10141500064d64f2251ee4882e84da,
0xf56485a211827a27b1793522a82a919b3b261140a64c64e3fd1ee30e52951f23412b4fc10950048b0005136503fd0001561ee31033348a1694bf18b608f903520002c92cd2cf5293330004a75f625c15600064b0811180000b50d00d2caf6110723d65680e3732bb002511807339b5900b243142f0d345d2e709835737a37f04e0e300039939a1185900b242f4310d345d2e70980e837a35711800011808909839645d45e0c90d306f43156a9ba9e69febaf9bc9e7a00bad9bf9e8a019c19e9a035b31bc1be14f15415604e37f04d43017509b1c15475023331df1e11e44a71180006485a264b64d64f2251ed1ee10b3fd30c5ef29c2a24d426e4be3330002ca2d04dd30c00037937a0581531c11754300f56485025a23b230c3331560000e837937a56415609b41b06242f4300b20c758f11808fbad45dbaf06f1180004593526806c96825a23b22afcdccda684cd7cd539641005c06037e4400d345d41568564d68764f6892461c45104ee2f22fe54a5231682e816d11829a493214492118,
0xc30cb70644f58e98a98b48b3d952327a27b1791736485a25a401668268468524c24d15768668859c1c42da57c57d0160004a768a59c0000160331531541bc1c114f59c2a82a964c19b3b261164e3fd1ee30e5292344fc10951f12b50001600048a59c16959c0003403331ee5b25a400059c25c7182b82bb3641912a14bf59c00052933322f3633645b818b5ff4f52f34b83640004a7f6a1ee4bf18b4be33325e5b859c0004916806c95a264b64d64f52398c98e11852300024c24d15754a52316816ef6b5e618c19549352300026e2f254a1955e91b92344c654a0004905e61b92025e954a00052354a1c42da98d98f57d6524b328a6555ab5230003133155e61b94940e15e920249057d0004ee54a51054a00032f3354bf5231915230001ed1ee31010b52318cf9054a2c935d4dd54a0004f45081b154a0004bf5e618bf905230004a765228a6555ab51000030e3135e66503635f44ee0001531541bc14f98e0f56481185a2491000016033035073089d245a61531541bc1c1d2614fd2898e,
0x5a615f00058f2110c321100037e3ae61809b41041908f5a698a98b98e98f1185b61761e45cb2a82a919819b5f43403415be5a60002a65aa0c74595be0db4f42e04ea5be0005ea5ee3405cb0003d93de0c34595aa2a82a95be0db25c5d05aa00056c5cb25e5be0005aa2010db5aa0006485a25b600058e58f0c35a600024a24c24d14f1576806c9e9bec25a264b2afcdccda5a564d64f2740c721115f39641009b45c70602f15f00003215f56d0c04320d344f15f0003c658f0cb21100098a98b5b641941b0844595be21161415f4b35fe28a3635e618c2c64ab25b5e515f00051e15f0e115f00070616c5a65fe22f2405e62111954c40f94952110005e14b35fe28a2c635d4ab25b4e85be00009b41645c4600cb70644f5234145b65fc29b29f4b35b600026e2dc5a64b328a29b5101ee5e92bb5045b60001fc20f5e61b924248d1d04cb5a60003d93e502fcd7cd52742740003ae6182af09bcdc41041941bcdacd5cd73d90d361c5385a50003a340a40f53509109bca0cd5cffd2245c46061b,
0x5980c03a7caacab3ce0933d05bd0d35bd0000035cc0030000025cc0020006300010010008a7b5cdee60e5cc0003a008308d39e5bf0005bf6215b10000c40c93d3352000030033004623626b3015f00037b05805c38042f43002c0fa21137998a5cc98be96ebd01639708f091175016000016e98ebfe99ec0e9aec115f27a27b1791732786485b65a698c3b26853526826840160001531c111215435239641009b45c70602f352000033cbfce9d22001cc13520c7cc25b1419084cc445910125c7182b82b72bb5af4a14ab2e0310cc6cc751d18b4bf35200009b45c4607061015a425c4d448a1697182b81b75b128d5b852922f1164fa5b10004a14ab1ee25831060836360c5b10003d93de3e50c00c3cebd2444fcecd26cedd2835241908445910125c718cef34b347cee4fc1095b135200009b3524603520003ae61809b410419d222e75be0c70d344ff4e4591121120003d93de0c3d24459d26d281010db1563103115dc4bf5be00024a24c24d5a05a600015f98c98e1185b66801531c1491,
0x135530395521290004060010020c44580913cf0cb5994770000010025d404a04b1290775d70984770895940be0c2433c8245d1290000010020035980c03cd3ce0cf4770cb4770000013a13a80915d700000100200339f3a70893a13a808409b1290135530395521290007020010020035d20775ce00e39f59b4110cf0893a159a0840d34775d44290c038403643b5d40006d800143b0bb0cb3cd5d40005ca001002003c82b1d0c20d43ce3d00c95d20000010033a33a40825ce09845d0be0cf3ce5ce000001002f54b1dc825ce0000730010025bf5bf0007da8438c6a06aee0010037dc7de4837df03a03b39448039f59ba0eca0a0dca13d00d341f5b10005cc00100200315ff4d7da84370370570748370970a70c5b15cec97c9670f15f0005cc001002003393462af6af537c37b03c05256437a0b90ba0614415ce0008c6001002003a05aed15f7da843703705a06aee70748370970a70c2765b103b5ceca0a0ea0dca13cd3ce0c741f3d00d315f0007158c622b5ce00060e0010020033a0,
0xf802b24fd1b05295710004b457132c33452957100032f3324b45c90005c810c32f3325b02ff46f4fc2c3500224f8652a5b00004b04b31f625a4ab5c800010c32f3324b430246f4fc2c35002245fc5b000035c3633664f346f0000010020033fc46f08f0980c00c24303cf3d40130b95c75450573ff0513853fc0000393575450000010033cd3ce5975c70570c742a46f00000100200346f0874570c00c24304334713cf3d40130b93aa5c70570900c809b3ff6170380513fc3fc00000100200346f4570c00c24304713cf3d40130b93aa5c705709009bf763fc0513ff46f0000848a7001bd146f4710c0f4e6d83cd5975c70573fe46f0000be0cf0010033ce54100045d00100308446f00e54542a5410395c80c73cd3d5013bd4bd338546f00000359946f5c705742a5410390c73e15b001309b55346f0000010025973d80b90bb3cf5990000c30cb0010023cf597000001002003c82b1d0c20d43d00c93ce4770000010020035bf1295c904845b47739f59b3a70893a13a859a0840ce09b597,
0x1030005eaf536dd19f4f311c0001be8a711c61b3c102d2782791735b627b1d35c80dc0dd5d45de02d00001302a02d0300330680720730960a40ab0b30bf0c70d38a75df1e01e10a017461c3b042a4571040dc2ff11c4b320c2a63c15ea19e19f2994b125b4964d65570f902d0005b664b64d64f22517c17d5712662ff5f119f1b01b94a016f4dc5df0000010033d138a01326d0008a711c5d81e01e11741040dc26d2ff20c2a62b25ea19f4d611c0005b664b64d64f22517d5710dc26d2ff5f135f3624a02a050a32c3324be5d80005715de5d832b32c5ee35f5f130249e5710000dd3037c2b3b5da52932b32c32d4bf5de00035f3623664f45da0004be3027c2b3b6055d80006806c9ad2ae1aec5e25d7000f801040dd2a646b5d45d71040005ea7c2b3b19f5295d70003313344b45d40004b320c1042a646b3025ee35a35d35f4f310400049849c25b5b000032f46b3025ee35f5f15710002782796858a717917364811c57168268411c0001bd1be5b00dc0dd3037c2b3b5c95712a032b331,
0x2f92fa5d420c5da5e13fc0001410dc1bf4b04b354e1c025a32c0f64ab1f34ad5df0001230dd5de5d41410004b016725a4ab46f1f34fc2b64ce4f91411230001030da0db2fb46b5d85da20c5e12a62a952935a35b4ea1030001030dc1bf2ff54e1c01042a664b5b61e0f861e35fd10300010417d5f13625ef32c3324be10400040212303754e11c00004b02d41a5f311c61b5df0da0db2fb46b5d85da20c5e12a62a952935a35b4ea02d0008a75df1030dc2662ff1741042a62a72a94e65df0008a757164b5b61e01741031030005713315d80dd3025ee35a35d35f4f357100027827927bb5d1791736485596035f30db2fb5d45da20c5e15f30000dc2664b06030005e70dd5de5d45f30004b016725a46f4fc2b62c34ce5e700011c0da0db2fb46b5d85da20c5e12a62a952935a35b4ea11c0007c2b3b5295e100033133449e5d800032b32c32d4bf20c0008a75d81e01741030dc2662ff1042a62a72a94e611c0005ea19f5f133133411c10400010410210349e0dd30211c2a62a95fc35a4e9,
0x4c0560573843fc0000010021293fc47707445b5973cdf600b93cf12900045f0010020035d25f33d60bf3d70b20b3b1d47700000100354138a3fc0720740775ce00e39f59b5f35033a159945a0843fc0006fbf5547745d0903fc0000b30c20013cd38a0004304330010030b20d2f9401338a3fc60761703838504d0513ff08f09055309000009b00354508408f3aa6070000036070985525450503855450000033aa5530895456070000020035ac6160366d800e6173850580623ff0910923af3fc0000730020035ac61603600e61708d38a04e3850580623ff38a0000010020031290726fbf553fc45f5d25f33d60bf3d76071290000cb0d100100343245b0370390733d343800e4032160573fe6070000c90d30013d05f30000010033ce0c90d33d05d20008a70010020035d247754145d3fc0734710c00d2f4e4333cd457acbaddae73ce597084087086139acdadeae80c742a3d005705c3acacfadfae9ad1ae0aeb26d5d71bd15014f02d11c1032781736485b627917927b1d35df2fb,
0x1e31f75b664d64f2255b010f6320004a74b317c1e050c19e1ad5076474cd64663600029932f49e1f75b063400062116730663062628429a2a04b02885b063200050c62662600019f1b03664dc6300002c82ce5ee2954d226a4ba6260004be5f132b35f5ee6210008a761961e27827927b1736485b61d36035e70dd5d45de61f0004b300d0035c832d5e738e5e700060d0dc2662ff50a2a62a72a94e661e00061e331334f536dd4f335f36250a50a0005f135f36261e4be32b32c50a61e00032f33250a61e0000da0db2fb5da20c61927827b1785d45595e161900046b5d85e12a62a952935a35b4ea6190005712a62a964b5b61e0f8032b32c60d0dd49e60d0004e9f9210235a5fc60d00004a0d140200303755461858202d607000001002003129abfabe5bf5995ce07745b41139f08200e0894773a10944003fc42a0af42e04b04f05f3841290004000fb03940000045f0b70b8b1d5ce0000b50b6001003b1d53240108200e3fc3ff09445c47742e04b04f05f3845990000b90c30c43d8477,
0x55917c00013f17c1d126817c00017d18a3313376320f04a663b0005f117c16725b1d16322951114a51d100049849e1f763200050c62661b63a1d100063d10427827927b1736485596035e726830313f1271d117d3374a610400016116725a4d34d11aa7d87d91434ac4ad1f74aa4fd1271270004ae4af20d10f4a632d12650163661b4a81d119e1ad4cd1d10006320dc2662ff46f0142a62a72a94e610400001409810463b17d18a22561864f64d5b61e04af1e30140005f163d19f1b035f5ea1744db2c664863b4be29932f50863b00032b32d4fc50811018449b4a00f963b00063463264b5b61e01e349e29555963200063226830313f17c17d33149e2251e364f64d5b66320005f163916761b63a50c17c63b49e2251e364f64d5b617c0001112954a61141264ae63b00019e1ad63d5075ea4cd17464664763a00063663850c63900019f35f63025a4d413f4cc13f00028429a2a04b26380002c82ce4d263600063217d33149e2251e364f64d5b663200062163216730661b63063632b49e,
0x61b2c84d250910f35a35d49e32b5291430001264a51842884964971c81260000da63d1746481261842885072267ac7ad5eb25b49a1ad10f50c5091431260004b010d1f150163a61b2c84ff10f2895ef22a23e4f812600063d60d0ff43264b1c05b61e01746345591842884964971c80ff00000d0035714321c03a66340ff26830313f12633149e17d2251e364f64d5b60ff0005f119e16750c1ad1141842884964971c81260004a61141264ae11400010d1101114b21ad00063a61b2b22c84d214b4e719e0000ff17d18a33163225a4a50ff00063d62116730613f0ff1842885072262315eb1c849749a20d1746484f80ff0004a54b00ff10d4ba50ca9263a61ba9126a2c84d235a4e70ff00063d00d60761f4320371c054d1040da2fb17c27827927b1736485b61d313f1d126818733133717d4b41f74a625a4aa17c00019e50163861b1874fa2262317ac7ad4ad1f720d4f818700063661b19e1ad4fa6476464cd19e0004b00f01614ab1f31f74ad1d100063463b17c64b5b61e01e349e295,
0xf94971841f360329949625b4ae12a0008a700d0035712a72a964b5b61e068117468368768968c68e69169413f1324b31e138e12a12a0000dd3035d85da20c52912e35a35b4f41320005fe13212a12a00029932f48225b6955b013f0004a75f419f32b32c32d49e3024f360c18a35b52413200063da8e00117c3b411c127a8fa900f627827917327b6481795b61d31230dc1bf54e1c04b016125a4ab1f31f74ad11c0001230db2fb61943213f1d126814116116725a4d31264d11aa7d87d94a41321ad4fd1230004a64ae4af10f141000002003f753a654e1270001231410dd26830343213f1274a64ae4af10f12300063d00d0030ff0da0dc1bf2ff54e1c03a646f0f62a62a72a964b5b61744e616125a4964971f30f60000140f625a12619f5f117d4964971f30f60004cc4cd22612600063d00d0030ff0db1be2fb61943238e63463b12664b5b61e01745591842884964971c80ff00013f5f11671262681435ea22564f64d5b61e01e35ef1315092894af1844961c84971260001ad50c63a,
0x2662ff46f01401400014326830330417463917d33149e2251e364f64d5b614300019f3663684df1740001434a722532b64f49e64d1e35b614300017d63d1746211673065b664d64f63062610d1115ee35a35d5fe69965514300008600141808759a11c11c0003b745745d5ca00d00100305c08608711c3a73a859a12a2791736485b627b1320da0db2fb5da20c1415e12a952935a35c35b4f412a0003313343374bf1410001320dc2662ff6031061074a546f13f1aa2a710d5004ba0f91484d11320001322a72a964c51214164e1430dd3035da20c17c35a35b35c4f41320005293fd17d17c00012e35b4ef12e00060213f16714300000200338e3a658214100046f4fc32d3374be13f0001320dd3035de3313343374bf1320005e713010610730246f4fc2b62c35002311484ce1c84d11320007c2b3b4dd4e960520c3061304f313000012a0da0db2fb46b5d85da20c5e12a952935a35b35c4f412a0000300330ab0b30c763d12a0dc2662fff4e50a2a72a942a64b5b61e01744db4e612f4f0,
0xcd00145b26907300e2164580ca734733b910373fe0900000f700100200354101438a4330d20b23d63d70d345d09001400063d001002003f7201411c4304330d23d401312a3ff05106238501400004d05800338512a0000c20010034293cd0cc3ce5c704c0c742a11c0000730144330d246d4710ca0140000c263d0010020034293cd0cc3ce0c742a46d0d26407a97d56429ba9e69fe04c04d9bc9e7a0026d0237aa7d66447ab7d79bf9e8a019c19e9a035b31bd15014f12a0d4b91037039403c831c040211c5944563a90964180142791736485b627b2781d360313f3033042686386361744fd2c31873314d422a4b41f74f70140004b01d116116713f1aa1b04d113f0000142a62a72a964b5b61e01e314329f49e0dc2664e601400051c5fe2952fd49e1430000140da2fb19e63b5f130863926814329f3353364c001400019f6300f016112619e0005f163916726a62629a2a05095ee2c32c835d4d51314db14300001414329f33533648226a5ee6322ce35f0f34d63084c00140000dc,
0x3b51270900f661c54cb9103705f00027827927b63d1791736485591230dc1bf54e1c013f09000063d00d00361f4320371c054c3a61040da2fb0ff27827927b1736485b61d319e1d126812333718705f0005cc00100200315fb88014f4d7da8437dc4837de7df7e07e20f712911c05f5bb03e03f38201400005f09005f0000460470013831290004265cc0d0541090e67e6809000004300100337c04d05837a11c0007e65cc7e87e92655bf0f7a0ea0d7ee0f700000100200353539f6d83583820f70004285cc001090421536e7ce7d09000005905b0010034263815a90130900000b60c260e0016115d2072564a0da0e45705f0008c6001002003a05a8dabdaed5b10300337df7db70200412963e7327a87d4840bb0cae01407207407741108239f00e0893a809b4003fc05f09045b47742a42e0af0b459a01400000100359954109059b0f709000004b04f05f38405f00042e4300010c784247745a8413d53ff0130485450f700038a11c0900006fbf5501445f090b1d0ca45864164042e014,
0x8a700200361654b0f72782791735b627b1d36035d45de1302fb5da20c5e10f70000370680730a60c70d362e1640022a62a72a95b61e01e361640613e61e1430da46b0f70000230680830a60c763d00d39061c67ab8b0d354c67b0371be67c0900f727827964867d5b617951255c16164616264767e67f4ae17b4f93661b24a657a09000063d00100200326d02305f0d16160360371be3d40135ac58255207a0ff3a93aa1232782791736485b617927b5121270dd3035764a616152d05f0000244b000d16157957652d12700002462c62e1642a62a75b61e01e168068168368757b1c868969a68c68e6946911230005560900f72782796481795b60ff41d1c11755125c81fc1045791616d26d14f95861b236617d4a657a0ff00002400d57652d1611624af1254ae10400013a0f64190ff00063d0901730f700002463d00d09027827927b1791736485595c80dd3035764a616152d0f600062e1642a62a75b61e01e151a1611c8f6e2885f90900000cf45661b00d0010138513b041d07a3d405f,
0x68768968c68e69169469a1c825b25c4e24e71ab0a300007363d00100200305f04804a05b41c0f74564570d10d3f540230a30136160371be5553aa6181232782791736485b617927b1d31270dd3035764a616152d05f00063daa3001002003090aa43d13d2aa5f5445d61c0f738f0ff2782791736485b617a1793be15f1be1aa3b347f22a60320d5c83034a91651724a47017004d10f700027f20d20d00032f17d25a2664aa2895571624b222a00017d4a616957a1ab1b24ae11f4f917d00017b17d4ae4851624ff1ab4cd17d00027e18716225b48512620d0004af5c92661f100030214350013f1ae7737744d11bf00027b5c86032683031874a64a916525a1262ac2ad4d21aa00027e27f4b218700000261613a27b33241a1c11fc13f1435c92664af15f0000db30246f1430004f95001ae13f0006031294b025a4abaa7aa64cc2ad4ce13a0000dd3035de14112900062c62e1642a62a719c5b61e068168368768968c68e69169469a1c825a25b4971881f34e42ac2b750e0ff0000370391c0,
0x1205251140001c01e34af0f700007b07c41845d0360374191470a300007207863da8e001002003a8fa9005f45a61402307a45c0d13d40130fb0370391c03a66160f73aa41d3c104805b0fd0a32781736485b617827a5505551795121140dc30330420d1744a61611674a933813b4d105f00011417d16132f19e4ad1455581251140001851f31fd4854cd56f19e0004b31d117d0004af4b032f1254ae17d16963011400063d19e3a945723127827a27b1781736485b63b20f70dc2683033041741872952881142260f00f70004a611433750111400035e3653674f52950004a84b11853394a37ad4fa7ac28800062c62e1642a62a82a95b61e01e368168368768968c68e69169469a1c849718455929f49e0da0dc4e923100063d0a327827a27b1781736485b63b20f70dc26830312325c19e2264ae17b15f19e0001611674d31262ac2260004a64ae4af1141851f73375722264fa15f0004b11852894ac1611c875b75c6304aa3314fa12300057c1d10f700062c62e1642a62a85b61e0681683,
0xa30a42661020db2fb5da20c1415e10a30001301431bf4fc5001481020004a54ba1d06676664cd126a4c56fa4b0a40000dc1290a30000230a310507607a41845d6150130360371be61b04a5821795125c80dd3035505765401614a607600006a0760a40cf00110210a3a859a1790d360361c05c13a2a72a964c45d64e51c6551320db65227f18725b26817d5511f84aa0760001060a310207a41845d6150130360371be61b04a1f058251255013b57f1616466471d058610e4ba3034a61050000013a859a0d361c05c1320da0db2fb5da20c1415e12a72a94fc35c52910200062c62e1640010020035b61e068168368768968c68e69169469a1c849710545a61407a07b4760d325b18445c0d14752a83d425c1850fb3a60f70f10fd2a94b110249c0dc4dd19f4f30f700007307425a2a763d0010020030054750d13a72a910557326d04a185f5445d07a25b3a861c18819c4ae11d49c0dc4db19d2ad5281050001840a35f25f912f1146150251854ae61b0f21fd4af10552510500025b4ae11f
]
private def chunks_g0_4 : List Nat := [
0x38d0130244563aa27b1270dd3035764a616152d02400002409061b0f65531c15c81045791611621fc75b75c4ae17b4f91b23664a657a02400062c62e1640012a62a75b61e068168368768968c68e69169469a1c80a4f5445745d61c0ff0a400002300d00361c0d354c0361be1e161841c38d01357b0a400063d00100200305f594a46aa3a47aa40f7a49aa51736485b665c65d3bb65f6606636640a445a61407a07b4760d33a817845c0d14753d427a0fb1c03a60fd27b10217d0dc3032685d45da18712325c1052a82a952905f00015f2261050001061022a82a964c19a4fc36664e17c1020001021050dc2683034a61611675da4a41855584d319d4cd1020004a54a716116725c4a128955812619f4d110500010e27e6676665585864cd6476461020000730742790010020034750d13a727b07657326d04804a3d2f5445d07a3a861c17a0a360313a2a764c2a919c3be3881c064e51c65565217b27f4fb2b74f84b41f70a40001061f00a32a72a964c4fc4fd64e14a4fb27e5116500a3000,
0x6b36cf6ff75a7727ab7d79bf9e8a019c19e9a035b31bd15014f62b05f04904b054090073074024594a46aa3a47aa4a49aa53a75980d20a41736485b627927b65c65d3bb65f660663664076f783d226d05b46c45d61c41c17a3be13a0a302400002306a0830860a60c70cf63d00d00100355561c67a8b80d347554c67b1795120361be4326188b941c38d67c67d06715054064664707616267e67f5861f25c830457e07600062c62e1640012a75b61e068168368768968c68e69169469a1c81cd4970a438857426d05b0d33d141c45d61c19b19c25b18518849d3313375152ad52b0a400000d00e00100361c0d354c0361be1e143241c1210a400007802402400041445a07a09000007363d0020030a42782791736485b602438857357426d05b0d341c45745d61caa3179aa4aa517a3be0903b347f0f63321f10db0dd22a6161bf02400060313a44f20d1be5c80dd3035d44a64a916525a4a41851262ac4ff0f600027b13a44f1be1aa09000002300d00355561c0d354c1795120361be61841c,
0x2ac2b711e50e02d00002a8a761c04a05c3c161902d1032782791791736485b627b1d35df02a00063dbb0cae00100363e6ae6ca6fc73275776f7a87d4f720244587347330a645f0c90ca05f0b846007bb8d0133d945e0ba02400005f0a305f00007400100345b47700e0820a60000c90ca00100346007b3ce45e0ba0a30000010020030a445b07307445f0a304b0ca0d435200e54c05f05f0000b90c30013cd0a400041200100200306d0c40ca0d435200e05f0a30000728a700100200345fc960c40cac9845b0a90730d435200e05f41204b54c09000003603709758138405f00000100302445973473307605f0b546007bb8d01345e5a902400000100200354145e0e007b4600ca0d2598caf01305f03743b04a04b43054505f0000780a90010020030c60ca0d20e0caf01305f03703943b04a04b43005038507600041355204805f0000b60c263d0010020034295413cda44aa20cc3ce0c742a6406b06cc6fd7587707a97d56426b26ce6fe9ba9e69fe04c04d9bc9e7a007597717aa7d6644,
0x41804b0a300003603738709000045f40600100200309439f3a406d00e3fc0890fd0bb0cb3d806d0000b80bc0cc0010034063d83a400e05f0000b50b600100346007bb8d01345e5a901300000100302a05f0760a40a645b45f5bf5f30ca35200e2160903fc4394380390ac02a0000010023d00bf3cf0760000015d23cd45f07459745b05f00000100200354102a45e0e007b4600d2b1cc82caf0130c805f08408f3aa02a0000013a107605f43b04a04b43012a05f00003603742f55205905f0000c28a70010020034295d23cd0cc3ceaa2acbaddae70c742a3d03cfb1c04c02a02d07445a07b45c02a00045745d08402d00058800100259507207845645c45d07307aaa3acdadeae83acaa4acfadfae93abaa5ad1ae0aeb5d71bd15014f62b02a26d02d02a00004804a05b8a761c02d27827941c17917364817a5b63be47f13a32f3321f10db0dd3021434fc5002c314252a4d11d0f862234d602d00062c62e1642a62a719c5b61e068168368768968c68e69169469a1c825a25b4971f35f94e4,
0xb1460b1d0940140000a645fb1d0ca0130004588a7003005badbaf2e742d45e0b00060004435cc0010020030050060a10141830247da8437f04837f233a7f402a03e03fc97c96013090536caacab4200050008e0001002a16a173a107a3a008939e53504c04d09540909000060e001002090611af60a4078af503f37b42303c03f0000010030763d05653cd5643ce59704c04d0ce44109000060e001002003541090af6af537c37b03c05256437a0b906142203f00003e03f00100200338203e00060e001002076564b1c4568cc8ce8cf0900007e07e206d0007e47e57e705f00003a03b60e001003a05aeda06aee02a05f4275d2af4ca1af3ca0076cabcaa39f3a13e709d02a0000010035bd54108a5940c239f09945e05f00060e0014800765d2594a0e41fa0d02a0008a7001002003f4bf4d033a8dabd004623624b887df7db702625c9b627c9a62902402aabfabe0135bf45b05f06d0a645f0c402400042a45800100206d0b746007b07c09439e3a80900896160bb42904d0a306d000417,
0x1aa000eacead19f000eaeeaf19e000eb0eb119d000eb2eb3184000eb4eb5183000eb6eb717d000ebeebf17c000ec4ec517b000ec6ec7174000ec8ec9167000ecaecb164000eccecd161000ed6ed715f000edfee0150000ee7ee814a000ee9eea148000eedeee147000eedeef145000ef2ef3143000ef4ef5142000ef8ef9141000f00f0113b000f02f0313a000f05f06132000f09f0a130000f0df0e12f000f0ff1012a000f13f14129000f13f15127000f18f19126000f1af1b125000f1ef1f123000f1ef20121000f23f24120000f25f2611f000f27f2811d000f2bf2c114000f2df2e10e000f30f31106000f34f35105000f36f37104000f3af3b103000f3ef3f102000f40f410ff000f42f430fd000f44f450f700003a03e03e0006c96d30f60007da7dc0dd00040b47b0a30007da7db0a10007da82d09000084388c03f00070770902a0008a7001002003005b8801701302458b5700b2532b1d074411f5008200e3fc01300042e00100300504904b6fb07440104f08200e37102400045e,
0x482000da7da947b000dacdad476000daedaf46f000db0db146c000dbadbb443000dbedbf43b000dc0dc1438000dc2dc3428000dd0dd241d000dd5dd641a000dd9dda418000ddddde412000de1de2411000de3de440b000de5de6403000df1df3402000df4df5400000df6df73fe000df8df93fc000dfcdfe3d8000dffe003d7000e01e023d1000e05e073c1000e08e093bb000e0ae0b3b7000e0ee0f3b5000e11e123b4000e13e143b0000e17e183ac000e1be1c3a8000e1de1e3a6000e1fe20390000e21e2238f000e23e2438e000e25e2638a000e29e2a388000e2de2e368000e2fe30366000e31e3233a000e33e34337000e35e36304000e37e382ff000e3be3c2b6000e3fe402ac000e41e422a0000e43e44295000e45e46289000e47e48288000e4de4e27e000e5ae5b26d000e5ee5f266000e62e63231000e64e6522a000e68e69226000e6ee6f223000e75e7620d000e85e8620c000e87e881f7000e89e8a1f1000e8be8c1e3000e97e981d1000e9de9e1c0000ea2ea31bf000ea4ea5,
0x60d000c58c59607000c5ec5f603000c62c635f9000c65c665f3000c69c6b5f2000c69c6a5e7000c6cc6d5e1000c70c715df000c77c785de000c79c7a5da000c7bc7c5d8000c89c8a5d7000c8bc8c5d4000c93c945d2000c9dc9e5ca000cabcac5c8000cabcad5c7000caecb05bd000cb1cb25b3000cb3cb45b1000cb6cb75b0000cc3cc45ac000cc5cc659a000cd2cd3599000cd9cda588000cdbcdc582000cfacfb57f000d02d0357e000d04d0557b000d0ad0b579000d0cd0d576000d0ed0f574000d10d11573000d12d13571000d25d2655c000d27d28559000d2cd2d558000d2ed2f557000d30d31556000d36d37555000d38d39553000d3ed3f552000d42d43551000d46d47550000d48d4954e000d4ad4b54d000d54d5554b000d56d57545000d60d61540000d62d6352d000d64d6552b000d68d69528000d6cd6d525000d70d7151a000d72d73515000d7ed7f50a000d80d814f0000d85d864af000d89d8a4ae000d8bd8c4a6000d8dd8e4a4000d9fda049d000da3da4485000da7da8,
0x6da000ad5ad66d9000af6af76d7000affb016d6000b02b036d3000b04b056d2000b0eb106d1000b11b126d0000b13b146c5000b22b236c4000b24b256b6000b33b346b5000b3fb406b4000b41b426a4000b43b446a3000b47b486a2000b4bb4c6a1000b4db4e6a0000b6db6e69f000b6fb7069e000b71b7269d000b77b7869c000b7eb7f69b000baabab69a000baebaf699000bbdbbe697000bc3bc467f000bc6bc767e000bc8bc967d000bcebcf67c000bd2bd367b000bd6bd767a000bd8bd9676000bdabdb675000bdcbdd667000be0be1666000be4be5664000be6be7663000befbf0660000bf1bf265f000bf4bf565d000bf6bf765c000bf8bf9649000bfcbfd63c000c03c0463b000c05c0663a000c11c12639000c14c15638000c16c17634000c1cc1d632000c20c21630000c23c2462e000c27c2862c000c29c2a62b000c2dc2e629000c31c32627000c33c34626000c3ac3b625000c3ec3f624000c45c46623000c47c48621000c49c4a61f000c4bc4c61e000c53c54619000c56c57,
0x7a300096c96d79200096f97079100097197278000097397477f00097b97c77400097f98077300070298477200098c98d77100098c98e77000099899976f00099a99b76b00099c99d76a00099e99f75c0009a79a875b0009a99ab75a0009ac9ad7590009ae9af7580009ae9b07570009b19b27530009b39b47520009b79b87410009bb9bc7400009be9bf7340009c09c17330009c29c37320009c29c472e0009c99ca72d0009cc9cd71f0009ce9cf71e0009d09d171d0009d49d571c0009d69d871b0009d99da71a0009df9e07190009e39e47170009ec9ed7160009ee9f07140009f19f27110009f79f870e0009fb9fc70b0009ffa00709000a11a12707000a13a14704000a17a18701000a23a24700000a25a266ff000a31a326fe000a34a356fd000a36a376fc000a3ca3d6f9000a48a496f5000a51a526f4000a53a546e6000a60a616e5000a6ba6c6e4000a76a776e3000a97a986e2000a99a9a6e1000a9ba9c6e0000aadaae6df000aceacf6de000ad0ad16dc000ad2ad36db000ad2ad4,
0x7a50007af7b07af0007b27b37b20007b57b67b50007bb7bc7bb0007bf7c07bf0007c17c37c10007c47c57c40007ce7cf7ce00080580680500080780880300080b80c80200070283080100083583680000084984a7ff00084b84c7fe00084d84e7fd00084388d7fc0008988997fb0008a18a27fa0008bd8be7f90008bf8c07f80008c18c27f70008cd8ce7f60008d18d27f50008d38d47f40008d78d87f30008dd8de7f20008e28e37f10008e58e67f00008e78e87ef0008e98ea7ed0008eb8ec7ec0008f18f27eb0008f58f67ea0008f78f87e90008f98fa7e80008fb8fc7e70009039047e60009079087e500090990a7e200090d90e7e00009139147dd0009179187dc00091991a7db00091c91d7d900091e91f7d80009249257d70009289297d600092a92b7d500092c92d7d400092e92f7d20009309317d10009369377cd00093a93b7cc00093c93d7ba0009409417b90009469477ad00094a94b7ac00094c94d7ab00094f9507aa0009519527a90009579587a800095b95c7a400095d95e,
0x6590008ed8ee64000063f64063f00064164264200064364464400064564664500065865965800065865a65a00066966a66900066b66c66b00066d66e66d00066f67066f0006716726710006776786770006816836810006926946940006a66a76a60006a96aa6a90006af6b06af0006b16b26b10006b86b96b80006ba6bb6ba0006bc6bd6bc0006c66c76c60006cb6cc6cb0006cd6ce6cd0006e86e96e80006ea6eb6ea0006ec6ed6ec0006f66f76f600070a21872200072172272100072372472300072572672500072772872700072972a72a00072f73072f00073673773600073973a73900073c73d73d00073e73f73e00074274374200074674774600074874974800074a74b74a00074c74d74c00074e74f74e00075475575400075e75f75e00076076176000076276376200076c76d76c00077677777600077b77c77b00077d77e77d00078178278100078578678500078778878700078978a78900079379479300079779879700079979a79900079b79c79b00079f7a079f0007a57a6,
0x7c8000ef0ef17c7000ddfde07c6000dbcdbd7c5000daadab7c3000d87d887c0000d6ed6f7bc000d44d457b6000c74c757b0000c42c437a6000c00c017a2000a69a6a7a1000a2fa307a0000ed2ed379d000ebaebb79c000e93e94798000cd6cd8794000b3db3e78a000b1fb21788000d18d19786000cbccbd782000debdec77e000dc8dc977c000db6db7777000d93d9476d000d7ad7b763000d50d5175f000de7de8755000db2db375100097797875000093293374f00064884f74d00094294374b000a38a397490007a17a2747000750751743000eddede73f000dd3dd4737000ab1ab27300009f59f67260009629636f10007c87c96f00006f06f167400067367467300079d79e6f7000edbedc6ef000dd0dd16ee000c8fc906eb000b26b276e9000aafab06cc0009f39f46c70009609616bd0007c67c76bb0006ee6ef6b9000c67c686b0000d8fd906aa000d4cd4d6a7000ef6ef7683000e8de8e678000d74d75672000c07c086700009c59c666e0008fd8fe66c000cb8cb966a000920921,
0x857000a29a2a856000a45a46855000a4aa4b854000a4ea4f853000a55a56852000a57a58851000a5da5e84f000a62a6384e000a6ea6f84d000a70a7184b000a72a7384a000a94a95845000a9da9e844000aa9aaa842000ab3ab4841000ab7ab8840000ac7ac983f000accacd83e000b1fb2083d000b49b4a83c000b82b8483b000bc1bc283a000bcabcb836000c09c0a835000c0fc10830000c18c1982d000c25c2682c000c36c3782b000c38c3982a000c51c52829000c5ac5b828000c7dc7e827000c97c98826000ca1ca2825000cc0cc1824000ccfcd0823000cd6cd7822000ceaceb821000cf7cf8820000d00d0181f000d14d1581e000d23d2481d000d32d3381c000d5cd5d81b000d76d7781a000d97d98819000d9bd9c818000d9dd9e817000dc4dc5816000dccdcd815000e49e4a814000e79e7a813000e8fe90812000ea8ea9811000eceecf810000ee3ee480f000efcefd80e000f48f4980c000b93b9480b000b75b76808000f3cf3d806000f21f227cf000f16f177c9000f0bf0c,
0x86b00049368086a0005e96488480004fa6487cb0004f96487b80005e36487900004c46c94c40004fd6484fd0005e464878e0004fc64878c0004c66c94c60005e56487690004fb6487670004ff64872c0004fe6487130004c86c97050005006486f30005e66486c30004ca6c96c10004c96c94c90005016486bf00070502a6ac0007df06d6930006482af2af0009689696840006826846820006926936920006ab6ac6ab0006be6bf6be0006c06c16c00006c26c36c20006c96d46d40006f26f36f200071271371200072b72c72b00076476576400076676776600076876976800078b78c78b00078d78e78d00078f79078f0007b77b87b70007ca7cb7ca0007da7de7de0008318438310008478488470008d98da8690008e28e48680008ff90086700090f91086600095395486500096496586400096c96e8630009759768620009859868610009949958600009a29a485f0009bb9bd85e0009c99cb85d0009db9dc85c0009dd9de85b000a06a0885a000a0ea0f859000a20a21858000a27a28,
0x24800005a17539400070240635800006a3940a20000323580320000a248109f00009f00a00a0000c93bc3bc0000af3c38850003ed7da3ed0003ee7da3ee0005ba7da5ba0000426fb8840004c26c98830004cb6c98820004926808810004c36c94c30004208434200003e87da3e80004238434230003eb7da3eb0005bb7da5bb00042784342700041f84341f0003ef7da3ef0003e77da3e70004218434210003e97da3e900008e216880000702f6087f0003ec7da3ec0005b97025b90003ea7da3ea00045f70287e00003b87887d00045c70287b0003e67da3e60005bc7da5bc0003f07da3f000045670287a00045770287900045870287700045b70287600042484342400042284342200045a70287500045d7028740004258434250004268434260000abf4e0ab00041e84341e00045e70287300046070287200045970287100048e68087000048d68086f00048f68048f0004906804900004f86484f80004f764886e0005e26485e200048c68048c00049568086d0005e868086c000494680,
0x74d00068074d51e00030951e30900064b1fe1fe0001e166166100064858c58c00064843543500064862d62d0006481a98b40006480e40e4000611001611000f60f698b30007020140140007023878b20006482f08b10007025ce5ce0006485728b000064831f31f0006485b88ae0006480098ad000648ada8ac000648ac28ab000702f628aa000702f5d8a90007020a68a800015757a8a600070230a30a00064813f8a400012c12e12e0006485ff5ff00064856f56f0006481248a200064810b8a10006482602600006485fa5fa0006485af89f00068030989e0006c9f7e89d000648f7d89c000680b8a89b0006486356350006482f62f600064847f899000648f9089800070202d89300070213e0ac00003a0ac03a0000ad06f0ad00003b58189100007050307000068011a88f00064887c88d00070215c88c0000540fa88b0000520e888a00006135706100006c0e006c0007020a98890006483be88800064857557500064851288700064b43d43d0000793f28860000342f82f800006a248,
0x4340009157dd73e0002d68662d60009057e673100040e86740e0008f37eb64000040c64040c0008df7f247c0002d88692d80008a72d98b82d90000052478af24700047c24724700089a7fb72f0007d07ce72b00033b7ca33b0007bd7bb71200033c7b733c0007a77a56f80003697473690007957936f600036a78f36a0007837816f200036b77d36b00076e76c6c800036c76836c0007567546c600036d74336d0007447426c200036e73e36e00073172f69500036f72b36f0007157126940006f86f66920003926f23920006c86c66790003b96c23b900069569267700069569467300067967765b0003ba6733ba00065b65865800065b65a65a0000050a3ba80a3000b5d001b7ab7b757000b5d001b6bb6c72e000aa1227227000a5b23d23d000a2d2542540008c60019909916da0002b00059892b00008c60018c78c931a0000052d98bc2d90008a72d98b92d900024731a2470006806c9ad26daad56d9ad75e26d90006806c99c272e9c566e9c779066e0006806c99ae7579b17539b35e2,
0x1824cc2625000cbe78261e00047a66a47a000001826c9a5e10001a18271a1000c725df5df0001a25e11a2000c606036030001a38281a3000001619c556190001a661e1a6000c406246240001c66251c6000c2f6296290001c762b1c7000c1e6326320001c982d1c9000001639c136390001e28351e2000bfe63c63c0001ef6491ef000be26666660001f46671f4000bd067c67c0001fb8361fb00000167fbc567f000ab9840754000217841217000844227227000001845a96752000a786e36e300023784a23700085123d23d000001853a50749000a3e6f96f9000253749253000856254254000001858a2271900000185aa0970e0009fd70b70b00028270e2820009e57177170002a57192a50009b97417410002aa7522aa00098f77175000098f77074f0008612b02b000077274b74b0008a798298374b00097d77474700043f75043f00096a6846840002c28642c20009597a874400043e86543e0009487ad7430002d474b2d40009387cd74200043a74f43a0009267d7659000434659,
0x6e86e76ae00063d6cb6ca6a60006336b86b76a500063d6af6ae6690006336a66a566800063366966863f00063d63f63e63e00063311b11b000f4a80c4460004460f70f700000110ef2f10e00000113af0413a000efe80e448000448141141000ee580f449000449150150000ed479d47400044a81044a00000117cec017c000ebc79c44b00044b17d17d000eaa8114500004501aa1aa0000011d1e991d1000e95798473000451812451000e7b81345200045220d20d000001226e6a226000e4f27e27e000455814455000e3d2b62b60004732ff2ff000e2b38838800047438a38a000ded77e41a000407755407000ddb41841800013641a136000dca77c6aa0003f18163f1000db877749d0003e47513e4000da548548500019349d193000d9576d6a70003e36aa3e30000014f0d824f0000d7c76352b0003dc81a3dc000d6a52852800019952b199000001545d58545000d5275f66a0003c26a73c2000001553d3a553000d1a78666700047981e479000001820cf9649000001823cd162b000,
0x8cb84fa5c7820008c6749a4d7490008cb855a447810008cb7a0a2e77e0008c6719a1f7190007da75d8e577d0008e0701a167010007da7518cf7510008cb859a0d77c0008c670ea0570e0007da31a31a00063d7099fe7090006337169eb71600063371c9d371c0008e085d9c877700063d72d9c872d0008e085e9ba77600063d7409ba74000063375b9a675b0008e085f9a177500063376f99776f0008cb8609937740009926da6da00063d77397e7730008e086396b77200063d79296b7710008cb7a495a76e00063d7ac94976d0006337cc93976c00063d7d692776800063d7dc9167630006337e590675f00063d7ea8f475e0008e08688e175d00063d7f18e17560006337f58d07550008cb7f68cc7510008ca31a31a0008bd2d92d90007f92d97460006337fa8a074500063384784673600063d8058047350006337bf7be72100063d7af7ae7200006337977966e80006337857846e700063d7767756cb00063375e75d6ca0006337467456b800063d7367356b70006337217206af000633,
0x7a2000b5e822cd57a1000b5e794cd5794000b5d62bcce62b000b5d625cbf625000cb65b15b10005b05b15b00007da790b857a0000b675c8caa5c8000b675c7caa5c70007da69bb8069b000b5e825ca079d000b5d5e1c965e10007da7577570008e05d2c925d20008cb5d7c885d7000b677b0c7379c0008cb5f9c615f9000b5d829c50798000b677a6c417970008cb627c306270008cb630c1f630000b5d830c0e796000b677a2bff7950008cb660bee6600008cb664be36640008cb67bbd167b000b5d83abc07930008cb697bbc6970008e0699bad6990008cb69aba969a00063d80bb92792000b6783bb81790000b5e69bb7d69b000b7c75775700063d808b7472e00069f72e69f0008e06a2b466a20008cb78ab3c78a0008e06b5b326b50008cb83db1e78f0008cb788b1e7880008e06d1b0d6d10008e06d6afe6d60007da7759a57750008e06d7af56d70007da7749967740007da6da6da0008cb83eacb7860008e083fac67850008cb842aa87840008c6752a937520008cb7a1a68783000,
0xf39103000b5e105f33105000b5d114f2a114000b67123f1d123000def121f1d121000b67129f12129000def127f12127000def130f08130000b5d13beff13b000b67147eec147000def145eec145000b6714aee614a000b5e15fed515f000b6717bec317b000b5d17cebd17c000b6719feab19f000b5e1c0e9c1c0000b5d1d1e961d1000b6720ce8420c000b5e223e6d223000b5d226e672260008cb231e612310008e0266e5d2660008cb26de5926d00063d2ace3e2ac00063d368e2c36800063d3a8e1a3a800063d3ace163ac000def3b5e0d3b5000def3c1e043c1000def3d8dfb3d8000def402df0402000b67412ddc412000b5e815dcb7a8000b67443db9443000b67482da6482000b6747bda647b000b5e819d967a7000b674afd844af000b5d50ad7d50a000b67525d6b525000b5e81bd5b7a6000b5d54bd5354b000b67551d41551000b67552d3d552000b5d555d35555000b67558d2b558000b5e81dd227a5000b67579d09579000b5e81fcff7a4000b5d649cf6649000b5e821ce9,
0x7af00068078e78e0006807697690006806c37ae0007da69169100088e68b68b0007df68768700068a6577ad0006856567ac00068565375200065064e64e00064b64c74b00064b64d7490007da69f69f0007da75272f0007da7497190007da7197100007da70e70e00070210e6d40007024f04f000070254554500070255355300070261961900070263963900070267f67f0007020900900006802af2af00068068268200068068169400068a6586580006100056100008376886880008327ac6910008310900900007df0a10a10006d50f669000064b5b668e00074b2b02b00001985cc19800089772f68d00089489568c00089089268b00003f7fc03f0008388396890008348006880007ee2652650007e17e36870007152766860007106946770000f66d40f600069067767300069167365a00068b68d65800068c68e65700068768965600068668865300065765a65100065665864f00065165364e00064c64e64c00064d64f64d00082e8017ac00082f0900900000dd7de0dd000b67103,
0x3c50053c50000010023cf3cf00059500159500058e00558e0000020053c63c600055e00555e0003c70053c70005960015960000030053c83c800055f00555f0003e00023e00005780025780005a80025a80003d50013d50003df0023df0003c90053c90005620055620003cc0053cc0000020053cb3cb000002003f6f7ca0001545cc1540001535cc15300014f5cc14f0001735cc1730007020a169f00069e69f69e000ad56db6db0009c57327320009b17587580007537587530008507fd6610000623093090005a21fe1fe0001e466158c00058458c5840007028b35ce00006900506900000a5ce00a0006808ac7bf0006808ab7be00087f8a97bd00068961068900083368868800089668d68d00070f67767700068f67367300068f65a7bb00065565165100065564f64f0007da2477b70002472d92d900006b88906b0005b68887b00005b688735800006a35806a0000300a20a200006a0320320008435ba5ba0008435bb5bb0007da5b95b90008435bc5bc0006805e25e2000680848,
0x139e000b8c0037d600058f00558f0003a20013a20005300055300005ad0025ad0003b10023b10000020033b33b30006160026160003ab0023ab00054800254800054c00254c00000200370d70d0000010023a03a00000010020033a73a70000010023a53a5000002005397397000001002003f677d00000010025395390000020055315310007080027080003a30013a30003a10013a10005a70035a70003af0033af0000030053953950000010033a43a400000300539939900000200300539b39b00000100353c53c00000100339f39f00039d00539d00039a00539a000001002003b897ce0000010023d43d4000001002003f647cd0000010020033d63d60000010033d33d30000010033ce3ce0005940015940003d20013d20003d00013d000000100359b59b000001002598598000001002003f577cc00000100356b56b00056a00156a00056900156900000100256856800056700156700056600156600059d00359d00058d00558d0000030053c43c40003cd0013cd0003d90033d9,
0x100337f37f00000100337a37a000f730027d000038500338500053700153700053a00153a0000757d00750007d30037d300055d00555d000002003f747e60007060027060003da0023da0000020055905900000020055605600005b40035b40000020033e23e20005850035850003e50033e50003de0033de0000020030053ca3ca000003005561561000001002c827e50008a50037e30000b50d27cc7e10002690012690001775cc1770001765cc1760008a7f597de000f940017dd00000200539c39c000001002003f4b7dc00056500156500053600153600052f00552f00037c00137c00000100237b37b00038b00238b00000100238038000000200300537637600000200537237200000100200338238200038100138100038300138300037e00137e000f4c0017d700037300537300037500537500056300556300037100537100000200537737700052e00552e0005340055340003980053980005930055930005920055920000030055915910003960053960003aa0033aa00039e,
0x1351350002b00a75aa0006330010020034374370000020030055805800007dc0040040008a700100200300511911900045a39908f5a50008a700b00f0100050160160000010020031d91d90000020052112110000020054d94d90008a700100200300400400045f4060723a74910008a70010020030050e30e30006330010020030050a70a70008a74914360008a70030051121120008a70105aa3c000002b8a75a502b0008a74363840008a71511510008a700300527427400000200329829800000200501801800038437903b3760001920021920003c0003249000377371097038000036038376036000249005039000037039376037000002005277277000b5d2752750003953960777eb0008c622b22b000b6700139339300001f15515500001500501500003e48060e000def48048000060e4834830000f55cc0f5000386002386000002003b2a7ea0003b60033b600037900137900056400156400053500153500037d00137d000554003554000003005370370000003005374374000,
0x22026a197fa7e34064910733997fa0004580247017fa0000010033523520000350377f90008a700200300500800800038237a0e833d00039120533d20500000200514614600000100308208200000f0105a35a300000d0010e90e90005a90035a90007e17e501a7f60006330010020030050d60d60008a700d0010030050aa0aa0008a700100200320b20b00000100200338c38c0007ca7cc0b610000001f01010001f0008a700100200300515e15e0008a700c01100200520520500064a00364a0001220011220008a752352300000300515a15a00000300558b58b0005685640c07f50000690040690000750177f20008a700c0110020053913910008a700100200300506e06e00000100314c14c0000340350755aa7f100000300562262200013c00113c0006332bd2bd00000100217f17f0000030052e72e700000d00130d30d00000200524e24e0008a700c01100200533d33d0006330010020031591590000720773a77ee00001f2152150008a70010020030050170170008a7003005,
0x59008b7eb41c09809b61b45d4410242582e02e27fa17327b17927a17a7b05020da4a91ee7fd8000007fa0da8002a12a449e7fa0006202a919b19c68e1e44f52cf60c8000007fb7fa2a45ef2ca2d056c7fa0007fc02427827a27b5a00da7fd2a12a44b40240003334d42ca2d02d25297fd0002a62a97b01e46947ac7ad5fe68f7fc0000240da6202a12a449e02400062029c2a23334d42ca2d02d252962000049e5ef29b29f2ca2d02d25296200000246205ef2ca2d056c26e49e2a17fc0240002a262062000029b32f6627fc00007409641c52f0004416110720cb41c44446d0731be88b39909b54750252f2587fb7fa2a45ef2ca2d056c4410007f27fa7fa0002a82a956c7fb0005ef5f12d27fa00029c2a24be7f20000242355b668e7492251ed1ee8a130c5ef2a262052f00028668f7ad6566945b668e74922510d8a130c5ef29c2a24be33326e4d402400003361003903602a07528f7f20137fa7fb57058b15a02437252f5db08d45b0b96d842b0130000b2b1d0748767060290827fb000,
0x80f00056842d42e0550b080f3990820fa5037eb02827406f09845d56800007307488c39b7eb02802f64a8742e741309880f00004c04d7406994599bf57038137f02505c73366e2745a91bc14f1544300551c152f39a3990826145370cb0fa08b7eb41c09845d0d343280b5686160242582e02e27fa17917a5020da4a93101385680001be80b80c25827827b1737b01011f620a56f80e1ee4a11c84cd2214d180b0004c18a11d04cd80e00074f80868e1e11e44a780c0007fc80827827b1734b31f620a4ab1c81cd56f4cd2214d180b00098e74f0815b61e11e44a780800080026614a8080be0cf3c480000080858f0b90c342f58d0515034138080000730a15900c03c458d0c742f50305141380800080042d42e0558048012e78050820fa50358d0c03ca45d06f80000008e88002802f87406f3e58050000bd0ce3c480400041387108b09e58d3950be0c00983ca06f87480100004c04d7406994599bf38137f02505c73366e2745a91bc14f15442f4300551c152f39a39958f0825370fa0cb,
0x79d00004c04deebeea38137f05c14a0a65702662e73ff07413e1752660003990820913943ff00039739802c0736145a970602f7eb8100892660003bc14a39827402c14a0003c658e0c03c458d0cf08342f2110a6000af8bb0e60ee92665683ff034379ca5cdbf36ca4cda69979d0060a645f06f0c40ca45b07339c02827400600042e458cdb006cda8000230287d645f06f2740ae0b25690060008807eb08b88b8000008008a847206f0c43c479d7eb0233c879d00042d46e6d70230287d647206f3c43ca0bf8000007eb1053c53c40d36d700028f40142d4310cc8a887687e07306f39c00e3c86990000c10d487e0743c500e08240100061003637928f4018a814a3ff87e0535310738760c43ff00042d42e87704f0550b02e74010ac6170b28054010006d76998775680000170342b0379cdb06ecda0aa0e380098a98b56826614a80f5a90253810444320b026600070280f3990828105030987eb0287e387480f0000fa33d43035781000007307439b39c0287e32740c742f874051413098,
0x18a00051c60c18a18a00028660c22f1c84966735ea00022564d5b61e41775ef1b75f118a2a149e4a52f25a30005a32a62a868e1e469417765665768f5fd5fe1b722f1c84967bb4ed0001c825c25e4ed1c80005ea22533e64d5b61e46941775ef6561b765768f5fe22f55a4967bb5a30001c825e4d155a00007408d88000e39437f3b80003c726602c26600046e3c62e726600e37f7d63ff17508d2660008806d74314700cb2660000170342b0379cdb06ecda0aa0e326637b04e05337f79d02e3b82e755a3996140c361709102e00007307408308d8a700100200388055237980f02f04e41b54f617caad09d4039b0c741c37f2745a302c38155a55a0004133975360720730896140b90c48793b800042d42e6130b02e745e80002f3da0c002e61439909161770602e00002e04e07307408308d3b800c00252f41b54f617caad0939b45764a02c38155a02e00079d80580f39921161709179d00007308358d5900c080f00041339707308958f0b958d80500042d7023c60c080458d88c0e8503,
0x1b535460c1d45ff6021cc0000740860964101c800004c04df3600237e02202900e7eb13919a28f5701b070645b19a0000172b00aa1b00006d761808929807739c19a00003403618a00037904c04dcdbf36cda3813b845b40926607228f45f57059770602f7eb0b27827866645d7a5f5d46636dead1be8c8e6e56d914f154625cc439d39c02c08933d05c0fa4143ff1750924302741c15342b043348198a98b1bc18a17327827a17917835819a1fc33632f3290da1b91b078c0da0001c82582e21cc1ed4a84a90da1694bd0da0001cc1f328d6bf2307cb1cc00056f4d155a2614b51cc0001c84b41918986f378c3551c80000da2614ac1c800019a1cc258cc61f81ed310cc71c82bb2cf51619a0004a14a725c1f800028dbeac91be9c906620da7181cc00056f4d155a1d04b61c80004b04b325c2f24ab84ea6471819a00098e74f1184ed2585b61e46941776565a32a62a819a19b7ad18a1b72cf1c81cc4961f828a4a726b49e32552418a0004ef4f42f21c80005ea18a22f1c84961f328a518,
0x8347087f0cb42b10d000af8bb05680aa00006e0aa37e0e310d0a63bc3c43ca0c00a600002674072e3ac7345a942f43045973366e1c81bc1c114f15339a39958f0820cb3ca59010d5357eb41009b61b3ae09845d0d356a39d02433d1765ee35d2c934e0db27056c10d0005b633d33d00027a27b17917a5020db0247fd2a113802400064d33d29f2251ee5ee34e2702cf5f133d0007b07fc2582e02e21737fb0db7fa39d00049e6202a434e00064d2251ee6200db2705f12cf5ee29b4be33d0000893ae6183a309b0d341941c44f1be50206542c2666485b67a1588cdc3b27492251ee10d3e015d26b2e83295f12581cc10128a4ab10d0002212bb4cc3290007c24881cc2212342bb4cc2e54db26b0005f11cc25e1cc0001e41f326600010d1e41fc32f5ee5b61ac1b564d2251ee50710d0001f36485b664d2251ee10d2e82665f12581cc10128a4ab10d00028465e2b21cc1cc0001b52bb4ce26600050c5f12582c82cc5a149926a4e71cc0007c248810d1cc10d0001df1e14a71f300034e1ac,
0x1ce9d24a571d1ee7cb52400027a5021be1121120000d344f45d61c1be26611741c52411700045a3de0d361c0f011741c5241df1731765cb5330005b608127827b17917a52444f0651be42c10110846e4885240000bf0ab10d2fa56410110832b4093b84ed4a51ce4cd2214d15240001ed1ee80e4ed0000fe1dc4c04090002a62a97b07fc1df1e42581735f422160c20228628d4964a551c12c56c0f00f00001171df1731765cb1170005b608127827b17917a40944f1be10110846e48856d5643b820a11723432925b6364fd1170002e87a571855c3292b734a34b55978c2325f631031189f4ab25856c35d52a4880007c2b865f43103115335644bf5dc46e0000bf0ab10d2fa56410110832b3b81172214cd1651ce4b04c02e04090001174a51ce1d44d11170001ae22d22f6f334251c3b80001ed1ee6bf2c86360f226a89f4b61170007c2b861172fb5f43103114bf10d00098e0810810006102b00a60aa34e4582e710d3955350720914190a60003bc1033c43973ca07387f34e00046e3c6,
0x7307439708308d41011200002663e74072d72e3ac71f7346425a943045971e73364466e1c81bc1c114f15339a3990821176125357eb0c04101122a92a619c7b01df1e41731767fc2585f434022160c2022864a51ce49718860951c12c0ec56c1be61609b61b2204f60ec0005685b608127827b17917a5333d63e589911209845d56d6161be1011083b85244d11d42584b011200027a5020db7fd18f2a41384b456d0005330d344f5d90981be3ae10110846e2e871834b6f38a41ae64764678c2344d11d42584b053300043261856a0988745335330001df1731765cb56800004c06808b0960980af0cf5b601f08127827b17917a0246161be61287510110820a3b85331384b02e571834b34778c5330002a13104a580e1d453300008b3ae6183a35330cb1171980f055a17339c1765343d656811700009b3c04195680005b67b03b239c55a0000d30f061c5340001173d63e51121df1731765cb1170006485b608127827b17911261639c1be17a1011088993b85244d11d42584b0112000,
0x58f27408244108b0cb53741c46d7eb0987b009b45d61b33d0240a600038237a37f04e08100038319a37a05805c0a628f5700b200b0aa11245b0c30e945800f00b0000171b02b037e98a98b0ec11239a39908200f39700b6125357eb0be0c043041014646045c59770662b649cd3cfb0811c168024d98c7b01df00b00008124a24c15815714fcd4cfc7bf16c41612c5fc08100098c0816901df08100015308111744f01639d0810005685b608127827b17917a5021be44f01656d0810000896183a30b043001600b24c24d15714f6806c92af24acdccda7a142c56462b649cd3cfb06541c09b45c460706cd4cfc41612c54a5fc00b00029b29f4b312c00098c11700b1df1be1c112c00b0006806826855b60811df00050280812c00069055a1be1c12661170002e73ff00f0004608a700b00f01000537cca0cd5cff14641941c9a1afeb0d0840874596183a33970b00c30c70163d306542c7a1cdacdc2af1c11535685b608127b17927a5c61be61c5a059e4a73102e871834b3461383237b800b,
0x6538300026b06519a57832925e1a91ac4ed1a900042c43261b26b26b00009b61b29e27a27b5021be25c3803292cc3334ce2b88ae18552922f7cb3230001ee28d1f82cc00064d19a2cf2253291ee25c25e5ee29b29f4be29e00053737d3b20ec41053f09b54714b27a27b1792785021be44444f17a15d35d2c951f3423445000ec0004d448a5b51621691861b11b671318b4b715d0008b119a2cf14b0000894140ec41915d14b1be25c44f3290d34322944a128d5af1ab1b14fa9d19d24d00ec0001ed1ee6bf8a12304cc2b77cb18572c29400050264d2251ee8b41ac35435d13354719a32925e4ed14b00029429e43513314b4dd1330006051012842cc43529400009b5470657f55e1114c9c10e0ec25c32919a27a27b1792943234a128d33348a1694bf18b5b80ec0001ed1ee3336bf2308ae1857cb3230001862a13334ce7cb22f2b852929400064d2251ed1ee50c8a123050771d9d24cd19a00050229444e286c9ff321065ca4165ee29b3bd25e4be0ec00004c055cdbcda52f88b39a399,
0x13f00039c02f17a3e514b41b38c5e015d1ac3405f41ee4cd9d29d113f2434fa13f00014b1fa7ca6161be15d1ac2cf3401011084cd52414b0000c00ab5643641081fa8a435c36334251f1fa0003b829e5242941ee4a51d44d13640002342b478c36351c29e0007cb5241fd4cd2206bf29400041437d5e015d1ac2cf3405f41ee4cd9d271d4fa14b00004c055cdb0fa08b09841c614cda5370cb45d39627455a0d343280b41744402402400052f1c80550ec0000a61c839a39958f0820cb46d3ca0ec14b53508b40f09b61b1f864b2a927b2a827a2cc60525c5292212bb4d70a600029e27a27b1792cc3331a91be25c44f5783294ce2b848a1693641f80004a74be1ed25e8a13296bf2304cd7cb9d271d1a90003b21a941053f02f09b61b10014b27827a27b1795021be44417a15d35435d2c933320251f4fc34214b00008932341941c1a927a27b5021be25c44f5783290d34322cc2941f85af2b71ab4cc4fa10b1fd1a900064d3832251ee1a91be25c44f3290d319a4321a900046b4da432380
]
private def chunks_g0_5 : List Nat := [
0x1133336083591b972c12b00045946009b3bc34e41941c98a57009898b0c361404c40f3d33de02c41038006543242c7a1cda5822af1bc1c114f1531544361731be55a59e0ed00007307439708d2e73940a600005863e74072d72e3ac00602671f73464245971e7336445a966e1bc1c142f43014f1541530ec39a3990820f56485b60a698a98b43627b1790240ed7eb02f3e57b017a6124107e615d1ac34035d2cf4cd6456475f41ee7cb02400008b0ed2a919b3be64c55a61139c53727a2a82cc3fd30e5292344fc10950051f12b0ed00063d2b013f40a40f98aca0cd5cffd2261198b14b0ed27a09b45c61b8b32cc1a91be3801f83d93e548b0ed00053939c02f1be17a3e515d7ca0ed0ed0001ac2cf3404cd5ff52414b0000cb0ab87587b0ed2212cf4d414e6f335c3634dd0ed0000ed1ee20228d4a720a4a14a51ce1d425b6364d122d4fd0ed0000ed10820a6bf2942300ed0004a74bef6a30e4b30eb0ed4c00ed00027813f27a5023231be41938025c2cc7183292b82b74ff52922f1854fa,
0x2c92cd60514e0006127eb02f7e614b0007a142c56406541c09b87b5ce7ca02f54961c14b1fc11365058722d22f4dd2b85cf28a4db1ce4a31130001ed1131951fa2941b72cf4f411300050750c23029400014b4301a91ed30e1131951fa10b21128a1f85e91b72cf4f414b0001d425e4ab1f80df1f80004b34be0df1d41f82110001b81b950c1fa0004dc4df3551f80007ae1b81b91131130004a751028a57d25e4a11a900014b19531332a51031014e28a1a92bb2cf50414b0005097af25e2b75e21a90004be33325e5082b72c633f4d714e0007ae1b81b93595a11134a125b25e4c914b0001ed3104bf50c11311300058e34e13f00021198a98b98c12b6901df12b0001c115315443627a27b17917313f12b02c0c30c73de12b00013f02c5a912b39602f3da7060c061404c61212b0000890161be4a731012b12b0003801be4a731012b39617f02f09b87b70613f00008912b1ee5024be61125e30e40f4b35a40eb4bf10f60819b8ae12b00043043306530f54130e41c09b4b387b7062e04bf,
0x45c70602f61c52301600038037d06541c09b10b43087b1c470602f61c57d65512c4165fc1130002db10b7ae31332a12c4b210b0003423594164e810b00011364b7490df0df00010b0c314a61414b04c0e10007867a142c0e12745a94300df0df00002c0e116b38006541c09b26e87b70614e5e61941954950e10001b81b988214e0007eb02f3da7060c061404c61210b0000897867a101642c56406541c09b41445c70602f61c10b1fc3355e636334233648d1ce4940df4e92324e60df0004ee1a91ed1ee31010b14e28a1fa5e950123c4dd3631f810b0004be21125e3634dd2b84d714e00002c38037d04c14b7a142c56406541c09b87b70602f61c5490e10e100027a27b75268a4a711300064b74911316e0e11fc29f2945e91b95e619414e0e100019528d86f7ae1fa1b81d088229400086d8701d014e00014e4a75101ff3133154a50e14940e10001ed31014e4301ee4be84828a1fa14e00030f14e1ff28a1fa8481956c31b83595083544fd14e0002bb2cf5041fa00014e1956c3359508,
0x2afcdc7b0cda7a10da24a24d42c56406562b649cd3cfb616380cd4cfc0a601600098c1df0da0001581570a62f92fa5c95fe35d3604ea0a60001663090a60001bc1c114f1537700f05685b611827827b17917a0160db1be61610d01600010146e10829e01642cf4e61648801600006561638032b10d4090161db1694d62c84d30160004c01654d11ab1ae4d389f0f226a71329a4b601600007307439b00f0c342e88c0ac04f06041000f0003dd3de0c70d342e04f06087408f8711c800f000b77e19eebf3c0e114800b0160aa00f43142f57080400b0000da0810a645b0c345800f00f00000e0da45b0240da00004d05837a0e10000c37060294582e70da0da0000cc28f4314010df00007307439c0240000172b006e1b008105805c0e302402e0a639a39908200f39713f98a98b5700ed12b14f6806c96d96822afad15b6582cda6de24d15724c0e10897867a156442c0df2dc2da0165a653740f14645c70602f61c57c10b4301c457d01600075074965211302c2745a943001606541441b09b,
0x2e54dc0ef0003dd45a45c58f3de5a50980c798a06f42e98b3a304f06041345935761c0ed09b4100db6806c92af582cda55a7a142c56462b649065cd3cfb3800da24acd4cfc02b02b0001bc1c114f1537705345685b611827b1795020db1be44f10d0db0000164104570bf44f0a66805b67b00da24a24d1581570f07490ef1d41d210b0ed75065222e7ae6553280ed000284286d834f07af24386d50a26a7ae7cc86a18c10b00010b1130ef0ef00017917a86b0f000064d0ef20f21231c7af26e4ab2e8c846526555ab0ef00086b4907ae18820234b86f0f016329929f5071ae4c30ef4b20ef000278286d834f050a0f22997cc0f018c1130002342434c610b00050965e2c80f20004907ae1ff23b2433635290f00000ed22e4946c323b24032817a64d6554dd64e0ed0002782842868a23286c320920ff61f6a4be1d46dd4e94c62320ed0001bc1be1c114f15311726680c27827b17917a1011ff46e2e871834a34b29e6f38a41861ae78c23240956c35d4d11654b531b52a0a60000166806c9,
0x1580f074912b45d0d364a3d93d67a141053524a7bf1d462b649cd3cfbcd4cfc16c0ed41327059f5ab31831c49003f0000ed20f31c5abc840f44ab0ed0000983ae40841335706524a42c7a14100a63d63e57bf1d462b649cd3cfbcd4cfc26e0ed20f4b03255fe2cd5fc12b0004907ae7be24026e3254e63545fc0ed0000d30ed0a60001bc1be1c114f1532666487b080c27b17917a0a608b09845d6125350d33d62781011ff03f1381863108a434b7184a52e503f0003ae40841306527842c1011080a63d63e547f03f2582562e012b4104d62ce13f23b24056c0a60006088a418613f00003c04204e4b02e571868d34734b68c68b03f1f378c03f0007a17a47a555c57e58855957b58214d2e871834734b4fc12b0008718732e71130003c63ca59001f0d345d61c08f0983ae4593a380106209b41044f06542c7a1588cdc2af1bc1c114f1531be1172666485025b60ef7492251ee5f11d42581cc26b22e10d32f5ee1ac7cb1884090ef0004b04b31ff10d0002433292e90ef0ef000221234329,
0x61659098a98b53509845e45a45d06f64a3d65a85e162b649c9ccd3cfb03f6806c97b0c9dcd4cfc0da24d1571587bf1d416c2700615fe2d04b032686c3554e500f00029f2a24b40610001bc1be1c114f15311726680c27827b17917a1011ff89906110d2e02e203f03f0001d42f303f1694d31b26f378c3550610004a94c018618f1ea8a489803f00007307452f41c39b08d48606109802b00000f39a39908202b0c30cb42d42e11304f0600ef98a98b03f2e709141c06241900f00003f0ed6806c92afcdccda11808b09841045d53f5350d364a3d67b00da24d15724c5e162b649c9ccd3cfbc9dcd4cfc54a41612c5fc03f0003ae41335709b4107a142c3d90d306544f1180001bc1c114f1530ed45d1180890d364a41053f3d653539d56812b0ed0007b033d27827b17917a56d12b0003ae06109b4191180000983ae3a309b4100ed1731765681981177f55343c00ed00098e5b655a11827a27b50225c26c7183292b72cc89f72c29a4b60ed00061639c03f6802afcdc5b6cda7b00da24d157,
0x5fec841632dc65564e13f34b5043544db12b0005ab65265511700027828428612412b1171dc0f416311820913f23b2402435290f40006c14c41ae13f00021029986c0f224512b0001171dc1182090f423b2402435290f40006c14c61b63473544e04ea0f40f400086b4907ae18824331832534b5071ac5041180004c17af26a2c44e62c64e41170006d50da0da0000330340350680710720780960b00d31bc1be1c114f15315443627827b17302402f5b67e601d8740981d310110a41b05346e07100046061d5ad0c002b02670839737b08308f80f45e98a3b198b5414570b042d4314320445c85bdcb2cb51bc1c114f15315440d1be43627927b17a1736485b62781d302e2e02e225603f25f0ed32d32a4a71ee1ed3108a11a534f4cd0ef0004a94c03100ed0004a54ba1ed03f0004b04b325f32b4b418b1a534034f4cd02e00061d3d95a987311308f0980c742b05541302b00000602e0060007d737e37c0265a900f42f04406243304f06061b42b0c002b39a39908241c09209b3575037eb,
0x32d86b49019621411e86f26316611e0004b64c11cd1660004a71ea310311f5351f23651d14e00030e3133154a914d00014a27917a4b05e45e81ba2452bc30e4a51c44c54cb26314a00064d14a48733e3423445e81906556523104ca7500e2f534de14a00030e31331565086c24134436186b0e25f42dc2dd4e935a4ea14a00024a62b64957f599cd4cfc6541382fa1380001382102912a286c2413614e62bc5191380004b04b35fe28e2bf2d032c5191380001bc1be1c114f15315443627927b17a1735b612b40d3a50444321382a72a919c60226756c35c6f332d4a71ee4be12b00002502c058062b3bb864dd2bf89cf7937325f4a51ea1380002781d310110a32b1384b025f4b432c43262d2c04cd22012b0004304330440f40000263e564a5a98790c07e687461659009898a40f41b98b06242f4300ec06543261b0605770716806c90f65b60da24b24d15824a1481d30f40710000f44b027964d12b0f400021029989e1dc86c1ae2458811624c51480004b03183254ab1172e82e93116dd,
0x5e81b61ba6312bc4c70de0001c22da7506520e23154876550e200086c88118b18d1b61ba50b0e200014a0e20de11e16b14d19621414e28e16c4ca35c51f2bf5180de0001ba24124552c16c0006804c322822c72c1660004a54ba16a1ea48f14e0001661cb1cd4a71ee4be14d0004b048728e33e34216b0e24b31f632d4ab1caf7e4f92bc4db0e200030e31565086c2415f414a0001bc1be1c114f15443627927b17a17310a2a72a919c60226756c2294f81f61f94be10a00014a25f267f792bc2bf56c35c78c10a4a71ee4be10a0004a51ea1ee89c6022c472c21d22860c1cd4cc14a00006f7063e212b12b0000c006f0ec4566123d305341b12b6806c9cb50f6682cb25b65bd5c842d0da24b24d15813840d3a514a2a768e27978e12b00014a21027b291b8a16a5e81b61ba4c72bc63114a00014a0de2da11e16b14d14e2796534a568a14a0003423446c116b00014e1cb2f92fa16619616b51f2bff7e16a4ba51828e14e00035a35b35c4f416b00086c88f16a1ba24151f2294c21660001f6,
0x9141b062065b1b6150ef00040841306542c4327a1588cdc2af1bc1be1c114f15315443617355a59e0e20000c007102f1d90e2f4e8b314b04414637d41b41c08b06061d07100004e0e809861453737d0440cb4314330de50345645745e58d98a06f14641c98b3ce0c46135e162b649c9ccd3cfb0e26806c90f6c9dcd4cfc0da4870e20001bc1be1c114f15315443627827b17917a1737b02f61011f632c1086374b418e4ab1cd4b086e2290eef792bf56c0e20000b08040de00039639c0890e842c5ce06514641b07100007307402402f39b0ef08609607137b3972e780f98a98b0de0be0cf5a93e24566124570b042d43143204404e05341b5c85bdcb2cb51bc1c114f15315440d1be43627917364817a5b627b37d2781d302e6371b422023c4d42d04dd02e00045d0f406f64a0ec3e20c045661212b05342f43141b3ce10a6806c90f66825b60da24b24d1580e268e1383a50de0de00027927b17a75286c78e1ba2452bc0e21c44c54cb2630e20004a568a0e200064d0e20de210291b8a16a,
0x42f06235709141b01000002b07042d98a11398b0106113d65647a1cdacdc2af0db0100000340100d33d9274cda7a5cdcd26d282af1bc1c114f15315443627a27b1791730e215655a40809140f0100003103115dc4bf0e20000340af45d58961c010084d224084131b05e162b649c9ccd3cfb0687a1cdacdc2af1bc1c114f15343627a27b1791730db27855a5be0100000330620680b042c3d90650d30dbc9dcd4cfc0f68743800da24c24d1570e25fe2404b328a2c67ae18c4ab25b76906800020f89e1dd1de7ae2422438820e20001bc1c114f15315443627827a27b17355a50225c7c2b862cc3295f4c8425860c0db0000c30c73de0700003cb3ca06f02b0000c03d906f45d07002f08f0984570faf4e8b302b04442b5640cb61458f0600c740841398a42d98b6131d90655e162b649c9ccd3cfb0160db6806c90f6c9dcd4cfc0da53801600006f39661c0700600fa42b6140cb07000002602c37b0717ca7cc02f39639c0890e80ef4133570654320de3df06f3ca98a98b42f0e207100008f,
0x1863255072b44cc34b51c31378c0db00013326c53b0db0ee51c5fe2583255f15d01342e54db0db0002b48a229a72c0ee000284c9ff3249f4a01065ca31b4994e60f10db0000ee98a98b11e44444f6165e162b649c9ccd3cfb0db2afcdccda7a10680680000330650b342c61b7a17f1588cdc2af1bc1be1c114f15315443627827b17917355a46e11e00046d58f0ee6806c96822afcdc5b67b0cda7a142c5640655e162b64944fc9ccd3cfbc9dcd4cfc10a24d15815714860f1635fe24013f0ee0006857ac64d1012460e55fe2682fd3002f035448932551c10a00052114816d1010002412c63600ef5ef0e516d7050e500018b1907130ef0001bc1c114f1531540f55b67b07c20ee42c61b0ef27a27b50225c32926c5cd1ac53b2cc7cb18572c0ee00046b8b164d1ac3542251ee13325c5d03291865070ef0000650ee27a27b44f17917a50225c32915d1ac0ef0ee0002cc60c7cb1861dc1de4c00ef0008b164d1ac3542251ed1ee8a14cd4db1624841865073290ee0ee00039639c5030fa010,
0x53e09b4104150db00044444f89e62b649cd3cfbcd4cfc5fe2402414ca0e70006857ac0ee06564d53e09b4102461c41010e50e716816d2e810a1850f11635e31ae48e2145e80e500086a88121410a0000f110a10b35451c2b45e96551ee6520f100031832549810b0004d25ee5221861ab11158710a000284286f6c4935e95221851ac2434f90f10000f10e716353b10a10b31b0ef2451171ee5f10e700049a49f5ef1881b629a71310b00028428686d10a0008b13540f110a2b45f11ee6556520f100051c3183255175d02e52e95d110a00028610b1695f1243f6c48432578c0f100044444f5e162b649c9ccd3cfbc9dcd4cfc10a0ee0001bc1c114f1531540f10f55b67b07c20db5021be4445e1625114c9ccc410e0ee0db0008b10db0651be35461b1330db0004445e1114c9c10e0db0db00027b51b0f10000db27817917a15d1ac3540ee342cc759a6f38a41861b64d01624890ee00051c5fe2e031832551734a4c04d01650ee0008b164d1ac3542251ee0db61b1ed8a14cd4db1622e5484,
0x1e11e46947ac59c2da2352864e62674be01600001017317758c0100006485b615b29727830ec9ff32c9ef3164d2250d8b3b4e92bf5875b14e201000037e37c2690287e37d308308d42e04f06041000f0000172b006e1b00810e300f00602e39a3990820715a90f401601002f3e506f45d2e70980fa10040841335742f07042d1136130684570db98a98b06a6806c90f65b67b00da24d15715824a0f00e57490e706561b0a66140e23352997ae1b286b18876916286f0060002402c67ae13f16218c7690e50000e26520ee2dc2dd0e55fe6550e20001ee3110f20f11682e81ad1245fe0e24e134b5e618c50b2c85e50e20001632f211813f18c1b22435090f2000c840e50f10005f46500ee0002842860e21244ea1ac6311851884e31624920e50001b11b64ca86c1882434c81620f218c86f0e20000604100a609b0a600001a0250330550b20d31bc1c114f15315443627827b17906a1737b07c2b865f40e27f50651be61b46e06a00047158f0db6806c96825b67b00e524a24d1581570e7065,
0x6f08308d08f0d40de3e21130bf0ec3c43ce0b761205561a64a02841b5db37b45602c3a56155e162b649c9ccd3cfb0686806c96825b67b0c9dcd4cfc4876857ac7492462dd2dc59fb3b1171f61f55fb1cb5d351d23651f06a0001be1c114f1540682a62a72a97b01e11e46817ac59c0d72352864e62674be0680000681e11e41731775ef6650680006485b662f01627827917917a2f66374b332b32c4b025f4b40d84ad2924fd2bcf7906800064d0162bf2d04d063125f26328e2924ba0160000160d82253115ef34135b4dd016000b3b60532b32c49e01600002e0c40ca7e3b910100100000283520b870839737b06508308f5db01601061252e0440ba43001000042d42e0d402e00004e05309706f0d441b61a3c856602c0b242e61db915c85793a53e25765bd37d0bfcb2d0fcb55e11141be1c1c9c10e14f1531544560f57b001001000053d06f5bf69905342e61d0973c83d30b241b54f5c85793e20decb0d0db915e1114430c9ccb2d0f10e0bfcb51be1c114f1544560102a72a92a67b0,
0xbf44c0db0000a60c93c45913ca7a13960bf5c309d0a60003cb3c55937747a10bf3957f909d5c30a60003790223970850953f30a100000b0c93c43ca0c006a00008308e3960100003cb3c50c000b00007500b00601045b0df06a08139908239a40606f0c442d4582e742e0910a10a60da3e202f37e06041c0624190060000bb0cb42b0da00004f0555db37e02f0cb3e20a600017539639c0de45e08940f41b0fa06237941906042f61502c0cb53037e2b03d63ca0b798a3d998b7a1cda5822af1c114f1531bc15443617355a5021be37b73580380a0a10a10000cb0de3ca11320127a27b50225c7183292b52ccf7980280d7cb0a100000e7eb07106a08942e0fa3790e902206a00039c7ee0710000b90c30c44770a169f02242b37b49108988a06a00007307402445f00e39b06f08100f02f01006a0c40ca7e33520280b837b3c839708308d2e73e25c85bdcb2cb50710555db0700100006121120600bf44c44d06507100004e0530970b00bf41b41c61a02c87387a3a537d06807000042d458,
0x5db1541533b62666483580e70e91fe42e0e30ec00027a27c1780e520488d4dd21d7137671af2d14d40e90004a76051ea89c0e50000e533249e2f518e2e11400e30e30002c935b4d40e70000e52e12e32f532c3344be0e50000e314031432e4b30e50001b43434d4f860e300003361001745b28f3da7065700da6d837204d0a100045858e28f0170335aa01300001300602a70a70c0100a100e08139958f0e30c30c44310de5c209142f0e13f509809d45d00600046208f0910935c20cb3f73ca05842d80406f8740e30000a146206a0e20b90ba47087530a3950990a10003c53c40c90e20000a10a60e20e33953960930a100008908a5c387f0d33ca0e30004613c40890d35c30e200039b39c0930a60003cb3c559309387f39b39508a0a10000100810a16436420df4613c40830c90a60100000b93c80c74315c20950bf5900df0003c458d0850c539b39763e3f508709d8740a600046208308d08e2e74616773944408040bf3ca8740d30a100000e0104620a1cdbcda0a60100003cb3c50bb,
0x6f02e3c80cb0da5db0550e300005705c37f0a100002863e42d02e0600d437f37d64a0d15db06209e00003361001745828f01439a08202188442e0aa0a10140000730746fbb1d39b08f0b242e57001404d58001400001901c00e0240710130ec09e28f0e35aa45b7060b90c457045f07242b69a6110ae0515db1464560130000ee0ec3e20c53e001e398122b356b50e30006102b00a745b59201e0b90c30c44313cb5930720776115910c542b6ae75b75a6ea7596ec42f74d53c14f1bc3e104d05137b37c1c15db09b0e81534541be15409e1513b62666483580e70e91fe61d0e309e00003361001745b0b90c357042b6d837204d0ec0000130a10ec28f3daf600ee5aa45b7065700da04d0515650ae15109b5db01300001745b0cb0da6d857037204d0ee0006103c6f602b00a745b3c70ec01e7064310da0d35910915db0510533800ec0000a706e0a7000593072077094f696115911510d10d26ae75b4319ab6ea3cc53c01e6ed75974d1bc14f0ce1c142f04d05137b37c3e10e809e1be454,
0x160680000170e306e01700003301700a00a00007408201400087e00a35200a0000140a728f0e3458641a02a0100f39a39908201e02145b08f09106842d0b042e3e00cb0da5db05500f0001757093da37f04c0da06800007307408308d02445f39b08f0ec42d42e1220b017f00f0200680606155a837f0bf0440625db0b209e37b0cb64a42c75b75a75974d07000f0006335310ec42d42ecaa12200f0200b03a517f45e0606155a837f0bf06241b5db61a09e0b25652261d117c64ae6be9aec145606842c0166280680001be1c114f1540162a62a72a97b01e11e46817ac59c0d72352864e62674be01600001617317758c0160005b60f10162a288d5ef34135b0ee0d84dd01600027827927b17917a2f663762d0f10005b720164d0160d72912a265249a2635d50ee0002bd0680680001757090a137f04c1120ec0005aa0170e30006102b00a745859201ea02a010e339958f08245f08f0910ec06f02e3ca0cb0da5db0550a70001757093c637f04c0da0ec00007307408308d47259017f0a1,
0xf10004dd6051ff33e4e9258f074f31322c451c0ee0002bf2d04d00ed0000a71e11e417317749e5ef1a72d032049a6052e435a4ce0a70005b615b0ed0a734935a64d5ee3104ce6615cf0a700027827917917a8ad1a81b862d0d72e27181600ed0ed00043009e0ba87a09e0002a62a72a97b01e11e46817ac59c0d72352864e62674be0ec0000ee0e30ec0d82ed5b60f264d15b22530e4b31ff0f123c62d0e30002586372c04d02d24d10f20004b31ff62d2b22c04e20f10001730f10ee0000e35b60a723c35a4d45ee15b6372d232b65e4b30ec00058c1770e30006485b615b64d62a0d70a74b310d25f26732b49e5ee2a434f4d05f12d20a700030ef321064e92bf5874e25b10a70004303811533bf0f55b67b00f174909e0d70a723c35a4d42d25ee32b4b365e09e00009e0d72db0a76500ec0e30a70004b311718132b49e0ec000f323012631064e92bf4e20e300030e0fc0a700022530f3105ee34034f49c2ec4cd09e00042c4320bf06e00004e05309723141b5db61a87a37f37d070433,
0x45c0c80ca4313cb0bf06800039801e0244610890173f901609b0680000b97e68760240005d710542b0170000c84d901600000f0165903970190df4615d70da42b0c73c800f0000850954613f326d01600046200f01301639958f0915c20cb59008a46126d3f301300001900e3c60a608a09c4610bb0bf4310d187b01600001339a39908f0913f92154617368493f301300001900e3c60a687f4615d70893f95ce09201300008308d4613f326d00f00007501301400f00a01745f0c40c90ca7e335245b07302439b0b83c80283975c8579552d405765bd5745b3cb514f12208308d08f37b37c0203e21be1543a562513b1145ac13a10e17f3b10a71c106806e0655db01607000a00007004406541b61a37d06009e07000043306e07007000058537f0600a700006806e06541b5db61a6221c10ec0a737d44c0bf45601601600006009e0e34567367ff84c0a70d82ed0ed0ee1e11e46817ac68a4a70a70005b615b0ee23223c34935a0f127827951c62dcc6cc70ee00064d22531050418131749a,
0x1342e5810b258b57001600087107907d3a93a002201100000d01201601188608106808308d98109242d06f3ca03a00d00005c17577311907b08f17f3c75a702c09200045f8a70010020030058b88b906701200003342a01200c08d701a1900f3c603a4310d101100045f8a700c011002005abd30b00c00002a01688606808308d0700a142d02b03a01600041041c54c0530700004584590d411942d06800003342a01208d0167013c6a190160007027df8c60010020030058776100a30dd20301201200000e00a00d08d45f2160220293c603a42d4310168860d13b308f0e143205d41900d0000bf0d33c403a00087e00b02a00001300f0d14310bf0d33c401600087e24e01300089103a41c00f00045800a00d0008a700d0010030058b88b906700a000006bacc8de5ce66f3810422a5d400a02a70a03903301300f07058f00e01901c068552d401220a602b01608a09c46145c0c84310bf0060000244610890173f901609b0160000b90c346101707000001901c00e39706808a09c4610b9,
0x41303f00001200c0c40c98860093c80090000ba0c53c401100000e00a0120c40c90ca0e20ba3ca03a43143201109b0b861156b56a4420920837925d25c85791292165765bd7c90291265745b3cb53b314f0701c115437b70d15306561a5dd1be0f56485b63580091bc09e47e27927b1798ad1b20a625f4a528003f0ea4b80090005610380571c13720651be41b61a51209e0d747e27927b1790091b20a625f4a52804b816948a1af0ea4fb4ba1100090003782bc34634ff1c4d212576718b4ce4b70f30a600012827827927b1790091a018b1b210d25f0ed4fb2335fe1374fe3394ff09e00006c06b40f09b00044230d09200007c08d87230d0b844201100003301100e00c0c40c93c800c00006a0e202a0b90c90ca3ca8910bf03801100000d8bf28f13e15c74601102288608109242d0de0e041b15a5700b240f0a900d00005817507b57009f09200001641b41c04a04b06c0b143302200053215a0b257001600000e0ac0113a90700290168863b308f8730b00b142d88958b40d01100004b,
0x2220388609e0c445b0f809e00001209e0ae0b24310d33ce3d6f6009e0004600a90d507b09b0b042d40d0e109e00001602207c07d2d70ae0b10b20e057058b45e4130910843aa09e07045f7e15c8cae37302c02200042e04b88b8aa3cf02837109e0000680720777ee08200e0a639f08909e6110b740f0d50680003cb3c587f0a600003315e45b0920e20b909e00042a8770940aa0fb3c60da04c0920000120680c93c43caf6006800003307000d09200d0000ca8b207000001202d88606898107042d06f3ca03a06800077311945b3c603a4310cb07000003342a80707009238702d3c60aa20b02d00045f02a00e39109200000d3870b701302d3c67355980794590700000d103a43102d0000ca0cd0d442a8760c20d042987507a04c5d601300045f01301200e205f604293c40cf45d07a07b02d0fb3f504c00d0000730748a70010020030058b801200d8b9b95c950c90ca06700928f2d70a900f88646007b53909b0de0ba3a54323d906561a02c00900001602208d2d70b10b20e057058b,
0xd33d60677bd61a05101600009e03638743707042a0134580aa3c6f604293c701e0210d14310d37d05db07d0915b403700045f7de037036429007012f600c23cb00e3f901f3847e101d3ad03600001643707042a4580aa09e0793a73c701e08f3a509e0000730740050120a38bf28f7460a78860d50ca0a946007b53915561a45e0b04320650a300087188c0ac06761a0d58890ae0b24315700d306256b0d50004055390530d50000164370a62d713e0ca0a700000f0ae0b24315db5700d30513d642b0bf0a600001206800588609e0c40c90153c801900e3ab552d4012270d0a300045806761a3c70190aa06f02e3ca3c90550da09e00002115508f3b30670006330010020030058b88b90670050000330164370680c40c90ca00f0153c801970806800042a87708d0aa3c73c600f01e0210d14315db0bf4297d006800045f1590160000090688bf28f74609e0720777ee01400e39f0890166110ae2d740f00900001815e01641441b07d5dd0570b014c45e0160008a70010020030050a3012,
0x5700b00e00920b942b04d3720e80030003da0da04d0fa42e09200000a00345b7060c40cd4310d309207e5b40030003c63ca0c901b00001b633aab0033cb56300a04b45bf603cc01e42970643176f75b75a76b75976a7ea74d7d01bd14f0e807e5db07c2491be55405c42a1510a01c15b63585423451530d527a27c1781795fa0a50d926f4a827f4c01600704ce1b40030000e70a56f34f81b86069a026475c0704ce2ad51409e2800a500064d0d50d926f22527f5ee2ad2c90a54de0d50000e70a628029c2a30a56505140d50002f50162ef0a60002242414e90a50004b74bf29009e00016016f4cf0700000a50c564d0272eff2706c5b1f2658727f2805ee1b42f53025063624d60270000270d922527f5ee2ad2be4cd0270000e701629c3326053604d04d42be02700049a49e29001600003728f0160073870700ae0b10b24315700e00d33d67bd04d0fa42e00700045f633c9b001002003007c9a09e7e101a0d600e0270070002d753241b09e0000163874370700ae0b24315700a607d458,
0x6ad4cc21d7130b70000e70e588d4dd2ad2ae4d40d60001530e70e90d500004c04d2000a50008775360580b942b20004c09b0000ae0af2d75b446009409b4590c509200000a45b7064310170920b85b40d300a0003cb3cc56301e05c0bb0da42a37237c5360943b62bd0530e814f4565db1540c63e11530f55b635809227c1781795fa0330821816352c12d14d426018e4c02644d009200064d0a61812806505cf1a73012ef4d42be4d00920004b809e2eb08200027f2804bf06f0001600701b44ce03300001200503345b7468bf0c40cd45802e02161d0823ca01b06f0aa0120000cb0da0554310d35db5b409108200061a3c70aa06f02e3ca0550da02e00001200503345b28f0c44580820923cf0ae3da02002146007b45e0b03db03300001a0aa42d0b087307b3d40ae8720920000cb08243161a0210d35db0915b40820000cb0da05157008200001200545b0c40cd42a4580aa01bf604290cb4313c70210d361d0555b40915db03300003300545b0070777ee08201901c00e70643100328f,
0x42a87708d58b3f907a3f700c00000c00d00906a01100e08102a07a07b0125c8552caed4008f3af3720e84290c00c23ca0c742f15a4607e102c37300900042a00913c58b078701a193c60c00d23c40cf45c42f0cb00900000d06a01100e08102a07a3f908d01200d0004688740b635202a00007a35742f0c30c73c801200042a00908d58b3f907a3f700d00000c02d00d00c00000c42a00908d58b3f907a3f700c00000c0955c20c73c43ca0c000c0004660b60c24295413c400900900007d07e3f900a00042a46604c04d42f5c107a0cc4650d302a00e55f009000075009aabb22bacc8df381045d40050a345b0038860120720777ee01400e01901c61170643153c01709209b09400a7467f80b70b90c442b75b75a75974d14f0a51221c137b37c3cb3cc4561bc7f704e0530e81be1542005db0c64543e12665b635843d0d50030003c73c60bbf624566680a50b76a837b37c6a92bd1bc1c114f04e0530e87f75db2c51be1544542665b635843d27a27c1781795fa0d62613782c16356ab1f5,
0xba0c00c245d3cb07a00e01f5ad0203ad01f00065b67969202a0c40c90ca5613ca3840c03f907a4293c801901c61e66763f6a56ae75b03707875a6ea6ba66b7596ec6bc66d61113c3f774d12214f53a06237237c1921535365c85795765bd1be5745b31543730f56483ba3b939247a4793585716716746c066f6b96be5b05735eb58417902a0007de00f42902a0be0c015f45d3ca07b3f33840c77e11223f442f05902a00042a13c0780374290c00c24593c664163e03f00078478f7de7f64560370004290c215f3f30ac02a0000370680850953f95c207a3f37de3f700f04d0c842a00f00000921828f02202d0784810a902a43145f0ae0d33ce3d60bf0220000ac88b5ce03800070f61102d00000100202a07c2d70ae0b10b20d27e145e0e057058b3d63f50910843aa135025b1c02a0003f95c20b206c54106b70f02a00003f02202200000945f00d45b0c442a0aa01b03a4310cb00900000c0c40c90113ca03a5c33c807a00e5c158b15a4390380603f608308d5c8cae3720973f300d000,
0x50e00b0005ee5f11b500f0006487b01c71a238a2ff45528830438e5f262c28933738f6b082c4d02d15ec17a4f800b00042a4660b60c258b42954104c42f5c107a0cc4650d400b00e55f007000022aabb22ed800f21828f5c500702d0784810a94310050ae0b145f0e00ca0d301b3d60fa0bf42b00500000701f0070007ce7dc02d0780a90b10b27e10050e01225700593fa00500004904b0a709541c01f00013e15c00a5c25c50b23f30a902d05504b41c01b00000f01f45f03645b0c40cd42a4580aa01b02e0210cb4315c20d30915b400f0000020200c40c95610153c801902a3f913907a3f33f717506243937204e03600009570802a00042a87708308d3f907a3f304d3f702000003f02a01f7f60c40c93843f95613ca07a0c042975b71c71603707871471b75a71171a75961113c74d3c812201914f3f744844645a74171770b53a06237237c1533a55361471031be7c78061541021433730f56482aa2a52821410f73580fd68372685b7536c785c0ff1425eb58417901f0007de036429,
0x3f50e879237201f00042a00709458b701a193c60c00d23c40cf87b42f0cb01b00008e3882b627e00706a01100e00baac00f45e0e03f558b42f0c756101200f0000c24293c40c778442f5c207c38458b15a3f53f67e109d04f3753aa02c00f000aad6df4293c40c742f4315c207c09558b15a3f53f609d0e00b618055f37466663c6296245df3cd3a73b337500b5607cc7540a06481ef1c602c7b03aa78666062762665f6dead1bf3c356d91bd14f1c115321765c82a7306cc65d82b4ce2ad2c35eb17a4cc2524f82d12b34e13504d04e52eb00b0000d245678667b6305f9acfbd5c22c645f362e67a6dc6d91bd1c114f15300b3720a06487b01f41c71a25f262c6756766b082c4ce2ad2c35eb17a4cc2524f82b32d14e13504d04e52eb00b0003a83682ac2a03663a629533a39000b0d925d30200f6811731767ac7ad7bb49800b0006487b01a238a455c6b28838e28938f6b04ce1b54d100f00000b1e01e417317649e28028b2a33344981cd25a4b031e00f19c1981a25e76b049b1656092ad,
0xc30c442f15a43c00f00009207a5c158b15a3f604b43c0c40c943904f3c800e3710970003f55c301158b42f0c73c43ca0bf09200042a00c87658b0aa3c60cb43180442f00c00000f01bb9506a01100e0925c504945e0e007b4607e10c842f58b3f55c8cae7d602c37300f0000b60c24293c40c742f5c207c58b15a3cd01f09d3af02837204e37437302c7e10a05c45b645677c7817865d7a10a475d46dead1c8e6f57076d91bd14f1532987b01be0680223f60777046dba1525902e17a4f82d12c14d00920000771f5287c916eb4ce1b41b52be4cf1711d67cb18f1974bd07700007717917a8992f66984b518e18f6bf0770004985eb64d27f2902b55870770000d925d26f03fc91c904ce2ad4cc06800003617a4a24b527f03f00049649827f03600002904104e6d97510221caa4c6db85437402e1c117a4f81ba86e1f020a6fa02200064d5cf27f28049e02e0006480221f51f928b8ae1b569618e1f04b402200002217917a8992f66984b518e18f6bf0220004985eb18f2b94d40e4022000,
0x8ae1b40d50a32fc4cf4d55750b70001d51da89b89d3fd0d500049818e27f49911717128548c0b70001be1c114f1531540f55b67b00e70a51ca1cd0b20a70a92412454f30a50001f51f61f94bc0b20004f802e17a0a900022822c4f20a700009b1f51f61f98ae1b42ad0a30d74cc22822c72c0a50000970a32102854b30a30005266061712284cf0a300009b0d725703f09b00001209717917a01b22c2f60244b529b60609b0002412b34e90970001711de4d60240004f82412b34e101b0004985eb64d27f29b65065211728564f4e924151401200008e00d09207a09d5c158b15a3f643c0604390c30db5c200e0953b337e02f00d00006a00e08100c0120930947925d27d637237c02f01b07a0e00c25c115a37329802c7e145600c0003fa0e806542937302402c01b00001209209d5c18750580620b93a40783f64293af04f37e02f54629802c7e146401200008e01209209d4685c10580c24293c40c73f65c209504f3b302f37e00c00000c00701b08e00700000f00c01109708e09487845b,
0x6857ac64d5ab27f28024625125249e0f60001be1c114f1540f25b60ec1f51f61f90db0f41ca1cd0b20ec0000f30d84cc0f12ab11517917a89c4e12e14cf2f60f40004ce0e72ad4cc0d70e30970a33435fb2855140f30001e11e41731775ef2ca3606050f20005b60ec1ca1cd0a70ee0d80f111517a4f81ba86e31432e4d52e16fa0ec0002ae2ca3604dd0f10000e70a92412454f30ee00002805c0720ae7570e50d82d90e917917a55e2f60ea22922c0244a227d27f2805204dd3603504d53780f90ec0004cf01b2e10ea0005eb1152292ae3604dd0e90000e709b0e50000a56806825b67b00b71581570f00e519419686b0b70000d61f51f90e41661ca1cd10a0e50001ba2456bf0e40000d61ca1cb1cd0a75051b81ba6c10d60002290a70a700027d27f2804b40e30002290db0db0004c38831ba0df00022822c5270db0000976062102854b30da00048c5e219621021422c50c16c1b86c10d60006857ac64d24624f2512520e70b71ca1cb1cd0b20a702e0b70000b71f51f61f97bb658,
0x62b649c9ccd3cfb02419b19c7b01e11e46806941731771be1c114f1547ac59c24f25123531449f16f1710da2c94f5024000024680c9dcd4cfc6825b60d61f51f61f90db0a81581570b21ca1cd86a0240004c32410e41964e11d511a0b20001be1c114f1540f25b60241f51f61f90db0df1ca1cd0b20240000a70d84cc0f12ab11517917a89c4e12e14cf2f60df0004ce2ad2c94cc0d70e30970a33435fb2855140a70000241ca1cd0a709b17a4f81ba2412452b32d186e3144d52e14f32c96fa29b51602400002e0d81150f109b0000d522822922c09b0d80e90f117917a2f60244d52e10974a227d7132044ab0240005eb17a4f80ea1ba0d50000b75695e162b649c9ccd3cfb0d57b01e11e46806941731771be1c114f1547ac59c24f23531431649f4be16f1712f40da12e0b70000ec680c9dcd4cfc6825b60d61f51f61f90db0a81580d51ca1cd86a0d50004c30df2ef2fc0e43224ac0d50006857ac0a864d65a2466582514ce2c951d2364e10d50a80000f61581570f00d619419686b0d6,
0x9b1ca2282290d617917a2f60db2d10972e14d509b0000a81f51f60e91ca1d60e42282290ea0270a40a30d70f11150270000970a334352628551d0a300015302702700017a5261ba2d14d50ea0000e95691146d40ea0d72574bb0f117a1150e90004b1285f324bbf31171264f865833514d50ea0001530e702760417a2364bb2574b127d0974e92ab5140e90000f40a41534ce0e72ad4cc0d71b40a30e40000a809b2282295690b21ca0d617917a2f60db2d10972e14d50a80004f17131712042064d536060b0db0005ed2060d60d71150f10d60004e70973434f11715f00d600009b17a4f81ba2c12d14d04d52ef09b0000d52282290b717917a2f60b20d72e10f14d50b20000e90d70d80120b70001530e702717917a2f60a81ca0b72284d22ad2be0d60d70f14d52ef3780a80004e70970e34f16f37131712042065141373244d32f44ba0d600086e4f820632e0972574bb0b70000a82280b20d725703f0a80000977132042064b61711d64f10b20004cf86e17118e4b50a80000b73d45e1,
0xc85c20950d215561a0a300007807c5c20c30c74390b659b0180005c300c3f502b08e0bf42901f00c00042a00c07a0e05c104d4290bc0c202045a00d0003f95c307c3fa05905d42f5630d30d43ca46a0d100c00000721828f5c500c00f45e0e007b3f95c34812d700d0ae00e57058b15a3f508e5c8cae0fa7d642b3730bf3d402c0070000b10ba0c506b70f3ce00f00045e0e007b48142f58b15a3f508e01806041400d0004590930944604810ae0b15c245e0e00843aa0383cf3d402500c00000f007b95c9501100c00d45b0b90c30c44294315c23c407c0e242f00e58b15a08161a43c01f09d0e03a43af02802c37237c02f3b32984560243fb3f65c81235bd7cf1205b3cb514f1c11be1540277b06941731e41e11777ac59c25124f0f50a42350162ef49f3140070000f25b60273d455554b55354509b1f51f60a81ca0df2282290a3d3bd59d3cd5a51d0270006480a817917a4bb1712574b12f63143164d53626960a80005ed2380a84b10d71150f10a80002853144bb5f01710a80000b2,
0xd60d72574a92102a34bf29b4a70d60000a837f1c10db64b19b74b17901b1811f51f61f97299f57289f40df0d70f160a16f0eb4be32187c4f93514ec0db0000df6f389c2b34e10df00010710c4b30df00001b2297580e40d72570df10710978c12d65164e4de01b0000970e36526351076510e400001b1601ca06f6505f50d70d62c92ca4f401b00001b0d72570df10978c12d4eb2ad4d801b0004a24b527f0df00001b10710c4ab01b0000e70b71811821f61f99a09f599f9f40334ce1b42ad4cc4cf0d72ef0da1de4b73214be0db0000db1a71a87584d40b71b42ad1794d516f2ef4d03504dd60a0d72a30976350b700003302e0b21ca1790d60d70f14d41b42ad86e18e4bf4dd2412a34f80db0000974f81072a36fa29b4b40d60004ce1b42ad4cc86e0d718e01b2854aa0b20005a236f36c36935879f72a7660e77276f77640334ce1b42ad02e1794f706f18e32232e4cf2ef4bf33260135050d0a800008e0a34290b90c215f3f30953b30150a300004d05005169726d3f604f02b018464,
0x76074872371175976a7c479b78976274a72574d14f04d8784561220d23cc0211553e124915302637204e1be37c1540f56485b60db20c19f17b17419e1f716719d1f101b3a447344b47436d36a33b45117d44a3580e716118374e6786f078d74c6bb78b1641841e34ce1b486e32e60100c0000a85611c101b1811821f51f67299f57289f40a606f19b0df0d72570e92931094f934d4fc01b0000b764b19b74b17901b01b0000e70d61a74d41b42be4d04d52ef0b700008d0a837f1c16140b71811821f51f67299f57289f40a606f19b0df0d72570e92931094f934d4fc0a80004ce0e70332ad2be4bf06f29050f06f0000b764b19b74b17901b0b70000e70b70b70003f65360db5611c10e41811821f51f67299f51f97289f40e664b19b0df0d72570e92104be4a70eb06f0db0004a86f389c27f2d14d72ad52a0e90004ce0e71b42ad4cc4cf0d70da0e61de4bc0e60000e464b19b74b17901b0e40000e70d61a71a822c4d41b44d516f2ef4d034d1444f32f44ef0e400003302e0b21ca17906f
]
private def chunks_g0_6 : List Nat := [
0x31431649f4be16f1712f40da2ca5ef12e01f0005b67b001f1811821f51f69a09f599f9f40f30d84cc2ab2ae5ef17a2f689c4cf2e14e101f00001f0d806f1a722911517917a2f66354d50972e101f0000d51ca1cd06f11517a4f81ba86e31432e4d52e16fa06f0002ae2ca3624d31494dd06f0000e51cd7580ee01f0003f501f08e01c00042f5c107b0c846401800004c04d42f55f0c301300042a04c04d55f00d01307a3f73f805507c46437501e0d002054300d0003f907c4640d002054401d0fb37d01300042f5c107a0cc3f94300fa0ac00d00000c00d4290ba0be42a0200aaf603c600c00069726d00d07a09d0130c50c646407c0945c23f704d0510c33f604f3c801c5b401800d00042a04d3f73f805507c4640d00200aa3c661a0210d14310ce56105c5635b40130130003f95c307c0ce4645610c60d042a05c0200e837700d00000db9500c07a09d0e05c10a345a6956c66c86f66f872b0b90c30c44294315c23cb56301707c6af6b86ca6e76e872176f75b71671475a76b7c1799787,
0xd42915f3f307c3f40200b90ba3c80c74310bf0c156046006542f0e00593f508e7d602845b7e101e37300c00042a059b770135c307a5c10be02087f0aa3c60200000bf0c18713c672e0130006af6ca6e876f75b71669726d71475a76b79976072371175976a79b7627252bd00db79b9514f69c0130c50c63c845607c0c35c200d00001301805101c01f07a09d0e055f0c30c46956c86f843146307c45601201300004e04f3f637272e01f00037537401e0211c11550957e13b602843c3a48783721be37e15401f3f63fb5c8129f175bdcb212606f6485b67b00700123ca7cd09b1f51f67299f57289f40a70120000d82613782c1351f1cf1b0a50700a31811824b70700001a71a811517917a6f30a500086e4f81960a30000e701b5690121f51f67299f57289f40f30120000a31a71a87584d42be4d02645b103f0d77b80121790120000a91ba2d10972e14d50a30001e11e46811731777ac59c0d70d82350f55690162ef49f31406f0000243ca0a53d501f1e11e46811731777ac59c0d7235,
0x73174274741706543c0b826902f02a75e7687717401927347917d57e97337807d47e866e14f1be15406b6487b040e43a43f7d166c86277f7d27e74d03782511b60d71b15ec1797b80ef4ad4b716948a35a35f7cb4e22b16111f20090000a03791530f506b0006487b040c43443e1931367a97d87ec7378177aa7d97ed6ee8184d01b65ec17a4f804e000007b7901169c01c04d05101f02b07a45d0c455f00e06a4390070003f55c304e0b90bf55f00e02b02b0008933c40c904e0000c30c887b03800042f5c107a0880c75c33ca0180bf01c00042a04c04db77b97b960074315c307a3f85c105500d00c0070000be4390bb0bc8713c679200d0003c40cf4390cb0cc8713c679200c0008040135c13c40880d3879007000005007bbfc8de5ced8f381045d400c21828f0205c500db950383f95c307c0b02d74810ae3fa0590633f55c8cae01c42b0bf37301e3d400500009d06c0b10c506b70f59b03800057048107b07c3f70200004590944604810ae0b15c20e00383cf01a3d400d00000c00e,
0x8ea91d9504d03780d70d81b61b15ec17917a4f92b14fe3194e213d0a902e0000490653f44323790897a27a67a77a82231c015f153cecd5ed99dcee70e9fed9cedd5fd9adcfe71ea0eda04e6485b67b00233af02e0d925d06134c2bacefcee06202300003603f0fe16517917a4d16f31ae0620004cc4ce2ad06100006102e3d202f19236e33c4507b573d1aa73b7b41bfea10a91b64d002e00006207d06102e28b28c31d3f8e73e724ce1ac35f4fa18673c73b4bf1dc4d102e0000892b92ba6ef4d473f1ac1504494d09d219271d1b54f91954fa06100002e0a91ae17917a5e007019236e45273d20d73be74e725723143780d760006102e0001bb6485e00701659d271d7b823b7cb18f4f32ea4b50700004d04d11722d02ea4b560032f0700006406597440230230001e11e46811731767ac59c0d70d92350f556a49e28b4982ea3164be04e0000230b10cc0d16487b019919313652d7378173ca0ce41d5406ee8184ce2ad8b03304cc25204e0d73d23144aa02300007d0d13f843245c009095,
0x7c3f85c10be6c26f2712009701a193c60bb08d0d145c0090004590bc3c955f3c85284854180093c65600286696a66b76cb72075676376d74072d6b26ce7387787b18e691a94d9bf9cd6b36cf73a7797b38e891b94e9c19cf66e1c114f1be02343c0b826902f3b615406b6485b67b002e45c59604e3b10893f406203f2511533791bd2d509b1152ae30c00900007034834c0aa03f31931d72c03f0000a53790a709b2cb2d32d50d703f3084f303f00055b0a71d00a80a70002e62ea4d30aa0004d15ec1862ea4980a80001ac2305ee33033150c0a70001bd14f2d50a90e309b64d65264f4162f74d40a50000a931931d0700d72550612e62ea7f24bc29b29d4bf0700002d50e309b64d65065256e0701886f328312c5ee41665507000017917a6f309b00049a49b64b74929c2a22ea6504ce5b20700001ae1b63674d04d51d00620005a236e36b33c7b577b73d73b77a7b44d03780d70d81b11b65ec17917a4f92b14fe3194e213d0a904e0000955a264065974447540c43443e1927a97d87ec,
0xd102b0000bc01502b02e01e15509554900e45c0d13c62695601be6696a67401549bf6cd6b16b36cf7330283a23b60376811737ac1e117703f0d82fe68a49f1fd33849a1654a802b00049e0f53303811bd1e049f1d030749a18812c27103f19b19c6062c94f503f0005ef0622ca60603f0005b67b00620370d80dc1533811bd2d509b1152ae30c0370000371a41a74d435e4d01d04d50370000bd11b0690a907017e18118227131d6617dc7f918a4ce4314b773235f7cb0370003c93c701902e00043c56304806500e3c901e38002b00004c04d78478f7de0090ca45607b07c3f700900042a00907a3f73f805507c45603743956201e0cd4597353c613e0d14310d356105c54300e5490090003f95c307c0d30d44595c50370550915620215b4009000007429370009b950110b901c58b15a02b07a0e045d0c20c945a3c800e3714390603f608308d3f30070003f53f95c302b07c0bf0c17920914685c53733ca0880c906046a43c3aa02c7e102b00042a05805cb773710134315c300e07a175,
0x3f60223af3882b627e00b00b0000287353af3882b627e00b02b0003f508e0935443b302f00d00007a0880993f53fa45608d5c85514af44339f7d602802cd45d88dbd5bd544cb243b4ae55037202fcb51c114f7e14543b38781be15406f6487b03c23e33f100c3e04284a454d4384a654e4d035b5ec1797b82b160132cf862554b700c00008d08f00e7e145404a3a406f6487b03c23e33f14284a454dd49d8cdc14d03625ec1797cb3347b82cb2b14b72554e200c00042a04c04db77b97b960090135c307a3f85c105500d0090007023c4b970093f85c1b9605580443100c00900007a07b0880995c30ce0d346442f3c53aa0d10283c6009000007aabb22ed800942ab79b9569c02b4297458a30b90ba01c3f307c3f406303707a0e00c245a0955621550070003f55c30bf0c179237301e0213e003700078478f7de01f0c40ca55f01945607b09c37205337315502b000807b7700942973615f7ff7fe3f351e07c14f3f405905d02b0ba01c0090000134315c307a5c10be02b45946072e3c6,
0x15406f5b67b004a02b7cd0162512610220552c92cb22923c09b7490a31f51f622527f27d5080623321906f31945f02e14b300d00049a5ef131d344cd81c0620000162642eb2eff275b1f2606217a09b2cb06860601600010820a4b94ba33206800064d04e19033458750710f3624d523824471306200002206223c2c92cb4d409b3620161903346f31946bf0160000550d74e92b109b01619033260529d6f306200064802b0d826115356902205523c2cb35335b09b4d0f2611df294d516f5ef33449b2f44ef02b0004dd2ab4e92e12e34f33624d03514d50550000e702b2642eb2eff275b111f03f04e17a60632432e4b902b00049e64d27f58704e0001b61ba2c14d04d52ef04a00019032c60603f00002202b01617909b2b14e909e25502b00032c33260502b0003503604d002200008808a7817847865d7a47aac5d46de00d09dad1c8e6f56d914f3b302f37e87843c0b60a41bd15302b3721be0a05b67b006800b5c438902c0d25a800b00000b5a7077a4c6db2598540a92d12c14d000b,
0x73546655f0cc02300007b07c3f70160000094293700160110b901c58b15a02302400e55f3c80c70c94315c207c0c10e00600925c8cae3737d646043c02c7e100900037106a0604390240003f65c508e0940c143103802300042a05805cb77b97b963710134315c300e00b07a09d3f73f85c107c0be6c271255f3c85284854183c900c02f016459701a193c60d146001600026943c0230d145c0950160160003c65600286b772075676376d74072d7387b19bf9cd7ab7db7f08e891b94e71e7337b273966e1c114f1be0230230003dd5c402c0655480160003b33b602809587b3c60d100c0000bb0bc8713c679200b000009809b79b9501169c80301c04d05166a6a76aa01f00b0b955f00e06a4390090003c40e20c70c900e4315c255f37537407c00c45e00b45600d09d39f3aa02837202c7e143c87837e02f3b30243f65c8123f225bdcb21203fbcb514f1c11be15406f7b002700b0003f53fa00d08d0917925c85581237d602c544f225575bd372cb2d311207e1454cb53a41c187814f1be,
0x64b19b1790554f934d2c14fc50010901b00029331e6f378c12d0550000e702b0551790582eff275b111f7b81b84d53627cb32733408202b00009e18132c0586012be2c13514d41a763521386e0580002902936354c009725705800064d0a61813340480531b42be5ec2ef5073624d50550004d45ee1a727f5cf05300029029332249831f7580480003e33f14284a44384a64f903300016f0331a74d41b44d502b0003600222ef4d41b44d502800047c73e7432d82d62d47b97e07f38d690c93f0b20270003f509d3b60263721be02302300001947337237c1be1540f56485b635836f36c36945179f72a76672876579e6784ce5eb1780243f50e00230240000912be20c0672c91f73b61f126032232e1e36010240003f53ab09d3b60db02300007807c09c3f909d3a70180000180160c646401600042a04c04d80701646402343142f0d00ce56105c02400e01d02756202143c0d44660935b401d0000480493fb02700037e37d01d01d0003775630530d48715620210935b40240000d13c6019,
0xb07a09d5c10be01502e01e3b33b609545c00c0d13c638d02600b0004296af6ca6e875575f76c76f75b71669745672476179a99b9ab9f07ba7e27f48d590b93e71175976a79b7627252bd01db79b9514f69c0160c60c80ca6a76aa04d0514315c201f01b00e55f3746956c86f81c137501e0217e143c87837e1540123fa3f55c8558123cae5577cf1205563721be7d606700d06f5b67b004a02b0230d826102402700d0003e03ca00d00d00017917a09b1a81b82cb6351f69a075c6061714cf02b00049749a18119010f4f8228713027000293d3481c4cd4d01a74f81161317130240000e702317917a09b1a81b86351f69a075c6061714cf02300064d023024264f2711f03f04e02300049a5ec1812be05302400029004818149e02300007a09d0e00120120003cb5630d28784393cc1220213e16956c86f81530243741c137e1540f56485b601b45e0e00993f508d4af443d88dbd43b4ae3b653702719b68e17903301b00002308d7925c81237d6067f225bd3725371becb212001b3fa02b,
0xbf42b75b75a75974d14f1be15345404b02d37c5655254af4824434127bc7c07c37c57c641143b4764ae51a1540f56483dc3e440740346c67240b46f51500c19b68e17903300300001901a3af7dd02600f00007807b09c5c502d1550493a501a37300d00004d05900b09f0173f400b00007b4680b00b143200b0005c558b15a0090184604810ae0b143145e0e00880993f539f3aa00b0ca5c85514af443cae5bd7b67c07c543b4ae5505b3cb537214f37302c7dd7e17cd1be45415304b37c1540f56483c23e33f14284a454d4384a654e00c19b68e1790330090004d05ecf790d735b1794f92b14e200c00000b0bf3cf7cd02500b0003cd59d0260d33cf5650d287d45400b00000900f45e0e007b0880993f55c34600ae5c80cacae3734573aa0bf02c7cd00900042d0b045e07b0880994600ae0090bf3aa3cf7cd02500900087959d0d3009000007009018bbf00d7367458498a33f33f400bb950b90ba01c05906303707a09d0e00c245a0150953b300700042a05905db77b97b960134315c3,
0x60070080097df00c0126ac70c00d14600f0443fa01008b58d7743e600d00061006900c00d5c204401500d0000690030040050070090155c21463fa3fb04202d7570103ec39339704f0893f40100000690030070130c70c83ca3c477406e0150005cc06900300700942d3c60d10bf58d06ea0da0e01300006900700900d14601304200b09600f42f43180400f00006902d00300400500700975756501000f01142f01300003504304706900700900d00b14609600f42f01146209139575169b42b0120000040090383c60cb0d187b00f0003f70690030075c22e74620c73c477469b3f300d00006900377d77546200c0003f80690030072e73f646277500b00009000369100a00000300400548300900070300400800011b0030070000dd0030060008430030050007da0030040007dc0047f918a0087027030060036ac2d900a00500728f7225c502066a52b6a749d6aa41a009c8df381045d400b00d09f4318725c20ae0b006c8730993f53fa06308d00f37237301e0217e17dd5b40ad3d4,
0x6050190000196017b835c01900022d22f78c1b235c60576718b3034b70190001fd8eb97577f7ed4d01b101825b25e48a2cf4d10180000182bb2cf4ce0180004d189f1c42734cd4b58a12a10180000180195ae7321ed1ee5072cf4d448a1b125b0170170005ec22d23001925b25e49b4842a10190000191ed4971c31c44cf2bb4d60190005f04fd1c320250c3290190001fd97571d9d277f4d01b101725b25e48a2cf4d10180000175a12bb2cf4ce0170004995eb1c32bb19a01700039b07100700e0320a20810120007dc00977d397f5003d27740400e01400f00061000300400700800900d03e00f00c6ac70c0120440167a039760e08a09c58d7743e600d0000030070094203c60c00d258d75141e01600024700700901201004201102d37b03c7574224450c30120000030040070100120114805ba08c3950990100000690030070094624203c62e70c05ba3c40cf0120000030073e93ee2e70100002477b70750070095bb4803c658e77d0c00d280f58d3eb75103c37b04141e00f000003,
0x4e201a00001a3324b716f1c54d521f23e4ad1e951401a00001c4d421e01a2222246f301a00021f23e09b01a22201c00032432e4fd01b00051351f1e901a00031e321322dfae153b03fc4fd3564d021f6bf28d0174d125e2734b501700064d01801a2f52ef49a0180001ec32c3323fd01a00023935b4d4019000321dfae155b63b03fc64d4d021f23a01749e1ec2083fd0180001eb20751301700006918a00700942e4623c62e75c101446168667731a56501400008608c18a00700975169b0110ab6134700cd3c547200e39909301400000100200300400500600700800900d70a6ac0757df03e0125bb60e0733ebb1c03c03d2483ef39575169b79407258801400e5822af14f08927737641e41f02915304104438237b75d77277677777d6d66d16d06d371f7347917f06c56d271e7337807ef3986110af38b3a11543da87102c5a93d95ba0f55b642604741b14687b35801727a1e527c1e71790180192fb2f14b818b01a1af3554d41b171300d00076778c1b201a0000191cf7327b835c363,
0x300a07a07e3ee00f0000010027dc06900400900a4265ba07a07b4653f05bc07d0d4b1c42503d8774220880cc46300b00000300400700800900d00a03e00b04500f6ac70a00c0167a039760e08a09c58d7743e600a0000340450010027b70750090120735bb4803eb03d0563ef3e8b1c5bc09400f0000390080096ac075012f5000f03c37200b00006918a00600700800900a7df6886ac68904504670a70c00c00b0430150107a03970113f508939558d7740983e614646700a00006900700901342d4623c62e78040bf4614671460913fa39b08901000003406900400500700900b0100147a04023b50114305c1df5e103b43fe0174610b942205e37b31a27671500b0000340860870880690040050070093f575169b7943985883c40e20c70c900e42c5824252af39958f14f06638537a31a6da02c3a102f0a47e138605e1543ec4721461533d44690f55b67b002801901817917a2f601701a2ee2ef4d523e3624d625e4cf2b771329929a60b01700001a20801b34d4b71c51d77b8222,
0x30070095ba08408f39f31a7573930140007dc03906900400500700977677d7756d66d16a258b6d06d373483c6a16c56d273366e00b01214f01046507a07e01377469b4663700400be0bc3ed37142709d42303c0b859507831a69e3d01543791533e63803aa02c5620b34530f55b601421b19c21968e74b1e717a1e501528027d30f7131b351c69db734fd18e4b40130005116500150000141e51e717a0160151ce1cf1d04ba18d0174d41b44d50140001b12d171301700022d2304fd18d18e7671b14d516a1714bd01600000a0140151d05ae2f52800140004d000a23f3782df4d1015000b4f73200a6a049a20e28049b2df49701400006900300700900d0100130b146507e4660af59507831a4647515640130000070093c63c455d04f0540cf4394530cb0130007dc06900900a5ba07a4650133c60120bf0120000b470a72200400987107970f5950130007dc0073c40d34253c503b04000e0810120007dc06900f46501000b4260c100b0007dc01000b05d4260d442500b0000de007010,
0x1b00034d351f1c12549a01b3113323fd01b00003003b00731a41f75122b01a0000070190b943955f00e06a0190000316100690040050070093c455d0e20500c70c900e75178855f3740406c46b643c463b2887914f07c07d4640b57e102c3cd59431a37c15302f3aa09915402a3ab4683ec4470f56485b67b001a1e617917a1e70191422ee2eb2eff11ef612a7b83651b25863274d51b64ba20671301900002201d4d036201901c31e4d12f43064b8019000351f1c00a12501c4d42c94d51d82ad3055b260527227f4c001d0001b13620194b78a601c00064d00a01a01c2eb2eff1112a58704e33401927f4841694d53655073564ef01a0004d05ec00a32132201949e29b27f49f1d665048a5b201c00034d351ef6f1c12514249a18b3340194d51d630549b2f45ed1b24ef01a0001b11b60ef0190000030075ba08809909a39f31a7573aa02c5670180007dc0390690060070096137e442055e72206d0163cf56554131a0c05940830843eb5b959708a3a709146701700070f003757016000,
0x1c000ef6f1c00300400500a12514278a6b449a1916a449b1cd2df036061b456a301b0006107dc0690070093c455d0e20500c70c900e75101a46307c37e3ec02f02a01900000901901703c37201700005605a05b7dc03906900700977d58b37437000e77401201046507e4660197220160b15950785bc0190005610070cf3c50cd4390190007dc00400500700901337337203c0177a01451301271214807c77c87c97cf12012612f1430190ba0c50117220163ce01300003100701801972201601b0b977469b37004068631a37100e56601900003106900400500700900d3ce0c70c901a6113cd07f0805640507517886c43c36b6463b2837c14f4474641534680991543aa02c3d47e142342704037f0290f55b63ab02a3ec3580280e701b1e617917801c01d2eff1112a7b82b11b84d534151827d50f01b0004d0f7900a0d734125001d50f51332101d00000a27d18701d00034d35178c2c74fd20676701c00064d01b2eff11f272f511f12a31158701b00001b5ecf792de3212f531132c3fd,
0x6ac77d5953a070f6da7220e13c600c77469b53500c00006900300c01101301046508900f07a0465c004c3f70953ea00c00006900300700c5ba07a46503a4253c500e0a101300000300400500600800900a7e469368703e6ac0130177757a01451301277c77c87c937212612f14360e03c37306401177469b3e60783a009c0110000070180c50117223ce0160110000310390690040050070090184023d83c1019722df5e00e09016df7e02e0b3ce0c70c901a53607f0803ec3e95bc3cd5640527517886c41526b614f46387937c15302a1540293740404275667e102c3aa0994680f56485b601b1e61791e701c21a19b21b74b3fd27d31251f2b35293566f329678c01800001e01cf1112a4f958618f1911b21b94bf57a01c0004d001d1701b11b72f401c31e4b818b19172c01c000350ef6f1c00a12514201c4d41b52392ad52931251301e0001b11b78a64b718b19172c01c00064b74900a01b01c01df1112a58704e19127f5ee1b55f101b0004d04d11b701d0001cd2df00a036061b296e9,
0x2802251c248418901501800000a0182635b158a0180005ec00a01128e2923781c248a26001800003003b00901a3ef7e50945bc01700000300700901100c6135ba5410af6da42137b04603c3ea08d40d01400000300400500700900a0113c63c40cf0d25ba04304441e7515940b622b8732f83f200f00000300700977d5953a00736da3eb04c05724839f26500e00006900300400500600700800900a0117df68705f6ac27500c61379579779c5c7c02c44c765bd5b35de62363bcb501314f00e77469b39f0916865350410427226da71071972f6e26f47003c639e1530760bb0bf42d04315400f4690f56480d125423d227478424c0dc4fc816e08528576e16e66ff1e21a61a15d861f6705da62163a5f800c00006900300701100e72270f02d04104259442e7510b442d04342c0140b100e00006900300700900a01100e3c601042d0430473f800f07d3f70454690d142c75105222b37b00e0000040070140113c40430ad8743c508e09300e3a400e00008408f00739f013000003007008009,
0x1077469b00b5956da53500b0007dc06900700900a01107807931a7574663cf37a0e104005a0bb0bf0c000b0474653e742303c09d8853aa3803c702c00b0007dc06900400700900a0155953a06da0e101201046507e08946639f0b809d8790100007dc06900700900a01107831a7573cf0e100b0125640100460477514640d14470150007dc07500400500600700900a06d5bb05f27500e6135c747b5bd7c34765b3cb501314f01577469b0c03cf6da39f03237a00e0000010027dc00400700900a01100f014043044b1c0176110b637b03c4213eb5bc04607307408308d11c1543a53a75bf3ef0321534240813f287941b8735a90f56485b63bf0182791e801901525f2632625b14ba28118d4a50d74b03137b835976771335501500000a01528101a2a72a974b6505110150004d00ed00a01a1af2ae51101a00026001101a21c2a72a974b4fd1b37130151ea01500048a00a0113781c201a0002bc2bf2c000a0114fd18d28176721d51101900064b74900a0110182bc2bfcb8db046f5b049a,
0x3ce5640c50c70c915276e75177e78314f1545696e46fe7a387a95fa33a6d4451530444633ec0f502a02f6480e23c302967c63260337f0408734277e11fb1c91a36846f96e360763467d60d63867e2c22532376fc6f184b6fd6bd84d5f700b00000300800200c3e801200003e00600c00000300600900a01100c00800201068705f2753a05360410426da3f607d07e3f50433a10120ba77469b5ba07b3f400600006900300700900a00c0080105943ce0850c50c747d4305ba5c207b0b43ec0e202f38605e0120000750030060080027df03e3e801000000500f3b700f00000500e3d100e00000500b3fe00b00000400f3bb00f00000400e3d700e00000400b40000b0000030027900020000030013c100f0000030013d800e00000300140200b000003008785008000004001aca008000004001b8500200000300800900c03e00e6ac00b0106134200130010c03c63cf01672200100000100200300700901100f72201470f044b1c59475141e00100000300931a7575650100007dc00700977d,
0x5cc003001002af3af40010000030060040023e6002000007001006005594001000011002041002000005008a0a00500000300270e00800001200409c00400001200408a0060000090080020015360020000090020013a000400000300400900a01100100800200607807931a79379679875767f63961937b3e903c04604737c00b0b90ba77469b3e604442200100006900300400500700900d01100100b00e00f01000600c
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4,chunks_g0_5,chunks_g0_6]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 507840) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 507840 12 12 4095 255 5755 116 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 507840 rows :=
  refute_of_checkInstance 7 507840 12 12 4095 255 5755 116 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro w
  have hc := OMA.R45.glue_g0 (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
