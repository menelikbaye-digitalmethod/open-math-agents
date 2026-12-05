import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
[0,2,1,3,4,5,6],
[0,2,1,3,4,6,5]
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
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6),(2,0,6),
(2,1,6),(2,2,6),(2,3,6),(2,4,6),(2,5,6),(2,6,6),(2,7,6),(3,0,6),(3,1,6),(3,2,6),(3,3,6),(3,4,6),(3,5,6),(3,6,6),(3,7,6)
]
def rMask_g0 : Nat := 0xbffffffff000000000000000000000000000000000000000000014000000000000000df70ff47ff7fffffffb79dffffff00ffff7fbfffbffff7fffffffffffffffffcffefffffffffff9ffffffff903fffffffffff01030000000000000000000000000000000000000018000000000000000000035400000000fffff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb80000000000000010000002004000000000000000000000000000000000002e00000000008000500000000080007dfffffffffffdf7f0000000000000000000000000100ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def sMask_g0 : Nat := 0x3de0000031e0000000000000000000000001f7e00001fde00001f7effb61ff717de1b52177e00001fde00000000000100001f7f00001fff00001bff1fff
private def chunks_g0_0 : List Nat := [
0x19a7e86d2515a834ac980016032d5559100037c703df16c34124d9000163ec8591b26df84f9b436c28ac780014e6d83e8989de836c9800b21352c94d5188364701edb200004188a43f6480008cb20eba6a8bf1b07b4610c44af6400037c9a027cdad909a83826a88711487ec88000f82326acef1803812b2577f02dec80006f4dec460a11506d6c78000ee1e1be58e0001dc3c09446d6340058b3020fc20182b180002084230562c000390740ecc0d8a,
0x9c76640050ab28ebacad9600163a8450ab2765acc07d13f33e779b841a26acabad17f36094ce34a2352c98003686d8515980016583e08b11885acb000b2c71267884b2f655d68bf9b04a528ce31a96580008913486acb80013e296ca3aeb2aeb45f8d83da9446a24d55e2a6cb00015e37685aa9b2a002ca0e0b2026e6a88311486aca000b227e9d68bc192368f8a51580308694ef0f738ca84e2b28001be4d013e294daa150fe8b83e09bb21645d68c0,
0x6f41f0464ef38a8644ed9d00163a8459b6fd33c3e08ba153bd06cf1131332cabacb342dace00013e296665960f93be78d9a16a2d9d659b000fe27959a001352c90b61a0366c9a45490acc575960002d8618d048a2f45f1f0b26000c586bb1f66429d936f733acb1b73722645137c43221ec7800106228461c243365c470999c637667d96b2c0009493a2a0a2acc80012e6aecb0719e3665d70dd9c65421f929b2c00065d905802f2790b73f93886e950,
0x3dc37eca0000a6150c586bb336426737bb29678db9b9140df04421913364000083114230e1219b2e23a718de9c44d225d9400163ac859e0fa23e77a0cb20002c807c1162310b590001640e237c99e212cbce317c3506ea51b200004f8a52d938eca0931293411709b11d641f10dc9c44d09227fb20002ca3ae17c3506ea51b280028358f0ac194c558f00163c290540b1676cf59f6f41f84c4ef43363c0007d13edfa7789841b67c001b5b316780059c,
0x167acdd9b0001f447cef419688003716e41e0510a7b36712cd800b3f6882c506b3d672ce0006f2de84089d14e842c800008210ac7d900c2194c558f001640c506bb44dead1d9e0fc26277a19b200003e08c38b3bc4ea0db46002c759fb3d689be37e1261f1075a2000296cb87c9de83278894b4166ad10001542d557da1001675d60b41727c6d00001542d45baaeb3a000b618331d352cb00f04d6505a0c3188abc562451aa7f4578b075d65c001ed,
0x99967829093b3661e6a0a216c3650c36b9de1fec90829e0f8e79244195388a81348976980059c6f2dea6708113a29dbe4d09de1e4582159e222e8b59e36e28451d9aa2e2de028c05596700058eb45456cf59b6fd35052d92b481fed059c48e9346fbab1976700010322ea36d280041e85449da400030c6b59416c365562b90f687e784f248831dd58df75c2c6ce0000f822d07a1512766c00590b381a2cd87d13f3bd06cf1131350e259a1333445cd90,
0xf822e77a0f1293c50e068b356803bccfb50eac5bce22485421cda80002e05cbac9c4374a84e3b50002ce3796f42044ecef433670005a2b3d6726a5a69de1c83fcf0b4169dd5cf24893d0664e22491927ad9c0002e46acf248b69c0021843e252d30000f93bd0620d9e22504ecd1b342e27112480b0ce79cf5b38002c80560c544ece068b4cde5bd4ce10227453cd09dedc4580a19e2854e188b1466eacd07916f45a8baabb20000be98831b689b8b72,
0x4912e71da910830c9a4d09c437c6f1f1b380009493a2a16a88d2e3b20002c798d0a4150c55900bb6729d862b4b339bcb7a1033be78d9a16f6a0519b7386232c780080b388921349e69f27ada800168acf5a89a969a778720ff6484153c9e168279244b4a24c425a92a1388650ce7c7694004649e56a80044b9c630c9a4e2b283646e3e3b5200274d0fb5338c9493a2a0a3d71b0e2349f2d2da500030c6b59416d3c9220c775637cf78dc5ad6a400001,
0x10670a6a53c109672683e6b4b38c580d655965c0058eb2e1582b85ab3f679b8cccb528703f8a611565a788a7b342d45b3b019e361f69fa1703693359600020a7787cb2d6a4005a2b3d65c288520d766e6a59c9aa20dda2181273406fd970003106c8e03db6700059cb2f3bd064f112966aceda81662e0f8d970001ec3e59710487ecb8000c54ee9e59b9a964ad30829de1ee785a59c630eca0b6b3824e680df9e47c5220c7b38002c80b416d652d2800,
0xb5c000e12189a967048bb49a037ed68009df6b2cf07e6fd35043d9c9ab6b00007c1073526ad9cb58002cbda54193c6d4d9ab566dc495a81662dde95a900022c465a30c470c48a15b56000e121f1256a40059f3736783f08043f6940007b0f887ecf8009df3c2cbd9f36e6e4420801328bacb8000f620ce19c51082651759f00015830862a7765cdb9b9b3c1cc3f080108215be4d09a821e9e59c1bef9865da59c630d27cf2b282dacb8000e21ec3e082,
0xb336b2d4ce3b276640020cb4824c52a14b5e0003e87fb5c870305994356b2d4ce3b276b40009a138712d600018764eca5930013bc3ed9e10420e6ad9cb52181b88846f015acbdab00166671da33f47f06eda90002f4690dc4a568c000600c3330640d83f8eb8600da49f65c0018cb2d6a42e056b2f69678a0db356aed1d9e131658001c26fd3504b89916c2e5efdab0016a42906bb596b6d720cb566e6cf0a114f3426ad9c180335285a90001f03f59e,
0x1803352259d3f51b06d5ad11caa8f88a9b200022fc631f04163646c0008e2c80849a030066a4449f674fd0dab20000e11c47c426c4fdad9c76406e2b2b3a2a4559f1b200009493a2a09f57191ab5a0027959048b38c69590000182cbb71108dc2d5800b576b678daf0af41a8459aa15666d920d13027acf216119664000560cb6c44f8a16f829dc15b20016642b065b616c44f9c442828a688aba16aaacc800436871b80a3b620005cd9c7696c00020d,
0x16b6d98a56f933c510bf1b100469bdfb5a00271db33f47f06edb3000711f10a5b656cc4dbdf1b0eb8602c79b04a46e4e3b6a002da1fd7681aecea4e754379638bdb68002d91fa3f834ecea49b68002d6ce317a34a00db3001672c9a4e1682daca5ab00018032982a760f0c6b719994f1b921c1456ac2e3707c56c9da597b2e0006d0db564eb858db20002d8680d976837d273ae1ae7ec5f0db5856ac000821073bc3dcd59e1672d5d900d6de0424d0,
0xa86002dadb275c2bc6bab21847b6d90009aa282678af1ba939590b7b6a002cf071b3b6d2d93ae1ba936da00016030065ab216e912d9000b522685221ab5200030065b32df2683711407166a8a3b38f94600cd488b1c5bdad00024451217b3200277dae384211be4d00ea21ce2cd5b38201f28c019a2c2c8d69ad4ac85ba44b2e002c75990b968acf59bb216bc3fd97b576d2dadadb596ced908e132f7c640d875c302005900007e8fe0d815e37557db3,
0xb6023050d9ea8a000e2a169aa22c510a39a0302028b316ef4ad80004182384889241a8510acd00ca22e9d9b936a2843ccd51803369f24f1562e29fac2b5a000db9c31196a4001c2a8a15c2e52ab5b6aed4d4500015832db1b5af96d85b2a8751e78d9a16ae91d30dab5a00296591b64001d2bae1af6c00059cb60ea9da4d514093861ccf1b62f46ec057a422ad6800b5b6adf2da9a8a8304720da8a002a3d43a8a1ec401b9a8a002da5b2a8a002a1d45,
0x7596e2ad2504ae332dc8001542d45ba3eb70000220460925fadb800318808355aeb616d901db49a36d451db500010c23981b6c00101db1b216d4005b4172356ce2b9b68001d80b14754bada000b5aec2ca9fa758116d1db117e3612bba61b76c4001fd566af855db1001672cb5adb5a000460a1b3d6c0002bb57d68ed68001682daca596000208428a636f640004eca8f5510658f00162ac603c9dd63c1f840b2c14c2a590b2f516d75a99e366ad685c,
0x14eeb2dc5953f968d5babd1976e4000a31488050b86a0da62adc800aab6dedadb9b6a001015ba4076bad8204ab364100dbbb5b6e6da3b0b2a7c4fe8bf4ae30adc8000d16e6dc80010828ce2cd0b776d1f6d9c180335285bb0001a036b7113f6edd60df1c07f6dd800197656dc2b6b76002dbdba40480edadaeb216c100a04ab21a03698a0d56e4420a338b345b909fb763546fbf1162f9eda800759654fe3e71b56ec00048b6d6e800203b20806d686d,
0x1762fc601f2b620002504d09c602d680005d51682d12a855a2b9d07a57512a7d46aa342a96d52b1f6dedd2024076badda01b636b42684e31951400555b6b55ed88004056e901daeb60812dddb1b736d2de1fd7db65451dad7616b40059c7602fc6c1ee18495ede0000d16e6dc800112290531b7b760010086db73672cb2b957c35adc800759656dc1fcb46adc658cc18c99adc800b726303521714670c535b1b62000345b93862990086db5a62835217,
0xb7e002d74ef41a2604e89e3836f8005b9b5c862785bc825352721252769f48dcf5b7a8ac43087b7c7204ddbd0000fede8c518f1992b4f3b7a0026d8c5b7a8aedf086b7c0001f841b7a148c6dbd0008ac439c85c82007ba7e5c64d2df00007e104c68689981f6108cc6f2202155bd00169ece5969e48006b245b78001064efb7200282d12a855a2b9d44a9f51aa8d52b1f6dedd2024076c2dda01b5a72051db4b396c52825719d6d4003e37df68eda000,
0x10f710e408085414429384b8a000650cc19c7eee20000be18c32189b8600277cf1b3565a6a4e480d70092c339eb6fc005aeb613bedcd699e35b2cd596b834feb6aacb62942de000b7d6fede5c29e087ed287fb4a000288523216ac214d49c84949da81500462e1000b4d696de800a076f26a4e424a4ed3ecf5b813d2e0dbda5541a962aaa1542ede0004a16f6b4d6dad96f4000a91542acf8dc10013ca79dc00013be78dbc9a9392cd40624b0ce79cf5,
0x5554ba9b000b5d6c277cf1b357069ad365596c66c11b9294de9a800b796fee2a18b7a14429190084186e3406b3965a6a895755341220c9b78002d8baa76c2f6e30009e1716ce5969e56a892244b8971915ccfad35b2b68af1627f6e280010c21e6a852390202715c6001352725c501d5a492d6cb55706e3052ada942d8cd5106242cf5c50013cad54f49eb6a8005c64a098e795b1b822fa9fa00170ab04b42ab8c002b6dc44af706795c60008ae09086,
0x17a7b2e2800a58aaa96d2eb78001065af11c70c4aa1442a272d2800a6750ea3cefb7f6c2df5c39e366acb536b4a15ade0520b862e998004af6c66a85db1c7143c87a4296f00020cb4a144294d5b62641280420c2335098919a1694002574df6a2dddb117cfbed28001662dc5c1f1a6c002d2d32a7770e99d34a7d4d6dfd37b794a82b52c3194b6ded369e087c2905c3174cc005aaa6d65a9b00023449092aeab7a0003d87f1006e69b8009c8496d55c1,
0xb92002d8abe1742f45f1f0b900012b2b419971c005c1a6c90ada800ab49412b8ca1983395f0c13df6940059cb2cae55f0d6a8a00013545b6b62ac64ec9dd4cc2985432171c208420ca622df5abb4b4dea3d43b8b65d63dc4b8d41a842c0a66002d8bb61742f45f1f0b8e001222c7b89718004f0b54468925bdb2e1f5750ee5cd65c005c1a6cacae28009de83678d9ab4a15e955c1a6d6f2c737b99c2d6e2ac7b7734c4559e1bb33c4bda50016c5db0ba,
0x74d6f8005bfb616fa89d32a694d5060550ad72d09dcc0a2170c502e3106242153500061d2bba776b348170401482d5354ce0f02f05ebebb980002905d30f72c005350a21490b08bb3c23cdc8790f46ea9a8004aeed66902e124252dddc331c9bc200be6ea18a69d350014569a535a6800106dbe05c279da8510a485adf000a0b5a2dcdca00162adbdbaa0b44aa1568ae741ea7d5140480e85552b5d6c2ddd45b6b721285a5a17566aacd82370ae8650e,
0xb768584559e140710519ba0f06e699000426858525d00002484a1c2b9c0029a5cdb9e832e708a58efba6902eb981682e4ce16af804bb75134b7e698beb9a002cf0973741e03d1b9b9e0010b09a13884c2d1b89a4226e700011a23acf5cd12a258dfdcd00084d0b0891396b0171bf58ef82695cc0f42d435adf5b42f85e235080ecae6800b79716955bb42d6e44b5340016c10b08b13d6ed06d13a654d2e61b914e6e83cd320001dc3c1c6b98000678d3,
0x7c421ce3be200020842886371748000c11a4350f85d10000b8e3886ba225c4d9bf108f886d8dc5a8f88005d10b88b43e9bf108f886e4e32524e9718ef513744005d10fa8b42005730f744001bf6e615c423e2b4738c9493a5143bd44dd1000314631ecb84fb8929f77c01f465cc21df2eee6800182309275c20013527202e24a4eed54f043e14ae115350351800542a8951aa20009df72a78d8cb3565ae0d36a6a14c2a532a69735068600ca624173ee,
0xb23656e11f2b64000650cc3f569c004d49c8496d54f043f01aea051b63709270bd1bc7bec98000a41526a4e443f3c092daaa8c001f159cb2765aa35ab0a214d248d01aae0c171f97c40002905443ee0c174f09e569d228d01ac7e6a3000b8b518298547c5752d95d3a556c6960ce580f88002b258e2b4571feba8002d90ceb62912e980049293ae8db20013c2e94f2b5446922dcd4894aa963e27dd348174d31a43502d05c3fd6c9d4be20017466982e,
0x9a4170c502e310624215d60001443218c43e6391bcf00816a88d18b10e496729355c5760005d649c30c6b594bae9105e8be3e1758000c73de7c4648ca3e4aac58dd70001443121f49734a784f2194912eb0000a4152a34d243ee0c174f0ba53cae198e080175220ca1987bc61ba90c534eea800b8b51ac98530c0194c482e7dd69eeb506a11755605b149c3706f1fab26001238dc1bc7eaeb0009e174a792440ad41a8450ab64f943e9bf108dc2ea800,
0xc733c56a3aa5d4c00059cb2caf8618d6b287a8f58c77e02c299800b6b696e4559a5f556980004a13608dd2e8574be9852f0009412bdc4a640000e81ea214c69c571a66f8a7658ab756b682d42ad144ab9a014076edf1000b933ba995aea6f51ea258ca86f8a89d15b27672cb5d5bac14c3006549c30c6b5943120b8e3dd8bae912835080ac92c6e2c29e16a88d0879ab394951355c43b878a8b7c40005e8be3e1760005d60aa15a9524ba59761270dc,
0x1dea382005730f72400058b9772c004d50b0176eb9bd41a1e2c72150c975c0009813a715b8878bae0005d5d8bac0010609212870c135c9b920002885242d7540025776b696e4dd5175762e48009a738c949529224508b28826ac4eea8000c4190c73750817240018641a1002109d43b6940058ab6f6ea82d42ad14aea7d51a5b54a9859cb2d4cc4589eb77748d91b314e80d5c8a542e35431bed04cdf6c9800a6022c4f5bbba54bcd91b340629c52a17,
0x2a730877afebb20004b5bb42d75c005caa8951ee4800b156de82d42ad080ad8000b5d6c2c9cee9df72ac64f1b3565ae0d36b9214c2a21611627adda0d0c0194d91b314e295c10267b6fa2df593001726ebdd90a54aaea88b13c1682e20db3c154d91b314e294c582611e1e1edbe8a5b4b8678d37487dd5f8bcb920012bcd29c53cc924339eb764005a8baa22c4f59eb446caeb8009a56a2d4000b777552bdb1b9375959dd704ced6e5ce52550cca9c91,
0x24b6aa7821f80c146d8dd649d4d0004efb7e14c2a4f1b3565ae0d36a6973deedb9bb6b1ed8dd6b81776ecddebb934ae605a0b93385abe06ea2804d20d0ca7183d3797ba000131249c41682e18bbbc00219cf5bba00269ce3253771f74d2b98170a94c222d0f6ee00004c5427105a0b862eee0001122290b5db00173cd91b30f173c005d758f716d8dd9120254df826bb53405e3710c0834471fb16af75ee800080108c6dda00135672826254fbae6433,
0x4967a8f58df3160986e0dd18e2c1edbe8136afe785cfb5446a72935926a200021f9e173e6ace5b540988d38326a495715dc000a2028a4e18635aeb244b287a863a8800087e785d29e56a88d288510000418871106eae78000a487e785d29e56a88d288b96098925bd8c43b97307d6f40fd1b88712e6f63100043e9128100500d73dc1cd224a328662eab883beee288254d248a2eb10e220e328800040883349bb8000131249c5712e78009a9392e2d46,
0xca938618d63d47ac6f8dd1bd345da0267b6fa04da88001716315cd48941a842c09e174ae7d97a156a88d5df0b4170c5db27dc49658aea1de4d4812e88b41f4421bfb2e002e15b275236cf8db200134aee04008570ad91ef1b6956ef80030c61c2addc0014d163cf0b9f65ed53eeb9a496611f619633477cd59ca4a99b5cd00009aed59707e104c6d97000328665c23df4d0005b1bac93a31000a69672cb4625114aa965dc0a29382d05cbac30c6b594,
0xa5b54acbd9cb2d6ca9989e5734cc0007c0fc204db5df000230508a836b734000d01aa358fcdb20016d6d75abb2f3b677d939e365c0052fb2f65c0023aa5d6b8000ac15a2b8f95ab001556e7d59ab49412bd0b194330672bb1082155f0c1380260f88b2572314f6d97000a227658ab6f6ead84eda0b50ab45aea0f3be854f1b2765adaa880013c95a4f4a16f748d42ba1943ac98009373d5ee800b276c2775c9b18f769bd47a86a2029854b2f672cb5ab,
0xb97770201259ab396488ef254a3a97000116278d91b30f17800025776b348060921293ced2dddb86494c726f08010a488be99c2d4779f71788744ec3d24c6c845cd30c5376d28000a61510b09e41a18032989b2e002cbd2ab974b296d2ebc0146ea89e41a154c41890854b80025776b77279db1bb5396ee91a24a4d58d5e0000832b4d6cada94279ddd2355beb847d24aed6ea88b13c6c8d9893b2e002c55b7b756c282d42ad1736efd07a5753ea8d0a,
0x22af34d314c6e43c87a375798000ba17cb4de80a0bcc002e85d9bb2001605e4196335d6de400134aee042bb576ef20bcbca298dc8790f46eaf280070334c3c8a31742f9685e5000b026c0c919a46c9312a643790005e258f6c6ec89012a6fef180012976cdc8790f46eaf10005656f2955db4182484a0965602f0d94d811b696d28003ec7dcff0cfbc20008d926932b9574911b4a002e6ddf9df3c6cbd9ab834da975e0baa95ddadb1b81776d2db9,
0x4895b2b6de7b84fbaf09255d43bc658cd9ab39495336bc6002f1a44554b02f3dc27dd34af0925b22b882e1315d13383e9bf10978c005e61602c8f8de70007aef2de60007b4f90cfbca000580b24ab790005e37dd784669255c4baa72906bc6000660ceb8493a6ace53d47c4629351a8b88771253e4f943e8b292b78c004d49c8496ec8009df6fc298549e366ae0d36bc3696f1db9bca1682e5e4b63702ee91a179765358b5197799f71256404c658da5,
0xba8000e322b0ac2111a5d400025c4d89c383694004ef9e366acd000a5d696a3d37a87716a35e3ba97a6b4d2ca555b2f5053b8579eb6a471b8ac04709137d4b80021f80d352725d90a36c6d5d6d8d69386f0be2a69181fbadbd4002f4053b8579af3aaab236f0650cea54ac125de9bd41ad0bd991326faf4800bd41f45037d99c0fef500037e8703059908461af50009ab394951358777a40021880d4aad5dbcbd0002785cf9e56a88d5d90a778eb4d6a,
0x14bc2204942e274539b3116231008662f61c1025300014bed75aba5e002e95cf4034c0220490cc5ec3838213a81297000510054115339d93bae4d8ca5d672cb5b2b354deefd47a8779ef4dd443e152f1a495100002885249d7a4000c33d43746f3dbb4afa2f38009e173e795aa234916e1de3ba95a6b5244ad97a428852adb79c61a4eba80011bcd2199694df0935ab7a4000530c0194c4de3001750435a537cab0425e718734c2898f24ab8898ae8
]
private def chunks_g0_1 : List Nat := [
0xbce00249d0eb26002c55baa0b50ab4507a5753ea8d0aa5b54a975c17e142e97000a673b697202b7811023049b5764d5a4d82370ae8650ea5c002e7d9302a08aea2010cc5ec381c89aa8104dbe916294c6c593000218e3be914c2bdf2dd4001749008662f61c1c120413226ce25930013be78d93a6600298555b9f4b80a822ab356a998440937503838213a64033204a5c000bd9820c880445a216cc29eea00031e9412b8ca1983392b06d402aec42d33,
0x31c64020df20017c563bee9e7776ef5de0016eeeda150f01e8dcdf100085a6adbbb62b1ef8000bc17c2f78510a5756ed5ecbde00029854bb485854215be00012125776b3ced8ddd2424918f0b57580fcfaa6f19f7bc00005bd5422835ed5652666a0541242504b5ce7ca2d66a9bdb622366c12692a44574dee0017aed40510a576af65d5116278de8933677b40008c1508544f1b3bd80004a09637a7144edeb0016e68350aa1764e86dea0004688dc33,
0x66f1b0875ca000eb1d803fb5c000678d83eb4c00011a242b98758f060d4bc0058ab75416a1568a8952295d4ba5b4be982060fa1fade3e515efa44b8a037b4b40004508d6b9d60af76013c2f985a60002a6d2fa6011ade206b561f6004057ca33297800a5d3b2774efb9566ac65c1a6d79e78deebdf35029854bb57ceef015044fb8c8065bc56e4c285ca5c002f85f1bbc83163bee9e6256ee9219a04905e1fa16ac7aef000be57c6ef5a8be60000a822,
0xae046d7dafc2043a9823101f37bc005de0a214af80417617bef8aae1af4c2ef0001b7709eadf10006350ba1b0af7c0000410d692e3398cb63190935ef000872f7217bbc105573b01af4c2ef0000aa15c2c185bdc0010b84131eec0115c4a64630308be43427954dde0013c2e7daab3b7069b2aea607fed70220a6152e93829aa722d89fa190194c2b6fb94239bc06b9c4542d1ce3b9400154aae9aa34ad185c0d61b86ca0b6f13682008426925c8dc6d,
0xbe17cc20865ba692835dd3000ec29903f0826369900015e2c561d30bea0002921c0b01a0c7d320454c8005deb3b4d9575303ff6b8110530a9768fd5f31275a4d9d6a13d3405e4d823725c9a3804fe4a6ef000be0105d70bc1923695fdf30017beef0530a976af80410ca616e986b0b97cd575f4b63188112493fe33eef00048891462df400170af8a4a496f56d8a451a77cc0021cbe518af7405ba774c0001d1275a4dd56a14a6cc4756cadb1949856f,
0xbe76aeef5d358f71af7506a10871605c402a640329850b94b400244b8c054650cebe46412586bb8c0003ebe5ba628057be9ba6001595bca5570af81ea3e236cfd0151a77c8c80410d692af980019837923df00013c2e7cd59e56a88d121b9574c3eae624871df708619c912f72e72288c0422e5bbc000de9c57ca2bc4dbe9ba6001595bc19d4a9225ca0001f03f0813734bee55deb836ae6c5f5a6414c2a5daba624e680b29a2106340f61eea1a99000,
0x374eb4580a54036b40abebbf60002584f0a060afd0008013608dd0cbbd7e40054db9f3542584f0a060afc000a673b6fc5cfbeeaf842dd202a089002bb9a436efb8005693608dd0cbbd7e0005cf57c2145359002a089002bb7cc2bc580db3fd7dc005f53d47c46adf60002bc581f2bea000618c457d7cc0008913c298d95f20010ae875de0014c95babe19d718000c11ac378f5532000fc285d2e0014ba9bd2d9d951ea258c9dd50e994d40a6152e2dda,
0xba1e43d12163c3c10a0419057f0000520b575452213bf6002a15e0a877552a549a996c5f6cd5a9a1743d09d37a8350ad8e0c97e4005eaa1141af6df855c2344789037b7e00009212825ae71bd11b25490c3324cba174911bf0002c55baa0b50ab4544a0f42a975c1b577d8618c4bef4dea454bbf17e6fd4d5bf68082304940ced06a9f5140e8ce38220cc806d62c21b63326d1302690bc8dbaa0992917fa9f20a43a495f70001f03f081150818229b9,
0x9a414a6a8c41b2380fb0d56797e0000cc19c7d4fe8d5bda00277d9a1682d85ccf1a6d79efc5fdb517baf6dfe0a57682e5f9118614c6841b1c195bd5a8001016694e29e6492eedfe0017e6fe5dabff7e4000520a887efe0001157f2f6800168832f6dfeb5014aed5ff120b1279ddd242c78758f06796a0004d51c13403c07a38b7fc00089114252e7022bab7f82a21e07e63eff00042d768c318e0c97f8003d50f21e8dd5fd0017ed2a4f3b62fb66addd,
0x1b2aac4da170ca926fc80038e08a314d823725c921344fe3d894990083126ff800bfb5a6b656d4896c66a852bf81fa6902255c34155dd613cacefe800bf2862fe0539ab768620e03d635926dfd0001f840a1755c104680d93ea31c6ba46bf2002995ed48e14429a1fb3e1f8409b9a5f194985ef42e104c793487e46d735ef0013c2e7df816d4d95707d0fc6f4e289713271c111c3bf0002795aa234486fc5ed48941a84593a15436fc00092e3ac78124,
0x5536b0329850b8869d500043014effe0076819435ba375431a004da2604d24b91a2362f13e8fe68a41541baa000382d89eb9b03588dc972484d1d91294ff800004059c44909a5b1bac8013f950bfe000de9c513226ce11c70457f4005efa0d7ba8450aa17436c991b9b16c6fcd3217b758114d20a416925def0017a50e07ebf887d27053bf2002f7dfdbf35a6b6090ada911575b11a07d46ba4607e104c68524381a2f7800bf2862fe053bfe281570d0,
0x1dcc79f10000a6152cb81542d6ee9680012c60d2b8410a3756dd815308f88001c338b5080a8790f46e8449c011a836e1a12428108c206275400281d27accf894400e0414b6fbcec9dd726c63aab836aefb0c318966a9bd47a877a6d4405bdb7e6f7244510002785cf9ab6a82a11a243002fe87d706491735a80001f03f081a5f000005a8a8f4dea1df8bde2d05b0b9a6cab83e87ebf976afe89014071c113aaa0d42a85d0db2646e6c5b1768106eb37e,
0x754002ead35b517bc45ac79e76c672ddd2557dc92b221debfa9a8007cafb85a9246443b98f5f70006e43c87a3757bc001c56f77681f8790f4df2d40000ee1e047ce9b986e845ac79e76c66ace5bba490954c21dcbf29a8001242504b5a87c40b9d55c94af3ceee9256443bc92535bdf0f41f84031cea800126254c4ef78000a2148c206bba17240039f7c4f88000530a975eed8153721e43d1840821090a5a800060df103f9e6eb2ee8b51967dc92322,
0x41a276fc000c0285ad40534aeed679db1bbb394951246443b98f0b599c15d465a80001502c05db9695e79db1bba491910ee63c2d54fdae17c46067b1b21cc8f008000ee1e0535ffbf00b90b05337828edfa130ac8344ee00000152fc5bfbf0000cf1bbbf085829a5776b3ceee9246443b98f0b575816d0a06dbfe0002c05d428855b88980c8836fc000418eaaff052a6b7344809558f3ced8ddd37e491910ee24b7dc3badf63c2f98791819ec6c87323,
0xc120002d5e917a92f040000a61512760700091556574aed818003ee248ba8772e60fa235f28af16031d6fae310c439a2aeb231814005f53e22c4591f2c0800028e02b9ab1edfcf3bbb80c175e324a83591124b996956f8be9a67183d09a43a105096020006eefb877c0600109dd5134837011b0c000b845dbfbc7808000770f37bc45b790cb6ff010003606ec45e000017e0451b0bde1defc000bf7802f7889b500b8de0790f428efc5db0a76fd09856,
0x3d231f060009a53889260100180c92b221de492e65e1178c825d90263432eff800b9a8584589e3646cc529b01276a00008914d7be96800b9b78296dd5c0295e79db1bbb35672be225583092da8bfe251f100051e3bc9228ebb810306000b501dc3c5ffbfe0012bdb17c4f88000544af3ced8ddd7c572f0092424ac8b008004182484a3e224ac88925e1178c816d902196c69f1000b62acc5edd602aac4490a337982c005e9c0e87f05000492aaeba576,
0x644c785abacb5c1005f2db17833d8d90e91a46191dae000832f508abaa95ddacf3b6377490924644c785abacb5c1002b8be19ec6c8729f230c8f078003617bc3bdea00166af550da0d5a6b656d3e6e7c29854b26acb0788d13a2795759d19e3610b09542a1002121b0c0996c980041aaac3006519e34c6a269c1e0004b5d702a611cf06517c352e4a52b260028450aa1764e86d0d00011024979c1c000608c2194aed5f085c1a000618d6b297986f9ea,
0xbd38640007e10385f0c00008286e6885f0d035524e170001f0409b1c2c000c1a1e07f8540007811eb5f0a00041984906e113761e56c897c260002a8564a899c2edb15c028d09e120002604ead9c22002c9daebfc14b01d351202570860f58efba79db1bba486fb9240eec89f4b1e17cc3c6791863643991d930006eaf7877c20002f560f58f80e79dddc060004588cbab83c0052db5c14c2a5dbbc57aad7000c1e2484a096baa95ddacf3b6377490924,
0x43617c34617c2e001572c4b57860005f4b629270c0c573f85c006170a6152f85c2be27bc0a98470010af88003060fc20a1b9a217f105b1c2ee7c663acc2e001222451983552b62000014c2a216bae0544f20d0ca612eb800a0b50aa2507a8f422dce1f0014d44809537e491910ee24b7dc3badf17cc79878cf230c6d9190ebd4002edde2bd5788000c118582b0f0000a21acc261d0003ac78121679870005abc090170ce1b000ac963dabc34000618c4,
0x63cc3c6791863643991d35000224455ae1682d85cdd53d27c4659f21bb84ee70157d81e9f5dae00022c4660fbfd6b85a0b61727a4f88cb3e437708a0dc2784aeb9830be95279ddd242c7b0e5d70017bf08078c42000c1b7a07f8600027f50c41b0b800538aa0832a80008e2f8841085881c04d002a7e85e0c93e636272c6c2529f13e90550843236000306eb01fdf10016aa785f1c3185c29854c417d231015308e002146200018032a31c40000c1841,
0x5762c4698d84801595688d7e389c001e9182308fa01557d6ef130001a636d92c9e1fd894000ca19caef12000c067cf115abc083055a2b7c2788c004d623446e4e6225682fdfb8589444008328cc4400309aa917c3046ebac8e41170962200021b006130007a5e70821a6c947e90e5184197b612000328675a702aaec518a437980c0039f194330675a702aeb036abb124291b55f700180e9ad35000b1df753512025679db1bba486fb877248b7d910be,
0xae35cf130d5c47810612b9bee002e35f2c4e00288571a255cdf8e23000328665f7bee000450a8b9e6c44e9b3a2144a8a516c536ae6c11b8030b28d518802003120a31497ccf78153797dc005c712425b13b9fc4971c005f7c46228508a8b9e6c44e9b3a2144a8a516c536ad5a5c708aad6010c5b8e000c1b9f1997dc450a175973c229b10da27500df2a2144a8a516c536ad5a8c58057dc003f1a2f8a40009eb760555cdb2c5000311892c487cf130db,
0x56f84f11000194330675a702aeb022a0613080e89510c24903020c157c22f0009f365894000560c2188c26120017dee380eb9b84849624c4c36d5d8c2b638126b11a2367a192625b8e00313e261b784b020c1184adc522bbc240026b11a237273092b4b6382c522b1c24002aad59ab51cb092b7104218d86120003046f1e84ac11709612000328660cec4828c522be1826f00a9efc4e002fb89212d893130d51b637d5d8c2c0988cf5df7001006fbe27,
0x87f3605e11493d888002bebe6338701e93d635716800c4b89ee362a00188b1662a14281822bac198378f98af1aeabf11000c547cdcfe2bc08304612bec540004589e3646cc49e2c0018ac608c25678ac001e91a636cf52400ac35c6ea0311aabf1580019433ad3e2402a23848a0336622f0924057c3070262a00188b12e22001442b8d12ae680f1480011627b000a540744a881b2c4e000460a836227501d1236744312800c4a7cdcfe22b5781060ab4,
0x3d632f1580057d284669143d6af4420c693d8ac00510ae388e89517ae74528b6230009092bdabc440029b5c7c53888075cdc574cb1688b13d8b0d89b314f71c0062ec598c30262f3d08eb15e2b000304612bec60000650cc19d890472be18280f021ef4800570962f0018b84589e360294d962e0018b95b8c11bc7a0f50d4c5c000650cc19caf860e043de9000a9bc13a80f0962e00188a9962ac598b4460a115173ee6abd1be6cc4e88e7d94be50929,
0xc50fd2d5e04be627a02ab9b64056e95c70018a309e280010045b0b9b82fd311a3ec4f7c91d8d655f84450a040b01a0c1e2b0001542f983c4e00200bf4c536af02405b9f7cf13e2c8020020089212d84edddf202b44311d12b57810618c45769486a8c63e9004005f3c0935b05e2323446e38cd8c567a46a8df3d784c00401c5c292f9613a2188e895abc083115a25257631a00800be78126b60bc464688dc719b18ad5b8d63d237cf5e2e0018ac6b1ea,
0x80200200df7c534cb1562dc5900400603b834db11a3e7e97c903898c627cc678d855980c000c5190ab318800c078c445b666ce29f0180040e26317dab4a98b8f98cf1b0ae71880047d8b8f98cf1b0ab31780018a3215ce2e000230508a844b8ac00603c525ec2b628116d99b38a7c060031839bc0836dfa8de4b87a8699f318b8a000603125890f9e261b62c71197b0acfcf01800c067cf130b11a788ef963056e378f560300171f1162b01d736ce596,
0x18e35cf9e0300171c220460936df0700e30216cc106dc078a10320712cf60663e514d71c000901406ef14000bef80f020c11858a10362a7ca330f98afc060004789f3778a8000a4b760555d8db7678a000623c065ed03056c507cd5508f7ca3791f8d7c06000656241348f717628000291586241b789b01800c618131197bc5015afb800414fdad5e0418501ae7e30149837130db57771c005c708811824db7c1c038c085b3058ac36e038022d05cb9b,
0xc718a10320711532460dbb02aecc6fbb2c6a00313206c534cb1b6374d09a46fe380003406cab9c6e000468973778d80020ac4d64ae78964046c0d88a31408202b09bc682990f04536588ed5ab51a100b1a800c696ae6c11b8590c48410e5cf8d0003f11a035957e340018cc52624c4c3546d8df57630b026233d7898005f3c0988e9962dc6600311536b8f71c0062208811824db7c1c03b19181c0616cc13e5c541b5030a640f8880023e4a96af19000,
0x7ca3306f066c067cc57a3fc260003f5dfc2c0390362c08a119d60cc1bd80cf98af55f71c00401b8f84ee0d3616d658073f4c6411423639c4edeb1c0d6c54abe00800c6b8d0235b7c1c03b190d0c701982b613c5081903a0514984c00637c278d84d205c26002f9e137e9813098004158e709d92b9e259011b036228d040a00ac26f1a634000290535bb02a823096381a18c822db201cdeb1c80047694ad5e380018d4220460936df0700e30216cc106d,
0x18c0508a8b9a03890abd1610b422bacbec00200d48a6f8a6a5d4dc654db09d32bec828220460936df0700e40c1f4c0e28c6c16d0186637b8ec680d9c756ae6c11b7b24a8583b22529dc90b2e7b2001342691bf8ec0023f1a03655663a0001f03f081bbf858072068018b02284637224f13e3530b8e6d5df61853609532e252fb06fbebbec001578d01b28f31c8000b01a0c1e35000abd598d9c68001fa405b578c8005c741411adb80e40c1f71b203,
0x3ff7d800242c4411023049b6f8380723e30380c2d9827ca2982762a40f88800632b836ae7a3dd23580709e3c118286e6896242ad0d889d56a28d738c55cb2947ae3200082c26dad02a824490a33798f0002427e988c2204609383af91810b65ef158664178c8005369e53d1ee91a9ad81060df6bb211adb80e2430b7152c61982bcf9df60017d84589ec278a7161b136629efb000c617d8230a1b9a48616df600027af92b5a2144a16514a3545a8c613,
0xaa53d200dfa7ba46a6b60418230b19e2685e491050440936df0700ec7c6071b2b51aa16cc704e4e1898006261142595a0cc3606c4518a0c7d0c47709b85a116670a6c7b89800046b6e48616e3e000809044311dc15973c2c21d8f40063d85f8a49263ec6622c4f62c37c29cd8e33000230508a8b9a6f84ed2fc7c0031361311425850dcd2426c44e8a356ab9c682e594a3d71e800bed8cb0d622b836ae7a3dd235764235b701c4853b42d2498a9630af,
0xc7e0031fbf70a81a43817d01c6a0d7094c7e0004509634e6a10600e3602804da0d6b61571f8009d754e765546b18f400502a0959e82d686acd580063c114258d81b11462831f09bc7b8f0003f49ad53f1191a237546a9401c642dacb00e47c11423627476de86b0a62f4129fac0100126e796320018cb19dc1b578127a3dd23580709df3118286e68962426c44eab51a028d73ca55ca3d7098007e988ef963c1182a04b1b136627719800a9f4da79551,
0x2499000008a12c69d5a1b0140f244dab518b90c00066c82846b8d73c84001fb4d6c4646a6be41bb79032109634eaa851ab03603184d9a914cfd45ebc8c8000105bf7ba0168358a6b776c4d700e308b185a8343c9908005dbc80f3407642416fd44b1a71466c1580d2136f2320000148299582c616b6e0301e347634721000094138331782f45ec2de410016c5fb88a12caa8d88a35602f52186618c8ef20000a9b3230d5b1b56fdb1fd03acd416b420c,
0xc800004108613c844d8512a218b31f800c7f7eb20503a4f59a82d68a0f4aede5c19ae46a853f9bbd43295800c8173f233f6c46fded8e42416216e9209098ac3239e2069849d08cd3be36b2000018c344efe47001706d5cd7c8846aecc32c8482c42dd24121332285a0d66101a1fe15e2c4f2e46000ec49248d1f04619be450002c0591e5c880009bd10ae344ab9c2cc860030d640b836ade6cd701c46aec92595190e196421ee82c532c615e2c0ff34d,
0xb5b905212090dc5e1206472f4784f10b5068157213f2130aaf1f800b836ae6be4423592f2354d991918005fac8d91800503acd416b45077f377a8550cc960032364a1422a2e680e242ff4261e7248b9b2489634e2755abfbc8f91800432c9082c26a09c92f30924a71f12fc539a71239280009214669f2480011627908d12a218b0d38a7367920005cf8658fd0584db5a824422bdc81909f512497e3e08c337c8c000490a33799080002a0687f86a1f6,
0x23535f2763fa9b322d8c331c83947364c7eeacc5d0bd17cac724bf40bc8319f0f55ea2469580011627b161b0364297270001182a1ac5cd870034071b313ad74379700b65db26000bf58ff1f800a0759a82d68a0f4ba8552e0018ff265b17ee230508a8b9b934072413662745e9a7487905210960dd6831f800098136f664d001930460a1151734071e6366274d3d9d12d9300064841613720a0948191de409d34e23b26000b9efdf1fdb14161282684e,
0x586a729000c9e21c442bcca20032784a09a13904cc9104211250bd57b93c0020b10a2190484c49ab705ee4f0019132864f58ef3492e49950ba07a0f5c8a259710fe204d347ba7b0cc9d3228004130c82604d1eed33229060b49c722800c9e21c442bcc9e000578b13cb94000646a215c68957340993c0064641612826866412211fe86f2f45e42de460002144320909813526e3f3c278857a485bf64309034c8c000690d45b98fc0052bc8d35b11d2e,
0xc8a2b0568aeca613c2824cc8a00328e53cb195f24e595be280d51245d43b9736530002384c9a7cb20032ae57cae00025066992228bd06ec03960003fe8602f55d3fb09828103a150c0254d39a824aba04d90a85995c00644ca19142785049991400510ae344ab9d147f50b28d516a31958001ebca8ae95e09518cadb2a800138294d4e5400194c268664088244709934f94c0020bca59244d2df4082968951035394c002090989345eaba13829502612
]
private def chunks_g0_2 : List Nat := [
0x10821505cd0094198379792f416f2f000412ac02604dc8e78905dbb7438481a65d001968648cd560fdc450921466c72e0003beaa8490da561968005c19ae46aece4bcad916a6cc81582b4571ebca79732d0540e0e6b22800cb99272ca0dc02194b79750b9970002ba7f79545065b0a61b26488ac03970002070c01a4b8a0b41a26c2bb5d0de8050a895cb60032c649cb28116f866ca882f2d000412b732a20b0a6e68378592df960000c61a27a729800,
0xcc258b8a0c2f616f300001762fda065f0019772f84b09e14034c372f61943317d01c5e42f5b87ca2984fa07cba0032f65f114259551b1146ac05e8c63d62ed2186647997c003f67ee2eed89ebca6ac0490a314882d5504a190e68f686f060e0b2f800178301583f7114248519b1cbc0032e84b0a01a4bd8652fa038bc9e60bd6e32e800cb997b24ab0c8f9744b3c834e26d792ee1fc40481344cba0032f08310e2204b1b15dcbd051af22039780065d,
0xc9198c0004a09a13930662000ae9fd84dc9a82c43654cc200322650cc192827850499928004c8a9b98000660c94230542bc10e6cf2ce4a00192842085416ff42504c09c92b239e25702384c9bc0685fc2d86e2f29bc37e4a001974460a1151734071213ce490d989d362259736600008242604d417340458a7c586c72e800c8aac9fb4d6c474b88d11e9af976a6e49561322198e41cc2f05ee5fcc0150348702f6199fa8a635c038bee4500090dfb853,
0x108f6800668b9a038f01e61979a00020b7ee128268cd3be8246d2400cc810bd17b11cfc02de6800022c4f62c3626cc53e2c0017066b91ac9795b250ac15a2bb321ebca792332e66a9b99f24e010a4178b800e3da315ca64a000ae9fde54cc799c2e86a2df99c0024c9a01a0539ad40e27f338000a81c1cd66600012c2839acca00330d4dc9082f31a0949596502064c90000311716b41b44ea4c6ba1ab31800cc398b31e61000230543d4cc800105885,
0x4845f4334397ea0388a5b89167985f66a00015830979cd2000648da3bf974003daa9b982198e41cd931fb8c0cbef68003dacbb9a0460a1151734186641742edfa9b313b684d88967e8eb4373da00082dfb8bb17e7af29e62cd00005e0c07ee90726e5d0019a1ed08c1422a2e680e3cc6cc4ed9d12c6c5ed0004179742504d09ca09ed647480198bd17b0de5e42dbda000784f13da11c2604ce59109342d09bc1ba0d0bf86e0b69f88148b7b4001e43da,
0xc959b5e6e6cc93966de9aacd8000438885799b4002ba7f61302688779aff6e100e12a7ad5a1ed18b9b0000ca1b677f35000c8aaf04409556c328d3aba145930003ff184338ef8dbcc482f22abc56cae848e4a00021b2a64500181320dc2a5600295e45c9535b11d2e23447a6be2c7b59aaa6e608663907364ccd797d598ba17cd01ed000178301598ba17cac724bf40bcd659f0f55ea2473580009613c284eca853180297b5093af34a822029f82c05e,
0xc899412664a0014af300ac15a2b8f5e64ca792295800c942b0568ae3d799329d2ba5600322650cd592b26e6418492f25000c6198695800bb34ac2a0690e05ec328662fa487349790bc9dd3aa762289d40052ba9b980560ad15d944f5e537f6aeb22e5814196c29b9a0de5bc2cd2b0019272ca0d0ca6a89216f2eb0bc2e6510014af360ac15a2b8f5e51ca798b2964c86195f24e593544917510e5c74ac0020b7fe33b29654578ad848e520019132866a,
0xc9b4af29000a9b980560ae3d6342ca00e3506b847893128b5f29000a562b0568ae3d63406b653b2803b313fec8aaf15d0851226a295800c8994295e521ad91dff04d4979886252b0007ac618c4be6f6924abdcda1984ac3124a6a329000c8aaf1fe04e7b47ac6ae47574214513cba56000618c449cf68003daa6d35c8d4d6c979593ae2ca57936a6e601582b4571ebca799f24e5941a6a89242f0a4178b7e690c69293a80009e143250ac15d99726800,
0xc9b0dc4b89f42389c181bdcc200322e48ca46a0d70a6b3a2432c000106221ea6520010eb26c3709c8fc2fe48408ab44d648000394749106679340005f0ce844c2e36061920005c19ae46b25e56c9194b2c660c9b4ae958001582b8f58d53d27c4666580018b32464da9b980560ad15c7ac6b65357a29cd3e6712392000658cc02b0568ae3d799329e48c900032c0ac15a2b8f5e64ca79872c000c899432b9ebcc991f30e5800030ef98a857b95c00652,
0x9a1391eb9b7e7324418848701bf30d2b000214433f3c9013044438a560013ad2b9ad88e9711a9ae2d05b0b9b2c038f89e91967ac6b653cb18b3323f555e26159e68ccb99aa6e603536c48f09f2ec1b61ba75000810310640cc8f42a970cc39a334000ccf53732e58cb0000d41ae11e252cee67001963360bfccf98b22bf5cb000120a4309b9b0000bfb620c08f66247f0dc2f86730b99c0065855efd42504d09c8f5cd39b0df987291a81219600043a,
0xb05e2958007ef0ea958bfcb082c2504e73247b2fb4c1f54ac0008210d512a3bd3874479a034c1f59600052bcdc37723e58cc34ac0008310f9a334000875935a034c1f59b8002af7ea1282739599220c3343ac9b0dc4fe61b701b9bd6610002084288679f324256688748272684ccb0fc846c815dc4032c000110b357a11ec519a00021387413326a855e50dc2f90a5019600052b1bb98b2420b10621c442d2a560004108510cb4324000a56abdfa84a,
0x18491d85ab93724001ee3e351007549a994ae958003506b84a6610002d05b0b93d27c4f700e1974af3764dcc3537304331c8395a00ddcbeacc45df27e93242964d00012c278504baa103491ec6b984003f787598505e4da9b982198e41cb97f2680009413b268bf73247b2f8fa6999340008c1422a166e6e00082e1d66e09c37726aafc230dc4f9bd27eceda28fac9a00045df27ab674508a78752be5f8facc200333d4dcd14ac2584f0a09754211e,
0x3cf7250584a09a199048849c01bcbd1790b7724000a4b760d104ab018d84ae4a3b0b41acbcdc900196295d4dcc1925584331c83945ee5f7ee22a648534874ac000b53d431729aaa56024b2c000a579beede5801d9c04b3d036228d586531406c08f2ee5e43f881344a5600105dd0bb6130520a67a1326dde4550aac0d965311b724d811e286bcb38000cc39a105bf7cb19600004a0cce54688d3cc59bc0008210b6432c0bf412ac2649e7ca60d2e4e58,
0x2e618dad9710da835428f512ebcae4800014a12a211ea8e5e02f3f147c9badc0cf1b14c01c1e1174f94532b37e200295e5ccbd4ac0052b7e2fdc5de60b920381c670a56000450965546c451ab018d9c44399c00426df8866c8af205d3f57e2000d811e5dcbc87f1026899c4003f7ce22ed04ab009a82f239e13c42d4f1e70ce000051e49108e0837ce0ce2000525bb0688255804d1a3848c806b4779c000661b92258438883764797a5c9000fdc5d9e0,
0xce4002a6e6086639072e5f7ee230544afce0002e488c1519b85acbf3d52bc678f95bd9157adc9000fde1d5c9cbc3206c1e823cd01a60fab9200157098408aac30066ca682c459b247a13047c3814e6c72f000a562604f20bb401bae480055794d2004c09a82e1c08b14e6c8499b1a56001593f6a56150348708717254211e2f01791f5b8cb0fc72e00e2fc1951d8c55542495865a178fc4001e67cb984440a61742ed59e5c00013ea6e49cc203a198e5,
0x3d47c46d0c519e7bd202411801bcf30383d04797a087320f301a52b000fdf390c019a81295e5e0ca1986c1e007082f229e823ce0853af4a56003385c9be59d04666e16a258f50c579d7240020b7ee1282684e41390b248845eb0e33997a0cc5fd2065306850d4111e7322fcf167400016c371794841bf398007e97241c6731182a3370b597e7aa578cf1f2b7b22af5b92001fbe724094af2f0650cc36105b8214f9156f6730002604f216b3b75437398,
0xce8001fb8bbb920e3386724161b8c286648191d558983c36773900013cfdf22a0455791d200600cae0853a3d5bc363390000981adc143814f9c0001e6b3a261022abc8f7250584d0cc902e4800117914d908f3638005391e5e9724005c9a577cb3854dcc02f0603f71510e04b24141816695800cbc2284b0a8870131e70c919a90738000416fdc268c019a7a72ee6f481978003f4a579805e0c04821683596fa560029588c1422a1574389936742504c,
0x176fdc508a88716752186e2ea1bdd68382ed72400672b92230508a855d6773a00e0706d84eaaba60bc062e70c8abd48610e69ad047e8f960b724002f420e4308f30561f33c270fa50d9c0003f71763372edc90719c104a40cea82c371850cd724000851162685243ac8a6f5e389111ebd08830561e3eb3a800ce4230508a855d0e25fd9d0999d00703836c27555d305e0b7b22af52284588610e504139fab481a59c8001e61742ed2184a0dceb03317a,
0x3ca7999b0381a6721d79528720d2d6e700007a8f8b991a79ac000520bc5e6e486ba9b982198e41ca8333866b174fd43717a0c6d7049a821eabd6e480011627b2a20d0c711b3800099222c4666b68197c5f2b3cd6000278502f0479425c90014aee4df2ce1537300bb7ef9245443812cbd619a0c1ea1661b52b0019c045096150bd61c04c36227451af086c42b38000416fdc2504d176827216491090e33997a0cc5fd20034c8e78b380007e9727300ba,
0x5782815e8bd5ae36525e73000254d39a8144531711015d19c800644ca19b5e6124b7aba8771a8120b9b38000c8b4ac568aecdaaf04a9a7350494512e2202ba295800c8994295dbd5799b44a9a8a56001ffc321b23808291829ab8ae4ad711a23cdee4d00024449ae828070ee48003c4f3328647c914ac004d6c474b88d11f9af4db26bf1a57725fa5b5be41503487087029c545b8ce1534d69a7128fc40004f5083947391ecd79c05d0bb5679c0001e1,
0xce8250d4b5b11b4ac0005eb93537300ae2de1ad0664d7fa1c2189252e193400091126821ae3fb0dc1c05ea4dc9a00027850c942b45724cb92002e4d4dcc02b0568aea579273083824aba33a140128258e1d2b00180726d2bce4af0502bd17a3596b8d957026dae86b4974ac00673b922284b1b11479d092e61cea2b45766db9200322650cdb9d4002e25d04073a0007ff0c87010523053571092412132e4bfdb9200326e701582b45752bcdb9c9fe84c,
0x24b0c43487091a490ba52b0019c04509636228f3d0ac15b9b73080e24ab89740fe204d10680d53dd9e80067535003892ae25d03f8813441a0354f1e7a0019c056e6dcf32fc922bc1406bc071acce00004a9a735028892aea5c4ba081679000ffe190c41b39e056e771d6cec8865fcf0003286771d6490f233b2439e0003456984433b80015d9133b000ce62b736e7257b9155e6730019433ae7257aaf322e730014aee4e4da9b80724e6101c49618869,
0x97a000539a735a24f4000079929c924a70015373de5397a2f73f88414e84dc106b97a000f15422493599a4a7c88441754bdc8a85826a13108b596b89897a00295d32cffa033edc9c9b53740e6124b0c43824c49a19836971a56001af42f249a040008812b4cb261a8070adef6e80000af15ee45cfe00056e50cfc001ff8c219c7a4588dbcf79f322abdb8c24cd49ad1379f4002b6574af048e7c00153724216cc59ec0052bcf59e2e4e4da9b8073080e,
0x19833ee4f0015372364f1599180020909813505dbbc8a9371f9e24918481a67d00176727e46c9e0016fe01c8a858298660dc5ea95800a579e3414bda659f65e800b93537306807fb9fc2e8d617a5bd5c06acb2fef410001182845466dcfe3595c09d34e258d5d2fcf0001ffc32cf03106c8f820a460a6cbdbe482ef5c2bbdda0b403fdc928242ccbd00135aa6e7b094134275c1ca6825cb4d7108ff090c2d57025f41000c032f7402bc5ae260de89f,
0xce00007c105230537230accf62f73f88414e84c35b82c8c00198337190490f380e3c9918005d9a579b72308a12d9273080e24ab89746741fc409a264f158f3b29aba140315e852b000b03238c55b8281e4e4f000b1d6fe01cf39c0503fdce61bc5ee462de5d42e646000131fde59354491732ea1dd9180052bc8d9273080e07082727e7dd0482c331850da930378592df4ac000a6ca8ae9ae3fc17a19c369730de9374100009813505a4dc8a2f56e67d,
0x1302c86a2df96c0024a4f217c852744e80008291829b7b939060cb6130c2a4a0ce19c004c894e1307a0f84f329c003ff86591af920bce19250484dcc79180054d094134272094982132124a57a2f4691e20685fc3705b4de5e437e70001807236805799ff22a0b0d88272ca045701906924ac8c002a6e46ce02b33d8bdcfe2110486c09893723000ce00e339a0910821505cbf09c490f16474959c00004c0d6e09fe8a7ce6000f01e63ce49063e77,
0xcfe2806e65b7f7964d51245d43b97352b000ffc610ce3d236f3de7cc8a82f31274bb3a01fee5b41292b2ca040c89d000066ca25c50486dcb69313a0000cf726a6e604e929f40067000ff73f85d17b96cb7a4a7f79650686394e001fc5d9c9b9f83487015980728e6101c5cdad86541a923298975749d00052bc8d9b4460a1150af1fee7fc8b96c33896c9269c4ebfb57034833800c0219e5f8eb2486b090b050ce002538ac17b32428a0786019d3a067,
0x3dc038bb37a12829905a020aa5e8252740015271e80100400ea62757e39db3f5c19ae46b25e5697a19d3a5c9a9b980564a7d01767268540d332728e81cc2038451736b7890f48db0ca8355d0970ce0013a64ccdb4ac460a1150ff73f8c11b837b2dcc97f79272c9aa2490bd730ed1dc146182e36904293a000bb39329588a12d9273080ec8d96dfd8ca1b8ade95800499918298660da5eb2300049b7086e0de79cb70f53d218a27de86460019e55e3fd,
0x1f23e97b3f10009d0450964ea908220460936df0700e47d6e2649813cc16c5d0bbc56aa862a3b0cc90d3a0001682d85cbce3e27b8070cbcdc6a32911fcd09d4003f74e97c905a7548411824db701c8f8640d80cc8104eb820607cd3a0001682d85ca3e08a118f89ee01c5d82504d41224b216492f462b1391e1080c1bd8344ea27f1a0d61bb988f10bd4ea001772f41d040482aa34ea0013a24208d6dc0723eb719605d9e64e80005a0b61728f822846,
0x314827216490682115eca01ac47cfb2750014d9fa2747e22284b275b6a110235b701d6e11f07099279b158ba5543151dbe514c199faa74000fc52104408c1c2db80e47d6e0f352bcb0f94534a77e2002f94a73d47c4628cf97a2f0601fa3e60c08f2b1bd7927213e60682129589f46019b37972a56001772f41d040482b49a56001cd11f8f32347c8fa5ed2f4000ba176ace538001682d85ca3e08c160f49f13dc0386597009614264889cca47e46c79,
0x71c1b4699e823c7041a1ef1bd28646152b92002958d33d47ac6f11f940ca19690a93d924425b50007a08f326654cb080d2b0003386a8d91bf4c8f591f940ca19690a219279960bf1082464e0fd6763924dbf1000fd13aa4208811824db7c1c0391f0c81b06042d9e0176302648894161b5372750003106c8e047c114233f14ea03ace1ee1aa8ec2a838404251bda75000de85320b4ea9d4005f24169d40759c23f2834003830a189048847e2000bb04d,
0x1886a0075b74048212184d0ac8ec6823e08a5c72880010e222e791e940bb979101c9a000f5e521a1984071edc8c0004e8a794047cd9dc9000fdd3a8c219c7a46dbf1c96303231e001d6ddfb64db920e13a800474902f705640c26101e4d0018b105dc9b92002958bf1a67a8f58de23f2819432d2152784209156992c005b51807800765ab6f7c905a3a4819782b204130274b95c90717ad548de3de7041a6460016dd1d24009a18b2da04130276ee171,
0x110cb4d400eb6e0e101208bdaf38612a9b77914d811e0acbc91e5b228797800646c9a308d400e4876dd0465b09a1891e0d02e2115d2e5e000fd04509636228f28a4208811824db7c1c038c085bc57984442b0cacd988fca0ca2003288df1c1959f9e5e0ac189f80cb48630cf8e510008ec680d647d9b022971cbc0004e8a114f7c9568d036647e4e90a5eb968000bccbb958005c9ca247e5008835003adb838404822f705647c3411de5100191b268c3,
0x2284b1b1146ac1f9c9e1c14cb2de7048618836a3c1a0ab4501b023cbb88090254d9c00008c1422a337a0608a11b38240cd803ae69b613a80c1c06131b9b00017675832c6f1e01819b3360001c14c920a43cd85c43167000025af91b113a28cd9c9e23ebd57810acde0032f66815198c60ca023f9932f00041411023049b6f838072061206042d9a81112808fcd0cd0000542bd94047f166630002284b1b11477272f2aa194ac32f000a659788fca0,
0xcd8002f9e5123f28053e801099b329a3b3d4ca33823ec6e26103a050c59b00004508c16034670070716f5e731bb32863b2c20e4317b2ef68a41b380009438d04f90a218bcb398002ed8d42585023ccb06eaa665aa687ce70000ac5f9c9ebe63672da3e91a1608a2f665a3591d8611f51e42596fcd8000f5e65ccc340f6a3e01c114bb6510009d728e5ecad9b33820a08811824db7c1c039030901406042de2823c6a041888992309208565e847cbda75,
0x23ccb32880097b972538c73c19700039a9a18888f65c18e35cf049f94f91738800ca247e5067347c3406ce37476ca33b8891496ef22ab1ce223502e120687885eb2d214431796510017ccf50c71aecb08f1e8cee000228460b01a12120212224d044ce6f596c1c26ece0224de8dd11b8d339800ca230ef988914829adde7047c340fb23b069849040700ccecb2880008a119b204b4645c4ba861ce0002f966c48411023070b6e0391f4bd94e780f30c7,
0x47e81446ab6c6c0c0fe8d7ce20010465b30c61c07177cd212f38800562308f4bf17e200159df319c7a46dbf1ca2001fa651cad8bf3624208d6dc0723e560248522aab22314f34a73d58bc000e0cb82915de6c0017cb2e242088118385b701c8fb17a3b18a5ec8f9e0180ac6510929384008329fc5e0003366940efcdfa8981478bb1783023c7805f1c513f27f178001bf7ccf49f11979700066cca2908220460e16dc0723ece247e5065c14cf946be03,
0x22c4f62c23f724d94a036224eda8007e36d5fb04408c126db80ecc39df1808914829b22e24554f94d908d7e435f0191e93efc40039bccc36c8fab09402133b800be58c33991f941a00426243d236edadb50007af3365348196e68680109890f48d3a579cc0004508c1611d0ca198901cc04b2de5c430e710014cb2888914829adddf2c8b890d93f11b79c0f48c23e80d33891f65a50d7911e360235f90d0218ca1f8800ce21c2dbe0e01c61833056,
0x1be3829965ccd8ac7228851358dd01e4b4141183363ac740031668023ebc17a0e920e431a3e4b000fc728e4b41411023049b6e03903673cef8c306882554234479b27e2000d41ae11f9cc005b5c619cc8fca0d00213121e91b6ac725e4b0014cb28e45b6a828220460e16dc07206cfa30a5167b23f28341624d0727046a030cd8eb288002004194fe83000210489a8d040012ecc91058dc469a8cfa000bdb9a0cc3091fe3a1a18d81811e93e35cfae7b,
0x5eb9ecf00c093928b41e7b0005edcd8560cc81d1ebf37eb7dc18092130378f50d3c5c6f44fab6bee0012065bca247f3eab193d8906023a0ac7801c5eb9383f88129eca200049642c939dc422f5cf67a51d056552378b91ea3de13503898286bc06990c6559f4000cc3d47bcf88c5286fc84c0d35e04319567b0019473bab193d890601e9474158bd84b71c34cf411e64c3f88090253d94400092c840d0f78cc1bcadf3b80030c61c076690965df28800
]
private def chunks_g0_3 : List Nat := [
0x1cac33d88514881b39bf10018c33d88e12481847a030ccf946f3f5cf60015559119a7a9f2ab318afc86a09fc5447a4fe7b0017dc4589ebe58b32291f365944612b110ba017a11e36023d030460d09032da36bee00264e5108994400630ce37df2884409281adbe0e13080dcd8660acfd46f1ea47b8b8699e823c0c0de89f93f7dc00240ce28184c2030ac1873484b2df94400671ca211024870b6f838075f723f9ed58e24180782fb80012590b24884,
0x12c6c451bf393d96f178a6b777cb229b023cbbb380fe20240b41b2e53c50f092ee00198f3408a12c6c451e2fc8b6ecd811e5dcbc87f10165b2804466101c50d945b2c7400154bf5942329f9c9e09a1887a90a228a2b178007e82284b1b11477dd2104408c1c2db80ec57984442b0cacd988fca0bee00317e56b937dedb80e3502232691f9417dc003f393d96afb846c1c8f82b0d04778bc002024101602b23e1a08eefb800c5efc72b63abeefd8235b7,
0xcb68e866236c8aeb1fa80e36c1884ea03c740004509636228d580a8cdf8bc0065ec4b9a050e6318281b38e250002284b1b1147725550ca56189400532c7437c706565dd8950504408c1c2db80e40c283146731062208f2f423ed99770001182845420608a1182c068c4b8bc4f62cc8a47d1b050cb6fccb82f423c2141c1fd99f92c6be25000abdfaca11a18bc473f309a188b8e2f00080e4e862214430872a4c5e001b03f0c4a12ef69700718940008a,
0xc1c6042da671b328a6a9515dc002fbe25112292dde4541327c8f65b7a62b323a66c247881a5f700082ef9e534eafc504e5b0c499b12800bee29322ababee00105df34eb989f8a09cb61893706d2e37dc00084c92fc4005b54177cd3ae801088272da6e09a188369715dc0025067f1ac47cf5a7500135b11d2e2349d13abf1beebbb12e56c5f8e9fb04408d6dc0707056081850682ce78a04191e5e847db3274000230508a840d944228460b01a060a40,
0x578244511a7c74002f9a7597a21105680c74002fbe251139164f8e51d24795d4cf09e1a1e98ac189288886474a4a2c31df70017cd3acbdc5e34329e2541196d370684cf894000a7c4b894001ea3d647d9432c23c7a063907218bd99db451f58bc002ba57636712e25000110384bd97a00312a670a01772dc1713e5c0e280eb380e3128000b01a137050cb7334b800eb3847d9611e75e0e0e4034c4a000523f1be69d6fb8005dd7de694e241411023049,
0x57527c8f2b6c6c038635b7c5e2b12be2f00192c385b797a03856267c5c783258004ae2b317e5357427cded2bc5c99c2e97001c0e0f6e4b000249f8a019401748fcd0c7400105e00c8b6d56fe000009b9378440938382d981c4a00300209cb69bafba0b1136ef22c9f23cae9e98acc8e99b090343c5800000a44177dd3726f0881270705b3038000004e0c81b4b8df7000bbafbe3ac4b916dac9f23c828235b701c1c103267c6f80046aee0018e842e45,
0x5779aada8003d34ac6dcbd000bbb36cbdb6b9a0544a01cc47e4d8accc8bb80008a12d924d3dc9cc203adba0241196c2b266c9e2b1e70c54cf7b81c1edb6a0025ee6815198c61a7597a00045096c939f8d3dc9cc203adba0241196c2b2661a099ef7038c8c2b24d8e51cccb25e8005dd896fbe0009e1a25ee45b6b27c8f2df112fa4075b74ae2b1e9aee00081f17e3ac96828384bd1593221308497a0004c2030c65bc2ec26109a0325800c962344b898,
0xc9a00104a0bcb77dd376460017255e4a0cfe30c6b6455702384c9eb12f8bf25a6e0e191b178000d17dd03e4b0001402ee5b856404b814c4f19180020b8644148c14dbee9b970b8209396d3d1144f18bc0011a5dd8bc608dc1bd2f4671ea18b8eb36e6ecd022b24aba140b3177000b6b7265011f3da7c9e24d006135407665ccc174b863a0019fee4db5c999b44a9a7c018bc002b79423295d49e1363d4852edc000004209114469ee4800c492f4560c2,
0x93f94f279ea4dc1a1338d9c6f2886391056d0b446e4f0001402e870cb793e120682de82102863406263278004130c88865b4dd968560c49ab91d3305f4ec788a8e5e00194cf52660ac17d33c2dc6e31c46ccacb4002f9e46ca396c2805d0e10bb27c2f9a44088a2eb2e10aca1151c9a70c49e4d0009b83464b4ce3431b9ea11a25c63ab6ca20002805d0e196e172082e003b278d01aa7bb278003d60e2f5c2b1fc4059464f0012833f8d62027ad3914c,
0x4cc17d3b90c64b9a0006534cc17d33a7785b97b2f0004170c027868c9793d33e6315895edb80e3c079863e630019784b89fc5c7a0de8302e618d3365385927885663000aea4f90cca67a863ab693a2372f0000bb96cb7c2e0c64288a273c9e002e4abc9419ff22a0b86013f2589713eae06964d37a1766814d5c84288632ac9a000b7a010c624901e4d0018bf26e4593eaeb2f64f15830c624a21ee44323ab913cc948632d2310c42342d11b9d317800,
0xc9a000b897208b9dd0189740d9ec005f7c9b9340020bcc57df340624082384c9720686f3378004c09b0226680014cb3fdc9c4998f22aba1b79a8561e9cc60015babd57d286a15f3c5a364f41e96ac24c6a8db010aea4f10a6512744d94038a7b0186630018bf12df7c9b98f22c9f5759a027868cde99f2f0acc8e95edb80e3c278063e2f00194f2f1ea4cc18c639733d04f72f0000ba1c32de4f85c82138df285e40b378004130c87b910cb797856647,
0x816668464102a3324a02819f400659b939fc6b2b8c9e00317e63c9b89327e4557436f350ac3d38bc006303d07a46daba93d93f3ee86bef0c34284f0d192c4b89f0c66f418173c9e0013166808812d318580ada16508de2e47bca127a4ec9cc846860004288a273d0a002504d0cfe378a01efd0800104a0b8659883120412e5c422c2d2004419367d00196d04e680a17de1864fc9e002e4e4d5799fc608dc1bd9173465b3de98b3784bcf61583096f,
0xc9f896fbe88d0d9515e095150aeb43e5b56c6a0075b718c80933056c9e0021868615926c7a8f685d27a4f8a0cb681c2fe474cda1800649cb37255e0a040617d0368800193f44654578254542bad0f96d5b1a801d6dc6326640415b27800d0c2b061abd9372844a9a71ea3da4f49fc8e26d5ae88001a1b29e88cb69bafba660ac17d0089040fa180042ed0f2833f8bd1e926f4400012a2a1041a8b6e03b438005752785067dcb69bafbc3040fa142fe86,
0xd0c000490a47e2af2f9e42cfe35b28ab8cb7a104be3ecfa2f4f162f2480d02527a1dd0b42297fcfa00100a0b0bba100026eca282efbe510018fb2de4fc5f9f40062f2e25c8229244f50b47762f0001433120bc9e00317c2d1dc4853d1242e98bc000450aa5da159254f09e88162f0018bf36e4fc003046e0dea647a8f7e865752785067dcb7a104a8a835003adba0a114b3062bcec0000324e59d119a0d520306984b43000c999fc4adc934f80300000,
0xcb793f345f7417a102e88e1245bc31a03d0800300e5ac4b7df3ee891137caec84408d6dc071219922b13b1243cf9680020b86013c346882429d89211485c5c83196f0ada2400174b6e4913b0ee4f5a2000092146291f8a0b5790c33fe84c973427009713e7155c0d229ab908510c21cd2b3e800cfba193765a158312f9dbb57791d3305f3c44901a27624370f2d000ca2226f9645575324222088623bb2d65a00196d04c2e0a01743817024a9e881272,
0xcc412d05e8a0005c4b90452489e877276cfa002992bdc5b8b4000dbcd42b0f4e7b000add5f5f3c5a24c6c9e83d23546dabacf77df44e2d0009882267b4169a02284b2ec0e0de9c51379ec00662cfa189040a7cf6716178382485df3d8002e332c2289785b33090e7d00082104c2e99a086f5838281228b814a0b0bad0288d214b933d800b92af33f8c11b837a996453dfa12684e0cde5033ddf7cfb0bc758ef67b9bc00262cd012f3d8560c25bf3d800,
0x8aaf4608de9a19b8f53ac07031531deed0200026862d02259ad09b34fa0400668d0e3073fe890014cb3c67f12a6a007125b6f0c73c000c9396617924355a180060112d924d3e5ac4b7df3d686be5984075b7bb396800201d0c26c5020708c17eec8a757a34a65e86000ad95e0c6d0e1582ca66d0c0015d09b141916182070bf0b34290c21cd2b3d000cf06a33d125ce99680065acdfa1b1267b574aef228c2c5ba2afbe89c5a0013166808898c2b67d,
0x9a23573c000042088bb9ed01d9e00064c4037dd3762d4de126db8200cc1c1020997058b4005f3c5a9d4420a2cb47ac8fb2c1caca24d8bd9424331680018c344692d4cb4000428a4c8b27e694e21ca4d17664c0009bb00645be69d4420a2c9e6b44fb5d0926ac071770447c08f32c91639976134c5a0024fccf23d800002eec018b736e86cb59e3260cacf6bb8002bac982831f5d9151a073fdf71bc81c22e7a356039d664c0018fb44dd9cb7a0454207,
0x1508093a800a5d8b74364556d27c7291e19589042c9b1596ac109f0c5a00100dc6c617df3c0ca1b8adf43000cc59a0311720447bc660de56f9e00062dd02806fba6ec019e137849b6e0803307040826dc162d0019164f8e523da04dc0210447fb40800104225764d29c44d3408004dd80322a01be69d73d20214f9e32d1eb04a47d960e938a27d94107218c473c00057793c6ce78cf0000220490cce55cd8d5cf40010167814e7c26686a23ccb08f9eb,
0xd0230d372630cd8f84b870409a0400258088129318d63d79f412862c5e25c4f9bdd02003168875682b12c04440498c6b0a89404ccf5e4c001a1b16a6e4de11adb9300e10c883276c5a000618d6cf47ad01025266cb2503281fa29c861c513eb9f168002358b744e6d9362b300275c8aad95e49f23c2a1015b70416ac10dc44ea00100df74eb9e0650dc56e9d40060040393340e000017dd3ae001409bc22046992229036000003947332cd120013ae7a,
0x4ae2b295e2e4cf96e669375145095a0001ce3a19667d000a254713bc98002a2db2c6e0e133ab838b96d040a7c740013726f0a196cb820801c0baa2838b647155c0a7c5e00100ab4568003184bdc5cbb9770009958390162e5dcad0270682e0038171bc14f2808fa541587b55a00019d8c31d2ee0009b9378502e00b8de0a7570af46b2b4000bba81d66a0b5a283a75a150aeef50c56d91500df756f93340e6d140ad05625808812b3e862c5e9d400686,
0x1fcf3a4f687cb794c65266568001022ee112290535bb0556d4dcab40b01753326e09e99f17637c5e2b329aba93c2189baed56800001203c1d8e8278685685c0076814ae2b3450a741196d334e4276bb729aba10cad0003d494047f45000b658dd33ab814f96d046810009b937850cb65c10400e14eae2d963a000bb95a0580ba9993704f4cf8bb1be2f15994e95aee0007812b80eb6f8bc0060e5682484a62f09e1a0b800e05d930369749a78ead1c9e,
0xc483092de7b08812cf4027271a202c5b55dc000b81254e49e875b3e2056d40012fa0759a82d68857278005c95dc998610cecf67a09c49e1fcc99930000a01743865b85c3f8b813b4e4bb80011ad139f55a01d03d40eb3505ad16dedda015dd9b57692f5d8ad000204b6abbb1863ac5d8dd31aee0007b0f70dbc74000250504c58bc0004e0da5db265b50009b937850a8b7cf1b91f6587b0f70d593b68e5090c5dc0015a08a12d9b576c9bc922b17668a,
0x5e8c2870d14000ad28a046b6f8391f5b819e3611dd300ac7845f0305662932299e40a2355a0004853ac5a0b61728f8229f11ba7b99363411a67277aee9da9d6f7514000224520a6be4de818e706f6c98002afc22235012ee000674d0cef9da9d42323e19e361562b40009085a0b61728f8229760627b93a80000400edd274b839db3f275a215c689573c534528b2b485946a4f5185717257766d1142a15a8ac9921133093b8629d000204572bb933326,
0x68276f59bcd1800046897130678182d318a320fae8b0009085a0b61728f8229e93e27b865b26d16156f723b4eb55c6b5553382371a275000bb86b1eb47617c8fa6ecb7918b827534da209f33b1c25487e2f6d16003438e51cea3b44000536a9153902d0e00028557aab91b24e46000674d0cef9da9d4235b747c0c0188b6c627ceda8005682284b19c9de21c441b19da6788f51423e6804ed1808d6dd1f5b80614c15a0004049093a8b647d7ba8c000,
0xcd29d0388d3d431de0518000314681d43acf001809294f94ef5ab05680029b3f45689d4450963393be768871106c4cf11ea2847cd009da3011024e0e2ead982da750016d53a84408c126dbe0e47d6e05b1810b7a2f4608914829af94c940a1591dab07ca0c5f36471769d4002070cd7dcbda3b4dc3148fe56d185caab84daaa81724e8c0009bf464a73c00c4d3034346fc5184510cc4fb469505ea3854d107527a300033769a397468003df96335830,
0x737566ad0d53cda2c005b5c60ad32368b0002344bbc07860c0673c6ca2000f53950cc379fae46000fd28c242ca37cf2319d342f06aad57c6e3551f0452ec7b818d1800022722bc323d27e6f8e195c311e33f706013c3423e1a08ec31973ca2002f9e5cca391b45a3e08a5c42aaee3ab56aacd55338251ae6460003546b2ee5dc000680d93b0f19fb85d2e00e34580008811adba3eb6aad1e0d18a3000044e45787324183c61907505ddb5000ad0eaa3b,
0xaa7890680d923c7515d3c67ef56b2b4df3b013c1c559cc35555a000c60ad345845d187a8638de566fd46c9e91b68eb310552e2ad0000c519e34329e714168e82a971cc5a300068b3d431c6f1e9780f15fa88e1b7988ba3c2069a2c000c5ca6f004688e40eae9e15a5cc45d01a68b000ad0f50c71bc75959bc0060365fb5eb56800022046b6f83b45a06ca2684181d619480c2b62e47b94400049d16fcb2899d342f04180319df554eb3c39da33322e30,
0xce2674d0bc19df55676d59ab475066624b926801c1e51aae4d5a0001302744f206c61a2d578dca659c5fb8ce78023956e71001a30ea68b35756a77d559db5674580018a31cf568c000758183c6bdc3651d68b000ad0ce9a17833beaacedab3568ea0ccc48fc4d00383ca355c9ab4000ad34589a138f0f1211e7802355d0db7e537cf48c27ee1a15a000c61a2c468987ed71b4580055efc86e53255a24b38bc07ee33b45800a9ead04d09c13d545e1bf6,
0x98f3aea7df2993547120c23a954de355a06398677cedaab5668c000c60e6f230d364c001fa5184859451f04564d9c4eabbf1a73be769765dc684f18315dc000448a414d7c99337ace0fddbdd9c070c98006713aaefe77aee0ab3b4b8aee0002f85fabece2000678d71b153e9b9d5476fde63d51a602faa9d5a566292f92b1cac76104038cd212f30d59aab94400046b6f8391f0cf1b07551dbc178c2f8180565662932299e40a2368c000a319455a20a,
0x3b2fd41897609b9c0001d6060766f70d94759c0000c51a07581823abdd9440004408c12707206120280c099c78616c4188823cd988fd1464c0004509633821cd8e6d1479595d2ee000ad177326a315685f0bfce2f19fbe51414278cecefaab3b6acab4000224520a6b777c958e2436475f2b6460699c1f90cf3b00e330cef9da5df288003a8754660d33cb4600004408c126dbb26a3081b2319d104217123c011e6c99300011a269e0624c8c000448a4,
0x8c126dbe0e30216d37267bef6d503ab43420c0eb62e56800046897780f0c180c878cad0004d6c474b93aab464d451fa5189e556aac99c33a2404a8be40c114234f19db9650509e2ea5c55ee560c2fcd3a8009df55676d59ab200045096338f00438889df5567699e23d566ad1d51a74508fbc43ca32e8a0005dcfd19320a11828503045d1627b383260006750185f10ef0c8f4dfd160004e9b136c23b382af1b8ab7380009d3947380c8195a3060bf3,
0x73447d2ee8c97a3863ce90000ad193045b6ba3ceabbf9df3b4633924ae3595ebc57e2f081a326000c9a8a19d9df56676d5a3a98b92a326000224526457864795d49f1c32b8561d5c8f2b8004f2ab5564ce0949e33b5ae68f000efe77ced2e25d52b8d51ac1856ce111328234700018a323461d557c2eb458003a8f004a4f2ab5565ae4f19db6d40008d12e6715e3c0b93566ad1d557431a8a00040f7dd3726fcb681724bf157b566ad1d51acc9800044,
0xb920d1e168e0001144c09dd25a2d6be80ab3568eae8ed1c000ea1d67813484755aab26ac181a606868f4900040d450cecefab33b6ad1d4c5c9534880008811824e0e40c6068a19d0b7566ad1d44cfa2f4800095cc9b18690d08116dae8f77f3bc674edc48f19f8bc40705da57000cf8674d0bc19df94eaccedab4753123f17899dc1c177d080028a67c19433b1268c57cfc699418d099f0001d47819ec4a55acf826eac9adcf800022046093838c085b,
0x2230ca4f84f944320ea0accbd27c00326c619f022846b6ba3ddf8ce9df891e34ed7e2f101c17664c0033e684088124cee0eab3568c09d4d1816d2ee7c0012bb47691c8aaf2e4e245759ee57000c61a402284697a3306762457cf1ae4bc4a640e1d669100075a5ee7b1c24799c34067c4065e80040d450ce9a1ab3568ea0ccc49725e267fa640e0f3690001a4747046c8a82a1205f13c80f470009a5a4348a0ad1c67501bc1ab217ead625c8e3595ebc5,
0x3573c676a170d45db441529724fa5100034208012d45cbc0004be111ab3326e1d53b047e7955a26156678ced87639072e5fc9a0006b1d53b00848fdd823ccb1a00e195c001e1cdf23d288000490cc1c2db82040826dc149f0012b95a68e93fa4022846c48829932b40019bf31e4d93e000ea4f2ab55674067f9e34ca769710aa17d31b26000c98448a414d7cb229b25754515a624cf6ad0002b44110c72da6ebef27c22db5d1e318eaab400099e168ee,
0x80937e64cdc094680d93b327c0019ccb2bba8a0956bc81b3f84508c2f4b8975414f0b3768c0c3374a13269c4c98002b4a0759a82d68a0f42a4fe4595cada514d2c482144d19d56800011026342268d1cae001a1a4fc9f000292dde45042ad8ec2ba18d28800201bee9ba5142bbbd4315b2b793e9bef9e5e1ac25c4d9d53b0096ad3c6ab24cf168d93564c1a2b3b1d727c004a293e80937df3cbc25c4dcae56eaf9e2e8bc22354eacf2ab556726845,
0x580ba77d599db56b1aa54944000230704cf27c001d43acf02da827058114490949e5568d35b7ab26b678cedd0389436b26cb616d046807885c01c32600062133038af335053ce023f0b2bdb26000ad33699d77e2b2794f19dac9a81d66a0b5a283d0a93f28b2289a56c3295d2b4000806fbca20899e92c0cacf1288002021519bb3fe8c4c74ca5100093e8044d09c944ad9e1ce2a1977b2ae0023c3ac8fb4093e002fbc9f0881250bcc911426e1249f,
0xaef6deacd79571a0218e612772f400326112290535bb0546e695e2e93f8b45668f08a99f2da0814eae1e257994447f454af1c2c98003bf10d3bd5d4ed18c94b168003a8758ebdb504e114560bd9936dc25e812e989436d2bcb68226e8a7c86f108f142280d329580031099abcca223d4ac8f8e16814ac0042caf728800326c5d27e51092c00eff478454ce1402ee5b4105c01768034cf101c3260013beaccedab49492b8c67840a9e28d6c00000ce19f,
0x2f45ec3805b4165e2fbaee0016e93adc1ced9f95a510ae344ab9e29aeb5dd77503acd416b401d03d6dedddb04034ad024bd64d8c31763a568000450a1cda6acda0a3a5600101a0464d8ba5e8acab5564f6825346698160a37866acd689f97a001dfcefc013b4422524aeaf46b4bd000ade6d12f9b63486b1da4c60b02706834c098ba326000bb902326a56293121d41592f577000c612f4650ccc49908151efa56000ea1d6ae32f40382785956abaca2
]
private def chunks_g0_4 : List Nat := [
0x881191f4c9b702d1b15307ca0c7218005674ac230e04858b4000be1a8374f0e000008fadc0cf1b0acc5f1e1a560025ed2b97a0004b5cf3396c00008914829aa15bbbe591419bd3168908235b85602f1c94ed9def2a9580097a674d01a19df3b44252b19233558cbd0007a05a4a73e6909c683108811adc3900b65f69580064c324658cd566fdd5888e33c25f25baf0667c05a5d6484118f0a3e18b2f4001e8168908220465dc1990388d12ef5993000,
0x40d978002af5662fc668e0552234479e633a686670459df3b418b8fcaa000f40ca19da30f8033c9b73cce19d12023956e4d000ac5fbdfac965ca7086397b33e992b3c8b9340009914428cdf64b00012430a4097a001fa5b097a9d70062d1496ec19e4377f3be76b924ea0005e0bf57790c002bece2334ea62d000759e1cc619233722a753b4fdf45a3e066ebc342750012f70062d112290535bbbe59141999e36423721a421c0fdefd2b1178e4a5e800,
0x64c0004688f3420c5b662764c000f91fe0662d1215bb0881191f5b894e785771e60cc31505b263421c0be8315dc0013ae4dcab80331dcfb60670cebbf1793c8474f19daf0819b5e4ea00316e4533c69048e24c86753318003acf0c650cc19d914ed033cab73ed83bf9e53c676b5ecaa001fbe24d177eb2a99c33a23b2a800109564d055a12ee4022bf2caa000598b71707ab26e5ec0033d57e55b9e6704864d001914cf1a4126f4a67045104224ce88d,
0xab2676fd6467e4115ae52b000afb388ce3a94ac000b316e2e0f59f2bcd8032f0cf7eb7dd57b26b9e67048326000acc5f8ce5522344799d340686670300633be7689171a16cc703338429e60cba1ce3a08b2a664c001fa5b05dc760ee3c419e8f822db5d1eefc634ef9da211c9033784bb8002eec00c98448a414d6eef9645066678fb3b119e8f8231b211a8202605955a5c863062472bb8002b3a56114230d8484abece32633867a77ced12e684bb031,
0x1542f978b6a001771f23fc0ce5397f0ac188bc20b0bf7e900b909902d50388d11e680d0b8f1080c4e10a78c1160738e822cd31930005dc32c66b987ef7ea53b905dc000f40b494ebb9930b5a573b6fd20b9de190ceb9c0aa235f92ee000e342a8564a63691ed2b000e4267093bf46810586c11c82593000338fc02a8560bd3bd05ced0cce405aa401b494d770004eabb9931d83b8f13000cfa5773cce0954ea00295e4533c24449e243a82fead3f7,
0x9682d930002e461b27aee00135a971204ea10c238482f56d5775cf33a6704809534823b22a0540e1b13a8005dcc98ec1dcc0033d1f8620c85e02f3f7b627511e8c65dc00193600c5b914cf1a412224e670cbc86751930003acf0c65e4599da2c4fbf264c003232ee64d801fa8620c85e0bf8330bc82725ce117034cfb2ee0007c9930b364c00177600a56bb80064533c69049b6499c2085a99d7e4237230005662fc668d8552abc46d2b33b3b677d2b,
0x10829e1890885a27ce164f00048316e2d000324669ef5c00ccb91860d57eb25c1fc9a00295e2dbf412905e2d0005c9c7cc80678b7231a034280c189e01c0b8053dcec5a0004688e344b644de46000678ea2a95a826c549a03420c4420a73c0380e109f9b84fda58ff65e3919ce2d0005edca05ba5600129a5e4d2129930003d0314630cd3de0cd7732608ae42fd20bcc4bb8003260921843198e75f33f2797431f9a2992e00626844db2600094d2f662,
0x38429f3c14e4f443727800975304871164f59e000120c5b9bc710e89024fd531165ed8b40033567e393378001ca39d9ae2d000bb8678d4c5abb8003907317e82520bcc600022b260938b430863caae3f268c919a7bd7003331e0c4d0e11c9682316800aaf7e904d5533867447655000e35c785b31c0ccc603134268f232d41339340064da578b72adfa41612b168002e4e3e64033c9f918d01a14060c4f00e05c029ee76550006796a09b34068616031,
0x71e080d0e4d1a4358f78222e418b3464d00033c6a64d33a684104ef9dae3f27800c2398c22a02092c9b268005dc750eabbf9df3b4628c6a5621042bc4160335e339008ae3d5f0d60627997700078589019b92a56000548aa1567872f66308abb8f95e6c0033d93049a5618431e554a9934631ef0663397018f06268708a08c96bb80052b18c7bc1997230c1ab2ad2b0014af27dfa09482e958002e4e36640330b69a26806d10868c18e2dc9f91849c2c,
0x9db93c000a91542ad30e4d000bba81d66a0b5a3269d577f97a77ced72011727e4595cf0c588cf2e8080d089e40412529aee0002bc581dccbc001c8045c9f8c1c90224a831467ab71a476b27800c9fa192a392044314f7ab71a593c000b1c9f93c000a91542acf0e4dc8b2bb3d65e64cf4c45a020889674625ec9a000678d464cc980004508c809c809eaae676aae7a0001250109ebe4df431a03cbc00100e6308b7df27b9908812b268b618a98f26800,
0x16c7bd772ee00025ae7db099140e82dad40368c00204cc6116fd4c8b4694dc781d0925c02daee8584e49b46e678d1c792ee000483378e21d18b4421a2346bb8702e014e7084fcdc26cbc49faee000695782f52758b400268c5a1b5770004eb6af27aeeb9e675dfcc81522a8559e1cf540eb3505ad19ed0089e404110230494b3a312f27500012827398992114463994041259367b0006704689534826d618c519e7a33d00008611c2464d77f97a77b90,
0x18ce35770002e4bb97700071e0c49e1774ec51b3c00008a94d2a38f09398f3c19e33e0d8b90610c65dc4bc2d31c16c9f27a8569e081663000234472050c21a8c3033ba391b3c000340684189777260cc1b0d633e24e6986d5dc184c66630004749066fc5a002162eecf029e1890821cd1d7700021a5393d2ee000ad00480a4eb442b8e230520b689573b5793f14dbbb46812fd2ee1559793a8003cce4022aeebe78dcf7a5471e074ea0ca5dc000548ab,
0xbb0af3e1525d6b9c806460009e13d102cf80004688ecc61550442e13a2796e89485e4088a2725d6b9c88e7b000680d0ad506221049b8f85c156158fe2049e972153cf400022a5371e12430863c8c0c4d09a606c63b3185b33c25e16c2b27c9e93c102cf00004688e40b98c001773180cf23000cc695424a561acbbb08e4633c25c4dad95dc0004764606682030972c8c000d01a1108bb84999e33e0d8b906113e8216c8a75dc0026f2ee0c39e20e055,
0xd039e1c719e33e0d8ba68a12e81e168620c81992b39331c4f82dc2bcf9918001a0d142134500003e090ba68b00067b3c67a71cb574209fd14002b4566cf19e9c768111b98d03862d02000228464ada180020540e18b42000340b5449e810003206c1e8cf4000628cf3d19e00064603e09281d662e4e3e82d6808a1192a97785618499256b391bf3e14f67ed2c79e46000bb8f5b8ecf0954248610c695870646cf59eccf19f06ce48c7097136b806e26b,
0x5dc000cf1d410c3146319f06d4ac423927882cb06aeec5abb800568acc7506352b108238d067c0002a455e2dc8d9f2abdfaaaa6761909a138279049a2066130c318e0be61c0f99c11a81a1688999211088c31c8c0026408210a21ae9033349324221727259f0cf68b08a9542f8616fa299042d114f9f000093ad0b3d68d6614e3290405671b9f000646aaf7e905c32aaa67426e5503e82681d66a0b5a2f3099856afc9acd519b918004c8c8c2db4368b,
0x1ada1b23000d14fd323557bf5956aa99c33a1344a4de08a82d1f0b613cb1b2300072532019836ba5918cfe460002cc5c62dd1400311e461702e5c93f4d0c0d84a1a64853782223ed143171888d71c81c33646000781c68310b65f745000cde2cc5a3927e9a1819836124250d32429753782223e0346884de3171a7802d8312fb918002ee15597977000c8c755dfcef9db9f17701f04940e82e8b08a5c9c96861ac17ece2be10a21b124da6fa4ca6f0a6,
0x17a2faeb0335625ca95e4b11c67b230b812eebc3406440fa400033f697384248e41f43f147e46000674d0084a56001774d6a5c47490646d20755dfcef3a93b4658c678821295aee0002d45bdb808cfd1210b4d2155efd6557ef554ce19d1243802604d416ec41989c345a40003929900cc1b5d233e69b4808d55e3586e9e83d632f48000d1c0c6ce2ac56635b48000c4f8d50268e001918ea1d577f3be768c518d9f0cf52b10c210d03c419a25df92b3,
0xbf5a434955aab2674ce08d11cac45e0bd566771e209e1ae24df904508c8797700016f6e0230580d0fd121635d222d1598a45622f0f5de60626846309e3460ccb923941018b4900017d75819bafd220034855aab2670ce88d11cac45e1d83b8f1049cde08a33df9690001a434889a138278cf1a45622f0469a206624e6f0457e42d9fb070ccc2cdd8e90000674d01a1a56208432b1ba40cc5e19e127378229740625dc220709922cdd8e91000acdfbca7,
0xc5ba534904308e12326e9200007e81d66a0b5a2e6d07bbc80a850440934312ce94000672d808d11c256179a4138818231a54140d8464c9094dfc2643085c453490005dc10c23848d256c6d5cd623a481fbdfa53239146aee001a4b49cd6a5c474902991c8a3676cef33aeff2a8b5338130bd88db6afcb4900015597b49800d213588e92053321c7246f9db7ea77bbf54a2e47e336d2400326bbf9df3b52ade4162773480005dd6c6d5cd6a5c474903f7,
0x85928abcc9e3a89495c8ce858000040a91542af16c2c9444e6bca5108b2793b19f06c5dc3813a8601b4c72760002484a1a35ab9e929b8f0924d8bba766785447caeb4ec001775cf33ba2ad5cd6a5c474905b03382404a9a411c26c4e1a506da48218470913854c8e487d3b678cf2170fa85e3f30d881eda97b098bb8002066bcdfdfa0469da131054f17e73c85e0b3cc9a48003bf991a4a6b52e3396c046895348272ce9a506da29e668a0002a4550ab,
0x19c95022cde278b9573e85d0a000d01a1a5768ed180003fa2ecb686c70000efb91b4624ccf08613e67c1b1722ee0c430d96d0c816d18005dc7ad6a8cdb46000628c63c6b6c188ced1c951770005dc0a416d10ae388e89573b57a4ebac9ec535dd3b5cf77e2a455da314d8b6512c1af29d800204bf5322e92764ec00021847091a4f4849e00080d3b42c2412781268b08c5dd3b0003a92784209214667de20361645dc24ce193c001e162418d8e24f000,
0x1522a855b91c70124efda3cf6208428863486784f093410185c764759fa0400685cf6477378e31d5a04cf19f06c25c4d9722eee48673edd09a1acb031cf600046e8108b1be6f0931c86957a8367243287ab3dd0200103684d022512a38e18c3396de810002384c99f06c5ddc90ce7da0c6cb6862e9a140067b33c67c1b0971365c8bbb9219da11f6e86b2c0c73d800d0a18731e7bd0c33acb6277240d8d3031cf60004697271c0d8628c634a78c49adb,
0xcf6218cf08d55b9ec000b316890b4b00034368c5c0b9d0c9091f5b7c620c4f05a300077dc8849c6368c598b4d0c8fad180093da0740800d27a06abdfaaaa675df8a9156f2c4c89b13a6910484d417a580fdb7b2c829630a6d02000ce1dfd2a23449ac616cb3d6d88919cb134b000c8f974f5e9500132349e813aba50ea68a18a21042bc4164e44248cd34a0d9e31e32ee0c74080003fa2f430d01aa78f4a0003a991d5de247240d8669dc1a877745000,
0x41372695885132695c10363c591cf3a40b6e0c51d80047755efd655aaa134ce19dcf682f2c89c13c69049da316b6e023696d2aab51d80058d378228b67e568c004c84762d45bdb808ce481b696d2a90acb5a3cf6ab6e488534a8ec0008d12e67b3d800343a3818da300168d1d88410a6941b39217077dc8849d0a8ec0067b1702e5c968606c9091f5b74762184f19e56191dc7663c248ec0019f34c0c4469e0d083151da3b00077dc8849d2da55588c8,
0x477442b8e23a255cf49c9e4097ea642eec71a2c22e944a28ec001d4c718e000638108215e20b234ae4424e55c700031268a4a58e0000a91542ae75b9193c12501e383bf9557708410a695770005dc208532ca59e3197700033e694d30935dc948672d55dc000170362ef954006819ad4b88ea3b3aaefe779d49db91c62da3a577273d88578832c66bf256635b4323b000315588cd3b834dc88483c607f455a30008ec218482f21682f655990e445c0b9,
0xb7011b4b6533d7954002b317aac44709933e0d8b968508c81c336850005df428b817290b428007db34418cbdb2da140009a138278cf1a412737822bf216c8172dbf60898382b17bd020015652b563958630d11a594c59e960e07d01b3b1caa000218480bc5e55a00047773ddfab45dc67711c9ec5225ad801fa07416dbdcd4048ec003cb9d753c558b8aa354f11d2e338676d8095568691e609c06c6955a000136274d209533807e81d05b6e80977000,
0x3a8efe77cedc5ce4022a5419d8915cbc6038214f32be1ac9d4000a91542ae6c91c4e9442b8d12aeb02251577af29d00019d3427840d01c9de79a76b9008a340bb8494a69d0002749d754d3a8070109d91ddb1b5735b11d2e23b956e7db03386773d8953482397709c34a0db49043091345aeced9e33c8bc8b80b4fcc5e3ea476001fbdfa569956ad55933b9ef2cab11782f5599d83b8278ee83619efc82306841196cc76550019573de85134ac45e681,
0x4ea00327e934eb40eb3505ad09d2b9d71a0f429770a977f3be76b9008a9d9e30c21887980db9295c6993a00080f3648e50cbbcbb8006934e8efe77ced7201153b1a103a0b4f363771e9d00001a0405d13b000d269d6b9e7bae27853b1d477f3be76b9008a31604a54c1a9d4000a91547866c91c5dd3be76b9008b0253b08e1342d8f301b33e9d80019c79424c4a1a485e3e47d6545d6bb80039008a816048b618a799c681c3460cc2b1724ec00349a74,
0xc6ba38001a1a560680e3922ef890231d4d1793c000a915727a6c91c4e3442b8d12aeb02251577af29c40019d3434ac0d01c25d3bd724ed5d25c9c90fe212428bb8490cc9c42b40a91e37138800c9f01d3a68577e2a66c91cd035ceb8e8ea0759a82d68a0ebba852740006733d89512c6921789c1f24ad0304634a06e185f731fa380008711069342800cab442b8d12aeb02251577af3a040019d3402232a800c89943499e5156772038009ad3fc8e4d9,
0x858000cf67b10c26ccf8190365c8bb866c41a5c000a91542ae4f4d9239a4a81d66a0b5a283aeea15a480067bd2555eaa99cd2a116058931286921789c1f23e975e9200081a0489416cb144eac6d2a00349045d0c2da05ace136678d2093d240010340916da3824a2613226ccf20512868819972724b3c2b38d195a480039303607096ce413c69b4700093c9c5dfcef9db93c16d10ae344abaa04aef0b08e4d9d1c093458462ef0b0001d4c1b8b92a046,
0xd030b281d66a0b5a283aeea149d00019ccf62544b1a485fa542309c1f24acd281b860138c7c2c001a4e4f42c4e35ceb8e3877f3be769d5d29a5c4768a4e2000548aa15727a6ce38a0759a82d68a0ebba856380019ef1c19c79626cd269508a24e05e380013be76b91d2e127470b659d0242289b34902c49e38001a4e4f27177f3be76e4fa2144b1c68b08ba5128a71001a4e4f42cae75c7493bf9df3b4eae7cd2e09345846d0c358bb81b038f18701dd,
0x59ae4b1868e0009d8422b857a3486b1da0427533e1a134c0ab45000034070f33921999f00027400e02722650858efe77ced7898e33a8844ed5ceb89d5c9f40eb3505ad141e852eecf8069c962456c21b1827400068de3022184e4b3e0003a991d5d6247259140c81a34d93c000470905d71c0004ec11423176036070d0d10c53449111a614c9d80049e3a89d8d09a303c9d800624c5c9524f0001542acf2c2c001a4e4f2744e3a15dfcc81522ae6c91c,
0x2efa1023514001020ced55aae9d93b00008e12326ca2001442b8d12aeb02251577af3020001a03434ac0d01c25cb917497708c1260710a14ebad2f0b6ba89d80027401002b22650858efe77cedc719d745276ae75c4ead14a0759810825a0b5a1e3507346216851a6032e48612ee4e80028a64f10ba3a8a0004ec21042ab857a35b3e1a10586993b00004b9f0ea67c000f0c4368aae625c4dd713aba3810d663b55a32d68a0007532788411c314cf819,
0x8643ea17894416b444ddf78192f80004f0a063b27800032068d35d40002704f1dc9b33d8d209323902c229ae8124b45b42d97d2ec87cbe0013be76e97aea23abcd79001a5e8a08613d9205e9a48197dc49c0b08a816048b6cb6fa40dbb2af20020427633a6840d01c9de0c27697708c5d13b000a0759a82d68a0ebba852ee0019ef4b88eaeb5d40051410d920d14cf0665c8ff0ca0be18d028564b35d40051434c0640d972d08118bbd140000680e172,
0x9449db40cbe3382404a8965a426c4e40e092b345b20608a6940dbaccf8000438885a52f800276ae75c65f009cf86704688ed095e717c301f30bd0384512902d3b00009a13904e2fc5e0004e09e5a0b4a0609317b7dcd701bceba10004ef9db9f04288e13303aea04933e06cbbe7c0015e44309ec902f6065f7cea064b905f0c65bcba8560b6ec7318ca5919f0003b27661272da08cea0028a08d12e67e0612cbef0c2bc800cf75e4ce08e97d7528a64f,
0xc5f9d44e09e5a424e058455a02f6048b6cc6131f481b7649c4005d4c9e8250584dcea0028a09c13c69049c0b08ad6e04c2d16cfa49693c9775d4004ef4e33b538800ae3022b9c0800135a75cf6a9fa06a8e7bd2f54c47271a2821b2409e15c6920657512702c228bd8122d836be90379d5388003406869581a0384b9722e92ee11824c0e21429d758864bc2d9f4e810019f0ee3c4ab4026ac99cb9224f401ad35c06cee8bd5a026e0419dcf8000550ab,
0xcc798c004ef9da9daba9a13fb9d442dd41326980dc0e0925dd3b000af22184f64817ab4a065f7cc6b20640cecea114b885fcea00133a6909396d0467500023449c0b08b0245b0c83e806df2e630000680e0302e85dc235750009db3de9711d5d6bca760002184f64817a67969093816116048b67d206c0e1fd3e8322ba8001546867b01a0384b9772e48645dc2304981c1c2068844bc2d9748a7214bac4319e126f953b0004ec01d3899c33b9ec47575,
0xaa219d1d8019ef56e75cf9abb54e7dcfe4ea9d0560ad15d3648e2ee8109c67955aab35d4ce19dcf802a78ced11a23a8a27612b0372de7f17b0283380000e020ee5750018e33e00aa280028a09c13cae95e3c300e24c5ed7578cd70229ae81206c641d74ec000550ab9449c65f19c33a2544b2d281a23a178f91362720706a8150b85e9139829c4002710100293b19c33a23447663af38be180f985e2520584540e9c40009c13cb416909317a6b80e1fd,
0x5605f4380a746a9c40031b71c1988410d21ca871780016e2e12ad790005c4bab909913240480a16a2dc3a392044098d0a540be68dcc884c00692d0897a28001388070114533c579566abf3d9a1a569d069a554ec1185bb92b6a0d8cf88f4af67018a2d2e0161388001a8358f41f21969545c6864a95e4001eb71d6d53b0b81b47881b1a54a82133d2b1a280012f26116a9d8001e83e432466ab14e8000bd398b140245a8b7b6a95138800a85512a7b56,
0xcf99f000515ae944d29577af19fc0067517234d2baac08c3612a67c000e453b02d08d6d5168582e19d400390b140b45a9764a811b318004e329e8a0070116c5598bd17ce64f92b11094acd28362e42384c85f0c9a2cf40cb4be159162710005e8c08090156c5598bd17d761cc833bee17d58884a5669325897463450005797249c41239016a9502351416895d388004e22d12b8464a82d52ab900100d8cf9a634a21049cde23a5199162f18a344f0031
]
private def chunks_g0_5 : List Nat := [
0x3848e053e810013213a503cc6687409f273217c3225317236b420843482644ba314e800156ab0131a10000dd55e2344b898b2aaa4659eb1a74292f50608c17d15e81000080131e4cc6002daa5371e2e53a67b55e374f41f21969d0001a1a560c53a0d33c032cf5a740009c688571cc79f0ba8070116c5598bdbac0a8d28845629c4000090140a6d8dd65679f00057972598f3f8070100901b1a510867c49e7c16895c23254c627801402db6f98c00274,
0xaa8b03617f0667f865a504e800118a530c41903317fc803693664000068f420333c431868a530aa93f47000b6a94dc7e81cf6abc6ee8e1328c4310640cc5fc199e21a29b34080055a368ff0332fe6883609b463a38001a034294e958312ec780f38330cc32cbf856345a046e9fc1a2aaf45120d1c8b0539c213f373490e451aa1c7fe81000a454c8ffd2400049dce14f1822c0e71d0459a668e0018bca8ae95d6453450006458bf178004d0abc3809f,
0x46226cd10338b4178b7e94000680d0d2bd1411adae8616ae4c189e406c67c49a2d0bc5e03468a001a292ae94c62781c68310b4178b997c46624ccf19f06c789550a71a33744f9412871862930c201a280038f06279c1b19f1273788e93c28cc7b4a00016ae3c189e77260d8cf893d145ec3822dd14000334d31bba2b092b4467a28000333f834b4511d240a354c8e4d14000b8975720024050b54e82d340e6334269b470843482384c897b4380320046,
0x19ba5f4a831704480a7b2264044f4a0002f85f89014f282c834a80016a79129cdc062344699fe1964f9c685e705a5c9032264044f4a000c5f6d7430b571d685568d2c5e0034a2554ada5717a310d8198bdb8e0e0344698c53c13366ee972825cc18b82c5e0022946120044088b41d2e0004d89d33c691580d13c424e6f11d28d8bf1780055aab9c7cdc1a24f0f10369bc67c4a6950002d6ceda1d14ab5c7cdc1a44f0f138e06c67cd3094062e4c9f866,
0xa340013a0070118bc0f8243c47905a8b64aa314679e71a295b4317d0e1a2b4a2aa5602393a0001302751c06cd2fa574a00034068695ab014e8d51c06c127a566ec6126a54d9830c1eba280062f16c2e529846b6ae386b2b3c696733d9a10625c02f22d11e27ccf62f001a2b3de2f1082384c9a506c788f3e94b6ba185ada13c8350189fe196e342f382d304749028d532393178009272549e0fd200a774c00046396b4a06c4aa958698663fc5ec3826b,
0x559a742369e7262d05c8e0b38074f90dd55f9d44a19e13f9d40002d05c69b31db533ead04a22dd3c00129b8f03a0a05ce9d2de79d5a0360b46944219f1288cf4e800d3847490695d3a0024a1362731b94b0f21e6baf4e0002eae400482905a2d4bb17f08c1683625371e0745cb8d197a5f4d699cf68c44c89b345a6c000d11a67f34d0009284834a8e86884108b29cd320009b1398dca59508f2d2e00146a991c9a54000e21d0bc17a93ac5e0024a51a,
0x5a0b8d29a610998cb799f0b417849a33d3a00129b8fd3c0745ce7b3cf3701b13627869a3693f524390792eb8da0033aa55173a1b4f1e7d3a0928bd16a2678318e9fcea0001402d2e7a780025155744f4ed16c634668d11dd2a480b981d0507834e80016b9d68bd16a27a7c2369e172e441482d1acaced0d9c03a5c02f22d13e690421a2cea001c982d05da78d32aecc76d4cfab411e8b74f0004a6e3c0e828173a681482a34a67d5a22d127a7c002ab,
0x305a6c0000901460b3a8001053be76a714e929e8a67c30201c045b15662f6eb02a562210d2d140014533a8070116c5598bd17ce64f92b11082384c9a506da6d2f85a0d88b28a00016a2dc659e803ee582f86872b356728d63fe4d64991d2a7a55a08e9d3600236dba00e02295db15662f558e750000240552bb62acc5eab18da002bca74a215c74d8070119d68ad74a275debc25116ba76368467262d34f81d0487913a000cf78d06e9e83e432f4f800,
0xcc98d3656aad396b4700072198cd368e108264d23c412e32d57e00c801182aa50c80000ea68118fa04001a03434af4e8cc1bd8c0ea2b3a0608154d081276728324f1a234dcc85f4a05f5580a746a1c34e800d3a314681d404009ab31e7d3e1182aa50d3a000bee9f0bd5aab4e8a1a4aa74f80049e940380d1d15a7c00663b6ba046aa53d3a0005a8b7a289c443364993748148b43482984999e56427b319a14e800138a744e20001e83eceb62803808,
0x71f9000ee991967532000018e35ced1dc49e36b4700071fa5f200002e27572049ed03a38660dec60aa446aaf1aef0c4db99bee17d18c9e00095dc903308c5fd2a05618a33ced0d149fa38001a13ab4ac3383b93c080133921998c0ba0550bee6469a4f93c000ea5b593d2780069dd03900660dec60aa446aaf19ef0c4db990be19118e400003406a8d6c682344b8984a61182a85f457a0400681acd900628cf78625c4de8e47017928620c8000031064,
0x16a7892a8cf1a2ac1f40a614e8a64f0006cee4453ab056429868a273c4e3a5716f0ada7c000333c4790f3b9203e6781889334289f4205a18ce364f0002eae40018090153aee7e934e927841086ba40a4b8bc31ae755b285f1a694d3a00093c0a4169762fe11b2069d18e7534701d0b25f64f0004a8e3c0e8cc3a9a740005a0d9a3b4ce9dc819000038f03a7533d8cb55e374ee69d001a3b200cc71e074ea640001a5d27a5318ba64000d5d35a5c0068e,
0xacd419278d14a011b4597d0e1a28f38dec6126154d69ad95beb831a1f71ce4f000d15a51552b011da280011d241a5750800d3f278230cc1bc7515981fa06aa68459ca0c9424f00093da800f8243c9278001d4cf632d578dd3b9a800025371e07c699d43b832f4f80034068695e633a8318659dc1a6ab5e10334a6118f2031b6b8d51689333c27e4f000c9b5e68a27110a21a64dd21686924f510ae20781499e12689cb7e690b488b3fa71001a7c19c9e,
0x3c8e4c6f2b3b39a28001d4d4032e4a1dc1baf164c13ab46000eabbf93ce44688d31aa771e19dad1432c66bc6b474ac421a506c95b4317303e25c4d8313cf8c118a5f0cc5ef2dc9e0007500fd03a4f6dd28506a55422de50d23b77f4a8e31d327098b2ad1400350d0d93c954688d31aa771e1a56d0c76819e9418a7500fe8b2fa1c3451e7c6097c3623813668295ab014f2780038f03e75066ab178d26a9589792a4ff4a00093c314678d03a807c12503,
0xd45a90688d31aa7734317303e750ed02a34a21066ab193c00128d13a2b45a8cd1a23b1bf4a8e41c71def9c9dd0c5f80fe69212a5f52000d47a88688d33b832cea01e3b5a88000c71ae750ee01e1b476b51800d400740f0243c98c31d6a2000753505a3196474ee0ddd2af1471c9d9424eb500000520b750d0dd149574ba51a274568d516a33a280068ed15a7c233931acacc7059c03af10421d478431b4500018fa38ea506a07a38005a303a091c7846,
0x93c0a6e967c4e8000bd5b18da208428867873245d2b1178761b2df70be33c69a6993c00253e718daf0dcc85f0c825c4da318da0028a3649922cc5a4a710a21ae9029066691588a617824ccf2b213d784d08204e80013a00200e02275dcf4e327b49e904e20024f08210a21ae91a4786d974501e052751c899ec4834c49a272df9a42d25293c000ea8cf1a6955c8833d4294e8685f6c3a280fd03a0c791278ccd14000ea67b18cab74500093d44345391,
0xd4a00159dc894f9c45ebc3562e644252b34a25c4d88ed48e546b6a523ba54718e91d4ca97a9436540024d6a592a3173c49326ba9400100222b8590143d4a0002f864463a90005149922cc5a0ba94e214435d2348ac45e6a2ae20781499e12689cb7e69cb616911574aef5e133514001279b38a756429913e8a03e08af0ea20019a72d97bd1400019ea13ec7fa4d5e103e678498cf45229e4c8fc2231158f31f22d27800181006024054ebb6373ed5a74,
0x4e82684e09e348ac45e0933440cd950c61a2aa85a27608c1550c5140007acfb0b365400159ca717a2f9cc0b55622384cb990be1912e0564589d0002714e8008038089d773ed8daba28f19955c8104216648baba4ac45e02a3ba9c4002beb900a85e9a5576212e400065420842886ba469158bc39922e85e1d818c33ceeea523ba54718e91d4bc9969436540024d6a6287a944999e9264d752800453a9453ae8d4a0018cb1f201a98000fc222c7e22947,
0xd55aa80039accc16519eab0002cc5a2b21128902c85a4cdaa80009c14aab10cd17a2745b548005662f6eb01e054ac4d299f123aa0001756b80a416e7c2ec5fc230a534824cd119c03b664be859d44000ced14b90ac45e0bd5662704f1a4345aa3511eb1a2e6e8a0001662d1596a2113a8800033d43269956a71a233f5401fbcc2cef0ea80006733d89392a4450f0469322d12f6a80007c8ff0b3d4e00047099338d750bd03d43436835c80005c4bab5c,
0x28f2207d90e2a4d7ee681fb6aa4b5780012a2a0ce527bd17a0001716b9ab0d11a4066254546ad5602d05ca7608c1550c6ae0002f05eaa965431b5680012e26ed8a1bd481182adb5acc85c4a59d7302cc5a0baad2abeb656d565734102633ea33f5600001002ac56ab00001c04d8ad54002d8d14a21a8b546a9349aa8488a2b32671aed03d434368351400068958d0f0ce078148bcae2671ae89314e5bd0f046d562cc5a2b211289f34a19cf75d2bbd78,
0x677571756ba26cd209533807ecb5b7bd17a0006b0d5c2704f1a412a6881999ca07ac4b8ea1a1a07e836b2178860232b01682e53b6ae001786f30b3d6400358ab01682e53b0460aa86358800178ca8630d15542d13b0554b3ac40008e133720b899c42f40e93855a0d4a90dd0d130482708b9b79ac0006aed43437579a23480cc4a8a833940e836ad5602d05ca1808c9db5700012e26d0d846d5e2e85ecc9118ab45b2b0d5e00157c98b422daf41a5,
0x6bc169b188c35fac40002905b75b576afd43437581a412a688ce503a0d667570001382950cd13a2d45e8d519d60000bfb5cb76294d11a41356642b05a435abc006aed4326286eaf3446904a99ca0741acceae000281578b6d5f7235801db9ad6daf846d5e00357eb003ad6ee68466bfabc0019c12a6949d49418a33cf9eb00005d8bf846d5c688d2095338076cc97d0b3ab8000a02ed3210daaf6b7686d881d1362d9cc0b3b60aad5962bd2e1c136eae,
0x6b9a88b899d8dbabc198a514c2684f1a47862f958893178761af0d318dacc2b05e4e17dc332348da0010c2640cdacc0021785217b5700000400ec55e8001452f4510d5c5d5aeeb3d6a6904a99c03c288d151400028052eb023b0f66f0e4b3a22622eb5001ad3599a414468b5980013628359eb30000781519c34a2575a000badac4510a3b4269417036358d780e9af11932459ab45569b74beb3001ac40e824368228d66b10005bcce5b012a69417036,
0x178f0a4b1419c250e4c0ba1bf324462b0d6e000ce217a0741b5b0002e2d73511a4786254540be33940d54d0ba1541acca1808c19b598cf1a69a7510003b0764100bc2faac0380df4e1acc000971373a50dea408c156dad6642e238498947882f2b4bc2ad80cd56d6d358080ec8cf1a098f5100078d1b750c9aa1ba8814d10cf9aa4d21a2123664ce503a0d1b40019db90ac45e0bd3b077159bc4138278631dd06c68867ea6286ba0a9ea51126bf51000,
0x57a2f0ed0d74601c0fd2701bf6c00019dd442684e09e348f0c4a8be33940cd1033d6fa868681fa0c8602368b2fa1c35c8d34da9c0362a392632c665e1546000989325d0a5d518fc546000ec6b31789964b0cb26324f5c8002e2d705335ed6e33c69eb84301582f270bee8d35b80008c19934eb8000763598bc4301582f2b01be8d032270d6e00023066d67acc006a2d4372286eb7348f0c4a8be344f164c2a92872585e1d818da880009bd6c254d2bc4,
0x13a691e18be3451b44a99c03f40edba18a0d4348ed0aa17a54718e99384c57946d000ac5e36433b033c698c68da6700fd032e76dd0c5060b14348ece526b2734a8e38da0004709343d6df5c01f2f65e4380594671b40046d5460a416d10bada8ad86a1a1b1f8d2095345ad8512a3000283583c5930abc9d1478fd1f8001da3b82f35100019e35e4a47ea2b44e3f0002ec5ff57846b602405019c3446900e97d0b3666d800055ed6c0e99cb602550e06c,
0x4a629c68ab0a28000690d41ac7ff4201c343270005d48da5d8231e717294e3f000036070d346d001a6f556abbd09c6645b1b57451519816bb1b68847e93869051095338078d12a300026c5049cb602975811d43344e8b43da2fa54718e488a2324ea1eb6e07484e6952f270002af78bad01b6b1d44288518d757a2f0d635e03a5bd5a05a4d76c0000bebac078ee6b414bac08e9d619737a4e000d51aa4d23c31442f9588bc3440a8eec7e0006744c89b,
0x105abdf40a6d5089d5885a18c34527e8400033c699e403e94c2319e12689c2d24f18cab4b801ccf6687578003fcfa0530cd1c089d1485a14e93d580dad50001c94c88da210f38b61727900f99e12694c231700b417919e8400021aea46d3c4e48f38b6172358f201f4a611b1a09713e5c02f62745b450001712eae405ac7e104214431a43440ccf149cb6034469ab1a2927000253d701542f97603893c631a1440ab446db00007f9f44cf0be29870229,
0x2e05cd148fc00277e859db5e64e510ae31f94e9a41086880f0297222e68a08233c24cb7a270ac16b3fa2253a002ea46d3cf45000086ba91b5c91e716c2e52ab91053a84f201d4a6118b805a0bd89d4e884a283821489b45a27d570a353a000ff3ea1463751ae3413f450001a346627e4a9362784fd4ea9d0005d5c80290562d63f08510c68a3f000939450d2084345a100d5d4048208d099e06624dc88b913c5bd13ab00ac345c749c000789c9684,
0x9a169568c64c9af0000b817234f588190440cd580da564224533a144f84b5d800ba91fb5d0b316e9875d0003c54505b0d63c807f1a67bd740004e47ed082d45b5141669875c800d502684e09e34933f001a2d6e0665719ccf60cc49bca16b67444aad450135d965dd6e000c76b1d6ef30598b74c3adc0008914c6b9e501b44e1342d3b24c832f5b80017034cf16b10011b63f49cd0933f0061179a2d1bf0464bdaa000097136b0f4200016a2d8f349c,
0x50ac8533ca16b9ede4ec0000aac448a6d79afc0009c14af285a8b7d78224459ae0500b75d8b93c7af800222a2745a8bd19a34472228e71d0a6b5e000556ac845d1744545a89ebb00175236c7e31daf68a0b416cf313b0463c8074ce09212860c2d05e467ae80019dd6fae4d24cfd742684f1a2d77af75e0190486733d893067af85a8b658dadc002ad55c22723e5d44f849d0ebe00063b5e6bc0002cc5ba61d7a000f13cc112298678d43c807d13e7b,
0x169b1800631d7fb1362000122290ce3cc049b14001a203c0a4f1cd105029f23b7e08cac05a25ed880005c0b91a7afc4d09e345b040f0a679a0a33dac616af27618001382975e08911757ab0d62d83af75fd1779945812261a269d8230b545b8d41402d3c7b08000b8172b1f60800d7c69267ec0d7bb084d1a20527945aec1d800035f8cfd82688510a4796f327092029d25f6100003c0a4ce1e37960a0498a735db04000b817234f5f89a13c6880f3cd,
0x1506736088aa4f6f295220d840004b89bd85b20f11e7799b100d89634a2a062aaad840000c8243386944aec8000eb86d2b01518ac231a5036ec363800588f240f896339b10006c4d84238ce6c616b2700d9e134a2a1550c5d8400162663114885135eed8c000688da3c2ebad0e00d8800156ab01512700d9a5d840035bd10ae3aeb606c234933f61ebdd8a6880f02933824de58a73bfb128ad74a279eebbd78d8c2d45b2c6d6e000f1aad0519752dbcd,
0x5bb304d9abd98000f3c9cd91b340001b05a694d58a8145b1c69ecb08d3909693b929290728e6535b30003706e81376580012a258d2bcc033b240019dd842684e1a499e254ce1a204463b58ebd798229142200b5b08006c2d7bb24d24cf12a2a0ce503a4fb2a8352aa156f05a50b4c2aa46eec200088115846114ac93b0b4d940004b89bd082d45b261ac5586af22608db27641e279825862abfd92000f09e603831467dee4c7b24000b8173b08d2095,
0xa282d0f1bcc04e0c0c699d4ec11b5c89d35c1604a22bd6e0014ecc807a0fb5bec2a21b33606c3d7bb10d209533807b629a253a000506bb16db13620001702e75dccfd87b0c0009c14baef5e089d760035a6ccd7bb24ce01da07b34d20a83442895fd0bd9542a836cc0002827b067074f245a8b6d9a06c169a579626c541e5554314516cb08d3909693b9292908ec8722e3954d6cd0002e05cec933807693ecc3482a36088ab794a9106cc000281e4ecd,
0x13db085a27608c1611a04d4b232d1588db3a298d701b4c4375d9eb9000ac9e681b1128a026bb3c7f800f14df23c4f65719c11b257610001702e75c827a21aef6009a13db04533cd038f285abc93460784699cd720035f8d3a2f37e8b11e27144d720f722052976ec0338078d18a4d8222e4bc421f5b00006c016af2849894455b0445ec0000c79e488f1debe76000033b9504d09e564f340d8895603446d1e24512b9d0e12d72002ea46d8fcf2e4e6bd,
0x12025aceec5000acade08a12c67293a20a55b24000b9d822284b2b01a23691422074215b62800d88795e5ebd16bb24ce1e3a4e09c1818d33a26c4eecaa541613b0b4b79b10000b8173b24ce527d9a28362027059ad0d28a879aaa8d5bc913628862ecb08d3909693b9292908f29a1cdb100019dd89b1762000d996f36088aa54883668001182a1156cc00025c4dec6d8a0005ac9c036784629a5150aab62000d6fae4f2ebd16a78c1383031a6772a09a,
0xa21afb619e57962d4f181d05199c458a7455ac400089116abb39eb90006772a09a13d33f001a20439ef589e5b3b99c0d889450135d9eb10002e469eb1d820640d0893c2ac05a8da450134c25ee4d1ac4005d48db1fb543cb939af68a0b43c6f300ea7608c28cce18f12860f1a85a467aa00019dd51aa00029d00e024ba83d07d3b677eb9d89b1688027d7db33669e516a78d4e8001702e764ecd0006772a09a13db14f2ebd16bb245a1e30609daf76ca,
0x450134f14aec246102d266d8800358ea8d89443671e5d7a2d4f181d339b14486b10002e05ceced99b3767000141b164e01b0506ac4dec6564258ce01e146aa862ecb08d3909693b2992525229a1cbb380008c15088e89d16a2f4668d11c23f11f63000588f240e896339b140019dd86795e589913733f001a2b420844819cd880005c0b9d87b3366ec30000e84b89bd862d64e01b3c2345c084d4be9a823562ac3579136c3000b104b19cd8db0c006b1,
0x9dfac7606c2d8744013ebed99b34f28b53c6a740019dca827b669e5d7a2d7648b43c60c13b5eed942404b59dd8600361027a21b38f28b53c7b080019dd86795e5ebd16a26c4e9e3061b245a276bddb2848096b3bb08006b7d8409e886bed807945a9e3d800005c0b9d802684f6c114cf340e3ca16af24d181e11a6736000033b9504d09ed887975e8b53c60c0d18213382373381bb3a2251404dd842d1d9e00819b08000b8173b0444ab079a06c688da,
0xd28314ea503acdb0345870a0daf84b89b4701b12f8de55289aaf561ac95a6b2d6cadf1ceb86940004708eea12e607e3b9d4d3e3174f800a1ba50629d403f40e836be12e26db888492c4c51355eac3592b2c73d80000d0d2b92c4c58d47325cbac7debe0005c5c85f70becf9298c51a07528a5031bc93d54d08a0dac4000d11a63574bd1419837b181d478b38e81d6655342096143ad34199f56c22b1ceb7a99ae03a59f000c9aa740400a2ea0f41f4ed
]
private def chunks_g0_6 : List Nat := [
0xa750e97b4636de108478837dc9846c8094689d15a354668b5a30014506fbc410868ed1ea34a38deba576b46000f2663b469442fd76ae9a72d18002ea5d9c802908d901298c7d1d4228691c240aa46f514be71eb4700077fa5f51b8fd3a077201d4196771e26a01ba210d12af6ea27f200003abac74a255723a8686e9f18c32c661dc3cef10425f31a8f164c3c292c4b23d141d62000ea24fa0741b4f8001a234c6ae973b8e4de1d1408d8c34fd0d,
0xd434374f8c6196771e20841a9261e14961eb1c0a0e8e0005d9c868e08c5c4ea86667c94c638d0a2837b4fd08552cf8000080145d750000d63442b8e8eb46955c8829d434374f8c7196331e20847847900e8c6d4168c005a3d3a36f186bed47a734b81e054694ea084c4968c006be08ce4c6a8df789a70420cc3a8f080f6be0005cd2e01d2de750666240ac210d282ad2e9475f000a28356f9e9cd467900eea0d3a00128d13a2b45a8cd1a2384763be9c,
0x67c0014ebbf9df3b75033e00e024baa9d001a16d1b3e104214431a478668ad864003c0a4151d47226786989344e5bc2b2511ba32ceeb3e00075469b91067a8686e9fc48e4b57e400005d5c80291ae374b89d51a76c2d8000ba91b59f33e001a4349da300168d9f68ea219012ab91d420a686e9f18e331c925308c630f201f0b45c19f000d3a36f18640d7da8f4e69703c0a8d29d410989320000052f0b4b884d38f106fe4008ce4f200003aba512ab91,
0x13dabc5a2764b21564f0005553904692d27c53d4cb4792a3a08b345d5e00350c9e1692692ccd94ec4b82c4d593c000b8976d71a74000b8173a432001e33c24cb7a2745229d580d1cb61582d266d28003200190352b8cf1a112627913ab01a396f093a1c80000ff640c80000148333fc34cfb6900002f0602b1d1c0005f8d33ecac45e64000129eea46d67d68f5ea614ec7f85e0c03feacc65ab11ac9642c2ac852266d80001702e4ffda30002f85fab3,
0x6ba07816e97d28000d168ed29a5000089116acb5f00014baa7580bb23886689d169b345c44aabd620004d09c13c6915968e11268b4a6af001a16d808210a218d268e345a535eba1ae20781499e12689cb7e5b0ac16911574aef5e13349e001278bacd114ee86f081f33c24cb7a27cb6169d8ba10000640d4f695c5bccf1a1d4024d13e7bcb6159d0eaf5602f4fa0c67420005b0d63e8ab4636af0000ccfb1febc22f85fab119e31a4f171d3a0735c1a1,
0x3eda5000097136d750d84695c6940c81b2ec7ff508be1a7436d0eb612c5dcfb0bc35807d351700b5a5000095150672de218a4f4aa57000b61a535eba1a212b8d26af122289aece1d6d434903a100068a87867d7ba380f029055a80ce35d54624c5396f43c1193b0b41742ef5f227cb61690001a763abc0009cd632b80019d1342704f1a4d1c689d0ebe1689d82321e126672575e143007cb88557420005c0b9d5faf8ced10d626934a0a45562445119c,
0x23942a85aa917d364453e8d86001552b0178318fb6c2000d7670920a1bad84709512c6940cc97226fa85e496d800005c0b9d294435a6c03482545419ca4f6f0d1599a55a50000a0d5e6940c81bd347fc5f0bfb42c0daf1ac5560744dd15a2686c232652e017b60000114258ce2a903b40e85b5b08d428bb6b613741b5891c23b10497e951d4c0d818009292609d6b100025657046338075adeaf0006774a1a412a2a0ce5bca4f4aacc9a25602f068822,
0x1342704f0b43489d82309533868a81a1e6be070530224301542c171a0d435f40bfd42ed3610001702e757d10d6a6904a8a8338ac85201e345b00000a5d6ad735a80033a2684e09e348254ce1a2d8408b57800d29af761eb4d5e6904a8a833949cd10a2b32d7416d2a6be1193b0b4b79a50000a0d89abcd28190367fc5f2af19ec0d5589bd81abc000b416cab95788a17aab6070a3d88000ceec013226c4e9a412a672819a2045b085a27608c8628350d,
0xd800000089c14baef200891162d05b16cd7e9868ba761ad4582351345a1612c8c6196eba680bf56228a6882d35e0671a81d3f1ad40019d1342704f4cfd1c2fb4a04d451af85a23408c9db4a0007640640d9f66fc11867a68d280005c0b9d7d27a886bb99e2f869ebf135a38d122809a0a9d949e00027052ebcc80000ce89a138693471a2d219024f000d41279d0e94d81af761510d6a6904a8a8338078d10a4144d75590b44ec11816b5f742000ceeaf,
0x5602f2d0d2ad8411a6a4e403734c2692d27710622101204d1361800449b2c26eb123938e20c432743fc80343d84003666c9d6a0004b89bb60696680190362f0c71ff17d6874a2b211489a6a046d280004662b08c9a9d605a442258c19ac03fa5000095150671595bc11549d10d2ab60002addb093daf74a510d6a692678bed8022eaf561ac49d82337e0360b6688a2468135d9c9e001b00488a233888268ce1a064828350dd80000d12280520a826bb3,
0xd5e0005c0b9d5fad6886bbd86002adec3d7bb145069433bb12886b4d8e6940c81b3fe2fad0a61ac5586af223a2745a8beb12398be23c871d5a50000951516c05119c5656f00e88a55549d580bc17aeba955a117e31b610469a806c0e02d401b1c001a499fb304a8be33940f652a9a1741a856c500025f4a6c4d280005c0b9d6a2834a19dd69b0cd2819037a5d5588ab462fb5891cc5f11d4c8ead860004a8a8b60288ce2b2b7807445527d8e2f85f8d3,
0x14b952886bbc8022f5f9ae0360a2d96bb00129eea46d67d33c4da621807fd59aac1adabc000b8173a535f6afa21aee678d3d7f4544d68ea2668810a2809a0a93305a309a500019dca82684f4cf17cacb470a63448a01084d99c2d4d701b0389a0c25eed5e002ea46d67d68f4a00093da5361ebdd5f443621a4d98254ce6b51689d82301e344df8514d105b278000a0d77900448b655db100019dd5e2684e09e1686913b04612a670d16ca0448d0c705a,
0xd814436109bb606af5784603a0a0ce096b3aeb360000d8cacade08a12c6700e81e55549cd5d2a146ac05e0bd1a2abed08c8d8411a6a4e403734c2692d27653220c4468840b6100033a26ed86af08db005f0bf1a7685d601c3ebb00003b0036071c084d4d82f05e8d14c42ed6c0b53ebb0000225c56229596af00156f4a3ab9a3af757ebb99e2f85fec3d886776055eac358845a7608cdfb4a000455b036000013d6b333821d880000d81c401b0c0009c,
0x99c2885ae8e3f1b140009314c8821205ed80000ce89a13c8a34704d5602f4689f6032ecb4a000c8b902885950013da53dd40cecf9310bcd1d98aca82c33a2384ce59a0727a6f91ea1a8b28349e000695c08a2b2a000cee4b11c25d1c22c4621624f0007420f41f4ed9df2780400ad29b035ecd17562d6caebb99e2f85feccd6a2d13b046d86df9d0800d88240500a133933e81d95d9542a83595000ab9578a317aab7620001702e75aebbd81b00000a0,
0x5642991404d3126b80e18d3460842c184d280035e6bf12634cce025d806376480033a2684f228565a38268a65613385a8bd35c06c0e1a30429a0c25eed8e002c54a767d1b5310bc181a3930662d8d37c8f50d934528d302c33b96410d033f432d2c506d8c0036282c34ce041289914428cc26120b48bb6300033a2384b899cb209516231bddb140049ed7daed1569404e0b2886c517c34f5f89ad1c8a026bb2d28002064df1742ec8f49a29463760229,
0x12c8874a000d28eae68ebd16b27b636bbd8e2d13b046d926741382ca21afed949e0002684f68e468988268be17eecf6181935c298d7ec9001af9156c704e0b0510a73f2ac05eec700129d9f6c64c430347099566359566c600127b5dec9168978236cd33a09c16510d7e7e46b49e0002684f68e46898a680be17fb0cd70a646e24d1585ad9a0035f22a14429d5968e14c8a026ab017a6b80dbb2d920005c0b9d29b1b5debe455b1c1382ca21b244d09e,
0xd29afdd5cd1d7a2d75deccd6a2d13b046d8c8d04d19d04e0b0514d01789805f1f9d2800026ec617cecc0c81b35c298d7ec600098a0608a1969621205ad8c0005c0b9d7dad6caebf001a51d5cd1d7a2d762090140284ce503d9541a8691ea1542e6f8be553a50000b8173ad45069404e0b35a1a512a2a0ce527b796c15908a13628a952b017a3466984dd9611a6a4e425a4ee20c9423d1114d101d28000ce89b3576c0181a5d5e06c235ee7593504659d,
0xc974ac4b88eb612792f8cb1bc7fc6fc290bc9674a0002e45dc33620b600002d06c4592780064d74201c0497507a0fa76cef93da52d86bfd7aeaf5deccd6a2d13b046d8c8d05259d1206701298d0b1b29d0800b60eae68ebd16bb10480a01426701298dd6a2d13b058d956c00003a1702e75a8a0d8426ed81ab04e0c0c6eaf08c163628be17e34ed09f5b6000131ec955fb1c5eec509a9b36280016a314641f5d9200156aaf17bb1c0019da21b0b61000,
0xa21b084d68e34477415694000ab069d17a2d44d0c89314c6bdaf0a7d5db080019d134278d7b5fc86118448a63b033c69a27d705c93486cd7e0004e6a933b4435d80017e300ee6b500020842886348f0f470be17e689e301a038ac4ee82a3b033c698c6d3ba948e11dd43344539c714d1175280098f3da53e71ba819e369dc787a8b47694d6b4af25897b905d82321bd280000f02a34a244cfeb500001c04975d5e000ee3c3d442f06068e108accd282a,
0x2872589030890e456508003b031469e9d03f784663a50e09b60500014102b5a6a217cf140c81b55f2b867bc4178f09819ac03a670476b1c5fa5471ca12752758180012a2a0ce35f03a119adcae0006744da1b6ba11a570190365d9af8a87897205e3c2815028001a578a2a25735f038358eccae00006cbb1776be23350dc8a1bad84b1ac92c50c0f9709302e82d40a814000568ae3b9aec004ef9e3a94006a0d5fa535abc603407352ebb7862f8d26bf,
0x6744d5ac0452745e2b094237e4e800036070ef4ae0006bdaf846112258531ae03e89f45973d42168364962625061dc8f1eb284001d83ba06c678d335ed7c2308914dae0b92274d21b24e8001382805299d6b8866886b023847689ea1a2d45f4ac4511638d0f0466b60764e96f0ac4254bc0a000c0cd23c312a2a05f19c78a0640dd0355342daf846a146bc456b6a0c288d16b44410285e0cb56037e5081f2e7a864c14392cc0c001759ed7de7192c,
0x137284ded10a2d44d3e8fd1fcba58f106a340033197806078cf238f1734684bc951fa9f6d28612fe0d28d000a3418435a114ae1a68d0004270d8348fe5c8e4e39153a34000071259322d05b0b93dd46400517a3346a5080013995106d10a2745a8bd1aa33274002ad5602da050001182a1b33a10013ae763589dd3bd818000720e81daa300356e75a9d7433cb52cedd41abf5aebbd29a1581c0a7862f8d24ae12a2a0ce49d03c688521af032068ef29d,
0xd2827d578dd55b9753706b42617a8d000b909502a8582f5442b8a2dcffa500068512627e1a495200ba5758f5d0a003429c338a26e509bda2145a89c3526eba47b8f8509a14006632f0e34180cb3c6791c78b9d0a1ad370dd9303d47b2845d23e3428002fe84e1b0691ea508bb2eb64454f42800a3424c4faad55f2546e8d2c5e9f2498cb4dc1ad0985ea340007e9005e6cc88162f00146ae42547251c42c37b8745468d0000b417919dc80009f28d1c5,
0x842d75b51a42821b4a51a00021109086a35468000610d65c52a252a215c73fa110d25d8072573c63575b000a350e35b17fd29aff6127ca0db14b8d0342025d5702ac85a50000550ca5d9c780ed8a0008090320aa097b2972183ed3e86551db08000f41f0a097b0f6d7e0003086b2f484129571af15d2bbeb6001ac35a27ca0da504fd0355aabc6ee5d8309b835858427a500010120abcf5a0001e83e179eb000040481905627a1400084a35a1683503,
0xd895dc928020e1a49c36113cacadda9f285b3800694d8d8bc5a8b6938038f2ecd0ae17238af34ae5f4328384a431468ab014f24c499c5d9a0013e5705e6c8a38ec20dd5b107c3921d5a6b331b71a31766800c5e15c2e254c5e0013e5705e6c7a38ec20dd5b07e90041f8beb4ae4acc23723aadc5e000811065e6bcc006c60ae170b980e4a9273630002de9f2b3570d855b2b4a0f0dce4a38934d8c002b6d6fd84003582841ec3dd7b6940005d5c8041,
0x8e3b382ba5416d270072570cc8412908eb4a314a82eb20b24e8d0004f84189a2eb71b268a80cdc8509b670001f1afc312eb9343d90825211c25c4cd78aefac2ba5712f6aa6498d4916540999bcd8c000628cd4dcabc6a6b0001ac35a6c6c5e2d93e49c01c15d2b8654a45f46294c6358bc00084d9a208434379922d109365d9db3c2e506a061593ea5227191d5836113db340020e4f95c179c71d841aeb6179acd5a7678001ec3ddb2eb05d30e942862,
0xa1b46b66e2f07e1005a8b6938495910eb1de491c905c0dccdb6749a190c68812e91082150ad1a0003dc83290d9c00317ece248790f38b41738731780063c3b8909e36442e76700042d693636633867144d81e37bb18001702f01a76338f2420c24a89737bb1800175720104210b5c5e5db5b17f0ca5c40f02ad8c84c4221142825e4a921b4bb34000694a8e3c1385e2f1b180000e24a78cf20b9248c8b17800a340fc206cd870850432150dce4b17ec6,
0xb9b405b49c01c95cb997d23ea1072c710caa008390c5eca547d51a0002084343723cd97688009afb3c422158701b87311f3049f1c911e9a040482c71874a083113471a5ec659e504e2e4bea570d3b3c00694d9fb3c000570b8953680004f9ad179a848e21b88f17830569010825387b3c00175720104210b5d6c5ff6688510c84b66800d9e2121c0e623e6088f282d9bb14b8a7d26fb340021386da53668580bc953678004f84049897850847b66800,
0x8743dcb7a7cd68bcd42b3726a640a96d2001b410709336fb499a11ac5ecd000437874cd19a0000a4151c90224ae2e4b81e301db48000f72209f083334668002eaecd72495c5b6bf2358bf5f8000a61510b6cd001b43668844288561c0534ae2e4f180e2e1b48316bf8e29f09a6bf000841290971323596ced20005d5c804116bb3c42886d6c84b67800babb3c2985442db3c001764ae0385c9e3d9e0034a27c8e2bcf66800a3446b6683f081b4767857,
0xda60012c43419640481905693b4c0018108210a8d08210a219b24c9d1dafc532126ca24c3086b2f543d0726e00ac0d336019ae33c5a2b213c99d08858da400253b3e4c4e645e68e108851300612f409c16210b4b4680051a668cd000087111afcba83f080853678000821090a6bf001b3c1f840d7e208428864288499a0b516d270f2ed2235464539b914c24d0705cc02cd000437da495c2a43a1ef1c579a7c0ac94868a1156027b690000a21482d06b,
0x10df6894a935b58001fd7cc29868aac56427b6a8006cbb508d6d54cf26b008a637229eecc991d81a6234d5295b500005a0d61b1072686ce24c5397936f7643001e0425ef6a80086fb464d0f7220c798faf32189f02b27dda800253b3e4c4e645e0c0d1c2110a2150dc9803121011c2644bed32e522c5a9ef068722d28309160001382cb4bb4c006d32352564d1108f122c75c8b00001c04c389afb4c2bb969b97041397b23e4f63c48b934415778f9,
0xdae0021bed74ce9b82b8bfdb03953e6b45e7235798009343dc8827c63cbcf6c0000a41721d0f72209f35a2f368bb5c005d594ecfb66a6e1809bf470b6172accf88d61967b9561e9132fb4106d60005d420842da82144368e42418435971ae29b85f266af15dc678d3ae88442a17601c0b8fced400175653b3ed9a5d80726f16c2e4f76d4001b481f84091620842886993a385a0ba176851092b16cbb505aed5dac46a4d14a9bf11867aac13c3b24cc8b,
0x426fed512440b01792a2a2000318648ca4983752406555f2604b8a02ec03892c9467c428f212463c3b5512a20017069b334917b501f840dac20842886d1c851092f316a2db6a8510a41710706b1266dde90ba176ac4b781e042089380d1654bcc0026e17e33d332b10ac1876a96f04a099d8ed5000bcc8d6d74ce15f008a641c6e453ed81682e4f712163d871798009337642a0601dd25446a11db00002d06b41c24cb79b703c084111b211b254909f7,
0x1f126a468004897d0628c7c5d454f0d13a21ad8006d04895b6b6334108855fe86e72432c921e563c3b86fb226680024586e41ecd109569acc1acb7b34000e489231e8e23b8909e364437e468f41f0ba64580042cffb6300e24a791c79240d2c79910d66363f483a9b668000bab900821095108510cff06beb6424a88002a218e35d2224ca0d40f2ee5c4941adc91243c0495912a2001ad951084428ff465a44a0db1681a10cba9284b8dd55ea8800212,
0x71f40c0765c3c1b50000cc19d890421e57ff269fe8df3cc03892b8f0d31c8798f71f0a6b6a0002eae40208cc1bc91283503cd477d4508210b324612b151400154ab39318c36a0d71b29282b05a3c0495900f52144514528a000abf6288d2e291469a11732161c7827da80015103f080cd04108510cff10a212d8dad867a450accd0006d09169136b8c919aac763000669ad82b85ca0ce4a819248e32372e3221dc4954f8f8934320f0334000932468d8,
0x25d5c80415443306f244a0d40cefed410cff06bec548a34d51000552ace4c6cd2ec03892ed41ae366390f6919b50002af71fb142c08d423b500028a6685d41f840c94a28000410859299a000a1acd14503f081b504108599389061244a0d40f352b1514003186d4d6c15c2e506daf40f356d5108ff72e1e001c494ba124634c833b9018bdb50000c5191a32b8e06dae00158bfb92d8902b0d93c003892974248c687f10153db54006d448815e8325d,
0x1b683a8302ca067d151000514a899a17507e1032528a0014355103f0811c63908510cff312244a0d40d091df0ac91469aa2001757186cd91615e83503cd52376a8847fb971c980e24a5d0924726419dc7a45e8e4001c780e242c75c9c6ecb83d240c8d000910660cec48210f2c9a7fa37dc99258e43dd4daa720d22c00471104214432147f884b636b619e9142b47100175766b9224895e38c8bd6d41a81e5c91b1c40031e916210909e37fa37e45800,
0x1bc7bc1a5a53900c2390004dec88348ee230a7e390002ea104212a215a2b9262a20014355148b10a21a393fcd1c2f85fbff424150309712ecac4070db49033c171f954400338ecd2ec931fe00e179a384224a0c25c417210b4b22c004d78e220842886428ff3470bf424ffc290540c25c4bb00ec02299241b905c29eecdb28e4002eaca7ce3b352626f1bf972819f1a0c91865c710014368d6d2104214432146c93245d0bbc48849b28611265e958d0f,
0xea1d8dd4710010cd5143a9342ec5f8c04dc149312f30003dc7c28454400367af39ae469452a207e10238e76cfc93145000a1b46a53e718e4931fe0bc181757470848e2acd0aa4a1bc188f7a1013623a459bc0540d0b947100020842886428ff3470be17e84a4d2b149a1b8312481a631a469b71268382bc9320ba0e8d0009167d0150342e52340001e0445ca4580094f9c5263fc178301cce8e108acdffc9a42a9283706242026f69b951ac5c892472,
0xa0d40cf46c50007b4f901f1bb262da8f922d16487292d7a0015907c0fc206cee8644dad80007b0fe20114e810005d72e2744e80005c6bdcf8002ceca77319dc005cf8e39ded8e7c4e89d00008210b748148336c93274707d167a9d5732a19f9f0002b3cf82f4b8dd6066ac53a08437c9d000390af22d6ce87d0fcd90412b21682e5298462ec0b4b8855b6b98d278cb37a7af40e770001ec3fb64cb8001562b156634a8d00012e26d1c0684631c800074
]
private def chunks_g0_7 : List Nat := [
0xd59ab0000b416c2e55707d0fc9d82321ed7c001596be0fc2044f21d556ab852c4829c33df46ac0005d5ae07d55c2d95907c10286c2317605a5c42a85f42ed94498a5cee6cf5667700173e38a74d8b6c767ed4168ac83e0816ce9d00039b9921f05cab2da80036308210d74819cc9168ac83f3e813cab9558cfd9e00159ca767d326eb0330f8ac85b3e81acab955897d8c0035b0b416c2e52aaae7233243e07d105a8529c97a1a11b5e8e019693d598dd,
0xd8c024055cfbf5b15fbdb1417ab362800da82d15907c102d9f63000241ab35600010421a648b43606e9590811268a762800094135fa5ad0ce0cc23a0910878b25bea9c23811aab20f81f468a4008c89b560000720e81deaad577a274e9bc9b9f13a29d8e39dcd20780f48753a0000ee1e50ee77001a053a4c8b639dc3907343a9d000677d7cac83e07e102875aecc9b3a2eb50a1b92e11b560a8b9a07cdd0a5b6b2607c9169104394967700126b630fa,
0x40618504ed50014bb4b6db16e2e36e20a0f81f9ea809014b3ae7bf7cf5b6c0007b0feb476e000484fd2976d80f62d85cbd50120296707eb9e82c428864106c03088d409b6c006d81522a855cd101202936c200fa1fd0507cb9e82c432ce1b0f4f6d0009adb605c4d19c24836c000100205056d9000909fa08017334670920db0003628a9c9b28824cc90f61f1056d500135b11d2eda99f340ec59d3b1801ec500012024e969921ec3e20ada80033e681,
0xcf07a88ee46c8c0005c0b9484908000032413a5ae11d87a39184edd001b6b6e8a9c9b28824cc90f61f1056da00135b11d2eda99f340ec6012028905fadba2d05b0b99921f15707d4ec11a3d5b52f4475528fc8b3b74002b20f81f840d9d890898235b52f4475528fc911b74006da1539365104999367f6d0009ad88e976d4cf9a075f6c6013a84bd2b20fc206daa1bdb4002a6ed50861102504bdb3b6b6d8a91542af6e20a0f8f540480ab9e82c4289e,
0x59c2dad5ed89138b4f568c5935a2b367891200217a7b960538d509e4170c0541169112248b91160b224000f91f49ed3d8001919e95fd66ad1b60004d6a5da5b6c2427ab29a530000f61f1056de00002405120dbc829fa07c0fd2c0724a659c2dad8a43cf03711e0614812980007bdb82d6580e459d29ad8a437ee375e98a0dbc002cfe461522adea80301202a74cc8b57918004d6a8988e9769648551dea803012028904e9dba1f43fcc87e82dd675b1,
0x87f9e33d1ea23a3e9a5e2d0001ec404a62410f872448c5a002a6c6108812825ed9db62a455edc40c1f905461001184548ab9921ec41083dbc12714a5e736024055fa4161383339573233e308009ad4bb6a46194cfd0598b87371840007b100d9e5300001202890544a8f73efd6c57ef6c630cc910482c276752f016e308001662d1fa07b101186240e41f43f19bc61001b576d043089b676f64609412e530a91542adea80301202a74edcc528296887d,
0xd3a4010039d56eae0d36a5d549fa3d99db7ea77ea5c6788a00a42001522a5c8908a11edc461c5a1136cede4842a455edc40c1f905242001a59212d1db81f5032420018b4548ab9921ec3e6de0928183ea5e736024050b658d6af168009ad88e976d4c5b91a6487b0f8819fa07d170979cd8090142d89047abf59e33d1ea23b2ee480fcc5a000598b47e81ec3f88094c024052260fd7e9630bb7ee258501b0c8c00316bf41662e12f39b0124823d0e4,
0x4db004000c71aefa34f88694f184004894e8205590c318837f485d25669d0002290fa899570468c3a84bb02d2e21542fa216ca21a844a74e8e413a000a1b186308001823086dab15662164480055d25d3a4018c21542fdb5442d944309336b29dc801f8c200230a514ac3423080017729c432659ab394679517d1184000580d0885b28861265e0daca772007e0080018e35cee0da1be75a819daa0c0cdf40864a129d3a0004e950aa254f48554433805,
0xbe1913205644e1f512274000aca69033c6774b4b0000f820b19ab218230959e4600030c622b3c660013a4011036e0608c2566214435d2052d95588cac5a1b11387dbefa87115b80009913805ec5a0024d50dd3fa38ec1dc3ba33e4aea6222ba0a1e22000ac8618c4566214435d20520cdb2be88c2ab83ea270d89c034269b70000678d73b0957474610008a67087d24089a86c018c230a148686ca218664a7d3f004002ae92e53a30c61000956008bb,
0xd8a000675b13a807e93d9cb6f6f295250d2c00158ab31082646f25f55974600979cd396c2d22eb700000f022c97004006464e85d5b38818023046148972329c42886ba46e9b2ab1d1c328ee83605471edc68a03e5cc2f8684e12343627400089c3e8933608931106823b35672e952a63a49ab0bb70001590c31898cc42886ba50046fb91d1d004001dd0540d0e3cd2bc207c18cd556900400274b7100440e961823095988510d748148336caac465172,
0x6792f6a000562acc420de4bfb176a51511d27b6c029a217452d513d8a0036a833ba3758eaed80005c82b062459b54002acba20a4199beda80004caacba20a419e4bd8a001308cc1bcaced8aa9a11a7f4b0002eae6edc2b21aa37cee2aba2a762885134b435d5759403e0a31b5b800036f4b2b31bcac6dc0844bfb52b8ec5daa76869aac4b55daba5b80000781565b3798484722edaa0034501f0486f8e31bf12fb500005a93c238bc824559744df01e,
0xb6e1f50f27400173e38a71d029d138800b5797af21dc4aa2c6dc0004e93243e082b71a59596c55676c71a07d1b2382ce6bd1aaaacea82d03b8d93a00000694d2aa428e011a4bc983ba45a2cebd6f454b5e8002411c23d0e48e00006b2abd8a37cee0dd3b15c52d576ae9b14002611ba77065a593ad40e8350d2411ea70899d1c392386c5001a586dec519d6c4ea6d83aa34c6a9da5600cc422aa11c6fb4b00003a078ed0d83d9b60001d51a6354ed2b0,
0x6bfa88230cfa268650d07d4d2d6c364dc2ffa864d0363bc4ff6d800100d6b25833d4433f5c21e6be1f50feda3bc0d8ed8c62fe18b16eda00009818cccb6bb68006d8134ab069ea20520ccd56d8000ac7470d11b6ab0ec69005b6b36c0002ead7440e960480d8b79dd179a384d0a255945ceb8cba2db150fa1aa27440333b31bfaf75e8000b417935ec5000d6b450554d61742f21c0fb3788e94693326a2f118d7a000d7b5e4e807c18cd5569a58001ac,
0xd8a86b4b000567af75300017529f5ec610f81f84089e43aab052a1b6ca17c344296b40a7510d3c440036c46143a1f452ce124086c2321f6bfab8a78935d4718a7461001b6d58e8e3b87763082905b443549c48c2000ec46118db7c4de22b59a9b50971d7087f1697f0c51840049ad4c549742ea229a98000336bd8b4366222e3ae2fba34c4400350c9ac441f75314328f15311000354d6819836d7087f1697f0c5b7c0009955945f6d02905b4428b1af,
0x6c34cd7b5e4e807c18ab47689d0000dfd4c6bdaf27403e0c55a3b4d4c000120362dfa28eb8cb4d70736287d0b08735300013388b11000d4c0d8ee8bcd2da58001af4e80a3530000480d8b79d7197b150f846b6e0a31421cd2c000d535a0480d8b79dd3bc2f2da9733ae0c465e28439b1711000c453243e6968c22f45f5d6562e641483335f92d0e87d3580c66aa1b0d1184002b38c3184001756bae6f530bd17da58ee2b10482646f96f5643792fe69,
0xc41f5ad8316bfaf4699d81bf888901fa1af3734ae921fe39143a870009a5380701ae8c354e45d5c482438e71d0c5b5e8005c6bab536ae00053a43c8f22daa400036d4275ceee221969b74b05e2f0191348cf929a997514629d21f4b000210434872a1d4c0010e21f0e18a01897dd2c000698df9292648410d21cc8c7e296c44000bab5d1029d05d0bd17d758ee39b1beac86f2b0133004b7a5fd8b9a50d274001a5b11274178ac353274000760ee1dd,
0x4c255aca870000901b1deb6ba5b4b00013228b5e82905b443119af6bfa88236d86b81f4bfa1c6b61b36d0d355636cede223bb340384b294345a89c9426d3706ba65c44000906951c43a25913a65b2c8000dfc44480fd0d79b9a549b13f1c4ca7110004d29c0380d7461aa452eae24121c738e862db680002406da84eee283aed6f110cbdb0b8ca314e90fb6000136272b9a43946db0000d535a067a89438bc3b1b6869ebd00076c135b5d2c5fcd4856,
0x2f724f6f870dbe000ec1dd19e50da7347200445716e10002f0ec0c619f20a498ff200a354cb231e5b6c006a2db62f0ec0c619f24f1686cdc21190c21e0bc1f6484952012400017cdbe07c2f359dc2000a7ae85d444f70000905240806df00076e668310b41b10c27008da5b6d8000480cc1b1c43ba778168bc3aeac018ccd19637d36e96b6a5ec2c9780d1af40017d6b61c03ea1ed2c000d535a067a8b4b17f0ac189438bc3b034c6326450e000eda87,
0xac18b59a64adb5b2b4d66b6ad6c189d94d233f59800430d675c0cfd67acc001af38cd784ac902e2d703e9ac0627676f8cf1a0771580bc92000156eb818c8602b62d0c88d36f800d43b8248490001a60ec1dc1a7b6c000bc1beac34c000921b6c2321843c1783e9ac4da0c42a9d9d3031d550d092000156e9818da60006db3b82f158496dbe340ec831d2c9b465c933ac4c76d800db725b70edf19e35ceca6d063a5b6d8004d2ab43607d43c19a0e0cb,
0xc6a99701eda0010a36c01f040764628cf1a17def7263db0003599d90638d5368c71ae75b6c00018a33ceb6b30012c90e87d4361190fb5f05aa1f599d83b22f0189ac04d6d4b88363ae32f62a650d05e259000d7b384906b3d66000688d31abb6c4709a3b927ac8a6ad7a000a7ee0135264682afd66003116b30520b4d7b5fd44118e209b140871ad81d3502576c35c2fe294362af19f34f6d698d632ca5900050fb6c4dc90067a8b5e971388d703e97f,
0x50e26cb8b5cdb61f6dac90066d6df96b33b271018a870000e41d03bd55aaef44e9d376e138cc8b62a8f3bc613481e03d21d4e20003907343b184002a3d031853a4b21742f45f5d69921f0148336bc6bcd56da43a1f4d60313b2359592b01bdb14472175460004c89b7d1b6c6f261db40025907c0fc204545cd742874dd21b08c29557eda0520b75101db6a33c6b9700ba99659000db1b680f8202f47642a85f18a33c68263db4002daeb33b0764188df,
0x124159bf70b027b27036366d64eee8e1232c8000a8b9a6cc4f2afd66765438319200010f21f0fea8c00274086112cfed943ad743e87f240d790521b9c20cf510d33b2a1c189b5b9afdc49b590b09d000627c6a8f143800d02a1d3a21d6ba1f750971b6a86d3a0001029d1fbaa323ba84b7ab40b0d79fa0363ae8183e8cc9bc9d0001716b81f6daa067e417b599d8558d674708e5460005d0bd17c758ee0cb73097f50e8a50e0013a2874e800350e22,
0xd017a3110bf19c75b110003b32db59e220002e85e8bea659a2f40002e27790e21f55f2b81a05f13c76c5e1b396c0dc9f1750c3a225b0001c83958559f0009d001003b74f66752875112c8001750ce1269b97601c82aefbd9001549eca870013a433d48a97537305b1b5735b11d2e4e812024ed9dbca8c3f2870fed708eedd34f0f47264912cc27471dc60ecf84f1096049d0002066bd2c85d0bd17d758ee033356f546fcbd40796556eb33b2a1c18a87,
0x15cf575542fc4559ab41348568e80011e23ecb1a00e1d54000ec9db1a3a200068096c76566e8c4c6367110001a2355364b6000fd26b52e23c47f40688bd04f982a3a17e3ee6fe546208e8001d996c3146823a474002590060100291dd48d4012024d4ba6f534bb660070f65ae629db3b783e97141418431b5ebbe8182ae22ced9f8563d5d3759810d683b43446dce23b29bc9a0d98570ef4413e1c92ae590003ada0166eb31907674d8007e935a9711f,
0x40c119ec9d43ab9a8660ced66ab72ca03b6a12f1383175af64003d99640c713bd90005e90184a13d9c05f3f5964002f74b23b3acdec9aa13d96763bd90002ec5f8c0d372c8001d97b2758663ad09613cbc3d90002f8699de3fa0d0665ad472f64004b200a01c04a3ba91abc24049a974dea6976cc0f65ae629db3b783e97141418431b5ebbe0c103055475aaf3b67e158f54ec4b6474001fa52ec59a02f41b355f965f98bc3b19c067eab0008e8560ad,
0x178301f9cb211c6a81a200a300005fcb23fa8001a0d7354abc4f51800036d20cbd0a037e704b20013ae76cb23a99a8660cebda901d684b2f59a5200009e52c82fcf0a301873484b31b2c800067bd177e8c4dfca8abdfa84a9922ecece51a300005f9d93bc33d5789eca86a91b0503160d28c0007b203b1397a4061284f3f51bd4c9d63d900081a75bd99db3c2791d43ab9aa8c0ced66ab4472030bf6d425ccf10efddec800088124c0e700001f03f5df,
0xcd509e69ce309862a6e943dba000f42cdd19b68003d3159460eabd300008681d66a0b5a2d6a01bd0000d8eb3126b5d6c0c1a300004f64540733c2fcbd000f4e6484a09791505e6e96540eb3505ad0805e98003ada32590007e935a9711f36224dec83023d7bb28eab0be1852000ea5f463354bda657b4efa39095324614b2472002f4518db42fc6032ca30002593ed10ec298b0f91f4cbb6d00030263425eab0005e8c284bca20002f8613157a28c32c,
0x4141faef9b940c8e73b67e7a60c355e51bdc17c30c2e0425fc2598b472000d8893c4403a9798adb42b370a6f9a53896b8c31a05096b08edbe47e1742e0003046166a4d97b4efcb6dbe47ca032b4f046370800650cb19690cdbe001eacc9d5412825c2f96cb2c4742e2812bd3deda0013ae76e223a87565b0c53cab5c666220002b2793d59e188b1100097b7a0d88937a603b6d0acc4e5e90184a11db76692d784c130c50349a630dd61f318ef4c000c1,
0x3aa355cd8c4c8e9076d0009e56c520cf01782f72c9be06c7771c8000f8205b3dc7000fd21720a08811824db740da283ecde198752d8bf748236f140317690b80007c0fd859030467b2750eae6a19dacdfb8a836623956c2e0016c5fb8a83672404f0ba17b32425241098dfc1b3807b2002dd6707e882b273d32373a48d4ea9daf6677ea59e526de98000fd77ee380e40d4cb13e397b20003387ebbf859033d97a60000300801419edd670a6f8a76cede,
0xdc4fc83eee33a87546b23f09a8f4636e20013cad8bf79e0240d4a020ac821208bc17a7604d0c6553b8c000d01b27606fa6d18e35ceb6e20001f03f08144db68003f4c730b905046c828183ea4399c37a170000f81f90304685d0b8000ceb627531c8007ef736480dea64eb418bac85c001e980223b3a433ceb9db0b821848d1571f6d046b6f8e7709d5d668f723bd30016c520bf71798a0189d87683477080040afcae4eb33ab8e71c800410fdae4e39,
0x12c8d50484d0c282c4f2047b2001e98032413a433ceb9db0b88ebd908612152c905323907d0fc5ff73dfbdb1c72ac8624c910482f563d30001f03f6da08a11a64db5d02d844f4903abacd572af183240000ba17729e48490000fd31cbf77b2828232060fb378500de48613ad68336faf640007c0fc2a103046920f646e1d5482131bf833ba2f640042e086120bd5b5db5b8b20ee37e41f66723fc00758ee0cb85c003599d5b6290f004b2175b8c003f6,
0x9d20080191a9d53b69bcefd4b3ca4da3c00019c3d87f1010b93a0032408f08ec58092c24724595fb73e2d0fc478000d9364088129fb6e34782344b9b0478001f923c1896c4eaace1aa8f0002437ee2586b2024781551e00008612340c900006c4dcd4400425aa3a357ef6c424a743a8755ec8cd3b8fd8623d51a69d00007e7b26c0d88032410b88ecde6123917edcf7ee21ad89d43abacc659dc1baabe1700099d7cb2e04a7eb800eb1dc1970b800092,
0x4150bc221469a5a2935e397ec0013a043d149ac668ce58973d04ad7b92f4c002064141193a0000f81f840ddfc2c9026f11d278b988b2e713c6cc545c9844334ee0b196b2dc89a4000024cd99ba11c2956651816433535ac309b73d05a4000135b11d2e4780140380923c19edd670a6efd36cede4141faefe16c580c328eab372818498610c77b8d988e7e7958650db1b8fd4256877aa3092011a55e7f46bc7b6583aa608fb5304051e000bf4f4d1e11b,
0x750eae5e7a7acc632408b52d43ecce9bc4768c0430909b4669dc1a9081309dd06c3116d64b4800010542f09251936cd2c7346000274086121368cd19c77130ac41a973c622d71088242685a5b49a4230934052d40007c0fc20561aceb9f0b821848832119fb04d41627adaa048b4001030467ec13026a0b13d74819a030be63a170004d49ac623f60002c4591dc7a600203a407a61f66f11d7ec10c2468a4d6334ee0b11a9072689dd06d92d20000,
0xfd77c1000e40c6142fcbd4036b41118f480000eae5e7a70b90104408c12536a6118431163dcf8b407c1217d098824f20c582192e080002f419905e455be33c6a6b88b40003e07e10316a5aa0608d0b8628cf1a098c2720113c17d01c2e00010c2422196a00161aceb9f0b86365a13d04042a0341218617000bbf01c0fc5a00090001003b7581322670415b676f07ebbf85b2700e40c6e7138932f412901cd0098238c56dd9a4b5c1a4d318679b01a40,
0x3622190584db5afd8631d5052f6400240a215c71484309144ab9c2e9d3979e9a04b9e9b5308c21890400edcd58e900000020076ea170003a9979e9a614db8e4640c458828563c10000902748020073aa76dbac099c14420ac9d04277ea59e8f7700df6c4c9000007c0fc206efe1601c818dc893c4e5e82520bb9f041d60c374134c0a98a099340590d0587040000b09a0130c50157d630461ac4c070400006748140eb3505ad104001003b7594338202,
0x3638b0499b37a93431100e0a02b297c2e11c629f58349a4309d6bd97b2002172d87b231e5b1df7b2000608c3c4b0b8002d87d7b7c1a0c77d59aa6e8f4202c91ec800b577e9203d9a0759a82d68a0f42a170679d33aa76d334800003fc10cbc00801d3785c002674de23a4ca15c10000f66748020070ba754eda6f9c277ea59e8f748d5f6c4d84e18e3c14c495bd3d900019c3d87f100f6401003a6ef64001d4cbcf4d62ad1840126e7c22189085ec9b0,
0xce60e32c80e478f646dab0bda7585f9d91aa8f0001f13fa2edec8000ac1991ea3f1a4900000cc1bc7585f8d73ae0d11f8660da76c5e4814743847243f2a0cb51e000526a6883a3a0008e91ca3c480014038094776eb38537ced9fb14ed9dbc8283f5df0606e755a06ca218431dee7b359ab442e96c760f58ac01d000c50229a47846d8c11843326d6df26241595a39000f545642e316795e58229a4309f68cc81e21e170000a09ba680a8184fb617000,
0x5fac24725180007eadd8df40e1b65d0e71d13048b2a6a30000d3e4912da3a2d00040cfd217002006a1d1dd480fc82adb80ea9753739c2e0013a433e390fa1faa420a088126a5d4dcc0d7a1745a0660daeb1d73bd4601897d0b61c1fb8906b30b800628c6cd683363147f460001a935c235ac85b2f65f4189d94811680016f2e616cbda403b20c7146365590b8006b3480900000060100288f867a914dd033f4a975373007d0fcd7905044b6f8382d9a9,
0x554308eca3f1a08f00011f85c2ec600ce5543652ec2e0007668c0cc85caa86842e000f64688d55b5460000de3bc8fc1a06d3b6a69530bc1c254196c2e0008f21751800400e9ba3b50e8f0004e90ce1ec3f880a9152ea6e60b6346299920c44474d95d1b759868c0005fac24726220002344b9b0ba2001adbf2063accecdba00069daee498b4124ec6b3410fc83088d6b54cc0007e436d6df9049d66760ec8bc8b4480189702ee16c19dd6d4435e8c11d
]
private def chunks_g0_8 : List Nat := [
0x2690ae1d8e4d123c148cb20010b8028070128ec3e87ea9082822049ced9fa5954bb6f8382dd4d061980561a911a25dcde594bba3299ad33b2366170001a23556e5330010b80100396401943c2e00019c3f54841552edb80ea9b9ce590009d219c3f548414112a5e601582b4575ab01002b0705b964976170009ad88e9723c00a01c0491e477522a5d4da6e819fa6600fa1f9af20a088126dbe0e0b66a41867311b9640742ed145edf986619436c6e39b,
0x4787645f8ce3ac8f0006b3a303306f23f09c75ed6b7d0688f00023c4772ca1728700d3a4010039d4a211d80000a01c04867a6f2c80042e00d3a40100350ea1c00067a9152f305ab01002a9bc2e00081b14c2ea0759a82d68964014038094775203e87e41411024d4ba9b9db3f660158d7a15a1735225dcd899d547ae99a3b0010ae17934856002590069d200801cea5112c8000674841faa4202088126a5d4dcc02b0568ae6bd6ac050213e0e6c6dce2,
0x73636f3d23d47a0003387d0fc8282204947800c055fac72fdc48628b9e900bc04e7e032866243482130be8313b2a1c6b2c64780002d97b2fa0c5201d9480000bc3f009c32900a41486132eb0332fa0c4d51d9134359582870005e4bf05b478008045fad145ed201d5dc28f00023c01c6bb1b1b2406198413f51bd4c9f2a3c0013ae76a3c2f77eb1ca407ee767140314780011e1d43aa33067240406f2b1b5d107020df323c0013ca781a935c0e04be59,
0x65a3e52180046c13827a43486000d89c5106a1c001b237a20d200009d73b5439a9480234bde8a0cd965f98ca1b6371cd8c23b2aa91f8d047e0008fa40480002784f23a99a8660cebdaac1f30833646e44ca870006a446e59480751e50cc4800011e9d9176300672aa1b297520000a303306f2aa1a18ec2684e534a98708f9509629f98bc65a8f40023c00c46e748032357ea754ed47a1fa77ea59e526d1e00041411024db7c1c03b14636406fdc61056,
0x4780003387b0fe2011e80301448275dfa9da8fd1f3f2ba26c88ee39c44fdee7a3d001accea9d89e56c6780bcc444777184d4828fc001b1a6e00804096bf4fded8e393aa8fb59a3d000819fa23c00a01c0491e0ce1f43f20a088126dbe0e0b60c11f91a01d9cd2008d12ea1c4ca3dd145ec333f31b6371cd8c27ea209da04f4508f00011f47b9a958532bda77d548821bf324614e0110ac51e80047a90c5f8c06588f4001f51bc90c443f7d1c13d4d2a6,
0x4bc8fc6a0c19a40cced23e0009a75c04e2f616cbc23f0005e4bf05b47c00807676cfd8a31b2030cd9a4d71b210482c27b99158601370c1cd534e71c27b93374a1a3e0013ae76a3e0105ecc15abbf5979e984e3aae6f59e47d7030d635cf5b482c42a3e0019db3f1d63b88fa784f23abacd2ea671829a02706640625e67a3e0006a4d7038cb28f5338c51907651f000194332f6ada47a0026b623a5c8f25923d9d20080191b2353aa76d379dfa967949b,
0x9921382788210682d208009d68fe76a4011b3c2792873a87544c8c54ce8f51f8003522344be5947e2b0ea1d547a99c62a3f000975cdd333b23206cad347e0011f0069d200801dabbf53aa76e0447f3bf52cf47bb806fb62647c0003e87e414126dbe0ec820382de28c6c80cd920b0ac6f50488247f34a712c7189394a8a3f000304614e52549c0594d0122ec80ae97582332526a65fe41a51a3f00019c3e87e41411024a3e00602ad5bd33a8757598c6,
0xcbcf4cea2c5b9eb771c8c819a99c2605b4122485220b094d811f8003626e40100812425ad5dfacbcf4cea209098b771c8c819a99d1f80040d8a51f00500e0243387d0fc82822049b6f83b3b67e0b60c11f80ece6900468974822b143899384cb4608c2cd490d964d01109dc27cd547c001374d20681382799065a000608c2cd48f4efa43a669dc27cd5111380a03a3cd3375960009be4789ec2f4ee454a4cd31043e48a3074ee0002684e83a90c00262,
0x9992d04a77000308672594820011fd3703f6deefa0247e001036290fa1f9010440936dc0f820ced9f91f80e35d7f4504cf09c804e3822ba48fc001dc0437a0ed5adc8b33c2799047e754630d11a49911f8001582b45eb9b1a236e694e285647ca86df5503c11f80047d2c91f8069d200801dabbf53aa76d379dfa967a3dd2357db136134838f0448a6b76056e8ab5b64038d9510a258a10223e0010b71f0ee862904000670f61fc4023f00602ad5dfa,
0x9e4e6e764f0d546a6ef6884e90ac22cd2a1825c6db97098b4c6ca5d4ee0011f8069d200801cea5108fc0006747e00c055abbf5979e9a770f61fc4032c4041fb6e2c5b9eb74610c450e07c123620948045220509861d1f8003cca1c16a8700011024a216580003f5f240e13ad682275e363002d950e001036290fa1f8eaa0a088125438249a49053bdcf6589dc001aa58c25c6b2706fa1399600079573d3ba419a408ad6dd2416a1c002dd9aa0801317d,
0x50e2b20784f262309f80db9aa2226804c9ba8e4001eb7374cd438009d73b53b9d865aa1d200977e54cdf84d2044b78441c34ee0004c9b938a20df90003ca904663b409f03df80003526b5e528718afc04dac71aa35a1204e4d2a1c000cc50efc0000ac9e4e6e781a935a2644dd3365a00010a773aacb6694e2857aa89a4da18c76c622df12e280dea7700171143a4012eb4c6acd11326dce188365a000d49ad5803546b09b81e139322870002b0c0ceb,
0x18c8fc0d01c9a4330f28d57588fc0023e5af3480c8a83908fc000cc19d7b4f326a75a13027cae1829891f000d008f4561d518ab5d6c0c147a00166e9b03831463e274b48f40054dcc02b26c91c8108ed1e1ad100d7a1792b4760003e87f4388f00004508cd703e9765460734da3b00090938d42a8953ea8a3908a11d1da3c47d40eb3505ad141e8523f00a01c04cb20cf8a50307d0fc80822049ced9fadb8204ee038d724012efc8e10210453491ecda,
0xcc80e678977e0000660cebdb74df34be95c305968003526b440ed909226cd701b03933c2704f320a8c004ce18e3313384c0a089ee4a7710aa1f40849c840640dbaf09cde83f20750e001032de9a40685037b50e000d4e594ee0003e87f40c9c40004508db651fd10ae38a43fd12ae68891f80047e6b514cce18e332784f23aa9080d01cc4f8d5bd07e444ebc271ff13c359058885b08fc001c510f33c2786330a9080007d0fe82a5ea3d9e13c8ea8c5,
0x21f1584c99e1390288540ecb4002875473c2791d518afcc4042b0fccb40d01cc518da168499a2354f30cc3fea1c0018f9a813c6aa049a218e1680038acb4482670b68099632d00089a04ccc9b8125fabf738a0680e13f9a8310c784f9cb0ac0008812c8091285b7ee001fa01a03863c2704f0c681c4289e40a13315a047ea000e2887c561326784e40a21503bf40008183f20a092fc1f981a039348661e51aa799f980065b34a4f819320fcc0004e,
0x3cefcc005ee47cb5e5a8937e60011ed10ae2a1c56512ae6fcd11893d01725012080b48f40004c0a06340d3cc194331fb3f30013660411c50e0011ea3f034070d7a3d000636f70504058d449ce023f0c4a623f0008f44f0a535533c0d04f0be6151e8004773b51fa7150f442b8e2910144ab99ad9e13c9113f50fd0ace281a03881027bf3093345d78cc19c7986aad54760004409644616d0132c856001130497e6fd5fbbf50007150201a03813cc7bf3,
0x7e66340d01c47f3c2791c714a26d0384d10e816e4a04a25440eaeb30cd3516b8cc756355f980009e14112ccf14b72502a0709afcc0001a0386bd1f80008c8f5148816f406c0e18d0a0160c204d44f7267011f8625311e8000fa8f6784f247f442b8a87a255cdfa8500b0fcc40a231268091e80040821c44223098b78650cc7ecfd4000500b088e5a8937e6000ea8c518cfcc40a3f0393506a9e5198b5c420934048202d23f001345f981a038354f30cc,
0x5472fa1904f0a09891d80008a11a676d90fa1fe17ace16ceb00e12dbdd221391044e4002a6a3d4e2b444042f256d791e80008a118b8ccedb21542f87d2ec0716739cd928f4001d63b88ec23848c713b64823ddb4fce670c71988a5fac089e13ca17510ae344ab9a22476000eac2d034071bd63644479c6a8d6d710b80018d09f33c4389b37b0b40023f31a13e6789b35288a885128100016bc0915972502ac409a16903886308065f43f50001f4eb226,
0x546000ea8bf3b20680e18f47a0027cd42abb51033cfba913faa5a75ced9f91dd03acd416b42ee1522b330407042094ed23d08e1225a881404118c684f0a133c4da4244544a880664039151d8000fa295128a240e13502a420008f538a42100cb10107e35afd11e80040d8a43f1d518c3446920a092fc13224200011423202db28851e87f35a71443a200be90ab8d734448f4006293ab2f72d23d0008ec548aa15728a6ca872388f5392717c8202178fa,
0x3830c443c9055c78d578dd1b6305568a245c70289d169424723b91f1cea69f980019e36156490000f24678d71b076cf2ac21b70c4000be17e77a170000f8204e08a544224d1b4080000640d98f80e0030023d19e34e6888155e2951ba3d00060c0dbf37e8610ea2a309a2051b8a5136fd55766a198abc60a5f7e6000628c7190aae570ca18297dfa80017c2fe573f40018011e8cf1a72b9572417e60000d01c31ecb000058c6a06c143691268d8529c1,
0x1b877920aa300031add5de0000841118eba60012c2631ac310ef5ba000e066884d96d4b8001d53b32c85da58a0e000c19843ac136591de97a7655189b7eaab8650c1cc4a8c000d21ac9b25e800190339574b20019fa173f36f3338408d71ba8ddbd09b936280ded1005078f5e0d3abd586b12ab1987500f1c31448ba89d1694247239ca325ec94710e3532fcc000e51cca6a5180055cabc430ccc8a751e481d9360003ebf347b4400e81e8108dc52da5,
0x516f8c484d74caaf5e55eac35886da5c47a0003e8a545e8f449bf33a9726591de1a8374de09b5579aa8d0871826a01418909a97d1e80003a078e08a2d96fcc0004665901cc68585479373e3f34dc9bc5a0b975696065aa3000fcdbccce1022d46ed9d46eac85cb7a136280fc9bd050fcc0007d55d6745b2b2a60eb2040287e6001f9ccfbd19d951cce196961318e03bc30d518000faa8d518004c49b8608c23bd7a0002a3ba676aef50703b695558db,
0x3a86f554d03ba7420e12b31443092f0d345c19a834e3259ac48fc75535a4874e0e0001f517dfd1270bb0761314afccea4b23bc3506e9bc136aad560881826a0141890cc96afe800c266eee4828313332df04d0cc35d1255eac35892d6130000740f1896e413451376c26000eae0019e34cef41a64c30b0700003206db9cd235e71c5288767d7d81501db88752fe8003ab80067aafbec001052379eccb203d5b85c8f5bcb7a99c35c6e89b936280ded10,
0xb9395865bab1beac2fe8003ab83b07000c4574ced0c61a4aa711800cad72759aadc440005e0c03b2768ef5d3b923595860e0000640dbaf35f7f415084ba6758655ed5617f4001dab8837154dfd0019f91ee7c5642d05ca7647a0011edfd0348fcc737d9a53c27902510e753350cc19d3383ea2f108ac51e800bfade6670d71bb83a171dec269752f0d3196754ea0da4b81340e989bfa000610c456584c0001903701cc71ae6fb3484d8cc9e13c843087,
0x6dc002f69d456e0876d6889a226db70669c64b208856c1dab88a11652edb80011f946a554d0e9260cbf070001997b4f35ed0017f73e2b21682e53b5fd0017f5bccce1378380d18e75e330eb025bfa003070a245c8bc501bda21af2af561a275893151619745ceb527558960705bca558380042dbd032ceb5d3386dd4268873526240ee0e00006cd71c20550b6168000fa29517893bfa0691f88731cebc420253ad2c8652b1bfa002fede8c47839f99d6,
0x17e995578d7c1c0011509344016914084b92080d5dfd0001fcc6aa30b088449a2a14adbb1a81d03c6ac43db355c35dd60df81b8ced98001b7224edc0d1bf6ced98000360a0e0b6e000754ec8bf54600151eda47b33efee76c9a989373ae158304614ae6dcde66709b19875ae9825bd101cd7086384289174270cc8f40007d14a8bc49b6e04a8fd961d4cd4330ed0843ca7986a9d505534c2686637826e6e9379b6db8001de03301db9b6e0557100e9d4,
0x8e78e40011c8e728c97ca4948001572af964964698db3aa0a156bc910b8980007d1268a9be55eac358b12d66ad2086b656d4b234cea828a2189841083c72361578dd4b544e8ad169424708fc5b8ee39f128005592b86ed154b544f1c8007930c46bd154b544f1300030875026cb24692b8470d41ba97f352abc4a0003e07e102de6688d3b660680e5fdb2b88c100253573c2791d503c6282d1bf44224ed9800c4f8d7071d49649946b8dd55f88c000be,
0xc833532888735626e18e260018d3198dd75637d2d513a2b45a5091c8ef1e47465100006db709b5570c443aac92078d57e131ba36d2d51355a28a8b1c09424723b91f1cea6b208009e4fd2170199e06bf1f00019e35157e3c0018d40dbf4308752fb04d9640a1b709b95c351faaac10ef2713000456df80dbf4c4b3386b8dd95d84f1308d1206f6880283c634f5e55eac2aaeb20cc3a959ab4d6cd84078e18916f98e48e11f8b639c74a99c4a002b2d70,
0x964aba574bd09aab46618499c29697021803a240007c0fc20668d95c4d9c00e3b01be771310253ac30c622afc4f8d463a65ce0000c6858a0edb9d80dfc6a9880e9ab10f8cf380001ab4b80dbb0c4c002d9e260388fdbd37e9a93c03ecf210c21f1e5f6a21946d980031b8f82c625c4cde5bd4ce1ae3744dcaec2726c501bda200a0f18d3d7957ab0aab199590ea6412391cc97ca364a38871a99c4c0024a56525f1cf208000fa296fb626c794400e81e,
0x1f840aaeb3a2d867aab13ceb00e5306dd6e8005b399f9c2dd01c7608fdbd07d10c21f19a621beeae68e341363586f2abb66000c6858b75a6c3e897140deb449bdb7400283e89306de9d80a503c768c504dd3630d310dc55626c6fcd1d3600269e3403221cd7e9b00006c145a5557a240f1da1b637257241d12000c21d619433a570c1cc5a24006890fa25c5037a99c06edd1bd198ac8145b2b7400344b7a760294680d655fa240001bb75778629da,
0x2992cd940f11dea65940007c32b8620c84c7778005de3b4084c204d97a779360c4b660003e07e102de6688a5c4c755b73b01863125a8253a860f13e350b4628151bc1269956c0c796a000c69de054160c54b509a24e13cb50016cf3e67099f655590b416c2e5d5aae0fa989bd01c31a16065a58b2a0003e07e102abaca8b6760071b75eed9298eca800b74ac85a0b6172ab9d5cd10fa375bd276036070c684f0b0ecc269f94640a04c9bd12028115e70,
0x19e34c6a1e593726c00046b2b9db3f64d99e989d70ac96ba6c3eb7912e281bd01b0386342c1bdb66ca2570c49c8532700a2464134e1821308ca00069b0380951fb2c10c21dbd3b018860f13e350b462a7294d9c021049c1fc8e754154161366f34d80031a162ef37a760294618c4c6a084ed18a09a7780c9af10f09e718932588b04dc11b88318ea81d27479063cb496645b67331d360000ddb33aa0a2d2b2895c30aef086585778000c11873909693b,
0x7786e9e618696833184312076ca8001b12c8ea4cc03b26c0049b862064e3c3100006e189d50513306b8d831219a5725a18230d594b500033c698d455c80120c31000fd40e23f6f4dfa6a4f00fb3c843087c797da886517ea000c6e3e0bd895fab7a9a81f4c18a5936a8e8801d03c62826e51312064439af7ea0000d98d0a0fd43e8971413386b8dd95d84cde82831297826a5d4b8369fa80003926cea828313332d284d92021dfa9d403d0c5fa800,
0xc26aad2f0db4b81342d4d39c7ac48e47527528f493251c6c9800651936799598dd96a000698d4566c9b09b260000f4c6e3e0bd0c43eb7999c35c6ecb535d65469aa3a217d80c9c712e21955ebcabd586b10db4b81375891c9c71d49d4a3d2438d92c3100077b09a5d1b437d2e04d56134c42df600097b5c562c2677ab0819abc71c4da22b2a0000dcaec269752f0d33aa0a06d18909a9725a80096b0c4ead109376540c9af38e21843ab31bb944f3431,
0x5659440007d12e282adcce37b4435e55eac35892c26219789400431b2a3486b2b2182379584ce14b989182311457d8001de0326bc430875676540001b7133ae5acedd136543e8973ab3ca781a996a00283e89b2a0025a87d12e282671bd051442d92b2d78332af258ac358a5a8008632b8690d65643046f2b099c2973123046228a5a80096584d2c4310019f1590b41729d9fa8007eb0c40d01c47f3c2791c710c21d931d5a212d43ecce1ae3744bab3,
0x10824e6d370260a5496c5098440b128002665323e4c26613d4784b5000fd5934cf96a0711fcf09e421843e250fb3384be89bec37955b26000acf09a6219675954d664b15aab4e89001894ead10d1216b4de514c49806e0da55626e68e25000acf1a5bc96475a95527d3600218aac56745728a584c544d2d0cbd12002fb2af5678d2de6b386349e95625000358f32b21bd7d80018d0bd2d712c31bed65728a624b141c649dacc40781518496a000608c3,
0xb661991155eac358f55e253bc348ed021d66d294aa3a694000612c79e13d3128c518c769a52954758940011cacbaac0011f28053240565694a5c87b4a000758109da6ea28868ce096b894005dec4a754141896e56942686682936c9d8a26e04de282e823f22883dde001894608c31a47681098458facc26c1810905f128003bc308622c710c21e784d39e8134e469b3ac084ed0d1c4a70c424e096b894000c518cb5c51417d36000eb0213b43465ace0,
0x52a8ead98000326bc43087bbc79c680d54d1062664d19b81344242dd36750499309b5778005de38b3384d8cc3a90b4108845b13834b8d0d59778000a5bbc79b180ccdb475010bcdd2f3444da6409bab2700939b42111255eac358f55b7052a4c2ef00023e4ce3dc7c22e42d980f85c9ab0000d01aaeae0c4cc9b824c661d69b44c2ef0000377783e897140de4de828312135a5625144b58608c295cd28002326ea19a6d93b26f151740e2cfb894005b2,
0x35cde5bd4ce10c6f6168d23b40841518409a1991155eac358f55ede85a00216dde3ce0666984d0cc88aaf561ac7aaf6eede03c708514e020244948c2d00191f6e9da26e50149ede000a514ba9821fb74000c41a0354ef02a3c6074ed0c63a9778000c2198750ef01d03d0b4516979c078c686ac85a002d98c1186348ed3cd04279f59819830210c204d82f6cc005de3bd6cc610c479a21843cd309a198e409bd3675010e97d5938042224abd586b1eab,
0xdc2fcc0001d26d37301ee1000064151af3b421843ee16f226ce1084dbeb5b6f80035f7784dedf3ce3116b084dc2075b804d9c64b09d4b39684594cece1e0c977080030675b70a689c64b09d0c79672d08b6ce663b840004d0ccdc26d93a26d14173909238a5b7080019436f3501d4c8134c537014419a0a6df000011133729a2074138b11b757b5003d6d358449d639c1aac8fad699e2951888e09bb76d99015237780011222eba2d9800b661f44b8a0,
0xdbada400647d669a026c2d0fa25dbd066444db2af561ac7aaf6f6de00105e0c5c985a000608c33cefcc0018d0bcd2a169d57e6304619e6760f34430873ce064e409b5ac2137207d384084c204d0cd36d1155eac358f55937dbad28006e3999b2c0f603dc80000eee130936c336e3000fcc3e89735cde8436e2108708154d309a19a6da22abd586b1eab26fb75f980082909c336e2001b7cef0c2188799d83cd10c21e6986639026d6b3f33a936c644cc
]
private def chunks_g0_9 : List Nat := [
0x6f2d28003bf9e4ca0000720e6de59300053ba051eb28db4c9b3b67ec9b33d313ae158d280d01c47e218438253acfcf726de3aada42f4e525db7d1e800306da43e89799c31f71268d04134331c29b688aaf561ac7aac9bedd6d2000610c43cfb900014d52aa68886df00060f6fb6913661371682dc8da4000010081343322499736e75d5e9d95841d563d5777b6e9366e04df72000528a5884dde0000f5132316d2de426d5ebbc24ced5619c158f55940,
0x22c4642709b1b62602529ac8e7285edccb584c2d716cc732c9a2281b74870f9645130000d373b3444e8c66423d0851145f5b980018d34c17b72ad619e9745a44c8980004c09d5b02d4d5d3005468b2c81ddca000678d32eb6f8254d113a6040c99d05479c0e8bf314198ce39d18d8537148226da48963231f113076aed89800089117641b8800046dbcdf8a66c31733936f0001162321384d8da62810e3531a53672ede0001dc3cb796d20003c07a,
0x34c1631a821314688fd84d19738c9662d1a70444719d03a6b09d08f9672d08b6ce5f3ba0004e023f132260007980640d18d0bdb9963ec11682d9621e34ec119bf22b11a674146e700022c461a6dcc0005f0bf9e7b7a2623f31a17b731af0328005c8d35ad140109333442384c89a84e1362511222ec8895edd89800228118638c8c8745000006ca66c317234d6b3228a0084999a211c2657c4f51e112b730003099673d84d3445018a45020e4418e450,
0x16a2d8fd6eb000634d35d40bd6f9ce8213447ec5a8cbdd6260d608e9b93689839d0006777501d23e4cdd30b96324b371291dd6000c1b9d131964d1230054134fa8b582ee740019d0547ec5a8cb73bba85c91fdd738c9613a969b8882a9173a0002686674936c9d31f26dbac0045bdd2bc1874b4220a5475eea00041c862955eac7c70ee900034edf3ab9a22746599d73a076df00008dba012983c4f8d42d6c519662a0fe5933a0aa0b0d33e9ba00018d,
0x9a6198364dadd2e914991c260c6e40102900000c267b0cd144839104744718e6df0006741418909a19a6d93b9856f88fb2026e7ec5aba4b7c0022d907218a547d11c6476f80022b6fc06f618b99c84b4a62f011c6891a02109a6117800033a4ed7830e1e2a6477af000022c465d48dbba1ce8253396f82f4e525db7dce8003076fb7645bdd4235180668a241c8823a238c72df0008b7ba85aad511e8c22886620f1377500023e5358e32164642b76000,
0x9a22745199d344084a002a9ba318fa450001aa22644c0002f85fede898000c78464ce33e4e0be4cd09c3339d0008db738be17f1305e39d47e6342f2f008d6f8d78194002e469c5190047e280213447ec6588e2673697800033bb7f39c5123fb8ca0320642462288003f5bae666e3dc60022dc518a20000e81e313bac26ba4dbe000c26730cd14483c4d8a20000dec317234edf48023e531904500427ec659016356f80045bdbe084d11fb11c2685a8cb,
0x89b1401082534469b758a374eb83748d303ae883345f22a4b14a9106383a54cc4d0006733089413a6b62800033b132e981ddd6e9e268003399244a1a20553385acd30cdba626c4c00063e2885a306084d109214727a0a0009c1aa1ce91f899051ce80017c2fd0a06707909edb04d8a219a0a1aecc208412894266634d11a60bc28e2511222fb74963231f0be20a0006071402241413b8acd6894338097729a6828000c502130667324894b91144000d3,
0x454ca33e2f011222aea46dd510502339d7488f4000bc17c2fe26c4c7486762802104a634d10920bc4ccfd8cb9b4e900045112428f2481d03dbae4f3a47480011545b1151322802104a634d16eb0bc248519a69a3ba4699fb1968b0334da526470964c363641a2600033b1301081d345bac490a393ce922600089a47e4019d8a00841293334424851ae01727ec65ee26344617bb211e913400451c920740f3a7dd7200001a205450269cdd09b1440045b,
0x1593675542f2571340023b011a4d930508282a455cd923897e0587f85e4ae6927b09d01c6e37d14afb226000cbdaede9bcb8281fd13c0b7ec24a086473ab442b8d12ae688a0a000a0704282c1000082a68e290fc755d204e0c680c4f20b10e220e3024c8e97dfb414000cb203b9d10c21ce43a40008a26788519e3516cb9d00153730693159aec55cd9239b71af42f256c98000399f2bc00023b0720e81d9759da0f41f23d64cd29b4cefd4b33f3f37c,
0xa9b3b6784500006adaf680060142f71850bf1422800089a1fcd6a2799d536aa850149562ad480042094c5c4d000753213f103206c160c7196330eab7a0fc79d6c0d6900001056290fc81a26df70be1a10197113c6140d025061348d5d554162a2ac55a3ab2f8ea0c118ab622680089b536aa850ab1568eacb697a796289d4042094c5c4d000314662d984821a2880035713418050bdc62c10e808a02b0eabcb96d1340025859a314641d98a0001af4c8,
0xfc756764fb40d3f93ae5e08ae91019860320681209ec8efb06b1c81109a826b807480002f861748e900006a89801f3b67e89a2a4550ab9b2a1c8e4ce4e29c93900089b1403f9ad44f33aa6ced124290424f09e520281aeea0b58f55c454041fa208ff206c16268004158a43f1d840d14330050b6d146fb85f406278c281a06082c541bf8a00025b4bd3cb144ea503acd416b42d410c88228800356f2c184b60be616db0001593ca6caee2390bc95c50,
0x47c0002f868bee80c4f18503534860a0b15109e0a0004989ba2884d0c23046123940627a5742711082c2c2e01aa806b45663a8798663a40006ade58301a2356f723e09e17cc2a3e00098d3723e47c001314d90d0472fbc2f4f69e80023b011a4d932731533654391c8161fe1792b31c18cc327300197b5dbd3796e903fc0b9bc4760a04d0c288ab9d7130c0640d1464f49cc8743013d084618c43bc9cc002278282932781904990a0a0004153ae7be29,
0xacd084618c44da13dd901b3070500023f4e69e9000c2188b1dd200018230d63a7a0000640d9af4e6000260504109b4510c2188fda10cd40361f56388538007c146473aa9c800048093b653927300f9db3f23e1522a943cce0fe9c53d23e0008f83f9ad99d536aad58ab4e92680841107151381a0c288ab9d7130c8f8003a409e18d11573ae26140d025060750638cc3c8e900026e198750129c510e22211ba400082b1487e40c9e8566603ab0511f3a4,
0x5be21c4d9890cc8120a000aea360f181f3a9050ead71ae6b5842088413050000d4d361f75c22713288a0a0004149ca0a44d8991466789b8a1442892224462110405a40424d3900007a13827a6da84308622df10c21d05c510011402685a4055a2b3183036612280004112f725819034090ea0cd3bd140001d5a215c68957344488c512080b480849c4d00033c6a1e303e75066a6d09e17b61983898000010079a028a74a0809a16a75a029d95a11c893,
0x140eb3505ad0886df0003a90c0f30d53ab44143d12dc8996db00018e330f24300002b2794f05dc6ac1818d34e14049c0d8280011d808cbdaede9cd1cc020530d63d56e913904682914628480136219214de23a88833430d5c4593900099e13d368c2188b7e4000010075688571a255cf14a224471083ec43898168498fd883144000cf1a89a75c04d8981f51109944f1400022444a28a2600009814040a394da3086241419a7500f8243c7b906c01b,
0x1f449ad7d50000c681a0380c3545b65ddaaadb0007e7b93554303a809681d66a0b5a0ee82c3aa3566d2d310e4d672eaa0007986a9d54cb442896aa000796181d4a0759977505ad0fcf7227009d3689aa209ca21f5400047e9ccc684f0a09893d1de18431163e9b0002b2794f047e634278504c5050002299a36f83ea2608d050ea5b609e1402c22112698ab1eab891381150a51d44488ba7809a610161d518ab5e138c14f0000c681a0380c2db5b6,
0x19927c2f441dcb27c000ff206a5773800dbfb9621c30032234c22220cdb9400027061b7e2188d1206f7728000fa9c52105e44a24d106e30008282f44d1aa80a5b04d9a95a00dd66309b78001e5d5411b6f1d4a0759a82d6844110521445dbea5481eaa00031c6635600e78c138304ce17b6f445dbea5621903882234481bddbc0007f90f521b7c00242d508836f0000961410555b0bd57501568acc752268c719991f5437a03661026cbd4d831361eaa,
0x10a8262208820240a1791e6148040008613680501866b6c000d488d12e26699ba4590b40635580002b2795449b33c2a391c35225e17d4881952efbc9f09e9eeaa800a9b9805635e9b24721792b93e000d6cd1b7d536aaa72ab1568ea9d41aa3152ea67198339f28c195c9e00004c0a016d1088d12080c3320910a82d3900047d93740a7200f9db3f6af9da9e040c14d376d8278504c558f55eaadbc11b71cce88bb9e4fd03acd416b444147c000ea0c7,
0xb6c979d301fac7aaf23a691ac306694e25b4264a34bbd4cc090080058c9cc6b3b34f0000678d44d3ae02684e4062644da284160033b67e47727e76a78aaa756ac201b6c82c36a5ddbc804000c51a075281d66a0b5a169db6b6c00133a68183b78002624dc3046120b95daa8661d4a07415105b6416000f29e61abaa80008dad080eb30663a83153420b0001302805b4176d90091c85e8802727b402000468904068243308541682c00441b6c88036a01,
0x9b61331593840813e6fc0900155755d63812bb8629d481200221d55998314681d4a0759a82d6888298c368fd1fe81c4f302aaa0001813d38a21f1586a40b1183688540f554000ad15d3caba9ada9b3b67827800081b1487e414125008a91542ae6caee2390be6892b4bd3485b2788580233564b59e804000ad15c9e003808c96b3c5e8ca3e606cfa278000f940d81cd929642d9f481a2885eacf4f0002afc9f40201c04561cbdaede99d59a282df8278,
0x184310669d403e0913784e40e2150284c30f024005440cf024ead10a8f5c6895734733de7cc139b63f49b4cc1b0b744b62b0b71060480019e3526613c5b227852309604c1c84c090006b722650477024355583a9555439d54ba3151d800aaa75688571a255cd330c21990ad6ad55000316aad5500140eb3505ad080aac0004cf3db6f04d09c8204920296c796828cca06752aa8000b61a9012081241a80007e8127541382ca215c68957338221443205,
0xaea6b615a873aa97462a01001910ead10ae344ab9a6618433215ad585600062a67182308666aa95d9100004c0a016d1089212c825048000928ed1d8001522a855edcaaa0013c66047601c0465e7a6f2d68d63d57024355583a9556bae5619ab744b08737606e570c33782916d23b001554ead10ae344ab9c2b5ba310641e39a80a2aa80018a3186a3f78823356eec3c51554001dd4d013a03c41000895fb8845ba3116d3f70000203f4438135d596add,
0x9a24e678a570080c001d5273442b8d12ae736d3c8003ba33536caec6a8f8000190378d536ee447600024049d278a59320a0fc819018a91573648e42f1f23e895cd2c9e9ee1904d15097cdf09e1b89e489cc14060035dbd33aa8f91da034f0a1d6c8c5d6759ab42d4406000608d23b534819a8700033c6a2d94f00004309e40617c30b9d406001672eed668f8002c318bacd5fd66ad08ec0023e08a11d38a011015553c660477b6a68dbe1622c9049d4,
0x18882c000c518c3513484d09c9a9fb05e1892b8c1a0a000819056294e275505bf047697934a8740c000685b658c8ec0004508c986ac1d44768f861cd405b084ea8c61a87724009b19a9b42c2023b40cc499be40400024049db29c80069340611423b2640c9c43f20a0929c8548ab5a280c0065ed76f4e074e1240b1617a7229d3486137f5ba22139000d2680d14e4db7c1f75dbd3cc089a074e108c7513c8c64768f8618d43b833536a6a09e1402c221,
0x4040011d87d44419a8951047c9a759d66ad10411d800186348ed0335b592d1f00088682d1144599c19903886278b1a660d047600052a420a081c3326d1843110208758e82c0020a3ab1453c85052d442b8a6da255cc6c2228841f49b4cc414000678d48a013134eb809c8283ea271328890500040b10e260501329b6210c220e8116244610e82800558416753598c6414772400cd3b49b4148330a090a108c3c968213484d410000eac4d05a14136cd4,
0x5bb2bb1404c0001fa21a7810a2184f20509818715c4220e8122304f0980010320a3a8755041dc18c3356e8873b40cf27ccf0c6fd82618640c002b3410ad0828000d4411086ac0c45ba21c4b4ae3768200007e4069e104000a215c6895734448180009e1488891386140600349a031029c9010a915728a6ce2993e47326a740fb0bc95cd2c9793d67a7b09c3292c85b31c8080065ed76f4f3020240c11d30d63d56821054801368ecead10a248883ea0b,
0xac352ea9a75402024056934041fc40555d76f4f306dcac7aad62849d0211423dbe9c2480ea279db48275984c186350ee0cd5ba2584444722f2ef73ae208a0013484e31c0640d1dd19a77826000090125030450987553c82d612810354d4188b744b6e76021240007e812799830c41feb7580896408000261dc4081aaac1d418c334ed029066b7443ccf0c6618260000fccb56e8c21889bc2704f0c681c4f204408000678d40981aaac1d418d105fb8cd,
0x37e064e0a0500081709e5195cdf8430875668140020540e078121bf11024d10c895561684f36e318814001d4964819b7627c6a9950380013d901566cc40c001964073830202c0a5d98e090280003a0a0ea627c6b2c932a0400035c6eaae19836d579d403eab4d58854040006984c14b33c260009e53c0d581f34e24d154d014a2f06f84c0d4ec00da6c09ae05008007e989f1ae0e0d400069e26098001aed4d0920027dd42abb51033d4fabf5227f551,
0x38e0844207196751008002de88449a0747c0006aa087272c80e1d44a081c2c088704820006b541082cee0bc40a81cb78550b075865a654760005f3f441235d0502440e2215633e10c278e3a0b00189f1aa65414001572af10a36d56a09000344698d53b88150396fd66154eb2ad10a32d356c5cb688c4737f0326f10400003e090dfa07000210442b140a0001e83e9da131009d5a20814ee0df99e295b73b0402001012043568152d05544224d150a5,
0x989c400082106721040004521f500807d5e0f41f4ed4106ae784f24e2754161c114a8a849a210b06340d088bfb3486da059652266c91ca1a75281d06402000688d31ab2d9389d4a0698d2105831a0682d26fa0d4348e4d937e814612710003151daad75806c429c14e2000ea26304a160c6a42000314662ae4760001383031a16110893454295042a3a0e820000d31ab4b80da6318aab9d60cc4100011e808402d751f0550b08ed042514055d46fb93,
0x12ea1c000d31ab086baa631969ec0007d4e201f5783d9da9ed439d504e0b0d58823829c4004f29e06ad1f827c7d7ba83a8700034c6acd403709452d2e4f6002af23d4e2022b0d64d569d01f4ed4ea75688279356209b74d41bf5d52da028ee47689d159434593880003a0a1021d4c4e32d2da790013cb5acf03568ff1f1d93b837e6a0284ea001ae8821069c8ead106dd3506f9dcd388093a00067c7706fcd4036070e42720003566a01b038821ae83d,
0x6fd3423c897556211560ced0b1cd00800036071043f00008fd39b265dc3746f26256437d968004b4b0689d1564c000ee9de1be336de1d4a4eaa846d2a949905770009e5ad67823fc7d33c4b8a05589e4002753ab4413c9ab10420d1a8586dd3506f9dc4b71e501477a27455564b22071cd3a80001034c6aa7b8435d65b05a196638121d64f60010e8821068d42c0682de9c80f8244f67568869c8611cd280df264a662c92f22ece93900067dad5564cf,
0x8120005d0bb95d02052bf66fd020002d94f0341d84080008ab66093852161103f60009d5fb255d3e8ed3a8001742ee573f67ee81f59aaf14a7180c81a4e4fd800088126886148587ee001afa7b13cabd59eb315081dfb000a2c9ec9cd105c744e210f91f4c8d3d800354d68126274f6000bb01b0389c92ae9f4769d4000ba176779390009a28053880008c8043e55eac358ab26ab4e2de4038084e40f41f4ed4f69d53c9d5a20cb441bf09a837d1a858,
0x2414353ac088560f41f4ed85e75414939865250c604d850295bf09e4ea00060bf329d25e190001742ee794f085e295bf3f685e00157c2809a63014833359b62178002ed0ad2ae9f18e3315742b0002e85da7b820d7dfba07c6b0a4439c70320693942b000ab24a27b272220ec81a37c9ec0009e55eacc542074141a8639d682000250a7b4f60000e02d3aa2ececc0800145d3a83d07d025570c1185021578a55868a9fba75000314678d0d6740e83263,
0x8640021f4488570bc002094167705e20540e828eb0c7416000790f36470ac000d11a6354ee1da0520ce04a5647675a81a500aa5c750d0da0d024000c08562ea6c91ca1b026178fc25a5dcffcd41bc9aa4d05a15081cb8409000c824c94185e814dfa073adacc65c959104f2178003546b1af43e03e278791d61969aa3006c85e000b89760aa17c96c0992a98e460cb91043e0480095c5da6a42b3546b00f89e55face1580040a82759a07856002074e1,
0x44224d0386a00027852aacd990bc001dc76037e0800040c37dd63b09a835d578a513cab366409000760eecd0a209cc542b340c8180011c2411213d8001a635667ea296c0cc268a576006cc749e126e010580081282e641d505b440bb3931be771020c31bba71020003ba8240cea34a28102aa211266fd02000d6b0ca1f1769b2471058be3b9a88198df76017d2d1ff1bc82c0020b6bf0be0827b4160000e02d3b30f8000ba8105db50a0b6bf0be0827b,
0x2ea95b5023e0aa1610205a4d43452d0bb4ca82c004d29c44aca3448910a4886a040009c40480a4f74353aa0407a0fa76a060d475416c10417024ea4b2c46295bf42f0d400281a0712741910c0900082c6e9e61be30e680934421552d20b00082c6c4b23a8abc52d0345541849a2141600204a091aeeb1050dfa073428309344282c000d11a733e5b410036134529da066639c009393c818004f2d6a82d3dcf0a1b0fa080be40c37e04cd485e1aa81d06,
0xc4c8089c604ea0007c916891220a7a75000314678d14d48f82fa71d340ccffa7100006c169718128102d06c73c2ea6c92d634c808127100098d3785a47c00130ce11742eca726d9a41611089338cfa8528bc4d50a03620b0013450583d07c8f803808098aac4f275760361389e741409026000036071c084d3902a1350da9a09d4002717602fd9f0a840e82938800036071c084d3902a1350bc9a09c4003acb74070c68584c63155589ed92db91f000,
0x9b68dc4f20b0003565b04d48431505eaa1989b82d221d5082c0001b038e04529900b01a849a21416000390770f01ab506af3488280003d07c8a83500053a1f43fa2608c1ab3e59d55c2d95904c0120293dd0d92e9d505a7107b0c95589e41479c169e20980009594e8909d400275758ec05fc09414828000c519f2d91f4320013850594e3ce0b4a7c8820878862b1a4160012b20b4e2aac4f2752ed02713a0a4b42ed388004eb2605d0bd4b49aa6c92d,
0x4f029561a2a126885fb0c2dc8e74a705a9c4810000c318834161ad914afdc353f700006c0e02d29e9c6444e440833e678a591843c8aae740800161c091262a110bf70aa160615ee6de2796ca041a49a82d2040008a852ad97009e026cbd812000618c495c9c4004d11622c9e9807d5e0f41f4d01268842a8584c42b0c681a038fccee82c3b12d82d1864840000400ad400f41f4d11622c91ea6215882cea8270587045286a1268842a8589be6349c5fd
]
private def chunks_g0_10 : List Nat := [
0x73a00130cd19c2025059204b3436835033ac35c6e9d74e620957a4200031c662ae4160000400ad400f41f4d147a8133e2b2172828002016e409c182043aa76551a62180810000d31ab1e08f13d52aa5a4c91740800114a0a53ba042607dc9a8982320b4840253de93d76f4e074e14aa0f41f2043aa0a416939318135cecd4758fda140c17e69d4121830b53882600013c29571bf6dc89d5fb000186312140a54e016115093442e74002047eeec26a0cf,
0x821a731a0dd8820035ac3e6bf0404108367d104000d11a63566a4e40380b4ed2b006653d4cc090be1a0b940e9909591d884554238df40e001af5ad36f1070380047899e2947390f22ab9e0480047a805b901f4e80f41f4ed7ec75105c77278a594a912dba1351888214a69c49b7c7ec002794f034e8fc49e3e3b8df0528bc463989fb0001a234e678a5cc48c5ce8002de86c4108373a8c53a0664b482cea1d667c9d0000d11a7accee25cc441642d22f,
0x9a837d2dcd00aa24cc604d459114004f2c7d3c11fc0e00020852b7e47e0b551b9d000819ce84640c0020721b10420d18c42813a912d4433b83686fab21bc76814ab3d6a756048001ae37504c430011043325a8e90246b8dd4130240047881242d4cc09000344698d53b876958029066210df08eb2297c3106c2e51080004681d1042f8684b510a641d505b3506f9dc1ae37504c0e001ad61f35f9a82086f9dcc1d108004413ab32016882107440bb4d4,
0xde6af2016e5586b201fd569d01f4ed40c808ee0df3ac82e6f11d2791494ac9922e8080040e3aa8092d51093744d93083a2aab1010001a7acceb4dc2788ee6f2060001f505204cf8ac9570b640800121206013abc1e83e408810003f68120f41f4ed40d115ce9dc1b533c52a31cc48180040e3aa0a416c9b73b11d188664b435d05ccc3a8075ce8001056b155a3f1b676e23800318e7426a3173a000234458200b61f1d5d6b1140039d81c7541482d,
0x3ab3cb5acf087c6bd0100081c7541482d93711d1884d3181992d0d7417330ea01d73a000233268200b61f1d5d6ac980040e3aa0b68837a9a837d2dd13c4f454121af88737a8b11d942c98000d11a6354c14d99d31e2ad9da4c00ceae98e53a1f02d25818a8ee3b90f84211a3aa740008744108346a8193a23164c96a219dc1b437d590de3b40a559eb53aa818000640cd1059300008c1a220a74000344698d58848c42c1da5600a419884458238df206,
0x1973789e564d571d5fb0000100291ea740009863d4d101448286a0a4e80f676a793ab4409cc7492945689a0a0014350525e18bacd2cd03a0c8280004664c359ce8821068d5050584b28280023f4e6774701de73a0024ccd429ec980021d10420d210cb19925ca720a3b0aac1689738e9d000259d3f4199f1d6a06908000c6196330ee4971a844ca74288ed3483620a00082921202404000038096f28180020240c0f41f4ed4e8c99ce9dc1b476814833,
0x8ef0842347521f1e01ea1d1087184b9be7ec0004689137cfd800379402fda0803d07d3b53c9d5a20cb4410838847706d1dacc40a9c0a010011046d0dfb78ac04237c12eab24847519a75293d2adbf1cc7e90061b1080025b4bb44e48515882000b9a1d03e20df8636556ab35a9d419d040000d11a6355fb03d07c769584cfcc425d304090329cc1508437cfd80018903e613095c90b48ba048002e687668cf601007c3a0d3ab757759d757a675aaf561,
0x7eca1e0803d07d3b53c9d5a200a5968838847706d1da4020010e8821068d6081dc1b437ced0293abad61f2ac12efa60800067c7541482da21042208df5651174e0d771e074ea0cb820000f35a73a9a8c0eb8f88a0002e8702ec5c34e01dd46e3e0800008ca1c1e83e9da9e4ea82da20dea6a0df6fc25d2dd13a2d2849029923aa1c0021dd5620841a350b01a1439d505a5db50e356fc25e4a1395224bd438001a234c6a9dc3b4ac0148337ecaa862d91,
0x4c4b5c5ad3087c0005d0bb3ea2d56b8bc7ec32c8e12c9872e48031982000196a04520a6b71299206fd80011e5343a07529965a000d227450e000688d399f37d0511e4089e40008f130670ce82c34bb9812a0a0006ac1813d39052588311dc48100021dd41abee62020015854e87b0f958ab26ab4088193a201cf8ac85b0b99a338530aae24125c8994e9a4829010d61baaac4bbe8402000411af05bb804d1aa414002144980d84594ba0200080905201,
0x6eb134002dd5c11162400017e301d73ae0002e85f25975c32e228009a22e5021ad46a8182f5a317c2fc69c41884260cec4509b11c23066dbb36eef109d248100018331807a238009a738c9d1479672d17cece88a000d581f3061191884d0cd042210002390f87d0fc645104003231f23ed9143e0010414929753242608000279b9d48a9452a44a080000ee1e13ca8700e828d5827060699c105e8210f85e0c07ec470962049be2fa618fa1f8c8902000,
0x5204d63a80043b9dc3c287820001dfb289e39c5e1cedcee8100020207a0fa76cf16519f1e64d2408024055cc46a179d744817368c5f0d38830404c19d0531d42698c08c19a6d939d24a59010009a738c9d4b396845b672f98ea000fbcd003a60cce0461229a026b7589a000d645089a07cc1846462134334108200026744d16a36a28ee253442d8db1c2264418ec4d000a454ce9263c4122880024128f492fb8a0000fb4d003a0a4c199c08c2451884d,
0x52bb748945000060e2384d264a42719159f6000fbc5103a4e4c1b1b63811a6e106520442608001b4c0e514ce9bcb6f6f89233927935046264a47712959720005ac51dc4a6885b1b63844c8831d9440021044816bae8ce89858727c003ae891120001ad9a22e63f5a375c34c5f441884260cead516b1d423480458e04494e328e4e97c8f6520a6b42c9b000134334dbdbb77884e92900000c1c4703a07826c9e1247de69ce3d2e3689d1477c72d17c8f6,
0x1731f9051ab04e0c0ceb824f2fd82c05e463141010004581363a9f6178300fabf619703e208be7ec0001098a3461183308e7402d66e13027b1263a800744ed4334500009d10241007a0fb3e18eb1c8d42f49f1731fad1bae93634c5f4418a0260ce8295aa2d626c7508d3ec904b99009a226800573136608469733ec9044d000a5b494fb00060cc604d93c24a69ce33864ea5a1355203d88aaf9982002284b93ed3045acce9bdb7e7d84646213773a91,
0x5a832cfb65a640828000b493c9782340fbdc07cfb8bc196b505f26081e00115c4512eb660780006653b641ae63d388a7c9e6442d0c5a5e08c179054f358628115a0a001081fb1af05a53cce89a138fa06e9a2282c498a10f22ac7dfb0000665398f2799e6b0c480a0338090d109a35c0b4cebf60009e59120a08c2d13b2790003b88414f9eb6b17d279000bfe2c8ed9ea8280008b11975236a0289a01c04eaf40c0f41f0770f134676cf16519f04a19c,
0x35a0936419c120254d21ab9a0270ce8289a81193ccde28d3089e4525f93d478b120002d465ee13e73706993c8b0be659cf51e09e4004209a33845a9204148d53c98e0bcc4844c6d35d120f25141689d82301f306828001af7988fc1694f8db114ce89a13868ca0b1262843c8ab1f6240000d03329d75044b1e3473882f09a33a0b4d72790493cd638b44bc118c1a790002291fa737ec6944a99c414638d7bcc05a53ccec0f64539023113832282678dd,
0x1b44c96d0b55ef3d4768ef63d1d40019d0506ac480a0338b7c5f0d3625084231888261998900016a7dc65b128b1122268f09eabe57f13b6240018db2221b134000e91d44714d448000474994b1276c648b31b624001890336e29e58a1a5d90254d74ce16b03ca74c229e9e4004587ecc78768ff5ef3d6078001de4108b2ef7ec0008e1208b039c7429a6e2000ce82d35d3534d02408c670480959a0dc53ccde28d2cc9c93c8a49e40009a1386898a000,
0x34b03c4ac0f000c799113e982001f428712a34dfb0ef2093d57bc9f000c6d8f322210fd8001ad62527c141ab120280ce2df17c34e2081e628e0426cc1891135fb297226c480045823a4c97bb0c22b0ac7aa9898200163c7589126cd2b8109a254ce01fb4ab7c698be88313489bf652f27c0009a138b7c699f689a36889ada16ac8190b1d22326c002c78b13483383e23aeba3a9a512a6700f932bc236a078b5895b163a800134270d22df12a34cce1f6,
0xdbb03c004751e051a7aaed5fc4362a0008b0519914e20bc6127d8fc87c2e85e8becc50f80040f1342733db14356b7c69cc189a51a6f0b5285150269840b017a0d40f0011609e1468a5304230b58433040019d81f1d4a30f09eabe57f13b81e001910f121abea7ac750011627b00728cc8a7105e25a4ed8d8d38a2e7062c0f00047624458624000452c74e73cdd727935ec49b882d33b27e078b599d1d53c80029ec8889b201a2368fb49f0011624f89c,
0x89b2e489edd09b27846ad516a9a18900035eb1e79c6d75d145e33149360a0d581ecf6f180019d0cf1d4140391e044cc14f5038f197690d9c8119900d11b4b545aba578c0022c4546444b628cfb08c2d610c510004108b2911f4a71918ba17a2fb31454000c889693b6371467d8468650f800019ba822563cf375d03c19b71628674169aed34b545ac548b0519fb40f0006b41231281f3502343e8a82716f8be1a79ee20c4d28d3785a913834178c204d,
0x88211a7db12001134781132573d576bc6216c708337116abb0479f504e6ade3000520bc89a65978c00085b1c20c4417631d1b5851b88005acbb46d10d640bb4003127ed0f85a9f562400095c54532c480011c65a9e4002748200f41f4ed9e2ca33e58e4142e53ca3581e6382f3126e2f1844c6d8fd350233aeb4634c5f4419f71365c913dba136719169bc2d53420a0006bd6382d75d27e28bc60006b5893c61131b68a1ff9a8eb8230d317d1067dc42,
0x9a13817c133402000789178b65257aaf5000e818612c22ca6586000618c608330c000c8a2131b7ec2d753066740e80000d3644b4e6f8c5292c618f111884000d29a604b0f8001af46cb1d6fa3f4e634cc6cf317c2fc2f40f89a3c089cf55db0f885b1c20cbb0479ab04e7d45ab716e2001792f411c26b2c9a55d84ce1f0009ed03e20c5453303c003f687c2d4fac0f000068c6bc611222aea3c60008d963adf0bc34e798be17ef19893c60013d9894d4,
0x188b817a8000e3346af3f01622cab0d752eade51e83d07c1f676cf09e481931279ac6757558d59a811918b72d540c0269c8704064333eedc9b74661d4d10084a1ae727b228c305e2253ed0500004e0b0e0a060008fd39a0201202b2f6bb7a69853d1de73ab1c61202000d76688b11653b6bae9b828808002010e21d10120a00e02757a0607a0fa68ced0ee1e352b28cf82e53cbc66e2224450943391b63f4d408d7021f02c618bd5910f02273d5900da,
0x9b23686f91cd441155929dd3037a4cc012df02c96b5f08db151e293000805c8ba407a9866c91c404f364c92d414001ce8d61ba37a0609b5568080042e4e477130cd9239434659d64b340e83201000132af201c9a8094e874651a9676eaf820130000710f61f2b0a0210420d0500901597b5dbd39c248130c200fb58f55a5507a0f97ab71619350232317dc5397510d22e19949a02000304612e06e20000d94fdc0211754e408c44dc004ddbac30000c3,
0x7a0f95707d92e3e8959af7984b62cbae209268482e2402001052014053201f30c56436de682dda88040042e3b9a8814833d3192d010004033201ea0279aa4e6c91c9324b500800c2794657293000e7461a614048080023d414a4c1e83e618ac86db715612644c8a294288e8b513a2192c126126e4f3496cd9c27944ef20a0010b9396686e40008e11d890a65b88001aa37dce8c33b13648e5104b744e8aca1a2cc30004c89d73deadeb585c9c8ee1de,
0x4c29e8ef39d58e3094980040201c04eaf07a0f8c6a93cf8fd4232b20b02d05cbabce0965310cb4020013ca93741365d22b293236c969ae0faac0514d408c895498001aa37dbca5b3ab44289d15943459d2000c27944ef3a00010b9392626f2001d5a79a1aa4d590de3bd84d862930009e549d0d749365863cc92e4ad498001983792c9f4a0d40d8600085c9c93140c136300ef0d61bcaad498001742ed0020a0009d100e7c7ea119590b416d3648e6be,
0x5602645137c6e4f36048cc3a9004ed0d35dc8f4ea82d5dc0012fac609a295c04090003306f1d4049005039aa3b434d772ee000dc9013c609a8f5c00a584211a04b7200037dd239d8ef1e47439d0013221720278c7706d6a2d302652fc012df8482d21a81600130bc69900f5ceab2b783312c9d4a4f4a9f800073a3586e8de99e26d55b9d001ad6171dc3bda88658de5647586b01e3b2f180064d52601c04eaf07a0fb3b67e6f3a6d498004e997b5dbd3,
0x198338ef47799c1f60847821f25462c943aa4ed770001a78009dc94820000738e8535030001d45556f293d66a555a52c0d33ab5b2b7e399490240042e65ade4604783bc37a3bcce0fa43c8aae714b0942329552db89f80001bee923cc485323a1ce8004c31e996d0d618aca4b9136e4e75310cb4b341a819d46e40006b8dd3c6979573b304e1182687d3522651939d0010b9bc8bc18032e3c10b3bc9663b0d60ad1d1b90004e8fc20583d07ce75590db,
0x985b92b219890a842aa6e4000d7aee1b23835a9dc4bce44230dd2ec5df1a07d8e1435210cc860fa84201f2e1721b90005596546b2ee00184f28ab35260011fa73526806af561ac559355aeecf8fd4232b216c2e530c7ad7c0f41f2ae0fb1224bb7200e024c68584b232f382624020013a37229c6bc16ee01326a9b900047acb5e602428d1648b9df1971e5b900075c801da05888acb4002ee00e0275783d07ccb5b939d5652646dab0132fc1e6c09,
0x554434baac19c75293d2a03a6fc3eebcabd586b26ab9f712250d16a27ac52d0de5dc0006a8df5dc36555cd014436cec25b4bb4402351355b4583eca16e2de9770004c2fc0f3cd408c3792f490d12fc0002ee1b2380ee25e9a0118510ddc681f5bd5c84b30c0c181f7e0001b93f0565350230db56192c15697559ad4ed0ce920751c781d6e40006a8df5dc364ee2abd6a760675103a940c0eb8f08c5db4e0dd553ac48e508a0c47639e9525e3a99d3f0,
0x3aaaae8825b1b744e8b2ad9421f5b8b7a482001308dd55e1f6e418348398d20800484ce9594d408c36d5864b055a5d566b53b433a481d4040e3d210001aa37db90d93b8aaf5a9d819d440ea50303ae3c23176d3837554eb12394228311d8e7a54978ea674ce8002617e0ac866242a10aa921000032dc86c8e0d6a7712f39108c3771a07d8e14352143004189f1aa2d7e0001562b31acdc80037207a0fa76cf09e4639f82ee565352de0461b6ac04264b,
0x23b3384fb9007d340422ad5dc001d033a1acbb81e83e7e0985d239d238bb8000dd1bcaae6789b7e0000ee9de1c0ce8002421aa37cee1dd85c762880dd721a71770004c2f19c8c70a1ba7c659dc3ba3752100003206ce388610e26d49aee4840f41f4ed9e13c8c72415656f26a04667436d58084c960aa88697558338ea5270414a8df87dd7957ab0d64d573ee244a1a2d44f58a5a1bc9040025e4c23786be89674001b90d91c0772680a24ba119208d5,
0x3c76a04c09000a75d033a1b6ac0420851329401e83e9db3c27938088a97f310d33aa35d2e0469a939016a3d6e32509da500009412fc1488ae42210d33b50072ded4052940003800c41b1174450007574e51088400217202d45004b7e12cb616917414000332de3c63a949e009daa54940234094a0000698d73aae3c0ec09000984660de4b34a8ebd276740017701a03871c430871378cdb90d91c1ad4ee1dd1acaac6e9d5a203712d513a2d2848e477,
0xac5586af44c0fa89d770004a0344698d53cf6f2f69d456149f25d2a043a2309a584a00001f1e59d73dd2823d5dc9793c8c5a1a7512cd03a0c94000046bdc965bd07d416bb80003e9d758b09ba00333b2b0d95075578e386a10881463647a069e686a2809b419322500009d120aee5656f12801a039350231c710c21c4da9367436d58084c970241f38088a9724866248200204a5f88b050ed69a3f4cfa2140900007814e5b828000660db1bcaccebeb5,
0x132e766707d3cc97c26cd37008c02c4103080852c5c46180001d03b07a0f86f4eb9ef56d4ecd309b988698d73aa1312e0469a93910093b4832513cb9d000e91ce91c674000f2a79a1ace95930c6180013cb3aa1ac319d00067409cf1db218e35d5589b4b217a1233a000754680d63bc979573b308c1343e8e04642104c9bd81a20d9d00003206c161d5bedaa92803086075012aeec963446aab04a0000f18c51a07526a5bc04a11a93e4ba549653204d,
0x46407c2d17048200120807013abc1e83e9db3c279279a1a9418601a0380c0c52ee674aca6a0463cc62426c303a940e830db4b035d2e18a0003546f9d54b744289d159434599d000ac5946b0d5e5dcaca690d51be77412aab13226d1404d0b46117700091221c4406a5dc000f2c303a940d9d6513147557718a00007a8818a3140012cd06a1a4722447a674002b165176758426d5e31411a2607d3842675e18a0006353cba0618ce9594991b6ac042085,
0x8b31ea3c9178120011122d106e90002ee723a864bb0c9a47900fb9d12edfa678dd65abb8002ab1accb713e28c6a8b5ce8005dda864bb0c9a4ce84db7e99e2f996aee000aac6b32d38e21843b3e6e4300ff33a0000b725a32dc01b23d0f991ecb40012b29d1e98600065abb955bf01368005fccf5dc0006b5b203e8005fe5b3e8319302ee0005d4bb02d2e37b82fa5037a2344ba2b4f200043890d94940000190365da691c710c21c4db721c07ddf5084,
0x9a6135190849a0381b923d0008f5b8c974a08f40008d12e26519237456169770005563592830c31cce9ce81f3c894000200766134702329a0289280006f48f416dee4a06f4468974568f40001903701dbd37e10c21c4bb721c0eba680843c88c80f85a3069e4002414f20680e4d238e2184389755635a6986c6e4381190847d4904002795dc17c343a412e2651932d7230253c800d4325d861c77d13486eb2d65a000c83b40d8302694e204996c95946,
0x557127da6409a44f6ec100009a52084d4a0dc67dedd22702400046306e753cbae0009052837173a136719145caba483290220e740044767424cdf39d0003e47d2eb6e200196ae12284594bb3a0004088229765a0005164b03a6fd3c8005c6b99751084a00008e448818a6520800d41abf2f6bb7a69551e8003159f1fa8465642d05b0b955c1f530a3d00e0275783d07cde80e67031a1612c8cb4c4628002744820f41f2ee5563593ca3d038df843087,
0x73a0002318388e1367192c2752d09aa901ec45598c470007792081931c71c2f08610e26e08451884340eaad50fa941b8c4c986b9c83290221040003e64821f6048d03aa941d737189938c26cfb227b76288002584ea59cb422ccc76744c000906084421a07556a82a0fa76c652503a899026b7140e24d9d4100010266f1479c61360a046d7088aaf561ac75976fb47dbaa54894420008ca23e4b8280003ebae813024003e64821f5283ae6e3024681d5,
0x8dae1b6cdc1264c258c420004f8a7ae790e45a0a0006f824c512346ec11b5c5d330b3326e05e26136a080004c89a6f73ae00030c622714829b60801a31c71c43087136179d74091a07556a87d4a0dc5ce84682934e4039d000dc623cfb1e044e7aedd09b38c9d32582800204c429a737826c1408dae11155eac358eb2edf9f7b754a912812000f2cce4821f6048d03aa941d7371898eb8004fb2404e65a2501e1b3992c4c000004c1aac4f3a4dcead5
]
private def chunks_g0_11 : List Nat := [
0x9ada9a40000440cc9594228d21da448421b84949292000756040283c7020001dd95c308669d403e090f2410000794f34ce0360703e82d810f84628cfd6733c4309b4a1050199da1a5041f080037d92c49ee090e4108b2e18280009a14e90e459a14100010404309b7c2304690d43b40cf259be1267920a3e100133f001dd3bc334ea3ae09b04208000dc094243c145c44120a0003ba77a7b58e9ee335781d475c13520a50820219f0c42828f84004e4,
0x1f4dfa50126dc59d410000119318550b0dbe0480069135204846182fcc0c8243a90404dc140fb378a32ea5c642086c826900020d25025651a4391329ca5c2685a309050001bb6f8288499c4067378f1ada1924f2415b39030400040831c71f7208610e26d3685e81302400019034090ea1dd3bc33604000037022080c11a4350ee4cf10c26ced348842b68423800ccdb41402d3c6d200007d58eb7d28087524638f201f050751b88cd37c24f62b3a,
0xfa940a34871e13d598b36276da0002df6f8210440cf1b075536828a20a48c705e6d10866f0463101351455eac358eb2edf9f76cd4aa920001f449a20456da00f046104dd826b746d0000121d488545689a926d024e6f08d28cba896ae6dbea48000580bc621334e209a325494cd5240016a8936d01602f18846f0543344200077a040c81b0638ea4cf03e2184389b9a6136084219bc11899066444e92af5610bd58eb2c7c8f7b748ab271deb8c84c14,
0xdbaa5489376000941b4368000dc67d91366428b6e84d460da0002e55d0ba488b3200071dbe3e9048220678d8810304dd8939bc519752d5c6cb9876cf5210cc9988000360720a0c15242184389b6d063998c2108cdd8141880cd04c67eb31a4078ed292000757258d25b4dd80007d4a0dd81441009a168df89331011a7241218acc59880025a4ed721065c3b388b331662000df1d56e224c628cfd6607d9d04d812621bb000048984ea6b34e2320eaad5,
0x5ce9c4000c3188340ea82c3ba094ef3760009c5492df4e2000f1827060cc4430871366f43ea50690b5c60ad8662000498a26644088a2e169000211cdf1444f598c2508d206415b3662000618c43bc525a3347b66cc4000c11852b9490004e89072f3d34c2e75f0b485253502333110c21c4db767e6090ea6b31909b56a87d4a0da0a34870bc44d178846649d00040831c6bf7226d73b3502f3680fb3796a8c5d678b42686626488aaf561ac75963e6df,
0x30c621dd3bc068a5025652752184ce0fad0c878ef5cccc4001e566231cea5276ec9c443087136df26a0467a6f8668084384078113f36d86f4180664c861ee42710000841298d37a708160a29c17a35605e7c20003eb9d9a138012a2f31bab02f3d30000714918d4dc179be4d0144e74de81e386df00007d4a0d21ce8000432d6700a23861f5283486f800169adf8470966fa7110822060d2c1274a93204d38407810866450208ee9496d823575910,
0xbc11e671bd04e122680a2386078ea18409a31d1904674a11c0004818e7500f1c3145380a61338f64e1723301f0120001e4090288e181e308137128d19ba4dca12e30900027014c5d53902312b3121367d912dba1200007d4989b9cead69a13801b84308e1216b94c18b390ea046a055d71c36808e000618c41aa7541382c3bb34c2684e3bc068129d48613383eb9d9c0941b894d5c8bac9c114530138004239be28a999d504e0b09c3315be36d6e331,
0x9be4e0a532322ac34270005ad1046d6ec5344e0a54b409000039880102804c564d47a0f41f4ed9e13c920cf44e801c04e76cfc98938b311362184384e08f350231e6090a48894d0144709d28c73a8078113f36d819b573713ba61ee44e39f76ce4514908e0001383037aa480011231a6f41382cbd06242685e0cc88aaf561ac75976ecfb21244d71912000068128303a90c0890000fa5d5ce83d9a08be0c0c73a8da01285e31a1200001b038a48c6a6e,
0x17213a118bc48662423184b90ed42400017c2fc69cd309add42704e0007e52f18a17d6c9314df1964e12c8559b6628000b41742ecfccd309add4270d11a690c890008821394d1382952d0270002805362acb4270138001ac46cf3047cce16a1388918a090b7a6f94acac3027285e3099882400017c2fc69848090000fca5e08c2f45f2621969811f18a0002e6d91f95ac2f05f0cb4b2169301120000040d0251682e85da2a94e7e5f007133e120478d3,
0x17c2fd004411a644a268f02273d4270995e442d8e1065d84404698a16a7d41398908d3908bce01788d0269843f6078270001728fd39a594c232d310be17e801050001682e85dcf6414b7c69c41225134781139ea1384caf2216c70832ec220234c50b53ea09cc48469c845e700bc468134c21fb03c80400189528134c48005aec746d18a000c4a079af224000781139eabb4270001162304e99d04e0b2ea46dd6fb98d2c3e3381205189499c2d48918a,
0x4153ef7145b2925299184500068c10cd01783016e20117c804000ba17662a20a01040096680bc30e82a7dee28b65259194a3140002d05e83e8280018d34710410cd01b4b70699f51972882f201402000c345082338ca19490ad155008007562d534ba6d700802698d346086680bc19661a6e85e263368c50001682e53b18900011915a340ab7b81285a30c4480023647e9ccc685e09cb1f608b416cb113b04645678c1399d11a138004f39ec805052df,
0xd424d1084c0005ea9ddb5a7864c19d3e2242b0ea1d518ab11e4830b8861c003b8a7e44800178304d96da83206e294bd56a3015a42d19131e0d8270009902b0241702f0d641b8933666d68ad132e20bc26000a0d421dbd0aa16120005426ac11c002390020127bd5b5e13ac2283a07613023a9d0f21e943807013abe7683d07d3bf5286a482ca326e7c0901385188911575236eb735d9844a43e058448c4cd43149d90083004b3405e0c05b82f8c3c41,
0x4533242603d0be1a0bd36113d5d2bb84e3a8756bc0c63140d500d06a1064426000b700c8ed0b14f0628000ac1742eebc04855e80532e0e18e758270000986281f4ed09d3c2791d43aa3151f02f06a6581999710a654260002f4155b00936cc1a81b88610e829d60cb199aa11f0001aabd5050003148042ad062e2d868409e06a644c50002e0d801b8933666d417d152e344d008002f013824059b700c8c018a000130c383e09c0bc1a99713c295b0855,
0xaed5d0c99945240cdc78462fe5da7206229f160a9c6021cb907167d4e80012182f06a65d388002e2e40665765af5d0421933280c01999548600114cc9d028f83e8acad489a645690aa5c4178353226581988532a8f80004847d57ab0d627295b6b656942e208c88352e344e8abb8a2f459208004521f5130464028f800178a0c122845b806e648c50002de5d5aeb67a0c12041083a10648c883506c64e8ad13b700e1c11725681380007c0fd71f6d046,
0x50e0bc1a991a11419ca29406e5c03826215e2c5309480002baf229d0007acf68c5528000b8b9815e2c2bb5745249882e8702ece501be8c3daa1c0007d4e80bc1a997104296640ad15c86c234df290d7c1bce184a7ac6a9480005e9cc0b0aed5d0c98332fe15831394d18333542171048b13a000159410ea1d59917904108318a8293887d4e80bc1a991a1066dc7d0608d3527268615e3304699329f160a994428cc607da9169840d388002e2e43268af,
0x127352720379a02ca7094f662001623c9061711890004533243e8ac3aa898232f59a80dcbdb661268842aaf5000355fbaf5000120c3d5eac3589ca56dad95a4c90372f74ee9e112a7c61c0022145332675d670fb3b328a26ad33b6b656d3a93c8e48359e061cc38002f06081bd6a3255a5768002f2d9e68d8aa0c122840b1164648d3882106988c883506c2b0c11933aa34667838705acc2c09746213616a87000138c524153a8f93894843a20841a35,
0x6add84108332265d0508d3260cdb44d408c5f4cc0849c052ca2c586620001b97d3ba1186a36809b2f5b40004f47741903779a35670998297383413760002c0594206ea000bd4ce15e2c2bb5743266a4198821065fc26a40060829b437a08c6604217d9c052e2c4fbaca3a1b600005a0dc22ba59ec11a7214f2f71623005f1f645548c8a206da00007d6620bc1abc910465d988002f5572af576ac35d0c9d620665fd8904d10420cca0309981811620a,
0x30f6e14e83206e64a845063305c02368211ca1c569d63b4318652d650e000eae9950e00024187992e52b6d6cad285c41191458192fbb95af00d8c9d74aee61c004eba7358b40d61abc8851484c0fb84c49a2608c17cb80376c35d2bbd7836a730189870005201f2875dada0c3af5abd58598b764c22c459262290000578b04c4dd8000ad15c989b600015958cea1d518acc598800ad55a4c90372f61542b576ae864c1997d05e5fdb4000662db1ba82f,
0x1695fec0093b02d981b9ca2900012097809cac9fa8b416daf9574c90d01f441a3509c0003e6da9936d45a17a06cd875b09e174ef0270000985201e84e30ea1d4ea3e4e2cc4ea0ad72941a8419206eda0ec05d4e887441a350980013a02f06a644f68a51a0b4d3a000662761ca83206e17c325763255d0cc37c0fa874418915ac330672d56620010da31104df0000c518ccc417a940647b1988002f49d02fa1daec20dcb5740606519880047c9c538800,
0x18c0dabbd743285ca4f25f1989702317039c0c4c3800ac5586af2214535a6b656d3ac23c49a2608c17cb80376c35d2bbd7836aa8c189870005bcbab5d6cf3468304810420e8464d162645e003506c61edc0382908f9e0d15a26e54a400018c354ff8cc4be1582d17247c000ca382a2aad0b951330e0005663009c0e1c1392568520005f3c607fc27000d0213326e7c0905e5dd84e07c521590b4172e52b6d6cad2984c9037196e68260000f888514cc9,
0x77e314632717880dd3a082106a1dc784657a30dc9a710000bc1817a3295d2bb2870008a538bc40640dde108557a30c6a2bc13ee4c232264e800042088a22f0819e243c80bc1817132944e8aa710016e01903747c2b0569d63b4319e0d74aece55208003a87574b8c64aa2bced23e000120c3a01abd586b1394adb5b2b499c1046441a971a27455dc517a2c61c0022145223d130464028040017830ee5264d6dad95a4ce08210664516064beee56bc6b3,
0xac4e52b6d6cad26704119106a5c689d1577145e8b1480005e138b949935b6b656933820841991458192fbb95b139e063036b11614ca17239d2781897008c97138800ac5586af2214535fec058171a23c4a0ba77689ada9713920d93880030ea7520a719929d198d06a106704108350ea501919106a5c42b17f30e001988372e0119be08350ee5862b9578344e8ab310006750ba1b11adf0003c4528a1c4189542ecc4003947814aa962740002b0ea1d5,
0x9142326a9d32461c178352e6154c8a711582b5cdcc972a209ad0991374ccc38003aae466408510c34e99a710016e01c1871582b5cdcc9402e65389481046441b19313345689b95a6661c002716b4e544c89ba669c4000550c95d92ed740ba6a81b1904e20033c67a3b2804001d5723320a40d336020cca099a6661c00087136650a40000985201e83e9db3bcce19da11456835132f25e8bc17b11a2381783232a1300014830f9373e0484e2806af561,
0xd7c0d9ca8d6104ef0eb000314df2dc29d0640dccc0991448f8569d63b4318652d6314000241122e2df264b9472b5b6bc56caef5a6ba1936b20d8411916f80029dd3c2254f889000ac584f28d61abcd82bfd80b02750eb1c96f8e98cd0362e37de9dd3c77099069b7c0000dee7b3106cef81899311a659d30003acdf0190373340d8cc5f711c991dc0d36f80019883635592c4dd743755d84ad77d1c762bc37c0005e9b2093aec6ceba3310005bcbad06,
0x1a9390a7a575be2184389b29065c3e9535c88f8364bd0be1a1d223e0003ec872995c838b3eae40005c5c80af1995daba1930665fc3137c0fa90c442d7486000d924006020841b8f08c5d91f34c9a630e7214f2a63ec872995c838b3eb7c000524a81528b2ba9a60e8698002718c39c853ca9aebd2a38b3ea3e0013a4241122f40d4ed4c97295b6b65693240dcbd99107c209ac9da00158b289d7ac357ac0b60b015fced000c9b9f08917a564eec5a4c9,
0x1a8358ffa3e000200409873ac628ed29d47d32521d06a106481bb683b0165be02f06a644ee8829902b54a0d21ace5c19993136b4ceb00072890c178355280c81b970324119cb198132314638c874c65c4135b4860003e8905aae9800398d183312188350ea501bb9608c5c1218006b2d73542430002b0ea1d59903146324305e0d51f56a6d15a4c90370b2644ee88518279019ccd47c000bd17f0675d8c9d746f80012182f06ae3c2317006e774608c3,
0xb11624e583337090c0009d14ed85dc1a0abc0c81bd612e1588236974ec7600003aa094e6b92433b157ab0d62728e56b6d8931428eb65881155a6c299206e318ca2b1062336f318a000d81b08991375fec2d80b11606c49a23a80c8d20953b1a38ec00013a29db0bc134157b5983206f584b856208da5d2f2430005bcbad0609142326a9d338f011f02f06a5cc2a9911053245636113a9c51f00033d6e043087136520c8bc106c0e0c90a732628d5ee24,
0x3a831529b8f1a6a1f36a410001208917a05e0d4ec2411335d33e577af0e56b1561abcd80e583311a654ec00033ad86af082ac267eb1394aff602c0a41000760ed0a34835d2bbd783aae56b1561abcd82b4d6cada7245d1d8000675b0bc1104f14690d65609040009d14ed85e088b3400c81bbc51a4358e81d800062b26a41314000241122e262b3e1d8487325ca395adb5b2b499c33c64b3c0822906441b03139c628000b4ac4acab08a3abcd844dd85,
0x3abacd3a03632791c4c89b99e2bdbe85a46811a0e07d82e9d0001914828f93a000732e6c58a430002b0eb241000208431b047c0013d1de184311639d60007591f18a3b19354ea4113226e8ad132e20bd219d5158e54c50004862b056aba4e8319218003a8efd218c6110f08193c4486000cebc14ec0dd208462e05d81ad2aa58155b08823229040052bcaaa1d218ac4e8314f6a76000750628c6c48f08199e4486001208ac15b9b53a0c550ee5920800,
0x9c853ca9ae45395c342c8a1cec35898fe662001be091127338578b0198d32718d69c853ca9a9c5d7a16450e761ac4c7f3bc001340580b299c1f5be0d69c853ca91538bf21d758e86f800271ea92925492829b6243a0754876f80018730f1fac48001a96241f53b000224768bde7c06eac8c90b4ad2e52b656d3b4000bc981a0c1228464d3249d0178352fd6dc2a8582f60e0c804d4ec2644da344e8000ca36199620d20b9b1632d93b00030490c1c0ac,
0x9c0304618d429735023423d5021cd9240abd586b1cfb29b5947430dd4d308a829c5423f5890001602c8f34ce0fa30d184e308c524a825062452e438e8624000d9cd01062c0591e699ca1c3e8c32fa11a719492a0941890e81d521da6000534c487da9b6240001bb316c02084199450e5f4c88466f8210ca87d99c2bc580cc69938c6b44b9c854f42c8a5d639d86b131fccc40050266220841d673295a54397dad811ab73bc70134c420931a835a670b0,
0x66238a060e45fe54c7db2e3ac001721916c0209720006987766808411024c618d43293367204d29e54d7229cd0b228a230d6263f972000160334edb4c10a6543e8905b6d30001970fa24210cde186510a32db662246228e861cc4a61953536a907f34c000b8ea0b31000a69870fb214a91890002f45fd3b062662648cc0a210ac4a698c1187114f34d408c2c2702300fa6caaf240107586b194b9f6536b28e861ba9a610f9538a847ea76000d3189427,
0x65c3e890328b902317c09b34c608c361d378584e02965367db0dd4d3087ca9c5423f572000288514a345f984a687db0e001350618c49a6135724599bc2c27014b29b30d4c8fb5c8000a214528ca69873129863f14daa41fcb900017b2fa11a9dd3ea80758cc0a29a1350580c3188b9042bc90fb378a33311c5030722ff1f63f1971d6000090cbc450fa6466f090288519988e8818c39894c31f8a6d520fe5c8001723c94f47583e9dd1603366f146,
0x1002068898a2f26040680f3262668adb7a266583ea320b4bb81e9723ac00008011334628004e99d6130c503d07d3b4eb4efd4a672845062f25e19464d3b0130000801029d176b683b5934eb099a2b44cbd83206e660eb0003260cceb3764c22c4592623ac000561d43aa3146327605e0d4eb037324660512e410a9e920bc90faf34620d561d378584e02965354cb4e1f2c34eb000288514a329a61ac38760fc65cc38002ea5fe391870001e43ed7fb0d,
0x15714397d0e0bb6c091272932916d62ac357846b625da0014eae4158e3772422860bb400394528b900003d07d572b39783b0274c98a33b4a1d3b1122f40d5b0d5eac222eb13943235a6b656d3b000326a7406a9d9ca36cc498b8f22760002b12088914cfcf722b957689c268c673c9d8005f2482e61bb2740002b2f9e303ce9040008a12cd80ed0003246285189412c660192872f74ec8953cc9a5f4234d46f40d51904db38aed5c8d618ce78ec000,
0x482dd9cc8b14c2d300008914cd842b227662000bd2740ab8ad768003b05c0232ed13a29cc98a33b4cc5a61122f4035dc361abd586b139472c314ec000c9aa758900d5717c920abd728e63120af1ac7fda600050ec48891716c20d445d5eac3589ca191aff602c0b31001935870ac71ae3f17312000e51cb62e61c000c919aab828ebf9da128662c00325dac388917101b605ca17b0e158ab0d5e45a235b12ed0016af26a9d71b890ff5e101a2be6730e,
0x69c001b0ccb6d00e0455aba8b91e0f3bc0000f41f17b070da04da3409a6401aa4315933c58bb43c6361be000328d844536800064c4c89b5c20f5a60ac15ae55cdd3369c001c73911a74cda60004688dc2d2e1000040089d8a0c1228464d32427453993146cc4c8b4c53aae15e8d21a8359709ff1827f0191f23b00001ad022e25da820550ad41a66cdda100c8331b39a017446141286a86319005c2bbf4a8ed5c20001d83d07cbb4068353040c8ca8a1,
0x4701c12ea760000f41f17850e9d01abbc4ec2604f1974e8000490a4322ef000193131454cb51301a5e9a700032466abfe813b42484a5803308a41955e1128d6b09d8b02e52b11d8001935baa41ccb998b81d8000758ec17930203407d060914232697eb6e1542c34e13a29cc9b6199622c463683220d5be29d2e41695e8d21a8359350debc20e0ff9d60000f41f17b4860e120b7c00064b26b4e146df0b905a464298c883577826da60ac15ae555d653,
0xbae693b00007a0f976a7413027a8a991a265ec19035b5a6002d23108c63d3a0004420d4c1032300159b0ccb11222b4ba416ec9853a000322ef198a21000761a76813b49d08917a01a9d8b80466255d2bbd7872b58ab0d5e4428a44a1d8000d86af561ac4e51cb6316240001e83eab959cbc17b0640d5de195130d8444d5eac3588c8b94adb5a6b62760019353a17053a1193b09813d4568997a482035ca3959983153a000624034b8df20cc905ca62e,
0x16469c2a85810420cc883570482ae3a74070df0b905a482e54688d53d07fd2f8cc3ac002f0de6c609d0001920705eed5de1bcc0f86138e9ca54e7220a414000080113b141824508c9a649a76814e8a753b00d6254568989e3225c82d0357822b1208a857afccec00072b7981967872fa5c6961178200110b3106ac48455cd064d8576b1200029198b31000906f30325db32f2d6783d8c48000550ac5f1768002e25daf90550ac198bf83246228520a38
]
private def chunks_g0_12 : List Nat := [
0x4ec0004e8a314e6500b8182f00f4d9889abd585051122f4036b1394a34b9066a0a0019354eab857a350f904e414000c919aaffa04ed092129600cc01402a828ec03d07c5e00b9942f7456899d8000ef6c09c972830d05000c9aa74ec00d5c82b105017bc3890612bb49e36cec00032866c4488d6c411a6a0c31887e15d8d03ed891278db414000bd3646f5338448af160198cd8179a6378ff1d8000758ec17930203407b679a341824508c9a5fadb8b1,
0x46a20d0f03d5c2268c881699e828000995dc0f5190590b48794eddc028060cc8889c0514a6459414000bc810022761a76813b49d8bc03d414f05891122f4035f0e7c3a47385b1d800131ab3bd3728e56b6d6ccf031ab499102a735f0800be78c0e93d30019354eb12624000448a6452f040031201a9d00a0183294568999912485c422bdbacdf027395cb47c18900015e2c52ab7c0005e8325764595d04a1940313385784ebeac480001602e6504f19b,
0x362f04c8816114e080c27441400051bdd7ee26d890140306c045199624001b0b68030224452747ee0000b0173222990f2320b39b4bd814332f740003d07d3b4bdcefd4a062794f47ba48892dd98b2298c8816486311d1bb41aa90c0019332c25df0899134646688161622c95b2bc7d133c1e8841b63306721f0b49adf08005c20f54eb7c56cae98903818c329caadf746311f080015adf1be00056cae8630ca3ecc48006813266583e8974146c6688b1,
0x302034bf0550b0c494ea2113a278c88166ce231c10184e8130002217ee0591080007a0f8bd818624274d888a704c48000117baa75be3317826440a8167c203576c08cae138541ff57a304270003d07c1ca8c6810000bd17f0acf840009d14e8859881502cae15e8d21ac7f1988000200f41f3121302744f19102a05ad69800b463c232317ba0011081502c6080c1806d01598900001e042c52430006480701130203cbf5b70aa161053e1486a75be312,
0x6622d05cb941969857a80039474064b310000dcbdd87b12cc563adf1783026684d3980c45f22116a5f4234e429e54d7a8fb21ca658e40c5ea0005b0e039888418b31000a7191af58b639da1b491fcbd4000bf1b0b11890001d0405a4af5000735620bc4420032684e53adf0ec20a5781d73b84e0001d83c21d4140003c87a578760000710e41cd149d60000fa7684e9dfa96793bf09c000388735ea1380004c3ac90e751d8a0c1228464d414d3b4084e,
0x88512e74d5288400033c47896002a1442aa31080054408f51c22c4700150aa7c42000bc11cc3e0003869342d0002a67fc140001c6900710001d27e4130001d2904120000f27cc100013a675c0f0013a6754090013e11ca390014751cc0800072ec4d872f45ec1783739c7485b3f7000d245a8b658cb685e3dd000735e48bc6920017aad75bd3427003716a2d9890cf297350231cc0605367d97c09ad0f534c21f2a71508fd5ea0018e3431d0d0c002f5,
0xab921000502acf2000050fae51f800502afb1e00050fb071dc000398980e400542a9d542288008991462a4758ed7062600089913628475b571340004788f10a3b045b351d8005428eb35a3a80008f12e210458133ba3b00008f11e25c638853a422de78ea00023c4b88411604e1f9dd1b40044788555e2100008f10a31845aad1080004788555022c6300011e258039d31500004789600a74c5100011e258068a000023c4b00b134004f689601226000,
0xa4e0027b51d9d8116930009ec010008456074800040f003474000019ec004000049ec010004f69ef3dc004f6a39470004f6ab745000502a0740c00502a4f44000502acd41c00502af93040050fa212e40050fa632d40050fa712d00050fae32cc0050fb0526c004470721301d03b3ad1e0000458980e41d03b9ed40a87c778f11fa4048491f26e514a4098130004f69f12c400502a092900050fa23288004f6a3b27c00502a5126c0050fa7323c004f6,
0x9a62f57a80006e5f5cd4d008c1e85a4219c82d4a79537922e98c1cf2a5238002f5a5723817830346256670b55aebd40048e35c0d69707a12b4e298a3591c000e69cf5882f69c00016a2d8e54d49bc1a4629462f85f426cc228ad1353531000b5e684e016a5166f52e0000dcbeb9a9a01184a8b4464b1c268ba9c853dd915291ca7342c8e001509ee82f0600f2670b52f4b1060587b12732958000ee1e17aaf50013da8ed2608b3ba940009ed482a3845,
0x1c439c742f4a5c001afe7708cd6cc48303947416fb1218c732958009db5081e83e9dfa94ce19dad36159467c11a2397ad6badb4ace5d89b0e5ec190377ee728c4846300168c7af50000cea103b7c20d8e4d2b12825a9702f3040dcd10793946242c235a5600287d42b90bb5ee83b2f79f01b9ca1ac99a9700091c0bcc15d606eb105b1caa5600176d3816c5ec1b9ca91c000bc3f7066bd44a0963460c0da0897bb23b30835d961191904d9a82d9e49cd,
0xa8273c5d38fa880005a8c85ab504002dfa6223695d400006801b9ca3a0cc56b0c6a62000475423446d2c282f0605c6c3d893982fc6c2d771a3369580033b322a167711a23ac29a24422510f35c08cd6c17a210014ac1bd2e4428840002f0605eac3d893982ec601eba5c001ad84643c1e110ae41682e85dadfc282d67214f19e730a9d2e1f64394cb4322d2fd10800178301108b516c7456fce417c53c67953a5c3ec87299d24d0c8b30f44200191e95,
0x578d7c2335b05e0c0b8d87b12a8d51800a859f110be1a0d510ce0740eb3245a19e05e0d57699f10ad8c2c85a6cc0dce51d06623193322100142685d400e93245a1ca06e680473660b2d8ea200033b3233b88e3440bc1a9c95da2e85e8be72ab706b54000151510a210001e90520a000886a20740ea1da648b43a40de389a011b5004a36436a0bd10800338d803a5450008843a0750ed3245a5401242504b1a26c80d8179b411a6801b97008c728e80c6,
0xb1232465d872f40d4d289a4aa34d5d04e000236812a32e361ec49d5ab55673b9a4d1e6fe975450019f0e5d89b0e5c55188d12f9ecce0749922d01783534a268e70c53938fea20005461d23882f36aa8c006773480bc1a9a53586d444aa300150910d447c34195199c0eaf02acd5a3aa6781a8c678467c42a2100142551d0bab2752ad2a300151551d59ab4750ea8c518cf08471a006e5c0231d01aa94ea200033aefea167711a239e15853442f1e2037,
0x780258449a606872f1f8cf1a677c5fcd50b08c026ad8cad05de000046cb1c5fab439834dda3c00005f8d5d42b6e0e82a8580f25ec1c4255c22504b4219aa35de48bf6280005a0b9736bd4002210f4254d19ab9a22e4e5031442002815429488841798034541ad6b140b41e684cd1a162e5c08363940c4d18969a4884001ab3696dd76879468b842685a128225eec234cd09c6a221001508272f541488419033341616a23c4a8a6703ad598e2f02ad1d5,
0x33b322a1677a1396446d0bb0a72aa022105e0c5ee9ccb138fec39c906c5c82f3c05bf3544b2210002f869bb4569235e0000b6e8784a1ac5be0d05f1c944200276d4207a0fa77ea533867684b28cb39373e2f511b42ce531405e88418bc00f01ea68895b9105d63bc134c0d8e58d375e6980031405e0c5e00770f227268c1758e25ae41a606872c69baf78000023bdd074730688d33d0b685a8ba3920d1d785a46411a0bc170002ec5f9e87ba001154cf,
0x2e61542c361132d305d0bb39273c5a8c54ca88400509a1672aa254505ed9418d4b6c2154321a11202596fa250ba6401b1cb1a6e445dbb4a880004688ea85616a434c1742ece49cc068f00b905ea66ed2a58000aa159125480002ece6589b0ef01e00002e61542c36111a238da8386982ece63b41a74cea28009933a68104782e0bc1886a344d94470925bed842a9a11201911285d3200d8e58cf1a6e445d9d1cacb5ea20005dad844688e36905c0019c,
0x7922f669ce3292540d32905363ecd2000d0ad11a28fd34c000d260084632cf09ea1746900042785134e718cb1be524a845b66254a443221d06900054209c5e4c0d0634c828d264d53adf0ec3670e8d74270004426903ad59ab475138d0ba126781a99f348000ce19d77f3aea16774154272c88da17616a05443920d41b3c33482fde003835e2504b204b90224b9548348000e63c01a67a5e000017a2f95d5440019f17aa210e81d5b3cc9a8867817835,
0x5b636938a9b6443a2063441c83f99b8bd54934c26a710008853890821a43988a71000d11a1a710003f08c29a442000d283729652c001cd39ef245ea040002d45b3319c0514a594d910a658c0fb296000bd17f09b61ec4e20348e505a1ca06ee84d18304c780269ce3292540a947d4081dc3c4d06922d6441038b6690004ce16ad24d32040006903b9b799d6a41808c16a32ce6bc917b34e719492a06994829b1f6690006cc3481e0d183099c2d4659cd,
0xb6a696971ac0665fc311a37882f1e11a30019f0d18b5692b5cd180073068c5a1a30002d465ad7348001cc0ba9c6524a8152910c59910e834600276d4207a0fa77ea53386744c09d13d5a6c2b28cf8238a5d6bada68cd20320665ece5d89b0e52c001a43456b43ba310b08a4462383480001783536823365c8e0b02511a9a40005e9f0833b0e72ec49a30005e1fb8333480bc1a9b411868f65a0408c2d45b14b0f10826f14428d0c9388c81b098ca5800,
0x214cf88e1254c55180033c67c1a99f0006d0dc02f4e2000b8b64a84c0e9d9a5ab4e40ea1d5a7f4f4d00372ec31c6584657834d299a50002cc5a2717c2d80479a534a0001903334072e9ed3f4e200264d427c2d804a53113a89ac285f0c023ac3db5369626958303982ed31b903486940019c33b322a16771302744f08e43b5a6c2894436118d1a043440d4d2d4478a68c00032066a8d020003440bc1a9a506e5c1020b6ad75b4e51a50005c4bb037,
0x2f07103ca357837cd5f0d90b0e5938800182359ca3955da810001cb39c748681d50013cb194f49ea6940067c39c7485b1a30013aea9e3d09c1380064d33f3b54eb7c414af03ae7734400277ea577f3c8cf800a8452d051a30e81d6accc934a810d155a3a8756b68c518cf084299fad35ace682f8e20dde18d32e01192994b0002cc5a1a23440001920413068102000546689b1a7105e0d44c0a1340d841b9ca3a0159b008f18c5c02354139e2e9c79a2,
0x728e7861bc2000788f20d07800005636c77e00138979302cc40697eb6e1542c17b546ca1a20770f26ac502356920011a2e109ac51a18c11849c06dabb114258d3a2a0f4d1000395736355a18009a93901c14c3200d58a1a76ca1e8449528bec5000649cb26a9988006282344836f628000e59ce19e342194259a21e594000cf8bd4e59ce16a33e1087784aa8c000113506bf3080d1242504b1a33ab890e52710646081a9c9b383715da71000810e4835,
0xca62ed36b490006a0d7b5f09811b30a0a01a2484a096346756db9746b6236a2624b907241a9c47280c9e9889366d100054207a0f98a0740ea1d835314000d2726bbf6ea5e4c0b3101a5fadb8550b05ede1b14688f018a0000ee1e4d58a046af0c002345c21358a314000044d41af79b98406892128259e06247861e5e0b75482dd9312c5162dd4003c308c5f4191c44080d4be04d78534e0b8897860011937e06a135e10562f60c9024d382e225e1800,
0x6c01682f3e14e03546d9ccd8a3326e9c928250e4914a54240088b0b282000611702ec5dc2d3770651c41a9c919433362c1e00072a6a046194333069746c4241b06c5818002646776899354eb7c578d100034401c044b79756625cedba1e0aa160b905a6eabd5e25446862ede28387d40d4dd1c614d7cc45344000726d90cc4cafa8001cc768355e2800396738683c40006060f4e4bb22f05eb49940af45314cb980d5f50ca392dd40067c3967385a8d1,
0x2e76dc2a8582e4d842d0996982e85da276eaf11f50353615144a1c72820026a3756ea0000894101ad91858c3189030e603036071c4a1410003406ae9d818000bd1ca3a5326a10c2b4e0c8d9c71061616c39ccb12c2c001a33aa3046140c282215e9abd1bec2c231746c4241b02b71989b42f1410005c0bb1770bc9b4661c956e2481a9c76160020f0462e8d89859b06c05041a9c919433362941000234483615738dc6aeb8616000bd3640c019847e2a,
0x662034b98550b05c82d2137d4f0cd41af12cd10003c46eafa800213cf8feea20ca1b6e6c5d9f47680d41c1ba38c229e1800396738628cf5be25969b75000044d41afcc20344909412c68ceacd724648aa243d533a57121c906af7615b440015081e83e688044d41af4e39366be6112848c914580f21e90a2710005e4c080d2fc161e1a140f01e8d389546ad100000f0206058a000a8490d8a20a6881d03acc92839354eb7c578504001412de5d5b380d,
0x786811ff0aa156b16470003ab079a23c3408ffa718b728f37a95800112271b0cf4000af9700b9924001192330d25f0be83291c000268614208544e47d000848268612f60c8e203583cefde6bc0786f0a0b8899a6812158003aad11e19c9409078000ca1983396dbc3000728e80ca688000078102f4184a08750ee1e4d6a7100084833dc9d7e504005423ac1398a141a929c43a0750ed532a686a09c00138cc8cee829a264d53adf15e271000d10b7975,
0x78672a470002f15aee456da6352dfde53c61538000b31707a6a580009a1ae87d403916c81c1d578672aa280006a5e2a056ba80001dfbcb1562c45924c796002b6d31a80350609e8a80001ff4e316e51e6f540000739d78cfa620010954209a1af5f87a34e6ac4a88d354d8665a111134b81adb2c7f34e970002f133c2c0cf1a6351ff1ee74e2ce970000c2195090774654ac000113506bf3080d1242504b48e09a184bd8328566627a079a56efde6bc0,
0x6293aea9e3d34452cbc98106d41a470740ea1da64b6713ad84d00552fc0bccf509a16725b28c30c87281c1a1c56174c852b000670ce89813b425aeb67a173b7731ab33ebd4189ca91c002a104e07610421547c7a9c6470750edafc2700091d4b998d2b2f4034b920d0d65043c897357238000113506bdaf8652e25c9ad00d0d62484a09611ad6c34a33a5c002a148e6634acbd17b01b4b83b87934ef2eb49ab12e280d54cb9e9516a7035b647201c1d5,
0x3521e1ca0cb7340c8bf84d84e680001a33aa331e9b9433e000d51ac130678000555da0c8be99d000238491aa33800275d42aa6688a5979303418ce0740ea1daacb6713a681b0e690aa5f81799ea1342db2ab4cf8bd43219d39421451838342284cf94b000752ad2b400072df40cf1a906ccf80044f5204799d000670ced4291c0d44c09da12d75b3cd1a162327683d35667f3e2f539672869831704ad1d799c00150a9583b08351f1ea714e2002a11d6,
0x3b4156a28002f5508d0d3b56d93697677414a75be2bc56c002a103d07d4ad20b986ed4b80008cd981ddb252b000680bb35c9919dd050460cc626473d3568e63388705788e04e9aa12832d5b2b60019f0c49d2312000460a1436274d51b33b40c9f0c8e0015081e83e340ad0463640efb30d000034472ce953fa7a358d487857c3815eab40018c1cc0cc1bc7295f3940aa3647025d3440004f5f235468400502cf872ce90b4a7e6242ab989934f4458d6,
0xaa39c5e9abc1783015f0de574249aca5f0ac168b954f0002244f0a4c49510d98323920d4dc5510002284b0a1151734ed0326b7324608c2360d101a858368290e48cc57a37d36d4f001509e083d07d540cfe4d482dd9308b1164988cf800346755e9d4f2f60c8cfb956883406b2be72c3382c0e056e2515e8a746a67c0008cd981dc3ca29aa0000ced45c6067ea780078353c3cbc1000e50cf8cac4824851a5f09a8b0cf800113509e087a0d553c0062b,
0x6a724660df4db030002bec1a278e48353660cae9553000285b10460aa5c2060002e25d5b20112ed54c2306644a899b109d0e0ae15c000c9aa75be2bc616001859891863120627057037d5c00011e260d9b60064f86a980056c5e4c0b3101a678bf0550b0f05ae89d6b4ad8005427820f41f17baa15441c553c9aefd20b433c079f123c100068ceabd3c48d0ce5553000dbdc109daa200008ab601a678cfcc8cee82aa7e4d53adf15e2b600068cead4f,
0x42852c000790f550b5fab60002cc5a1d233e002970a9154e60a58003ac52ea4e3da98ae15b00d33c67cbcb312fc1542c3c1092275ad049000044cfcc8cee82985d4f33e0002a8602e10300017a30350808d3b56cad8000740ea1daa154d0d4ae0001a13405d9050600cc8564707042cad8001a0c9b4b8d0000a8452d5b0740ea1da6486a616ae006c0c2f2d9c4eb612fc154a580002268cea8c118554c50dcd064d8a060466c2278b834457a1620b9b0,
0xefea9cd7245378578b0499558000aa156b16a98003aad12974d7245378660de7fc7241a978300bb6d686c2e553c000b316c2dc5c1cd992231628bc5ba9885fd2e000184ced45568efde0cd724537920b767820003b878a85afe470001522a8d01e272897c633c1000754d03d37283286625f568000448a640680c000b316ee506525f340000bd5423434ac32d3b2966b74007742852c00011a845d81e9a02960ed5a19f7302dce5d3fa7a6a43b878,
0x198378e4bc100071db28894e20000b01729652c0039473033101800182308e994b00003ea13142f490e76547aa81964721e09c002a104e4e21241d84108551ea4e3d56d23aa62b8296034cf203aacf05989a7ad26ac4c0a18385ee65b5aa80722d90383aaf0ce50490000d6a704d0d7502a00000c3071fde564999c5e46478380020e54f16a2dce741c00097f29e564c4b056a8bfa9e000599cb39c2d6a7035838314691c983800008bc1a9e0c8bdbc1,
0x1297380acce198378e49a200072ce90d01aa35934d4e001071e097837671dbf2710ccf840a89499c37a69c1c00072ce941c1a03546b6b86fc0580bcd30c45fc0a1d31c0fae0e000a855382f86407a6273bd4f7826ece389412cd90d1089344000e59d21a035b1dd4f0015000b01778272ce941c1ac74e698622fe050620e073553800178304051f0d4000072ce953f1a03546b53dd70de83b87814c9c40b01737c051f09d31c0daf0a41c000058a5b98,
0x8b71747610352316c000460cca5875aa161b56c0055a6d623cdf8142ff7103139eab4000230662fae780a5c4ab4002ac54fab2d91bd4ce0cc2bc5808a37aded371d80bd881b508dab00003b8781288aaab88a7317ce6a0666d4e000a3e1ab2000d7ac79a5561bd4ce08c198583764f4ecb1d8147c231de15580001dc3c55773030c621f575a178680d558823db5eb8ab0000578b057955c0008914cd92a7800a846881f6774150702f864a9cf04dd9c7,
0x39874c62b9608d3506b1a40005eaa153b3440ec32ceca8f5524721e344000c09d60226883a0750ed551b24ef9dac2e0e05f0c9539e09bb38e250d10003453b1055589dd66b3e18933e154303986f563dca08f128690d1000a8468b26d5807a0fa2d9a20019dd0530bab0001dfd4002c05eac55a8b753eacc5b000dea670661603306f39e764051f0d5a0001dc3c54046cc2eabb989da304614f134a48cfabad0bd56890d5b9a83406ab6b11f21e52927,
0x14cdac3336aac60017fb1724ec5c000770f3162af800346692764eeb34690001792fc156ad800022754d20740eb324a5c710286ece39c412469000542cf8758d205f07b56b3b9bb38e2484b1c40280560e624392aec6e1a400005ca5b96ab2728680d9399568000c5190732ac800194338e8c5b001412a11a40acbb4ce81402a0f82ed068399de2d9bba1342ce48dc1bc9acd200002e52ce61d31b83513045b00033ace1ca838000bc01602e52dca0ce
]
private def chunks_g0_13 : List Nat := [
0x286ec471c408c002a167c3ac1181ee7737671c490963880500ac1cc487255d8dc08c000bc54208c0f82c980cee8280a01537671d388944338d8e00460005ec0a018300d102d18f08d58ce68dc9998ab1b63b4336b4230001a0364e6563000058a5d5a08ce566a0d01ac73d8b800ab6044d264d62f3b2aa558348002a130bab0c5c1eb170001d43b4ef9dac2d85800a855627683e9e2694ce9222465e00b299abe3ac76317ac737a2c07aaaec5c00094,
0xf11f555f07101a72153b63396af800cf8bd59403880d391f5153b633959400002c05cbcb28abe52dcab9b992d0e030db1a6af0604d53a637ac905a4bf594001cb39cf11f54069aa33d5e0c0abe0010f67c5ea72ce755919eb7c4a2d365000276d4207a0fa7897b546ca00c1a5bb2d0c613c554600008846c9a9c66bb0bab069752ced62e00091123abe9c43c07a8b09c40055790e2c4592bc4e2000d19d508d3b27759a08c0018b8460e81d5b0c71,
0x546118e884600193551cecaa956151800a856dd85d589da0fb5297b030696ecb43188e8dda0d5546001519d19d99de7720db359f17a9cb39c2d4628cf5a62396e533692954e8800b6e744e88000e81d4bcb616cf3244caa38e2050d84175460000b01729672ce73c4ab38fce4aa3000a8d0f6774155959455f3a2d0c613c5031730dd0a6be6228e880080d392ecd663a26e8e35b19aa228e8800028532500bc180744e880003054cdd1c6b6339445566,
0x728e6264db502c05c4588c1966f6698620f05fc0a3eb546000d19d578290d76814b9b7820e3d37303795f2430005e10186418230921b44029736f0630486001218140307306aa64b8890c005cdbc17cd21800394eb0661d10011081e83ea806880000f0215098a24308210aa3ab691d4aea001738a1380054209c68806846076104214eca8f552772b691da96cd5563487385acde24500eeedc008c0005bc039bc48a79ddd348000eb1a462e5e4bf058,
0xef6a4de88e5460026fd570f04562c2a300022c4f5f237ad830a243000e7dd60b018e7dd018004866273e3c1b6a689052037c20500ade08e39dcdd08c7a6e60660de39262400178406190608c2546d117a8188e39dd5ea03000732b18d54d2bd4001babc02315f2bd0000500acd3bc0a8c001cb3a54fc680d51ad4f5518557c2050c4de04bcaf4d120a366231e9989000a8d5e978b6a192a72a30000580b9d31883826488b118a483c2bd57a000c499f,
0x66e49c792a10cceb057b4d3b0001019213b17cc4589e37a1dc3c22a3b0000ec0600cca58758ec5423c99b9d8000e7dd60af16031cec4e1486a440a17f0c4a8cec0003ed3403c4b60c46f62c0981df1817db452063c948a9100080ef988b13d7c8deb60c6e23d6220300080c300669f63ac7633724e3c9508ed69a2bc58c87406001cc3765ea001cfbac406050578b018e5fc311d854680c00554616af400542ab13b01f4eda573c521a2c34a48e302a3,
0x4c880c005cd8e39dcdd08bc60c384c09d43690c0001602e52dca4c91162306745b0287329fe24a7aad03136a122248df2030005e4bf542ab66882c55102e060bd83e0b282a38e77374718459d84079f31839b72a36c69bd64be330ec000396738628cf7ac80c000921288ccec000118285b089d36c6880017a30350808d3b3139355ed589d86880b83d07d3b752d2b9e4bd4d29233b18c045b640ee1e0351890007602abe133a05090de0be6a58758ec,
0x8b758ce68db1b8ade0b88c7a7845cb0586de52c0017bb9b0702ce3057c3706f25f414002a114b2f00f5052430280622db949958c0460a16c2238da14b00022c4f361522002e6c71cee6e8e308bc60e531264b42e2492180002c05ea114b7293243a08b11916c0a17bc480f90564b3802610b89237c52c0053aa7680c2a8565da6740a55a07d7360e20a0bb1c73b9ba116af86e0de4d680c005424065e2da86407a82921814030d122db94ac6304e68db,
0xa8f3b2aa4ee56d23b52d9a340624bd00d3487385acde807702ee92208c000309893ac036a001734a624001d60aabb40a17d3ac000bc01734a690e70b580737a79ddd244758001c5a5669400011312624003bfaa66800054233f3244588c31267406ccea8005c5b9cbb1361ec29bd312000bc542340ad006bf7b0aa48c4800a84758c480d2979355ed589d80f41f4edd4b540d2a712f25faad97b030162a894b000760089a33aa80d4894b4140500c344,
0x3c081ad3ac000249a52f215c2e17e01a038d458d35c124000113506bcce66101a2504b14b2f60c8c4bbf990f35e03c334a15d0217c82e22426a150f4681ff1a50005e1ca035152f0826df34253d0d28003ab0781ab447865e0e205c0f33d0b9204b5aff85c428312000ce97806a139dfbcd780f0dca0a97841890907948c2bc58ac5296000eabc3392e506084e00003c081790ae170bf00e3506bac684900150824ce98135482304e2960ec20842,
0xad2035989ab11a240d51a52f6d866588940615c2e56bada8101adb23900e0e50490014c6a5e3072d9e1020002f00d4e404e07080c000610ca6942a85cad65f6b69d8a96fec6d8dc3927a41a8c231e0e1f69a500072ce73c44de33cec0002f06241abc3728304e49a500072ce73c418a33d31989000044d29a835c6bc0699c12c52cbd832312efcd04c879b0ae7a24172add86aac5296000cc1d583c0d5a23c33125e0e20579e8ad902492184365cb189,
0xd0e88427000353508d089813b61551a962f60c95babd9ae48e709218a415cbc030b52671b008c7a6e54688d53a07400019f72aaf42b85c2e48c426dad060e5ed488ecb4af40039418a318e80b91ad8455e8003aad12974d72473846a8df490adc0058752ca58003bf340f28578b0498a8c0058939682a6b92348648629055b6a0c0e60c219ce514b00033a67aa2e303d4331ca2430002cc5b9ea4140003b87842852c00542092ada471d629669de59ad,
0x1e63dc7c29a486000ced452f00d4271a09ae48891afd62a3cc7b8f8534138001a9a84685519d01316152197b064af55a2f59ae48c90afb6223c98308c7a6e54680d596e740000b456ee557a8003a4d115e80016c2e46b61156e000d61d56894ca973fe0dd6c02697c0ae76a490d939a36d6cab4000186c3d8939682a6b9234864857db111e43d47b2984860003c87a428a58001d509c248518a49943306720f0c41995a2dd0dc2e26b9222472f17e8f7,
0x2f0e52c7a92a7a23a9f9cb7867400008a34a1542e5920cb3485b8b87ca2d92f1a5000831ca090d1869432cd4172b0e79ddd24248e5b9a500086c304d4172b0e709239e7774d28003aa6745b978728059f2e8ca6473c27000a84c0ceb04909c69cd6bcb01b5a59899e356a8c4c1a52f6a4665a030ae172b5d6d4080d4e45b207072824800ab6694d28000227400699e546ad26b9a009c5ec191d557b4b82700024448d7eb15486ad00062b3b415d51800,
0x2f08300b090a702da035d9bbb3ccd2800020044cfcc909c034ea8b7170b1679ddd24648a5d04e0001384588c34a5ed0681457abd427000a746969d9d00aa1582e1d316c2e52e8e04bc194c7a92a7ab769f8b7396694001ca3a5a306525c3a6000ea99d16e2e1ca0ce5ba694001d616c2e42717b41ae540a0181ac7084709a41815d2e8e05b38d80b1d309c0029d04ea76694e80550b89752f0651c0b745b9cba7e63c0bd3d37a138001d27ca2dceb000,
0x2c5e02e53107400032d5b4080005b8b8a963396ea03000624ec05c312000460a136c758001d02f60500c1d639c755e20b558d3ceee92224b2ece8000a9716ceb000ab6196df814030bb4c4d4b8b6740001b9a6c74ce288a1197f82e06e34a0390609542874106a1513869400017031132c61d300022aff05c2f28303289012b3505a0b6172f91ca2d7196740001a52f68340c1c51157f82e17841805ad2895428694004f1ab6196df8140307157688a,
0x1e63dc7c30a3a0000598b71709b45f8c05a47400040c2e8d6c479a833c29850dd534a000b89766b9508298540ee1e2470490c14ef669a009c2b0568ae5a413800502a9c139ff0ba1bd4c95e8323667aa9ed3f09c0004508c35e6800054e09c138000b316e2e10553f4db4f45f8c03542296904e000298d09af09200274b0308c002a10460740fc20547a9252d4b54c57012674c099d954a776a5b34680271a501a03ce81d640672cc4a0441aa444c1c1,
0xbaa8545404e0001482a1775ea001688790f4b495c0009af5093884108493138800845378914338743cc7b8f8cbead0001d5569030b920d0a21495c5d528a2dc4d5c8be0514000673a06b04b1a813a2785421d0848555c0002e8d6c291d028a2dc660de7fe7241abdd568002114de1803389141c8670e8a2bdd2883cf2f945000240509a83a00003b87891c694b90510a4ad0e80ac15a2b9691a5000754e81d000176f079af568000e84d724448d46aa5,
0x13a84d389a57d42b0568ae5bd76d692b40018205f8c05789c4000b717152c6726d34a002a114507e100a5a9635a514001756b9238a2800020046a12f509c034a283f080694a5a965689c4560aa156b455c1728185d027000bab83c449af570000eaa714e2001ff8bf1809315a00016e2e16e8ce8380c8e50b67ba0d4e68bd3929c4001d0358d6c2b8966b2694001a528a2b0568ae4e22a855ab4340ae0a2800a841381f840296a58d49ae342262d8051,
0x7e100a5a966bac29389722e815c30c0c3b02b45724c4dc80c27000a84ad03ca712e45d0d2ab60821082ac0c0c2760568ae4989b901879000761e1a037f62f46da4617e7241a98e070fb4ec0000a484c2d06b2de9c4001a50c218c32a130a4760ec0002de5cc2a9a5000ae1850520f21e95b16f2e615506a7134aaf0560ad15cb78452d20f2000d39ab120c280007913afa95e0002e45d1af0960aa8315c0000ee1e24716f2e6d742a8582e48342885a,
0x1562b4574e190e3b5690794068344e9d84da338f401730a11c000523b07600020375814c2a0604daa2c672a122a3c99c90368080c000b6a652082fb4722b37d018005bc2244509441975766bb516c7dc0c3a7bdc1e4001d516e2e270c871da11c3ca0d13a76136c1c030614238000a9352d305816d208ec0000f21503026d9042d8671ca0f2000e88b6a6520b1381639e1e40005208e0f1368ce4aa72a991c97ba058238009915082714501a03d98879,
0x90e3bd47a0341a274ec26d19c7a00b9853a20016f08911575766bb516c3599e0ec51ed1c7928f00067ce8d793a42d85cc0456894c2adee02e8344e9bb38e250e88004196884a2c4568000290584197f84a2710013ceee9212463845b8b890e3bce8a6d19c72a993dd02c724e88000a4150e88b6a64cf07634751e3c8e88003a42d85cb3cc383858f0e10001e66748e08f5e52a9d515611c004f3bba48c238470002a85b9d50f20003b87891c11c548aa,
0xaf7714629f250af0000510a583df28b61ad76d9e34761aae0001d533e2e1e92c5a433ce92ddd2472ea168ed6782d8e568c3a2002a10473a3338550b516e67ce59d21734fcec433bbb3cd01ab6082b0d47a0dd082621b927c6c11c00065a74dea9dd3d3642330798f02e6f54780043a94f3ba0341a2644ea1e0a6150c292a384499790f650c80c0005f0c10df13927406000909231c2760000770f1238e88a91542ad4eb7c3d495679ddd24248d694e1,
0x1522a855d539e7774919213d4f48568ae9c32e877ab84dcbc85b0d696ecf07634722b37c4ba0d0caa9c238007cabc82b88b118a314fadd19c40c7c3396303c97900033e76219ddd9e6a895e0b7170b14ec0003a54085b0b9da08316188d1210e82a183524af0001212467605b8b87a548692c2d6782db461ca3b00003c9d11522aea9cf33d4f4aee8ad15c48e5d0ed1deae1372bc418bc85b1ed0312dc4689037a744003e51162316e8ce4c7b3579000,
0x61a0003b87891cae219ddd9e6c2c2985431a05c0c12a875736f12c75700012bc060a4637078170306e9858000a6150c68170316a2f16c15e4000921253a2ae0000b416c2e4f71d8000c88710e351a3947359f62c298455d5d9b244e8800020046a104701a1e4e883f08052d4b1d81562e0ea847000b1679ddd24448e5d1d8000760ea8ab3a377679c0391c954e8800170692471d1bbb5e6799d800048891cde90f238e8800a8411c1f840296a58e89d8,
0xa86340b818c43486919ea1a76a1f4ab8000ae2670b50f5361869ee9ff3f4d91b956c2644ea1e0a86dc0a18d02f8843d000a84bc95b0410846e586aa261c95e028541150e9868000a583e1d6c1114c380012424b3e2a114b52cc8a7d0e51cd3f67fe8d1ba73c0a9cd54c36b07ac71147140c1ed61a0033bb4a5e4c2d790009e77749212564438a1e8e51ccd345f0bf39e0540b1cd1784a5868d33dd3fe7e9b90f52feddcc00f4000e60183d78867ecff,
0xacf3b95c4339f57767987a616150c681703164c728e65e8ae00012461ceb0e88541dc3c4c68170306ea90d23d18c787128d54a4a95c0003b01e8e52b899c32d8ba1d62ca527fcfd3642766a054c4205cc687a000ad8dcd21a46a500c1c53ac8782a06530ac5c000140306342905443d7f851da962c0003b87891cae05ab0ebbb3cd7930b0a8634f70170313fe7ee21570000921d11dc3c586b0e000ead5c2b80002d465b1e1c4d15468e661a001d6053,
0x5710ceeecf3406ad820842372b0d513168759b90f0531410dc7b2860f4000290544a89ba028891bb8d40b3ec62c000e5542196ae219ddd9e6c355b0410846e55130e0a583d6388a874c340025780a1504543a61c0010ee77694c59858530a86340b92abdf0eaf12c7118c3400121248c79a28e287a3995c0000ee1e2a148e5702d05b0b9757344f4d0b61b77679ab4a0c94d3898d02f4242aa0d13a6ed388002424918f30d1c6c34001ca9d53e282542,
0xa841e81f840296a58dccfda433fe92a7101c3885b0b99a2ae2eecf3da08316188d120834e28170ca60c3d00024249216b1e67838d5c000394ae1868b524249065b1e1c438da28e65fa388001d8570491389ca61a2d465a940307144508cbfc171060909843ba5c2710007a8f8be5116233078d3d9a9bd8680086777679aa261c14b07ac78742295c000248495910e21c6bf4728e654d83e6108a38ac54952710015083d00e4e33385ab0d1682e4f48cb,
0x244494e88f091015146aa520cd047b8e100150ae0d360f472e9f8e201c67ce90b61727a6858e186777679a714060fc20296544af03d000a8480d5b041586a3d06e841310dc93e364060003bd4291cad129c04a0c15684dee02e8344e9bb4e200090e1c1c238d8f0e100073aa11d57882d47103f08062429854296a58dcd21a479e00b017bc6836edcd20b8715065a54282547100099c1dc3c48e756bca79ddd24a744778f0910150c6a8d54a4a871000,
0xa857324709441972d3683f08163894000a841dc548aa1567a4f70c519049c7083f080a5aa9cf3bba4896e9d69743c65d87700150a4712707e100a59270007a92aa6d0a93ceee92290f2207892700072ce71d2a842d4628cf0ee3841f840312a5894016bc6836d2cdf24e5121992597675acb877000e71d785c25000201cde2453ceee8e10001dc3c54291c3841f8402961dc000e186777679a560a6150712f41f04a21d375b9a384000f61eea1871000,
0x328adc3d00009c2a85b9d20ee001ab07908e138598b6730e582bb941947bc1917ba7644a9e3bf3266a5e489413e838238003ccd59dfabd064448bd84e000755df9e678011c005428a350c1d2f08213ea8fd4708d526a654d09d026776a5b3411c3d00d01e7603b8b316e2e2a58ce3dc314709273480fc202967dab16e05dd24475a5d4bb1e20e80000202e062755423b13ba811e9bcc4a07083f0803254b4d131cb76e685c4196fd6d06541a23870800,
0x3c2f286804979274047dc6250002630482245ec19128194330708e100091dc2b9476e136b119cac2d8eaf1280007bddd4c6ac4671b0561abc384001d5780efc3d00009c1dc661ca3c0efc270003a479ddf877000d58238771682da649a024e0c83d0b71c2efcf78ca72941a843c708e000bd982a22d5818194a274549380098c120bc394060339df0e10001e85536c3c4f3044e61794251e3ab73280c0c103218c7bc3d000396eee636b9cc2120bc030,
0xc4829318144000ad663cf66ac03c4c09e57d616c362b32c9242c1da288002648e1112228629ec0646081abbc3222516d928000e55e444bb0d6147080098caf4191122f61380004709d35c94123242512990e177e624578b049811c001e17943406a8497fc13599b471e43d47b298312000a23bf3c4f30680d51ad984d0b3368e3c99e5f3a8aa8cbd14400072dddcc6a735cabc0482f0448181daaee652ba1440001383d5321c2efc940af16093094000,
0x1742ed23a490d21b8b880d6b64a0004ec6ac0f41f4ea08e034e71440f4691df9289ae48c911d24062bc5824c08e0019a9d118490d9fcc9cde224450f25d680c000b1164930e900066ad2d219d10002484b2bb39e000598b76ac4a1e3b94a114189400019433894128000668cf1ce00131aae0482245e01a9a472a306b1561abc726b6b60ad35b0d20001a0358e79a40002cc5b3941947b0c48000ee139df9e079a678650cc19c4a0548c1288315e49d0,
0x2502b0568ae3493266b923340a3c2004250e124069ce1129c4195ab06ab9283508322124001766b97dc3804942c124003997f94129cd676aca1ce7128112a754c1224980d546a9932342079d062e0a94382870005c5ae09f818d6d4c000734d59b603207e1053899a69ca3c000894e248946a99d2a3c879aeb4e2001ae3e1128d653880089a511df840085934d20008980fc20e4d288001ac4c6990120891702e483106d69ae8236b6577adb5e1ca19f,
0xada31ab639709b5a507849000d58238499d53bacd1281522a855944349324cd840085934238006ac66c069a039c229388c518c7b00a17b30405ec358532866c003958a9618cea0c12961560a710007a9ab19b4e2228938140307bc63394a0d420cc8a357e66c0019333422c4609813a9d9cca784e2000d01ce112228631ef028054c101733666c003946ac67506d06a106495f89d39c000c9996334260d000098c67c2420c7295a6b6d6c25000264356,
0x322674bdb960640d42c21609a60094000312314631e43d80c8c1035322ef04a3c3312000f13956ac33ac319d2f00d6c2991128b54c48003c2799cc356938358941270647bc633940af41a841924ba3815b9945c00c2d68a742a4a0001e472d445ab1a00ae5e1ca0c63120c86717b5c018051d13a2a651e18943236902686e9ba50e6194ad0e8849400098c138241122f60c824d6233e30eb0d5e6c0d86b4d6cada2392384d6c61240039472b32631882,
0x34076908d743475debc395184ffc270002f7318270320ef588cf8c3ac3579b0361ad35b2b688e48e1b1b184e000e51cacc98c620ab68c6ad8e5c3656941e1dc004ec6ac0f41f4ea09266ddf9289ae48ce91ce992209bb27101a680912030ee1e8248003c2799cc0d01acaf87039a0647bd2e8c60aee51388006acfcf7224110a2195da1209a93464a47a0d420c905652273800087110850cd8001522a855b569922084192801a680c49e016ce5283508,
0x7c2e5346077000a354ce951e43cd758f2000db1bb04c9ae74891a7101a680911893c080c3d07a0002b1ab3f3dc81dc1f84153aff44208849a9043217b064a44cc077001410e919b57c214431ce7f82bc3b8323a2488cc09e3276403b8001522a855b562886926499b1041dc1912701a680c4b8da0d420c899d2e40d4c005a24e000f0b909381dc191ef18ce342b85c2e45dd2986524e000bd9272fb0303b80098c120891702e4138200420e05c4069d5
]
private def chunks_g0_14 : List Nat := [
0x90448bd83809213aaf561ac4e51cad6daf15b2bbd597735a6ba20e328280248006c0d866308d11d5a6b656d48c65700034392138004c63b0125cad89b11614ca3683457142480098d58ab0d5e6c0d86c2d88b12730468bb7722d4f084900004008b5608f3bc24cee9d41383b8400841eb26cd7246a75be66d7fe49e6488242c3c89117a2ec19823800159b90938000ba1c0b807a000d5893cd72461de648821061e81f84153ae68190f22445c60625d,
0x6d1622c287700003c7904e093705dfe4a9d53b2cd4ee09200226040084c502700098c120891782f410024cea9d93bacd5b9ad35b2b6b942500383b84900131824989ac55849455e6c0d86b4d74ad95deb6d7809c0c0e50c43981240039472b31ab6d89ca75b2c4569b0a649085c9522ee81a1913120005a4c6ac472ab0d6dabd5b1b0569250000070490920022603f082c507900098c1208917a07e100bd8498133ba77db941a0504688e32a1dc004c6,
0x3280e0c1035a8265c4f8e1001318241122f2104211782f680cd1a719d53b2cd4ee346002631a3482e51cad89b11614c9a10b92769b40303ab8913880098d58ab0d5e6c0d86c2d88b1272d2408e185958e703034076958a410000e26307739ce51cad89b1033ac299377c7690180018531ab11ccac3626af5886c3614e700098c624cfb9472b5b6c4d6cb115a6c2993324a45b40303220d4ead36346000070380ee2cc5c54bab27b8c4800396eee63589,
0x18ae54cb800158d594c83d0825e6ad9727222c922bfdc8f7242d3fb532001ab64a3a4488ef9e332e5ec1c0c550ea3e83508a14a614c8003c4920e92710b02c0611dfa1874471d0e5c4a471862b530000bc1d206a77cf1da541c850470c53c42571228f00064db4287000789248c24e20029cd866ad9a6c2912326748ef9e332e0e062994336ad4cb8003040d5de3fbc8f9a8f11970002a455dc16ac510d24c93be78dcd8c572b61b348e1b0a66c41141,
0x53278c643953a2744002487f419ce90b051f418e88f1a114294c1d1001618339d254677cf1d85190a654c8003a477cf18c55460015aab9336a64000a91542aee0b5628869006cc93be760d01e33ce2244566a18ae56c3669b0a8112fd411286441a97831e170cb80001cd5870cea9d93bacd0a9156512649e93dc315cad86b0a64c4519407005cc10e1000d5870cd724aa64cb83d0825e6adb9b164e55fedc92e594c2d3fb1c2001b61d23d27bb25197,
0x324e281b8e10002a4d24c89921f0c9031106650248006ac118238493463841f0400845e6835080b2174c080dc9b56d4eb7cb353ba049d17f692d98e6d422214c8835132e093a03824ed0cf40ce3fe11c00197158e57299d100091723997000d58709979d53b27759a1522aee094401b324d01e91147b862b95b0d614ca017030608708006ac65e6b9d107a0fc20979a0d420c918101aa74bf3fdab77243417215016909997000efce964a01a488efaa3,
0x3120000801198c385b03619935a6c292811a23ab6588adb624e58c118472523a4930e100bd00d6c40d4bc06830e000bda48064d8ddd04d178910c38000f61f0c50e10013a5ab40f9d8594b34eea0d44c24508a2a1542b0e1c2c648d184008529aad84970f3ca781a730e12400356346e1c560ae77e18c1f973062974ba82f40268c000a9348124becc89920e0ca083346001ab0e10b6174216da325a04c98332f85ac188e100067424b871582ba6487c,
0x748942dd30e000578b04984a0004c6090448c3979082108bc17b2501dcc4cc90f8e52b6d6cad26483b80098d41288d39ac55cab0d5e6c0d8423d69b0b5b2c456db12728470c3188724e6016060906ef9980686240000e0713190180f0eee51cacc9b13622acbb9b0b94c3e9941067340a1a90ee00263504a234e6b157239d5843b80f021579b0847b0b622c4ddf3994df09877001318c49287293243e56dad864ab4928000038c480fbbe7629bdc5,
0x33341a841920fc2054899102da5f2d27839a30cfe199000b53088c539a00122360be8d584688e3327684a99501a5eae203f454b1043999000d59f9ee4346649b007e102278c89cd3120fcd000d2f468c001d2250b80e680dc5615cbd1cd000659b15026ad2902b8580fe200bd035090d94e942258a21ce680011a239ab19813c6540697a07e748941e13cd844681a3001619ab5853261fc40189364034ce9da2f0650c392702e6740044707e10740989,
0x9901a1a60996ce20dc1201001928e92a33c49c4608c24000d4bc0580bc7443ddd16c4804001966fa25ce8800b0cd5aad863b0a64c3d87f1006c6b4d6a12c5e0ca18718405d519e230e000078f2a6e7489464a9d53b0e9cee33a7f4612c79e16a89212598473800406bb33c2d51a3000310e91fd33a000548abb82d580680f9921ecf49ee32761462d8672a66400010022d5870cc91522b0cc840085a04c534e1c2001ab19d2f6d84191a39d53b00c245,
0xa662650eb82106738001e93dc3152080001e3c9bb1d23e2804005866ad56c31d856ec748c980f3e2744000ac6ac738c397b070a1d00cea9d8916771d13120fc209792fc6583ed06a105e84b8686f89c5018c41aaed0e70005a6b7c6620300187ce912840741a841d10f6200d89d10006592087d4e2172691d102c304612003a200201cde2453c2d52710005e8fe85c185349208002f17d00b5b2b4a7e71f88e134645018006ac804c483d0826584b97e,
0x2f63c8ce87cbbf85ae380d0834ddb09d22502399a014030d8cfe8c20d7348790003246683d880a6e035b088d36c6740000f8a03c89464a00c0500c4ea9d94112299d9dd668fd547a8631922506a11858c90f2001619ab5853a261c06d3732661c0000f6ac3c8e9128c953aa761d3328674fe9d10fc2070b569ad5b3122087190b0ce8800325351ab0652f35a6b51d1000039ab5df39d3250087b326744bd9960701f5caa411627481e83f08225cbf068,
0x2604e89e98d59ec2d88b1272c5b8b859c2d8e556dad8b46b4da40a76e4b84ee9d413800192334ef6634f6ae52c4cf8b61242504b4fa3313f0191860a484446d74aeeee6bc00d3962dde9049000d58238490ee384cc8f207c1002104e2f329ae3d06a101642e98101a64e8ad1353adf0cb07d12e61dcab4340794d2f8470002b1229879d53b938a0318892ed903518cf58c380069865d25dc9184b78c380039c3ca64a010f61f0cd0f20002b1ab187,
0x13a6d87080098c1dc0719277a2e4f4d69ad95b43b8003b17172c3b909c6c9dc653128ac0d88a30ee000468978db6e5074ee812104b784e00004008cc60921002104e0ee83677cee9d45c82917101a844508a83660c95e8b67721240009813a27a634c9acf616c45893962e1670b63955b6b6569b7283e774ea0a65c03b800324669decc616c2e44909412d5a4cc56c0655b527e8e3d7624f6d8801b614d904e0001242720d4213bc544ee9d4bd508849,
0x13ac18ce8003aa682f818714d7c8914ad33200107dd512c61c0019277b31a8798a8fc2484b198422ffc190e0ae95debc1eb0ee0026304930e108b7cea9dd3bedca0dad35b2c2d6db11624f4d4b172728e580e01e1dc70849001324c380d01e760cc8e141a84277cee9d45c8290a842261c0019941a841dc653560210cc80098c138db5851336215858939752c651990013183b8f209c276c29b1373622c49ea129674c3800364840538933623c800098,
0x318690770ee000c93561242504b1943315a6b52cf18c3483b97002a05dcf0643063c8000530ca9903b80098d48e928482241266bd9a9dd3aa168772de108791720a467eba577af0915242491801240020d4208444419f00003ccf8f213a2787080e2e06e429da41e400263999364835083b8ca62104999201cac1208d533e00263585b11624f524549032cf4bb711da60cc80002004491cc62e41442907733203490971080675088a84201dc00098,
0x660cd502a10d5a5201402a25167bd201b419e80b69a814d630ae17a7ac6339e406000b93565ea1450089d13cb44c39a001a5c4205a4402000c919a11c61c4b19806473ae81d30d631869264402001c732a15c74c005866ad614c9bcf1e474c2ad06a10f38628c639c645008153de034f60f2000804069ef0646cc545d5d9a5dd008002e8f4050dfb402000e8cea9dd6e44a096328b445381836674c001700a61dce76cd12c83ce8800148299679ce,
0x15b018270002e474c1c05274674c0050431f0242719532d3badc8145283244a2cf09c000b79720ce1043594131e000080116ac3c901a01a0d421e71921302744f19159c2d8628c8d180d52f8154e82b52884031e3c8001fc3fe3293a0000b91301f98603063dd185431e000b92f50b89952f80041b13277cee812bd50899f0801094eb7c97c80c003564033aa774efb73a944688e4062744f2d1128b385b1a001ba31cf853b4810a7092380977679a01,
0x30e2684f0323303cc005866ad614c9bcf0ee15a83508324f38628c6496337375fb2ef740298770005c1ab40c0a6194938a414c6c8069223a6744578b00eef441929448d1f01fa8d54a401508f360e3d43b8001622c868b567a20c94a24607ea35528f3604c1c7aa9c1fc74c0020fd9a2589380015849df9de9c0e5dc790001522a855b561e57040680f3d2f54ec1ee482f3ec2d861902644d89d09d41a8419236074e754ee9de05dd18520a8e88652d0,
0x1e61d229972e4144295c23c97d0628cf3be2c82d3fb10b75736987000e1ea686734a3cc31d4c00410aa4d83a86a64c3800896cd0ba83f0819287980002004491b565ea3c83b9720a280c79d06a10649e705c1305c406bd018a321248770003ccc388d11c74dfd9d10d6b32fa0ad9c226d5d0f3000318692473a6000588b21a2f44192d0138f52ea8953a2000c920f13c61c0008e59ef44190937a849c002459ed409ab0ae4907ac200422e2034b79a0,
0x626c0ca23ebf8280b705143813800080aaa1dc001ec3df1301796a3e00fc20b7c09c001ab04609213a6bd9a9dd0243b987402034079a52e41442918f79e64f2999f08596cb7d06a106c5fd8a3092001ab0e140663c2d506a106c5e70993246c01abfb42595820a943200e0c780012e26cdb20300161a259a50c610ac2bcf482748d2800ced9fa25a012e20fc2024c402002c344bb0af3f299d12de5d42b03f494804000610c6928e8800158fe07980d,
0x132ac06518f0014de9b1873641f5570b6d19716ef80e39461c004c6b0b622c49eab3a1f846ab23b0038c918700004008cc630f626c45853261fc401b201a7543c8b8db81e4001cb16e2e10500d3402036e1870013a5ab40f2ca59a77586a0c1202a856a11614273871582b4573ce79f3ca780c671092832187363858401923266941a5fc0625b8270000640ccc99dc5281fcd902f30e000548aa1561dcc9bce79e3146304e0660d0c8dc1c2c6492082f,
0x1a754cf9a576e6483f0c577263c0009212c6500b818786912f368e34a000b935a0a37c0e9ad11aad10192cf366210cf80098d616c45893969167918731e036754ee3402027819f76e338e62490a805d0b84130663c0008d11c258cae8e0647accf8002cabd4c3a4901a338e53b711a365dc98f0007a8660debe014ddb88e2e07240a8167ba731dd0bc3d6060c38000f261c0680fbbe760c7bb8ca664c401b15602483c80098d616c45893962e2a5bd5,
0xa6e61cd93b80fb94cd2cea9dc664071c9ad35b2b69e91aa728c3800325858e480077331aef9991a19e00b83f083518c69990005bcc9b5701e1042119f18a8ed56dc93e234d1706b494694001e948c34ccf80077231467a4633200263567b0b622c4a459e467e754ee9e06643f081bbf858073d5ad35b2b6987394ab86f9eb0307306c987000e1afe199492300f5dda0306640017170c1012419918177c072490a85c0cf800020044c7bb83261fc401b2,
0xf37040680f3d2f54c9d85b0c7b9209963401f44c8c859e324654d20a47ac1c3a30f2000080116ac6283f081326b44d000d13d614f52ceb0c2db463cecf15a6b5030126e7c2985430a1003c8ae93805a698d23de0c9c007900109c938d20f2002635230904483c98f30e03407ddf3335e2bbd74ca664c40241362354492b0090000e5a457713c8ccc099dd3c0d28803626d84699900065afe08d492339db9a50005bcb944b0a4109248c0490664004c6,
0x3ee2c0590cd5ba7540019ac3e6800687e102278e6506a106440a816395968cc8d03f580ce60004897d0cc8b1164354e519131e2a13b1cb34a7fc664ce3980023b03f080930e580002a05b4b9ca00024cc79a5000b0e785aa24248e5b999000b5d6c0c131e000c9b560fe200d9122b553c0c3a7107e101629d2314000578b08ec49d0e83f0804a0c38008ec1042124c24e0009112385ac2491000124258ca0187867d8580cd5aa448000a91542adab077,
0x24e85d0da1d126b35ea0c5030615230683980023b03f0807496727818a918cc8003d4916238ad15d3c8f5a48080108b8c099dc062781850a486dd10cc48c1a0c5000159491ab0f29d53b8c5585b0c914e607f10048a83508324278e6e5a244001225f418c734911992440004688e12c664588b21aaf0c939cb3fe9d91acd40a8664001cd11a2384b1d52456a8cacf0786051618b23ee4880019213c6440a816394734618d43f87340008e12c6dc193c3,
0x9f33e8ee000a0b418ea800a3d47ce9000ae75d0e6800b09614d0000b0cd5ac29b279e034ccd08a0c628c5000332258c519402e062f2df5164b44c50002e0bd4298653a6628c5000324f383f0c57a06640009212c8d5678af16072cc5000326669ab1a001a1f84089eb0b618c5506a10f38c8e8c59c2c45905b3965c4e505b0007a9228ae1987ad243a20a416cb881830a16c0018a3325c604cee398912fa2ce18c728c888e598628000ad15c5c6794f0,
0xbb51316c0000811302000007d1081f000c311316a000c2b13162800a856b95f800a854d55f000be31315e800a8575d5e000a2544d5d800b951d55d000a754ed5c800a8550d5c000abb5795b800c131d55a000b15131518000791081e000a534a94e000b171314c80008513021000083130208000771301d800a858094c000afd5fd47800ad15a5438008d91312f800a857a920800c0d1d51d8002bd108af0002bf130af8002c1130b00002c3130b0800,
0x2044c89b87c668071960fb7451ce192e56c80b271000b696e0af4720021f1d5a106c70b1c901c2644d9960fb744c3035b648e6774eac8eb7057ada30c0001cd4634614ee12df9a417057a71472000dbc3e1e605c0a5cb30ab602e18630c0002284c5e940a87c084731de4048f9480e82280048512d210009ec1157a0000d510835000d7f13179000ae79fd78000da518d450000cea28338009ad27572000b191316d80007f1301f80007b1081e800,
0x3966342edfc2906c00b5c3250520001f5a60308622c75be5216980018e320faac0000314678d058021d69a7100005c0c1b0b3c05452991310000d8c3e4066804c9b0b0c0580ba45bdd6caa31a30a6b60c40143686dc3e9860010f8c307f1014dc069b150e2484b56a36c91046994334f0d388c53c4448890003c87dc0c2710002c0590cd5ba6680019387c682c324530c912fa0c64e26c44699601a038cd09e372694590cd9a384460cd20a41ad25986,
0x34a2c961cf0b5449090ad91832e0c7800330b7c0a01502e6e84e18f1653442084230614dc018f000b7d7a1fd160333542df0002ca9989c34abd0000811366600a01537405d6fadca6630d002dc0002bc589fd5be000610cdd50b74001b73730f81a0811368e4618c41ab81d6a030400b4c005df4066184688e3680500adb236a8e449a710006c0d88161336c96e63f1627e4c300087c756841b1c2c724071863641f4c45ee32933138a455a62bc58127,
0xd0520006538f0b40e609b29000026245ca648afa0c53aaf3a841220009c4071c911a239661220002b21f112020044911120010f88900fa6e3ce754ee290910c79b20fa6630b1c901c620ca2d3580b1043888366050d801632a64442912000314d887358821c441b036a0140a016368214c8ad3000b101ce1e588000499b3028062e2198580b756b0cb3ea660000c518daa16e8cb3f66600043e34161922df418c9c4071c911a239698935bab70c789e,
0xa65200004548b7d329986290000cb1b61004880053787c804910140280003e88da1e6c5e73d23920384c8cb36e0514a01400065a8258387c0382d92200003e1f5374033aa7712279e6cb2987d2907a5e70b1164a1eb51e84893c8938169e067cc20510c88680b00018af40071c91266cc0a2cd1967bca400087c682c312215a2ba794f039661543d6a290488003cec2c724075fc30a0614a1850002344743e2907ac0a01830a148db893438b3746246,
0x372f4a8258387c2bc5818709c040939cb2e32fa04cee9e016e795aa48a8d42a1236f53853b5f50646dce53bc02c0021f016028f3cc9880a6e034d8bd51622c943d6a12c6509396f02e0633c1ed0280021f1a0028036c35df4064883e88dba26c5e71c906a264a41720a2148c20ad15ca501c1273200500043008ab3ccb98400005e04c3e29061122cee15d3c9244f00841002ea1e0a6640a400018a318c31840010261f14815a2ba794ee9e049cc2218,
0x14a0530f61bc34050000889e013006b9db544680a0009ed40a87c778fd2024248f93f28a524b108a0e82383c3a47727e52209213824079224050080110b61fc4018a02c034193cf33205c0680012425a1f2873295a80b9725ea1451684007e74d6792802e0000b81808b6aef319a48805c0043e162649e71990fc27922bd015a2b8c88351907ac192490a4e88651f00640004688e12d0f943bd0ad46d0195f415a2b8f5a941a049ce5b9f0a88d458800,
0x2b21f61e4f58686260a09c0009092401a4697304900024e1f00d36a6e80709b13806297c64b553c0238484881550e0514361091801800032022ac02551ac240000a415313a3c08e000499b501c0600b83a0006c0d889b06a0004703236b67aefa0306824ed963f472318689f40640000743e01a05c0c1b9102b12785aa2424908d2e60640004984c01a6e84d89ca5f6a80b4f0030000628cf1a07cc0b800586694590160006c8d9c3e1266c0d8e16,
0x14a126d54f009c2040b01748ab0a310c11841550e5e9074002e8c3e3400d44758648a0c81d1b910226cdb81538e03ad954634614ee13e819ef8019000ced9f8229273965d42d80001a014036040300005643e01a3ce7500500d3bacd5370297441a88e0b6060dc88109c26ee7cf0b54468db81538e0399912524cba88107948b70ef19a3c32df40a000b64cc11c8c60f20021f03a0309140c00087c034192450306e44084e9e16a89211a5ccba87705b,
0xb544908d5bd5c6ba8760ee1e24383ca45162910798865d64602a8b222430f0cce30a6de82029f074001f2e03224000590c1186d15f28b0164000588c2198e98588003750f8421b70544df092e9611374798f7488155458630cadf8798001942c47980002e1e4432eb2302c8608c31a82c4f9879000d19a38b216400302e0107386458800374244db9375d2c207bb331a74cc3c80087c0341d1b910213a785aa2484692803a00024e1f4470b66d4dd00e,
0x48b866718536f410313a9f16200287c3e0742c43e87e12013a7807901c0bad511a24aba8778f2b8778cd1e198b2100c703a0000e522db29773902a0af1608b4e58f200143e1f0163722042707901d3c2e79b5b3c246d511a4a03ac77b3226ec085880012711c1c80101a008019bf38c038528790f820479400b553c00b01748ab08608c28c4156f4a1c02c0003c8b118230df70790000e6f4e077062c4000c2188fb83c800a1f0f81d07d0fc240274f0
]
private def chunks_g0_15 : List Nat := [
0x1602c83c80e24aba9711025d0210e309737e2c00012401b6f4196361640004688e0720c8778f0248cc83c80e24a4088a1bf1262bf0ce016e6f0d2203a48a154580009773901c8530a82bc581feb842bc000c31aa0e70cb429a4f0c1d0005ccba8770320010f8068149360c81d1b1c2c13a785cfb544691f0b10f2038171255d4b88779025d0288da87d1e578cd1e196fe1022c8140002b09203907803571aeab7a9403e8ee1e24397591816405c890c3,
0x184f28c3e01b82a785aa2484692804e0010fa2383502c2044f5df01c6e4248181276aa7801748b1882aa1c0a286c2123002c000618c4072abf0c8d047981f13e354920e8002ae55e3040c000c279441c80dc153c2d50b2234058005c187c0342dcea030014030ac9dd66a9ba880281f0275cf9e16a88d0821602c43c80e24aba8778f002c1f4578c318986703c590800fcc70140006fc1c8845d04088a2e202c2bf0cb739a4f0d2203a48a1540b000,
0xc4f8d45281802e9240b00087d11c068160f21f840ddfc2c038dcc001266ea325aa9e02940c01748a0ea310470aa870288485577080b0000720630181748b618239a0936120f98d88d64aa9804800184f28c3ebd382a695cf526216e9015912ac4651f40f20003e43ec2794705083c8c1380043e01a0583e87ec27946f4e07c153c2e7daa5276f44337a07e8dc0b00087c0340b04e10377f0b00e372126320932366e8d9ca19734585281802e9155d816,
0x1640001c8af1742ec585e946c22253a0513cfb468aac1620004308794e2c0000398c8a88580c21892c9573930a891057d031b11a072d0d3aa2bc000398d61482a393186cb87b2841cd2684388846c2c00004c8c8a8a358c4964780578000a4150b822f0b01e400613ca20e6f4e07c1411d1b84e0001041f80dd5e1200008610ea4c2380008410006eaf0740027543e01a014034eeb354dd4404e02c2e85dcf29e181f055f90fc206ef80ec2c6e4499ba,
0x87e49c508491e62c40049a94e130068f78b8b9093800356b984e8ee54eb8c838f30001f03f081bbf0f8068f301c6e6000af9902e85db5dbd381cbb5f90ae5c00e820ba663030a1a13c060590f21620021f0af1620805d0bb16185849de946c2bc000420805d4918000820fcba9220010f80683a0901383f081bbe038138308002c6640ba1777a703df96bd7b8b80221e482c5901848c27b22a36150fb5560d31e6000fa9fb3fa3447900018e35c26246,
0x477b5e599e81ae7a8c28005662151f08d562ab3298b10010f80681624448c58d379ae46833d0d9902e85dde9c0e49ca418414329c531ad5c8850538160006adad84c13a28c53a0d7fa157470964186100000e242130c21762ef927401247fba38509482900000e820a06114eadeb41861000170c9215d72a8c53e3d0a40006be496201271eaba04964943140cea927000c8e4c04c01a3de2eae424e0021f00d09c2c66b8672353205d0bbbd381daf124,
0x2430fa4a87dc6d284c30530a9458378d41ba9155dcb93d41bc001e83e4334c400063e130c39f249a1bc2022d0c0aee5c9eb4d234c3780019a380f41e993243a4a0d330e001bd4d45a8380200578dd340424811e83e1749860010f8c31850fa2c4c39259336533c60c4772ccc2800c6cab06a0d6bca7a1f28cb30e0026b04c01a0c8c28ee2486fe4cd9440b94d1ded79667a6f30df30a0000712130a1f458e36558359590de7ca618004959ac13006e78,
0x1ac3f48031c32200007121c5060cc18009ab3949518c000b9a4ac3e0923bc781c7cf0914c89830a618032a1b136aac6e24bc244a55098300060d0f84c0ac170c601524c879258a51b8b956109b11c6f0c18000820fcc6aa52546440004530b1acc780017a2faec43e02a7a0f924b1967c709186d30868470991346f0c50000b5874c30002541156c2a20820fcc69850013c2e7c3e01b3cad511a30b9e8c406fb387b9595d91a69171d015bc61bc0000e,
0x326000c29913220006a0dd0987a922ac1b0d26cd01920003621f1911a6914c900eb387b60305319a911430f5506158c8800c6c13250d165772e4f58df80c61c3346a324000f4c3e19d01428a861ea4a541986322002014b20987a469a440aa914c500087c0370518a9b063cc611b3066471412593235924e0c9660b95a0dc497848c180087c0c87812437e254c8c95cf0914c9406c192cd0c2b41b81592599100014c30065bc64a5509920003b971499,
0xe6f4e0746e21843ab33140002b0612de620000d6bec4964c9870013aa1f47501a014034eeb34a203787c0fc206ef80ec2c6e5eac00b553c049bd437460c6d0a58c461ed8e7a31034d22c020aa1bc0043e31e92e6c187bb0057091864939e15688e43461c002af09893b3c06249261c000520a88731a98300003437dfc3076c73d1889b046cc507d324644c9d9c3db26477125c6cc7cc386f0000389084c63f8d87aca163a61e8b65348a7ae5cabb,
0x3240032443e4931ac6b0f7220ac1590de4fa42c861ef3232648c2850a28b91b1923220000691e99e649171910a247e2f99100025c4cb11324001b6c450546440043e01a63c8d50d30e914c9191a0675522193042096e22b4967801261e119663c0004c326324651eb966ad0c980040b340659e13de078c9800310644c88000a415328c3ec023791b8873d52cd1d992000131258dccba9315a600966644000398c8a8a358520a88dc43c9a1ca3994218f,
0x50243957c991c093428a3645c25cc78009300e44346a0a28d8c78001ca39822a841ca0021f00d31463c5e8be40a931251912346486f9f11bc32d2305ac02628002b0565264428de1d83b892be50fa0c877ae767a450c900087c03634192a066442919323d434eaa461967bc108226fe644001f0ba664c0043e32215a358f722091865a7c20a4189acd5106f483eb0f3220032443e3106442923610e8b9588971362383ca2f0b0918659ef3780b8b9034,
0x10f8ca24c49a144298d8c0233b351df46e21869c98412914c419110825e4b494214644000cd1c1264929e03280002885346d7670088619c364f4c981aaabc4bc94214430872a43220001cc641cb4355119131e1482a23710c21e4c0f51ed1a06c2af5d22114118812e8b8c7800073442819d5574381220ce49b1a4288f484c210442e93220001c98fcba65e349881e8a0cc780007263c422b092c3807a46931e0001c98f1ea3da4b0855071a06c188,
0x443ca218b24983690285745e66400170c2c15c49a2f33000040c3e01ae1deac641ca00a86aa231f2c9221d5a067806fa4c1b2824ca9960012681c8871111ac2923631e0021f18a31e2fc6024c3140021f00d31e6448d4641ca63c0004c32a93070191a20ae8c88001a9800264b948aaee8aca1a2c654000cd1c1974261d4564e346f1e0554ac04239001c15c2e08e71e3612522e3106440043e01a63c8d50d32344281aba1c0934ea85148833b0098f,
0xa06755230cb3de7c74c01e044d7835b5d1326a8c780009862124a7d1ac4e15835acb263c001f099e628c981e0441adae89b354628001e831032cf8e98cb2869ad02a30c6280043e01a19cc507c0fc206ef80e372f560019615e2fc6024c15e0021f0af3326685e8be31f1a15124ac90441731065ce9f0860564fa2bc0043e01a2bc7299917a2f9264681be3a48f24ac9133c43bb00a91ac884d5040c44c427d2186680020987d7a7039762ee6600e820,
0x2490fc798a19343dc7c2a61ee000248f31e60021f4d70f81f840ddf01c6b5aebd53262f45f46849474435b5e43842e358540b0919059ef2e0088c98001ee44022a7d5f642c8580087d7a6fce072ecd782b99803a080110f24162c95789e48c34de79930017f0c518a0002fc6004549863c0043e01b8285e8be496930c518f235434c9d033aa918659f13de37e4c92535e088c5000098621248d6932494d7e732480c8c98000980363446b23ca8a8698f,
0xb3446a774eaa1a488918677f063c578f717a2f8e7a0c3ab40ca424a02c00340039310835fe89d8b45200043e01a48af4e0729061050ab314c6b453ae44283dc0003915e2f45f1cf7f8831251d5a063dc57800c92130c42b112c8344d9a71ee0001c927c0e2bc0043e01a1bc9112315f320c798a32646a868f81ee2f45f3fc494b90cb507a0675506246adaa1eb606f001a001c98841a8542889813ad78d584932c002ef80d8003e0000392477a703b5e,
0xbbf858072aeb3a6e4498175573404f0bc3f4055c00510a6872d02bd0ae618004059b10f8068510a446ca40f8c1e612ea8a1b9a039570175562769798500027b1604c9432e506d165766100004330aa187a92930ca0ca40009df73c3e07e10377f0b0f801cabace9b902e24d5589e11d29ca40401eeac6590d83e63dc002514ac14f101480013401c8da9a22bc2885246097c2e2510aa3dc002524ae194578000820fd28ea40de0021f00d02c1be9bcd7,
0x36a0014004534a0021c0453460030b84533e000ac00d2b0000ab80d2ae000ab00d2ac000aacf62aa000ac80d2b2000aa00d2a8000ae4f62b8000ad80d2b60028128833400277045332002ee84532c002a3c78326002a4845314002a554c2520005a43e01aac87b9851742ecc504208060f52de792f3ceff051309774778f093134d469291ee0003f081bbe0395759d437680c18170c0994c180087c034c34f1bcf7f82898494e2a10a98a0001f03f081,
0x93822a4e0011a822a8300091c22a470018281c839000ff822a82000e2c22a8000011303a7e00010f0427d000ffc22a7c000e3022a7a00011406de74ec0009000d2400008f80d23e0008f00d23c0008e80d23a0008e4f62380008d80d2360008d00d2340013e0454e20026b8454be0013e8454720023204540600219845402002338453e0001418453da0013f0453d0001410453a8002340453980021b845396001428453940014204539200234845,
0x5b02296c0005a0229680005b42296d0016fc22ad900010d4c29800083022a0c000d6022ad8000fec22ad30010d822ac400166c22ac30014bc06ac20017f822ac100083c22a0f00169022abd00085422a1500010f07aba00010eeaaa700166822aa6000e2822aa1000e2422a9f000e1c22a9400131c22a8c00010d20a4100170822a8b00119422a88000fe422a8500091022a440001311da3b00092422a4900092022a4800091422a45000e2022a84,
0x10e822b0d0011ac22b09000a1822a860013a8cd3080001315a2b400000c068030000080680200001806806000014068050000500b01600176c22b07000594229650010d422b0200119822afd00084422a1100083422a0d000598229660005a42296900092822a4a000ff022af400085022a1400084822a1200091822a4600083822a0e0005a82296a00059c229670016bc22adf000ff422add00093022a4c00084022a100017b022adc00093422a4d,
0x672000226cd0880002600d0ce19c0004c01ab9172000d281159b800dad0f99a8006061319a00008a03768b28000a8822aa200192822b1d000f6822b1800001c06807000020068080000280680a000024068090013b022b170017c022b1600092c22a4b00084c22a1300085822a1600174022b150005b82296e0005ac2296b0010f95fabf0014d022abe00010d5f0430010f95e2bc0016f406b140010d022b0f0009fc22a7f0010e422b0e000a0422a81,
0x4a68b4301d1001340421c202aec8288534cede96a0573a2000e883b076000e984508a00094045250000cb84532e000cd845336000710451c40021f30b616000a284528a0002304508c0014b04552c000a58452960024703b6920015b03b56c0023e83b68c000a083b2820011e80d47a0012100d4840027b4416880027b27b4f60023800d6860027b448684002645266800027b6ab67e0001daf25e4001818456060002628a5140035000d6780033a80d,
0xa4658c68ef1e0a355292a2360007e07e30c2d9570fc0013c53b184582145538a842a3f0002b2bf82d85cd9601c7a4f8aae1978ab1463655646ed8e531ad3567298c5624fd6a0919a01082021e0a69c048800122be07e1186762440010520cd156a00043487c329d30010166c05123725f0e14823600277dcf3a21f03f081c2cabace9f1cf19e9559b911c24dea2b11b4744002b20782d85cd9601c7a4f8aae1978ab1b2ab1ac2c6d89d1084101bd054,
0xc03958d1a011caa887a3212540003e07e10377c7c00e04e0c0d6aae6bb6743c9fd3ea3c8688fc86414c528656b5965db0346bd38c359439ba46c000670f81f840ddf1f00395759d3727985d0bb1603f00e820a61092678510a43dc7b800c2c24d1b0790a23dc0baab13c23a69ce346109f2b40c3709942e16f0d650e6e8fc00009c183ad76c172984df23d25ca499f1ee0027500500c665840f73a2244c2db11f81082011b306244004f14ed25e79ac1,
0x1742ec8dd033066142885257461870aaba7e8369f2b9968678134d51426a56fb5b0aa3dc0001d04135454215429914c30006bd38b00a012683955150d3aac8cf40f630a0003f081bbe074102ae6bb674fe9f5d923c81135e0a2684358d155334e7199c287374c1800d004a83f081bbe038d6aae6bb6748d87902eaac4f65930614435cd39c709f2b1fa9ba50c8d800438d7a136568189977599806814e699830008509505142ab908d2011ca4a800426,
0x4dd0985fc0c4cd94d029b8000e44c18510a41accfe28c6caac6b6474d103116ed031b3744208584e60c000270609004bbf2468194b8b8ec8fb426e98d33e0012a39284d388420888187092964728460f1b19e92c39538ed00b08b4c18002084198999e00009c1829212e60cc1800c3846a4b9980006307a90a472634001ca50c9fc8298c0013427014030c0011ba544dce4a7160106814c2a5eec01030a1252c8f34c4119f1f32b0c1800168ac87bcc8,
0x3060741024011a25df91c204208a690510a471cdc27f1c032dda06b4682f0329710b937498cda306000f5e524ff3575688217e3196427f000e4435a340ca5c42e18c31b154f6aa2472430dc0003d232cc19b80a214946e28c6caac6b6534d1030588bf45a170b7ccf10c1ae1388431b374c180004e0c1200977e47093f8bdca69a2065ee318e8c5fcdf1c48e48628d000024e888840a2fdbd85c83b37c3598c3205253f8009a1380c349623e74400267,
0x11f40d00a0c1cb434ea8fc00019cc187c0fc206ef8f801cabace8b63e26e64e0fc03a080f50cf1a27be190530a8084114d2c91880b885c318634dc0849a03026a8879be3891c90c1c4001684dd0d621dc11b8001858498793701447e08511caac67e7804e0c11840c2e2170c636f10f37c712392183f00027f178303470875a03f05f0fc0009fc5ee5355709c4f27f001bace8a7f0008bd1b42610f0311708ed1c6e0002b216c2e4ec00e3e2ab83e998,
0x3ad74f50d186414c2a1ef044195af06b2e2170c69d43da42cc68000fc60c539ad11e830ead0d2348047292a001a00c1aaeb3a2d8f891b4284a8604260a2ae90abd214a46c0007c10377c7c00e6ba1e48d8510d66e32caabcf10c8138656b446c0027f1783026ea6b0b85c03298d3700010e35e84d3885e0c081886b7591b17d965378532852b07c8fa50c46c0007e130aad0a09fa7e840d4d3e968ae4c180056448c5b0b93b0038f8aae35d99ccc07d,
0x94e22a4c10e9280d4c680058d0182989414caa8628441140d5068600cb253531850003887bcf332c496ec8530a98a31b20d94f6ec0ab15c2446c002b280d3602985460f74650a0d0c09528b14824b8a95dcb93643dc004951dc420889969e700a030540c0a0471000122488918f71c53207e11ba064a95759d16c7c4c69850a2148dc1ab358275558221a27bc4880003a7a8689ef042088d0adc42c6e00035e0447bc5e0bd4dc6145f985000206ef8f8,
0x1158a81ac9421cb9c710001ef3ced8996a323885cd94242c7b0e0e20012666a0041c58a31b044148ab1586531c40026c0f71736509300e3d27c4210404a632cf90dd31aabf1563641a878300f700029add81543c14dd998d0003dc5cd9401c7a4f88cb3e43749362ac518da50a0da2caee5c9b21121110f6d058a498002af92a29090dbb02a49956bb2ca614562252c24498004991c43dc7b8001692648d98d2360005a9851753cccb12502e4484a0a6,
0x11425854035942834d9cb9a2caec1a8002361012b403128110450a806b285069b3a2d2e55d91b0006149360b02a2840a80055fb1eeb64202a05400126173650071e93e232cf966454e1112a0dd55e26106e2724c0005a12617582c50aaf30a0026c126142a9c2225724c0020149524c95c220601142590689d362498000510a4a9ee6921290498000f74ae145538a842a46c000530882a10a8f700046c710b516d2673c1859e665a8c8ee2242505360b,
0xa6c1309180ea32762e28965e646c00649237a010a2e466a3dc50a150a3b1c5b1263089bc7b80017d9259f08a12c2845449834f8f04ec94214b2c5e4963080005a0bac9329d6c0961429be4c1a76b22771e20d3101564a35b214b956212124c00330c3e01d464ec201561265798961782f5acaa21c42fd3705a0b8d70532c41eb2608d8006472684b10e554c70630e200046872a0106a0027500500c66677ea56109d87118406a0545a8b6c1646c0a800,
0xa6e9343645c1f23e99711600005a4b9160f81f840ddfc2c3e0074c940690cdc89345421e4d4b21887807c000564246648821063dd261956e32612691422d1e49308484c1b03729722c001742e9230498000df3d27c4658f700184c2389112200048a931062211509100020842a2a450817349971220008d0e54060580000500cb6c0a80087c0f00a016a6c2469b81524448c33cc806b4347bd033aa8304a09635acd579ae442829cd7519028000d7493,
0x73598c109c33e4000dc1ed19b2c8c8b9a84c0844baab18d09c3639737000159b7224625ccaa0b3ca9886f9ed0008ad1b37132e334c8c270d81b99d1b8000acd4a0d632a00d312450ca37dc899700011d10184c8c634000f831e6143e081c2d324581b945424c7c000564616648821063dd260be566614000ba08e61253e4610a8a9028bc45093734a480d83406aaae9a41f4631b73e80d0c28001062211518400020842a5f454d951420523c01c5e446,
0x5c2194f90002f05e53886b23c72480c553e40010e2ae0b0341249ed000270502ab55c340cb8000cf4dc7c507a0665cc79b80f81fa64aae160611154a740a2f12609e55633c7c0005646e264882106acd9f0bd6e49306fab17369284c86b9a4099f69b80002e82398494f91842e8e4509343106c9a4089240d036eab83e9b800005a4bd0d3aa912b6d6c50e65c3f5df03aab9058c53c265c002b231b32441083370210f91973da8accb8001903365907d,
0x9143ee7301cd702e35911aaacd4db205c7b4001973e49490fc97c028d84adc9350d64072043da1f5ae0572fa0e3391b54fe65c000dfcac7f64b0cb2044518ca7f0009143e8906b2d702e252000ab8682abcb28e42e05e2ea9257086548a000b79781641ad1a0654909246f9fd0d20c1ada39000468729f243e8da71095350d64072044727b43eb5c0ae5f48f9c920e431970fa52a7c8001f21a0ab83e8906b2d702e1f2000aaf2c9f20b8178baa49,
0x55c7c8682ab1349145e0df3fa35c5905a4949140024849a1b03323448a000100263587c8004d09c047cf68003e43dd260be32e9359f1ed140ab8680d7490e603321f0dc65c000ba32f29cf68a055c34155e59136d758500e35ed7c32a484922f06fbec0d28701a06b99a7c8001f24a487d1b35e92f2604adc93500388a15040925b2b5b24907b4001973da27052e5435caac0702eb6465c001ed43e8d9af4e2b93a3926866490341338699ab394a89ed
]
private def chunks_g0_16 : List Nat := [
0x6bd38b00a8d0440984a8ba4a41f49a35c4fea05268664ce3413327f000a1946a45544914000bd17c9886fa600d6e6d5100043e8d9af4249c58041102612a2f92907d2686b9ae00e4fea052686672c3412da8d0002e922a1f46cd7a716010440984aa520fa4d1ae27f502934332671a09214300017837cfda0019654193a8100015c34c3b61290d3f800438ab8300691a09252900048a1f4481ae6b80382e06e49c9346fa1848e1a46597d04a7f522800,
0x186001156cc7db35653c2f1a7b0129000d00896061974921603497048a000628cf02e09c18246bdc65c002b232e9143e9ad35cd700727f12e26461e8e54a1b9290c30006a55582eb649fc002366bc088130a23869480028d43e9492280048a9fd4687d1206b9ae00e0b81b9528df43030d512a93e232c61800186c6034aa91965f4129fd18600126a4c17ca94002ae3e434155d1550c2f06f9fd1ae2c82d24a51a0012424c1aeaecfacb950c0010fa36,
0x41a235716741fc4094f1270006adadac613683734a0424eb4c5e927001511092f4cd249c34a7c3b415d24d4f19fb1d6300092f804758f0248b196a5032546b09081d354274ce88c93490d7d99d001a01292dd306abb2b2d3495965558cf5a8000d7ab201c6b146ac5a067550608d354aac175b258c0012927f58a0004b8a05c8dc946800424852e4a7f000168359794a40029b8c30f81f840ddf01c6b664aae48a0741025214b29f15ba10437b8590f2,
0x9b845a4d493200610000873083e00066a02c246648821063e0671df71a6464c2a932a1f44699d108b19176694941546c25c1220002d05c0bc9806c22d0aa971630005612586a90a928674002afc683615808411c92b34a5245c654002b393490ccaa624063dcc90f80003e26418f18697c8d50d33a49e819d54182484a0966b873c5e0bd54aacc372e4b768483148b18600324927d00b745e45a5a627734a0d24e0033080e24aba24c92751a84962e69,
0x4726740021c43e8d84a8600d2d650d057493624b8c9bb10680c20001f02443e081c2d324608c237224d598864542440009131e674c207d36e948c8b3e566371250910008d91b88440a2f05e8ca1b6acd528820cc6de469b700021823ab367c2f46f2b1732815256694a47bd1709b11db4cb91bc068674001844a464559b3e17a928c2000104215141910008d91b88440a2f05e8ca1b6acd262a5104199b29f449033e4682cb305c8db89306135434849,
0x1219cc073596b815c2e21f46cd7ae497d6288101c2dc36a7274c1a53fa3306f10c65da0d93ad80005308fe745b8000c225233a2f45f24a5b0000cee594502f0650db49a1b8bf9f40686b0d780e33a0012585e2de5e1140656be038d63143e0b51281142845fc372834500008f1c93d04056a0009a1380a6239000d68139ac6b61a5afb143e08a09c0fe3d08a00043c34a3d1140004686745e0ca1b6934370662fe7d0b882a33a00156ab083a92c2f0cf,
0x4509498385c0dcd65528bcd1c2355627705c92a480d33f26740021f6bc8118a21a11b965ace8e0ae5f4daadc45000172adf4a4c1ccea2833a0005e8be494c1c0021c43e1a66ace54870fca8adf000b60502e5216949140bd17c9296c00060e8a16fe594500005e0ca1b6934371f40685fd838003586bc072e5000ab5582b199a92925a280bc26c6b97834e6ac4a8303a237cfeadf0008710fb5e0c01a50d09b1386ad248496138f0e610b2160016c07d,
0x46c6dd0289317aacc412203ab4348d11622c0000b49aa1a90ceaa03488328662b110aaccc3a3b9667847980012297c33cc823463d146805ba8532b2e41e626050a0dcd29299f09100000879e804a485569add494c1d57ab3cb21bb15ba141a35c3340c0709a8fe8df1e60010e35e248124d589d1e6868300f300067739925628d7a4cac551a8a0000325ca490ce800123320c799d0f81f840ddf01d327401ad454295228181220016c19d0fb9cc0735c,
0xbdd3689a43f486c248d19d216000338f81e61f040ddf04132644bed1e6000db87d1e63cc000ce31e05a86a443aa058000f322c61c4309708eacc6e0de7cc814128263de078df0f300061d59b3e1bd33e6fbe623d268a51870003cc8b1b710c11d598dc1bccf958b070b41ad231efada086b6287803278db80030eace53b3e17b33e6fb070d88155111e84b2691814a9aa1a4db80010a6443668e54a61c0011610c11d598bd1bc814f7821044dfc8b000,
0x6b80380585c0dca945e218476c58f79fb04a5f5458690160000f0212fa180bda3b000088135c430e8a0002366bc088135c40162f51400b0007ec058de45000106035a1a75501800016098d69ae554d726400e144c51019349b415cbea815b86d40580087f171218e51ecc8d018003e4b94115c430eb7c8590b0006dd528bc3f661c6f1870001b03717f36e000fd9162fe1703724730e0002d06c62c4580021c43e42d1b0600d22550d249b13620d049b,
0x13c42d1b0a7558fb469a77000233663a1043324858c1b8806154d2c5382c8fe8db3f6910000a535a205720352160008580b4888a0d780e48a6dcc38252fa9dd409d5a1a0d42e07d6b802c0024748c2f940800b02af82c069b0086147a77001710c398700007810a3b2fa6a8468972f615515a4500087daf02204d35434a441782f559aa50cc86846a030fa70c4d2440007ed0e2b1a6c378edab313474cb9b5d1440391b1ae13e9100009014080c3e9ae,
0x4ba6619f40c4b794c618570b05c413e3645a30c0016f2e05e2060270601a5491717e470861a520dc67c618009a5388a14961ca679388c30014228501600016c6180ba6e97c33cc823463e86927a0680c4909412cd70e78dc178a9559dbb0dcb910906291602c0009198341e8850302c3ce6400b4881f850a5f235434eaa0350e23cd6d6c14f5b50a246216cf8058003e49126aa774506b00e9aa342275aeab360e1ad22000438d78c78220b17112333e,
0x455950b80001198af663a10053245d10b2e003a0622313b9656119f92f2607c91492c2f21325288842c0011f34a7248390c62067c005df1c2aac628cf41a154302632e0001590b63b00395767324e000338f8a6fb18618f30f81faef80e992ab80ec9c16129d4886132230c002b216c7600701d040ab83e9bd12efc8e10210453483597b0ca8d0798001861f03f081bbf858072ae9926e64e0934542c0618005642d05b0b93b0039574c90fa2087ba62,
0x5567ec688e20014c3648f2044d78d085e94e960c1800742084fd8f203a345559d613a3f0002b21f82d0710000994df248351c5a010a2e4216ac45eab309800045096a8a69c4ea232160033080ea3276100ab093290c5e8e21c400093e80306ab85b10b098130000bb17e301311700001312217035977c1ac97248bcc2600001c5c106a522e00005e0bd567380f689e9358c4829186349100021c84da3a0621acb2834002b1cb2aae4826002e09e5388b,
0x49846d5712a3c635555a48b0d9a44b9a0937801599912540000712a40b91d55a4812f9a71b027c00accc892a00109a684e05ba7b43ec9a20a460a6cd50bc5e17108d5244a8000cf1af241241e1b0d26cd011b0019587bab1c66214710009a1380f6a869345346180077ec742600024448c05dc1a6c30e6417009941e818e2a6e0d686a033aaa1c4909412c6b6b656dd855c1588bd566b910a11b14e0d4000e2254abace9f23fa3f26a98303a078d589d,
0x55835318b94cc415d181830002384caaa379a30171a10014c9b902a11c264de185000798073960ae5e095099558351306694a48b8c18003828181a60037f9881c4d50d3390a914c8be4a8002b218863c7124c30a97f00b3e10cb14620002543106c8e055c931cd25d30678c6aaab4902344b8550c08ac6200001c60d558d31a991d2699809a6d5cb9f028060c0008d12f8d813830c0093426dee6d69fc3007d4b634f23bf23306d5cbcdd28060c000e2,
0x32a001552b01086546f3980ae1711798300060cd084d4a4a972b0e240a6491b0972544a800307566218c89a10019a52922e324000950bd5662084322a2540015808511c265552b394ecf86624a09ae64f7a3042a614954d40d33567294a398468c912a000038184d49aa1a4c2800cd4ac502885566a4c6f3983de614f300e30680cbeb96070f98d0aac1a892826a150fa60c00057406ab06a24acd2949172030002344ba3645694834a4b406000c19a1,
0x18237a6487c428b74f78e242a135251e601c353002ac0556947100018668426a52c0297d5287ccacac664885174acc61800186ab83f09855697f00e4756294842ab349435061800186aae4864740a928c90c30002744f51556630d02e5d49846c6180025434b2e8c31860004c2b111d8592fa7c42a13700a4ac008182f1782540006212ac2663c674c91059a8efb9432aaa9580843c0038c188e11e649250d872c1556322e1880006a8d91be96d2e855,
0x9aa972b2b140a2150a8c400031323e5d55893124586cd29fc432b334126f000c4000814e7addcd926492d913cc310000c418663c950c219d327350820f877d2f91a728654f000e24ac69900fe204b8c4c09d5cc3b4802eb1ea7059b0de504135cb9431860007107e130aad2fe01c8e949252d310834cef8cd5ba4a8002ae9643606ca4c3c1974075df4be92b00a521c4000618e234213552e5656281442ab31833243e2151860029b66a56281442ab3,
0x1c078092b1a1fc4048129e39e0012424c1a880c002155ba134668e05a6928496423c0aa41760039e0004108614c850539b932a000c19a109aa972b2b140a2150a98300060f23e5d5589304f2b349161b0049b34060c002b140a2156eab3cd99090a84d494377001e605c60c000c431e651262dd10836076e47cd4922c36694fe218954a19294595dcb9c01260f112463c3b97410a1880004b9a055f26f0012a000ac16984dcd2921268d61da000621a1,
0x9504ed068003be794659d10006d4c1895b926a26680e280e6b289cf3060008d0cc198000daa4c1e84056e2f8230cb8851523f0ca4679cf001380f68cc3e0618c1b9749b944c180033a1f44867378ef298a3cc198330001f01e8404c31b746d09852b24794330c180099a744950001f030e9ba5f234310ca98331e73f2b24cc8f9a86c248b0d9a53f92a9432528b2bb973801414983c44903331e1dc428862a4188000e7bf192cb4c26e694a4a09018cd,
0x49aab85006646860c002714948348d0cc4fe280cea0d0007c13b9d11a637d583cdcb2f2106a431caca64c93b41a000da8f44ef966e49863dae5f28c982144517d2770013226692a12a5001e9a873403b289cf4ee000c1e47cbb9a9262ab4902684e586cd26824de00468934331830009c4c1a5f2349fc5019d3060006618330600026e694e27446fab0cb3724c927100093501a710007c1251833a234c6fab079a269e420d48639594c9927660c00325,
0x34a42483b47212000280580bc5f41c1404007241503423d915beaa2000c5c7c2822f05e67585051a270502e5284941478004688d832a8d0dc5e81382a26ebf4681f951a00123a83196428a19fd5fa0c2d928d0001602f2361408bd410000a05e16a05000093506a0d000468ce890ce6495752e220441990a770007c09509ab927b4c31b79428db2a5169728b95da0d0004a84a9a801c73c9500030683723e5dcd493155a48b0d967349a0936787000d7,
0x930424002b099ba614689534e6a15480e1967f41c10946826cbe85854926028109000a08bc1790a1260a1aa47d8a344da8d0004ab2cdc93daa924c12a0008354789ab92a09522830a12855151636eafb2a4b945caed0680046ca88dbabe0003d4851145f4a90002a201ca924a1373526a83e9424a0a88000cf1a67e415034662a90001afce6509282a2000ac266e9851e254d400e5444251a09c140b94a125051e00034a042fa0e0a01fd4007246b943,
0xdc3ed4b9520004244a9a801c73c9500030c600dba3684c3286de450587d0848004ee97c8484dcd294906ab054a3dc5d24e5064a946cd32a43d48f8f5001966e499241a001584961ea3d4005fad140b0a90001ea4288a2fd1a0bfca92adce63d40020d12b725580f7ca2a0c9528d65690c829185f04a8001a53924314680046c6484e20d0003d485114548270d2afd46cbfec4895b106a0d049b2f6530950003e092925b0741a4a884e59b92a0952050,
0x2547507b095b9269d548c61949203323455626c7b0009a07b64c0f6218454a92e8cb2bf83ec9419eabc7b00023053194e73c78548000f42024a84aaa918cbe08c32e214ca49500030c7b64c1b72144511b0a05fe4631e3292540009509ab93340f69093a92868b1521ec4308aae31f2be452a970dc8d8848006464148814d632c7c632862a4000951d42a4254d400e5b86088f2e82305f597309218161948c69944a8001ed5d04611c9ae65c2948aa36,
0x4c0e502a8571a65e89bafd1ec00158a4bcb3725564901a63528bab3a2c3d42f1780a0468cee7301c7e58a331058140001f00a0a919731f200440f40500008b91b6455772e47a8001eb84cc78cccac93323e6a1b092334aab6242812ee590c08d0660004e2981cb8d82123d8662d3b92b74660003e03d87b00019a381e3bcd01c241e4909000e68da9401ec000c18f5cac2f5262a509a3d88d67933a2405067324a8d97506e1d6b89968f50006d52f909,
0xfa3bc001b51e826ae4aac9a07b46349aa2e4168b14d9aaa207a85e1e8000950c61e8750931091e80008f11f5b6424000f4202c9c849149344617f8f4000ab1240661388d09500023e054c111e3d042433234c8a1541397d212000bda48058318689f421200323e6a236ab1242aeb0d9644b9a093780126a340cc3d8000504e28355898f0a000125050c2663c6c3974b83d88d19dce6038ca1e31a6c51e60ce72815524050001320f80021ec3341e9df,
0x1438af664c91c42732b24c5ba206ef9ad14a332dae3c4902700036699202c77e693248342689b138ab47080e58465d2499f0b05e24b6d3164bf4854e31747844e00049492c778ef0002ec610e21c40002c0692f0330d65df1c297c8d1245ccb8c770fd20ea6c7780004e0c322e0055e35e980cc000330286564983bc26e6949a80c280001de2fc6c613c8f9a92425d624aaf2c86012e8d0778001ec2f59f2a51e846a4d24333b9cc92aea1debf852a7f,
0x1e83bcc7e4756a3bc000971366ac7a00055946ad964505c3bc002b11da38076800114258ed0e234f984071255d126470ad34242832b09ba90921b082eb64384006694a43847080015042c71000350495716741fc4094f0e10001434009c1c3959262dd0f81f8409ad9928a852b3e03046c4e0001c2134c920d13cac4712151c2001250e131e38969addcb274469ab51c20003e07e99238871000563965560d4a7eacc45d3e0d488f2a4b45723840008c,
0xe8029830001c9a49520001cd5b12a00139a8d9260013fe8011b0015aab610b0015e2bd1090013be780fe0013f27f0fd0014568b0f60014f29f0f5001582b08f40015dabb8ef0006658b8ed000628c98e1000a4c2399108e001250c410821549b9703c084116009a0accdf0cd11caa462000560ac666821c26381cd0c40003104e537c9297c8d0e11dba016ee565a613734a15420298d689d1380033080e24b26476e561de84826e6949a80c76800,
0x39acf8e60003aad9adf0003ab712dd0002bb472d800018f520630002b59f2d400020e5f2c60001a71aabe000287142b6000293212b50002b2538ac0003032faa400041741aa2000212cca9e00019b1029700012efe29600035e9828f0013a53b2830000100aa770000f4912710000f891a4d0002a8941280001cd4b1cf0001c8a59a70000f03506a0000af699a00000199e19f0002dd8b1970013a4b29940013a4b31920013a54a18a0000f424048,
0xc9890321000bc9a32f200028d3cb1f0013a51eb1d0003421931c0002bb4c31a000172e43190001493ea7d000144dbb18000218c899100000c0a313000408cf19e000315602c00001d458312000224e731000012d7ab0a0000bd4902f00034e5b3080002631b2070000ad0302b00008d03823000031fa00c00034d3c2780003525eaff0002e9f9af90001d902af3000392518e400008600ae60000493981200004d1f81300034e99ae40002036e2e3,
0xecae0c98e10d55349486a00014920a41000004b62760009d821843001b18798f30007f47e0fc0001304e34900000c233480017172c34700000cc5346000901f934500000c0580b0000082333c0001c9ceb3b001aef6db3a00033b58336000ce56287a0001e83c879000148a41480001e1a4078001b1a533350014648d3310002d4591a6000698cf19e0002617732e001935fab2d00037b48b2b0006680319a00013126b260000501ab250000f43786f,
0x326002599cd39a00283a8750e0028a2b756e0025a2b95720028829c5380028e1d23a40025cabb576002819d53aa0027b9dc3b80002ce5b006385a58000ef4819e348b82548002b80d469cc992a2a4cf1a427735a4a80003e30660c0001106e53c04ce1082108b60370002d05b0b94bc978002b80d549cc9b3c6909dcc084007e69ce79ad34e000b896600467c003e799e1041e83f33e6280040f324c5c9480081e6518b8e100103cc53170e80003a075,
0x6ce0005b34768e000d086a6c60000100b0160003fb3b0f20002587909600028948290000538780f00019a9a734e00008b316c0001969a765600004b2b64c0027499a3340013bb264ee000a299328a0024486a6be002170746b40035a87457200000b1356e00002848090000779cd50e00085a872160007a2b71e80007aab91ea0028aabb6b20007b2bb6b0002841d56ae0000b1d502c0027e1dc6ac0007e9dc69c000768fe69a003528ed6980015c193,
0x721383f081bbe67cb281d0409e82935e7da08b440390009f50e0550ae1610d24933f5e0779cd33e000c41650b48693c0000721f8408a8bbe6b42716503a0813d0526bc8d8528223b276c5e24cc78138002824fa8711b27a06015452a9f4929e027000bf81381ca8c17a2f93d30753e931b682504c7c9af0510fa9f4d6a461967c74c16d058264d5039000620b28f70b4ac32ca1a6da00300a4148200029043086002748026d00019c8fc1f8002da929,
0x6dadc4000520b85d5b6b7100021d412360b85d5c836d1b108c60282000eb4180312ec195328176da001590b416c2e4ec2ae0fa7c42701d0405992034511a25d708530a818032bb41c18ec6b0dd58c7ac109c309c00115ae15c2000b28f709c9f589b194ce6c0c40582cc09c1463645a1380008410b33a1305184e3586eaab12eb79898000ae17133a7d0008c919854360000418871102416306a1bb0998985136009d340552521380005b5293c8c7b4d,
0x35c0a0189293522344b8995c214c300657682fc604cf9bf8ec6b13d3d6b724098c0001383e07e10377d5759d16c6e4ab81d04059b64a8f6e2631baa6f4c6171c83d91767a98e04e00015032b826ea00043888190366124cf9be144292de180e408f4972dc17131865292630782a8318000fa9fd1e4084110d1638a5d7989e37cdc4006162ca24db88c81b055c603900ae1711795700109a681ed0b8499c815f176f74ac1576a655c0037145e15c2c175,
0x1b36f14e43109c001572afbec378f0957001354275ee3aaa700b05ea176f28691a1c88bc4215751e930682ac1be731f691e99e26c2700055d37098532649a38d084d4d055c0004e55cac8d31f51a01380004e1bc65c26ab33221380000e3ea7f66ad361b6d7c6acc9d54bcc414d46c613434a3009c0001e0149d303c2353749a9c41cdc1a6c13a6418c0fc206efd9d55c6b5ae95703a080948657b2c70f50bb3ea0e4002b252c2d05b0b93b0ab83e9ad
]
private def chunks_g0_17 : List Nat := [
0x2fa1542c2493700026a9570b035db11ccc8c479ccb240002c8ab82504c6fd029b81943715999109a91cdc0005649c41c8d03707ac0f1e51b567b2339a370000f11f61787ac001fd2ae078fd8d11b4ab1aca482ae001574cc32ea702a8570b16f26a8253045e924db20586840018c32e094131bf40a3286d8dc3c668426a4732e000fe95703c36cfd997000378cb84d566644c60003ea7f479021044345799bf2ae0000701d04013b0998f992208aba8f,
0x5678012368c197650a998d001918c688d364634004d49c9764a9c9a97839c741c92a6000f21f75656534729310aa4c001c57cc631921bd564078e18856e4d7c0008d12e264e1a3b5c2c900000e03a080deb4511a25ce10210445ed7086530211f09b9a19a38155047000ac5920560b934823b9b1b611c0018d734e6c6d324000138dc613992209920d81b36f14e431370001572af72d8e80f0de7318002bc31648000d09b83aaa72de50d23434192025,
0x342418ea8c42ae094c12902946340050d34c754620003701f42398dc2663dba9e3648095cd59c5656f14e0cd1b431026e3a03c91923e0008e000e2b2437ad900f3240003206c0d9b789194e3750007b0f763a556345b200031aa72de37504a5f42a8570b0d90412b31ac924c680038ac90deb7203c214e1b75000d7c128262fa608c681e058d8d498c519e918c68005582344bb594921a515b63000a4f1d6513f3225498002f6608c68300c0e6a64882,
0x1e482c23dee7c2a71ab9a1b783942e0d551e7308f39999f95328aa908e001574dc2614c954af8ca842088b27652355001508b8be88f5ac1aa000592882604d24aafc1ca11c000f808e97c8d1a1064138dc1d504a098c117d536dd6ce5d9476180bd82c5260c80049a4f81a49a94a442a6d4d8006bf84dbab243aa0000e82031a6e00050d3aa6840004e37a2344ba0e31a0004789f41c1380050d064138759d531b2cb09a85217b0ab84730640024d50d,
0x394124002ae9980f02b858c745fc26a8b1aa000bddee2f847c26a8d394140000501e41266aa0b164aba66246c00c58349b75679511b849000140591fb3fa3446d0db55745543050000ab9e4850b898eb2881830ea0426dad0587e46daad1448d8529ae628a209a1f08bc404280001e482c592ae7933312360062d6b4dbaafca88d91b89514418156cda2685ec5e45c266478ce9b50920000701d09211e5961331edd5e68e036ae692edee5104cc23800,
0x48c7e4699330005f1cb04dca2ea0838000c01a5248e5000aa9595c41aa000d488d12e26515a0e47602c9291a5d4b89741020160003e802016498d71549ce590adcc41aac243497d2fc1956e1c920e6940580020044521af81aa0000597c2fa5f82686523e7294680b0001803492a2f64a48fa4936ab90059e351a7285e24b09a02c0007d4be1388d1a1092000f92e504411cd584931edd5e484700012576a9c342356de11a1a09242c17c2fa1348fa8d,
0x12ea1d15d781ca6740017b35392c3008d12eb84b200001784cc7b753c6e58cedee2c802c0001e3d8d90688da6b2920ce8003522344b899456b90303952c800005a9c3436f08d0e41aa078172edb649242c17d5fa47c9d9c91cebf805800bdc684be8215da1406a8000162c88395b03cf29f30a03f6355158d0178a94268e52f802c0008d12042eb6c9048c56c0028f5809188380001607817107266356d90e56c62811580b0002344810badad8db2651,
0x23c0c8000f74ba9886e84704e0c0190320005e315636b6aaf82ba2d08e002f731702a1aa0798d01c1f4deb4511ad26e29c31eee69b58602f4e57298329a4948374e39baa34a00320000d1b504d0dd376711420640002634906411c249ad35c0380582504c5f52296405c288c7e136eaf331d00b0002882a8585396f2d92491440005115b266d8c728a0456288000c51a0aa899800266675b26513f07e46d0dfb22ac05137f63093834a2b14054c51000,
0x55c49c938003526b44e964000ce479aafa6c3046e600992b0c26a4a24e000458a54408a8498f3000233660a5992305578a20003e0195ee3424692f87c44a212a417b4481348fa8d3940c80010755c0c8c61fd7cc8246de009133256184d4940c8000c219d3252308bc00abc190000177069b5c51682d85c9d801d324f8aae3300c8d71af24e0743e88f044138d08e47c2bb02e4e226802c000821060c80e8201e66e0d0dee4ba38159b7212e375cc9cb,
0x3526f4128262fa608df08453663c191570018b8ada85184000f19e4c4836d236005a613523832000062efa5f2346841901e24e6acdb08b184094c12060300004e8a7942841ac1270003e0610b22af2c9230d81840015763a32e308610000640941317d305734df8a736c22d4dcb248d801578d8064000191272c80c80001d0400c8b21276ae6848d0e4bdc97c3e081c5771e6481851e73074afb260bdc0c00055c060612917db0bc6d8d307606000107,
0x1d6a40831970005288f49a318000e49d43d04048080051eb02652634085e8d12912ae6f4e289d2b600049abd09a1b90808e45e1a509957000038f31700982301866b02eaac4f4a7c561542b97a098000fa9fdbdd8ac68cd50bc8bd58dc9118000071782f20c0fa9fd1e4b01ca4ca174e7c328d12f6a465388c6c2274472c20932624b14051a1300011e23e72424800098d240c07e1302852f91a092684dc0c22ae078939b9116715b20acc6198c0c000,
0x6b084053a061166d8ad80013a2781588c000132ef95b3442301c1e62e0733401ab13a841020557581711784c00066d451cc0b9804da9cc0019ac0baab94e278e60000926324d1c929a6d40017b2fa154d1000bdc0d4463622e022cf09e5638810bd05c9a538b00a2f14e7041a17c09a5418708c0005e0bc95b33a660d5e8013aaac628cf4208113195b00066ccc1980003206c1709380e13197b4086740018c32e724f41015e42135a19800046a4bc9a,
0x630cb9c93d1ad0cb80051eb0131a3b2ae6acb209d14e3cd5ea100cc55c0019b2ae90079abd09a198be0696de55c0009d13c7154b97a57a6de694e2c0255c9a30f2ae000070203cd4c1601704b03f1f30f394e3f00004c2b65e0c11d401c0baef8383aba00d589d55745dac210098000cd9d59aa3206c17099f695559df4228118e1d50001602f36245e820539d50007980baab2e0279ac9ccc5615c2c2653a8000562d473273000027118aaeefd17,
0xd14811841570000381802f3047300b94b1682e4e8a7d2f41552e94b000780f31e71969f4bd0554ce1798cdc99c07b4a6c97248c34a580013e008a5a7f58b8073483552272c26b02218c387e0002f01381782f000abace8b60983f0ad81dbbe3d8db1d6116704171cc9381300009d14eaae8ba101ecaec7b0001f8684ab91a3440946a8fc000038101e6bdd8acb80f20453482f4d52ae0007e5df2ae094131f22f6609d097d37e18042197190361318fc,
0x32e5c0f19e4c8e34c7e3582b61a4be8383c03353725299b374a113792e469810670009be5b2522b60000702705e1602f0174cf95b472b119a380f014b0003f0d49b237a22ca59d82b66881c19816a33e6705c9385c28d5c9420811378fc000660ea9980001542b20472c2b1841e33aa000bd17b4200e02bdc94fae5a8d4a719a780cc0002f05e4cc17033b91cad95b00078cf23341a655c1c1e019a9b929308408842e4ccd9ba50a4b91a09256c0017b,
0x9a538a85e018483509a0e4552bb19408f00030cec0d531a0947a97bc63240be8604c63d4001a13440948d0d51aa0002718d04a098d4e6337c7dc422d81ea000101b837a059ab9a113f42c8d1cb23cd966788bc00aa4618001f83d47b210423a02e494b3b019c628cf1861602f17d4dd0904f9c5d1d2701c0670009613184e0d26e4e28822fb29c1c1e0186000338580bc5f533e56d1c78d588d384827c669c5070780338002f0aca8b86709c260e28c3,
0x66d2686a0002f05e4180652f4131494cb0301300004c116130000b49923dc44a6255f800478009a8194bd3950ce7144c89b560b172b2661160004a0a657a2b0371e14cd644338009a8194bd01838afc84daadc8f9596297030a99c26000128299552afc78af4370c64dd647311e61740600000b0317069b04c0fc26050aaba2f4fc338f51ecd610821103a23cd69b9116714128842fa1a68d170cc62d5f231c0160004789f0020082705d0bc0595b9a1,
0x2e072c8f4959344400c000128299552bd26613557aff0d23f26a86e66c52c004d40d23f26a8187e45c156e47030000451da1f015de4bd0a9eabc5d0d400003b3099b0982d45b347938f94534a709800047cd41f81313ee5655a3d842085146798e603052e3510804c0005e8c08651f8002c8e56124ac07b000bdd3707a92138a250532972f49f6c89e694e7306a3951a80004c89b55ab1533e561ea0009e9cb10c26ce2894554a5cbd17b0b81264c911,
0xd23f1ca8677ca3d9332520dcc54338001164226a038d1455def991146abc692ad116000300694224200008b071a28abbdf28226c458009a822c300697ca3f0bd8f62105c0f1e471a6ab44d26e42c1b8458009ca630da91a9328848400030a46a4ac991dc22c0001837a52e658600c3392ec90123d2564a1080300000c08b662614e2bf2136ab72b14158a18533018000250532bd41cc3c26da5202478a4af6200b9cc280003052ce2bf266226d56e47,
0x222799868f64ce1787a8000ae162f754f42c136d682a426ad433800a2f5e1ac2872108410885eb92ab72b267098000261d80ce0605ab4715822c1c68a4ff916539e13ca55c0c000d92aa849094560f98b81e1c8e2b0001e67ca2985608b000228ed0f86c5984d15ee07019c004cc1a80602a8572f4060001782f2060d5bc9cc25c198ec4c8a72c8f4959344400c00003022c33b31071a28c890123c528c61707ec7847b3de108bd9621140300026a060,
0x6624043d0009a9392ec93b928bc48f22126c000d03594cc1e83d00018c344691f41a80003006921084d43d784a499863800114258ed2aa6c43502a8570b04cc638c84ca19c0000e04e5e0c16613361324e1cc112219b284c0003d4260b44ba3dc260009a83d66e04c24219c9fb0d0bc99f2b0f63ccab4429cc0980002a8570b153cbd21609b6b509ab50543d4004d40cf370909361eaab0b81e69b63d93e86530219c001786b23d4e29a514c47e4c9cc,
0x30a0004689741c52c0009014066d556494feb1558669cac319330f600003b3099b0981e85a0b61ee9f4bd0554ba130004d40ce3f13e8b5cb022c3d000cac3d9583e513fa090a0670005e0c68300980000c04c3b019c3d0c76c53304494b399270172b5815959ba04d4ff6950985e9209b80c00005881851b7409b02b2b27fda72410985e4dc52c000570b03d41654f56a85826a1318e000bc02c56aac32b0d40f4ab0b813640831e662664a536c9c49c,
0x58a25d089120005e00104e2960b01aab55602732b0d426c8126d9384cc9488091a932cc5f29a633ca40760ac00003813978c558a31b0470f42d05b0f74ba1e8004d422419d33a7d0bc605088650f4000261d81ec614d107a6620e2f719716a2b02600032f2667211f1f868d3ee56b92ac0cb80029868ee4ab0cac99c2f481222c34cb8002f0138c694b364224cbbe516a614c2800070cc745101294bc57b10c32e0026a204210e5a65a1094fa0958647,
0x17a98b475c9cc48547100015995956dc94601352e4a73c0798658cc00099e0c05a0bd725098ac0017b87a8300f4000bc030bd732907a0e09a33364aaf11e19f2b0cbcc529cf3067000989371b75f20d0e464214e7b64a92130cb10338001f0388260000301303d1d81ec2b06391216a19c172b55619586a1364ccb144f85c99c060000566b32410985e4dc4d8001e67ca22c338a64c4cf8338002240b95aab0cac99d6289f632448004d40ce99d0205e,
0x23524d75aa226c00177af6092b9c80136000a80e523a2343b875b22224000e45a514e8407b0000aa15cbd0cc0000383d49c11e330478002f019cec1121ec2d4f09e518b32af595707019c001e33c8abe666001ec9b937e5d4081a4bdaad07024a650cd9aa3d8002521ec24b2103441e6dc7b0003c0798f3c9c3c6abc65e004dc9487b6427e28541a1b7224001568d11eab108091e92afd8881145ec3d800124234fd87a80001c19c3380094ecf8b82b3,
0x3b0ad433e3192098c3290842029db108940c19c0006713a278e0867000ab41ae56138351561700a0f24ca9c114e7b4938670017c87106719823cec1a22fd3305ac9c3c27971e6470717ac62b1c1f81710217a26d33dd78f60685f026a157e2c382849351bad02800026d7257914c2f84d80012523524d903222045e8001a3092500a63202980009b04d2f44948d49392cc8881136000c3824c9351bad0bd0002f8ab558cdd42484c7b0c899450c2f136,
0x1a655c4e26e408930842521f93366e86e2812288f62f6044488500f0006787a9e8294bc57b10c1580006995b1380000702f9381e83389f52423f213f142b6b41a1e71682e4e8a5d0f40028d08f19a380f008f00099d8c88f00085162a67b93468e88b93c0334338000a019c6388f2fad8a660891c5270171c114e49c8d11f3461400000e04e31c4608f93838844995d008944780055b958560c719823c000a47e2ad4155ad42a230001782f209c1608c,
0x11353e64a7d168b605607a0017c87107a3b003c661a22fc3345ae31921270f0e470706f6f589f4289fc268a799f37ce417a61c524078003c67907b03837b7ac4fa14282b142685614e99df8ccbcbb468699c819b33e6f97a61c524668000ce2b04fa7d7c223c1a6421ec000bc04e31a03f18cca33a24a8d00f00078cf200f1580e3451571ea404a511e928bd88600f000780f30cb15800007e427e3342702103da8104e14d7ecbaca800f00003c560d1,
0x3462700001411e050000a611e23c0004e0f58c64808fa345c131c9c408420bea1014e7141c07a000ad44602c118000bc03509c0b047ab51c478cf20f6a2ed61080a738a2708417d0f42b01c07a0003d46393823d2507b0003927a35a0c7000224ca9add0049db311a34647c478000f43446989c4dc8112625299b3749bb022358bc3d00033c3d4f413823d2503d00001c09c178c711819e4e0172e0ab0178000f43883388f13e19c000550b084466800,
0xa0001572af92aa30338eec00c9526246644490649e455ac1c4920f09a19c000506ea41c1297d304a6c2800092a3ba4c8671481402800055f8ccf76001be93033800b77914108225e8790fbe430a0000dc01809800045096336a15070a00306ac519b403c0841164541e135698c63d60bc0001d0404864a907030000a9277028001a4dc1a6c0602605013003c4608f1c40bcec07a19a5f44e01493819c0780005c0e00a1c51286f00a00014e49c8d11f,
0xc00ab44920f4941343d000149917122f4c0084826a470a00004509650a838500ca0306d851ad309a83edd81ec8a0600002f0981402714b1841e8c681e38a28ce182f0000973197d30463d4d87a0001400f067b761e85908c24e818c1025b5aaf4e2850000dd559c9a4f880c465f33e237c46000933764348ec1dc4614a88c000abe4a8ee4061e99149924849cf22063981e8000dfc667b83d0006b0d6650867000142f906720e094be9825363206c246,
0xa00002690123c60ad682109800044e45396d948f0320002284b19b9922d017a9c34246ade0a874247cd182f000881060a005e6ac519b403c085d0e5441e8ec26dd961e4c56202f0000380e820ca883c17c9c175b255482f000abc5d6005f2088f31b74dc32e6d13092a3925282f00097c8d1a105e0602603203d6ef1863a1887c46d9ef0300002808cc601e8c682504ce58c129b19c63d428920640c80010704a5f4c129b1903612308c000141578dc,
0x3c2794688a600070d6009455429c001310068ed87815216272b6a6319e7859f0a600029adddf2c8a8ee128d8a6054c4e00092b330462afc0023c4930f41e4024d30d2e01a4f20224de6dc4600055a31c691105d2badfb11411e000525bb042089569e43ee2f046000234140128320986088f20f12431c2800001c074101b80a01ea4a8b5939b24b828f7cc2992c4a70f4000909303d0c3c9edeb304086e707a0004681904c57a83c490c723c608109c3,
0x4df5b58c20f2163080023b15898c6448c934884560001b1801598b2001765b01e647622d9f1fa4c42f04580092a00cd08eec5ec88b80eb9344008829014c000460b5138298590921466ad879c141e134808ac10868ed69055d65244600018e2b0590252f65f4c118c0c03206c263164002f58f241e5c0269e13cb334688b20000851d98214e630640d84c62b00028f58098c53800138298491333c27aa538a6000ac19900318e054530a704a608c6170,
0x24e7050302e3987984600066e27143909af6695aaeb42b4d505300011e138a5a1014c28c421ad11e000e1d1acc65c0530006044bcf410c2716b58709c000abe4a88c55bb1cf20d211efd89208f00024851a0f0576b4460002341315ea0f12431c8f182386094260000a02302718d296094c10c43642244e663c6324131850000cf8b849a3192311089c000230530b51382c8458ac18431012ec9bd63c8b849c3c27946897a118000bd97d0c031000263,
0x2343901901d03d6ed768492fa47cbe04d61ca34058000ae160bfa1609a124000d51980c8072a9c001264e04e1682e5cc91e3923a9979306660c8002aa09c140270001742f4e60492f69802b04900026061850001370982ec5de138113e10b89f537850146210d191f2f6a5c2700055ba386d3301f6cbc748ea534140001ff5f2479a08fb6701380007a3b01400f5bb098498af1540ce23c5a88c09c52c4e49018422c939082fa094e284c0002305308b,
0x4960bc000550b09241a80055e0d01aa1c9b81793d4e527e0d0000570b0d726ace514a90db287c27e6bd7e15106a0001a21cc561682f1a812b0605e24b0680002b858122331ae0a51446102d17f496328151d70680003f673064001574b3d66ad02c05e4380bc001232cc3302b30702c051af21c0fc87c332a5178a0142034030001adddf4081f50f85c43c0580005c0bc9e87e0312ec050005c10b603c000350174dc0a00f0314d81784c02cd5cd0d0b,
0xccc5a8c0180000d0178600ca1990e35d08aab5141aa1320bc0007c2c9324798ba55e0d00021843e8a0c3821338a845e2ad05e0015707d0fc6a5590d611a860300650cd8ec0c0002ca06017ddf0681243e8326b80b82b85c2fa0581c21acb2779bc8ded307f40b0006b62442b85806b5e143a782fe92c150d4092001590340fb9cc1735c0ae5f6d9016070921d00f70680015735b1a00d41a00004e0a14f83217c0bc1a6b306a8702d05e3000a8eb8ca,
0x4aee402e016000951576d00bc1f4bb0316f6058002949e463da6816030052ef8340701f40f35c0b8d78131ae05c76c5e24c6b40500035b3e41613d0380004a4d10215da0d00001d040598660146bc0890e07e3b62f152a1f0cc05000018bbe0d11d82f0701f4b31ae05c124ed8bd3bc0600002504cd78b6b18092001ad9f20d29e81c00043087c85d6d5021b98c02243c1f4d60340001803297305e0000e8202cc7648381805e1f43f1ad3522344ca18,
0x3a080948610ca124660162e01302687d0fcd710f85c0160010e59d0b8179d684d000058b80180980001c2ae0fa1f8239a94801240008d12e8ac2380016c29c1c0002ca09813000bbe762e2834000098138280680e0192aeb3a2d9591d404c0007c1cc104219b28380013224e33955c3e03f2b21682e4e88474ba0d000166198158328162e00601307d0fcd702e21f04c0010e2aeb3a1702f36d04c0007c19156729d9f0bd4c0060004c81f00585a8b6
]
private def chunks_g0_18 : List Nat := [
0x5aa2618881400003b10adb578afc070009d4b042919957403c0a59658f6c520a0c0b4172ffa9801e000070140862d05b0b9c38050004eaa850f82083f3339dda50151122280b59654e1116cb0b9e6659f1026128832fc0150008766711a13a2d50c85f74e492488ee63c0980000e30202f082bc57e058001c6582ae80792402965963db1644494dda4102a0000712163c10c5b014000804a400f0000e40aa4d4e202e07846a6ec5c07814a6c0d19a826,
0x56421a39372028002e95d656603c00390af22d6ce87d0fcac85ca530be1a0b882840e8b407000b57a4dc800d000a515ccf2d76d35ae07d33e594f927a0a4150bb02d2e2d7819a3c3b276c3416a0c4114058000800fcb60060011315180d0161a895193078118a2c0900a01876b4c54ca0ee0d36c426680a80fa5a228071d854e1116ca57b816c4cb26f7c52d65c8be75405021040bf02482cb694240140018eb1c73c922e01a6c88770f11ea2d58d90e,
0xe42bc8340d02d6ce87dcc6dec0b0002ca058b6042696174b50290665c42a834b633540a831d642f34764b46a9ac3ed9d02a000bb5b10a6054e38865662f51c64b56205400390af22d6ce87e4a62e5590340001040b026b6203c14833bef72f5968e10b92d1c016000e405ad9d0fae3c2f8682e20b503a2d04c000075b101e0a419971bee1540a8161662dc5c20a4da1482ee784d22f502b7f02c0026901406214a6a8160001f840e4e462054001c7,
0x62204d7844001674208431709b429068438110002aeb3a2d95908143617c3419205a05d3284300173c0a8432d8108225b101e0a4198469a42dc5c37d10cacd050bd40aac6009be4da150472ffdaa054000510a5354106b25b021725a3808c001c857916b6743e87ecc6dec290542ec0b4de89746e1100004102d6c40781e0445c6fb85f086083591740a5a384240137e1f51a843001354294d216e2e1f30390fba9d6c085c968c42180017ca3d34839,
0x7302d1596da6ce0a4bfb4b30410c13000b9e09ad8ecf04c0001a0cc0525fc2cb3901c09813000528ae67934d6b81f4220292fe1582d23c06b5e10d28706a001f08cc066871adeda0bc9e8d7831088000058156b93203edb1b3a110f93ad0a4130b65fc0841f040b5e066174fd8bc09c2cd0b8937a80540059d75a1502e97605a12427000b3aeb429068438130002aeb3a2d9d68685642050d846001674b28442d8109a585d2d40a419bad2e26b02aa1b,
0x4c0027907402c0000aa9904c0d73e0166b93203edb1b3ae605a2b23e5b69d68460b01a4bb02d092054005cf02d6c767816000e401a01616b6743ee636f61603497605a1240b000528ae41acf269ad703e9f24f41102298253e1c0bb02d2e27671e0a56ca1f10c10bada24d408622fe088e30350001a10db5b03a766fbb16730304229db48f005602ad08a001570440d01a4bb02d20e1100035bdb40770d0d03b21100016506b9f01335c9901f6d8d9d,
0xab8f91db03c4a41da8f08c000b28570b8d780d21c0fc0ca573f43a79644bb1a3fb0906f035000a5809a7a02a00002803012029a44e981e64d8b80604c0340a87b0fe2032e4ce6b8d36e781616a2dd1a8520a85d8169293640d6d880f08c5b02eb26566292f92d8d2138423b21168b38068000be190228973748145e0bdd209a423000833a9052690178ab422800ba23842e98e762b604d0630880012a2570aa17c5a0b959c1f8238350001042116c,
0x13ca90528498fd0bb0fe0cad70b884604e1f6070813560d400032042094ed8bc17aa94371de6bc064190002ca0d42b85c498fd01921c0640015096c1780ec1d8000fe200d68460014a0061756ba2051fa7381c9e8b6a4a0dc1890f96804e5cc3483b000119ae00c0fa598139ac6b6068eda7a03c5942c00c0001941d9760180300003508c1251f87e3e4118001db03c088ecb5e2cc1703703b1a67f58b0490014a1a00460fc8fced81e81c0ec94846,
0x3ca7ec578d10a0000b30650921f43f2b216c2e7681e308ea4843890456138002ae06a1724e01c070124000b71707941d8004aeab85b0350005942b85c065974e88b81728151787e5640c8004d05e791f3525416c2bc19000a5016d4a01631ed342303b0185d5ae88147f0394fa4c178928ed8212ca15cb99882cc09c06000a500c9ae00c53e2f9fa40e2ec194b327e06a39617b3ec560300057850e8683596a03c0a8b385e1a892c1a80006a2f00600c,
0x6dc2184f2ab19e3461206b322d3a7fe48092000b304e0c21942487e2d4085590b62cbb401a8002d80c81ab9016b6743e87e5642e4704d010878c139680c2195190320001381382c9672e4b686e724069782abb64ac81a87e06a001570350a62d86c2b28483e0408863900d4000327202d6ce87d0fcac85c9e304e0c0b40652ec06cb6ec31acaac4ba3765c7147c0510640001904e04e0b259cb903c5b437392034bc15585055d6c83f2b20640005a8b6,
0x2da1b92b835001b40b2e6338a3e1a74ff59c2e5841e24ae0643716d06a000191757222e55907e102aba4e01b0380d5c096e13caad8e0540d3b68190000dc95c29eda1f0e08348350000c81ab9016b6743e87e5642e4f184903a09c141652ec1955b20745a1602f254064000b88610ca5d80d81c464214248e06263e0de9c55dc124002005feaac468975dc11d1b9bc042178b58490000d42487e5642d85ced02ca074f1835000abace8b63cb27159081,
0x4561a42996e0a0000b30610ca1385a9e13cac20270000921405a8b693806c0e1e538adb87c34e9fe738688af0dc148b7049001b40b281d04a714f19e40322207c34e9fe70442aad59a368280002cc1843284916a784f2b0809200368194042094e28f869d3fcb5ace17295c290490005b02496806a1943f04e16d2700d96d0dc95c1a800da059423e6337a21c4822b09c0001382c2da1b9c901a38a3e029a5716c2e4f18490005a03086506a2da4e01b,
0x428ac2a98b4a81482800009c140bb05b03479c5a0b959c138001c51f014c2a34e9feb385c9e72dc0642d8000380a1b708538a78c442ad1f0d3a7f8da59a140001710ca5d80d81c38a3e1a74ff59c2e52b8510a45b8270002d8124bb01b038714b688812c3e26834e1973fc28a57172b24248000ca5c41382c3c8e3cb681a0a61a47c37b0920001a8490fc138280b693806c0e1c512c3e0998af0dc148b7035001b40b281d04a714f238f03221c4b0f8,
0x42088b4865456218fb41118c0d40042c0760c83d87f1000d4bab911721424e01b0387147c0492dc1482a2570640036816fcc67144388812c3e1a70499fe8b04284e0fc8ac2a19003206cf3850000ab5668da09c000288534ae124000357202d42707e0921402d87a034071c906bcc6790b28272d40a95b2b56320d4001c51f014c2a16e0320a9c906b3161e8001760380a0e29e31102585cce4b228e42d8002e218432976036070e2a3210e2487c2b5,
0x1027fd030869beb7849ac919052a728890005b84581b2e2194bb08f000b343508455c2b5660bd4d01549488b034f801396a99e218154d3118000b596e05422c000e106a2d8448815a22280d0259a05b4b6093592314161f606a000fe96b04232164cd01262280007a034071f70890005b80c81b7dc1e8000355a22042d81a040094fb8350005ac282e60b6000e196e0546f4b48651368d0280000fbaa166ace102211660bd06a068103e006a001bc01e,
0x920250000871103e11b06b0a21484588f2cc1942e0a71180003e87e5642305c9c512816dbd8520a93480cb2e5563591b88667c8006026e0b6000b80180d73480ca0017a359558995622500005b0a214d1b88612ecf9370c06e416c000910a4170358e10b616c004d20325b82a23710c25d558d69a6244000871102407c2360d61442908b11e5983285c456230000a91542ac568ae77ed593706b58c144290350b93383e88f034070bb0651182d8b3089,
0x67cc4c6022d12e71e6f98c1380007082004a5b4b61f7178300161290ca11d799be138000418871103e028b4e9fe2305a8b65641f8408982ca170bb0652cca084d02a0585a846000382279558cf1a99204d000040094df898000ab83e87e12071d590301722302e1760cb338b302c3f22fa5f2c81962300022b1c20943296d2520b0460000b6ab85b2b21022304a06b12a5c00c05b000144294d517f2c84588f0b859832a6312a002690193902184f424,
0xb6224298540ca59a469c3126b204309b2dd38d9d91c9564ea54c4f2002300023770606c4309b3e87e4141bd126cec8e4ab2612a4448000327d0fc82238624d640861361e48e4ab2612a42d80011216c0d01c9a41ac0c34e6ad050288521182705a8b65641f8408350b85d83296613a7fc1802c2da0944d03500033c6c26513a00070825130210b696c5b00d4161290ca7d984035000ab83e87e5642704e0002e00600c0000a21484e05c632214bb065,
0x14c0000c8a30a6150b70a30008dd31cd49c8218969c84722104d8a30504ee550a789c29a54b573e824c5eacf1460002a8564d8dc06a01e14e000811042683519e8a60006f6f71290ac24d364a917a7d0111346e04fa298a30002303e87e1440640d9770ca5981502c99e25ce188445c2300009c0a68dc4b9bd594289f2ce40507e45eacf1088e4510001ad6c80e9f4144000b705446e2184baca9a62f5678841acf967223913800166ace102211660bd,
0x9a0211318b60a01f43f1bd46825c28000598b38408bd468218280938221400008c16c29c3e87e7ca06c4e05346f3904b9bd472210e1acf17a7d00f08c00029c409c559224d1b0863900640d9770a6194b302a84e2f4fd0a700028c530530a81949496e036f941502c99e218fd0bd84f38c960935924e84dca989d13c830a70008dd31b839c806c4312d472210e409b14c0a09db730aa15c2c4211272a62744f20c298001bdbdc24db993e952c1229902,
0x102211660bd1942b0590652520a81616a158000fa16d04a2c8002346ee21a69ce325850e55c568ae444560002ee14c329721182d85796d04a594539f30605d0fa0bdc9015e670ac102818460000540b0b60254e87cc578002da094539f37b024d17236da62b0000c519032ad3a4c1673949714d9c02123f93795829c002cd59c204422cc17a32a469c2126b204309b9a738c9613a9572a627900118000fe8ce1181442906b2d622c479660ca170b2821,
0x6acb18280500002b45736c6acb182801a038bd41587d0fd339f28b614e1ac2885c2ca094b64d0108b3c5e8ca3845b40f1660ca8d0434e329322b42c7b182000bb8530ca5c85382531c5b4160a70005942b9744d00c06b2ca40e29c0008c0a21ac560b61822056882b9a05b4579660ca24d360ca5920ac000252ca170bb0652cc29d648933e6b484302b056001f2cd40ca4a45796d04a29c590bd3e67e9ec093847380a6986da72162793818200166ace,
0x10ccfa7194928715c9ac7b056000bb8a70cba384209945c2300008c0a21ac5602b178303470841305942e26b0560005f0bf67c2144368e5622b06549013c2c8e3a340ca4a4160ac0005dc298652e430c460c0d1c211178982ca8b943d780ae9944600017c2fd9f08510cdf4162b11942c86180010e2211b0510d63083e87e121338e385c2ca094b682c2cc195158c2000260b285c2ec194614be178301358c20002fc4ea6b59a2f0610003fa2fc60170,
0x3a2116612917a9913406018c7d9ed82113670b5422b14e0004388806a8d8288520b8385da0ab1726400dab20fc206ceaae0a133c161296e2140000be19eaca9802a5567e84f0bc84e140000bf180b181a80006a2cc5b8b81821400d01c0563e0b80180c21acb308c9b22096a2625b0211bf8252ca8b943d784b4265f207d0ae8bc1580025c4724d08c000bd5ab0c20561f43f3e499cf945b08c0a21ac2e16504a5b0b682c2cc19725acf17a328e1234,
0x1c21a52c8cb08e6f5312d410a078e18500007f5f307d172ab9596da0ae1a470b1c1e67d5598bd3f60783d00069cd5a0a0501293444087a1542d6ce87d564244288520b83866a8bf1802b0421c303c4a4de89b08eb405ea690c0140000910a68dc4309767c9b860372122000558b95641f840b820a4ab84a0940007f66888117e301370510a41707099003206c3d0b61582105387d386b3c5e81e042990631f60f40016f086136b5a138d615800166be0,
0x10824d64086136f600e9660ac5ad9d91c952a8898c57076001320e117a7eb240215ccdfc49ac89b426c98b3b2392b03d0004c49b800a4c39e2dc5c03b14c28c1d800320ecc2a0bd4c73502c26c0ada78b3069000b34422cc17a16c448534c89a42b85b0001400d01c9a41703716f040094b616d058598178699a2205f70b67c07df258475b0220df0500002ac5cbee0fc2604208855cc70fb2d80d2000283bf1f05c26a87ab3a1f43f2b21682e52f057,
0x3102440002004a5b4b602f2cc0b0448000b62f4652690ae9903d00010e2204c2361c2170398003fa2fc600ce2e00d5ab03b0fa1e8398b67ca06c4e05346e26cdea630ae5cc1403b0001442905c3209900d8697ca1e8000a203206df286970614d322680ae1cc000bd1acb29678990d20001d8510a4170b79904c806c5ee480b62d9f2eeb042b9a682d013624e6d1316764725603b000b31668840b60003985b16c0ec298541461a40dbe50f415cb9a2f,
0xa68acbb27d0a00005dcff160d387c0180c21ace2a2a034599028bc4ccec6bc0252caa1d1127d076000159750a02cc5b8b89a22041d81a0381cddf8f82e02326c8828f4b51a126224c2f0aa9605b0d49a89630560017ab560e61f5f28b60d21e82885c4e0339320730005dc29a690ae224b787a00073c3987a5b02104c16f0ae171178730002442885c2de1e85b4d41121e8001770a61e85b0892def942b97345e0c0421c713624c0bbd819433a0b41f,
0x25218432b08076000444be1a7340faaca6b29982905c0d63841096b0580005dcff160d380c0610d68a9028bc1a29980c0007c82d41d87359c1400d01c0405d83296604e06035a66af08894382700014c2a3030d4a95718892ca4a0138b745aa1d0382caf0ad5335c804e0015b2c604e0b05f1f904e00065ac91242596c0730009f47082004a7dc1000038a01290526a501f8438881203e07f0355933c9a70b71974025f0be9c07b761d01960b7c42c27,
0x2ca0944496d8642bcfb025000cfa4809e1440004388812c0d43d0bc3f47384e0be99e818b30610ca9b04e00059e2502885c0d734e719651302489614395b2188a93589227000177b600a829cd3128001578be99f37c8f495a032b487891000b4a684e03da2fa8094d95a40d91b0022a1e8001c510e2204b0f806a0b05a8501976443f2c817c13842aa905800166cd097c7b469926596554ac35069e5882800099c0ec160bc3f67380f02a3780b0001f5,
0x20619d333010dc45e13c9913c140000bb9fe2c1a70f838a8aa5381a0388145e0d1558278100b57ca0b0000b316e2e16882700009c5c8180580680e09c16a28c449709b22300c0005ea224600cbd1c248464e5b221fa54cab200224000202ec14c3296645a22543d784cc1ad198a467cad45788900021c440960a032ec887e5902f82708555228c003e599c1f8518f85ead3a8009c138000128bcd1c2919f1ff40c598308654d828c000201449b82e06e,
0x1001dc138182eb3445c82c04a2d4519c5034070100c05b02144908c9b2bd44497747014c0c0000a00680e3e50fc1e8128bc59e7384933e3fe225035b004a0004388812c3e01ab4ea001e85e1ce1125dc29a310ae8b03d0000b81b9160890007144388812c3e01ab4ea001405e2cf39c7ec44891036e055a86e0a6078fa8d34de140003e50fc2444a1ff590819600910002f94781e128170b7894000064112b5112002704be3da1405f0d3a02b2a56d30,
0x58d58b86c317c359558974c432e1205c4b00800002c1808005f0d655625c4ce8e0561721202c0009f41582c52c988b80be4000b0004d52dc1b85fa6e058000480a04408ac298542dc0ac000250f81f8409ad6ba6ad670b60560680e35e3e45941805c0bc7fc5fb6d04a000fe8bf1805c13706b0a21484516511e17015800026048fe8bf1805c14b26e2dc144128001522d05dab20fc205aed9d55c7f40d1ab6bc7c8b285c0bcdb4100000640ac3d87f,
0x4a002fe0122dc14429a1f042000100ab172ac83e07e102d76ceaae3560840d01c6bc7c8b28300b817ad18bf6da080000250420c86003b03aeb4b284d0b00840003205898a068a81440c80026e84c2a0510320001442906b11e0b0000211800ec0e9650ae1710e0210000853140d150288108000422a34001d1449b8b306112a084004269a01482e06b1c2084b58210002ec1d81d2ca1342b85875a0940002004a2a85ad9d0fa1f8d6b5c47e9cd591ae,
0x2e20a7510e51a78f0529c61510a40c0004f41a038176437b680dcae17480921020000a845e0180348fcf935edb45943424b0b4060001db4f40a4345f7db49ccb68180004889180c031320230201662dc5c0250340711f87c0fc205af35d3e46b0b28300b8179670b62ec1944eb6d19c7cc060003fa2fc671706ac0843f0816ba6ac192ce16c0b1af0194380942c5ee0505d8b705304a0001087e102d74d5ace16c0942b85c4380c8002631c207432929,
0x75a300e388610f3411c47273a470904871ce3a152030000094558b95640940001b05b7dcb682c0016741282500009530e4d168ac812800040eb45f8c03fc064b7053bee0b4bb0250001482a0688350a85b020000e42bc8aab3a1f43f0340be1a0b882d2ecac85a0b96f621c444d0196ad8e301949e5b4299a1686060005285288f55c81669ad703e87f0160614f96c7e85da076da0e09e8301f22e20a5a596a0160000c0200340711f8812edb682f868,
0x9382aace87e3c998ce388701c038000186b93203ed9d0601f040a1b0be1a0b882975a3001dcd0cf814cb6819126d78c5a170b40600002104b9f0180000300c03e07e1036766703b1662e33e05475a3026809319cb240c00008c89b26a7b0d0aba4ba750760ec000530a8d3a0a16e0320ed570ab59c118000b516c7fdd68bf076000180250fa0c99685f0d05c414b7b10670914ba41320c0000530a8dec4396e03271c1900016e2e33e0530a9338b6819,
0x9a032d648b93ce28c0c000030068070466b81f51f87c102d7ace9f22ca86c2f8682e20a42d0571662e1d48bc9a024c652c9030002ce8306f8ab84e8570001342307d0fc71e670861542dc4bad47dc7f8602ab56635823000b3a1183e08199c140598b8cf8151368c09a033849ac908c000180ad55c2882800010e220e304d00071ece88610f3396a5a30619f0298548e49b4604d0470e748e12090e39c742a408c000ff1ff16ca7557030000e4264579,
0x8c000160460fa1fa670aa16aac85a0b906406c16971bee17d96b562dc9a45e8be1acaac4b8529a5388a74e15a0264160002ec1c01937b1061366cb0c92e47019000b3a0943e08199c0ec0d82d2e37dc2fea4db4219a74142dc14a0d6c951f9205e2c8126b78230002ec0ec1d8007202aace87d0fc0d02f8682e20a416ab21685d9bd88309a064c596e0641b2714d92560b00002c2ec0603d87f101a043bb5c99cd385a8b782814c2a16d0328d44b088,
0xaf39f2673560fa08840ace0c25d80d82d2e37df526c951e5b82ee481b8990110000a6151368ce2dc0d40cac91268e0431c60c20003081b05a5c6fb85f2dc1482a05d2ca0e41106516c5d364ce429f21c9f47c8a6410110004d2b385ee4b59819400022b889905ee483f6dd06005b16d390a7c7c26914c9f0220005d8298544da300670352dc064e388608c8e23905c37ccec8e12090e39c742a40c20001488b0b3bac5ea640b80002d8bd4c8eb82c88b
]
private def chunks_g0_19 : List Nat := [
0x1025c50d85f044000bb46104214c2a0810983390dace0be5c42e0220000500d01c3e40c0568bf086050000250f82050d85f2e20ec168140000880d01c2ec1343800e0282cc5b8b8cf9339ab07d0a69b45f8c019c19430881470218e3093592038001c710c8e23933b0c22d84c1f30c20008e12090e39c742a40ca001668930f2470904879572a47f8610000b03e87e38f338430aa12eb50ff0c045a1900a0140000c0281c75a8218160000582cc5b8b8,
0x3ee074fb01d0009c0398be3fc114000b759c0e80503b46a1a0381760380b4b8ea410a114e183a00021c4409659a138428cb55e2f96403b000e40128b94a6b382f8680fc5c51a82905a258bb05359232ce14be10a376140250000940d01c3ce0940004904406c169710be5b82925404a000bb1e70920642a16e0440000735c9901f6ce8141662e33e3560440680e17647e1c0409f269686c2f97105214d368ce7522f56489338c296140140000841102d,
0x2d45b829859c9b2c92c018000e42640aa16b6743e87e068ac85a0b901c070169710aa180b3a4fada11c859bd10e8ac070002ed4814a0320c198cb8b4b01c0a4b500e0000600a07b0fe203408776b9339a70b516f0501283a0fc0740d81c05a5c6fb85f2dc174380520722e6723218b04b4229bd11b1287f9049060500008812cc06c890395e114002690721cc5ecbe37b92046a2c072000bb0530a88d44862806a0740c81a2dc0740004517368ec88d3,
0x4400024818036070b70520a895c0c0003ce0880d0180000380c07d0fcd72670aa5642d05c825036070169710601743804737a20c1580e000decb706209a0ccc58300000c80d1c709a2184bb3e3fc301b9025001676670180360701697104a1743803855c2a4568aec9b33dab0a50a53481996a0c4b5d4f4d317ab300c00075a5b8310bf18062c199fe04a000bb070030068180ad55c15c5b0607dc2042821b09a060003ad030060000bb17e0c00c833,
0x1362612807803000166ace10226cd78876760740016e0320602e169c402044da7310e6f9ce818000b382308135e0600000e0f61fc406810eed726734e16b0500c0220fc0740d81c05a5c41285d0e00ac239bd01c0011a96e0c41984388812133c5f23210aaa5f58cb04a001670b90768d4290542ec071378be55e215568bcd2070c110000302e529ace9c21f890022036070169710aa1802382b37a060001760a61503017146a0a4486283846845222c,
0x100000380100e00004001008000010010040000680400347690526a4eae0060090140181300b0289d8070b316e2e26707d0fee433e1d20e20600d81c05a4a41105d0e03842903859c20410a3714a21c128dc178fbc3281d0020016605b181004fd8250001c93696e0a214c310bf18033832ccf2d40cc52b5e06a0745b26a17afac49ac910226d2807804400166ace10226c3c81d0005d8298544da2fc600ce0cb33c528180340745b1f33e40d51c081,
0x500c53d1290bc191af16d06c0c80003d00a008020080300ad3d1f21c267c1865b4962f05e9dd06c6b0d78310600009500200801c042a117892f34a4941bacd568300001a020a9600a008130e12fc07c1580009e1602f21c04c0000100801c0180a01805e5cc948e54335e0779cd04a0001e83f090004010040106bc12036c6c5b432219044000c980c0300018b80b0280000100400e018030000040100382601c0019e00101800207802016001b4001,
0xc06018c2212605d222ab11cac41c0000a61500200701c0191aa3810c24cdd02b0001041e83f090014010040100601959db636ac1a0b84da1a01597303e3842e8200400000c2ae5642d81a00009e1a02083f00a021958522e60800fa2f5e752c6502000002007006028061c8d791562e5590320001041e83f0900140100401002c0607402cd355cdab6ba200408300fa8781281f1c20c83827acb60c503a190c892c5ea4e0600001e80100401004022,
0x16e2e007006cf8a593683a000030070185642e4ec1a7062a59da039000120025cf0700e41c00016f4d82083d07e020060181002061167c0d0150b981fa96a5a10bc3132215b90390001043504800a0c9590b41727600fcd11622f46b2b15562641c0000820f41f84800a008020080180601059d0f8206efdc703f344558b8172d7470e16b9eab815a56b620e32d85d46a24cdd0864d42f5598200000fc008380a41a2694e245e24ca34de0700026a807,
0x10114340261c2d6c0f84500000c050010100e05e0bd49c1909482d3ba0d8d784500092c010080280613d1f21c21582d249af04a50d2870700002083d07e12002802008020060180600803d87f100624a94d11702e5aedcf46a1a0290542e607c709b11241752bdb15b0ac468bb106c5b432266040000208480080300c0200fa1f8195b1b560e41c4d11702e5590200000140380c01c0180a0180740e50f2b2172760d3a9603e14f1b2ab1ac9c01c800,
0x6024053480300883e07e1028750d85f0d04a414838d4492468e3c14b0a4541ba08c0002083d07e00c0534801a0202287d43c8742306852c1c01102d2521934b01f1c25b41b35e0bc0880004107a0fc018090140340401808c11d25b4b0486bc16b5e252191270be35592c4bb3a4dafa08b0460002f05e8030140040424e0c87749482d06c6bc238000820fc018090140200c02205aa849486449c2faeb03335592c4bb1a4da379f40460000f401801,
0x6549a73c0580001041e83f0060240534801a0200c0479915e6e784c0f81f840d9d4aa2e55725609c090f382d25218c280861b0fa02700008200c0484e05a4a42fa9744c8f81584e00003404024046bcc689e705a78828000012020f38170661bee904e0001041e83f006025a40010300d15907d16c2e52985f0d04a416a2d12f8d8e3824098000550ab01c0180a25508e0002083d07e00c0480a69002da301669aae6d58460fe2010e8460001041e83f,
0xf41f8030120280c05a1c36ac2e02dc6c86555d176b01680004107e00c0480a2521542b0646569a6eb03336192c2e00014010401809010740169290be191348bebac0cdf405a00010401809014d20355cf01e0a4199290be1902c07e10218c42e8ed4e289570b88321600000400e030070066561603e85a1086f8e30970b00000680200801c030185b06c02b6b21c207c2d00001a0080200701c0181a0b316e2e1368526e607c7085d45ebcc5e0bd,
0x35811000001004010040e16961753d24b1787741b1ac35e0c4220000820f41f84801a008020080180601004604c1ec3f8803125490edcf04e8d4340520a9a2c7085d0876c4078290664a5d8ad8108110d98260000512a25716c10c00009014d200680809d6c6d58580b41f81301f0486b0130000820f41f803012d200c59d1c2099368431700980004107a0fc01809690034040180740d15907d16c2e50e85a0486bc169290be190d50974d22f9f405a,
0x1a802808018038030140641f03f081bbe69dc881f1736770b2560560ac0004207c100c180200802c0607402ca7da6ab9b562f81287f100874128000840f8068080180941887e10286c1b01f0486b012800006024040e1696154b51290520d80003e08060c00802010030220250fa8783824e4f404c130662520a4169af048d2cb50310001081f04000200802008018d74408440fa8783827a04a07f2d8314962f0ee83635e094000010101100f824,
0x10cacc5ea6b00a0003518300a0c8220345642d0ec01f1622f86b4cf55825c2200016e2e0210400d400a68e7c4da174380e10a4b99588dc46e219598440001081f0403060340100401003023cc8af373c1587f101a051a85d1c2091c90520560002103e0801a8c180d0040200602b062ac83f08155d6752aa560e01106c4cf10ca5c9482905a5a8f3b4b0480ac00040006024050080a0d2d358da2d5a402200016c2e42103e0020212983603e090f2031,
0xe061f80440000200600e028d744083a0681f41c8390001a8c180d008032e780f00a0a41984e0882042801fd642f011af300a000210400040200c59d1c2d2c2ec294d62f55989e1a2ab0280003060340200c0fa1180feb2178bccdf09738c13800042080008020081c2d2c2ea3546792c23000084100350010040d05b8b8cf89b42e8701c214811af317aacc43237088000210400d460c028020100302207e10377c0fcd1b3a2e32d8e10baab8514cf,
0x7a0fc01809014d20228220260483ea7a43d0bb510290e04a43216d01e0002083d07e120010040100300c0306ba2040981202a9c9e32618160340000d0040100380c01c0180a01804c5b01282bb636ac0287b0fe20340a1db9e09d1a85d1c207c1200f0a4079d7ad4149ac96c0050001081f00d010030028390741f840a1b06c07c121ac00a0002103e08000da400d0100601d0345641f45ca1e0e0875368444e014c3312905acac1b1af0480e8000d6,
0xb3a0592b0259aa1340c824044640322511a396d3582200015034041019b68128009aa054110000100140d01c3ce0580008807a0fc350480040101004d0325b429864252946bc22350e0540000100401003808016030070060280169407402cd355cb1d01e0354f96c81c1f840b5d4360d80f8243580340000c01c0180a07f100874078000820f41f8480040100601804c0340787e1028750d85f0d09e89481a0520e3512491a38f052c2915071806800,
0x220b41301b2d2190b70110001041e83f0d4120008020080200602001a0c83e07e102e445caae964362ce8164ac095c10871101340c8243c0054c8064252b786d65b2d6db842cdd28525c8ec6f1cc0540003d07e1a8240010040100602601a0881587e55d6745b0164ac0966a84d032090b70642520b5288170440002083d0060240506a002035590340982d85c84d04894c2fe2805a4a4158000820f41f86a09000402008018080068320f81f9c88b9,
0x180341907e102e445cd9d02c95838025db4e0843ccf1a6181288320001041f86a0900301300d02a1ec3f880312089a74ff04a8d40882b0602d85cab659c0880003c004020028163ce1240c96e0600000080801a07c121e716c7901580004c0440e0110000f00400e00a035c88b902c124128193200940003c010038029e709206cc80250001482a06801a10c1100007a0fc350010100300682202a0ac3f2aeb3b2c85b0164ac094089e70487800a800,
0x1372b254c4e2040c400041090004010040407f8158190340907096d32017418000094144298640da10400ce228d21c784f5512a388682b0000040100400e0200600e00c050068479915e41116c057a041903102c0c02e8e1048e48290160000f0010050601240d96e0600001e00801c034128520a8e445ca570640002103e0801a80100c01a0c8188165641facea560e00e36d0360560b4948600560002980200a0c00d96e0700002103e0801a8c1808,
0xa67cdf488613607cb985f2520791687d3f82f411a6476738dabb3b2384ea27ca926a0b8000410780fc240010040200580c04005818b4d03f700b985f2d20781705332006df48861368b4fe07d17a08e7194790e4e99da899ea38c170009a93901e00100402c0600e00c0140681605d0843e92d32008428c2a046d345c5c01272a49964c90e3c67a82e0007a42083f0900080200802c7cc0d9f43201442986417b3921096925a9ab2d93b9a021168093,
0x2c2a4550ab15a2b8a24d13a504840ac60600b8340542e607c7085d070c280c81a9a82d8191f419c800180000820f4010040100980de9e2da190948380001041f80101a9b46702e16c0c8189f403e7e4170000900980c81b38e2184d8310a214dc18310001041f83113e9a42fa2d0620000601617a1a42d87d0640003aacd0820fd0b05b0020980b08417b06e7185f25851d16c8703ab7c74e5f0620002083c07e1a8240010040200602002c0b80e4d4,
0x1041f86a0040200602001a058172b20681f45a0b61733441f0391800d41d4133b8cac2f92945a26519a87af196d2d82e0001041e83f0d4120008040100580f82409a5ccfb85f45ab604c83e0001041f8480040101000d02a0e45b0e09a22fc1a9fe032068c80642528b44be361320a1680bd3f20e80006a00e03802bb40340731463638e219b90390001041f82001a058598b71713473e1d24db0485f8c006a0b8170000820f4008020100301000d,
0x2ccac2a3839a874a090190342d05b0b99a25b43202e16e0f8600ce3e80c81f0004000200601617a1a57987d0960f8002678341a803816c518d917084d1c0b80004107e1a8240010040100400c0400340b02e0f81f840cd1b3a2e15703a10e22026819034090c80642522740acff176d38c50bc4cb5e143a6bcb688c0a80000e0380c00501a059c14d103407055aaeb462881d0000820fc350480040101001506a1340c81a134640321294ca05c14015,
0x16c7e0190430013500480a69005829cd317a7f00f2e637cced6d042000024f98d90800c81f03107c001672d10181f4200000820fc0482601a0c81f0b903471d308869a614429b8307c0001f803012029a40082dc190b48292d6d2e680843882184da2d0f20f800048004010131fe0560640d16e0600002083d0d4120008020100301000d0600543417303e3842e85e0700f83f0819a22e2690190348bc442ae02eaac4f1c802a0002083f0040101000d,
0xca498ac9552acd481f0000820fc2400c030035590340fa2db146365563591685f0c89a4188000820fc04b48002098068161522a8558ad15c510e94124dab181806519c0c43f0818401005b2c93e624c118300000240083019c0f80f82438e2182289b08611c6c8310640c4004d400201c0600602c14c2387d9bc51e718bd3f8b996d0470008580200e00c060dfa504f2cc99da2d2264511985655011c002c95a20100607d1266fc2280013602806842,
0x28034121c42522185b267080e96da09b064339eb8939bc5189e44e9044e4080000820f41f809014d203500101a0440b03007c1f8408490862e05caae0940902682c0580001f84803005d5589e0c6274f9a651901280000101c0167092024c564aa95608610c0001801b674248006a4038030161769b4218000d40341f0b8172ac81f0000120283500101a0581f0315640d00f82416c71c4308712e7dc6037207c0002083f002098068160602cc5ba6d,
0xc8b6004aae1710640180000e0600681616c05d330a23e67f06500900013c2083f0060240506a0020201300d6561482a1d2824d3a7fe8b1c21741c4d46140cc0c81a16c2e41816d0c80b85b81045f8d9170030001d842016020b600800011001c042b60960c00004f006024053480020200582601a058548aa1562b45714469a1482a5c03a504b45ac61c21741c4d0108c28198190345b43202b020204200b63e67f06502b0000426a00901400407006,
0x862e05c857048ab82500b0000040380e00c0340b0a91562b536ace16c321648930467cc050000820f41f8010040200601804c034098122dc084321442539f1590340fa2d05b0b943a86543d78132025da01135e090188090004a80080200801c0400600a0585f8c04b67f812207050d2cfc2272d62f47a56467f1d26e9370120002083d0d40040100401002c0602601a059a6dc002a0b03402b0061f840eda0a5a2c7085d070c280c83345e2104416d,
0x240002086a0900040200d044048089bb03e0900a8b9b7935029a9c458214e2029d31784088005920100600ddb82d4659f702a0002083f0d40080202001a096688b902406c0e1900a619094c2116a0a2c8cbe17c7e0090009a80f00080200e0200701801a14c559bb03f6f14e02f2528b05201e3880480004107a0300180b0d00403f6da4381480800052c0380300d6560400004107a0fc240010080200601801a0243e07e1021250eb5d02286c2f80a,
0x82a0980000200801c0896c0440001e83f090004010080180601300d02c0400787b0fe200c495269d0508d8270221a029054d163842e83861408812cde16b3503f26717832d568a43e62fad08110000040294623b404931559d0574ae4c504a0000601801a0585b0b94cfb70398220001041f8010180341123510e2204b0350221f8090b902b3788ed01040c1982add1a2b293289e0c6044000ff21ec00100000d40340b0b5076054002ce0180376e0b5,
0x466211f58170000040382a1a005c0f82405605c000010080a80f8240560c8fc1479c614429b830540026a04708578c158000040100380600a044111f31c2158192331085a9f581908c0a81500013e004020070100300280d0200899dacb03a2d811b4b3e606c0e3eb70814e5e81d0000040700600a0588e11d90e3a4752a40520000080200801c0400c00c014068030447fa6789b032068120e1696e10288532d5388199469bc1f5378b60b70682a8d4,
0x1a0580182204c1245b87d5641101482a17e302678863fc0641234b466211f582b0013540380e00a045380510a6cb015000002008020070100580182206a1341234b0720ccb50290000040700602c0880ba6d0522fc601262be584ab352232d4c13000030034598b45640740000701c0180280d02c00c548aa15a2b8d226d99e748430878240a40bcd10802d91c0539a93901b81700026c0200600a058130ce03ab2a6f22d02e06c0e3840a708431069,
0x801c0400e00c01406816006088548ab15a2b8d226d59cb466788610e0285b01b1908e16485312608da5beb17a9a8050000d40340b8ab1702e5590170001a80080200801c0600e00c0340b00302e074130490582dc3eab2056cac1484405d364412d499e25d598c0748154708243fc05c0006a00e0140b00323925c7c8fa93021991ccf17e0b80000e00c099308260001a80600e00c036688430922dc3eab246a0a4160000d40040200701003003005,
0x100300701401a0580582234805c3f0816ba86c1b01f0486b0058000780080281304205c0006a0020100380c01c0340b00304405c3e07e102124050261702e5570290560e8514cf10c8e0166da06c090118845b07f8050000a214c08a6f058000438881421a80080400e0200300502c00c1103509b33c118191a62f955b4b13c9ac6d3eb0560027f86a002008020070180380300502c00d8934e99fb684e8a209a0902a8e1052000070439a209800001,
0x1562b4571a40a533e6930a3a421a0901b03802c3f08137f3461002d252100228b619424d3522c0c402c0008601a028201c816d3901b80b00026c020060170844fb1f0140280000401a2d8191f8016000010114c6384650ce598315f181e7b802800001010030070140200880500b0121f840b5d4360d80f8243580240000100401c0400c01c0180a01800a0340b00904405c09e7c656ac81a07d1728783012943225e678bf7680d8121af05a02400001,
0x180180a022012174380e103e090019ac0fa1f90f0030001a8020070180340b04d01600c3e07e102124df8845b0028598b808b2c9798ca00600002007030059571fe1440280006a01c0140681d01414a691d20070485b8b89a3384200b664200c0012a0080380300dcf8ac85b0b94b2984fb8cb0140002906a0080300300501a05801b839a47491bc120360704309b16ecf8050c0d1c9e43eb7284200c0000200801c0400c01c0180280d02c00c548aa,
0x696facb705310a8c80400000801c0701800a058088220120280801401e0753802a0a62204b37e0e606d15859468215f581b0000040200801c0180c00d02c0240581302805c0e81c17c9b66f0d317247532c2104a14c339eb621262699470380000981c236070000130393fc0e8000300140a0fd3b80700000d01402c0802702e0000780301e0000600e00c00f4081400003401952026000060031000400000c0061fc0580001800c3d80a00000401008
]
private def chunks_g0_20 : List Nat := [
0x42fc0380000e0440b808012ebc010000020080f80100000401024012000038050220380440700a000010091c200800014010148040000280202a00e0000880405d012000008070180380301800a0340b0110120280581002603c0b81d46a21c4409606b33c5f0080fc0485c8d36880566f11d5940804f30593040c8ab000100000080400e0600681703835c0d8d3173644041f73ec07cdd828010000008020080200300504402c0a00f03206812088,
0xc00d02c0280981d01000c0100100a0105aacb178ab40080001e010440040000280581d0060056500500006009807006005560040000180089e0020000780110a0080000403005807805002008042d43802200080000400c6980300000c0501003a020090030000300307e0100000201801a0580180a02005c0e8090020185a9f70e62e58d092b220180000c00c0340180b03a03a10ae317201800016
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4,chunks_g0_5,chunks_g0_6,chunks_g0_7,chunks_g0_8,chunks_g0_9,chunks_g0_10,chunks_g0_11,chunks_g0_12,chunks_g0_13,chunks_g0_14,chunks_g0_15,chunks_g0_16,chunks_g0_17,chunks_g0_18,chunks_g0_19,chunks_g0_20]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 236608) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 236608 11 11 2047 127 7707 66 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 236608 rows :=
  refute_of_checkInstance 7 236608 11 11 2047 127 7707 66 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro w
  have hc := OMA.R45.glue_g0 (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
