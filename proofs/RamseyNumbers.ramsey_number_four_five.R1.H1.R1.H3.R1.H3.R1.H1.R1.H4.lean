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
[0,1,2,3,5,4,6],
[0,1,3,2,4,5,6],
[0,1,3,2,5,4,6],
[1,0,2,3,4,5,6],
[1,0,2,3,5,4,6],
[1,0,3,2,4,5,6],
[1,0,3,2,5,4,6],
[4,5,2,3,0,1,6],
[4,5,2,3,1,0,6],
[4,5,3,2,0,1,6],
[4,5,3,2,1,0,6],
[5,4,2,3,0,1,6],
[5,4,2,3,1,0,6],
[5,4,3,2,0,1,6],
[5,4,3,2,1,0,6]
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
(14,1,10),(14,2,10),(14,3,10),(14,4,10),(14,5,10),(14,6,10),(14,7,10),(15,0,10),(15,1,10),(15,2,10),(15,3,10),(15,4,10),(15,5,10),(15,6,10),(15,7,10)
]
def rMask_g0 : Nat := 0xffffffff0000000000000001010000f9b8bfff01300207d8bf700d1e07269af7effffdf1f8dffffff10fffbfdffff5fffffffffffffffff00000000000000000ffffffdfffffb07ffff5feffff1100000000000000000000000000000030000790489a6f8100f62d34dfffddfff7ffffffff53efffffffffffff7ffffffff800ffffffffffffff00000000000000ffffffffffffffffffffffffffff00000000000000fffffffffff800fffffffffff800fffffffffeb81f000000000000000000000000000000fed7ffeffffffeeff7fffffffffffefffefeffffedd3fff6cfffffff5f7f00000000000000ffeefffffdfd10fffffbfffdffffffffffffffffffffffffffffffffffffffffffffffbfbfffffffffff
def sMask_g0 : Nat := 0xbb5a0000000000ab1a000000000000000000000000000a00000000000000000006a0000000000006a0000000000006a000000000000000000000000000000000000000000000006a0000000000000000000000000000000036b000000000002eb0000000000006b000b49a000000100000000001aaa00000000000000000000000000000000000000000000000000001afa0000000000007a0000000000007adaa292a00000000000000000000000000000000000000006a0000000000b49a00000000000000000ab7b0000000000abfb0000000000036b037f9ae18afdbf000fbfa00018a2000fbfa00018a20001afa00018fabad2b120000000000b9b2000daea00018a2000bbfa0001a9a0001afa02eb9120000000000dafe000000000018fe00018a2000006a000000017ef93600000000001aa600002fb000bbfe0001aeb000000000002eb037fbf61feddf700002fa0001cb2000005a00018aa000dada00018a20000000000000000000000001efa0000000000bbfe00018da000dafa036bba41ff7df7000005200018a600002fa00018a20000000000000002fffa41b65df70000000000bfff0000000000fbff000000000003fb000ffff
private def chunks_g0_0 : List Nat := [
0x2bb82f00082882d2742b956c0760982bb56b0880b50db5703410d182e14214334e15b57f18e1a852682d0005ba82e54818918e3e482e00007509509a2b42bb56b08a0b30b582d5ba4945690b732d82c0d182e57718e1fc3e782d00015615b3af82e0001431b135935d35f0fc82d0002a13130ba82c0000bb0bc2a15f50005f15f35f55f30004af58c82b00081e82707907a5e55f165531782a3160802bf09a8298290000c10d482a0bb0bc29582a0002f62f70dc82a00027456c0983160d40bc0db2f682900009709927482800082507b26726943409e26a0a08270008215e55f16555f36075f560860960c82282482682507a0815715720c20d70de29282200007b07c4338260002642652660a08250008238242c307f26982400007b07d2662c407f82400007907a2c48230005895f660d32182200081e5892b281f82007507643582100043343408a82000081f07507626a81f00026943309b81f00006f07007126981e00081c23c03d03e23d81d00003f04023d81c00003703803923c81b,
0x83983a4690cb2f10bd8350000c50ca31b83a0002ea4ba0c40ca0cc2a08390002e92eb2ec0bc83800056b8360c92f12f20db8370002eb2ec0db8360005f75f95fb4b74ba0b54690cc8350005892b12b258b82b5f65f382182983400005f06324783200008c83227227308a8290000750764358210005e365474974b5f40540632455f40005f482181e8290500525e55f165582682507a82457108082a3165f40002468290698290005892b258b82b5f65f38325f282d83382205208c82182100008a09609b42c07627582d00043343707582200024682105106982f8330982ba82d07656b0b345f0c98210000562460588228290515892b258b82b5f65f383282f5f283308c5f45f400082509509626a82807626983200082f8288325f40005f25f45f200027227407583300082d74e8302742b956c75107609827556b0880b30b50c90db29230b0b20d18321b150817357f18e8318320005ba7528315312093e783200017f1a838883100007509556b0b30b50c949430b3130d183000008908a,
0x922c183f0002738290902b275b75d84183d0008228350572b183d82508d2c207707826a83500008908a83d2b275b75d83f09009227383d0004ba8410750764d784083f76376084282e83f0000b50b64678430004ba0bd83f7637603430c70c92a08420002c256b0770780b54ba84083f7637603430c982e8410001421431b034f3563571088400005845ba76458876683e57f58b14c58d76734f58f83f00017f38638938a12383e00008b08c09b82907656e0b74680b34924930d883d00082143207707843583500003f0408325f483481e8275f15f307907a83508008183d83e05005243357109156d82a3200de5f400043457209156d83b0be0de31f0c02e90b50b629683e00083d05005257182682a32031c0d783d00024643457206907b83c31631782a83d0000c60cc31b83c00083583c0500522c48350002460692bf2c483705108c27209156d83883b83c0000c90cb46983b0005f75f95fb4ba0b10b50b629683700082582705282682700007907a2bd05105224606983583783807b,
0x83c2a20d32ea3195ef5f083d00008427227508209956d0de3200d431982c00058958b82b5f68355f38215f284183d81f83349c0b30b582c8328340552b282982809827545f5690880c909556c3345f53410d182e1431ae1b135f81f00026907707826a84100081f27249c5710b30b582c05a2b183405e08f2b907727556908e82c0008410552f930c4605690c982c0ba0be0d157208845e05408e2b282e09814214334e15b57f18e83182c0002b183405e08f0902b90772c143b08e84100082f81f04f81f00005005257181f26907707843583d0000b20b40b729383500008a2732750770780a12db81f0005f424805005224581f81e8275f182682407907a57158a08008183558c83d2e905605456982a0d73205f400083a83c3204670d382a5af3195b183d0000b484331b83500058958b82b5f68435f35f283506683d81f2b20542b183f43207707826a81f00083d8412b10542b282d5710b40b746083d00083f2c22c38290780892b20602ba84100005b2b183f2c308908a83d83d00008d,
0x5720be0cb0de3175e55e32e95f400007907a84583d04f05a83884a07b27284684884756d08283d00083a83c2a00c40c82ee5ef5f031884a0000c70c929f8490002728468472f256d08f0a00d42ed8322bc8480000dd0de2f30d44708322ee84700031f49c8422ec0dc84600083d08158a57258c84607b83c2e90555e35e55690d731783d00027208256d0cb0de2e95e35e531784600083531f0b10b50b62968450002c483705183d27207b2c105505e83883983d00083d0632bf83908c0988380552c131709556c3160d40bc2ea83d0008398442f12f20bc8390000ba0be0c92a084400031f49c0ca84200083d0555e36542c15e565531784209e2db56c0a056e0dd2f20c10bc0db4ba0d929483d00043b5720a00de56d84200083d2bf08c0972bc83d00005e5ef65f2c15f066131883d08e09e2bc2db0a083d00043b5720a00cc2e956d0be83d00005005224783d82507b07c43757126907e09e2c482c82c00007907a82308157158a2dc83558c82c07b83d2e90540552ea5690ce83d00083a,
0x84e00023723823906885800084d84e84e0002bd2c483309085700008908a84e0768520c10d42e00da0dc29484e0005f68355f284d85600004268c68e84c84c0005a25f162b4a785500084c84107507626a84c00007269084884c8332bd2c409084c00008908a84e07684c5f25f85fa5fb85404383f3218558520c10d42f785184c0002fc0c80ca29f85500085382a8528540002f52fb2fc0ca85300069184d84c8520bb0bc29584c00032a32b0de85200084c04383f3218512e02e30c384c0000c80ca2948510000c30c42e28500002bf2c109684f00027327509b0a12bf84e0002df2e70c80ca29f84d00084b82a32b0d70de29284c0002df2e72fb0ca84b0005f68355f26912df2e70b50c82948480005885892b12b258b5a208b08c82b5a35b25f68258358335f209b08a5a55b42df81f82c84682f43b06d83406b83400006706e23884600023a23c0692e00b10b52ff82c00005105282f81f00081b81d03a5885f403d03e81f81e5f15f382c83d82507b07c26726907e8450a056d43509e,
0x62a85581e84146546500007283458685c85e58758b46504504624846500004204404723985e00085658c58e46568e68c85804324582004a07656d83b85d85a57208808a3218332d308c46500046884d0ae85d00004904d04e23d85c00084107507626a84100069084e84c0435f25f85fa5fd4655ff85a57208808a83360408e08c3225690ce46500032185b60185185958f14c57f59017f51459260400060160460100032160685b0000c20d70de29285a00057108908a57246507507685a0ae0b084932108d09242c2960c085958f14c85b46500004a1bb2473771ba85b00032932a0d60d256909632285a00027327507707809b0a13222d304a2474650cf0d032a0ae2960c085958f14c1bb1ba3774650004e04ed14c85900069184d84c2920ce0d72e184c00024582004a07656d84c0ae4684690de84e00069184d0dd0de2e12930ce84c00083484c04104504623c83400084c85804304485623a23c06823d06685984e84c00042042207685900007282007685708a56d57284e0ae0de468,
0x83884a08e57243108f0cb56d84a00007a5ef65f60d5f066182304f05086b3182bd24b03f83884a0cc57208e86400081e84107258b82b8358642b286042f2b186b86a05105224b03f04024305582156b0b543408833486357009a47256c0bd42f0002c44bb86a86a00005805a05c24686b0000870888680770780978694a20bc49e86a0000ba0be49a86900008b08c86586642f2c405105224b03f0408212732b909342f00004f05024b03f06942f42f00007709a27186600060d8642b10530548668678682c405005a24686400008708827886800008908a2788670000770785f424605b2430622b98660008648654bb2c486304f05024b0404720be46e86400008809009227386500003706f08908a83586027881f0770782b227008d5f456b0b54340502fc8635704a606256c0bd8640000b80bb0bc2958630000510522ee0d42f38620000d485a32086100005105206324b60d0005895f660d4af4af00008908a09b27886000024524703d85f00003d03e4355f400002e5f459f5ae5a15b0,
0x8648542bd8652c48480005f68355f22e70b165f86400004168c68e6908488542bd2c486584800008908a8608670782bf8650a185486332a8698540003213228540430c30c43280cc2f98540002b12b258858b5a35b286086508b82b5f68355f28666f75a55b42df83985882c8462e106556c0bd3340b165f84a0000526f12e16f46f665f33434c0bd8390000b50b629665f00081b81d03a58842f5f15f360760860960c4af65f82507b07c26726907e8450970a026a09e5ef58a08358c5f02e95e35e531785a3198615ef0005ef86b2bf2c460d5ef0005ef2be2bf03d03e04f05056d5728380cb5ef00060d5ef2c32c403d04f8385ef00007907a84583908008158a58c5f02e95e35e531785a8612ea5af5b131965f0005ef2ea0c30c486131f0cc3202910bf5f00005ef65f5f06613183190cc5ef0008648395e365486b2c45e565531785a86283900084a05105224b03f04083883906986c31f85a8628390000c80cc2f086c0002732755720cb0a056d86a0002bd2c404f05024b03f040069,
0x82305105286f2ec0cc2f384e00081e84107287059f5ae5a15b083458685c85e58758b84e85804324624804a04682007507656d27608857285a85d83400004168c68e85658c69084e84c04324204a87108886557285a4713210cc84e00043c56f08908a86f4315720c00cc32186e0ae08f32a87100081b81d03a58858b82b8356048540870888652b186b4710510522bb8700004a556f04f05082f8540000b165f6040000264655ef59f5ae5a15b062a85581e84107284858685c85e58758b87085804324624804b04684a86458c58e60408708843d4650008543216045ff5fd5fa5f85f287133485a4722e00d46040000cc86f2e887100004104868c68e86484a58c69058e87008708843d8700008543216045ff5fd5fa5f85f269185133485a4722e00d48700005a38544dd47286f85958f14c57f59017f5145928540000bf0dc86e86f00085a4dd0c086e0ad0ae2974dd0002942960d986e0000ad0ae32986d0005a52de2df85a2e10d485400008908a43d84a00084a85e84885804323c046,
0x4614960530962b249600005605b24287300085608708809009282786a04f0502bb8560002fc8722c386357086a86a00003d03e24987200042e56b0600b32b249609686a00056f83d87104f05082f33486385656b0b349508b2b22c346205e85600003e86a0ba0be87085685600008e09326f87100085684885600008b08c4954970b38700005818481511ab5828480002a346e0bc86a00014d1621763538560003603611d984800007507627683d00085408708882747104f0502bb8340000510522bb82700082702e5ef59f5ae5a15b062a85581e84107284858685c85e83d85804324624804b04684a83408708843d5ef00004104884a83408708843d83d00056f86f4724dd0cc2de8340008345f15f360760860982759f5a162a85582700081b81d03a58860c4af83d82507b07c82703d03e26907e24986b04f05027784509e86a83882700007907a85643c05283d24803f04024983d0002c484e0510525e36545e56552f385a31784e00005083d24624806985600003d03e83d83d00056f,
0xd42f784e0002e72fc5fb5f25f85fa8390005862b12b258858b5a35b208b82b5f68356045f26f75a55b42df2e082482c84606c2de86382f3340870882bb82400081f83402e86683908708882782400081b81d03a5884965f15f360760860960c4af82404f05087682507b07c26907e84584e86f2f385a0cc2ec5e35e531749600007907a84584e86f2f385a0cc2ec5e35e531787600031f85a2f30d43185b12ee5af84e00087284e82507b07c26726956b07e56f86f6040ca85682458a08358c3165e55e32e98240000510522ec2f35e35e585a31785600007907a56f84586f84e08008158a58c3200cc3165e55e32e984e00081e84107258b82b83560483402e8562b149604f05005805a82f4620870882bb49600033483d42e56b8630b35700984620532b246200056f8720870888272fc8634968752c30764a20be58215115c17635a49600018418f1ab39187500087558215c1764f94f900018f1ab5278750000530543104610b38740004960b356b0762704a20960ba2b205430f496000,
0x86f84c08708885d85a32b46500084c08708857002e32b85d0c045585d00083d56b0ca2de0ad0ae46e02e43c8780c029784c00004868c68e87569086f84c83d87f87d02e4dd85a2e85f25f85fa5fd5ff88187188087e4dd00032185b8516018810000ae0b033288000007707827687f00029d46e04a0ce32208b08c2d804342b87e00008708857002e32b0c084c86e0ad0ae29784c00083d87d02e5700893330ca2de3218714dd87c1841ab5204dd00043c84c8780c086e0ad0ae29787d00056f08708887585a32b0c10d42e087a2960dd2a30af8750000ad0ae2a387a0002e747102e5f25705f887b5fa5fd5ff87a32287908b32187587c0c60cb29c87500051a58217618058187c00027027107887b0000d00d22a30ae29560185b09009249787a00009609b27187900004104504623c87700086484e86f87785a8782c408708832b84e00008908a32b87800087608708832b0cc2df2f55fb5f25f85fa8770002c483d84f04385356b5fb0ca5fa2df5f85f287600056f83908708885a32b863,
0x42f5f282445f08708886587d0750768272fc86384e57205605b56d8750ba8448690a12a00b34a482d85d3400d187e1771785ba14214338534e2011c858245f0003e43e73eb13387e0002732750a187d00026d2b20768212ba0628750004ba84c2c458d86384e0525ef57245f24003e0552c109e34c4dd30c84485d57f14c15b58f34e45f00017f18e1a83853873e211585d00005305406324646647003e0cf0d829a0b345f45f0000b90bd0be29784e00008908a84c84f05505624084c0000530542c109626d0750765f424605b8210622ba84c0002b18654ba8635ef2c408908a49607507608d83f5f48242b208c86949e4930b345a0cd82400005d2b93140bd5724dd3a85325821a857f1731d24ff82400020a2153a73a81a83a800005105281f5ef08e0932c105e2b224003e5f42ba09a5ef0005724960750bd34c5ef0000b30cd29a4dd00026d27308c49600001d01e5ac5ee65d4655ef49659f5ae5a162a5b085581e84107282487785e86484e85c58758b58c4dd85804323a04a04b875,
0x3240cc88300085285a0c10d486332129a2900c98830002c452886f87885a84e0cc2f55280004ba83985a8638785280005862b158858b5a386582b5f68356045f25a52df45f4ba33481f84688282f06c45f00086384e2de0510642b284608b08c23606d2e14700cf2a00b349245f00081b81d03a58845f86b04f05088203d03e42f81e85d5f107907a84583852831f86f2f30cc42f00085a2f30c10d429a0c929052800003d5892b158b82b5f68356045f384142f82f8218654965f208e0932ba5f442c33409a86384e2b205e52842f00024624806988200003d03e5f40772ba56d0ba84409a2a08750b330853149452b0d113352852800017f18e1a83e21785ba14214353387500045f81e85d5f107907a87545f00084582408008158a58c87586f3200cc2e95e35e531687500031f85a8612ea3183200c129a2900dd4a40c92e909727305305407b42b87500082507b26226726909785d00007a82305105282486f8562f30cc82400031f4ba85a8632f382400058958b82b5f68356045f3841,
0x86a58f34e1c757f2005271aa52642e00014214d88486a00088308708809009282784004f0502bb8400002fc87286a42e56b86384e0b329c4610ba0c949208b2b205f05d2c207707824984088417617550b8400003ae3b43b60ff88400056f83d87187f04f05082f33484e84856b0b32c249508b2b22c30638830008481765821841ab5312113978480005e02b186b8728732402460545e000086583d87187f2755e000002202642f59f5a15dd62a85581e84107245f85e87786488385c58758b58c58e8891425ba5e085908886557285a32185b2e75f25f85fa5fd5ff0c60cb60129242f00086f88485a5728853215a35de08e0935df88656d04a32a4660d92a24930ce32286d09a5e00005a65df5a75e05485df0008845728788852df32157114d88609358118056d8888840004e058f8890005145181f488800017f18e1a83ef8870000ae0b02a28860000c80ca2a08850000c00cc2df86e0ad0ae29788400085958f14c57f59017f5145928590005280870888652bd87d07688383986f878,
0x87187f27542e8464f933408987b08b2b206482f4f90000ba0be2e606906a23c82f4a58484f900045f4f908708809082784685805e2b208b2b82bb23523606d06506a2e046b0cd0d14920ba2f445f00083d87f42e85805e2b223606d8700d856e4f900085488342e00081b81d03a58858958b82b5f68356045f35268415f283442e0155e008708887b82742704f0502bb4270002fc8720ba0be8404272b18738742412b209605730f0c94f942700008b08d09056b0b342746105d24946b0400bc5704320770602b74270005728732b108b08d26d84000056f83d87f04f05082f3345e08832b105805a56b0b32c203f0404952430532b209549f0bc5702b70985e000024b2750408712432b105a2400535e00005e08402b142e08708882788a04f0502bb42e0002fc8728730ba0be58d87422d24105730f0c986a58f34e15c58218f1ab1845331773e388a00029b29c2a30cd5260000b30c929c46200000156f83d87f04f05005805a56b0b32c282f29c33442e58d8632c30c90ba4620632b2098,
0xcd8830003280da87843c14d87c5811ab87c0000c80cc32887600008c08f26e87400087485a52808708832b0bf0dc0d428f5280002c452801508908a8780d43268795280008480870888748765f25f85fa5fb2f50ca0cc32b0bf28f2960b00c32928740002df8700c80cc3280a12bc05f0682418760000905a38405f25f85fa5fb2f50c80cc3288740002c458383d87f52801508908a5844f987687926e8482bc05f0618705f25f85fa5fb2f50c80ca49b0af3118480002df2e50c887000008f5a38405f25f85fa5fb2f50c80cc3288480002df5a584000056f5260870885e058758b58c58e8891425ba82b85a0dd32b0c129687a0c93215a35de5df5e00002e74715840ae0b014d5875f258b5f858e5fa2965fd5ff60185b09256b1b43ca59057b1ed51459282b00056f8390dd0de32b0c10d445c2960c90db46b06156e0a13280ba2f45e000058658882b58b4f90005f68356045f252645f85e87786445f0005862b15a35a52df45f0154f908708887b08b2b20648278462bb45f00056f83d,
0x31d0698742bc88f26e0a08900004bb84e2f30da31d8742bd2f00588560002c482488b01504005124405e2bf88f31d0c80da85682400009709843a88f00031f56f52685a0dd88c88e00059f5a162a85588d00081d03a04f0502f30c10d42963180c90db49f09956e03f0692f00ba8385e35e532c88c0005e007907a84584800052884507d07e2695e000007c07f26652800007907a33445f00042759f5a15dd62a85584107245f4f985e87788b5e052885c58704a58b58c58e88984885a88a08708832b0bf0dc0d428f42700083d87f88a87132185b0c80ca2e65f23325f80dd5fa5fd8835ff60188a00057288a8743210ca4d51b44eb50315188a0002d83280d91b44dc1b535f37615188a00087084808708888a3210ca0cc32b0bf8830b029684800024124224905d88b0000905a384087c0c08830ae0b029688a00032832b0da87c00083d87f84808a8713210ca33384800027584887c3210ca0cc33356b04324204a8788700bf8808838480005a387484087c0c088088387c000290292297,
0x82f42f0004ba84c2b186384e57249607507632b4a608d83f0668214d74dd3a85825321a857f1d21734ff42f00042f42781e5f188d81b81d58684858882485d52865501589088e65458a58c08208689385a89131e0c80d92e989232008429e0ce2ea0542d903f46f06242700031d8950c889300026e26f27609589000031f56f52604f05085a0dd2f30c10d43182964890db49f09988e00007d07e26965500088e65485a8918922c404f0502f365400089304f0508905e36545e56553176540002c488b04005124405e2bf88f31d0d90da46f89300007907a82408008158a58c89389485a32089182400081d8950c80cc31d32008286f89401503e87204f4398940002e93175e35e58950000da0dc31d56b07b08226f89400031f56f52685a8612ea3183200c128f0c92e90db05849f05309509926f08227101542b89300088e82485a8918922c404f0502f38240000510522f38920000bf0d40dc28f89100082404f0508905e36545e56553178240008900cc84e2e98900002f30da86f0152f0,
0x602de5a55a38311505801a857f15b35183100034e15b79257f79383183100014214914c3b28240002e70440472e30b329f53284e4ba85c0c643b09b32f42a0640d02de65400029a2a20cf5320005862b15a35a546683308c2b24ff0b45ef2de53206006204f23b4ff0000d486332f5ef0002c42e305e5320002df3340648632de4ff00008908a49607608d4662df0b40b733186384e2de4a409b2b206006224746600081f46646f2bb88206c46600006706e2360642d546f0004ba83f06784e57246600081b81d03a42f8334660b20b40b729646f86b0502b108c08f2b288203d5f407783256e42f0002c44ba05286384e4700400632b208c0970982402b105530c0c934146f0003345710510525f584e57246686b2b108c08f8822b205e06308e5f40772c04660005ef2b146f0982b20633150544660ba4ff0cf46600046f0ba4ff0c40cf3150402ba07834146f00029a45d0530540b324603e30c4ff00029f2a14660540570b32402b245d0550970d130c34184946f00008908a42f04f050,
0x8a8978520c10d486389386528f2903210c98930000760782758970000c10d45ef09b2900dd0de4a48930002e789357417717f1f03eb42f0005f66045f38415f207242f08708886587d07507689883159f84c8773510b20b40b78242e304304429624589985c2bd89735100024024805f89900006689709609b56c0db34689700017f18e3853873881218980008975ba89615b3e718a1ec53489700014376934f76b3e779e1ec20a79f38a89700054c5ba8960002e70420440478932e30b323c29f53284e0c60d64a056c06b2d14b785c2de0d035135100009b43d42a89615b17335135100089414334f3cb1ce8960003af3b61ce89400014214c1b73b68930002b158684c00081b81d5f403a8272b185f05405743503f2402b20566545710b782856e83100009609b2c065400042f59f5a14ff8776548310b42e30430442c485c82224005d42f0002e731f33404484e2e30b349c4dd07534c83100008908a6540b40b72e382404304424583185c24024805f6540004ba86384e4a409b2a52bf,
0x87759f88d8415ef86f89e51d08786532451d00089b5f289f8a05f88335fa5fb32108c08f56d3228a22c457185c0ce8a108e88817d51d5291f451d00004406e8a108e2c188817d17f3953a71f48a20005724960750c086d86e8a10000ae8860c086e8a000008908a8780c089786e0ae32a89f0002de89b2df89f2c404b04c24789b00008908a89785289f00004204406423506b23b89b04b8332bf08c09832489b0000cc88589e00008908a8780cc2de06b32423b49604b83f89b0005ef5f25f85fa5fb8750888658975fd32185b87d0755ff86d60128f2940c45ef0004ba89c58758b87500042f8938335ef0870888970a18520c10d42900dd0de57285c56e0478575ef0005ef89c58b89b8755872c40442e389d0ce32a0983255ef0000780932bd0472bc89d00058c58e85989c0000dd0de2a22a50c987557f14c15b1733bb87500089785209826d07589b0442e30ce0d732689b0002c42dc2e785c42a57205d0d72e389b0002c42dc04c89a0000c10d48635ef08c28f2903210c95ef000089,
0x2f70d05305300005301a851057f1735ba1b15085300005115301ea53000024689989900007907a08131f0b431b07b26d2758288a200051e8a286f89e8a604f86b2ec51e0008a66558a82c40510528922ec84e8950de2f203e0572468a600007c2c18a58a80530550562408a80002e92eb2ec05184e2478a406031c09c2bf8a800007a82305105289284e8950de2f203e0402488a60008a26558a604f05086b88203d8388a707b07c2622698288a200031b83c8a38a70004ba86384e8922c407c07f2692c131b8a58a38a44d70a32eb5e35e53168a600003d05d0662408a50000cd0d529a8a40000c30c529a8a300007907a8a104f05031f88203d03e8472f20c10d42908a20004ba82386384e8928a10005f76045f95fb51e5fd6558375ff51f6001f75761ad5735ba51e00007907a45f0b40b74ba51f05031b07b8822725ef5f40a04b921651e57e1785731b151e00009509e26d5ef00051051f17851f00018e1a82163a551d00035151d58952981b88d8410723510005865885290004f981b,
0xd485c29b5720de5300005f65f251d0442e30b42a40d64dd51d00024a2e70b42e304306689951d0004f984c5f68655f24ff4ff00081b81d4f95f65f384143156f86b04f05084c87483382f43100008708886587d89707583143100002235181e5f15f388d81b81d58652951e58a43158c51d86f89e2e95a05a231608008308426835100051d6558a607c8a75302e986b51d00031f8a207b31b8a72e90ce0d72ea8a405485f05289903d57208556c8a60002622698288a200007c07f31b8a72e95e35e55300ce0d72ea8a405485f05289903d5720854d75300002fc05289903e0552d408208626808431643b5720d60632a12f70d053000007907a08131f51d07b31b8a72e90ce0d72ea57205285f05451d00026d27582851d0006048a26558a607c07f53005031b0b30b489903d03e29f5320d656c08408546a43b0698320d827843142a08c51d5105ba1ea1b157e43100031f0b431b07b2622698288a600007c07f31b0b30b429f53284e0d62fc05289903d03e4d708408531343b0d8063278,
0x5300005864f984c5a35f65f25a551d53008708886807707809009226d86008b8a88930b20b74560692b82b746f43306c2de0610d445051d00004f0502bb8a80002df83446f2bb43406c89300083d87f8672754a508e0930b20b40b74a156e06949b0de3312a50ba0db2e22e605006630553000056f5f60870880925f386807826d86051d0b42e353005e0672e05720d40de4a251d00024a2c30655300002a42df49c8310db2e34a605e84e2412e006d0d12f451d00081b81d03a4f95f65f38418340b40b751d04f05024b03f04084a82145d0870885705720d40de29b45d00027787f2755ef33184e2a50d449009a2ba45d60d0932c305a2b145d00056f87208708886807882724a03f8a52f924884e2a50d445c0624918602ba2c30922b105b51d00058952981b88d0728414ff00043159f88d8415a14ff87756f08708886589751d87d0758a65300440472e387a5f25f85fa5fb85b2f985c5fd43b0a18338932a45ff0af2966014310008313230c68a38a60000d68a4831000471852893857,
0x5f70005f75f95300005fb5fd51f1f75765ff60051f0001ad1be4df4df00007907a56f27731f4ff31b8312a30b40d70dd88c51d00007b5ef4ff0004ff4316044f981b87759f88d84151d0155305f25f85fa5fb5fd5ff8930870888978680770a186d87c0c02960af0b049e43100083d87f86727527743c88004756e0af2970bf60185b09326e09a32a8930005300870888680770780a187687c0c084e32109226d8608938918525300002df3334a00420470dc2de0642fe0d145089300083d87f86727743c0420440475ef56e0d94322c185c24b06b04b2e28312e60c045453000086f89e45d89b5f25f889f5fa8335fb32187451d00008786532445d00043101545d59f88d8415a151d87756f0870888688975300a189387a5f25f85fa5fb5fd5ff8a98520c10d428f4310002a40af29660185b09226d3338608a90008938520c10d429b2e00dd0de32857228f85c0bb0db46b0c70612f48930002a42e70448312e38930005f65f25300442e30b48312a453000024a2e70b42e304305d066240,
0x52951d6045f96555f751e58a58c85304f05088c01524b03f06986c2e95a05a205a24005385607f27708408543d35100085608408527885600026a56c0820868315720c03364cb0d985600087285385624803f04024985300005205605b24124943843c03f07f08208606256e0d931a2d683108431e0c04878560002e90ca0cc29a2a24690528530d38530006645f385604f05051e01524b03f04006986c83805a24060d0538932775718915702c30a351e00007f2698930a62632d509c89300043d5720a30c084e4b88314878930002c18728a524a05205e24085600007907a5f72775f908008185604f05088c01543d5f900043c87205105289901543d8560005f904f05088c01524b03f06986c83805a24060d8568915700a32c35f900086b86f89e2ec88c0002c182387205205e2405f900051d5f965556f5f705031b8312a449f0850d757251d00007907a08156f5f705031f31b5720d75f900051e51d01565556f5f704f05031b4df8312a40d74720c15761e71f751051d00007c4ff277,
0x880b20b789756d28e2960c943100008908a8972ba51d03f6542b206251e0002b982107727551d00023e2b103d03f06683f2c356b08908a0b32c28240770782f958d6542b206223f58f2ba34f1cb1613563581df43100083542704f05082f5714318a808757284e33442700046543126b2b105a86b0152480632b286643100009343101524b60d03f0402b28662b943100083388203e08c2b242c05e4310004270870888978272fc57184e57243105605b2ba82d2b205485f0150624a63140bc42700023e2b103f8650158602b223f0624310004ba84e42743157208a2c40514652c10530552b224803f04082151d0154720bc34c86642700082882926b48d83051d00008e09e26b46500005205605b2c408908a84f89705485f0152ba0624a60bc3144310002b142757208a08e2c40512c105e2b208c8330154720bc34c86642700005223e2c445903d03f06608a2c183f89708b4680b30c927507746034334b0d142700059d5dc5e162665246542700e02035143181e5f15f388d81b81d586,
0xb80bc49d49e28d0c98ae0000870892c48ad0001b31ec4048ac0000ca8850152a20af4720bf2978ab0000c00cc28d28e0af8aa0005728970d70de85a14956d54a88817d8a90002c484f89f0002f72fc8520d489b00004d0662f72fc2f90ce89300004204723488c00023e2e70660b42e385f00083585e2e785600009389785300056d82909249c0b32e24b80ba83b0003340ba0be58d58f59183017717d17f5313a73e41911413ea82900014214c5b73af52b00008908a86001589782c06c2ba43100081b81d03a4f952958b5f66045f242743104f0505f982d82f82151d08846552b05a86b01556b0b333184e4720db46a0b883b28d42700023e2b10932b92ba07709a2b205e0632c052b0004315f982d82982151d08808a4ba58d4652c105556b0b382458f59183017d17f52b43100053359283000089751d51d00003e04024882d00023e2b105181f82908808e0932c105e2b208c83301523f0402b92ba09a8290002bb57208784e4ba82900003d03f2485f900005243105605b51e2c4571,
0x28e8ba0005864f92b25f66045b25f22e05b48b90006048b107c83c31b4570d68b800008508626a8b70006048b105131f0b423e2f931b8260558b60005735ba8b50000b20b40b760428e29631b82603d03e23e0560c930c8b40002bd83886c31f85a2f05720930c756d51f0006045304df51f4df0000522c407c2c105606623e8b300060d8620de84e2f20d42ea8b200060431f0b20b40b731b07b46528e2962750c946a56d0db0a027201546e8b100084786f2f28470008380c80cc89e01560d2bf86231d08c0984258b000031f4ba8a101584e60d8628a10005ae5b06365b16374a88af00008708843d8ae00004804c2338660005f68565f251e00081d51e04f0505f982d24b82f51d06908833484e4720bb0bc56c09e31160d2b28664720008ae2b151e5f982d51d08808a4ba84e2c405160d2b24720bc56c07726c09a51e00005205605b2fc8ad26c84e51e0770782c408856d0a10ba4a60bc34951e0008538ae05260d2b25f982d08b2b98668ae0002fc8538ad87b84e08d08e2780774a6,
0x86b0158680972b852b0002332342b106908b08c09286501527509b2b80668bd0b42e24b884e4a60bb8be0002a449c0b30db2e24b83450ba8bd00006f56f83d87f87725d27508a5832774a583b09a5848bc85326c01584c86b52b00052b43100e02e8358608bb08708886809787b08b2b105805c2b843100033458d58f59183017f1805318bb00043105805a05c86b0152e186084e83b2f60b33310888680972b843100008b09526b83b0002b108b08c8534310870888650158608a823323406987b2b80668290b44b884e2e24a60bb43100057183b06d8290008bc43108a83333457184e2e105006e56d8468294310004312b82e106a84e3340892bb4310000502340698bb06e56d8464318338294310000b20b40b78ba3442960c98bc0002df2e55710898604310c747257f17f2195061df5398bb0001731e335847200081d4724278340b20b78ba2960c92a30db8bb04f05082d56d8532b186b01546e42700046d56f08708882d89705b84c4a20158658bb00000e02e8354724720000b20b7,
0x32185b0c460186d29485900056f8595ed0008c08c208708845d0158688c30a18c187687c0c08aa28d28e0d13225b25eb5ec45d0005b65ec5ed5ec00086f89e45d45d00084e32b87c0a18630152788c30002bf5b25eb84f0442c486001586f87884e8aa8c15b45b65ec5ed8c20001421434e08c10005b75ba5ed5495ed0002c184f83b84f0008be0870888978bf5f25f85fa5fb2f752b89b0442f98c00002e052b2e30442e78520d48bf0002bf4ba5b25fb5fa5f85f22e05b48be0005f66045f251e00e2e05b45b252b2e30430442e70b20b78ba0d42960c943185c82007507656d04a2450154a208708926b8bc08d4310000b20b72be2bf8ad8ba0760882960c943156d4a20152450574310000c30cd0ce29852b00088c2e785f0b40d45722e30430de56d2484a20150682454310005864f952958b5f66045f24275ae2b25b05b28b95b45b643152b00e02e8358608be08787b08b84c05a05c2e184e2f632d46242700033483d87f84e2752e105c87184c8be00052b0870888978a88be05805c,
0x28d28e3220d18590002bf2c487983900083958785c58b58c58e5ed0888680778ae57204b04c85a2e70a156c0d60af2d986032229e0d25ed0008398ad8be08885a86807832b89b0d45fb2e05fa5f85f283900045d58785c58b58c8c15ba58e8898598c48c08c20888a945d0005f28aa5725f888608a5fa5fd8ab3215ff8c70bf46585332a8c452b3228c601509a2a50af3298c400028d28e0af8c70000ca8ab04804c46986605923d8ab00083388108c8c600052b8c407809385b3306010d12978c500049356d14988857917d8c40008c05b452b8a908a5b28c20154658c485e5710d30d429e8c20001494ea54a17d5905145928c400086f89e3218532d304a2460598662de8c20005728a90c00cc2980d128e8a90003225b25eb5ec8c00005ed0870885728978bf5f25f85fa5fd5ff8c00158593228688ae04804c07786686023d26b09205943485900086587d07532185b0cb60186d3290af2968c000085901401527843d04804c07786656c0d223d32a0cb32109243405985900086587d075,
0x84784e89b2ea8470002f34690dc8470002ea3185af5b15ed0002f02f30da4df0002c48b30515f982d8a18b045d84e89b2ea3b960d0158474ee1ce45d0005728920dc4652c146905545d00060484853000e45d5ed6558b78594df04f0505f982d5728b107c31b8b80d686b01556c08443d43d0004df5f982d8b607c07f31b0b443b52b2f72fc0634df0000524df2fc4df0005fc84e5725fe6005761e71fa51385900007907a08008131f0b20b40b78ba31b07b83b2963180c90d432084e5ed04f05082d56d5700150822725ed0004df5f982d8b65ed0000528b44df00045d6558374df45d00007907a83704f0505f982d8b145d00081e84107242781b8775ae5b05ea43145d00e02e85e5ed85985c58758b58c8c15ba58e88914d8860885728aa89b8c04310008a98aa5728868ab32185387114c56d88818017f4068860008c05b489b5b28a93218532d304a2e60d90da2a58a90000c80ca2e646904304a04b2438a90000c00cc28d28e0d189b0008ad87b8390888680a18c387687c0c032108b,
0x52b3e43eb8b405281f49c0750762065f430a8b40002c44688ad03d03e08a3581128215038b400011a17d3eb8358b30005ba5bc5cc5be5cd5bf5ce5d25d55d74ba04f05082f3340b433183b2b263565732f63865963b65b63c65c53565700058d5d758f5d95335d70001425ba8b38b04ba04f05082f3340b20b40b78351493b20e90ee3d18b000084e54f8b01518b00008b28540b483514919854a8b300014c1a957f8b20008b08b104f05082f3610ec35e3b20b452b3af83b2b25711ce8b00000ed0ee14c83d87f35f8b100056f14c54c17f1a98ab81f3610ec35e3b252b3af83b2b21ce8b00002c48ad08a38f13d1a83ea0ba0bb38c4a207826c08f8ab00031f5ed0ce0d30d429e8a900007c07f2612692d40918a10000cc89b2e92ea3b83b91c288600063752b31a63508c2bf8590000508b38470002ee3185af5b182d00031f5ed8615f900084704f0505f982d24b24306951f31f86c4df84e83805389b2ea51f00085a8b22f351f0530d42ee51f0002c405105260d8a15f982d2438b0055,
0xbc13d5701cd5808c800056f83d42e04f0502b105a20082f56b46252742e00014214d5ba3b60ed0ee14c54e1801951ab8c454f84e8c60870888278a82fc8c400033483d87f08a3768c60001021518b108708838a87b87908b35a8c40006570870888278a88b88be2fc0b20b40b78358ba2960c92970db8c28c357515135815065700017818318438f3e817d8c30004a24a30788c20005755c48c000058d84e58f5918301775be0b20b40b783517d3e711711c3fb8be00047157117f3eb8b311d3e70b352b46803d03e3e413782134209609b3a95be0005bc5be5bc0001425ba8b42fc84e52d8b80000b20b40b78351493b20e90ee3d18b400047114c3b654c0ec17f1a93b20b346803d03e38f13f82152d52d0008b06571431ad8b44ba04f05082f3340b20b40b78358ba33183b29634f0c915d3c70e83d065700058d84e5918301778b404f05082f8b60b20b40b783517d3e711711c3fb8b40004a557117f3eb8b33e70b352b49c0750763e42065f430a8b600056f17f57f8b31743e70b30b4,
0x1526c38c00005c2332342b106606908c0928bd38f12038c12000058d5ac84e2e159142705c8302332342b10690920668bd0b483517d3e75792195821664270008c917d8c407809b49c0b387e17f8bd8bd0008ca3e43eb11d3a91378c40008c48293314ed0b48cb82900009683b8cc00033409609b3310b32f605a1d92341e03c53ca35d1048cb00058d84e2e159105c8302332342b106908b08c06682983517d8bc0938cb8290008c917d8cb08a0934a58338298290008cb17f83d87f8ca8cb00039557f1841e35828cb00011b11c2193ab8ca00084685801557108987b8c900004f0502e182f84e83b8c80b43318c40001428b45eb5ec8772e02e785600e04452b2e36570002b25865ec0005b25eb5b45ec5eb00081b81d03a52958b65700e02e8358c442e8c80870888278a82fc42e0003344ba04f05082f8c800058d84e58f5918301771803eb17f42e08708887b8278a88728c887908b58117658218413139142e0002b234f87b8c80b356b08d2b134e1c28c800029c46105d0ba3143e9,
0x42e08708851e84e8c189b5eb3223db00032b87c0900a186f01526c51e00042e5b25eb5b48c158c84e58b5872e151e00e02e85e8ad83942e00084f04405606623e51e0002bf58758b58c3228c15ba63865989b63b65b58e63c65c88942715154f1845143931a983d11b39242e00035c8b14270002e05b45b23db08708842700e85e2e70d432b85a3db00052b8bf0762e30432be2d285c4270002bf56f58789c58b3db0005f66045f242e5ae5b05ea6366586571208772e05b46386595b251e00e63b65b52b2e30442e70b20b78ba8291430d40c434f15d2960c94270878c21613dc0e83db1200002bf42785c84e2e62e804b4270005ba63c65c5bc5355bf82900034f4ed15d63c3c70e83d03db0f64270005865298b95ec58b5b25eb1435b476976b12000e02e83542708708887b08b84c05805c26c0972b81200004274ed8c88cb42700058d84e2e159105c83018084c3eb17f83d87f8718ca4270008cc8290870888a838c05c4275751842330664b80b41201200002bb06a06c2b80900a123a,
0x9c32b8bf00007707826a8bd0002c141a0350442c409c2554790930bb3288b900081b84187765709009209425d0770784770bc0bd26765a03625e32809b24d02a32627c0c48ac0008ac5ac5ae2bf08b08c65765700024d08b08c6578ac00009209425d47a0770bd0be32965a0002c141a0430442c441807509c2524770bc03347965700059c66469266667a66867c66967d22163a0006386595c287842763a65a63c65c65700e02e14d84f1514038751ab58142700083b52b6576570005745bf89c0008891514036576570004ea84f0ec8890002bf5cc5875cd58b5ce58e5d18895d55d842700e02e14d87584f5811805145da5db4270000ce0d329e8750003618b184f00052b4271516575824658c50b033007887f14c2d31bb3711491b35694270001845146570d384f1983f511c11d39865700029e85e15043c14c17f3e11b54608ac84f0005205711f06570000bf0d20dc2962970b05c20005758b18c042718479e5c079f38a08a3610ec4ea4654270005c05c25c000056f87542e0003db
]
private def chunks_g0_1 : List Nat := [
0xbb0bc25609332707525500841865a0008ac65700884e8b98ac00024d2bf5ac5ae8c900008b08c8b98b90000078bd0275ac5ae85e2bf2c408b25b09b8ac0000900920948bf8ac8c565a0084780784190472810bd47a01a01c23265a00025d8bf07707825247765a0bc0bd47832803625e09b24d32502a0c427c65a00000725d4188bd02704307865a01a22f8c50008ac0876678c525d00828184e0bc32b8ac00007707832a4770bc8c500000725d07707832a0bc32966700066566766500009009209441847a0432673280290320bb24d32b22f03009c25e8c40008ac00781b8778bd5ac02702c85e5ae83909009209425d0770788bf65a4783290bc27c69869769569322b0368ac0000ba0be3288bf0002bf2c483909c83900024d08b7628bd09225d41804307841702f65a8bd0002c104304422c2c441807507609b75b25b75e02f76027e0bd0be3298bd0008ac00884e8bd4190390460478bf24d5ac5ae2bf0900943280ba0bb28203523202e8ac00008b08c25b8b909447a3280bb03041b,
0x4709f2bd8bd0008bd24d8c50750764780ba0be8ac2bc0472bd09625b02027e6af6ae2806ac0226a922d8ac00009709b59c8ac0222bd3270440bd22d6a922f6ac0206ae6af27e8ac00025d41859c0430788ac0224780be22d22f6a90206ac6ae6af27e8c500001e02c8ac25d0760a42558bd0000780a14764780ba8ac0008bd01d01e02c5ac5ae6678c908b4170448396670000900924768c50ba26766708766700024c47358c5fb58b5fa5875f85f265a00900a8b98c48ac0450462c207707825465a0000750762548b90006578ac8c98b98ac0000bd0be2818c40000900920948bf2814780780bc0bd32828203532b8ac09a25202927d6af22d6a96ae6ac8ac00024d32602d0cf5ac2325ae0440472be52b4dc2e406e24906b8ac0006578ac6570000900920945fb4185fa0380435f88bf2814785f20780bc0bd47a32b0878c401a01c25e09c3260cd0d12320472e406b2494dc06e8ac00065a04504641907707823000700825465a00065a41a8c908b08c8ac2c104304401901a2c409c479,
0x24d7622bd09641702047a8d18d26570000a689d8d200025447809541702027e7608c502275e22d75b8d10000770782548d000001d02d22f25e41702647a09f8cd0006670450464190770782300070082546670006678cf8cd41a8c90220268d041904725d0750764770bd2c409c2808ca6670000770972528d000000801f0248b922f0430448ce2c309609b25b8cf00024d2be5ac5ae8ce0008cd0218b925d0770782548cd0008ac25d0750760a48b90254770bd8ca2808cd0000770a12528ac0000076678ac41a8c90220268c58cd0750763290bc0bd32a09c2bd04404723028302c8a627e0d12e447006b2db06e66700025d41804307707809709b2c44760470bb3290bd22e02783127e0cf2e406b2db47006e8cd0000ba0be2808c50000780974764780ba8bd0008ac0210258bd24d8c50750760a48ca2800bd0be3298ac0000ba0bb32a8ca00025d87d07707808809709b25e4760ba0bb26701b3290bd2838c500001d02c8bd0750760a44790bb0bc2800be3298bd00041887d04322e417,
0x32a08328302c83127e0d16af0c42de8d52670a48d68da22c06b41d0421b28d95de2dc09f26476615a3ad16d3628d400036736c16476600076453e7667675df0005a35de5df5de00006006206471275641f7147571b22dc71673375809f7187367598d933a71975a73873973a53e8da00014614736c8d90005ba5df5df0004e589c1475ba5bc8d80001b21b31b53688d700009c6ae6ac6a922c06b2db2dc04747006e8d600001901b22d0642328d50004780ac0ba0be8d32507628d10200268cd22d22f26585e08b09605d2d08d400001e02c2554760838d30008c501e02227e76022d75b75e8d100001a01c02022f2320448cd0002544770210250bd2520838ca28066700000900a25465a00047358c5fb58b5fa5875f85f365a59d59f5f266700900a8c48b98d065701f0248cd0450462c265700022f41a0430442322c28ce02d22d2c36a905d05f09609c6ac6ae6af27d27e0ba01c2e50dd8cd2658d232b0bc46b34a0dc8cd0000888780bc34a46b0dc8cd0004188d00430456572bc8cd047,
0x8d48de0000bc8a428303322d0530542e28dd00022a8dc0473270838de05f2e58dd0d42834e416d4e68dc00022c22d03304324f28308e0940d42df8500682d48de00005f6da2e52e66de0ce0d36e02a20c92e21b332308e8da5798dd0000bc0cd0d122a2832a20330c922d47408e6da05f6de2e66e02e28da5791b31d23bf3c216a8dc0001ec20220a3893f11998da0003298d80ab0bc0bd32a47a08328302c83127e0d16af2a25416936958db8d58da03322d0530542e30620ca47408e69722f2cd1b28d969969a7661673ad16d36a5410002670a48d68da8da0002e42e80568db0008d40538da2e48da00022c2d30598d400022a0471b522b01b54103322d6a975b05f0616ac75e6ae7602cd1b27332d97638d909f5ba33a73673873973a5df5410002672800a40c428e2de56708e2648d68da41d1b27337368d95ba7387395a973a54116d3dc1645410001961a13e85a90005a75485a95aa5a700059d5dc66700759f5a15dd8d40450462306670008d40210258c53290ab0bc0bd8d847a280,
0xba0be13e3270838dc4750b88e203324f08c0902d432608e13e00029486f0c92e70dd28e8e20008dc0d42e52e705486f03324f08c0902d38dc00032b47902c8dc09008e2d48dc0002614740970a18500548d48dc0000bc8dc47547603327c4790c96986978e41b48e20a457b1ed1fe3871a213e3f313e0004e389c1673561465ba5bc8e40001b41b53df16e1c836236d0ea8e30002db8e21b41c51d73508e200008347902c47508c0972614750000cd8df0338db06b4762db0900a12618dc0003298d80ab0bc0bd1b432a0838dc03327c8df32509c8e030b5175170000c80ca8e20a457b1ed5181995175170008e13d83dd1671691063773b71468e200016e1701743778e10000540612d98e00000cd0d129e8df0002642674760a408d4d94740c88dc0005410ac0ba0be8c547a8dc02702c5ac5ae8de2830bc32708324f09408c2d38dd0dd2a20d40dc2e054100022e2300438de0000470682e58dd00027e6e18dc8dd3270838de0530542e605b2e28a608e0942d48dc00022d03324f08c090,
0x2528c508332a51700002a03343683122d05d0622e451700000713e4780ac0ba0be51702f8de0475418bd8dc08325502c25003323201c08c09726113e0003273280bc8dc25527c0c98e622f23201c04326509f56b0a44380682e62dc0668dc00001a26508e09f8e78e02e105605b4222438e88e656b0a422c5ac5e85b05ea2d38e91b25eb1460e036a3d815e8e600006b8e60dd2dc0a43478e600016e1c11c83628e800022b2d041c0612e10668e756b0a422c5ac5e88e55b05ea8e91b28e80dd8dd2d35eb1460e036a3d815e8e70003bd3bf15e8e90001b53df3e10e00ed3b01111623788e800006b2438dd0dd8e616e1c11df36c8e70008e63bd3bf3c21068e60001b41b53df8e600016e1741763788e500002a03323201b22d05f06126509f2d98dc0006af4752550833270bc8df8bd00047608325502c2508bd08c26101a01c23254100028051702c27e4756af5170002552830830bc32751700002a03325022d6ae6a96ac47500054102f0368de04722b23123204369301a6950595170ac,
0x32a0830ca44d2e34761b33b13b21698f000027a3255ac5e85ae5b05ea5eb8f000002a03327a44d0ca0d128a8ef00002102559d5dc59f5a15dd2f42f400086d28a0af0b03298ec0008ec2f401d5ac5e85ae8de0478ee3295b05ea0d62885eb0d13252f40000cb0de2f58ee0003253298df8ed00027a2f43298ed0d22f40000cb0de5de2f50473230d12f42f400032932a0830cd0d125344c4760470c42de5de2df8ea0c233a09f2d08ed0002805ba5bc66728389c02c27a0c40cf44c5de2de8a62888ea2c58e78ec0001461478d90df3568eb00006106b22c8ea0001b21b58dc3d73dc1578e700016d36236c15a8dc0000d00da27a2e05ac5ae66700066713e13e00000700825454100013e24e2544770080ab0bc0bd5170368bd69369569769827c5418dc08309032b08e8e623004723113e0000430592d48e60002528bf02a03308e23204204422d0542c98dc00032a54108325254100022a22b0478bd00002a03323204204404722d22a2300640592e40cd3258cc2ca54100028347a094517,
0x3563521082f40000d20db66727a28044b01d0430d644a24f0002f447884b2790c70c90cb28a44b0430dd28b24f02f8de44a0c327a02c01c2550838dd32826524306b09f2db3470a424300028047a8f18f225508324f27a02722e0478dd2e70bf24333c06b0a42db24f00059d59f8d68d30200268cd8de04722f26504344b0c984b0dd2880d50ce27a01e02c25508332308d26784b0000cb8ee04744c8de01d0d825027a0d132332708c8d600047a8d62808d302225027a6af22d6a96ae6ac8d30000c70d866728344c02c0472de25027a2df6af8ea0ce8f408e0942dc8d609b3468d60002d032409c8f40008eb5ba2f489c5bc2f40000450462308f300013e8ec2f42798f00c70c90cb28a44b0430dd28b0368f32f400028047a5ba5bc8f18f289c1b424f27a0275ac5e822e5ae0478dd2e70bf5b05ea5eb2c81b23d23ce15e8f30000d185032708324f08e0942d48e622a06824f00002a03327e22d85005405f22a8f200028302a03327e0c385022d2e40608f10003298f00c30c40d10d228a,
0x7050cb70447a7010368bd5170000be32b47a0360bc27b8bd7017057045170000070091468f341225547802c2500956ad6ac6a922c04322d0190334a951727927a0c34120000ba0be8c502f32b0b885e8e25170001478d83574122797050cb70447a7010368bd4120000ba0be32047a51302f0360bc8de0471a21a53be1102321a941241200065a5418f324f24e2544771476968d83566950e56938bd0362f40bc0bd51724f0001463564e40e60e81474782f40bc0bd24f08008132024f0002790c944b5571ed2f40000bc0bd5fc5fe60024f02f8de0471ee60240c1ed60523101c2652f40c956b60608d24f00028e47408b08e0d13262f40002838c502c0332506ad22d6a96ac24f00059d62688d24300007207307465a5418f313e8ec24347725424f27969824e2f46970c70c90cb44b04328a6956930dd22a8bd03647a08e0948dd2d413e0008d87728f076976b77176d76e2f400002102559d5dc25259f08324f5a15dd32a2f40c70cb28024f00032408c5de14776976b76d76e7717724e6,
0x47427987644d4790d62e304344b0db28202c27d8ef0c447647400047a4e75131741a95594790000bc0bd5645fc47808028231e47a5fe02c02f27d0cd6000c44746966956938bd29201b4740001472f40844798bf3c04782f40002794124e36670c447902c27a4790000bc0bd3204780003544e44128bf2f42f40002798b570576987644d70476b7018bd03625316955919b50f0c427a5ac2e05ae4120000bc0bd56457358358931e3c147a5856697680090250361063bc5876650c44746968bd6936952f400024f08408541251700a14847884b2797057047010c70c90cb4ae4e731e8d614544b0452f42a68d324f0003c95570dd1ed3ca1e52fb8d600044b2f40e61da3572f400008c0902502a85ac5ae8d30000ba0be8bf32b0b80bc27b0c927f7050290327042507016ad08c6ac6a92a622d04104506a30484b00057451725425547884b2797057047018bd02e25009527a0c34a950e1ec5170000ba0be32b0bc27b27f70502a03370425070122a6ad0466ac6a922d84b0008d8517279,
0x8b576977a76b76d77d76e77e77178077278157478378524f0820865172f440c2814120844782797057047018763f522a4741ef5594760d63e71ec2f80d127d5ac6338af13e0004ae4e71e347600044d0324760c427a2e05ac5ae4740000460471ee44d2e74790c62e31ec3f50d327a2e05ac5ae3f500024e25257369669569341202903214827d0d171571471222d0410464742790c450f55819a4120000bd5fc47808031e5fe0c42fe60047400022a8bd04641227987644d0332820d227d5ac6338af4120000bc0bd5fc47808028247a5fe01b02e03060088341200000800a1478f347408440c2797057047014124e38bd0362560c402e27a40c00047866727b3c00e50e77058760c670470122a1ee2e31ec40c11b3e740c00024e47709169669569322a8bd03604747a0bd2750a52794124e38762ad0c405f2e04740000070091468f32f44743c00e60e884b70587670470122a1ee40c11911b3e70c327d5ac6338af2f40003ba0fe10135584b00032832b0bb6670008bf2790c70cb328517,
0x2df0b72e30432308562a55a98e75bf38d18d38747a00024f4124790b30b428a2e70478de01d28b2860c30cf88416f57d18d1a43e324f0002e30430442e70b20b728833a01d22c05d4772d008b08e25147900009609f2514770000b50b628a4120000cd59c8312e05ac5ae40c0003f533f0bc0bd24f40c5a55bf62c64f5a362f65063065153424f0005de2f42534bc0420832df0b725602c33625109740c00024f40c5a564f8855a36506513874124760440478de01d2e34dd24f0002e70b40b72a52e333a02c04309f2d005d22c4760001211223ec4740002530832563881a14120005de4bc1b24f515a4ef40c00024f88540c0cd4dd5ac5ae2e024f0002e31b31ec54a40c0000b10b20b92e70440478de01d2e30b32a05323f50002de5de2f42308de01d04306b4dd2c55955946042e32f40000472df0b20b40b72a502c8ea33a09f2d02f40002de5de24f2308de01d04306b8312c55955942e360424f0000472df0b24bc1b21eb57624f00056466966565758978758713e5f15f35f85fa243,
0x2f44126572e304304447944b2e70b20b728801d0c92505de22c05d3362d009b2f40000b30b440c2e70420478de01d2502860c35de2c634009b6570002f40ba0be84b6570c984401e2a20b60b78a32e70442e32f40005de6570b83356570000bc6570c984401e2a20d129a84b0002de5de51701e02225022d0620642df0b20b72d033609b6570002a03f50b54bc0425952df5940b748533685601d25009751700056d2f42f40000208cd8de04786447a0002f433f0b10b20b80b93f501e0222e706e22d2e80642f40000bc0bd2f45a55a347601e02225022d6a96ac6ae6af29a0b529b2f40008853f548840c5942e35950442c54765720664760005de2f457206e2df0b24884bc5945952f40000210258eb5ba5bc24f47a4125175580c70c90cb2a024f0005de3350b22e70440472e344c0b30d828b8841b75bf16f53718d3e31a45580005ba40c2e30430442302e744b8ee0b20b70c90db5de2882a54bc5a98e75bf38d18d3875170000ba0be8443f55de2a00b30b53354bc0420bc595594,
0x1445661bf2f40002de4bc0425952df5940b465f33a86401d2e30434772d006222c2f400024f2f414676977a76b76d77d76e77e7717807727813560e60e87837854754124765572e304344b5170c924f0000b30b440c2e744b55757c0423ca1de20f2cf5570002e30442df0b72883c33c715751700056d4790b30b42e71de3ca4760004760ba0be5175a50c95a384401e3500fe35408325529a6af47547500084b51701e02c2553f508333d51700025051702222d6a96ac6ae6af29a0b30b52e30442df0b233533d08c5170002a05170b35170000bc2de84b01d02c8de0472a50b72df84b0002504dd51702222d0620642df0b20b72a58d548909709b33908b2d084b0003f551708b08c3395170006575a55a33500fe35408325502c47633f0b13f50224756af29b4760000bc0bd4760224756af29a0b529b47600065733f0b20b83f501e0222de2df06422d6570000bc0bd2de84b6570b23f50222df06422d6570004886574bc59459565700001d02c2a50b629d40c84b00025083108b33a657,
0x2a251700022a8bd0474753f52e70b20b40b74792e304333f0bc0bd33a2a501b02e22c05f0614894772dc2d90a14750000be0c92a24790002df5670b20b78ba01b5945952990bb0bc0d42fd06133d08c4bd47500033a33f0bc0bd2a502c22c05d4772d04140000b50b60cc2a23f500059d5dc62664c47a59f5a15dd62a64e24f2540212520832f44123f54140c70c90cb2a024f00041456c4791477694752e376b0b42df04204776d76e77177235635710835208c0972c64140005ba5bc55847900004304405d2e02e722c01d0ce0d328847500040c2e30430442df44b8ee0b20b70db2314144140004790b440c2e734b0420470900a12c63f50003f52f40ba0be8442a00b30b52e30430442df0b72314140bc56c05d0d42e02f40002a52de01b02e22c48956689905d8ac41456f2db2dc4774753a847614776976b3ec1f85761bf1b235741400054f5ba4760001c11d24f147500033f0bc0bd2f45a589e5a340c33a2e30430442e70b72a523102e47722c05d2d02f40002de2f45de1474f5507,
0x6cc5170008bd6cc0420440472302e30b352b0592e05ae5ac2ca08b08d48e6cc0002322e701a8ba6cc0008568de01a01c04722f0432316990000b10b50b660401a01c5945958bd2320440472308de02f24e0593032ca52b08b08d3375580004756ce6936cc7016956cd7046d069955851769a2e70440472308de2e305902756d0be8a35170005176cf2e70420440472308de02705925008b2ca51700024e7087066d06cf2e70420440472308de0592980282ca08b08e2516d00000b46cf0d42e30532e06cf0000bc6cf2e70442e30cd8312e05ac5ae6d00000b40b78ba2992e304304401b2316cf0000b10b50b62a20bd0be33f6ce0008eb5ba5583f569969a2e70440478de0272e30c68a35580000b20b733f47969a0000bc0bd5572e70b40b72e30430532a502c22c6990005176976ce6996cf69a6d05485580005175583350b27855170002e73400420440472308de0270594772ca7850000bc5572e70b40b78ba2e304329923101b5580000440472e38de0278315570000b10b50b63350bd,
0x4bc04c0b82de5170000b20b45832e32f45de76977a76b76d77d76e77e7717807727815918301ec3e71175761445660482de0d42e05ae5ac24d08b5224140003354bc0480bc2de2f40008f351759d5dc59f47a6ce5a15dd2f42515a55a34142e70440478de01d2e30c68a32510000b20b40b769a2e34795570434144140002512df0475574198de01d24d09709b3405de8eb6570ba3492510000b20b40b72e30430444182512510002540212522f40980a28c92f400025108d0922c433b8c909b2510002bd3353360bc0bd09b24d02c2a525100007207307458978752966965a5415876658f324f51741225169902f03024e8bd6936956976982840b728524f00055869825169369569724e6cc2e70442e30b30c32e05ae5ac2862510000b40b72e304305328802722c6cc00022a8bd0472e70b20b40b728a2e30430c928802833a22c0614772d008b08e2512510002844480b72852e70420440472302e38de0590288312ca47734008b08e25155800051755869902f03024e8bd693695697698,
0x2e00cd24404c2cf04e5720944d76cc00024d5328a408b08c2cb09b3496990005580b10b66046ce45859404759501c2df0b441424d5ac5ae4bd0d42de04c29923e02c5580005572df04204788c45865755833f0ba2fd04c23f01956f09033d5580000bc0d12de2e00646570000b85172de04b04c0642e00d12cd0904d75580000b20b40b78ba2e359404359541424d5ac5ae2e00d429901956f0922c755700008b08c33a0ba33941400059d5dc59f5a15dd5570200250262542f45a55a34148565945952c504c04d5582e704424204a2e30c65220bb2e62f40000b429c2e305d0be2e02e80d45580000b50c80cc60401c5945952c504d5222e604a24204304405d2e14680d44140004140b10b50b66042f45de14614436c0e60e83d42f40006ce4145a55a35572e70442e30c30c62e05ae5ac8a355700069a0bc0bd5222c50480492e855700004c04d2e85220004142df0425175de76977a76b76d77d76e77e7717807727815918301f03e33eb12d18e56f0903e90bb2de04b04c2cd4140002c5,
0x5dc59f5a15dd5575a55a32c52c604d5220b80bb0bc2e604a33d09724d5ac5ae2c85570005174752df5de76977a76b76d77d76e77e7717807727815918301ef1f03eb5570000b20b72fe4750002f424c5576985586976956934756cc2e70442e388c0c32e05ae5ac24d01a01c56f09225d09b25e2f40000b10c860455808c59459533d0bc5224bf04a2cf55800024d5585ac5ae5580000b20b441424d5ac5ae5582e30432e00d469956601a56f0922c76cc0000480492e86990000c86045945952c804a04e2e65580003f54752e70442e30c38a35ac2e05ae4750000b20b40b763a47947533a08e57204904e4c24750005586995576ce2e70420440476cc2e30b356b09223c01a56f5570000b560401c5945956cc8430474686ce0000430592ca08b24d2c85ac5ae6cc0000b20b48ba5570b559459541424d5ac5ae2c804a04e05956b08d33a0ba2e65570006ce5585572e70420440472e30b36995ac6cc5ae2e00cd56c04d57208e2480592ca6990000b90bd0be33f6cd00069902702c5ac5ae,
0x2df5940b20b73350db2966ce00055724c6d028a0b32842e36ce0445582e70b20c933a4c204a08b24d5ac5ae2e02e60c45570000b72e70420440472e35580b347e08d0923342ca04a2cb2e60cf09b32f6d000059d59f5575a15a35a56d05587852e70442e30b328a47e08d09248002640c2ca04a2e634b0d85570000b20b40b75f647f5f328801d02007824d08b33109433a5720de7850000420495956992df5940b78560206cf5720942a20db4d76d00005576ce2c55226cf2e70442e30b30c32e05ae5ac2865570000b40d42e02e305d6cf0000425956992e75940b20b72960c90db33f6ce00024c5572c54bc04c0b22df32d0440472e30b32c628b09b24d01d02e2445570000425956992df5940b20b73350db2965570006cd2512510004135862f400066966525158758b58d2f404104504655884355724c6ce04a04b2e80b80bb0bc33d08c24d5ac5ae2c82510002e60ba0bb5222cd08c09024d5ac34b5ae2e12c708d0cd3446ce00004b0642e12e60cf6cc00004d04e2cf55800058359d,
0x8c901e8656ce00024c59d47a59f4775572e70440474198de01d24d2e309b40c3400c68a34770000b10b63f52df0420472fe5570000b20b40b75572e30430442bd8ad08a23125601b02e24d22c6b06da47709b05d4a40bd0be6b26de3460d456c6b36e06b56e22906b61465041474770005ba6b66e35496b60006043f55945954750472bd8ad08a25601901b23255700025156541255704104504687755824801a01c48028c0b20b40b728a47f2890a102024c0922840c92cc04a4c22510005576ce6d07850c60cb2e30430442e70b233a08b08d08e24d5ac5ae2c70492d25570002840b72852e70420440472e30b30d647e08d0923344d704c2cb09b24d02802e2447850006d02e70420440472e35580b30d647e08d09228b4800263344d704c2cb09b24d24b02e6d00000b20b40b70de28801d33a08b24d6d000024c59d59f6ce0c62e30430442e70b747f28801d02024d09b2d004d05d2406ce0006ce2c54bc04c0b22df32d0440472e30b32c628b09b24d01d02e2446ce0000420485952de,
0x47a0008f347762e7506ce6d02e70440474198de83f2e30b384b47a02f03025e09b24d5ac5ae2e052b47700084b08b08c65425e2c102808708834749d0b925601b29628f0cf84b0000b10b50b66046d08d604204404723041983f8de22a74974c74e0598e201a01c41a02f25e09b24d8ac2980bc29902a6d00002a284b08b0bd0be2c108730706b2d58e20008c984b08784b0008ad78584b08b8d604323141801b0922c408a2568d60002c183f08825d09b25601b41b8d600059d47a59f5576d00000b20b40b76ce6d02e30430444188ad08d09241a2c408a8bc7850192566ce0000b565f5945958d37853f56d06d00000440473038d30008ad7852a26d00be84b08b3450bb8d304323141801b0922c408a2566d00002e24cc0578d300024d8c908886525602a84b00001a01c2327850008bd01b01c6d008e2566d000059d62647a59f6ce08b08c62a62c6d02e304304441809241a02225308a2c46ce0000b565f2a25940bd0be5952fe0478ad2fd3450bb0d40612ff0433000682e26d000024d,
0x8f20002a22fe0c68f100085640c01d24d8f028f0c33404c404c08909b2d18f00000b80b98a34c45228f00002962a20b98e70000b20b40b72e30430448e20200250268358e724d8ef2d029c6cf0be5228e200009609b25b8ef0008e25948e724d5958ef0bd0be34b0878f02d004d05d2408e200009609b34556e0bb0d46cf2e005f3058f00008ee2d05226cf8ef00008a09b4a48ee00001d01e5ac5ae2e00d487501901b02c56f08724504a04b24a5220be4da8e700086401d24d7628e204904d04e23c2d008a23509b05f4a40be23a02156d8e200024089902105d75b2d075e08a7605720be2908e20000b10b50b660459459584b55702002502601c8d60440472fe0c80cc24204a04e2e684b00046887004304a2428d60000b48d347a01a01c0200252546ce25502c24d6d004330684b0962d004c05d24104a2ff0d43040c82de84b0004930ba30404a05f24184b00024256904a0962d02e204c0bb2e46d000008708925f6ce0002a23f50bd0be2fe2fd04c0612de0bb0d42ff04330004a2e2,
0x8f700056902f24a04c2d52e404a0bb2e28f800024d5ac5ae8f70be0cc8f20bb0d42ff04330004a2e28f70008f68f70430c856b0922d330404a8f70008f60c82e204a04b2d32e40880920d43428f70008f20bc0d42e12fd04d8f60002992de02c04c23e8f200002002525425502c24d08b8ef25c25e09247a0002a23f547a0bd0be59f59d8e28f208b08c8f601b46857109b25d0928e63f50002998600bb3498f600024d2e75855ac13e8f05ae0b52d304a0592e50bb29902e4688f200008708886502a2568f00000b48e204305356b08d2ff0d429901901b3456ce8e200030204a0592e256b08d0920bb2e434508989a8e20005570b447a47a00024c59d59f84b8e22e70420440472e30b38f002002502625456f85608708861461761925502c24d24204a04e8f28f50bd0c68f484b0002e66cc0bb2e88f50002fe56e0970c30c629b0ba4d28f200040c8f06146176198f18f224d8f40c68a38f00003404c404c08909b2d18f400000101e5ac24340c06f5ae2e00c30cf29f34001b08908a256,
0x4b2de8e20005226cf5de0005ac8f056f5ae0192e00d42995dd00059d5dc6265a15dd62a62c5de5dc00076977a76b76d77d76e77e7717807727815918301ec3e711711c3fb5570000b10b50b66045945953f504404756e8d30b447a55769b6d174969f6d574c6a16d774e6a46d86d976977a14476b76d77d76e77e7717807727815918301f03e37937923cd0e70e83563f50002fe55701a01c0c30c60c88f825f08a09b24d5ac5ae2e104e2d408d34255700059d62659f2fe62a62c47a0003f501a01c6ce47a8f769b6d174969f6d574c6a16d774e8e24685716a46d804308a0596d98fa8f908b09b25d0928e63f500024d5ac5ae2d30928f98f90000bd0be29856d1461475048fa0005ba6a56d95486d90003428f80ba0bb29930202c52b8f90008e20ba0be8f98f82db04d5220d42e60542e18e200004a0593048f90000880900923488f80008f72df46857187004304a04b08a0c80cc2d508b08d24d5ac5ae3480902d38f70000b48f708b8f804356b09225f09b25c02f23e3460d405d2ff,
0x3e312d1313e90cf2e01fb3e58e200001d0205328f82a056f0228e200046756e8e229647a8f169b6d174969f6d574c6a16d774e6a46d86d976977a76b14476d77d76e77e7717807727815918301f03e37937923cd0e70e83564670002fe8f101a01c0c30c656f08809249c09b3428f10000470b80b96192a256e61761452285e02002f03056c88c0590cd2e05ae5ac24d2db09209b25e8e20002e70b20b40b72e30435575dd59f69b6d174959d69f6d574c6a16d774e6a46d86d95dd0005dc5dd8e28f701a01c56f08809225d25e09b24d5ac5ae2e00d42d285f02f02c29e5dd0000b429683502f0300c923e85f05d6cf5de0bd34b08708809234508b2d28f70004798e28f70870880928f024d25d25609b01b25e8e200034b56f0190bc0bd2a58f70008358e224d08b3440870880923450bc6cf43404e3138e20000270288f034b8bc08e0bd85f5728e200028e5945955dd01a01c56f09225d25e09b24d5ac5ae2e00d48f25dd0005dd24d08c8e20bd2fd04c6cf2de5dd0008ee5de2fd0bc2d9,
0x46801b01c24804d2d08603f80000c946801b01c24884402104d2d008925584b0003f846724804d04e2d00890964d60bc34565700001a02002529c46700024d46701d01e3f80872d104b24501b01c8683f80002fe30656e0c946709b2d004d24801a0200254625dd00024d01d01e3f80870880a18ac02c25302525546700034334b0bc8df01901b24504a04b6ce4da3f800084b62e7503f55dd0420440472e30b30b44678e265759f69369b6d159d69569f6d56976a16d76986a46d86d976977a76b76d77d76e77e7717807727815918301f03eb3e311711b12d3e90cf2e01fb3f83f50005418f12346570c32e00645ae5ac23f24d01901b56f09225d09b25e65700043e6572fd04c23f2de01901b0bb56f09009229800702c24d34925d09b6570006265dc62a76977a62c76b65776d77d2fd76e77e04c7717802de7727810bb5918301f03eb3e33e912d8f10000b961961761485e8e288c69b6d174969f6d574c6a16d774e6a46d86d976977a76b76d77d76e77e7717807727815918301f03eb,
0xbc2a42e504b02c23f8f700030656e0b30c98f701a01c8f16ce57108a09b24d5ac5ae8f90bb0bc2e504b23f2a402c8f100034508d2d204e3004da04b0c42e58f900024804d04e4d60bc0bd2a501901b23e6ce02c24d08b3458f700001a01c6ce8f108b09b34409225e8f100024d5ac5ae84b0d434308809230004e2d28f100034508d08e2d204d04e23e30002702c87584b00062647a0b762a2df62c65700024c59d59f3f80445dd0b784b6570b38f124804d2fd0bc0d12de0642ff3f800001a01c0252546ce25502c24d8f40bc0cd2ff0644c68f10006570ba2e204b2de0bc2fd8f404d24d01d01e24801c24402c5f565700084b0b30c30c62ff0645ae6b06da5ac24d8a301a01c0252546b26de6b36e06ce6b56e22d129b0978496b676976b14676d76e77177235035415884b0006570ba0c92e204b2e40bc84b84401e24d8e22d108708934c84b00009709b3498e200001a01c02029f01e6ce24d2d18ef34909784b00030246704e2486570003068d30b35dd0005dd0b72df84b3f86570b3,
0xb40b728a47f2885dd3033f862e47a2846980c96976956938f924804d04e4d60db8fa08b24d02702823e8fb0003313450878fa00001a01c02f48008809223e04d05d25e09b2d28f900024c59d3f859f3f800047765784333408908a2568f700008708825684300001a01c28c65700001901b28c4770000b40b747f28801d02024824d04d2d009b3f800047758758b58d3f50410450468776148436176193f862e7506575dd0b71ef5ba5cc5bc5cd5cf5d15d55d71b61b73b63f50005bf5d75d700076977a76b76d77d76e77e7717807727815918301ef1f03eb1ef00065705805c59f69b6d174924859d01a01c69f6d574c6a16d774e6ce6a46d86d98f12e50ba0bb46857108a0b334508b08d24d5ac5ae2d26570000b40b73035578f10006578f12df4756570008f10b78f98f70b30c30c646801c2ff5ae5ac8a38f10000ba0c92e546801b06a23f8f90008f724804d04e3070bc0d13005ae5ac24d08b3440873458f700001a01c57108908a8f708b34409209b25d8f700024d5ac5ae8f90bb,
0x280c756d04e2da09e25b25000023e57104d08a2da47a00059f5a18405a33f800024c01f02459d25b59f09e2df2da04e56d0ba2e546204b4d40892d13f500065a54125161a3f55654128fb3f80440472e30b30b447e28a8f785628b02803024d2860c30cd0cf8e247a09233408a4d704d43b25100024c8f459d59f47a0002e70b20b40b728a2e347f04328847a7083f88ac8f02846980c96976956938f982024d08b3310880928fa6cf0db31304e4343f800002f03023e85f05d6cf8fa08b08d08e2d28f900001d02024d08b08c09b3310880922d743404905f2358f00008ac2847067047018f982024d08b09b33109284301b25e8ac0000270288f033108d85f82082000001d02024d08b09b33109284301b25e8ac00024c01d02059d24d59f09b2d004d05d24047a0003f862e70847a23c04804924802002f0302840c969869769569323f23e6cf8fa08b24d02a2458ac04a4d93f800059459547a2840c97067047018f924804d04e4d98f024d31308b0db8fa47a0000410450468778f70b2,
0x82052a00005956d0be34a08808e8e684b00082008b09a25501b23e34604c0bb2e204a2d582000024d5ac5ae82001b01c2990bb2e204a8432d38200008f28f60bb0be2e230204a8200000c80cc2e234a04a08808e2d465a00052a28e85c84e0c874e74c7498662e605f2e80d42e152a00059459565a69b6d174969f6d574c6a16d774e6a46d86d914414550157b1b558f0e70e85918301ee11952a08e34a0bd0be3d552a00065a08b09a25501b23e3460610d42ff65a00024d5ac5ae2ff0d465a82029901b8f265a0000cc2a54a401901b08808a43c82000001a01c6ce34608e84b0be34d65a00001f59d25b29359f09509e59424d34a5950bd0be0cc5ac56d5ae04a04e2fd04c2d20432de0bb2e25410002e35575ba5cc5bc5cd5cf5d15d55d71b51b33b23d10e93f500004104504641956e0b60b758758b58d2501ef5ba5cc5bc5cd5cf5d15d55d71b61b73b62500003f53f854159d23425025000005805c2da2e508808a0ba0cf2d708c3435410002df58347a01b23f25504b08009a2502e5,
0xb23038f15ba5cc5bc5cd5cf5d15d55d71b61b33b28f000025d00700825047f5650b60b78f652a8f02500008f78f285c8f42e704785601f24c43b88c6930306952856986978f60000450462da8f400008808a3348f200025052a8f00b10b50b633e2500005410b72e70420440474238202cb2e009509e0d12c806e43b01a01c2a48f000056e0472e70b20b42e348904359459533b09524d5ac5ae2c75410000410450462ce52a00025052a04404741956e0b60b78202e32e00d15410c352b8ac01b01c25508709a24d02825b09e2d306e43b25000028d85c84e0b86cc2e88ac0000645ae5ac24d09509a2d682000001f02456f85e08724204a04e25501b2a48f50bd54100052a8ad25503523241a08801b02e24d84e09525b0304a40b60b72e752a00058758b58d52a2e70b50b654124c65a5714d484b2df0c80cc34a09e25b34702824d08c52a00008908a25534a0bd0cc84e01b29865a00001f59d25b59f09e2df0cc34a5410000b20b40b756e3f50b554124c75052a04384b65a8ba594595,
0x24d09a8913469000008fb25e08908a25534a0190be56d04a24a04c2e20bb2e49000003034cd09e59534a59484e8ff0008ff4180432e30b30b42e70472c009509e24d02902d5ac5ae2e00cd8fe84e29f34a0cf8fe00058758b58d8ff0472e70b75578ff0008ff0b72e70420448202e00d18fe85c84e6cc8f504a2360292e88638ff0005572e70420442e30b38202e00cd8fe84e34a08808a09e25e56f02d03224d09a23604a2d604c23b8ff0008fb25e2a40190892558fe0000b20b42e35575ba5cc5bc5cd5cf5d15d55d71b33b20e90ee3d155700004104504641856b0b30b558758b8fc8fd8f409e8f20b73308fc00004e05c85c56d8f70c94758fd00058d8f90b78fc85c84e8f408808a09e25e02d24d09a3440ba0c92e604b0582d60442df8fc0008fb25e08908a2558f401904e05c56d0ba0c92a40bc2df0442de04b2e28fc00001b02d24d25509a8fb0000758f10b80b961961761485c5228f408809e23d04a3440ba2e68f90003035575ba5cc5bc5cd5cf5d15d55d71b61b33b28f1000,
0x9009000001ef5ba5cc5bc5cd5cf5d15d55d71b61b73b61ef0009008f408809e3440ba0c92df2e505890000004e05c2df56d0c99000004d38f90b38f90008fc52a90490090147e5650b32e304333009509e24d5ac5ae2c70492d28fc0000b10b50b633e9040009008fe4180432e30b30b42e704733e0b92c009e34a90100058758b58d8fe8fe0000b72e70420440472e30b38202cb2e00950cf24d02902d29f9000005572e70420440472e30b333e0b92cb09e34a8fe00061a8fc8fe47e5650b30b52e30430442e70b733009509e24d02902d5ac25e5ae0892e00d424504a56d0de34d8fc0008fe0b10b50b656b0439009030478ff0b42c009e34a84e9018fe0008ad25590284e34a08808a2c490300001901b23290200090090204765a25e02d8fb24d84e09534a0882d48e68dd0c82df90000008a65a34a59d0cc59f2df65a0008ff90185c84e34a08808a09e25e02d28f2d404a0cd2970ba2e69020005948fb25e59508a65a34a59d0cc59f2fe9010000b48ff04790084e34a08a09e25e02d,
0xcc8fd8fd00065a57102d8fb24d84e09509a34a0882d604b8e68709080008c99059080b72e70440472e32c009524d02d5ac5ae2e00d152b0242a48c90009080472e70b20b42e30438ce09533b9080008fe0b72e70420440472e38202cb2e00950d124d02d2a402452b9050009059090b72e70440472c009524d02d8c98200872e02550350d12a48c900063a9080478ad9030b32550352e30432328ce02d09522d0613460bc46b9090002c20432c02e309e0b30b42e704234a0c68fd90800058758b58d9050b72e70440472e38202e00d10c390756f08746b04c2a402d24d0952d69050000242988ac8fb90700004d85c46b8fb02452b9060005572e70420440472e356e0b34d38202e00c38fd34a08856f02403525509a24d02d52b9050000b90be2fe56d0598fd00004104504652a61a2c290058758b8f98fd0b78f78f28f485c8f90003320b38fd3308f409e8fd00058d8f98f90000b50b64d39000008f90b71ef9004d408908a2da04e05c85c56d8fb0ba2e504b47a59d3f82d18f90000b3,
0x472e30b33338202e00d19062552cb09524d02d28c02452b25500008908a2550352dd04c46b2550003320b32e333004304409509e24d02d90804d05624a02485f84b0008c90b10b50b690465a9030420440479002c009e34a8fd65a0008ff04784b65a4d457102d8fb24d84e09509a34a08825503543804a8708e665a0000b490b90990a34a08809e56901f24c84b2d404a2e20bb2e404c34609a24d02d23e84b0000bd0be0cc84e56d59404a0595952e20bb2e404c2fd90a0002e390908808a09e4a94d42d404a2e20bb2e404890a90900004390908809e90a04959559484e6990bb86303243804a2e690b00007590b09a24d90a02902d0be0cc5ac49356d5ae01f04a2ff0d424c24704c2de69b6d169f6d56a16d76a46d86d914514850190a0002553460350bb30443804a90b00024d02902d5ac5ae2d32ff04a0d452224790a00034a0be84e56d59404a04e59590809509a3040bb34690900024d2d25ac5ae9080004d30438ff0b49080428208fd34a08809e8e62d404e2fe0c32e18ff000,
0x2ff04324204a2e28ff00034a0bd0be0cc84e56c59404c04d0615958fd0432e40bb30204a2e28ff0002d22ff0d42de59f59d24c08b29901901b3466ce8fd0008fc47f0b72e70420440478f62e30b33330a64232cb65709624d5ac5ae2e043b04d0d156c8fc00058d8c90b72e70420440472e30b38fc4238fd09324c59d59f2c68fc0008f943b01a01c2a40bc0bd8f504a2495228fd0008fc08809324c56f0248fc0008f943b8fb0bd0be84e01a2a38fc0006cc2dd2e80870890bc34c8fb00004d04e56c0bc0bd0d12490240352e006424c08f3480ba46e8f900056e5570472e78c900004104504652a41956e61a0b60b758758b8f665a65a00058d1ef85f65a65a0002da04d05c85c65a4d456c0bd0d13428ef01f47a01b01c86765a00008808a09324c34c59d0bc0bd59f2d052285f00004d04e05c85c2df56c6140c90d10db6176193005ae5ac29b02403501a24c08f46e04b8672d965a00000800a25d25500025107507725000900a8fc8f965a5652550b50b633225100084b0b72e7042044,
0x84a34a08808a09324c25e56f02d34c0268318ae0000bd0be84e56c04c04d2a301901a84a8ae34c84a00004104504652a41856b61a0b30b558758b8fc90b0b20b73305dd90a90a0008f78f285c8f490b00066963a90a08808a08e24c25e48066502d03224d25259d59f0982d004c2d190a0002da04d05c85c56c9060db4db04b90924d08b0962d090a00002902d24590900008708925e48001a02d03225909827390600058d8fc0b71ef85f9068fc00025452a8f404d04e05c85c2df56c6140c90d16176193005ae5ac29b03225201901a08f2d00892569060008f08f16191ef61761485f85c8f48fc00025d00765a8fc4195650478cf24c0938ff0b50b69048ad34a84e78590225665a0002e70b40b72e30432c38ce09609c3460bc56c6cf8ff00058758b8fc0b10b50b690447f56e0478ff90334a0930a624c01f02459d59f4d404387004a2428fc0000bd0cc84e2df59f59d24c08f29801b01c2990bb8673479030000b48ff08808a09324c01f0248352dc59406159525f01b29e0bb0d4,
0x5959f59d24c08f25202903224190e0002e430204a0bb2e290c0002e70b20b42e30433f533090c90e0930a624c25e02d59d59f2d004d0612400200262893f500090d08b09624c59d59f2d004d43402002628990e00024d9080495ac2c75ae90d00090c08808a08e24c25e48002d2dc04d05d02624090c00090625e02d24d08b24c59d59f2d004d43403028902690c00008909690804d04e85c24901901a25690600058d3f53f50008ae0b10b59049000433329060930a624c25e02d08859d24d59f4c50c80cc90c0423030c328f01c8a38ae0002d089a2d15220983470d489101c29a90c00034a0bd0be0cc84e56c59404c04d5953030b42fe05959f2dd59d08948a08f49c01b3470bb46e9060008ae3320b32e30430442e70b29062ce0480495955942da0930a625e02d32c24d0c94870db4db09825203246d04a2d78ae00090608808a09324c25e48002d2dc04d05d0262409060002da04d04e85c90624901901a25690600058d5572e70420442e30b38ae4c30b934a09324c59d59f2c68ae
]
private def chunks_g0_2 : List Nat := [
0x4504652a61a2c290058758b9130b790b58d8fc84a1ef85f8f404d85c56c59459759959b0d12ff5ae6b06da5ac24d6b26de6b36e06b56e26b61451485031bd35f85f0000b38fc8fc0004d30b38fc33090a24c08f25202924d08b91300001f02428990a00090a3f54185658ae0439100b60b72e30b38ff0472c091202d24d08b24c59d59f2bc3f500025e65424d0295ac29f5ae0cf2e09120009100b10b590434a0bd84e0cc5945959110478ad7859022569100002c02fe3030b459f59d24c08b29802d24d9110002e38ff0420470b30b490f8439100000938d224c59f59d8ae00034a0bd0be84e2a301901a25684308934c84300058758b3f50b60b72e70420440472e30b347e90f8ae0930a624c25e02d08856f02634c8313f50002cb90e08f08b25202924d90f00024c2c659d59f90e00084a49d8fb04d04e85c01a2498ae0008ae0473f50b10b590433256b04390e34a0930a624c25e02d0882dc04d0615220da2e604a2410320262a03f50000bd0be0cc84e56c59404c06159590c0b42df,
0x34a84e8ad78590225684300058758b6d00b60b72e70420440472e30b390f8f98433338f785c0892dd04c56c0d10642e06d000084a84384300008809324c56f0248f90008f98fb8430008430b10b59043328fc0476d00b49130930a624c01f02459d59f57102d87004a88b6d000034a0bd0cc2df56c04d06159f59d24c08f25202903224191305991300091408808a09324c01f02459d2dc59f89a04d25f02d24d91588b04a6d00432e684e5945953046d00000bb0c82de91500004734a0bd0be0cc84e56c59404c04d06159590c0439082ff5b45b25b05ac91308f24c59d59f2df2de0d49140002522d803204a2419130004d30438fc0b491308809324c01f02459d59f43604d4c50c80cc24204a2e68fc00034a0bd0be0cc84e56c59404c04d5952fe05959f2dd59d0894a048a08f01b3470bb46e9130003030485952e45940bb84e2e234a04a09324c01f0242428fc0008433320b333090a24c08f25202924d08b84300058d5572e70420440472e30b390f84309324c02456f088843000041,
0x2e005322b0306d084e4a425000058758b8430b10b50b690447f56e04734a0cc0bd0be84e59459546a9030b485f04330290c04c2fd05984300085f86708f24c85f00004d04e46a46a0002d804b05f8fd86700001f59d25b59f0952fd04d90885f00084347f0b72e70420440478f62e30b38202e042390e08f0cf0d12cb6570950c324d43b04d25346b02445769b6d169f6d56a16d76a46d86d914514450015e36484300058d8c90b72e70420440472e30b38202e00cf0d10c384390e08f3480b933c84300059902424c2988ac08f3476d084300046b56f04c04d0872dd59900004104504652a8f405c41956e61a0b60b758704d58b85c59459759959b8f658d1ef3f54d46d023e01f46c25b0950d124d5ac5ae2ff3f500001b01c8676d000009309e24c25b01f65a0008f404d04e05c85c2df6140c961761946a0d13005ae5ac24d09509a25b01f23e01b01c2563f500065a0093f585f6d05658ae8430b68ff04404784a24c08f25202924d2c008b25200001f02422f84a0009100448ff0b5904,
0x442e70b733009509e24d02d25e90d9063f500004104504647e52a90b0b20b733009509e24d8f402d05c25e8d30894750c990904b46a0db4db55700058d3f59014fe0b72e70440472e30b38202e00cf0d155709e0a625e02d08824d09a56f0322d604b04c4643f500059903229f49702d08f24c24d09a02649d84e0192565570005572e70420440472e30b38202e00c30cd4fe09324c59d59f4c54fe00034a5990320b984e2fe01a59f59d24c08f2534fe00004104504652a56b61a0b33f50b71ef54109309e0a608824c25e02d59d24d59f09a2df0c92d104b2e50bb0cf29b03202623a01b29d24604e45b6b06da6b26de6b36e06b56e26b676976b87e2185801e24fe50a1653f50008f404e05c85c2df6140c961761946a0d13005ae5ac24d09a29b01901a2565410002ce8f10b861961761485c2da09e08a25e02d34609a24d3f500025d00765a3f58434195650478cf2500b50b69048ad34a84e7859022562500000082e75855f60b40b75f32e35410438ad2502c38ce65a09525b3460d4,
0x5415574c50472df4fe0000c30c628f8a301c5570003464cd5690200470bb2df2e28dd05f89e0222415410000b43465690200bb0d48915942e259504a29a0be3024fe00034a0bd0be0cc84e59447a5953f50b429859d59f2fe0472df3f500002d65a09a24d47a00030290c04c0592fd3f50000410450463062530003f51ef25384b0b72e70420440472e30b33330a68202e00d147a2cb09524d02d28c02452b1ef0000898f759903285c2dd04b04c23b47a00004104504652a90b0b20b40b790a33009509e24d8f402d04d05c5dd23e25300058d1ef90547a0b78f92e70440472e38202e00d10c32531ef00090547a59925325300002403290724c8ac01a08f2532530005878fe58b58d4fe47a00004104504652a61a5570b71ef47a09309e08824c01f02425c1ef0002da54104d05c4d485c08961461761965a46c47a0240d159d3f82d12ff04b5ae2e55ac0ba29b47a00001b01c25665a0004d30b38f08f10b86191ef61761485c2da08a09e34609a57102d24d5570003f547e0b35572e3043,
0x4893f55941ef0bd0be59533b56c0612a30242572c708b1ef00026a59459555824d47f0b72e747a0442e30b32cb07c33324d0006cd1ef0b72e747a0446cc2cb2e807c0bc4a001b01c24b24d00056e04747a0b20b45de56c0bc33b07c43701b01c2a51ef00013e5f65f35f224f2f46696652510760782552522500091ef5658ae24d0b10b50b690434a0bd84e5945952530cc25604404791113e0008ad78590225625600046a0b747a2c20430453f50b32c009524d02d5ac5ae2e091252b84a24d0000460472e747a00046a0b30b434a0b90bd84e0c659447a5952532e704729859d59f2fe46a0005855f63f52c24185f38ce04604709509a2512e73468ae0bc6cf46b03203586325678546a0000430452e33f500058758b1ef0b10b50b69043322533f509309e24c0884fe01f02425c1ef00034a3f50bd0be0cc4d384e04759447a59546a5412df59f29859d3f50000b45415410000433f53f500090809509a3460bb0d42ff30405f54100056b0433f509309e0a624c25e02d59d24d59f09a4fe,
0x33b4fe0002f446a0ce2e00615ae56c5ac0d527e34a78526a0932578d259d59f2f40002e33f52c307c25b33b01f0b825734609c2be05322b0304a42a503509441a46a0002520615220d42e02f400056c0bc69925142125200024d2a501901b24a25100005d5220d42e02500002511ef2500b72e747a0420444192e30b342324f61463d2cb07c61763e09509e2565ba25208f3470cf3370b93421ef0002520b961963f34261b6400cf61c64134709056f01a43b5df04e7632c85ae75b5ac76075e25200014414550236436b1092560003370c30cd0cf33c09056f01a43b04d04e2c82fd30505425200056e04747a0b20b42e34893f559459533b09509e2c705f06105324d2cc4a40bd0be46b0242573052fd08f3380c425000001a01c24a24d0001ef0b747a41924d2501ef00056e1ef04747a0b20b43f533b07c2c31ef00047f0b72e747a0420442e30b333307c2cb2510001ef0b72e747a0420442e30b324f08f0932cb07c08b3470cf3370b93422500002572c659d59f24f00056e47a0b20b4,
0x24a02e6d009e3462c94d24fe00034d4a409a4d22cc41d05961e8666cf1cc1cd50915c3d76d000035b36436f0f06cf00016c1b41d83c161e00061c61d5df61e61d00004d0615220d42e165a0000435dd2c307c25b33b01f0b825734609c2be05322b0304a428303509441a5dd0002f42524fe48985c0b86992e804b2e60ba2cc23b28203502a4d234634d09e5dd0000980a225a4d200004d05d5220d42e12f40001ef2f446a2e747a0420444192e342324f2cb07c08b08e4d26573330c50d543b04d27902446b1ef0008c45415992810ba27b01f02456f09046b04d24204a4d24d20000c30c53425990000cd0d53425410000d30dd2e027d5ae5ac46a00047f56e0478c447a2f454146a0ce2e05ae0615ac27e7854890b859984a2575dd26309334a0c50d527b2f400008b09a2c134d0945dd0000430532c352801f03023e5990005410ce2e005f0615ae5ac27d27e0ba24d2e685c5410002e33f52504fe48985c0b86992e804b2e60ba2cc28203556f29c01f09026154100024d2510b84a409e,
0xdc33c5dd4fe04324201f25708f0904384fe00002403525788f08f09023f0542d35dd0002ce4d404907c59525b2da59401f0a625708c0902635ac5ae2d34fe0000d30dd2810bc27d5ac5222825ae0352e104e24925200047f56e0478c48434fe2515dd0432c307c25b2528ac25100084a2576d08205dd0000432c307c34609c2be05305f8702520005226992512522510002525dd84b0c30cd09e25b01f27b25200052285f2e425104b23d2e58700ba59f28259d23b2570592cc02a08c08f26325100004352225125223d04a8700532c709509a34685f0004fe0ce85f8ac25b07c2c304384a25786734a08e4fe00001f25786734a09441a03528303027c6988bd6936976958ac0000c50d527b86700052269984b85f00025123d85c04a2e15ae5ac27d2e60ba84b0000b80dc33e84300034a4a40d50dc24d28185c6990ba23d04a2e65dd0005dd4fe84a25782034a0dc6d04fe00008e0942c182000034a4a40ca27c03522f2320306d000065a2524fe4890b82e469904b2e20ba0c823d282035,
0xca0dc27901f02484b0d52810dd24204e48101c43b24f00032e3330d38ae00084b85f54185f0005dd0cc27901f02459d59f2df0d785a5945952ce04324204a2e25dd0008ae0bf0dc33c8d30d32e533307c25b01f25708f0905dd5dd00027a32e08c5ac5ae24f0492e18d300025d52269952a42324d28303501b24a8ae0008c44fe0478ae8d30b80bc0dc2810dd8dd2e505f33c8ac25701f25b07c84a0432c34fe0008c92e58dd05f8cf8d325b07c2c304384a25727c0ca8ac3478d300001f2578ce7508d300003522d23202e8cf00027c28303074e74c8bd7498ce0000d30dd28203527d23202e8c90002522e58dd04b05f6d00b80bc0dc27f33c8ac25702424101e8ae00008c08f0902d38ac0002e852224985c03528324d6d00004192524fe04204424f2cb07c08b08e6d085f0b80dc34708f0905dd2e604d3054fe00004a04b4385dd5dd00052284b59927b02424904a04e2e685f0002e22e404b84b0000bc5412e204b2e46d00002522e504a04b4fe52269942324903524d2834fe0000b8,
0x5de2d056c0530560bc2e00c48db04b2e68f00002518f08c446a2e70420442e32cb07c25e02d25908b0952c659f59d26001c27e0d18a327b2510000b72e70420442e32cb07c25e02d25908b0952c659f59d26001c8313400c68a38f00004dd2516d05955944fe2c20432c007c25e02d25908b0952bc59f59d2602510002ce4c30430b82cb07c25e02d25908b0952c659f59d26001b01c2836d00000495956990b80bc4dc59433e86303256f2970940c93364fe0000b984e4c35945954dd0002510b424f2c23f52510002e70420442e30b32cb34a07c25e02d08e09e2c659f59d26001c4dd8a33402510000b20b452a4c35de04933b6990bc4dc56c09e24f00025d0071ef9042510d94fe56524f0476d00c00cc27959d01f59f25b2df0d327a5ac5ae85a5945954bc08b4bd1ef0006d00bf0dc8d32e58dd05f33c33307c25b01f2578ac6d00000d30dd27a5ac5ae2e104904e3008d30005dd2e58dd04b6d06d00000d30dd52227a28203502e24a5dd0005dd04204442324f2cb07c08b08e8ae,
0x6995868f78fd85c8fc2592e88f904b4212e609a0c82c908c3418f90008f68f124a8fd00002902d8fc8fc00024724a04a8f123d8fc00001901a2838f10006d00d98f10420442ce2cb07c25e02d25908b0952c659f59d05926001c8f60bc28003227b2410542e28a36d00008f12c20432c007c25e02d25908b0952bc59f59d2607852800328f60bc2810dd2e522d0548f100063a8f10b80bc0dc27f2810290320dd2592e533c48604a59459508c2412c60548f10006992ce8f70432cb8f10008436d05955946992c20432c007c25e02d25908b0952bc59f59d2606d000025104747a8f10b746a2510008f18c48fc4180433f50ce2e05ae6b06da5ac2596b26de27e6b36e06b56e26b614876957e76b2043e41a623222f0308f10008fb0ce0d42e36998f98fc0002e005f0615ae5ac27d27e0ba24d2e685c8fb0000435224208f624d24a2830198f900007c52225e02d8f62590954218f700001b01c2838f60000b20b42e33f533b41807c25e02d25908b0953368f00bd84e01c56c0610662408f1,
0xd529f0dd56d0a65415eb14876977a76b77d77e78078135f3591c59080002e22e490790614876977a76b76d77d76e77e7717807727813bf16635d9060001c41d41d636e9070003b13b516690600027f2810290320dd2e58dd05f2419050005228fd85c2e62e804b8fe0008438f94180438ff8fe6f17336f473690525990341790603027e6af6ae6ac6a922d0322670983468c52818a48f900023225e03209c26734d08c0a63410ca33e6f67388850206f873922b05970d7492d570e74c70f74e7107519011485085011da90600002902d5ac25e2675ae07c89f41701d0900a222b34d05970d7490a63410ca70e74c33e6f67386f87392d570f74e7107519011485085011da9050006f971173a75253d9010005658fe25990190341703027e6af6ae6ac6a922d0322670983468c52818a48fe00007c08b0952602bd59d59f90300023241b03209c34d8200a642205934122b0268859010008f68f12328ff00002902d5ac23225e5ae07c89f8f141701d26722b0590a234d2ca0a68fe000585522,
0xba3474d209025801b5709060004640b80bb0bc3475669061529088961451444f346400018519e1a63a290800046b56f04c04d0900a22e604a2412d10549060002a12a40328f90005228f946485c2e86cc46400001b01c9060642e804e57024903215246e0ba3470982568940c30cd2de05446446400015216b17136b1520002e02e70c30cd0cf34746b56c02409509e57225604e4578848ac1541721e55031c53639060008f92e00642e804e90624902434283b8f900009e46502443706e2499060000cd52b02446b8f900002902d5ac5ae2e00cf0d12a16d000033e34a08e09e0b82c605959f59d46526001b4dd06b4db46e0ba3470980a256f34c0cd2e025689416b1715014dd00024956c0cd2e00540642cd4db09825689416b1715014dd0000b40b73f54dd2c224f24f0002519048c46d00478f90d99050bc0d18fe4180438ff90825927d27e0dd2e505f90341722d03226702003008c09822b29f0d590625100002902d5ac5e825e2672805ae07c89f4175b05ea01d0900a222b059906,
0x1f0242810ba84a24206e04a2e616b0002ce4c30b84fe0d58670244dd06b46b4dd00034a08e09e2c659f59d9098f62604fe0000c586730959d59f4dd0000b30b416b4640002e724f46a4645955944fe2c20433f52c084a86734a82009e26024f0002ce4c30430b83f50ce2cb07c2e05ae5ac27d27e0ba8fe84a8ff41b86734a08e2c60590302384640000bd0be84e46e2a31529088962560004dd6d046484a90990b0646b06da71c6b26de71e16b0b80bb34756646e5ba50b3370c38841545761873eb90856f0902c625616b0006b36e06b46b56e26b650b00014414514836b46e0003372560c38841544f31c54ef2560002e890606e50b03542257046e0ba34708f0980a226009e34259971f72116b1455021e550316b0007228841e56cf16b3b53b735c0f216b0002e041608b0950c30cd48a90b00046583b52b34290900022d41a0642e806e46d0ba3474d209025826009e57050b50258116c5801aa50b0001751e550b50b00090615290889614414514836b90600022d41a0642e806e46d,
0x6f67388d73466f873909c2be05f5ae75b5ac2630a675e34a8fb5ba6f98f09067635bc5bf76027d0ba2e60c98d127c16c3c23b31d28d100001f02415956f0a229c0ba0c98d155156a18f18b3f18d100036436b1cc9060001451484fd6cf1c98fb0005ba6f973a5df8f000007c9032c30433f50ce84a86734208e09e2608d20006998fb0d46d00000b44dd07c3f52c30496990bb0d42e005f2e66b60004644dd46a6b60ce2e005f0615ae5ac8fb27d27e0ba24d2e623d23b03224a46b0d534a05b0302658d24640002e32e733b3f50b83466b52c709a09c2c365a8fd4216b600005305d05f5ae2cc5ac8fd2334d20246b50000b20b40b733b4dd00007c46446a4dd0ce2e00615ae5ac8fb2c304327e84a24d86734a09e4214640002e33f52c365a8fb0d48fe0ba8fd4210952820352c705329c01f2334dd0000b20b40b72e35663f52c346e5de24d46415290889646400024904e57208e09e3368f046400001f02459d59f4624bc62e5dc24f00024f0420442ce2e32cb07c4644dd46a16b0d5867,
0x4fe0d96b62e20540602bc2e408f0dc3474fe0000d30dd27d6b60008432e40600622e20ba27d28271f03572124905989d4dc61e6cf72214850936b1c14fe0000480496990b80bb0bc0dc86302903248709e33c2dd4d24640002ce04325257102d6b62c484a4648674fe0d92e53470902c66d09034160542520008434fe4fe0004640d92e26d05669030b84162e406046400001c8f60b80dc28003222d05433c0902c66d00006b66d00d92e58fe04a0b80bc56601c27e27f0320c32df0542416b60008438fe4fe0ba0d52816d00006b60b80bb0bc2e256601c04a27f03224124904d0542c608e5726b600052284b8f60c823d2df0596b60002526b60ce41b84a02d86727d0dd8434fe25200025284a4640dd2818c90bc6b600084330e8ff06b23323d0594640002528435228fd85c4dc09e42125200025616b04747a4645956f17335946b66f473646a6d08d28d10ce2e05ae5ac05f06190927e34a90b0302654170432c30a616b00023224703290b0000d586702446b9090002e333b3f50b82c3,
0x2822cc0900ba41c05b2e69090006b50d98c99052e58dd05f0d123d0662e16b50008d26b534d0a626542201f0682632cc08c3410c84150562e66b500009c6b52c76b500002d5ac5e82325ae0240352c75b05ea27c0ca5eb1451485018d20005226998fe4fe0ba0d985c2812822e88fc03504b27d0cd3464d22c92cc0438d100007c8d15956995942c341b02d04390384a6d041605f0615090d98c92e561e00034a0ca86727c2e20350ba22f24903057261e6cf9061cc5091c15090008d12c341b8ff02d04390384a41606123d0592338d10005228fe4fe8d10ba0d98fc23d28242109509e41d61e6cf9061cc50935f0f08d10000bb0bc84390584300089d5228fe4fe0ba0d98fc23d28242103504a09e2cc34d4d28d10000b80dc4c089d0005228fd4fe0002524645955944fe2c20432c02520000480496990b80bb0dc8630290322e604a33c2492414d22d605d4fe0002cb2ce04346400007c2525955944642c204341b02d90384a6d026341671c71e4fe54159927b25200008e09e2606d0000,
0x74674e6977107477517488fb33e8c92e590754b20c20e3a59010006f67386f87399018fb0005ac5e85ae2be5b05ea5eb8d700014514835f36b0e22230008d79091110d98c99052e505f2be8cf0d122d2830240322e105622b41508c03026411100090c05305d05f6a96ac11190b41522309c34d0a62656ae6af27e03011100005305d26308f09322334a0ca8d786727c2d88fb90d16c3c21d23b322300001f0242650a634a34d09c0ca4d22642d890d1593bb18c0d51113ba1110006cf9061c11cc37690d00033b8fb5ba6f67386f87396f973a90615954818b18c3a018c00022d2be8cf02409c28334634d0a627c2650300c32e105622b90c00002d5ac2325ae0242be5b022b0565b22e15b49090006b50432c141784a8d206106b8cf2822830ba27c0300ca41b57022b0590a24220a63486b500023323d0598d20002c36b52c184a8d20d98c92e505f2be9095ac5e85b05ea5eb14514835f36b0e26b50008d290905f06123323d2cc0900a205b3410c82e68d200022d23656681c0350680aa,
0xd909034884386722d2e40648430000295ac8f127f5ae0d15412e406b2e106e24984300034a50906b8672e450900061e0b80bb0bc0dc6b527f02903233c24904c04d2e62414d20542c608e2dd61e00004a04e2e66b50005228d28f646583b5090d985f61e00034a4dc06e0ca24927c03550900059d59f2c662e5dc25200025284361e8d18ff6b56f17336f473611104384a2c14179015090d98c99052e505f8cf28327c69803041b41622b6937446957450d109c7466972e157074774890754b20c20e3ec1fa39a1110009090358cf05f0612326b06da6b26de24905941509450b50950900027c2830300ca22b33e34a09470d74970e74c70f74e7107518fb90900002902d5ac5e822b2325ae03569370d74927c2825b05ea69570e74c0ba0ca69827f70f74e5eb6977107518fb33e0d13379010002c38d711141784a90105f0616b06da6b26de90b03050b28326327e0a685027b5720cd90d16316c3b31110002be8cf09c27c2822830300ba0ca69822b57069370d74474969570e74574c70f,
0x59f2de04804c84304746407c25e02d2592c608b16b0002df84385f0d733047d01d0d327a8430005838fc8fe0d927a3300ce85f00007c8f70c00de25e28256601b84300016b8435096e185f0420440472e386759d59f46407c25e02d2592c608b16b0002e75830ce0d30d40de3f528233007c25e02d2596e001b85c85a6de6da03024085f0000b32e33f50442e74dd07c25e02d25908b09561e59559485a03025126059d59f2d084300042001c2512c505305624061e00005d06624025100016b5092512e747a0420442e386759d59f46407c25e02d2592c608b16b0000ce0d325133025100027a2e05ac5ae50900007c25e02d27a0d46998f72510000b32e33f50442e75de4dd07c25e02d25908b09556c0db69942001c2d005305624016b00025116b2235ba9048c41110420440472ce46407c25261e5090b80bb0bc0dc56627b27f02903241a33c22d0902c625801c27e8500541110008436d08d206b5090d92e42e806e86742234808f26009554159927b5090008f68f125841a46583b509,
0x5ac5e88ae5ae5b05ea5eb36e0000c10c25dd32c0000ca0dc4735850702795865a702459d59f5a61ef2de04c5a124a5a332c6b602d25000025050936e2e746a0ce33007c1631630000420440472e30c325227936e0002e70ce0d30d42e333290a3f52790c40c98fe0c228203548028916346d04a04e2d736e5955940906d02da2600957441630002500420440472e30b30b446407c3332500002e70b20b40b74dd07c2e333290a3f52500de36e0495955946d085a2970db2da16374408b0952602500002d26cf9061b81cc35f74400002d5ac5ae8cc2d23900005668432892a346d48004a0db2cc1630900a225832c02d01b28757004c8320952c570174470474570674670974770a74836e1bc4ec36017236e00036e4001721f53904011a736e0002c70537122c571409e7167186cf7198320001633b23b31121630002508325956990db59428d2970c92500002ce56683284324948004a6b52872cc0900c432c83200015290854c84300002902d8cc2c783283200047e16b9040ca0dc27959d,
0x5a06506b07122122801d01e02e59d62664c2522385a162a64e61463d61763e5f52de5a58504bd62c64f5a361963f61b64061c64162f65063065136339a1e021689624f0000b20b756633e1ef14576977a76b1444f61e177d36077e7817801ef00024f8d705a2211ef00016325b4dd01f2e50ba0bb22125705a05c69369569769816b2cc04f59559484e2e816300008c08f0904a10353430cf29916b00007c2c341b05a22101f0242bd59d08e3f80b40b783501c29c0be4a416300052a1ef00911156516b2235ba16390436e25004204746411100025046a04804932c0c80ca0cc3322e569904a0bf33c74427a0d127f0329052492414d205d2d62500000295ac27f5ae0d22e174400046425032c0c80ca0cc3322e504a05f8fe0bf5669050d127a0292802e104d01a24946a0002792df59d59f32c00025033232c8d30cc0d727947d01f25000007c36e0420472522790ca3323338ae6b602d8cc36e00036e46a36e0000ca0dc2792de59d59f5dd0003330ca2792df59d59f46a0002503326b6,
0x6b627e50b14876977a76b02041777d50177e1cf78078135d32c00032c4dd36e06924f2222596a96b06da6b66ac6b26de6ae6af50b14876976b57e2162043e432c0002bc2c006562e62c83836e00025032c06906324f22232c0002bc2c005e62e22262c02902d2de5f532c0002df3f82bc0692e524f0ba2220c406122502229b25000001d01e22541706524f00007c25e02d22225908b2bc2bd06316b00025d4190070691639048c416b01f25b24f06306d2224450ba44301e16300022125705a05c2f086c4df04f0bb2cc27c03508c0902be5ae5ac87416b0001638c416b01f25b24f06306d2224450ba01e44316300022125705a05c6932e66950ba0bb6976982e804f2cc16b16b00007c2c305a06c2212bd59d5a15a35a52de8380610bb22244301e24f00016306306d2222275ac5e85b05ea1ef07c25b01f22125705a05c2be5b25b408c2e184e5945952cc1630001e11ef04f05059559484e2e60bb2e81ef0001ef24f1ef00014576977a76b77d77e78078135f3601e11e10004135eb8d7,
0x29b8507472cc0900a20cf34124f00001f02459d5ba62664c24f22259f06106325c6b06da41322562a64e6b26de50b2509048c44440bc8706b674774606c91583862c64f62f6506306510ca33e34a0a626561463d61763e61963f61b64061c64136339a16819a54b19a00004f0502e87470002cc0a234134634d0a60c80ce74548f7460002bc5262562500ba4dd0dd4440bc2e605074506c83862c64f0c962f65063065133e34a0a626561463d61763e61963f61b64061c64136339a1e02168962500002cc0a234134d0a60c962c64f26530462f65061463063d65161763e61963f61b64061c64153d7450008d724f24f0002e52500ba8d75262500005dc05a2214132bd06306d2220297449041ef1ef0004434450ba7440002c38d70632225dc00059d59f4132bd06306d2222275ac5e85b05ea1ef1ef0000b20b733633e46246a00062e5dc4130002c205a2212bc62e5dc36e00041805a06c22116b59d62662a32c9048c436e06924f2222596a96b06da0610636ac6b26de8380ca6ae6af870,
0x78078135f35d1cf16b00001d01e41724f0651e100041819a2222590636a96b06da2e76ac6b26de4dd8c46ae6af50b14876977a76b27e02041777d77e78078135d35f1cf19a00001d19a41719a0002bc2c041314876977a76b77d77e78078135d35f1cf19f00025d4190071e122125769369b6d169569f6d56976a16d76986a46d86d976977a14576b76d77d76e77e77178077278135f0e777478377578453c12e90419f5ac2220631cc35b08b2e74dd12e0005ae5b01ef19f00027b8c40bc27c03519f41a0900943e212a12e3e83f20ba86734812e0002e05b45b22be2bf35b0550900941051091fe2e34070cd0ce3743e01021ef00001f59d84a25b59f07c1ef22201e24f0652c35dc1e11e100022522706824f0000632bd08b08e4131459066cf0e21cc35f1ef00001e5ac5ae2e05b05b45b22be06522706822519a00016300932c22336e0691ef07c19a22105a05c8d72226b06da0612250320536b26de50b25a24f9048c42e60ba0bb4440d974727d2cc4d20cd3461630002562e60ba0bb,
0xbc2e42e80522ca0a654119a0002c20550592272c007c06b25802d22205422871203522f01b26071484e0306d00954918507164820b87187196cf1c516c3ad18c0006a16d76a36a46d86d918b00001f02459d62664c84a41a59f41362a64e2bc19a2226b06da05d05e05f2bd07c24f6b26de50b18b1689048c44440bc8706b68ff2650a654134a0ca18c8386cf1cf3b31da1680002e746b52625624f0ba0bc4dd0dd8fd2630a654118c6cf1cf3b14fd1681680001c91cc4fd18c00018b8709044448c40bc6b68fd2630a67466f173354134a0ca34d0a26f473618c18b0002e746b5ba5262560ba0bc4dd0dd2e68fd2630a674534a0c990d15957718b4f816854b18b0000298d706524f19a00041816b22105505922706b22819a2c02c106122202902d25e19f9048c44450ba27f0bc2e48674970a229f2d50a60dd34a16b0002e02e352b19f00007c25e01b02d25908b09526019a00059d59f16b19f19a1e12222599046a96b06da8c46ac6b26de6ae6af50b14876977a76b27e02041777d77e,
0x18b26c01b2310632225ac5e82c75b05ea5eb1c500059d62664c25206959f41362a64e2c506122201d5ac5e85b05ea5eb2c72c806c06d06516344144a0b42df62c62f6308504bd61961b61c3623631db19a00014416b36c0e60e836b18c0000e50e736b16b00000826959461463d16859561763e16b22105805a69b6d123069f6d52cc08318b26c01b2310632225ac5e82c75b05ea5eb16800002102559d62664c25206959f41362a64e2262c506122201d5ac5e80665b05ea5eb2c72c806c06d16344144a0b42df62c62f6308504bd61961b61c3623631db16b00058c16316300014414736c0e50e736b1680005eb4131630b84bc4bd8501630002de2e40b362c64f85062f65063065133761963f61b64061c64153d16300025511158656516312e00916b22316822169b6d169f6d518b18c19a22205306106322705905b24f0325dc07c22f2320301c59048c444712e0002e72564474dd1c500002902d24c5ac5e88d719a0592585ae24f06b07c5b05ea19f9042288c40354455eb0ba23227f,
0x5ac5e85b05ea5eb2c806806d2261634419048932550001ef19a06b1e189e4bc2de0bf25000004c04d1cc1e189e4bc2de0bf1ef0002e03f547a0ce1e10009043f547a0b41db0002402c75ac5e85b05ea5eb1cc00022c2c75ac5e85b05ea5eb19a00052a58652958a16800900a26a59461463d18c5955ba61763e19a22105805a05c69b6d12ce1db69f6d52cc08318b1cc4419048431e15ae5ac05306156c2870d10d28503411680002222c702d28c8cc4dd1e100058c6cd2e69040ba0bb8431cc07c26b01b4a21cc00019a22105805a05c69b6d12ce56b69f6d52cc08318b1c54419041db06106356c23101b0db4a20c948c1db0002222c702902d86b8cc6574dd1db00058c6cd0b32e60ba0bb56d06d4a201b3458261c50001681c500726a59461463d18c59561763e19a22105805a05c69b6d169f6d52cc08318b26c03501b26b07c1cc4419044dd47716800058c6cd2e69040ba0bb49e3450cd2e15ae5ac29b1cc00026959461463d18c59561763e19a22105805a69b6d123069f6d52cc083,
0x49b48e76076361d61b6194c10d16400006cc0b50ca58c2796cc0004d747a0d50db4dd58c3465090d16cc0006410431db1e158c2790c80cc6b52c808b2ca6410002c763f08b2df4dd58c2796410002c556706163f1db58c1e10c80ca0cc52265a0bf28b01b26c08333c6400002c756b1cc0360c50c90ca2e02e743382609c0d434563f0002c62ce56e46407c08b08e27501a01c1ef2554fd5ae5ac48e63f90458c27a1ef0002873f50b358c63f0002cd2cf04a5dc0002e02e14bd0c04fd0000cf0d10d33492550000830902dd43c56f0b658c6cc0cc2791ef00059d62664c25259f41362a64e2c50612551ef19a46b06506b4fd52958a22201d5ac5e85b05ea22f01901a5eb2c806806d2291634419048931630008cd2504fd00001e02222d46b00004c04d58604758758a36e0651db1e158c5dd49b0d946b1ef01e0226b687004a2411ef00001a01c02024204a8d66b52e20d746b00056b1cc02002632c58c5dd2e047a2890ce36e00090447a46a32c00002102525058652958a19a06506b222,
0x49b0ca8930002e02e30c30cd0ce34088f0002215678bd1db1e101b0c80ca0cc26c0838f60bf33c85f00022a23056e69b6d105505969f6d522e2cb2cf07c06b18b6415ae6b06da0545ac88f6b26de50b7482e30d92e274800074827a85f6cd7480000d10d385034088f00027e48e02f86785f0002e62e80bb8320000b30b448e0c30cd3407480002c874622222d01901a6410b688f25564027e6410000270288cc7460000cc6cd27964000058655858758a64069b6d169f6d518b50904763f0530612cf05956b74590458c0ca27963f0002e30b30c558c2797450006d863f0430591e10ca0cc2e149b2ca07c0d325508357101b26c63f00048b6d790427958c6d80002e047a0d36d70002ce56e46404305907c2cf04c6d70545ae5ac6d850990427927a8505090006d90b70d350950900047765724b6d90006cd2e65220bb6d80002c86410b658c2795dd0cc2e10d325588f01b49c6d70002e03f50d10d30c33406410005ba6141ef0476176406415ae75b0615ac5dc08308c09075e2dc07c6cc,
0x2791c500074858655858758a1ef50969b6d169f6d518b1ef0008d78c98fc8c90002e01e12212220596332c86366396388fe00058655804758758a8fc8fe0431db1e158c6402790c86b52c808b2ca8fc0002c71cc01a08c2cc04a2415ac5e85b05ea5eb8fe0006d88f70431db1e158c8930c80ca0cc2e10d36b52ca07c28b01b26c0832558fc0002c756b1cc01c0c50ca2e02e74338266d709c0d43468f70002ce74858655846458758a1ef5090592c808b8d70002c65095090005ba61463f6177488c95ae6b06da75b5ac05f0610632cf7859022756b26de75e2cd08350b26c0948d30592210431db8d66408ff27e76076361d61b6194c18310da2e263f0004d73f58318d600056b90226c08e0908d19040dc6408ff8d30002e74d70d50db4dd3440c927c8d100019a8c98d169b6d169f6d518b8c90002210430478bd1db1e101c27508e6402ca0688f60bf8702c908c0d44bd8d100085f0550592ca07c88f9048930d96408ae04758858a44158c8c90009028ff0bf0dc26c08333c8ae00048b,
0xca0cc1ef6b52ca07c26b01b26c08333c1ef0002c74fd4a05dc08326c01901b24a4a00000ca9044c01ef4fd0002e02e75936d70c359465a0cb5950c256d04a33b2cc8cc01b08326c4a00002ce56e4a022a69b6d105505969f6d52cb2cf56d07c06b0d80dd22e18b26b01b43a0836413473490542e20d543a00058655804358746407c58a24b08b08e43b01a01c27632c0904fd5ae5ac48f0d80dd3477450b658c27a4a00000d10d34a032c00026b2c601b01c0592cf06b24b24b00001f02459d25259f4132c50611c584a06522d5ac5e82c75b05ea5eb1c500004c58659d04758759f32c58a58c1c51ef4bc5dd0cc65a4c006524204a8701c50000bf0c04fe1ef0002e090a47a0ce1c500026959461463d18c59561763e16363f1ef8c95ae6b06da5ac05f0610632cf6b26de2cd08350b1c578590227526c0908d30592211db8d68706b649b4a30dc16300004e58661475b18c5875ba61775e8b558a1c50902dc07c6cc48e49b76076361d61b6194c10d11c50002c505305956b1c57459040ca,
0x43a48a8312e39042e20ba2791ef0000c985048e43a00024188f0329046402830da2801ef00016300700826a59418c5951c543a1ef7504a05ae5ac05f06106356c2cd24d0830902760352dc07c5092e75dd8d11630004dd6b633e4a30c15dd00090464027e8fd0d25090000c10dd4a34fe0001db4a08fe9046404bd22169b6d169f6d518b4a00000478ff0bf0da0dc33c08c8ac4bd8dd0d44bd0002c708b08c2cc06856d4a022169b6d169f6d518b4a00000479024a09046408ff0bf0dc4c04a00002e047a6d70de4dd0ce0d44948ce4a000058604758758a4a00431db1e158c6402790c86b52c808b2ca1db0002c708b08c2cc5dc04a56d2ca4a02e79044fd58c2794a00000de2f44a00001ef05f0610632cd08326c01901b24a1ef0001ef4a085f8fe9040550592cf64006b2ca07c26b01b8f62280470da8ae1ef0002c74a02225ac5e85b05ea5eb4a00000477854a09046408ff8ae0da4a00000472e047a6d78cf0d426c0832cc0682a556d0de4a000058604758758a6d84a00431db1e10c8,
0x7851ef00001a0328f10da2806cc00084363e26e09061d2876cd3420b386763f0007602554c376361961d61b61d0002c805963f9046404a06cc22d01a0328f10da2804a000002902d22b06e27409057201a2766cc0002e084363e2760900c30cd0ce56c06b2de3490d063f00026b2c601b01c02d0550592cf56d06b4390835dd9046416408f65dd0002e384343a2870ba0be27e0b30b43475dd0000c30cd48a43a0005ba6141ef08b08e61743a5ae75b5ac75e26d01a01c2760905dd63e90464164063f52958a58c27a76032c4c376361961b61d1ef00004363f2e478506463f0000bf0da0dc33c6410005875584dc58a58c25527a63f0002e33f505558622163e00052b48e0b38675dd00043a9045dd64043a0002cb46405558622163d00007c08b08e2c80594a05dd26d01a22d5dd00002902d22b06e27209057201a2765dd00004e6b50d94dc4a000043a58622122202d05519f43a00004346408b08e19f01c02d26d43a0002c60550592cb56d07c26b01b01c02d1ef6b06da0546b26de50b,
0x5ac5e85b05ea5eb5dd0002e084363843a63663322d24106806d5862cc2e76d70830d43410c43468cc01b6b50de4a21cc0001cc19a4bd0610635ae56c5ac24d83163e50919a0001db2509046404bd52958a44158c4bd00056b19a05f0610635ae2cc56c5ac09027624d0192dc07c5098d119a00019a1db19a0001cc25206106506b25090464036e01b02d6cc8f66410832410594251cc00026b07c2ca05906d5670c822b6b536e0002c52cf0592520001e18fe58625000056b1cc9040ca0dc27927c58c58a5290475879021cc0001cc0612c556c0d50532e31cc00019a58655804747a1cc6d724d8f733665a0c21cc00059d1c559f4132c506125206536e9044a06cc5dd25006806d22d65a8701c500022424102202625025000000a01d01e02d6cc22f24265a06d84d5dd0000c00cc4bc4a00002e02e388f07c0ce2ca06d2e736e00019a04c04d58658758a36e2520002ce25263d07c1ef5dd08b08e4a05ae75b5ac75e63f9046406cc27609061d64127a34258c58a5290434918675872e4064,
0x800a1471c51463771db19a2af4ab6041cc2346937016957046967050550592db31750c79379206b23902702f3ba8912e48311c500023c56b1db2af1cc1db0008775864180802211c76937016957046967053160db4f71db00016819a2af4ab6041cc23469369569626b0361c51c50000470632a85865b12225b05ac1cc0002340550597012392db70402806b70527927b8310bc2e41c500004505a58622119a00023c1682af0632355ac6338af16800087758641808122105c69369569626b03643416800059459559716300006f07007112e07307416816300900a26a59461459518c5ba6171ef1c519a1cc1db4bd5ae5ac05f06106356c2cd24d09027684350912e0001db05f0610635ae2cc56c5ac09027624d8435091db0002c71db5dd22d8439046406cc1db00024e1cc25225090406506b6406cc36e01b02d8f66410832410594251cc0000610635ae2c556c5ac05324d5092e72e343a0d60b427e24e00024e2c76395dd1cc9046406cc22d24106d58658758a4fd58c2791cc000,
0x61d63d06206a86363e0668504a882802d44963e0002a92ae09763e0003204a20cb63d0002b04394ac06686306e25422b4ad02d0d43c90b727a61d00026b59702d59700005805c23b2b02ae0970622a96170002212332a62a741541c4a706a04406208123606e8504ae44984e59700085c2b004b04c23b5090003603776966956932334fd2c35655fb86384e53022127c2820ba0c957b19e3831f05092e806a2e63770001e521b55650900004c04d07a4fd44f2de0bf0c131f4fd0004bd8634eb0c90db49e4fd0002e80c683c08b08e2e405d2a94bd0003774155655fb70186370453070527c37700058636e05870123b70470547b86384e5223770002332a74a78660442544eb86384e52236e0000c50c92e449e0db25400000323a56b24e05806a0802540794ac0db0dc49e0c931f44f0c125000025e02d2352596a96ad6ac24e0001db0351ef23404658622124d00069370169570469670531748a8ba27927c0bc1ef00056b5f187758641808022169370169570469670548a0db3161db,
0x1751680001c525000700936e2af4ab6041cc23469370169570423c69670527905505956d31743823902f0dd4560bf27c8c50331c500087713e19a58652922141805c08158a43402f84844158c36e0002762508d219a2af4ab06506b1cc2ab50903236e69370169570405969670526b02d50c2366a97126ac7146ad7151fb50d25000061d03514536e08008143906e2b036e00061d2a85ae7125ac2590804ac7140dc71548e61d00008b0974a70c80ca49761d00023423963e03303505969370156d69570460469670526b0302798c55090002502af4ab1cc37703514563e03214836e08008163f5097017047052790b50b63c925000023350944861d50900086384e32063f0000c80cc61d0622a831e09761d00085c8662b04fd00036036e69370169570469670547b5fb86353027c36e00023336e2214150442ab08b2a835b1ce36e0005864fd36e36e0002341ef63e00023c56b0b50ca0dc24e08008127984e32037700024d03214825003514537708008150961723363e44884e863320250,
0x27749f02d4784482870d24ac06a0c44aa4bd00024d03203527402d4bd6d844f0b10bf27c24d0000c80ca0cc4eb31e8630934155226d800031f51019e53c57b7844bd44f0b20c127c4bd0000c50c95635835f35855092824bd13e5655fb5304bd00004c04d2e40444bd2a74bd0000c10d429050900025f02d25a6ad6ac6a923624d37744f4a70930bf0c02de04c2c34ae06e24d0000c80cc4aa04a31e09341537700048049f84e0bc5222c341506e0934ae24d00056b24e0800811ef0324fd22123a04627337751020d3821a91ef00027702d2350624ac0db0dc49f1ef0001db24d36e05805c1452776937011ef4aa6957046967052ae08131736050c7932007925101758ba0da3bb1db00023404622158636e00000800a1682501462af4ab6041cc23423c69370169570469670505531750c79379223902702f36d3ba8913bb8311e42e416800087719a23c58606922141805c0812ae25000016819a2af4ab6041cc23463e69370169570469670526b27927b50c7937920bc3160803bb35a
]
private def chunks_g0_3 : List Nat := [
0x4669370176d77d69570476e77e69670577178077478377578450c20037f12837c7a240879e7a11db0002ab2af04405e2a85865b15b05ac2221c50001c50a01681db2af4ab1cc1ef00924d69370169570469670526b02d50c79379248a2500803160da4aa05405723616800035a47b0bc5fb53027c3bb17525000023324d08008174544f0bf0c032024d00024d06506b2ab25014537744f0bf2de24d0005633776d802903223625a6a96ad6ac37700061d02903225908b6ad4a73776ac6a924125000076977a24e14576b77d77e24d78378024d00023469370169570469670531750c7937928ba2791ef14636d4f70bc31608025827c3bb1751ef00026b27b63e0bc3163bb08035a1751ef00019a1db0070092501db0001db1481ef05805c6937012ad4aa6957046967052ae08124e14550c79379220051047b0d90da36084e2e83d71e41db0002331ef14524d0800814fd4bd74544f44884e3200bf1ef0000c80ca0cc34874500031f5104bd03219e27463f02d44857b0c95094ac5112184bd,
0x7f57f325000016807b1c519a1db00900a14825008008137705805c6170322760a02ae1680002334fd59709127603263f44883c4ae0662ac4a906a0c32aa08c31937700037769370169570469670525848a50c79379225025000023337744f4a70914bd2760322de06a8665655fb53023a27c0353770000b80bf0c145f4bd00083a83c24d25f27602d0912a741504d58625a6ad0444a90c36ac6a92e137700003224d1453770c84bd02d61d8635653c96b50b623605d4a90c327a24d0005225655fb5302800304170662e62e806a61d0000c82588284bd04d5865220464ae8636b548109331256d0dd4bd00003222122b56557383c5fb77a04477d5304a90c377e31850d7800c878179f79e2803d835c1744bd00031b31f5100c319e1a60b431882802d5616b637700023a45356357306906a23c76977a01076d77d24d8850b10bf76e77e7717805222e80664a90c377278141703082850d79f79e3bd17435c24d00031b31f5100c10c320d2e831809721937e3813e513324d00076977a36e1ef,
0x24d0007057047012334fd59719e08b08c83c7454ae5105132191ef00061d19e19e00035f24e1451db0001ef1db2af1cc1cc00036e1ef1db25004670108b70452925770531758a8ba27958c1db00016809961761d00900a14824d2af4ab1c509e2a85ae7125ac71471550d3190c02065120de29016800019a24d69370169570469670550c20037c8038058064a81fb24d00023319e07b0a324d0814fd4fa44f44884e3200b824d00083c3194ae0660c34a94fa00039003224d44f4bd2de04c06a5655fb23a53003527c24d00083a83c24d24d00025a25f02d39000063e0800814fd19e44f44884e3200b819e00039008219e83c4ae5990664a919e00074531831f0c44aa06a0d44ac3900006d856b1454fa57b80680580337c37d19e26e21939019e0000c90ca31831f5104a10d45114a21a86d800035b24e14563e00079e7cb79f50d7ce7cf61d0002502a82af5ae7125ac1cc23469370169570469670571471550d50c1fb61700036e69370169570469670550c20037c79f7f179e1fb4a87f6,
0x24e0001db19e08109583c4ae51321938337f13a19e0006170951c536e69370169570469670505c25708131750c4ae20037f0d74a91fc1ef0001cc00900a1481ef2af4ab1c507b24e37769369569650c79348a7923590804f80b62793160bc1cc00044f4a708b0bf2a82de0643770000c80ca0cc70570470124e0817454ae51306e34a08221b51256d0dd24e00035f14525e02d25908b6ad4156b56ac6a923624e00019a1ef07b24e08008137705c69370169570469670526b4ae84e31750c2792003831a757e0b71ef00024e59769369569635950c79279324e00044f5670914bd2762de03206a8664485fb53023a27c03559700070583a83c70470123324e6ad25058685c0468663125970982552e15ae6a95ac6ac24e0002a62ac05d08c2e12555970002210462c005d0660444ad3122e10d325000061d39003224e5222210462c005d4165ac6338af24e0008634bd4e90d00d229524e0001db0800811ef24d05c6936956964ae84e31750c7932797924f80b71ef00044f4fd44884e0b8320,
0xd34a85b15b05ac6b64f800083a2ff0c30c40d163731b6360b663331a27f03287437700024d2a82ab4ab04304409c24e2df4dd2f40dc2ff0d424e00027c5111862f40000c80ca2a82ff0c330424e31a08c24e0005ae6a97125ac6ac7146ad71561d4f025000026c2a601b04b8bd24e00004504652a2c62cb4c304409124d2df4dd0dd4f51476b65ac6338af24d00083a24d33a4f50c30e60e83682ff3ce1c924d0000c70dd30406a1db23f01b46800723e05d2ff0c32c831a08c24d0006937016957046967054ef50c7927931ef00004a06822a1db0002215861cc0000e70e836c19e00007907a59868f16368e68c1681cc1ef00900a14819e4ab2af1c509509e2a85ae7125ac71471550d3190c02065122900de16800019a19e1db05c69369569631750c7937923590814f84ae84e2790b719e00023344f5f324d1db07b0a34bd2de86644884e5fb31c5302508671db00008008124d24d00070570470123319e07b0a383a83c24e2500814ae51321938337f13a19e00004c5862ac2f40444ad,
0x42061700074547a0c10c231e0c432009c31977400069370169570469670526114850c79336379274800078b78c78d63e00041c1cc4f82ab4ab0b10bf0c00430446172792df63e5ae7125ac05d23300926671471502f27e6170000b92a82ab69624309c5b131c5b06950ce5ac6932350072e106623363e0000c80ca5972a805d5ae7122335ac00971471561761700023452806123300702f29a61700008c09c4aa4ac50f51120e59700004652a36e00900a0912cb04423305d06626a0a32f43772df0c20ce2e14f80000c30c62e137700031b31c0bf2f400014459416359559a59b5761ef2501cc24e07d52a4640472f43774f814833e4f33686d70c80fc33c09036324e0002df4a70904dd2795970431e14a90ce6414a809c2f42f40002c709c2f40d489d2e059700037733e4c04f30430e61451e10c825d33c0822ca4f50dd8dd4f80000c50ca33b6d737700024e00900a1484f64f82a82ab4ab0430445b15b05ac0b60d96b62df83c3772c66cc2418dd24e0000450462c62cb0443772df0b7,
0x444ad0d325300007b7740452c74c008b0970ca2a75100442cc61700983b18720d3816170002a84ab0970c80ca33c7740002c74c00970c50c92cc1db30261700007c07f24e6176f16f46f578d77407d7f64826966956931cc0420942df4dd82a00927928d47809c4a80ce0d333b24e0004896550080d30dd4a85b15b05ac29082a0007057047011cc0410427f50c80ca0cc48614533c0902617f67f600000700814822336b8b74ae3761c17f60002e02e70c30d333b7f50007744826966956931cc0410422a84ab5b15b05ac2df4dd2797f533b48900900a28d0ce0bc5970ba2907740000d96b60085978917f500070583a83c7047011cc0410422a82ab4ab0c85b15b05ac04377408c31a4850c331e3770490a622b28f00822d2650324890b603027e77400026100900a7747740005ae6a97125ac6ac7146ad71548378d0002a809c5b12a65b00485ac4158b722d32003263f2fb82a77400056679078f63e74841c1cc61707d0900944640477742df0c10c232009c61d3190ce4a9043364145,
0x7e0305956f159419a5866f46f522278d0300000410422af19a0000304fa5667907fe78f63e7fd7fb19a69369569650c79379236e09941d7127147151fb50d03000026036214636e00041c6171c519a36e00900a23384d0622de0bf0c131f19a00023641d08c09926a0912cc06a04a2de0b844884d0005ac6338af77400014416359a59b5761ef2504a71cc2531c519a0462fe4fa0970995b15b05ac2552ff77400a7f631f0d931d4fa0000b76b67f60007740442aa4a90d51db30033d0d87740002ad4ad0dd1db3007740002c74a861d09163780663636563380514780337c18526e4fa00007b08b2a82c719a2530007057047011cc2535667907fe78f41c63e7fd7fb61783a83c1c519a04636e00900a2330305ae6a95ac6ac6ad4fa0932630300000300444a90c33774a806e5b12365b05ac0300004ad5850b20c113e52261722b02d6b631206641e4a90ce03027e03000007b08b61d53e3648031458052628065ac4a85ae61700014416359a59b57625061783a1c50452532ff0c34a9,
0x14055e2530000c30d324e0803603d10ec2500000c40d450f51113d24e0003180c30c40d30d43d10ec36008008151113d13f3e654613713a37d24d0000c81c51ef0000ca0cc3d40b644128001a01c58c58a25f1c50003183190cc16800013213937d16300012e5f38b524377476977a76b76d77d76e77e77178077278178316824e0301635956f15946f46f578d1c56937016957046967054820300001cc04219a07d2a74ad09482a00900a1c57f608b33e4dd33b8671c50002622a961d14536436f1c11c50001c507d1635667907fe78f63e7481cc7fd7fb41c0906174640472ad05f06823600800a65516300014416359a59b5761ef2501cc52a24d09009425308b4640474ad2ad4dd4fa2e06414f82de04b22d01927c1630000ce0d333b4fa0007457f54f800061d2503644a814580626d18880537d8032530002a72c604724d00024d5667907fe78f63e7481cc41c7fd7fb6171c54f81c500014416377459a59b1ef2501cc2531c50464c32cb0444ad24d00a7f624d0002532a72c6047253,
0x15635b8ae0000b60d12e92fd03d2be58c58a8670002fe3cd3d403f1562fd36f0d50fd3d185f00031f0ce0d331b3cd07b08e1563d10fd36f84d0002506176da75b55e7f508b08c83a83c3d474831f0c831d82a00031859a0221ef7f500022201e1ef54608b3186170006377f563563325061707b25000022201e1ef54607b24d7f50002fe3d40630dc2bd3160807830000d30d44f82fe31603f0630a32d07810001896dd75d6df75f50d75f0000b77f602527e7480000c30c483a31b3d431a1ef0220970b644125a58a58c61700029b31f0c90dd3d459b00025a16808159a0000c424d0ca1ef0223d40d30b631d44109725a58a58c25000031f51024d25009724d00001e6dd75d6df75f1ef31855e00083a1ef31b31f3d40c30dd2ff03e3005460002bd2d003f58a4752e958c4fa0000ce0d30d43160803d10ec3604f80001ef31f51024d09725027c3d40c50c93d10ec36008146725318529c0082732530000b70dd2ea30003e1b02ff58c0c558a3600ec3d027c0003d455f0c913c3003811b0,
0x58a25f7230000b20c244128001a01c58c58a25f72300031b31f0b40d727a27e02002658c58a25c72000031850d7248ae0b60d92e958c58a71d25a0224430602ec0dc3ce3d21ca71d00001e71d4437200607212ec7230dc3ce71d00022201d01e8d308b08c8d68d10b60d92e931d31a58c58a25c01a0d72808d300022231b31f01e0b40d72e958c58a25c01a8f12800bb8d60003188d10b60d92e944358c58a2bf06a2ec83803d0dc2ff8d30002fe3d40400b52e930058c58a8c501a01c25f8d100084d8c908b08c0992552fe03f8ae2fd0cd31b8ce00022159363736f6358ae0cf0d10b62fd63303d03f2e958c58a25a02202423027f0098c90002fe3d403f0630b50dc2e92fd58c0bd58a41b8f68ae00031f0ce0d331b3cd07b08e3d10fa0fd36f36f00022201d01e84d08b08c0992552fe3cd03f2fd0cd0d23d10ec31c08025c15b36184d0008b584d8ae07b0918af0d10b62fd2e91af3cc58c15658a25c35c15b84d0002fe3d403f0400dc2d32fd06922500902c8df8af0008673cd85f081,
0x1af0bd3d53f000022201e18950d8d10970b60d90dd50f12c12d3833f93f01183f00008ce3170ce0d30d43cd4f878107b22231601d0803d10ec36125c15b27300031f5102533180970995b10235af5ac72008b50c12d4fa50f0630644752e90bb2ec2530002228d301d50c12d13118e8d607b1893820813e50d70de30003e29c4180230230000ce8ce31b4f807b2530002507237240c831f25000025082a2536da75b55e2730c80ca1ef7f50210973d431d7f625000031831f6076da09760855e60a72059b07b60c8fe27344160e60f27300002102259b59b0002bd36005e1ce3ce0c50c93cf1b03028fe0000b40b73d40c93d10ec36046708127300801f02446227300022201d01e54607b2532530005a06295a262b5a431750c5aa7248d75a65a83cd0b70d30dd0d98f705444301e0217f68fc0002222ed01e0574438f700051018e20056f8d70000b20c10c27248f172400072301e02102272431d0970a026e7230000b20c10c244158c8f625f58a72400072331f0b10c044128001a01c58c,
0x58a8f68f125f3d000031f51012f3180970995b10233d072008b50c12d4fa50f0630644752e90bb2ec0230005735ac5af8d30233f03d00000ce0d32fe31b3cd3d136f50c12f13118e0fd56f21641112f00008b36f36f0001ef7237240c831f1ef0003d00c80ca1ef01e0210223d40b64417f658c31d58a09725a1ef00031f51055e3180995b13d072008b5620b70dd3d54417480bd3d00003d40c50c93cf3d10ec36d0fa5620005ac5af6175620dd3cf15630003e36d0ec2ff0c53d03d00003d40c50c93cf3d10ec15636d5620000c30c40d30d431b3d407b0c93d10ec3d524d4674f827309750f13c13d3730f256255e00027325925a02427300008127301f26d27300001d01e3f908024e2730974f80005652530bd5302803f900008008124e08247828800a6d82730005655fb25300025025372431f0b10bf0c044158c58a8f68f125f2500002532733f08d371c8ae0d971d0975b108b5af5ac31d31a7480d725300031750c3f06da71c75b7830b60dd2e971d09975f4fa0647f6748147838,
0x3d407b0c93d127c0ec1ac3d525027309709924e08008b3f902129236d1571ef0000200252922500002500c80ca0cc55e3d40b63d23f058a25f59b3ce24d31d09725a01d25c07b36016224d00074824d01e1ca45224d0000c30d331d27c09725a59b00002202485155e00001d01e29127c00031f1ef3180995b127c22272007b08b8fe58a3f00b73d40c929014725025000044158c3f00003d40c50c93d125025000001d5ac5af24d3d40c50c929300a29227c0003cf5621032500000dd27c07b30003e83a2ff24d0000c324d07b31b1ef0008fc2500e30e41ef02372431f0b10bf0c044158c58a8f68f125f0230000233f031751279655e8d371c8ae0d931d09771d0230005b455e8c92225b359b55e00001d01e5ac5af41159b00009731d0cf0d02fe3cd3d403f0b57922e92fd7943e21260bd55f2175718f655e0004110cf0d18670913cc1563d33700ff4110008af09109385f4110003d03f08d371c8ae0b60dd2e93d571d5b10bd5af5ac7483f00000d30d42fe3d403f0b52e92fd58c0bd,
0x60f0c80cc6170b10bf3f058a25f41a75f22225a09709978127e02002525c08b2bd0642f38461ef0000c35b425524d78100001e02e44344606a75f00024d71d09722231a08b2bd05e06306430e24d00001d02d02e29e71d00025a5b324d24d00002202402689e61700001e24d28037c38302625f19524d00031f5100b20c10c23f058a2733180975b159b22272027e02502656f08b2bd27d0640c72f350f13d3ec21960f00001d01e4415ac5af82d5620c70bb2ed06e2bd41b02e08b25c02628359b00028044350f02620d56f5620000c30c45b431b07b27309708b50f12d13d3ec3e837b13a2730005b324d25925a02427300001e5ac4435af2bf06a20d2f33ea21924d00024d0e30e41ef0c80ca0cc55e3d40b64413f058a25f59b27351231d09725a50d1951ef0000dd74801e02e3d50bc85100828227300031f5101ef3180995b17a22730b70dd3d54413f058a3cf79e7a00bd7485ac3e53f91ef0005af82d2192ed2c406e3f90003d456208b83a2730000c30c40d35735f32431ef14231b,
0x2b0b60d931d3f009758a50d13718919525f0243e20dc29402b00063741122282a0b60cf0d12fd31d3f003d08c58a0622ec0dc25a0244534110002fe3cd3d403f0630dc7922fd5717940cd3d13e212615755f1aa1a78df82a00001d01e63302b0cf63531d84d08c0e30e44114110007f582a22285f0b60d97f60080218914522ec0607f50002fe3cd3d48ae03f0b527a2fd0d53d10bd15727e02581c00929385f0000ce0d37833cd3d115782a00001d01e5ac02b0b60d30d90dd3f027c0d745258a7f55b15af28002630003e41a06a2ec0dc2ff7f500050d56602b0b60d918929150c0d731908108e28002625c7f500001d2fe3d459c03f2fd0d529302b00a81c02b0000ce0d32fe29300900a81c78300031f51012f5a08d750c5a212f00012f3180970995b17a278322272008b50c12d18e4fa50f2870630644750bb2ec12f00001d01e5ac5af7830b70dd3f058a30003e1b03cf79e7a07f50d731b85a00807b4187830003e53f97f50002fe3d403f2fd0d529300902d82878300062b6291ef,
0xce0d382a2f305605c7f52222c430e0638280003f90b10bf0c03f058a2ec85f63782a3175128282220620642eb2c441b06c0cd2c307b50e13a3ec1971aa28302625c3f900001d01e63363586708b25c02628302c02e8288280002bf06a06c2be07b23a25c02486700084d22227e0200260642c406c25c07b2c385f00001d01e5ac84d5b15af2ee85f02628302c02e82884d00025c41a06a06c07b2370672c385f00031950d1893e250c08e19425c28302684d0000ce0d37f52220600620642c406c2c307b31c0a32d909725a02202423a82a00001d71d25f41b12f02607b4474170677f500031f5100b20c10c22e93f058a2ec4113180975b13f92220642c42183e21313ec3f900001e5ac5af82d5620ba3f92ed3ec2182c406e3f90000ce0d331b07b12f71d2220642c406c2c341100025e25f02412f00012f02b5a05a231750c5aa5a45a65a83cd0b60d90d30dd8f705445201e0217f602b0007f531751279641102b22285f0b60d93f031d58a09725a02202428f0dc4520602ec02b00001e,
0x89e02b0000d30d40df10f0cc6171630800813200df00025f25353024d16300031b51007b10f08008124e0973200cb25026d00801f86110f0002534115302730cb2f203e0402c330305e10f00014410f0ca0df3d41ae30430605f0df00031b51007b0e108008151124e09712413d3e63200cb46716326d90a3fd47810f00025312f41101b5304460e10000e70e81481b130305e44c0e12530e05300df0cc8f60df0000800813204780be3d50e100041b25341101b5304460df00001d01e63327c14463502b31d31f0970a00ca0df1c514589e01c29f02b0000e70e81b10df3d21ae3d30d13060df00010510f3700df0000d30d471d0e008008102b3200df0cb0cc0e651024e0a050750611202b00025f12f07b61731b0e00003d41c554607b0c951012f08008146751124e09712413d4f83e61633fd0df0000e70e814828829e01925f0800813200cb4783d502b0000df0e00e10231ef02b3f95a05a231750c0b20c10c23f058a82885f8672f305c41a02627e02300018984d2f33e5201867000,
0x28900a29d0190df00062b62902b0df31f5120c861731d09750d16808159a25f19502b0000df22224d3040c80ca0cc61759a28f01f16308125c07b08b2730df00031851072007b09708b27358a3f00b41ef3040002bd05e0632730c50c628f74800801f30603e23827300030345101f0dd30241803e27300024d0c80cc61716308125353025f01c27e24d00031851072007b09708b24d58a3f00b41ef24d0002bd25312f01b01c05e06453027e0c60cb22906e30224d00001d01e5ac0df0c80cc61716308156525353025f41a28001c85100775f0bc27f0df00031931e09716300008008132010f0003185100970995b15af10f31b07b08b1ef2535300df59b0cb30003e41800885a0df0000df1630df0000800811c538150f0c738212513a1413fa1ef00012d13d37a1c500056525312f01c0bb0bc5304980078c530041803e1630000b40c50c62ff03e5620c730010f0002530e001b5308f60cb83c07b30003e29d0084180df0000c30c45b463702b2220df31f31d6170970a026e008021025,
0x41b0bd06c2c307b50e13a1973ec1aa25c02628329200001d01e63363524d08008158a3f00b62fe03f0402fd0cd47828800900a22724d0005652535302732ec24d0cd2fd03f2fe0cf31d0972bf44306a24d0000d00d22fd03d03f27f0070092302730002ec0e10d931d44309706a2bf24d0002fe7f503f0bd2eb0e10000ce0d30d40df2220e127308058a3f010f0de31624d5a25a02fe04078301f45500a65f0df0005652535302730533030408280de3022730002ec2fe03f82a0bd2eb27300031b16307b2fe78301f0200634ff4fa08b08e26d24d0005a08d750c5a21630001440e11630533038fc1b10e10002fe1b13cd3d13d00fc1630000d331b58559459859d8b524307b1445887240e108008159610f0de3165a246708b5a02fe26d1b114536f0e100001d71d0df16327c29378300a5e35e53160805652920ba0df00014416308058a3163f00b55e55e32fe1b13cd3d13d40fc16300025f25301953087500a8f10de29d16300031b07b12f08010f0de3165e55e32fe78303f2fd0bd288,
0x4da08238136f0005652535302920bb0bc2fd03d03f2fe7f602127327f3010002ec0620642eb41b0bd85f8f62920000530545a01635a230150c1fb0d950d0970993030638e024d00001d01e24d0e10b40d74413f058a24f0bb0bc2fd03d03f27f2730e10000070092302730002ec84d8f68f125f24f0005a01635a250c1895a45aa50d5a60975a824d0803160da50f56a1fd24d00056525360e53061061135a24d3bb0da50f56a1fd24d0000f810a55255b11711838324d0000e108008158a3f00b747503f2fd47828800900a24f0e100056525353024d0e10bb0bc2fd03d03f0dc27f0092ff22e05d0e10002ec0e10d90dd44306006a41a0242ed03e2bf09731a07b4180e100031831b51024307b09708b50c18912d13118e50f0ba3e50bd2eb03b03d29c00841824d0006370df31731f5125a25a024d2223042535302920cd2fd03f2fe0cf31d0970622ec25a0222730df00008008158a3f00b62fe03f0632f52fd4783040005652535302920d031d09727302225a2920002ec0620642c42eb,
0x2525c08b2bd0642f384624d00001e60f0b10bf0c86173f058a44325f41a02e44606a0e10000df2220e124d31731f0b10bf0c05a25a03f92ec0648f65710df0000b20c10c27243f03f958a82824d0000e131731f0b10c05a227a5a03f972327e0250ba27d0e10000b20c27243f927e5a05a250c1fb18f3e50e10000df0e131731f0b10bf0c05a25a03f058a3f98f68f125f0df0000b20c10c20ce0d310f7f50e10000df31731f0b10bf0c05a25a03f058a24f0df0000b20c10c27243f03f958a5a05a250c8670df00002b0df0e131f3175a25a02fe56525353024d2222920da31d0970bc2fd03d03f25a02227327f02b00001e24d24d00008008158a3043f00b50b62fe03f1b12ff1ae2fd4783d40e23c92fe00056525353024d0bb0bc2fd03d03f27f27324d00024f2920bd0be2eb1af2ed1b03ba1563bc24d0000e122224d0b40d73f058a30127e5a05a250c18f1fb3e50e100024d30108008158a3f047503f0402fd36f4780db28600700822724d00031631c51110f0de08b50d134137205,
0x29b14c3b60ec3b22920000ed14c4a583d14d50227f0005ac5e863365643112012000008908a58481f3518a84ba56f58d84e0e103d03e82151d27f1421438be00e83559183017f1803eb0e100000f0180265735cc5bc2695cd5ce5d25d55d714c8b254c17f8ab27f00007707887f5f40e124d14214324f0b20b78358ba00e8bc26b2968cc2b208d2c334f0c956d1b03560e53601ce24d00000f31f33434c8bb57158d84e0510520bc59183017f8b32e83e70b34690268b624f0005cc5bc5cd5ce5d25d524d0b20b40b78358ba8bc8b400e26b5d729683b08d2b22c30c956d04005e2f824d00031f33458468b84e5d70df05214c3513b60ec14d3b20b38b046924d00000500608908a5845f681f5f38a84ba35158d0df14214359183017f8b33e70b42e78be3eb1800e10005cc5bc5cd5ce5d25d55d714c8b43b60ec14d3b24680b30df0001481b141902b00002302b0df62b62960f0e12220b10c83f061758a24d25a09731d0230000b20c10c272460f0c83f061758a25a25f09709978127e020,
0x30414c47187230100e0ba0c988b8f884c30f05727f00084124f08827f0b20b40b78358ba00e2968be0c92f95098c201583385709026b0752c305524f0002c42fc57100e58d58f5918301803eb17f8722c352688b0920ba2bd3e912d0573e346230f27f0001428b42fc57100e14d3b614c8722c30922b152688b0ba86a05746230f24f0001771785ba14214353324d00024d0e127f14214324f0b40b783556e1b157e4ec58d59183017d3e711c0e100033458d59183024f0b32fe3d217f8b33e724f0004a53010ba1803e33eb3e912d3d20003d08bb49c07507624f5f424f0004a583d18053111b52c3d00002fe17f3e78b32fe0004a583d3010c918053111b52c2fe0005cc5bc5cd5ce5d25d527f0b40b78358b400e56e03f5d74ba33183b2b206323e82205a27f0003345843515d72fe3cd0b327f3b614d8b029883127f00030414c8343010ba86a3cd0002fe0c330414c27f0c93012fe0003b23b60ec30400029c83400e30100029227f3b614d57149c07507689445a5f42fe0000b30c9,
0x5ac7a03fd2e93b80530fa2c035d1b13fd00083c8a71843e53fd00084e2ee82d5ac3f93f90000c50d52983fa00028f0b82f332089204f06223e8200533f900007907a31f27f00060484853043d00e5fb5751785fd1845ff24f07907a45f0b40b731b07b8cc4653187cf37d7cd7cb35b1ae8262be05e0632f824f0006006555105768371f724f00081e84107258b4f924d6045f65f21200e10870888278a824f0df27f0b40b783500e8be2f93f923e0532b209609b3300df00003f05d2b24b909b3f900058f5918303d20003e63e73e813d3cd0000882fc66458d84e58f8be00e59183027f1803eb17f3e35260ba12d3e927f00030117f3e78b33010008343010ba1803e33eb3e912d30100008827f0b30c38a33d217f3eb0261805be27f00027f17f3e78b327f00047187230100e0ba0c988b8f830f84c05727f0001428b42fc84e27f3f914c3cd3b60df03d14d8b83148310df00083400e86a0ba5263f900008727f0b30c38a352d14d3d214c3b627f00029b45c8720ba56b09230f84c0543d2,
0x45a0000b80bb86319b5761253ea45a00004f0501f75760c12f344600007907a4434ba04f0504460d70de85a00e31b07b8cc3180d30d42f203e0402c32be2f805e4430002f30c10d482d5ac50928f0db28d0c944600084e3fd8230528920b80bc0d482d28d2975ac28f0c944300004f0502f30b80bc0d482d5ac28d29728f0c93fd0003fd17665544657588641144307c07f52800e2612692c109126a0a311e52b2ea05305d05e23e17600031c3302f40d957686f11e1813ea11e00060e84e61041161244307c07f52800e2612698472c109126a0a344652b2ee05305d05e23e44600050e2f417d4f141426361319015d53b4460002c45128920bf1f957644300007907a5124435758864bb4118920da86f01518117645d1843ea17600084e4112c40528920dc86301517649c07b2c105e2092ee52b50e44300000e18051f1ab51355617636110217487135a17600004f0502f34df05806986f01523f41100057327f65531f07c07f52800e26131b84752b3fa3187a209c3f95752ea3b979e5ed,
0x5182603d2f923e05524f00056d1b01e957d1e90005106d808224e17600024f11e1781e757584e1763fd45d65546711e0004435766550b83fd8922c407c52800e31b0ce8472c12ee05305d23e3fd00004f0502f345a00017641145a5766550b88922c407c07f52800e2612692c184709126a0a331c52b3fa2ee46803d05323e17600007907a8230510528920da86f01531d4df3f92bf06305423f45a00008c09709826c3f900027f65531f07c07f52800e26131b84752b3fa31809c3f917600017645a45d6554675758864114692c407c07f52800e2612692c109126a0a311e0ce2ea05305d23e11e00005105286289206386f0154df05423f46900084e4674118922c407c07f52800e2612698472c109126a0a331c0ce2ee05305d23e4670000b80bc0dc2962970dd46700045d88641182305105286289286f0150634df05423f45d00084e4118238920b80bc0dc2962970dd45d00044365551045a4ba1f74460c257645a00084e44656f45a8922c407c52800e31b0ce8472c12ee05305d23e,
0x2ea3b93195b15af5ac89132008331e0c82e93b81c20df0000d30d432008308431e0c426801529944300051011717f56f5760c244643d00013c88643d07c07f52817d26126937f09111726a5760bf3200a313c0005121181805715760bf89243d00055059224f00031f07c52800e31b13c52b5ed5ac8a783129813c00007907a08008124f17688610f0d42ea8915ac3195b15af17600043d10f0c20d785a00e31b83b3180d328e2961761760000c10d45ed5ac5090dd28f28e0c943d00027f88610f0bf0da0dc86f01531d3f931924f0d228d0c324f00017717855017800051251313a3e650e07b18149c55018024f00060484843d00e24f6558b713c0b20b45761e731b07b8cc5103180d412412526237d3e81901e900031f07c07f26126931b52b31809109c08c13c1e71e944356e0d831e83c0d629813c0001b11ea5434430005fc5fe3fd00051013c38238413d13c00012519837e13c39f13c00007907a08027f0b20b40b78ba31b07b2968cc3180c90d410f84e1761e908227201557004f,
0x3af10a3721760000ed0ee14c83d87f8c615127524f0004ed8b11e900084e17617811e0ed0ee14c83d87f4a508a2751513761760003b630411e0b30b852b3af10a29a1513b711e00000e14d84e3b614c5260ba86a3b40f214e8633b71518441780008b13b63040b30ec14d35e52b3af79e8cc29a79f4903e58b21760006f16f46f60e10b40b78358ba00e2960c92905090c43cd17d1781421433d258d1760870888c20155338a82e38c38978fa8cc2b28652b10530e10008b45bc3d258d5c11760870885c38c28c01503580f51518975071780003314ba04f8cc2b22e405305d05e23e17600013c8c858d0e11423d217608908a81f2e78a80e10001761780b328f52b1760002fe3011780008bb3d00b32fe3011760000035cc84e5bc5cd0e15ce5d25d55d711e14c8b156f85400e8830ba74786314d14e3b40e10000870888278a82e713c0003b63040b314d28f52b11e00081b81d03a5290df5f15f36078b51421431ad60860960c4af11e58a1e958c17858e59124f1766558b713c43d886443,
0xd10d24ec0783c71498df18338f12338e17800000e14d5735753b60ed0ee14c3ca52646286a3ae7927930ff1020d84ec0a107737409238812138712100084e1e917811e0ed0ee14c2a40bc2fe30129b0ba29a15129f14e3b511e0000cd0d134d07824f0ba2fe0c94791513df2fe0002998840ec1503b32fe00029c4a21491503b324f0001e924f2fe30128f29a0b843d14c29b0ba8f829f01557026c09b5ec0620648d24681e90003af3b654c79e10a79f3e554d18413113d1a929b0ba8f854b0fb53a43d0000b32922983040bc14c29b0ba8840ec3b33b111030100052b3040ed14c2a40bc0d134d07709b0a15ec71271471671871935b09284c8db0540622b72fe00024f2fe49c07509226b24f0000b329229848d3040920bc0ed14c29b0ba3600ec3b33b11102fe00052b30414c2a40bc0d134d0770a126b83301509249c2998c20c924f00000e14d3b60ee14c5260ba86a3b40ff4628f884c35a35909b5ec0542e52e68461e90001763348f21e908924f3b63040ec0ef14d52b32f09609b,
0x2fe0000cd0d10d23f40c424f3c90cb8c201529f24f0002991503ad54d0ff10279218379337451b3f40000c94621498c21503b33c900034d2fe07824f0c92a23df15124f0002991503ad3b33b70fd2fe0003b65ba8963040b30ec0ef52b4433af79e10a79f1e929a1513e551c3793f413f40509b52013a1e900000e14d3b654e0ed14c5261782fe0cb3ae0ff10237484c1c72e78462bb2e00641780000900923743740002fe29a1511ab54f2fe0000b32923ae1023b054f13a0fa54a2fe0001780cb3ae8840cf0d07927932991aa3e21780005ba1780c40c954e3b414e2a01514761ab1780003ae8840cf0d01022993b71501780005758c05c012117843d4433040ed0ee14c2a429b0cb2fe3ca4eb0920ec3c94e80d80ff3b11210000c60d62984430001e90ed0ee14c29b2a42fe29a1843c53e579e79f43d0000b30c90db2fe3010d84ec3c33c709b4e90fa2fe0008840ec3b13b311030100032d4ee0920ec3b34ea83b10a35b2fe0003af3040b379e29a79f1843e51e900052b3040ee14c2a4,
0x3ec18417600011b11c17f83d87f2753963ab1841210005bc5bf3d258d5c18f25c38c012108717610d1e92e724f2e30b319f6b06da52b6b26de0642bb06e50b2ba07648e10d00005e2350658d224f0003b610d3b20b352b4433af10a35815129a10d00000e1761782e71e917600038c05c1e32b13580900f23551e90008462bb0642358d206b1780003b61764bb10d3b284685e0b31782bb06437717600032d33309217800010410d3580f21503533553f910d0003344ba08912117832f0963310b344329a1513580f21503f935512100052b3318cc5ec71275671475771675871875971975a53517800000e1761218978901782bb1e23580f535712100005c4722332348605ec0611780001515391211ab54e1210003b61210f40f515189735715035607727817600035810a1503538791210001425bc17608708811e1211781e90ed0ee14c2a424f29b2fe44330138c05c2332340664b88cc2b206111e0002e02e32e705e3010002fe29a1513df0d829f14e3b52fe0000b30c90db3012fe0d8,
0x611210004b82fe2e738c0560662333330001781210b32fc4bb87938c0152fb8588d20661210001782fc4bb09638c4b805c2330661210003344ba4ed0893331213eb8b311d1803e752b32f09609b3e41373a911d0001e90963310b333352b4438cb29a1845391e32bb06c2fb06433300000e8791835381123ca17533300034f79e79f38a1231848973891e900058d84e3d21760870881e93330b352b39528f0b829a3960ba29b17f3eb8b311d3e479f79e34f8cc09b1373ec18439417600029f8f801534e84c26c09b34f5ec1c239600049c07509226b3950002fe2e738c05c2332340690662e50bb06123506c2e433300024f2e338c06e23605c0632342fe00000e1803eb11c17f5260ba3e912d13d3e30c98f834e84c3a50770a11e909b34f5ec1c21e90003493913a40bc4741e900017608a1e93eb8b31803e74650b352b49c0750763e434c0bc1373a71413ec17600017f4a556f3d000e18087152684c0c92005271e90001213eb8b31803e70b352b3e479f79e13734f28f29a0b88cc395,
0x11e0bd4ba0881768cc1781505381833583862022be07656d05715123e25111e0005331e917800033034507817600011e08834d0770780a156d05723e20849a1983ea20b38d11e0002c408a34d07809b56d0572bf05d23e11e0002e747a04204488c2e319f0b323c6b06da52b4430646b26de05405928f29a10d11e8f217685c1780873952dd07809b43948e09212115135815010d00032f33409b09c2dd1780004ba08739565432e07683f43912115135815017600034e34f1c21210000b883285c11e48e49c65411e00007507683f56d0ba26b08929f01557011e0001421b750b54e1f02063e518438610d0005864f952958b6041200e110d0b20b40b78358ba00e11d2964560c95092904550c40683cd17d8503d258d4520158c20873318cc5ec0612330530e10001428b411d00011e10d1431768f257511d0871211780b352b44339529a1843965823e579f79e34f3c609b10234e09217429b49b0d810d0002fe3332e78cc2b238c05c23323406117800000e1781212b22e738c05c233234,
0xdc86f0152e546804389f05405f06023f32e00058c84e58b5871e91782fe04420b52b3fa2c128f0b887832b4652fe0002c48780bb0bc0dc5f50152e546846c04389f06b05405f23f2fe00004204404788c23c0592360640542e40da2e220b0000870898ad04488c2c18cc4652bf06405432652b2e40da2e21e900000e85e1e98c15bc89c14d54e18051459212058785c58b58e5904ee08a20b0cc2df69b6d132169f6d518b12000051a5721ab20b0004bb8ad12017889b32287901518386f51912000012089b3228790151aa51986f12000058c84e58b5878ad1782c48780bb8630152e583905405f06023f1e900008851e1780002c408a87851a86f0151411ab87989738e1373891200002e742f47a04456f85e00e0870882e319f52b3fa4430643953268cc09b2d611e00060412085600e10d0b20b40b78ba11d2e33f50442960c92975092900c43cd17d3d211e58785c58b58d1783300788fa10d0008cc17608908a8c201517889915015135817800043307508d26b1760008ad8c2015245,
0xd723c8d23335221e932b0882c11e900085a85e32e85c5226992e804b2e60c80d923b01529938d0008ad32e32e00012000e38638d58758b58c8c142e0870885bc89c32b0d70de3f582424a04c46d57001504a2453860008ad32e0c20d70de3f532a0760782900d38c201556e2453468cc2be05f38d0000c10d45090dd28f28e0c938c00004204404788c2e319f0640ce0d723c05933333085c2e80c15090dd4563860002c03300782d53300008cc32608a4653330000870892c18cc32646533000085a85e33042e08708832b0c10d45091200dd28f28e0c512000058c58b5878ad32e0b80bc0d450928d28f0c933000032b8780882c432e0000c15090dd29312000011e12011e0005ac5e86336565ae4315b05ea6366583db2fe0001202fe8c132e33004204720b52b3fa44323c28f0bf8d252212000057133008908a0c80ca2e504a04b87629f01543907808f26c33000032e04420b52b4433221e98cc2c117832e0004bb8ad3300cc87817832e32e0002df32169b6d169f6d518b3300000da,
0xae0b04390152d58cc32252b29f30e0d03960002fc4ba0440472f952b3fa32239565439500000e14d85e2428aa3868784ee58132e18058751458b58e5905922420000bf5c211e3860002fc42e8f208758785c58b58e38639632211e60185b09009208b87b0151e92fe0480d631486524204356b87a14c3cb3e01ba2420003960d00d23143a709009232707788052614c3cb3e01ba39600032185b0cb6012973a700008b08d09032707726d2dd0611b52d21b435f3761513a500038d39652682b39600014c3cb1505801a81aa4063960002918c70c43940005708df04c31438d00032b57210d32211e60185b09009208b87b0152fe0482420434d50ad87a14c3143cb3e01ba38600042b04a2422d507814c2d63cb1501511b537924200085804323523a23c05f2fe0005691b34ea5795901ec5145921e900028f2900ae11e0000d00d23280900a185b60126c01529510d0006f70e187710d2fe11e38c38620b38d00e8781e932e5226998228d20e10000c00de89b29020b00004204404720b0ce,
0x2e14d87b35f3228794ee58118059051459238d00038d0d00d210d31404c3a708b08d0903270772d21b42dd1b535f37615135f00085e00e39539685c3860002423a58aa3868783305712420000420440471b788c23c0598d206b33058758b58e3d08780bf4560b04553300004ee5811f05905145923d000052b5c230d30e0b03c90003c933333033000052b5c22f80b030d3c900042e8f239508758785c58b58e39647157114c3ab29832211e6018cc85b09209b2dd1b52753a50eb0ec3cb1513763a500035d37215026c2783f901301709215111e0aa3761b48804680ad46c0612d804a45b3a500052b3c91e98cc2980155700d00d210d3143a73a529800039460185b08d3d03d22982a10c42980000ad0af29f4680430c43320784594600610594283d200023e2472fc3140ad0af04a0543320784283d00001493c83a90d00d210d46c2a13a709014e3a54fb3c90005703a93a900004804c3140ad8d24683ab0001505801831a840451417d3a900004204404788c23c0598d206b2dd07856d,
0x2d714e00089187832e58785c58b58e24217832b84f19411e60185b08e87187b14c1505801aa1a840611e00008781b84f19432209a2dc1ba37814c88b04a88a2420000ce0d385e87787501502e1501e988132e08e5720181513e11b52fe31504819400042e12002e08708832b0c10d43228c73f93280c72970ad0af2961200002425ac5e86336565ae63665843110d8aa1942a157108908a87886f5c201532287c3f910d00000e02e14d5cc5cd5ce29858758b58e5d15d52a15d81784273228794ee5811805145da5db2a10000894ee5811805905145922a10008ad83917829800085e33000e19400042e8f20873862fc58785c58b58e38d47157114c3ab10d3228cc09b2dd1b51940ec1493cb15187b37915010d00035d37215115026c3f90923761b44680ae30b04a2d819400000f52b29810d3951e98cc35f01515039460185b0921945800d00d22a110d0001831941a85143923f61191940003c83cb0ec3950001493c81513a90d00d210d2a13a709009214e3741b44fb8cc2d210d00000e,
0x10d00081e84107224d0e15f21945f64f98770aa5f88c15fa5bc89c5fd5ff60185b10d14e0c111e87815032b08808e09332a17632e58758b58e1e932208c8330155704fe07789a0e100008742e15008e0931768ad43c58785c14c58b58e1e932209a86d4372422d42970ec84f3781ba15000035e3711bb29700004305d30a2420000ce8891e914959057917d5145921e900004204788c8e623c1760002422c443c14c58785c57258b58e1503220983288338760150d92991500000ce0d32978751e91760434601b52981511503e11500003c784f0ec2980001492971515821981a94042970003c784f0ef29700004204404708788c23c0598d206b3c93223330983280d956e0788e62420001782970ae0b02961940000ad0af2961780000c20de2970ad0af29614e0000c20de45512000000e14d85a85e12011e02e5ac5e86336565ae63665829843114e17887b4273223f908b09532185b6010c80ca2960af32711e00008708942732284f09809a2dc1ba37814c37583d14e1b988108b42d043
]
private def chunks_g0_4 : List Nat := [
0x4ae51321b1760006045305fb5fd1506554ab5105ff4ed6005661f71be57615000007968f78e7e845f0b20b74ab4ed51068e63e68c7e77e54561e021655f1500005f65745f85fa10d58952987714e1e98b729815017638c4ac4e60c25661eb5761bf14e0001761940c089b0dc28f1760002e704485e00e2e34431940004ac4e61760c01941eb1bf5761760002e747a04206488c23c23605917600032038c15051e1760422e715000008308426026a26869601569509169326288c09c6ad6ac08b6a94ad38c29731e31a0d729800024d2e00c80d92992970000c40cf29924d00008008168f68e68c1e938c10f1940c20d70de3f52902357157127141e90001761942e704485e00e2e34431e90000c00cc89b3b83b944f4501c21940003204ae15051e2e706e2366a97126ac7146ad7153191760004ab0bf0dc86f87c01528f7153f92a871471215000084e3fd11e8b76004ae4e75135661c11fa57614e00008168f78e7e810f0b80bc4ae4e751368e63e68c7e77e54541dd21355d11e0004e05fb,
0x6f16f46f552b4890d931a24f0002a124f1e92ab6a907b6ac2626ad24f0000420524ae8920b80bb0bc8636d001578d2a828d3f937731a2a100087758633033338c1e02047470d720b31b07b2629031e00003332a12ea3b96a961d6ac6ad20400084e7475661eb7907fe78f63e7fd7fb2041e06ad6ac6a923506c4ac09c1e00003303756f16f435f6f58865104ed1f71be5763300001eb2983750006f14114ed5106f41be1f76f557635f00084e3303300004ad77407c07f52800e2612696966956930912df26323e83a09c46806c0652ac3330003301eb29833000004f05089286301583205806923f33000007907a68f78e7e868e63e68c7e77e52042af1e92986a97126ac7146ad71523469370169570469670550d50c1fb2fe0001eb0692984ad38c2ad2a120461d1e03b920400084e2a11e01e00000983f90154ac06c23a2040004a850d61d06135c3bd1e02042331021fb40e1e00000ce71571471223506c8d22e40652a10000631e929800023423c05a1eb00023523606d0592341e9000,
0x1805f85fa14e41c41d85308b2650e10000725fb4f98390438680772205141820a118138b14e00043e43f18b41c07285004384c14300006506b21c2200150e10000010020030050063510df0e15f15f38b514214376977476b14e1501831e06558b74ab60424f2042af07c07f52800e2616967966956932ab23e0664ae0cc3b87927937950df0002041e96a97126ac7146ad7153b961d2040000420524ae58688620400007907a08068f4ab68e2af68c1e97127147150644ac0bf0dc28f1e00005738771831421435866555298b758a1e037556633338c0b258c20418300004f0502b00830842ae05806926801523f1e000007907a08068f68e68c3754ad38c10f4ac51120b5102181830001502fe6551e04ab24f57535f2a82a13792af07f26109c5111832975971500001e90423305868863790006a97126ac7146ad71561d4e935f0000428923300000bf0da86f01518178d2a850f3f92a10004ab84e24f2af07c07f52800e2612692ab6966956930912636ad6ac6a923e08c0650662352e1,
0x8b0150005840df59359c5ab66468b6926a876878a79179d7db7e47e97f059e62769c6b16d26db5bc69f6b26d56de88d0e101001121d21e01606f07007141c41d08b08c01426700d26401400001401521c23606c06d2ce01400014304404504623500d14e1510725f25f689c14b1b61b740e17e40140214a40f5f81404105fa13f01701401821f22021914f01615008708838f01600035c36165415000084621f01715001700041c41d41e08b1510000725fb51418440315115008708838f15000083d87f84f08a8f415000043e43f4400c314e0002340e101401821f14e06f81e00f41c41d21e06908c41f0e100014304604721d21e00e00f14e14e00004623504321e86422089c1b50161b440e14c1ee40f40213f14e41c41d41e08b14e00007214e14e00004b04d21c23301601600089f8ad38886514e00052914314300023606806d21d00e0e100f21e04652914306f07141c41d08b2660e10005894f95ec5f650b5f214300023581e0e12331430160175f221c21f04e5f606c89c14d401,
0x6ce01601806714e5f25f689c14a77340f77519d5f87765fa5fb2537775147787791f64031e340213f38e07635b38f8ef08825f01800023606d21d1402b20e104e1430008ef50b5f25f689c14a14d7735f87755fa5fb51478478235a08b25c36009214000041c41d56618b08b0a726607707889c14a40f26519d39e3a31380df00001101607221d6ce01814003106714e5f25f622006a21c0342335f804d2535fa0160000e150b5f25f689c7737755f85fa5fb25301803421c06a5140df01800023684614014000066a01566c66e0150000e150b5f25f689c7737755f85fa5fb25304a5140df14000025a2b60880e100001803421c1f538808b08c25c2b80880df0008668cc25c2bb08801800041c41d08b08c26403126507607801601600006f07007141c41d08b08c01623581e01001121d21e26706c03123606d06e21f2cb06523302f26507409325e09c2dd01700000d00f21e26426641e01121d03123606d2ce06506c21c23303401600000d00f21e04622a01121d044151072415416417,
0xdf00021d06d14350b5f25f66850df0df0002592b50761430008ef50b25e0750768ec0df00021e6ce06c0310310002361e904a04e21d00e0df89c77314d01101100066a66c1400006c177501114c6c47766c57775147781f47794101d80e108a8ef2b601100035a3603610920e10005f68355f243f2df2e50c40df00021e01106c01100041525318b5f25f65fa5f803400082f0e150b5f25f689c14d7737755f85fa5fb5147847824ee85a38c2f301100001001121d21e04506c6ce2b418b5f20315f689c06706e14b40e17e2ba0760785f825908b5fa5fb2535142d62164021e34031f60100002bb82f08825f03100041c41d56660018b08b08c5f20a70aa89c5f85fa0160730748ec01801800001114b21d40e0180312681a33a31a001800023626526a06e02f21f0180005fd5ff01600000d00f01521e0162340df07214301821d14041625a03621f04d04e2330342b507886801500000200f79114014000023477b01803606d77d21f77f78014025a2b22b507804d2330348680180005ba,
0x420780000787927930df1f11f33990780003853911800df0003621ba34e35a14d07800008b08c26503626403325e09225c07700023423541c41d08b08c0340682cf0652ca0750002c92cd06503400007507725d0310001493663670f110e36809b25e09235e14c25f01800007607825d0170006e16e26e35496e46e50150000a70aa5f20165f85fa01100059359c5ab66468b6926a876878a79179d7db7e47e97f059e5ad5e962766667a69c6b16b86d26db76a77b5bc66867c6ba5b05ea69f6b26d56de76d77d88d6bb76f77f6bc77178001701523501807203466e67e1406be6810102346840110df00e21d06d1435eb5f25f689c77377568514951478478203104d23302f14a1f640314c1e514b0e121c0338a04b407607825d0100001f54001da0e108908a38f0e10003c63c83cb0ce14b00021e6ce06c2b42ba85314a00021f03102f14c8668cc82f25825e35e0920310005ba77b0df03621f77d04d04e77f1437808ef50b5f25f668589c77314d77551478478235a85308b25b0772b9,
0x493772de17803683117e2842552e10d73492860b33290d81780000b80bb33d17e00014e28e2552e10d76cd2851780000430652b72b91db15100022c04804924007700e02f26026a08b08c14a14f09b25e0924810181508d80de6992e10d40770006048bc15000025d47f0920181438d80dd28528b0c914f0004dd1432851430001490180e91b835e0180006044dd1431430006cd6990b80bc48714a00028b3310c51430008ef0772580781b878b78c0e17927930df3991f32b30422d007700034e35a14d0e100008b08c07726503614a1437ee8eb0e17927937957977992de14e48428e2552e16cd4810d70770000b80c148114e00014a48448752b2e10d614a00014a2e16990b852b47d14a0000b90c248114a0005ba0e10e10001406000110110007ec0e17ea0e10001434841407ef28e2552e16cd4810d71430006000117ef2de0b80c14811430000e14841405483770e10005f217833f5f60ac8ec1400006000115483770e147d2550b829e0e10002e13770b947d0e10002580782b32d0,
0x2e22d51db19d00008d09214304a14f07819d1825751f11f43a339e19618200052b89b33119d0002e66990d00780006f10772572605676f40c30c48eb18118403642a09f0786f96f86f62930d12550a11436b50cb33f0770000c424c25868b09f0012a92b60410421836cd14f04a2e80d21430a18643271840002880d328b2e70ca18300047d4846cd0b869918100008d09241625a1431db14f47d0770c30cd0ce2de0d02df06d23f03317886f86a8841478eb56c3560e35751f41f352f17f53707700016f1c03653671041780006cd83214f0002b52d304114300047d0c30ce28507700007717800e18104804901825709b25801800008b08c15114325e09201814f6cd2e80bc17e0180004811504e057489c1775bc0e30e435614f00009b09c25d2d514f04a0920181821436cd8321430004e01431430001b81bb76618200026a14a14f14f00022b41556505105208c6cd2e80bc17e1810008ef17841525807878b78c1b80e17927930df3991f32b30422d017800008b08c265151417569048,
0x3319b23f3a006d2112d724c0001421463503543560fe2200005ba29287e17f1a83e854d16d20853621f0005ba5bc89c14c30421e00026426533a3440a40c27388eb5ba73973a87e19b39d3a13a013821d00022a22c1511f51ee6cd17e2e47470c337788f0c86048a321c1c116e36236c1011f500020b1421463bd3bf3500fb21c0003b03b53b710620b00016e1c11df36c2040000bc17e17e0000518ea2d01f500044a1a01ee00026426514014000008b08c26526609b2641400480491b66cd6990bc17e1b60001a32552862e11b60362401515690b30d53273290d81b60001b60c60d72851b60004840c00c22852872e00330cb87723f3440940692b81b60002842883771a300022c1515691401a00500526cd22b22d0330368318a317e2df8352973271400004484490c31a00003774486cd2e10cd0ce2df05117e2de1400001400a70aa8ec07700001703107501101825941656826304804907700e1822575672600c30c425802f24042a09f19d1431db8500430652b30180000a10a4151,
0xd20d434935a00008b08c24f6cd17e2e869905122b24f00033324f24f00004905222b35100037724f24f0002842854480488ba0d30dd2de2863290db33300024f2862e14490480ca2fe0920942672872e00410332b823f06924f0000c433973873921e09209426726909b25528a0c90ca24f0b20c232824f00028c3495710330420510d223f2e406d56d2b924f76976b3cd1474fc2095811d124f0005ba73a3cd20924f3eb24f00021e2fe6990bf0c128b3440c921e0000cb0cc3442fe00022a22b22c15106d4cb0692d421e0001b626026156709709b2205ba1f504804937721e6cd17e6991b60002885bc1f52552862e10c90ca2892e00412b32b421e21f0db2e420883589c14c4b454c3af79e79f17f5181f43ee21e00087e29217f2a11d054a20838738b12d2080003503543560fe2a100014c30429200026719b3a03a113f2083e824f00033f34b0a40c26f67382676f873987e6f973a19b53f1671693af3b250410321f00056d85a87e1db21e1f724c0a434b0db29d2e421f21e000267,
0x1db21e0002880d325509f2b60410422e719d00033921e0a43792e61db2b50410428bd04819d24002f1831830000c00c228c37902f24019d04805122b37900026456903315122c42504837900008d0926f16f41431db21f0833758b53796cd38600e38538b0500524292df0ce0d44845696f66f86f98753a84761df1d236721f0002e65958320515948ca2df8ba38b00035183207805122b3860000c42e605235100e0362e50d30d483547932a38500024f2843330cf0d32df17835f3790001421473523563571083750003ae3b40fb0fe0ff37035f0000c30c42fe2e605235100e2e50d328824f00014321f6cd17e69922a14000e06d22b21f00014321e28444833300e0480cf0d10d32642df06d32760417823f0338848eb49f21f0000c30c468b0016f17332fe31a3396f473621e00e1406b51431b621e0001b600e35124f26026156709709b02f3772404260420511512205ba2b42e417e35a2e12860db21f1b60000cb0cc2872e333f0c234b7380a473973a87e21f56d1db24c21f0000c4,
0x6f67386f873917e6f973a69974722c05505922d88f60489c3243302c40a42670332992552e129720b1c88e85771fe8a68db06b2b91b454014000070f74e7107517117520df0e18fb1b65656cd17e4743873a41801b60001b81f15761b600008b08c6a118b1426a319d6cd17e69974722c05541700e83f25d09b25e19d00028418328500e26547d8ef1473562550e32864e00b319d0000b70dd4e00e44e518300023556605505905a2362cf06b2ca08b09625803688f6040bf2e48a61400000740170750000180730740750776f17336f47361b626256826321f2615672600c30c41836cd19d00e1400830a11431db38501800026117e69974722c1401f515109b56809f0c42e36043281400003861db2b51430a18bd69917e19d00018300e0362880d10d319d0830a11431db2e50420512b418300032760419d04922c44a15119d00024019d56915119d0003511830a11431db2e22e60cb0cc34b0d128802f2400430652b318300018321e0ca60428a3270d118300019d02f2403f51512b5850,
0x5a25223606b88f6040bf0c089c2e45222e822d8a602f0362391821843233240cd0d548d19d0a48e120b0d90ba4b48e31820002670332990d90dd2ed20b1b41c854857b1fe19d0000c30c870f8a371071120b16e36236d0ea1840004490c32552841820006a118b1426a318126226341d5680928eb14305905b22c14a2842400d303628518100008b08c1401816cd17e69974722c05505922d2d409209426909b2670332992972552e060432818100028418128500e26526609b25503628644904924005505a5692e00d90d58e21810000b70d30dd4490498d82e10c22901810002350550592ca14000003101114025926341641d5686f17336f47360480491812572608eb1826cd69914f0571430a117e01100047b0c30c470f74e7107518fb18418200e0362401a30590d11430a133d18200025818218200033948402f0a124014305918400009f18402f42a18200004808d09218b8eb14305924003618252b1811810001406f173319d2572606f473609709b2582205ba5bc1b647b4826cd,
0x2cd01800001869b6d170d74969f6d570e74c01107307718126126018226226341d5686f17336f47368eb5ba5bc18448219d6cd0b81a301100069974722c0598d40a42b50423246048ba2e71a30002840cf0d10d328532360488486a16f5bf5371a43e33e912c19d0000c30c470f74e7107518fb1840a114305705905b24002f2e60cb29333f0d118400033933d1840d109f29329602f0ca42a0500562e318400009709b2205ba5bc1826f17336f47361844826f67386f87396f973a19d6cd17e69974722c05505988f60489c3243301a306b2e88db8a68e84762013991a21820002b92d92db0a41b43695401fe1c45481a30002842552864490480492e10c00c23402872e00410580d50db2b72e420819d00070f74e7107517528fb1846cd17e69974722c05588f0ca28f29625518400057368b1842864497010480490c50c90ca70433f2872e070604105805a7090db70a24002f2b72e420883589c14c3b21d036d0ec1840000c30c425535a28a0ca2883cd17d196387184000235566055059,
0x330b635f8eb49f21f00021e1f56cd1f122a05f06106322b03629a2a25324d10d11f50002861f51f50000c50c90ca34421e0000020c30c476024f05f7632fe22a3396f67386f87396990d20d40bf3440c98f08eb28b56c00e05d5691f500008b08c6b36e050b1426b41b605305474974c74e2c91f56cd17e1f174721e09b1a323005922e00e33d2d409209421f1473790b38bf8d81b600034849c0ba8ba4e53790004cb4cc0ba33d00056d84102f0ba8bf29a2e20b321f00026626900e0922d405905b14f05123121e00041783f00e25d09b25e2080002842861b828500e2652665690b30d58d80d88e21f50000b70dd4e58d80e456d3b81c61b80000730310310000770181b86e10481f12861b618400e2642662de09b1a323f0dc2870331b60006cd17e6991f100022a0631a309b22b00e2661b80002860c50c90ca28734409226726909b1a322a03304823f1b600005f0610632d91a300033317e2de04805122b1840002861810920c525e47d00e1820002860c50ca33118100023405f061,
0x7227642995bc89c38b8ca08325a14c5441a83e23ec13138d0002e62154761df3653700e938b00021539c3a612521500025a14c35c3700f10f53b50f500028421f47c4830833862852df3750630642342de0bf3430d817835f21f0000b70dd3253860000cf0d10d32852df06323417835f1421478eb4573523561cb21f00021e1f56cd21f48324f0b829a03637935169922a05f2e61f500023405f06322b2e65583790000c70c834324f0000c30c421f24f00e0362a20d348456905e0b869922a05f2e521f00035138605f0601db2e80b823f29403325a0832ba2d504105d2db24f00023405f0632e65582e50d322b2a203621f00028628a0c30c40d328b00e56905d05e2e51db2b92db8771f50000186f17336f47361f518400e03626421f6cd17e1f122a05f0610632de04f2df1502b724f3250ba0dd3272998310335692e64368e48da1b35791840000d376087503328e7634366f67386f87398eb8f024f00028444804821f2de4830bf0c12df60d03328721f0000cf0d10d32df32760d178,
0x3796040ca3270d128a38f0000cb0cc3790d48b432a38d00029228928c00e3790005355bf21f00006488c2b421500075253d7547551ff00009750b2201b60007501b626226308d09218405369369b6d169569f6d569769818b14276976b1478eb35635279e79f1c20e71031081cb42156c36778b78c37139c1be2d41ff1f56cd0bc3bb6043d70d12e38311a53e51840002841b82853e31a41f50001841f521f6cd38d4830b82de0600620642df1503250ba2e63796f16f46f66f804f2db38e14276976b4e279e79f2153e51840006f920b1df36736c10c38e0002332cf37900e8eb41e20b1df1d23673710f737900071f76072176338d6f17336f473638e38f0ba0cf28e4580632df8ba6f67386f87398d81428f038d0000022e65675ae0525ac2df0ce0d30d42628ba28e2de2e208d6f67386f87398f01421473521c91cd3671c13c238f00005f0601db22a2de4580b80bb0bc0d314a2df8eb0427222b92ba08335f1c00f54f41ba34f38e00023444f05f0610630b82332cf2df0d38ba8eb5ba,
0x6f47368fb38d0002cd39602f0622e48a319d00041c5670ec4830b869974722a06322b00e03629a0c93258640ec0000c471f76019d72176372276421f0f50ec22a05f0612b304138b2db0ec0000485495676991f10830b80bc0c30d42b41b233f3650c92941673b13b40ec0ec00005f0632e53850000a10a43851f105f22a19d00038d05305470d74970e74c39428419d28638628510a39d2e20b30d532310a0000d80d934339d0000a439d14d16f35235710a10a0003ae54e1801c279254979313738839d0002392cd06139600070f74e8505bc2864837107510c50c90ca7117523250b23795bf53439400041c56738d3942860c90ca34338d0000c30c471f76072176372276421f3913920d30d428a0c90ca2888b482425a08332a3940003790ca28b14d54e1801a438939200038f3790d30d42881493b13b23b31103910000ca60428a3270d138f0000a10a421538d2864830c90ca3250b22e704104f2b438d0000c30c471f76072176372276421f38d38f0d30d428800e22b69938d0002df,
0xc60cb0cc2fe09433a4fc0c210310c3c637416928900e28c16700026584102710a0000116b06da71c75b6b26de71e75e1842602611b62622638eb5ba5bc10a6cd0ec70d74905305470e74c19d4820b839416739678b78c3a079e79f1c25773e539c1300ec0003b05490f71fb3705481013a00003961c23623ad1083960003653b05491fb1015483960000a10a439448c2a116d3ad3b735710139400071f76072176372276421f3941676f17336f47366f67386f87398f01670001673960ce0d38ba2992e432406208325223a25a0331670000533960ba24d3a00cd8db0622cf25223a03325a0833246043040e92e33651c63ad1e239600032334b6043a00002e52e635f0f505b0640831b72ba3960002cd41f0610622e42e81eb0cd32360456f14c34b0ba3701675051dd3b51670000a10a43246048ba3947472e70642e80523940002cd39602f06106223c2e41eb0590b32e72ba5328841b739400070f74e8504837107510b838d19d0a124f2e22e605b8a302f2cf06123919d0006f1733,
0xc484103110a02708d08e2883910d33790ca0cc60447e4860830bf32b16700008b08c6395dd14263876910a76b1478eb26802a3560e30e516774974c74e0fb6cd2e105605b05c2e06048d88bf0942d40fb0002841b80fb2852e000e05805c8772662e109b2b809434c0d687e2001f55373e31800fb0000b60d93b83b94e30fb0fb0001671846cd17e2e129937400e3962df39405216700028444886639623f2852de00e26609b18409219d6043b90dc1623ca18400034c19d0db1623ca19d0000b60d94b23a00000b70dd8d839600026928464109b2e00460691842b809419d15e3731622858ba0dd4e51840003b93c50db8ba34c19d0001676cd2e119d37400e09226609b3940500522e00c86048e91dd2dc16700023341e06639400035123355806622b06e2ca3740001842e00c80ca60474509456b57457b1512d41db1ed4b219d0001672e119d09221e3c510315e79e36779f3e53710f73dd0c82e03e421916700026918409b2e00c80ca60428a8d80dd34719d000050234420069034184,
0x3e37927933a70000c30c43923a50903a71473753523560e30e708310333108d47e0c93c70d134b3a500026a10a02708d08e1462883560d10d30e40e634b0c90cb3ca5031143a70003a11478eb2683523560e510315e57a1994fb08d57d0c95003a500026a10a02708d08e1462672882893543560d30e415e1693531143cb3a10000ca60438f28a0d14e40e314626a4e03750833920005ba5bc16719d28438628502e1f52e08772b537469b6d169f6d518b1670002df06d23423f04f3740000b65685ba89c14d54e1801955161f500074e74c7491f52e08772b51db19d09024f3430c90cb28a2e138606e2e519d0002b737408d08e2b604e06e18422b00e19d19d0003742b62e13770942fe3740000500662c93740000ca6041b809428a4b187788c3862d38701db1f50000cc6043261b80007452e08772b52b61db04e2b744a06619d0000c659918400063865963b65b65c8291672840cf0d10d328514d86a60435f0903271670000c30c41673920d30d428a0ca2881493b13b33b2110167000,
0x28e4580b82992de02c02e86622b8bd2b506d38b0000c30c465674e65874c65974965b65c19d3740d33040e90ed3640921431db38b19d0003740901431d800e02e2930b829e37400017e37400e02e29e3740001d82b52c88bd1f13740000ca60419d0d10d33270901436b51db22a2e506d19d0002c81431430002962a20b819d10a0361d82b52c86998bd19d0006b522a22b06d1d800008d08e32b56b8760900836cf0ed1b42b53701d819d00016714276976b3a119d28438628500e02e3a52e08772b537405805a05c2b608e09410a39d0362e506d2481670000b60d94b157418085e2df3e32e53e91fd3a50003a52840cf0d10d328500e3a76043a10903ab10a1473753523560e30e516208347d0b33ca3a100008d08e3a83ab05905a2d33ab0002c72d205b1433ab0000593f52b53a90002df44888c2b52b604e3a80003a11478eb2683523560e30e516210315e3c43cb3ca0b310235508e4fb3a100026a10a3a108d08e0b31462673543560e40e615e3533ca1143a10004e45740e31803b8,
0x16719d2200a11433d00cb0cc34b1670008293793910a10cc1433d019d0001671422200a13921433c90cb34b1670008293793910a10cc1433c91670000975dd2201610007500fb1676cd19d1421612e11d837405b05c1430942e06043260fb00038b3862df06e88c2b53740003ab1d805b1d80003743a11610cf0d10d33d02b52c81430908770423276042e716100005705b2e63d000028e0b829902c02e26a1473523560e752b1611033dc1610000c30c474e74c7493740d10d33c92b514309087788c3276042e73740001db3a52e63c900018b19d2e11d838b3862df88c2b506e19d0001d83ab1db3863a50bb0c824f0900920942e00508775992c72b706606c2e41d80004c91430920940c93423ab00006e1db2e53a50001d80ba0bb24f0900920944c904e06e26759902a22b00e29e1d80003740c52a23a51b82e059908d8772b510a1d80361d800008e09410a1430361d83a50006386593a163b65b63c82919d19d00069b6d169f6d518b18b00038b0cf0d32df88c2b56b506d22a3a1000,
0x5bc1f51d80001c60c52962a20b81b805b05c2c82e04c90ba6048e821c1b800041c0500526f13510362e06f40b10c82656f61b86f809f21c2042d01430a122038b1b80006f920b1dd36236c10138b0000c30c41c60d10d324c3d02b51430a185e87732786424c0003c92b51430a187788c3276042e724c00029329e0b81c600016724c28456738628538b1421462200a11433503561c61670005ba5bc1f52e038b1625781953e33eb20038b0003ae3b61c738b00019d3861d870d74970e74c70f74e71075124c2200a114305b2e10cb0cc34324c0005ba71175219d5bc21d05b05c2e04c90c928b1f524c0002e15bc3770cc3795345bf21d00041c73373621d7692200a176b1431d81d80005ba19d5bc1d82b54c90410c928b2e01f521d0001db1d82e13c90500c82e01d80000c60cb0cc56802c2e004104f05028934387e0a11f74252b60a421d09f24c1d800028828a0c519d00063865963b65b1672845670cf0d10d328532360486a8291462200a11434f73561c61670000c30c42880d10d3,
0x3f52b406b1d300062e41314262c1d326226341d08d0921478eb2043560e337514335279e79f08310341636778b14a78c39c5751f414a00008b08c2041468eb3560e40e826535400e0200fe21c6cd17e2de1d323656d04f0512df2410220dd3d724c1d61d30001d324c29738b2e104e22c06c46b1d30000d10d33f81de3d638b0002a53d716a29700041f56a0510ba2df43048809c8ca0b224c0003b83c36040b73c43f828c0221de23656d0d804205149909c2ba21c00026884102120400081b1d816723003f0402b91d800003a03b03c2cf1d800022c23503a1b800003d03e2b91670000ec5ac6336565ae6366580fb26026102702c1611676cd1b84825670b82991d82e105b05c2b51430a185e2205ba38629720b2e51c85772013ea1fd0fb0000cf0d10d33233d00b62b585e8772e71d800024c2e11b83861d870170d74970470e74c05b70670f74e2c87097107511430a14c90ba17e22070a20b38d1c136215f4f01b800002702c41c4a85670503512e01d80c80cc3a51430a12205ba1b8,
0x3db89e21d3de1421473563573e121d0000d10d356c1dc2b42d147a3e10005ba63065138b2862e05bc0c50c98771d64b40b73793de00028a48956e19d0c50c93ab1428d80b247a2b92ba04c8ea21d0001d33d221d0970983db0c40d10d33881421463503564e46040fe3de1de2e50682d12e706a1d30005ba63065138b0b65bc38889c3880002862970ca3db0000c30c40d37d021c0ca0cc28b14d40118038812613753d0e97ce7cb40213d3e63ea13a38800059d22059f5ba6306513d628644904e0c50c90ca2872e00268772b324021d04c0b73290db0652e421d0000c438b38f3d600028a19d0c50c90ca38d0983ab1421463503561570e40e83c73d20005ba6306515bc1d68243792878b432a0d43ab0002205ba6306515bc1d614954a17d19638738d00026a20402102509709889e2970c31d30d156c38b1421473563571dc2b43f522c04e2401d30005ba63065121c5bc5345bf38b0002e04498772b32b404c2970000c30d337921c0005345bf1d600028a56e19d00e06806d0c5245247,
0x6306518a33770200250265bc2650962975221d606622d87722e0693f429b0ba20b16e36236d0ea3f60000c86044b23f40003db29709609b09c3463de0005223e122c2e40653db0002b32c52d00422970001d33de3db0970983f42862976043240dc1d30000d10d32df4c43e12b42d10473f400004c06b22c3e10002042205ba3e12864493db2e029709c8772b34b00b704c2de0db3403db0000dc3db2de2e10485583db0000d10d325509609b3230b626600e28b0b33792a116454a18a1965253e100028a3d20970983364c53410db4c40c12df0472b404c06b22c3de0002042205ba5bc3d63d24493de0dc2de04804c2c53d20002e08774b00b38b43793de0000dc4a00482de3db0005bf89c2a10b328816454a18a1963873d600021d0b30b58b43793d20003230cd28814954a17d18a51521d00062c64f62f6501d321d3d23d60983db0c30c40d10d33de1421468eb56d0c90cb28b00e4e46042890220262a01d30003883de0ca2863de0002203d63de0ca2863d600026a204021025097098,
0x64f89e62f6503f68446cd40269922c3db2b33f53f60000b80bc33f40200017e1f122c3db2b33f54000000210c43de3f60d138b3750a434b0c90cb2a03f600028828a0c94000834160480492403f52b33f63f60003753ab4000000830a234b41604d0d22402e40653f600020422038d28838b3de0007d11d36cd3de3f60b80bc3351d30002de3e12c529709b09c0513242df3410b73f600062c64f62f6503de3f60970984002e14022e08772b33e12b43de0000ca61729a02002526509629704d3e12b422d8774020000c30c40d34004013e12b32c53f504822c4000002b42d147a4010006174002b32c587722d6b569986f0212414000003e13db2b42d186f0218778dd24140000017e2042203f62e15ba6304002e08772b33db8a302502629b0ba20b1e38963af79e79f3e52193f60000c80ca22029a02002520b16e2653620960f936d4000000c30c40d13db2b32c53270b669922c3f53f60003f60970984890b83de8a30200262660962973e12b487752222d3de00017e2042203de0c35ba,
0x3c63c80fa2040002202041d300062e41314262c17826226302102508d1478eb2043560e30e73753520831031081cb56c8314ea8632de0643f83963dc17800008b08c7177162041468eb3560e40e826535400e0fe17817e2de0600620642b72cd8771f124c0222321780002863b83c30b72df3c405e0642de0db1de56d0d82d509c34917800014a1d326226341d5680210256f16f43f61786cd3d22de3e12b304822c4164c40cd3ad0833f560432414a0000b80bc3353d200017e2042de8eb5ba3e12b34c40cd0d15bc4002a560489c1b28dc16d3b73b30fd3ad0003623ad16d16d0003d24050cf0d10d32df3234c404205105260442a3402b440408309f41628b86a1788841473561ba4e85757927935251f317800028a40340404804f3e122c2b34c40cd0432e34050002de0d20d42df3230420520b32b434042a0830a209f3314040000b50dc3210833244030002632043d20210cf0d10d32552202df3233350420526f66042b542a6f809f6f92648841de7663d200028a3d23d20000c362c,
0x86a28b38d00032321d0d121d0006b350b6b41d309709824c2b32c54c42970960422df4dd3243d22860db20400062c64f20426226362f65002102589e38d3966cd8a38444020ec4913430a40a134524c29709f0ec0000c30c471f7601d87217630ec3ab1421473750830a23565064d20e315b34e0ec0005ba6307227645bc21f3ab0830a20f53ab00032a8b43042920e90ee3630a156f8772b32b40623ab00039628647c0720830c50c93753254835ba6306515bc0b23791d63960000c371f7607217633961421473750830a23564d20e334e4ed15b3960005ba72276438b28828a5bc0c921f3ab0838244d23960002681d35ba6306515bc1d63966cd17e8a338d2643ad49109f29705d0622e438d0000c30c456a05f0602e405d2b32c51f13f52303ad0003962860c50c93793258b43960000c33de3960006b350b1426b41d309709824c2970962042666cd0208a329a0c94023452040000610622d124c0002860c50ca2872040e30e714626a1473571083c615b0f63632040003503560e415b,
0x26426708d14a00008b08c2640ec00014a6b06da71271c75b6b26de71471e75e1780ec2042622630210253960066cd3d22de0600620642b32c52976f17338776f47362df4c483116d4834916f66f80b209f3240a42db3250ba2e62e238e1425744e21ec1c95790060000d371f76072176316d1421473523560e71031083dc16d0005ba7227645bc16d24700e21f1b22937387395df73a16d0000065ba38d28647c4830835bc4031cb2873ab89c0b22df05e0642b48772e30060000b38a61cb0000061421475ae3750835ac3523564b747c1cb2c54c40482de0d20060005ba5bc38d38d0002681d35ba5bc3966cd17e2de0600620642b32c52df56a0ba16d4830b23253960000d371f7602a572176372276421f1b216d15a36516d00038d2864833962873ad8a60b33960003ab3d63862df87e18e54815b8943ad0008242922883863ab0000b10bf0c02682de4914b08a689c0600622c556a2970d909f2642a51b21493b38dc39600071f76072176372276421f21d6048b42df0642de0d03790b3,
0xc462c64f19d62f65038b3880830a20cc5651436b53880002205ba8291ec21d8356042df85e2b53791b209f0b325528a2040000c30c43911ec0006395dd1426381d30970982660962971de6cd2e10661ec0251478eb3563578631dc2b48772e089e2de1de00026a8580500521463503568648ca0fe1013bf1ec0005ac0771cb0e31465ae26a1473571081dc2b48773b96042e01de0003503560e40e61563b96043c53c60b315b2891cb00062e4130ec14a09014262c1431786cd1de1cb3750832e104e06e3f88354b18772bf1780006cd1de1478eb3750833523568630e71561083bb8352df85e3d70cf2b26b51de00026584102c08e1b22df0d48751de0001781cb37508332232f60417800026508e1b22df83585a3261cb00006e85e2b61b20005ac1781475ae3750833523560e356579e04e79f1034e05758353f885e1f42b639c08e78c78b36717800026526a5ac08e1465ae3560e40e61782880d33f806e85e2b61780000cd0ce4e43f80b31de3ca1780002882890d16044e416d000,
0x62f40263021d3883040e90ee35f02c1c60d134b0a13631c600083587502e32a0830a214338809f2975222b18772bf3880005721b204e2b12313f538800026a3042920250e90ee3630a134b56f8df02e27709f5721e33b53b711035f00026621e0a121d00026526a02c2043d28758df2df85e2b534009f1b22040000c30c462c62f1c60d32916300b829d84484914d54e1801ab54f16e36d09f38a20400026426817e1d302c5ba63c65c8298758df0760252a50cf25509f49a0760002672040762df34009f85e2b51b20760000c30c429d32784960414d54e3040e93b453e11012654d20400016d20421d1421473750833523561560e334e16d0005ba7d382938b2667d20a138821d8356043790b328a0cf28b14d35f21d00026426820420400026526a20438b14276914676b3503561560e410134f16d08335309f38d8353400cd0d128816d0003233240d238d0000c30c419d0d10d339216d57c19253517f3e73eb11a16d0005ba7d38297d238821d8356042df85e2b53790cd1b209f34038b,
0x2b40830a232f15f00016d20483538628a4b18772e040316d0002df20426685e21d0a14b06042b408332f20400089e19d2e038687716d2b32e105006623723906916d0002651f589c1928356042e08772df21d2b40830a232f1f500062c64f62f6506306511d619200026426815f1f502519220483538628828a3230d515f00026789e19d2e038687716d2e13790c505041f2a024f06a0a42b41920005bf2a115f21f18919238715f0001f520483538628828a3230d51f50002df85e2b54b060406e3791b209f2e13400d62040005bc19d38616d2e11c62e00ca28b1f51f50000508772b38580661c60000c60cc37916d00063865963b65b16d6cd07635f0c30c42910b81c61422041473750833523561560e334e07600026a02c14629d3503560c90e60fe1013dd2040005ba65c8291c60252041c60003d22de21d2df8354b038d0830a28772bf51704835f00085e21d2b521d0002660a114321d2df8353244b00838772bf04851730400005106d85e2b306b23c21d0000c30c462c8448852a0,
0x6f66f46f185805305542804a46307700008b08c47d0772860fb07700010a25947c08d09225a14347d00e15f21e2840d328510a00028a28b0d315f0000c30cd0ce2df88c1433346044b304c2de86f03323f06306d2b514300008a81f2343a806314300008b08c10a14318118209209b25d10a0000c30c447d38f00e33109225d09b25e1430002840772860fb47d00e28533323444f0dd0c13458fa0890d91a323515184b10a0000b30d53273290d80fb0000d32552858ef00e0770005f25f68ec0ab0ac3290760000771d80fb59d62664c59f62a64e0065ac6336565ae01d01e6366581781de07615f6cd2e114302502610a1c62e060432609f29704d06622f0060001cb16d3d22de21d2df8353863263042a502e3240a214304e09f29706b23114300084489e16d2690a134316d00026726817e02c16d2a52de38621d2df1cb00084489e2e03250503438770a482c2b406c16d00015f1421d31cb0e314626a14737508335215634e15f0005ba5bc15f1f502516d89c1928356042e08772df21d,
0x5ac6336565ae1c663665814300e02710a2842858ba0d332207700070610a7047018661b23226042e032f0888772b504e2b610a00063865915f0c90ca63b65b1b208d08e25e0891cb3758298244800901ec1b200085c2542b62d20431cb0003318fa0870d20d428c49e8248293751b20001b22841433226042e032f0888772b504e2b61430000d328514308d08e47e3a818b14276976b16d57534f4e00b679e79f1620b33c47927933e31803a92d21f638a14300002e47d14318b14216d34f1624ee0892703751430003a808825c14314300070619d10a47d70408d08e70147e0c90ca1b22e04c904e8772b61b20000c40d10d363865934b63b65b0871cb37556d1db1b22e51b200082921c1cb00008b5dd14216d4e060417800e18209215033110a2851c600025d25e09b18200047d8358ef0b333447e0921780000e30e435616d0000c537704d04e47e0922b98772db10a00010a74918b14274c76974e76b28418328500e07725947c08d0920cf0d147d25a3a76043340890b3375270033294,
0x71671810135342471976976b3cd17d5361961010001c60d411d8521c60001f63503562a10a11430fe1013531bb0fa3b13c70e82040001cb34f1031073c71f600019d1f65ac5ae1b232260432f0882e08772b504e2b61b20000c30c40d10d31b21b200047c0c30c40d10d31b21f53852340486f16f46f629123f03325a0a128938f1f60000530548501f500023404869923f86f0331de0005651b28f21c61d80a114334b0cb6b51b20002552a10891cb34e34f1083573581011d800025815f0890c934b0a12a11cb34e34f1083573581011d30000f30f43581cb0001423791c60000cc38f0a11433c93d01b20002b52d387714300009709b25800e19d2551435ac5ae5dd1422a116d0e11834e06042e08774ee16210a3c61c710a00028619d0c50c90ca1436b06da1a36b26de50b1422a118333430187710a05323913c1430002e08771432b304c04d2e12b408733434b0db2e485a03606524014300005805a05c2e12402b80368f285a1430002b304c1ba2b44e008783533410a000708750077,
0x2d92dc0691d30001492e00460692b71702fe2e13440ba2e206614900009241818200e0654171700000c80cc6042e18760884e314900e22b8bd3f406906720814900025c4174928e91691d235e14900022c15141720800e04606906c22b18206d09221e28f0b80b92b73f42e10502d529a6ce1e914917015010a0ba2ed10a0001491d314776935676b1d73d879e79f3e43e51a91490003b03b71061083541d300014214c8b23b64761e51700001701dd35614900014214914c20b17037110a0000c30c46387601015ae75b5ac75e10100063663310110a1d30d325508909b25d0922fe6b520487788c2e71010002b92ba04c2040000c41b200e1820922fe21e2960b884b1512356991d30002935690b80b91512356991b20000cc6043270d284b69915123510a00022a22c15185020806910100056507781b03b03c2b907700007725747b10a1b200e25808908a10132247c5ac6045ae2e08772b504e2b60770000c30c46f715f0ca1b21c61d30d10d284b1f62045ae7121f55ac35035605d714,
0x2130002350480492402de02f0b80bc28d1d70008ef1b22551b200022c10a05505a20810a00022a43e15100141720800e06c22b2de0b806d28e2550892d510a00070670470110110a5ae5ac1701d70c50c628f69169068e68c2340611a38ef8a323302f1010001d70922fe21e28f0b829a5226992341a38ef23302f1d700025d18200e09b5691a323415104956b0c94930362481d700022a0631a322b8ef00e17000010a14917037704d04e2b98772db10a0001492fe2e104d04e2b92db8771700000870880927452e087720404a04e2b814900022a10a5dd14276976b16d1490c50c63771d72e08770690502b717006641700e22b06d1dc0ba56d1473560e51dd3d879e79f3e53e421910a0004b256a02a8bc1661dc6ce2133e41913eb21b3ea1dc00019b2193ea2130002d506b1dc08a4530b825f2131e23570e61693dd1dc00050a57f1e42185802130003585821dc1e22132195471dc0001e321d35e8601661660001e31e536121d0000c86048768f808a1d32080460693f41d7000066067
]
private def chunks_g0_5 : List Nat := [
0x5dd1d700e14276922b76b8bd18209202706d16d2b92482e135106744f0b82082de06906b23a02a2990fb3a01661dc0ba56d1473560e53d879e79f3e52193e410a0000d74432480004178ef1514180921d32e10b90bd0d72df44f3490510bb2de1d700022c15120806c2de0b828e28f0fb1b200010a1514180922132e106722b00e8ef1d310a00041720800e06922b33d06d10a00063863663310a04518b1421b20cd0ce24808a09b8ef00e25d09252b1464e460402f34b0be1d721d2350495720450003492550ba0bb28e0b95226992350594d62480001b200e1820922131d721d2356990bb6b52e20582d41b200005905a2d421d00005505623524069902f0b80bc28d1d70005698ef05525523528e0b80b96991b20000450cd0ce2df88c1b208920481f23406d0450003492550ba0bb45806d2de04c4d61b20001b200e1d715118209221304504904e44f0b82de04b33d0450000452d42e304a6046b58320782348ca06d08989a04500004506c2de0b882f28e2550450000bd0be344329604,
0x1a31b20001700fb2540b81d72de8ba0642df1700001b21701d76048ba2df06488c2de3440ba0bc6b520408934c1700001d70bb0bc3271d70008786992341a31d700008708809218200e6675698ba05e2df17000017005316623041700e06323110a00004510a1d718b1422082912e104d04e05c2e06042db0870888ca3280450000b90bd0be0fb28d32914660435602702c14734b0872702910001b22e104e05605c2e06044cc2d40888bf2080001d72082542e104904d04e44f0b82de04b8662b988c0278ef2d91d70000b90bd0be0d72df44f32988c60434b13c2540000fb0b80b92de04804b04c23506c2b72e088c6048782d920800028e28f0fb0fb0001b21d72e104904d04e44f0b82de04b2332b988c0278ef2d91d70000b90bd0be21308708844f0480493298ba2df88c2bb1dc0001b22e104904e23544f0b81512de04b33d1d70000bd0be21308709225d3293458ba0bb8e21b200010a1661b22e14180920bd0be32960434b10a00005605c2081b200005505a20816600022a10a1b2,
0x14910118b20829107814308708837529756d0ba6678f80b310100004a04e0596b52e10780780000d007823523a24d02a0780000870880926676043a92d205605c2e32970000b90bd0be28d3296048ba10a34b0880922590272b68772e785e2910002b24168772bf0870922be3750550594170272d543506b2080001011701dc3a12591b20921430ce2df6b50bb2de04823406d1010002e15683741dc0003a12590921436b50ba0bb0cf2de45852269923506d34508906c2dc1b20001dc2541700007067047011011701511492e114304e1490000c61511510000c30c41516b51431701700000870880928f86b50c90ca2b53450b80bc3f52d210a1700000b90bd0be0cc2fe08809210a2b62d23f515100004904d04e30710a0002b28778bd00e2bf0924172be15110100008b08c6397621010455ae6a95ac10a6ac6ae6af1700530541b20fb0b80b96f66f46f15222b787720821d23c1a38786048ba47a04500008708809218200e66785e8642080002e233d0590ba0bb2e404834508923c,
0x2c42de29903306c23a1500000d42de87532e03305006c23a2080002e68320ba0bb8ca8ad04f06c8ed03323a1dc0002132541b200021e18b19f2e52e683517508a8783260d41750002dc0508772332ef0bc17529a8e520b1424e23bf3c210617500000e0d371f7602a27217638758e50f51421463c21731753781750005ba7227645bc0f55355bf0f50000c424f19f0000c62fe18b00005341721d00e23006323117000010108d08e25917018b09014304a04e2b62d205904319f2911dc1010008501b20cc2e119f00019f2911dc18b07814308715137529756d0ba0b334818b0003a11dc1dc00070674570419f1b204e7011430871e166719f0003771b21b200004904d04e2342b523302783547a1e10002b62d23f51b20000b90bd0be0c610a2b62d23f519f0002b22be0141490870908770431516041e18de00e02719f1700008ca6670bd32715100010109014314904e15170170470629107810100004a1511702e183204823406d1b22df0ce1510001512e12e60c41510002b22bf877149,
0x16d1b24150e17925747931800df3a41c81223bd79e79f3e51010001501b22e125510156707828e0b852269923505a2db10100022c41515060405905a2c485e2db4b40ba3270bc3303db2368a603615000008708815183560413c1611501dc56707820485e87786413c0006331616366382e02e105c41542404d1610001501011dc05605c88f1dc00010104d2b32d088c1dc00022c41505505a88f1500000880b90bd3403490bb0c60c42e087713c45145002e16156c57006a0662b813c0002e10c435a2e62e804b1010007080451015ae71c75b5ac25908d09220871e75e25a1501b21dc1de0530542e68320bb04821d23a03329924d39d0450001de2e683204804c0640ba0bb2df8ba8ca08932524d0332dc06c23a1de00004b05f2de4581de0bc34b0dd2df88c82f34c1de0000bd0be32934b60420800070621e18b19f7047011751dc00004d04e2b92db8771b20002e605f0602e80b823f29403317500017022a05f06106322b00e1751b22df1501dc20838628e0b869132669008a68e68c,
0x65813c1d08772e01b663865902763b65b43a2e30442e70b20b78ba11d0c482937584e2960c93d056d0110004151e12b687788c1b60272e042463865963b65b2e711d5de82937584e13c00041656801113c70d1d070e8771b61610784283751d70b30b40c343a2e702f8e70cf1d81b78840110002e33f50442352e76990d41d70002b52b605b1d00008778561b60000b90bd0be6cd01420807225710a2b642a0a187785602f84e48a56c37570f71019411d2a17111ba34e1610005670c30c413c6b52b587788c3f52356990d42e713c0000b90bd0be10a2b642a87788c2e38562e70d411d2a102f42484e3751cb1d034f1083b313c00009709b63925800e1015ae6a96b06da5ac1a36ac6b26de6ae6af1501b613c2081b21610530542396990bb2e61010004241d78356045220bc34c16100008708815183560413c1610532396990bb0bc8e213c0008662152b42e787716100022a22e0531500000b90bd28f56c8e205d0620b30bb2e413c00013c2081016335dd14263676963876b1616042e1,
0x60489c14c14d3613780f30f44763b70bb8912e28a65811ab0f30001086040f54913430ba2e20b30b428f0b82e520b17489410800071f7601f57217638ba7227640f50ba34b21f0cd2920f50003265fb6925fa8503235f80bc5f338d0890d125800e28e69129903369068e68c2371080000870880a11511086048772e31b60b30b42e70fb06483205b13c11d28f0b84da0ba8841ce1e53b00fb00076043a02f76353211d11d00070f74e1f57107517117521d61b754e20621b3e513c00014212116d1210000b90c60d72e719428e2200fb7607630cf11d0fb0005ba7648841b71ce5bc5bf53511d0002b72b805b0622ba10800041556707825a20819f1b22e605f2341750c90ca6990bc34b0780000870880a15675ae7120144155ac2150788777141515f66045f32e71b60b411d2a12e305d42422002f1cb34f10871971871613c4910780000bd0be0c62e305d42414616431304a3b34d10bb13c0002b32b40620780000111431492086b507856719f0110000870880a1151604011633656636,
0x1b91f254b0df00056511d48002614c5720cb54c17f8884b44d987711d00087601709811d0000870880f48771086041b600e01d02011d7127147162860b32e30442e70b747f09b05d2d01080002e015f0b33f523524004911d0003210f51420175ba1010156e02e05ae6da5ac6de1080000c31c61010004e057489c17716d5bc0f50002b32b404c0f40000c80ca0cc56561701732b86f01e0216b528671620487771471224101700062e41314262c16d5754e06040f334f79e79f0f44804ed15b0f51431f43893a617f0f30002b642a01d1b60fb0005ae5ac25908d3310b43c43f81ce0f500009225947e01d01e0b38650262890f400008b0100010f309217800e3310b30b428b0f300047e18200e0b347d0f300007701101100081b1670452b903c04023007800003b03f2300450000452571010115ae71c75b5ac71e75e07870d74970e74c0530541215ba5bc0fb20825a10808a25800e0f30f48350f53430ba2e61b215038501100089c14c14d57f17f3613780f44761310df3871220f4000,
0x59d1640005ba5cc16100059c5e115000059361414d00059361f14c00059c62614300059364213c00059c64c12200059c6521210007db7dc11d0007e97ea1080007e97ff1010007f08030f30007db8070e10007e98090df0007f08110770005650f30df0171b207760448002202632f0e11018f20b483501d0d48995222b33f50170005720e11010003213220f514219f0c30770cc61725a5ac5ae6b514307700048021c2888240770000870880f48770176041b600e01d47c15f0b32e30442e71c60b747f0a12a11f60170003213220060780f51426f75ba0771010ca0cc28a15f0d314d01771871954e71a18071b51a1413890170007171081b20df6044800220260e15728f20b40b783501d8994703f52b365a0df0000e11b600e01d8993f50b30b428b0e10002b30f404c0893340b40b70de83501d28a34b8990650db2e40e10003210f514262c64f5ba62f6506306510156e011d08a0df48014c57f17f8980985141ec3871f32b38772e05ae6da5ac6de0df0000c80cc61725f2e60df0e1,
0x7c93a70007cc7ce3a60007cc7cd3a10007d57d639c0007d87d93960007dd7de3920007e17e23910007e67e738f0007f27f338d0007f87f938b0007fc7fd38a00080d80e38900081281338800081481538700081681737900063a01001000058363a3740005ba5bc35f0006646653580005835853530005f15f234e00069269334900069269b33d0006926d133300069270133100069274932e00078a7b032500078a7c13240007f07f13210000015930010000045930040005ab65d3040005ab6333010005ab5ee2fe0005ab5ac2970006647252920006646e62910006646b725400066467924f00068b73b23f00068b73323700068b6fa21f00068b6f121c00068b6c821500068b68c2130006a86a91f60006a86da1f50006a87121f40006a875b1f30005f18b51f20005f16071ec0007687b41e10007687a81de00076877a1dc0007687691d70007917c61d60007917921d000079d7d41c600079d7cb1b900079d79e1940007e47fb1820007e47f71780007e47e517500059359416700059c,
0x6624af00066966b4a000067267449a00067567749900067d67e49000067d67f48d00068268348c00068868948a00068d68e48000069469547600069d69e4720006a36a446d0006a56a646c0006aa6ac4690005ba6bb4680006bd6bf4670006c26c34650006c96ca45f0006d36d545d0006d36d445b0006dc6de4590006dc6dd4580006df6e04510005f16e84460006ea6eb4430006ec6ed4400006ee6ef43f0006f26f443e0006f76f843d0006fe6ff43c00070270443100070270342f00070570742e00071371442d0005f17274280007287294270005ba72a41100072c72d40600072e72f40500073073140400073c73e40300074a74b40000074d74f3f80007527543f60007527533f400075c75d3de0007647653dd00076b76c3dc00077c77d3db0007937943d70007937953d600079979a3d000079f7a13c800079f7a03c70007a47a53c60007a97aa3c50007ad7ae3c40007b17b23c30007b57b63b50005f17b73b30007be7bf3ad0007c27c43ab0007c27c33a90007c77c83a80007c7,
0x73854400073f74054300074174253f00074d74e5390007507515380007627635370007847865350007967985340007a27a35330007bc7bd5310007eb7ec52f00080080152d00080480552c0006f26f35270006fb6fc52500073473552000073c73d51f0006646e751e0006646b951d00066467b51c0006c06c151b00068068151a00060b60c5190006706715180006726735170006756765160008188195150006346355140005ae5af50b0005e55e650a0005a25a35070005f160850600014876814800014776814700014676814600014576814500014459314400014276814200080a80b5050001777db17700058958a50400059559650300059f5a150000059f5a04fe0005a55a64fc0005b15b24fb0005b15b34fa0005c95ca4f90005835cf4f80005d05d14f70005d35d44ee0005d65d84ec0005e25e44eb0005f65304e900058360a4e80006156164e300061a61b4e00006206214df0006286294cb00062862a4bb00062b62d4ba0006436444b900064964a4b800064d64e4b7000661,
0x8795d60005f183c5d50000908745d300009d5ef5d20004ab5f15cf0003205f15ce0000428270420004ac5f15cd0000418a85cc00044158344100027a58327a0002795832790003175f15ca0003185f15c900050e5f15c200031a5f15c000031c5f15be0004a95f15bd00031b5f15bb0004aa5f15b600031e5f15b500031d5f15b300031f5f15b20004ad5f15b00004ae5f15ae0005105f15ad00050c5f15ac00050d5f15ab0005495ba5a600050f5f15a400054d5ba54d0005115f15a100054e5ba5a00005125f159f0005135f159e00001d74659b00056377459a00063a13e5970005fb0160160005fb3fd59600078a63e59500059c24324300017c7db17c00017b7db17b00017a7db17a00017959317900058658758700058c58e58e0005a25a45940005ae5b05920005b45b55910005b45b65900005bb5bd58b0005ba5cd58900060360558800061861958400062262358100062b62c56200063063155b00064564655200064764854b00065e66054a0006a06a25470006f56f6546000737,
0x55755700000b6cc00b0000466d760e00066402b02b0008b541341300076822322300059318c18c0007688eb60d0007688d960b0005a917b5a90005f184860a0000d024d6090000662422420000652512510000834d24d20006a878d60800056361d6070000d65415410005f116860500013e03013e0005f12f46030000d374860100003c6b55ff0000138cd0130000398dd5fd0000128d50120000b54625f200003d04504500005521d3e10000623e139d0000d33863860000cf39d27f00004145a0410005f127f27300000c8f600c0005851cc1cc0000571db1db00000527300500003719a19a0000383f55ef00003947a5ee0005f110f5ec0005833f03f00000137855eb0000136575ea00001247747700003a6995e90000718d05e80000708b95e60000d28df5e50000d48755e40000495585e30000ab4785e20001154745e100005c8735df0003195f15de0005f183a5dd0003165f15db00007a5285da0002225832220002215832210000528465d80004735834730000796555d700009c,
0x46700046825425400025451d25400058358551800049051a49000048d51a48d00024f51c24f00067851651600067849949900051862266f5060004e85064e80006065884f80004f81611610005cb4f94f900001062201000006f07907a6225f168f01068e2af2131e01e91f66ac6ad05e2ab07b2591e00000ac0ae0b062228a5970005f159a58900016158916100059313e13e00059d0170170005855975850005f15f05f000088e19a19a00007801101100006f1e01e000007211e11e00026024b24b0005f18a962300043361e61e00007011111100000725625600058301462200001417017000008b1661660006558a16210005f15ed5ed0005f189547300019235f19200090446a46a0000f54730f50006041b66200005f10760760007683753750007682202200005838ff61f00058364061d0005f163d61a0005f124e6160005f163f61500076836e36e0008b41426140000498476130005f18426120005f18616110005f18a761000005246f46f0005f184560f00059346e46e0000c5,
0x8120773d70001d03d71d00001d03d63d600080a0df3dc0007e61753db0001dc3db1dc0008080e10e10001d73dc1d70001f33de3de00032e40032e00023f51f23f00023f4034030002375202370001f442d1f400033143133100033142f42f00021f52521f00021c52721c00021c43e43e0001f54594590001f545845f00033345d45d00021545f2150001f646946900033d47233d00034947634900021348021300024f49024f00024f48d48d00067d24f5140005175065060006725064e300049a50649a0006693584b90003584a04a000030454a4b70001224b712200013c4b913c0003015144df0001434cb4cb0001434bb4bb00014c4df14c00014d4e314d0001504eb4eb00029759250b00029750b50300075c1f35000006531211210001645004fe0001644fe46800064313c4460001675031670003535874430005863534280005293534060007c03ad3ad00073240440400040540640500042829229200066429272629200044044344000044629129100029151e29100046751b,
0x5f12914270005ba2542540004b93b34110005f63a84000005c439c39c0005bf3923920004b948d3c80001e738f3c50005ba58b3c40005c73a63a60007ba1e11e10005631e17b91e10007b81e11e100072b2922920005bf58b38b00029238b2920007e111d11d00039111d3910007e011d11d00076811d7df11d0007801dc1dc0007681dc77e1dc0007701d71d70007681d776e1d70006e92912910006bc2542540005165063c300049949a3b500066d4a03b30006024f83ab0005f85fa3a80005c84f93a60005c55c639c0005c15c33920005ba0e138f0003b31e11e10007ad1de1de0003c41de38d0006641de7ac1de0007ab1de1de00041142738b0001ec4e81ec0000df50538a0000f352c0f300010152d10100018238a18200017838b17800032138d32100010852f10800017538f17500011d39211d0001c639c1c60001b93a61b90001b93a13a10001d63a81d60001d63a73a70003243ab3240003243a93a90001e13b51e10003253c33250001de3c51de0001943c81940001943c73c7,
0x23262223200023162223100041662241600025962225900025e62225e00044d62244d00000301000300000201000200041562241500022a62222a00022e62222e00023062223000041b62241b00041862241800025a62225a00048162248100047f62247f00041762241700025762225700025b62225b00025d62225d00041962241900025c62225c00041a62241a00025862225800025f62225f00028462228400044862244800044c62244c00044962244900047b62247b00047c62247c0002876222870008240104f900028862228800044a62244a00047d62247d00028962228900028662228600028b62228b00047e62247e00044b62244b00028a62228a00028562228500028c62228c00044e62244e0005656224f800007a6214e800081b6204a000000161f49a00081e60a4990000e11e14900004e33c33c30004e33b53b50005f160748d0006003ab3ab00006f2734800000725ec4760003f04283f00002224284720005831cc1cc0004414284310000e11dc42d0005ba1d71d7000,
0x5d05141110f53321110008802810ad0af3323320000a80a93320f500012101401700059c0140170140000f501001000001401001101100007862207800004562204500001416616600015f62215f00003100600600039d62239d0001b86221b800019d62219d0003c96223c90003a56223a50000140100060060001816221810003516223510001ee6221ee0001a06221a000014e62214e00007662207600003162203100007562207500011e01011e0002560102560003906223900004d26224d200003951e5200001db6221db00000501000500084a62251f00000113e51e00046b62246b0008cf62251d00002b62202b00025362225300058337411111100059c41341300012f62212f0000e06220e00005837f551c0006d900400400058335313e13e00041262241200090a62251b0008f362251a0008bd6225170008de6225160008ef6225060008d801050500000701000700000801000800000a01000a00000901000900022c62222c00022d62222d00022f62222f00022b62222b000,
0xbb5b53530000304b95144114314e381c3535630b50b62fa03d03e2272fa00048051b0b456300000252754a00052c52d5fb84e4b95144115304e381c35301f02427739002d41a47225c07b08b52f05805a05c2c30642f00bb2f352f0002bc2bd05e06409784687f23803e2f30bb0bc49f5b36b60dc31252f0005f152752d0005f151852552c00008f0932ae5290003740740822685f15f30290320304b951441140658a4e35665296003f05305963740000304b95144114314724e342156681c35301f03d05d0b128751b0b341e07c2552fa5290005180305270003745f15f31f20304b95144115255fb84e5304e342156681c35301f02403d0b85275295df2f30624720292680a022307b07d25c3740002bc07e07f0a02bd41a25c07b8462f32cc06a52900008f09126822302907e25c08b25a5270002213b53530005635833530300300005837683534f85140305250000700712231611115fb34e12e5144114e342181c03d2c237400058335337412e12e0000ab0ac34e4e928134e0004f8,
0x51441141981c4e312e00012e0f55fb34e0f500012e0f53320f500016112e1115fb34e3530003530f006f07907a5f158701f0242fa84e52f5924768900298630f00002fa52f08008108258859200058701f02439009525c52f00000352d22300052f0f05f11f252d58701f4b951441140626507b07c2234e356642281c58a03e3f00b10b22ce07e5b20f000044958608c6963494481a00c45c058600012e03058b00052f5f11f252d58701f0241451484b95144114062230820840854e356658a3f05880b10b251b0b328c02d4720f05b207c41e05d05e22703e2fb0f000007d07e36b3760f00f93ca0f000084e5b55ce0bb58800052d37458700026152d00358600003022337401f02425c07c09539022300000252d58500000252c56500007d07e2232230000700710732231611115fb34e12e4b95144114e381c2c203d03e22752f00035326a06f07952d27637402435300043152d6693585270000035273b50004b95144111cc3b537400037406f07907a5f15f31f22fa84e52f082086476,
0x1de00008f0910932622695ae25e00e08b0994171d32fa00007f5284f800e26909122b06326329843e6f53512e152b4141de0004f885c11d26026147b7053318660992620a32a611d0006963498660f01de11d11d00026326a09509a2655cd00e38c4811de0000910935f15ae47e25e25900e08b85a5d53342de0dc11d00007c07f52800e26909126309c5cd38c28528b5dd0f00000020080075180f003006f07907a5f15f31f258558701f4b95144114064e32fa84e81c11d5043f04768354800b80b64560300005835f17681451ec52d58703001f0241431501644b95144114065194e325c07b81c41902317a1de11d53c11d00022205305e2bd12e00012e5f15f31f252d58701f4b95144115284064e356603081c58a3f042307e8350b15b203000052503058701f0245fb84e4b95144115285304e356681c0b841907e22e41a25c25f59209725a02e2820ba75f03000059209509e5b525a02e0ba28259200026842101e05d47259200008f09358852f00007007112e07307426a12e0000f5,
0x7c07f5f15da04500e41925d04009184711d30156d0ba2f005f0692ee85911d00011d41439426308b16622c17011d00007c07f25d0913e117022c41400022a04011d39426308b08c56d0ba26500e23e89238c5b311d00008f0935f15b50bb3300415e92c439400007f52800e26909184722b0632638920b82ee52b41411d00024359a11d8b75926963490f084e4ae85c22a59d00e5285d82af4ad38c05032008426a09126208b3940f000022b35129859d00026026107f0844fd3317054825ca5db0c15920002a62a741c0514fd0006963495258664fd0830840f026a0915192de38c31f6410f000044851926308b08c6ad4695d54490c45b552500008209126208b5d55dd2860c45b551900007c5da00e5dd28615f1de00011d5fb84e5301de26026107f09925800e26207b0a33345193317054820b831611d0002a68665190004174154160533340006963491de85c4ae08e0938662636ad4692e80b826500e2e141452b1de00022a1de2fa26308b08c26500e22b06d29856d0ba33031d38c,
0x5de0d20d45b20bf28d4f20005cd07b08b5de0d45b20bf0ca4865e900026521e00e28a44b03e56d28b0dd5cd0000822975895b55cb2845c30cf0d90b75ed5cb0000c40c82975895b260508b5bb5ed0b45cb0004f25c84482845cb5b20c060489b28500e28d0d62ea05344a4f20000c20dd4885cb0000cb0cc4885b20c25c80000820915c508b2675c62845c30c20d35c90d94f015e4f24f20000cc6050c45b20c25763c55ad5a41f756f19b5c60005d52845c30d75bb5c00d95c50005b25b30d95c30004ae59d2843010820912622695c109956c5b50d10d92865bb0d55c100026530100e30100008209126226909956c0d65bb0d95c05c10005d55dd2860c30c415f00e5b526547d08259d00007b08b2624ae00007c07f52800e2690913015dd28a44b03e28b56d0dd4ad0002854482843e10dd23004056d3010004f825384e53011d26026141507f1660990bb0bc2ef0540582bf11d00011d3941660b80bc5761e748828d0c929648607b26500e0dd41b1f959f11d0003300412c416600007a,
0x5f000007f52801d2690915fa30400052f58801d01e2fe30460a2e914a0835f02fe0004ae59d2e96045b25bb0b458800007c07f52800e01d1de2e96044dd5bb28b0b352f0004f825384e53019816639486301e0224ae25f00e2654f200007c07f52801d02026941904009126308c56d0ba0be5c08312eb8a319800011d8b74f284e19826026107f0845ce0990b85761e75de59e0d412759f11d00019860252f26a0845ce58808c0b85765de3c559e0d412759f19800008209152f5f80845b50bb26756c02a0d53306046095de08b5bb52f0004ae5fa08252f5f80845b50bb56c0d53306045bb6020003300412dc33000026326a08408c5885fa0000915f352f0844860b86003fd4e93300412dc5f800007c07f52858726900e09126a0845ce58808c0b85765de3c559e52b1fa5725c21981980004f226026107f0840995c16055f85ce0c40d45b25b50820ca5cd07b0bf4864f20005d55c807b0825c62675f800026259d07b5ed0004825ca5db0c15c10004ad5c14f25cb26a0845ce5e930108b,
0x26345d45922a22b08b1e906d43e56d6f55860510ba4395b606922d48503311d0000f081b81d04503a1ad11d2fe44984e5f05f98b719a01d01e5e086363f0843300f000019a08208326a32063f0228905f800e02057205257119a0008b524360219a1ad19a0005fb4e30308414e92431660bc86301e02256c3b325f25a00e09525c5f900007c07f5280020200452693041b102b56e8b723057205087202261509c0a356c5de0d15f00004f88b74495f001d01e2975e082507b2670820835fa5f986f32044900085a5c85ca5fa00019a08208326326a09726907b59d3173165f85f00005f031e19a00e0205720524375710843205f819a0000c10d45090dd4830994895f800084585d02219a0da32008433019a0004f207b26226702209527700e85a5b25ca0cc5f00005d55ca0c20d785a4ef4f11574f200007c07f52852f00e01d0203041b144c23005a43b05244e8720220d34490542474490003633681573040005a24684f28b72fe84e3046025f001e26a0846152fe00008209160201e267,
0x2fe6042fe0002af22b00e0692652ad0822fa0005fb1984e92fe2fa26308c1660bb38c5b31980000bd5d53ba2fe0005662980b941b00e2fa2651980004f84485dd52509328626500e15f11d00007c07f52800e02702f26904124381b04511d2fe1981ad3040e81b123002b56e03e45926309c41456d19e36715708543b0504380225ce0b88444ef04100008208643b05005223202286919a5b544909c0cf5de4590000b90bd3d519a00042356619a0400a60b80b92365725ce0a32c519805305c2c11980004f804552f1981ad3041b156e23003e3e10a608243b05244e4dd0dd2f18315bb0d95c02fe00042319a0400822360530542c91980000915a226346819a08c09c1ad52f41411d44908517e5be8318a34f46005965302eb11d0005fb19853011d0002610916d626309c6df08c11d81b0454ad19a4141ad4492fe08517e5be83136c1b04f46002db5965300410410005b55ce0bb4490000b90be4884140005fb41941404053022b05156d0ba0be5c08388a32fe00042242304019a000261,
0x5c32845cf00085a5c845d4865765b22843c55c30830dc59f1265a15cb0000824ad85a5b25c30cc2844ad00056645d4ad42203e04023c5b60000865cb4ad0000c00c25b245d0004ae31d45d5294ad1ad58626308c4145ae08408544931d00017e3305ae00008f09126226909952517e3305860006045b25bb0b45290000b90bd4f45250005662fa6004e95fc5fe4ad00030108f09109345d26226959d5c52840995c338c8ba33045d0003015cd30100008f09109342058803e2360550542c945d0004f82534e92fa2fe26308c41416638c0bb5b331d0000913940bd0be41803e2f12fe0005660b80b91c042203e04023c2fa00008f09109326226942003e5b50ba2360992cd2f20601c000059a0e111d2611984153317054825c150c7c53dc3243620992620a311d00019843e6f54827057ca3313a72a74fd08436236d1c019800041c5667c53317053245ac5c10843dc36e1980006967964ae3493d622a11d1982fa06d2980510522fe26308c41456d0ba31d38c2e811d0000935290695ae5cf,
0x41c5f02584ad00e5cb4260004f85f01ad4265ed26309709936236c36a0fe0fe0000820865b55ed60a52902f07b2620995720500522dc5ed0002615f90c85ed5b209938c3305ed0005ca5c108438c3305f90001f258745d4825760c60cc7ca5d53c507b5b226285a09900e5ad36e1f71d637b2f94ad1f942642600041c56645d4ad5cb02f5f042203e04023c5f000008208657205b2360542c92cd5d25f00002382390405cb00005305522c4ad00031d02702c60a4ad2fe1c01ad24d39426507b08b08e5b60835de5e45b25ce0b84860dc1c00004495ae0845b60000820865ae0844493940000bd0be19a1b02f124d0005660b80b91c042203e04023c1c00000820860911c042014a03e5b501e0ba24d5de5b15032ed1c00003942fe26541407b08b08e1660b84865de5e45b20dc2fe0005660b80b939442203e04023c39400008f09109339441825e03e5b500c0ba2382f12f28df06c2c42ed05e39400029760a4f85b64ad1ad26562307b08b08e5cb5de5e45cf0835ce0bf0dc4864ad000745,
0x26226709536236a1582fe0005a24681c001d01e02c60a8250ec14a08e08f42256d31d4142fe0835de6374df4398ac04f1c00002e94f80830cb61a5e931d0005f34ae52931d11d1c02fa1ad58626356d08c2650200ba5c08312eb8a31c000003e0402303940002e95880935cd1c00005d52e92eb0bd11d00011d81b0451c02610fe02702c8454263ab1ad50239426507b4880b816633009e0843200fe0004824864880c94880000a03941665ae0990b80bb0bc5b35e43be4854f015e3940002974f86235f026507b5ed0970835c119d0ca44b03e56d5020dd5020005b26120ca56b1ae3641625025020002975895ed5e42ea6236415035b133009e5de5ed0000820865ed5e42ea5de5035b15f00005ca5c319d5ed00085a45d4825b20cc42600041c5665cb45d05305505623c0404220a02ee5e46095b33ab0000fe4261ad3ab5f05ed3942630970995ae0fe0006044e95965b28ba3ab3ab0000b924d4824e95963ab5f00000715fb25841500e5304ad24d41707b1660bb38c2590975b35ed000,
0x2c5e001e82507b2692670970a04225fa24d16686f31f5e43180fe00008343904f2d32db0854df6375de24d0002fe5021ad24d58815808226356d09726907b26500e0203041b119e08556e0dd5720525711580005b60850862635ae5291581580005b652907b1582625b600052524d52907b09526224d0005f15fb4e30304e93b340014224d1660b80bc0f05761e74f40fe5f85ca62b59f1f92bd4cb5880002364225660b80b950208208631d5ce0845020004f207b2622690a009531d5020004883ab2c531d0530542c14d202205a23a4f20005be5db8a302002625c48800009a0a32593ab0004f82fe0da26342256d1ad3ab07b2690971582fe0005293ab3ab00007b09526736236a1581580002655cd00e2e95ca0dd3e144c22c2310633ab0000820865b53ab1ad0da5ce0844f060a0205720500522dc0da0000da4885b20da0005ce3300844f00000c10d05f82860db4f448800023656631d0845ce0bf0c15b23ab0002c52cd05431d00045d5661ad2fe56d5c80de5ca2fe0000824f207b,
0x35d00026141c0530540a05cb31d02f2c95d21f100008f0910934ae2622695296ad4690992cd2fa04b0540a60a600059d2eb2ec8362860d20a600007c07f0a660081b5f352814642700e02f26942305f0630911b10412614403590821f15965306ef6f00410001de1f14a43b51f100035935d15735900041f5b50220cf0d92873b50000c00c25bb0d628c02230831486b1f10002430e11581f119825800e2fe43e6f548242669938c31f5570ca48607b48415800041c5667c53317053245ac5c13dc3ab3622fe0006964ae1f134924d04804943e6f56082f428e2de38c5c31f100083c3772e131a0c42f40002342982ad2af06924d00008c08f2631f10002de3ba0d20db2861c000007c07f52800e02f2612696967963493d609126309c6ad46908c1c015841424d0480492ac2404490431f115800024d6991f10850bb0bc31a5fb8a34e92eb1f10002365662433b541404e2f41e92e18a30ce2df24d00004c2512ac1c00001de28538c8ba5be8313ba1580000410fe24381b0453941c0158027,
0x6073cc1be37013b0005667c57fe32418240d54219639f13b37e08c48d3650fe0000f026026159207f3ab4fd5c17053310f00006964ae3490f00fe43e6f535d28d28e0d13b52de04f0512af0f00000bc0db2863b50005dd28f2960c35bd5c20d359f5b020935d00022a22c0652aa2ab0691f100023323406123541d08c0652ab0692aa0fe00007f5280f000e26943e0916f56083514890fe31b0d931a08c6072a83653701be0f000052b2482e10fe00023323439d06123541d09c0652ac0f00000f01460fe04159a02702c81b0455285e003a03c56645d4225cb14e15801e82507b2690a026704100026141c0530560a02ee5e46095b315800008f0910932694200552675b501e02a2346095de0990a614e0000180a60a60000840995ce5de0d00da0002cd1d304b2ee0d02f30a600015803a03b03c1ac81b56624f23642204145d0a61f10da07b2622690a031d0950410005290da0b868568335d4883ab31d0a04231b13590da0000da35d00e14e4883ab31d0a04231b13590da00082525c022,
0x992d34160500855722ac00056c3300d23b539e00022b3510512ac2ac00008f0910932622695b509956c3300d03b537700003f07f52800e26909122b3510510632ac4894f50d80dd2fe5bb60411d5c08ac0692f02fe00052b3fa28f2fe0006002ac5bb0b10bf0c02f32ac00052b2481a05962ee4e92ac0002334210fe09926241d0910533e123c0402ca13b0002694230400911400532ca0fe00024359a0e10f01460fe26107f19825800e5e02fe43e6f548280210137b35d07b1801a44860c95550f00006967967ed4ae3493d610813b5290fe43e6f535d3ba28e0d13b52de04f0512af0fe0005667c57fe45d32418240d0fe26248d0913650fe00008c7a27f41943214102ac36c0992660fe0fe00009109326759e13919937e2ac00007f52800e02f2690910fe43e6f560835124013b2ac08c6072a83653701be13b0002f42ac0482de3770bb0bc48550f3cc5601963db19939e2ac0002851c08ba37700044822a22b5170512de8380bb6044aa4ab0692ac00006506b2ab4a92ac83137709c,
0x630a36034140365710c10ce5a15ce0855ab25a20237f2055701a80a600017b17c38b40a4570003653671c942600083123e2eb41400009909a26660302f83123e2eb37700008f0910932622695b50992cd04b0a641e02f49d5dd8360a60003772ca2cf21d26241d06322b0360a36038a38a42eb21d00009909a26660300e02f83121d21d00008f0910932622694202675b509901803406922d0336092ea2ed0ba37700007f52800e02f2690912cf0a360383123e2eb0b25305962852fe0000c68a323e00022122b05e0021a00b95964e92eb8a321d00013b03a1ad39423e4ad2ac52921d5d545d28d0bd0d65bb89b5c508c48313b00037739e2d421d04f22c2d517008421d0005da4e800e05a23022c2310632ac00022a4142fe52937739e2ac5761e73fa09948341f06323e00e4840c30cd45723e0002d356805006945a0d02f041f0005d54574480bd41400026626948900e0914f522b1f90dd59f3fa00045d37739e2ac06323e00e0362660992620a36038312eb8a32ac0002ac00e036266,
0x48400e5be8a239e0a329500007f52f2694890914f50ba29548508c4830d12950006001705293fa17000007f52f0fe0b80b92695960915302db45a1700004215666000fe5294146030843ab13b00007f52800e2690a36034140b25305960b328b0fe00013b1464570a603a1ad3940fe4ad2ac5293fa41660b3e11b82d404f1702d50840a600008f0912622694865dd28e0994f40d55bb3390d941600045d21d1663304f00853fa0000bf0c15b221d00022a0fe57641652911d3fa21d36c09941f06322b00e0364844140fe00007f52800e02f26948909122b3510634f560b2fe0d857208525353041641408c3394160000be0cb4482fe0006000fe52945d21d60b3772620a360341f06341403622b0fe0000935864f844851921d00007f52802f26909160b0a360323e4145304485960fe0005666000a60fe07f45d21d1403e123c0400532ca0a600008f09109326242051305505a09941e02f2dc57249d83a20121b3835120c138113d3e221d0002340402fe52945d21d0a62ca2cf37726241d,
0x992601462674571e503a1ad36e39e4827ca4865761d637b0ca5ad1f92dc1f71400003fa2ac39e0002c52cd2cf42056631d1ae45d21d2ac0582dc39e56f22d1ac44004b2f34163601e53c20f836236a1c41e50000866f074543f5b50d928441600003329539e0000b10b25b22ac0002952a52555c32ed0dd29500003625808659e5b51a96092ee38321b29500052914003a3fa2954825dd28f2960c30c40d15c00a03e12ef1b805414000056722a41511d3fa5dd29528f0c30c40d25c00970a02ef05f41f2950003304f008529500041c56600345d17023541d09709914005526041e14600e25802f4570865b557259e5325dd5ac2011400000530542ca0a02c91700005a24ae0a602102546839e2951462ac03a1ad36760b1704f541652941431b86f31c0843ab0a600007f52852f0ba1574898444853cc4ef0d108c4834160002cf56613b6002ac5294146033770a32622ac00009109349639e00003c39403c00007f0fe2694230400912cf2ac00013b03a1ad3941702955294145bb86f11d,
0xa35705a12050fe00005e0672c80912ee5e45e52eb6120fe0002cf42102702c08f09109341e4205b50552346090181d32ee01800007f52800e0272690912334212ca0a33e160305305652b2482ee30a0b30a60000a614002102513b03a1ad02b07b26226926709702b0000fe5761e71d64cb02b52941431b4844f189e4ef15702b00062b4ba4ef50c62f63255b1d600007f52800e4893040e71b102b1d608543b1fa51383c4ef1573674f18310823d54850d802b00060039e07f52800e2693040e71b102b56e1d60fe0a34cb62b08543b0523160b80c144e0fe00036236c0824592681de52f45750c79c79b3d01d07981d600056660013b07b26226726909713b0001d652921d13b4cb42f62b42e7093161e50843ab13b0004211464575ac70c70b3bb36236d0f81e50002c541413b6033770a326213b00007f5f17c55281641d62694234cb1b162b3040e23a93591e50a35db0bf1631ea39a39f18a1d60002cf4210821462cd4575ac18a1fd37e1e50002c50fe1d600026107f14007b262097,
0x5b30fe0000a65761e70fe5291403674f514e1de0993650fa10315d4841e52960dd5121f957119537c50d6374df1f72d30a60000c50d53cc1e50002664890dd15d36508c5c31de00058952981b03c1401400001402db36736c1f714638348710c1181271f94370284840d655614e00008f0910454865dd28e5c30dd2f10d55bb3390d914000007f5f352865514200e0272694890913674f504115d0d836508c31a48550f52b2481911993e512540937f17d0fe00060039e07f52800e02726909136715d3655b109c5036030a652b2482ee0523512313e10a60000b30b44e959628b0a600056601807b07c08b08e45d3196374df2c808f26702a31e6090180000a652945d21d0180fe14000e26641e0990530554200912c80180001400991702c80910935ce25e0841400002662690270910a32ca60305305652b2ee14000023302702c14626641e0994570fe0362a513b2c85034df6374fa59050d5b91955125b80dd3bc0fe00008f0935de0cf5b513b0000fe57122b87514e2c85ab5de08525e,
0x39e4825761e781a14a07b4860c90ca4f50a05101f726756f19b50f3810c41f93180992dc0ec00083a83c5292960775121271f95710284840c31953e514a0000d30dd2ed3cf5155035b137938750d07738807700041c56645d21d2ac14a0ec07b42005505a1582cf09909e2c84df6375de0ec0000a026702a0fe1585de09e1701580002600fe1465de0862584575ab1911953811700000955b10fe2602dc5031462ed45729556f22f4404162580362a55c30dd1580001700ec2cf0992c80ec0000a00ec0ec00000e0272602580840855ce14a00026441e02a1580ec0005a201801d01e0255285e04680ec14a08f0a603a1ad39e1de4f50c92eb2e90d50ba27c01800029429627f1de0002c85664df21d63731889e2ec06023b14645750d1892053e20a600001803a1ad0a607b07c08b08e39e5761e748614e08f4f50c928e0dd31f5120dc1261275130be4f80835110180002675661f258902a1401ad6095b35b50d328e5c614e0005ab5c960519128e5a40d91400002ea2ed0be1030005e4609
]
private def chunks_g0_6 : List Nat := [
0xf38065681fb0ec00037c5782007152a81f40ec00005a3314ab7051e031750c1474108912e41300ce0d73e50a60002a656724d08080214741010125837b1a40410006967967ed3493d610823402b8772af88c02b00002b23314640d04107b08b08e25908026d1a237d13638402b0005290f045d21d0a647410f0ec60725909104137013550d13213650e4141a23ec04100071580648d1f40f32352a837c1d921140f13500008c7f43210ec1391a250e4140ec00044f35d0f000045d21d3e53ec0fe1a10ec00002f1965c24140a60000e40e840e53b13504100006139d23506502b07b08b2a84a80692590804ac21d44f85002b0002ab4a90692aa08c4a80c32de55a21d02b0000411470f081b29104503c02b0180ec02102501d5285e00a603a1ad39e5763c581a14a07b2692674860970a04f50c94ef1563650180004848452431d614a3174cb0450772960d52eb14a0005660a607b45d2672690970a02cf09e2c84df6373190a600026426641e0970a02c80a60530a600026107f0ec03a1ad,
0x3c40ec3920ec0005ba0ec7721420ec00038f1d70ec0002332341cc1460e11a32352361470ec2eb44f45d21d2ec10f06c2db09125e00e0364140f02ee1d35690e100009909a0e113644f45d21d60341402f25b5ec0e10005d55dd28f29a21d02f5ec25b1360001301413813833e213d1300001083e212812937e1350001341373811080000400cd0d14425670e12995c02843ab1a323506c0ba3c12dc2db09125e00e1e425c3781730f00001f25d55dd0411b128f29a21d02f0365ec25f25b25e0910991a31b82ed0c71ae5b30dd8e13df0ec0000412eb44f0cd6030e100011911b37f0a60000c30c45c004100024359a2150e132517802b04102b0000416070ec2342a74a780210137b0632982351472a84a88060f306c4102a60802581a40410006ad7a27f44691943212350a62a74a780210137b1e91474101a40410982580812a606c4ab1760cc04100005505a3314ab7050a631750c6041fe3dc40f8911da3bb0a60002a756704180210137b1a425808021a37a0410003317055ac0ec,
0xad0ae2810ae0002ce4c30020a804322f0f05585dc4dc06b0c00c287a4610c33470d03091e000013e35315807307408b1e41e01580000bb0d02871e50000a80f00a92557451840c41e01a32c80684bf56a03287a34a3470c21e00002ce4c30430aa1e006b2f85dc1e000002902d2741e400025535a30e1e00005181d358b1da00012141304000007c5831a14b95144111d303d03e2ce2da1d701f02414d2c207307413690405005251f06690222744d23202d56c47217e27025609c5265410ba33961961b61c3cd20a4265821df03f00003f04022703e00003d03e22703d0002213c31d703f0402271d70002cb2ce0551d70000a81761d300044613e3530740a815801f02413652a46414a0470432cc06856d0ae0b088b02d4c034a0de0c04711a10001115fb34e1110004310ab0ac28117600013e3530741581580006cc61d1700000a80a913646414a0432cc06856d0ae0b00cb34a1580002c92ca06814a0004063f050413600027b2790ab0a90000a70a80a933e0a800027d27a0ac0f0,
0x2a417e3150d120b1341ca0c90b33cd12b13a3e31ca00030a31033c5816246251d53af89620d1ca57a1ca0001021d536236610c1d500015c18f53d18f0003e53ea3ec13413400001b01c2291fe0004775ea22911100044613e1fe01f0241212c60460460000a81111d30460730740ae2c506121a1e40f088b0682cc22d4f744358a5d458c4ec58e2552425bf58f5d95500460001b41b550124200007c1584bc14a0430aa2c72cc06809c56d0b02703416410c147721a00013e1a11fe00027e27a6cd1e00000a81111d30730740a90ae15826b1e401b0f035a8f62820cb1a100007c46404714a0432cc4c00aa05f0682cf56d0b00cb2c709c2420c33466410c12fb04b43947715800009009403f03f0005ba03f1584b95141d303d03e2ce2da2c20731e41369044728430500522d70540601cc01f44d51f17e2565260ba3480b35f23092553cd20a2025821d25a61ca3b103f00044613e3531a11da07307408b52a0a81e415801f0241210ae0f025533e34a0c21e00471a322d5e357101c42a158,
0x27001b4772a46cd0bc14c22f4710510522d14db0d105e30a0b346229c0ba3cd2091fc3e314c00004f0502d12d64db0580d105347201e30a0b346222629c0ba87e20b20015c54814c0000bd0be8c49042a30460000464b95144111d303d03e2ce14c13c21c2c20730741369041d501f02446a0291e44725261ca51f04f0501fe11117e2565710ba3470b35f23158842553cd1ce13454920612b3e30290002213c31d500005305d05e2d01ca00007c4dd1d701f1d55df1ca44d6cd17e51f05322202902d2a42320513150d130a0b329c0ba49202900004f0581ca29c2a35261110290b36cd0cd42b05330a1ca0001d520d01e02d2a40d124d22f4710512d109c05e4c80b329c0d84921d500004f1ca2d109c33855258162464862564916054918919339a24d0001561603631600002c25262220d81361ca88b44d22f6cd17e05d05e56c0d147101b27009c20b20d0c90b388433958162462511442620d0003374d00605466f81fe38e20d0004c54d35f21d500004f0504282c21361111fe0ba0be,
0xa80a90ae4c00aa23720d24d5584f74ee4ec15d06150056c0af0f043a0d234615d00015d0c10c230a0c30d334615d0004775ea25603227015290827d0c40c730a56d27a0c615d15d0002911bb3d93da15d15d0005593955d929100028030f0680cb56d27d00047102d24145c0570c430f2560002fc0c10c261f24d0000bf0c00a98fd61f0615e330a0c33453460b02370002c506120d2372fb0c10c249a20d00004c04d4254770c10c230a43a0d33462370000bf0c049a55830a43a3453460b020d0002c62ce46407c12105915c1fc00026b2cf01b06b43915c0005d01d31da0153b303d03e2ce2c22370730741369041d501f02446a14c07c15c51f44d2561ca47202d2a45710510522d10bc4db0d130a0b35f229c0ba3cd2091fc3e301500004f0505732d15e605832e1111fe2a45716cd0bc4db32c20d01e22615c30a8941be1c745f45116054918933754473973a5485397511ff15c0000b346229c87e0ba20020b15c54815c00029b5ba4720ba8941c73100d50c987e20057720d000,
0x4e98c403f0912bc3631c315200027601a0328f10bb28003f00006f07007146e5ba35f16101503f15c4b90f507315201500015c0395203530a807427602415290857f17015200003e1da15c00003f07335315c66935803f0004283532c203d15c0000294b913e3530740a827602415290857f17003f0004281da0290290003b303d2c22ce0742761d502402900003f0290a201552a4b944613e3530730741fc04715c01f0241212c506115d04351f4f744358a5d424201500013e15d07c16c15d0000a82565712320ae04c04d4c05d14430aa4ee5040c10c24ec58e57030a32c20d1b550150816c16c00027013e51d04c04d44350415d15d0000a858c0ae4c015d47751b0c230a0ce15d0000bf0c030a4c60c34930b034615d00015d07c26b01b27d25215c06b05942515c00013e25627d0000a80ae4c04d40c10c28f625600058313e15d0432522ca06b0594259025d14434ee50424215d0000a858c4ec58e0ae20d2420af0b028124200058f5bf5d955020d00013e15d15d0000ce0d43461bb,
0x9939001a0328f10bc2818c51c30002ac2a70b50b63d42aa00013e29566935829500042852d1703b303d2950993642a61362ac4f35761790850b55c97cf5ad3a112537d2950002be2c339001901a06422806e2292a60001c31362a601f0242ac4f35761790b529556f5ad1f72950002ac2952aa4c05b25f24752950000b10b54c02aa0005b25bb0b42a70002215e81361d51f21442ac2954c00b55761791855ad2a600027627702d0822cc4720542950004f82534e98c403f0a017e8f68f12771c300046e13e07b07d4b93681700fa0fa00052d03e17000013e0fa6693580fa00042852d3b303d0fa0a329113608517001f02426f0913631c314d6184f60b656f04f0502dd0fa0002c04f82534e98c425601f02425c29100044122105305644701a01c2ee41a0582f052b5be0bb2560001f21521451361700242760913630fa1c314d6184f60b65bb0b349f0d13ce0fa0002c62cb1c31c30005f32211d52cb4e916c5bb0530b322202d52b2f62ff6005961700000b10b64c316c0002c04f8253,
0x36836b0fc0fa00041915c03f0000155f15f31f252d1441451484b951417003d0fa07907a59816703f29107b2aa5271368c430f09939001a0328f10bc2818c50150002a34472a60328f10bb28030f00027641a25c01f05c0914152a600001a01c2772a30002910992a60800811362ac30f5b25c90b40b70d45ec3030de2952210245635e22a32910000530562d22950002910800811362ac29522102430f49f5635e22910000b50b63d430f00006406e2282fb0000b10b24802f80002952f801901a03205422506222605b2282950004721e40820972d205b05c2d32f800027627701b02d0a04720542d72d805b0642282950002c34f82532a60974e91e48c422206429122112f01b1fe22806e29100000a29101901a44705b22829100027741a05c1fe29100029507b2aa4411362c02918c40a32c903f0912bc03f00005644701a01c25f2c900006f07907a2c20811362da3769004802ac0b40b73033d11d229500013e0fa07e07f4b929507b1c32aa0fa0005f151e2ab0004284311368c41c3,
0x3b313603d9042ce4dd13c1d701f0246462911120900a214c1120001120b329c3390d811200033733c0cf11200013e15c03f03707456e3b313603d90418c2ce5ba0b71d501f02422e0f16cd0eb0900942da2550524d40b317e29c0d83cd13420a0370001ca1054d40510520eb1fe0eb0000b346229c3403d20ba0d187e3cd13413113a3e31050002a457132c0bc30a0b346229c0ba87e1343cd2091313e30eb00007c13e15c03f07456e3b313603d90418c2ce5ba4dd35f1d701f02422e0eb0f16cd29110515903705d56c0d10bc4261135a03b61123ae5f254d3420943621071375a603700022201e03736210736510e1133ae5f24c80cf3b40370000900942c20014460372da0660fc01c56c1360b654186929c0370003641051071093690903b40cf0d836215648f10500009c2c20015d644601b0375180794110fc2da0940851d518c14c29100005305e2d123204f2810000500522320fc00044d04f0501110f100036836b0fa0901590eb10b36c5bf39236a0f15c439c3a64070eb000363,
0x36c1b02c80fc00052b24830a0f100027649f0860cd0d65c909c6df0eb0d829b5e22f61f545803500002907107f5f31f252d17014414503d0350993640461362ac5761794f30850b55c97cf5ad3a112537d0290002be2c305e06422e03f01901a2fb22904600025f25a02803f0002a30351362ac4f303f0b50350005b22ac0b757617944c5ad12518527649f0860bd59e03f0002c34f82534e98c444706722e01f22105c41a03528317e2fb0972be0350001d31da15c03f3b313603d0299040852ce1d50242da56f05002900013e15c03f02918c3b313603d9040862ce1d50242da56f0500290008b515c02902900007d07e1d31da15c03f3b313603d56e0379041f21441450b72ce14d1d501f0246185761794f30b30f104629c0d80eb18c0852da1fa59e0370000820865b50eb00003f03707303700013e15c03f03707456e1443b313603d5ba90414c0b764b1d501f0244b864822e1120f16cd0eb0900942da1c10fc15417e3b60f63b703700013e15c2ce5f414c00007c13e15c03f07456e,
0x9020a81b00240fc15c0000fc1c11af0fc0006cd2830b80bc40227b4c00c91c100023227d1b000007c5830085209020a815c0240ae4c00aa0fc1af15c00044100824d4c04b913e0ae1af00061d0fc28389d0fc0009044dd0a85ee19e00023201b14c01f02822d05f2cc08309026c15c0002715d60832c705f2cc14c00027961d0ca2830bf4c00fc00056e13e0af0b049e03700042803702907007b5f31f252d1701441453b303d0fc07f14c0a30991591362ac2a72aa0e70e80850b50b644c5e23061d501f0243d50be26f0a04490290004f825303f01a0244e92218c44472c92c105c15900025c03f03f00052d2a33b31121362ac2a72aa0e757619e1790860b50b644c5253061d502427759e18712538314c0004f82534e98c44472a602422105605c2c111200056e4191364dd0b65bb2a70b30fc0a308514c0241d52cb1120fc00014c27801c5ea2a45e214c00001b4772a45e214c0001cc05305643b01c0f111200003501901a0242211d52cb05305622243b0860f10285d65c90cd56c1af,
0x7c15c0832dc0611b00fc00026c27808e15c0008e613e14a19e08322b2710a914c0281e014c0000c318b4be4ce49a0bf14c00013e0fc0a80fc00007d07e52d52a15c4430f10f10000f51af07458a0f10f100055818c13e03704735f1615d15d42420f10f100013e0f101f0241210a80ae4c015d2cc05f1d314c01b21a0944d50c00c24710f10000830902c506115d15d0002cc1a327d06827401e2411d300007c14c14c0001d30f10190f100058c2790c90cb2834c04d40c11d700013e1d301b0a824a58c4ec58e04c0610a90ae2c74c08cc20d1b50f126b5710940c24d50f100009c13e15808c0ae4c00fa0f11533721b32374714cf0c10f100013e0ae15815800055813e0a22cc0a804a04b05f2c756d0a90ae4390cb09c27d4d509426b1d300052d15c1af15c0000730f51af00052d15c15c00058313e0f50740a80370475eb90215c04351f1af0a21b015c0001b01c16cd17e2831b00002f72f92fc0ce1c100064161d2831b00000900a226c0a200005f0612520902cd1af00058313e15c,
0x81e6555f15f31f214201800800000200800703051801502906f07907a5f35854b951459816717003d03704607b0f11362f82a713e0070001590992a31120f10005835935f11f24061ec52d04601f02460c14315016414522e0fc1362ac13e5b256f0230f117a57b5f24750460002c30fc0670fc0002210f114c04608113613e5b256f01901a2a70b40b73030530562222950975720de2d81db7465e43000460002c341a0460fc0190672c122e2fb22259b04600045d21d2ac13641a8f114c00005805c0f10fc0811362d813e0975b20b40b72953030f10000b50b630613e0004f82530460994e92a38c44470fc00045d2ac13644701a01c25f0f100056e4191360b60b74800370000294b944652d0710f103702900047252d66935803900052d03703700007013e52a0f51af07427603701901a02404718c35f1610fc44358a5d15d42420390370005200392dc0a80612c71d756d3f904a2cc03900003907c5200a80a918b1582833f92c706156c5001e00d203900013e0370470a80fc04314c,
0x6359601668208208624f31d09d26600e44e1200c15ce14500023d03a1ad2538b78278a82490220260fc09d61526601d0f11120002680300820780fc00026600200e17d3041b15c244e56e8312f10dd0f10002435890150a10181470f10920a40fc2601463503dc3a77ca5ac01800009909d48d3524e20a55c10410fc00000226226709909b6ad7a27f44691943210f114660d4e40fc43e6f54860d504608b3503a77ca4820f10005666007c57fe0163241820864101993813821410fc00026000208b6963490f143e6f54874860460d50f10002335660022357c57fe32418206541e17d37e4101990f10000180fc1460f10920a44fd5c170533101800009b0a52630fc00000226209909b6ad4e446902943e6f54860d504608b3503a77ca4820f10004845c217d0460002365851e91db2ad0290000180920a42600992630a54fd5c17053310180000022620996ad26046908b01843e6f54864870d55c217d4840180002360302351db034018000261030092269015000002075006006000002,
0xf10da85a15915c0a54b42b58bf0cb05f4b20d82840fc0000635d82b61590002b72b94b300214c0860fc02702f17d26208b8315c20fc00023d8b71ad1592601581580000840990020da82784e8a824926202a17f15900e2311ae36936415e15900085a0f12fc1590c00cc28d1590003280da0da0002650a515c85a61132615d00057159f18015c0005e53264b105f0d685a28887e3a01590002b72b94b30a50fc00e11208b4370522b605405f22a1580000f10fc02a05f5e52ea2ed8bf0fc00000e17d4b34375c20520d64b61120000f105f0692410335e52ea2ed8bf0fc00022e22a0072300550f10005f10020152690920a40f10210250fc14614c09d26617d01d5c223e41479c79b4e15ac3d05341d00150005f11420020fc09d26601d17d5c223e41479c5ac4e179b3d07981d00fc00011214614c0f101d09d2660f100010d2531ac1450005f100214503a1ad25314c09d26602017d0858275c24144cb1d60f16005960f10002b33500300780822b73541c414c000236422423566006600,
0x14c00007708509909d0da19915900e17d5c20c60d72851590000f111214718b0a55c10c61820c248415900015d15911200026014c14607700000226707701e0210222620992b72b94b308611214614c5a246808b19e3fd6004860d50460460002e987604128719e00023d2494b305806906a0504b683884e87644c0d12871120000020fc14707714611208409926202a02718b0a50fe4b14e250d7a77a63c65333c707700059f5b315c0631802ea2850c41820002b94b300214c0860a517a02702f17d26208b8315c21120000021120840850992672620da81a18b1990a507700e2481821ad8272311ae36936415e0770002335660300c042005505a2f91820001821ad8270770770000bd0be2f119900015c0c20d72880770770002b52ba3523571cd18b0002335660020b90c00c242005505a44a24818044d17f3eb1820002602b72b94214b30940a517a00e43705211208b2b605405f22a1120000f11a31580cd0d129328860059617a0002ea2ed8bf1580000021581460fc085099262027,
0x7820d014f2b71db04b2b90a515d0912621940495666005961590eb1580d000004c04d14f19404a6074e27151f42a90862b514f00009b6ad46915d08b7961592e83d617e2f43b819400026019814615d00008b6967965d53493d62ec3b817e1590002ae4aa08614f15860726314735214f0007a21943b90c40cf2841580000820830972633751180000020d02b74b31db2b90860a517a00e17d1182620912601461980d00006ad4691580cd5c208b83b14619811800058511848d39d0d04e27151f42a841d2b50860502a90d000009b6ad46911826014619811800008b6965853491f11180001db5854b211848d4e27151f40c40d022c0592ec0d000009b6ad5852ad46906d22a22c05911800057410d0160030e260016d0a50185761171183830a400026100226908d26617d37f11711c39f04600000201814568204503c24f0150a10460920a415914c08509909d0da11217d50e0c64b04e150c79c79b3d05341d001500026402115d11222e5d82b605e1120002b32b714c14605405826846b,
0x5f15f31f21425f640057417701581b87724301804607709909b0162af88c34969615d0150002a848d4e21f47150770000160a40996002a86080160000020150d014568204503c24f0771180fc0820830972ba2b518b14726301e4df6374e23181cd4e686f0150000020fc08408509911209d26701e2620fc00011217d37e37f38013d1120005f303014c0fc5a23a80780860a526746801e02226208b11d19e3fd6005665ae0fc00000226911808207809d26617d37f11711c39f1180000fc08409d26617d37e37f38013d11800003014c0910780fc0000460770820830972b518b1472635034df6374fa5904e250d5b95b80770000020770840850990da1991182672620fc14718b0a545d14e07700009d1180a00a55c511800000218b1473011180002b94b30020770860a509117a00e17d11808b2620274213fa14e07700037f11802717f27711800000d37f5c217f27783102f11800024359a1dc0460d00996074e27158061f40f32a837c17f41d25a0850502a90d00000020a4787118535,
0x14c14f0000301595ab5c95de0c21085a186f8911401400005b16df00214f07b0fc14c2ea50328614f0000d014f45f1232ea14f00044919915d0000020d015812314f0992ea1a344c22a0a42f10543b52d90642f214f0000d30d45ec2846165ad0cc15900000212327528614c09514f00e02f83b14f0001ac24f55048c68768a48a1580002ea0f11a314f00000e02f26b14e0005dd2840a42f10d50db5be14c0000810d32846167455ad12300032f3b90ca1623603613b81001000005e56092ef1180000580692341120000412840d35c30fc0005b25cf0d00000995b100201804607b5030772ed0a428428a83a0460000dd5c30a400025504128407700000201807b04647b0912db0e11eb1a323505a04600004100718104600000247e25e00e01808b47b0c919d2552ed1a32391ca0180005dd47d0d52842f15c30dd01800025747f00225d07b09125b00e4810d30dd2f13b956d1472ed57d11f12301608c50d47c5b95b85904fa50301600037e38150f0d913331b0d63e5016000002008006,
0x2935b545d0160004f800803a1ac55004601600800025500207707b2840c325e00e2880770000800816f000214f0821811996ef5ec5e244021d2f10bb2ef19808c0973f91c21d00dd28e2960c914f0002730300dc86f02a28f1d000059f5b25ca19e19e0000d400717a07b59f5b25ca0dc49d19e1c20001581811981b02ea5ab5de6052842e927f2ef0530d61fb55144a00e1c22853b90e40de3bc1810000071af2840c428a2ef0d20c90ca5a15ad2f24d92181b00000cf0d12ef1af0000cc00759e6121ab19e00019422a05f0692d31980000540582d319400008c0975b16df00214e07b17a2ea50328621e2845ca5db3b52f10dd18100017a0d31bb17a00059f5ca0c35d559e5c213a17a00000227517a2ea45f28615909514e0f11ca05f44a0c50d52f148b2ef0d814e0005dd1595ac5db0dc5ad5bb0d713159e15900017a0952db14e0f10691810ce0d328817a0005ca2730070c42ef8930d11810001590d31bb17a00059f5ca0075d559e6121ab15900000215d15814f1405c30d007b28a,
0x29656b0b83302381ca0552ee2d05d81d600025c0e10e10002ed2f10bc2f20600642d913000013083a28e21d33029913502e0333e50e150c12b13137f0e10000302962a256b0361ae21d57b33023823d8e55561a920737f13000012c1bb07b04128e1300990b829933018100e02e1d312c00025f25803327402c0e118100025b25700e0911301810a31300000d35c31bb00056e1bb1b157159f57e2171810002db25556e1b10692d957e21638321713000000225d25e00e0992550fe02e18128e0b83301d308b50c56704614719c0ba5551303ec1aa38112c12c00050f1fd2f056a20119c3ec19c00025c0300330e13175670ce5691ca0552351d30000930302db0e11123e123a0e10000c435a03004108b5a43300460361472a24790ca5ad12d55537b1a41810002362381ca04600000819915d09a31e0ba0bb0162ed2f20600642d901600057325500219931e5131420160ba0bb0c425825e09113056d14755501600000e0fe01628e0b80b931e5130ba1303f21aa38138313d0160000c30c4,
0x3835121080dd56d1472ed5034fa5905b83bc0160000e12990c80cc1682a513413137b08e1a925c1080000bf0dc0302960e10006371184df19803a2d311201600000801607b03f0e131850d10812912c0a42ed0d950f19b20356a0080000301d70bf0c01350ca3ec1a92a212c00037f3831331290000410fc1bb1991d721d13529937c1a83e23ec1310e100000225e25900e02e0fe5ab5c910819538112919186f3ef0c80ca49701600000801619912c0e107b19c0991300a41810080000021301d70b80ba31a50f33013418100e25c1da1dc2a283a1122db09150c12d37f12b1810001a91ab3831dc0002d92ef2f00300d55d80362a21da00025f1811300ba2a51341a937f38313a18100025b25700e09125f19c0a31da0a42ed2f10bc56d1472f23bc3c11cd19c0001d721d4a35111083e51a837f38313a1da00028e0302965dd1d70002db1300a419c19c00056e0691b12d957e21638321719c00000225d25e00e0991300ba0a40e108b1d628e0b850c56729919c0e10000c903081b479036,
0x1230dd2752f11592ed5e245f28612300048b00749b5dd12300015d12307b0fc1350fc0000020d012313508b14c0a42f12ed45f3b55db7455ad17f2871230002840027455ad19d17f74628714c00000714c11a0a42ed2861f54581350002840075dd28a11a00000211a00e18038351217f25c07b01613338112d13d25a02e37b5e408e31850d1681913e286f01600025f00217f25e07b38311a37f11a00000e18038138317f12d25c08b37b13300014f00801610818107b19812903f13531850d13327f2ef1902f019b1342192db2d30a35111375120dd2f22050080000bd0d65c247c47d1901900000bc03086f4f83b519b1ac5533b915e19b0001d70e10c01331a82990c82a51a91341330001af13513500019419803a1122342d305f19800008f0a025718100035c35e3611041040001d745d21d13313d1a86092a51a93ea1350003ec0071311a93e22a283a13300037c1291290002db03033011223a3e106c2ec12c00008c09725710800000225d25e00e0970a025902e01631850d5b9195,
0x3356a0541b81e80554601ea1231fd3ef1aa3973915c47e30770003aa3f11aa13a3fe1230001a83ef3f313111a00005a0301eb2351a31170001464570fc0000ba0bb33004614717c5550d00000301d711a45d21d3300a61300ba31a31e1da1122db0931d629902e0160368e70d556c14617b55401600010f0fe04102e01614717c1d331e0ba5550a60002362381a305323401600000801608008114e0fc0d007b1d71170821980a60080005c315d1401170000d008219811728e27f1af31850d2ef5411235111375120dd2ed36f0d00000db03086f3b556b1ae1913e657b11912300019f6052ef1b05e21170000300a61d712911727f1af2ef5ab5c95de0d65be0db86f3b53fc1910a600015d0d01400d00006df0fc08208c0973f912307b1d717a14f5ce5db5d50fc0000301d00dd2ed2f145f3b514f00045d21d5ec14e00000100227519e1230952db14f0d30dd2f156d5e214e03603a2ed1eb0632d005a43312300056e0071b189357e5ad21614f0000ce0d30d447628819914c00000717a,
0x412a21a302f2332ee05c07700029912c03311700056e1b11ea57e11200025c25b0300993300771300ba31a0a62db2dc0912580fe1470362a20fc56c0d507700023884605e2ee0fe0001122d92f005c2338461470fc0a60000fe0410a603325809112c07700000201825d25e00e01625902e07711518119811827f3183190ca0dc2ef2f00d511708e09e2db56705c0160008c04f81ac12300056938b47d1992f00560672ec1172d32c403a1ac1e639c1042341b11ea1233bd55620a5791c91170000f710240b3a612300006c0074181ac1041e21e33c21170000a42f10d50db29d14717c55511500013121d29929e0c507700000756b1ae1e857b0180000970990ec0160a41bb1304f81ac8c001600001613108b4bd45d0773300181300ba1d629902e1150160000300461d60362995671471170fc56c4368a403356a11a0542ee2351e80562391ea1231fd3ef1aa3983ac11511500028e2930302960c51310000020fe0ec07702e1990d05b30ce0d433004603614717c0fc424555117479436,
0xd00d00002ef2f10ba1400000c30c45dd0301af2f05695be0a34633300561ae1e82341b11ea5610d00000d05c90a600e25809119813029903356a0ba2f22ed4300640a60000ca86c0302a202f61323305605c2d41300002db0303301170ca86c05c2a202f23312c0000300a60a35be12c13009119814029903356a0ba2f10d52a256d0360a600021e19f00756a0332a20362701400005db0300c80ca2a203613057002e3341ac1041743c21731300001401594172c413013000004b1ac56a1041743bf1691590000645d82ee14000006a37486c1420564151ac1041e21e33c213000025809119812c29903342b43056a0ba2ed05e12c0000c886c56a0332701470fc61323305605c2d412c0000303301300ba5c00a62db2dc0912580fe1470360fc2a256c0d50a60000411182995be0a31170912580d000e0d00000cd0ce2f15b30ba1180001170915ca25802e0ce5c00d00d00001080770a41bb13009925709156d14717c5550770000021d71120990b807700e25f2583300912db1eb11783a,
0x15d1bb5c51356df5de01600012319901607b07703f00f0a60bc1100d13180d91060c80dd0a41811982f01592332340fc10200e57102756806300f00003a16611000042c1101d20d01021e32db0a33bb27017310200003a39e11700042c0071d20d01741e32db0a384403327011000035e3710e40d00002ed2f20600642f00c809156d14717c5550c80000c82bd2c405c0c80001ac1e639c1040f710253a3a60c80002f11400a41981810a600000f1d70b80a61811981400d05c90c800e12c0a36030d52a213029903302f23b03a3fa00f00038b0300c82991170330a35be0d511a2a211003656d0ba10617410438d7af3981aa3f31ab0c80001102ee2f02f30ba56d0640fc2471100001591101100000c80ca86c0301062a21741040e41ac4171d23710c80003bd3bf3c21061060003510301100a32332a20fc5d841b1ac2701041743c217311000005605c2d41590002db25f03033005c81b23311719f0fc5d841b1ac1041e33c23bf1101100001470fc0fc0000cd5bb5be0a311712c8df033,
0x45502128f2ed86e5c95035b11030005d50163b80c803f10415b01600008c0970305ca25b01d0d328f0c80005c30071bb0d728647d01d0160005f11642430300e12960db2f10c92eb16300f0000081772920ec00f08008114e01607b0180c812010f1991310e41ac38d7af12c1350821981af1033ee1682e93ed1fb0080000a41bb2ea2f21301350005505c41310003bc3c11cd13000008b0955db0c50c90ca2f22730d32ea1ca2f930204f12c0000db0dc2f14800dd12000028e13111200e0c50c90ca2f12730db5e25ce1582f244c1b11ea0c80a611a30230c04f0c800005529511a00022b0512331200fc0c800009509783b7460fc4551ad1e729025555f0a60001d70160820a65be5ce5d50d65db2f108c0d81982ef0160000020770c86df3f90a60bc4042f14050dd5b214f1af86f02a03310222a3e12300a600005f06922d1020001580a60a60005de1981af0c80006df3f900214f0d31af2730dc86f02a03315f00e0f105f06922d0a600000719915811d3e144b0dc5bb2730d7077000,
0x4cb13514755518d1a437b1350001f22430302a256b0250262381ae05513525971d0fe2ec06c41a1ac36035b1620fe0000c359908e09e0fe2d00fe00008b0950972d004671d0fe1181350004f82885651ac28a19d0d53b82eb4685a25944fc50c5aa5a811700000216611729683a1351991102a516903f12988703f0004f81351ac3b81030d60d72eb3175a246813500000245d1172a51352a283a16903f12988711700016908c0985db1690001690d52eb2f11400ba4685a25a45ac1fd1690005be5c05c209a0ba2f216900e18a25f12f0225ac1732db09116900056925c0221691732db2dc2090933835ac18e16900006a06c03023a17300057259e20a16900002002625c1660004f847f5651ac28a57583a5e13b81030d50e009903f10415b1350004ea47d15710300056c57c1460e00004bd00200f1200c807b25d47e0bb0bc2f10a429401e0972590c80002430e00c80a41032f103a0bc4f80c800003003f02229486e0cf5c90e00000970020c825b00e01d28f0e00c30c80000300a41bb,
0x4385ca1732ec6d633345b13000056a0a41bb2f22ed0601170005c92730d31060000072a049756b0250260a01ae57b56d0dd59f19543837c21110000057300216612d02210012910317f18e2a083a50c5a246813b55115b2eb0d11060d00fd0d00000cf0d95c91030006df0fe5dd1691000000072a00ba0cf53245f2ed0fe0004f800203a1ac01607b12f00e47e25d0242591000d10d32f10c92eb32d5a246801600008b0950970a41bb2f22ed1ca2381471300240002434f816612d02203b0165dd3b81030d52f10dd2eb46832d5a20160000245f14310161172a03b80cf0d932f6df0fe01600025f25c00e12d00002202415b4ed0d92a01170000020fe00e01d25f8a76170fe00047d25b0070970c323e0a445f2ed0fe00045d01601600000203f07b12f00e25d1171991100fe12d25902e71d2a50252380c50d51402eb0550564182f304b03f00008b09509713313550c5aa12d0d556c1462eb4685944fc5a83ba12d00029e71d04618d1475550ba50f12d3831aa3e83ec12b12d0000c962b,
0x18e18939309a00025b00709a01d25d0a32db2dc0915ca0d30dd2f25680640fe00009809a2dc0a41bb2f22ed06409a0000070fe2a06df1030d00000b80bb0301202940c80000021120c803f1100460d007b12f25902e71d2a50250d523d14617b5540460005dd16612d0222a513510013b0d00a02db0d00000a311602e12f13b0005be5db0d55a22eb4681350000073ab5be5db5a24684141160000970990d007b08b12f00e04602e71d0d52a502523d0e017b04600003004602514717c0fc2a556c0d511623523c1a30460001ae1e81350e338d40a7af1163971aa3fe3ff13911600053c5c41350000301732ec86b10000016612d0222a50d00ba2f20e11732dc06423614717c5550d000002c02e2740e10005c00d54980e017b0d000000701807b2a21660c80000b80bc0300e12f12731400d42965c90990c92eb4d705803f0000020c803f0161991100d007b12f00e25d02410310625901e1170a01000ca13350d31909e1955120dd2f22db1730160000d11af2eb19413300002502656d0dd,
0xbc19915d08251309e5720d02eb1590d000003009a83c5130d00a41bb28f1686ad2ed1f66ab0fe00008209e5720fe0972780d00d000003012910621955e1de0214380fe00008c6df1c214f0d000002002502626f09e00016443100709a80f0014680035a238931750c80c0d328601e38a2940d94e11635d709a0002e92eb0070d11ac3b83b93b515609a00000229600f1770ec11209e5ce1991581310e244c1b11ea55f1e709a07b5dd13500f0000db0dc2730d45c909956c0e017b09e00000f02407b5ce19909e00f00009a03a09e5db5a22e946809e0000c50c90302932f201d02004f0512dc5d209e0000020465db1355a246808b2eb0d529301d02026d09a0000c50c900229345500e01d02002127526d2720970460005f11642435dd1350db0dc2eb1630240000020161770ec12319904609a07b12f00e25d01812011002410625901e0ca02e1150a013313031909e2db10001600017714216612d0220c81100d05dd13510009a1030fe1170a02d42db1162d305e2c41ac1e610415b551,
0x83b0fc45503a44c1b11ea0a601800051051101631801808224e0160004d94da21801800000d00e08b83b1ef02f0972750160000d40db3076051ad8cc7465091461473d500f00000801608008114e00f01812010f19907702417715812c1060ca3165a24682e90080005dd13507700051102407b0773165a208b4682eb2ec0d150d1375120dd2052ed0240000c50c90ca03051010608b2502751ef09707700009a1770ec01807b07732019983c1583165a246811d0180000020770d00bb0bc15d0822f10dd29409e01e02102257226f00e57146f0770000301581310e20e344b1ae1e855c1e70d00d15de28f2ea5b12975af0d000045455417b0d00005741505d50301361990151580770824731bb0d728f5bb01e86e0770008100300d007b56b09a1ae32051157b13f3835100cc13731608b37c09a00003009a51349d0250fe51249c1ab09a0000d30dd5095de2ed6df1f54580fe00000719909a0cb0cc2f11060d16ad2862ed1f66ab09a0000d031c32083c0d63165a24682eb0d00000fe,
0x50a2b38772e72e304404600000200603a2962df06d06e2bb1b600e2dd0a12a48e22590922208841d81b70060000c35e703050a2b48772e72e304403a0008ca15100200f0b80bc3290be02402b3230c929401e02225a5060205721b22b187741a01800000d2b30185fd00d00008c0401424e437514686302227602b0000900a10303230c929429601e0210220dd0164b38770183858dd2410240002bc2d104804b30501800024c00d2362415cc01600032a32b0be00f0000b80bc24c5180303290030be29401e5ff39d2b446b87700d00006f07907a0025f16cb7b37fa1f214202b81b42704503c0082f860449900e48052907b0b40b725e08008129600d01d0202754ff26d08b09727202102256f5f714600f4760de5db62b4cb04603a1ad2d004f57030d5a90e05e244c1b13d115736d1d10080005091e50de5b500f00000d28e0c900f01611201847830731303a1ad1e704f57030d4da08227202a4ad22a1b11ea55f00d00001802403a1ad1e744c1b11ea55f0180003024550fc11a233024,
0x6f78402de06e0645720112b65060200a600003009b0b80bb29401e02256f39d87728f25a5060205722ba03a2df06e03a00052203009b2de2e80665e750a2b12e41b601d0208a309b00006203039d01d14950609b00003009a0250262961660960b856f54340327625a01e02c1735700480000020060482b98771b601d02009a0b72e70442e340c23e4d60be49d0924c40060008e703009a0000020480b709a09b0be4da04c39d04601d1b604800052203004647a1b601d02023006b2de29a03a09b0000880b80bb0bc24300207229629401e02102256d0be39d28f2ba8f88771b600e2e703a40109b0a12a42201d88841b709a0000302968e70200b80b96200465220480000020060770480b78771b601d02047a2e706e0442e343b09b23e2de0640fb00600004604a04e0f40902b80770002b100704609209b25d0460000302968e70200b934d5060a162004604a5222b70480002b12b20070925002590460000b80bb0bc0022960b729401e02228f00639d0462df0422fd0060000c35e7030,
0x25d0180000720020750310760786f774138f0114fe1214eb4bb1220170186040060b301f20803a8774a000e0205ef2e35721b204423100600000203a0420b70460bb0bc34b0c927c2df81f2fd39d2ba2bb06e03a00009b0a604600085500203a29300e01d0205728ee1b22b150725a4130225a514237516d34f3d783e3e717d4661461965360420000b20b809b0a603a00000201f03a0b78772e30442e701f00004607720403a00000203a0423f58771b600e01d0202e30442e70b261423104801f4a45728ee0a125909204923c2354912a11cb05f24502224a34f1c62207d73967da01f00001f0bd0be56c10a4348990210924c48c25a90e019201f0000bc0d40480be8ee49104800050910a0300218990480002b907704200003003a29301d02039d0428772512e303a0002ba0770420000b20b80b95430304035220463f547a23c03a0000020060480b720803a0d02b35a35a58400420a60b80bc2fd0060000028774a000e01d02056f02253229f0d00002b32b985551803050701508a5a5,
0xd00000820a50360a10003493316967054e150c80a0df09b00023404803609b8bf4786670b944f0c50a10a62331463c01473071db4aa2900c403600006154a4500cf2350653020682e20a600029317d3e73fb11c0a100004604947a60e0d34696ad6074e209b0005310497bb07728717f3b93d73e40490000d11af2eb1db0c92f107700006154a39d2352b004d0652e92ea1a02e30698500490000020368bf4786670b944f28f4530c60c44aa0680692e330706503600000228a2867151f415f0cf0d31804aa50f1db3eb2360361c50912750360000020420494783274e41460bb4ac56c39d04200004604947a60e0d34696ad6074e20490000492b74b305f0690d12e004900006158539d2b04b504d0db3270cf2ea04900054a03a6670420b928f2967151f460e04200087687c0c044f0480002840c50ca28800e17d3e717f28728c24e0460005e25853274b30bb4b539d04200000728a2860cf0d132703a00010d2531450e42430183570f21bc2b01bd35510848d35201f0000a5007257091,
0x2ea5035b14e21cd07700057e28811c17d3e70df00000244b1ae0de2338278a844d22b00e02e17f26c09157b1198793e71840de00002702c26c09187957b11911b1843e70de0000020d72b94b40c90cb4b651328a2860c315f00e1af05f2b509544a50e20a0d70000820a60c90ca2f10460db0774b55112ed28717f3e42050d700000728a2860c40eb0cb0d12f10a600024359a2153251781e100209b2340a10494788ca00f0b844f0680c950529838c56d1db2e50a100054a00f28f2942960c37157cf0d41f41b90d747a0de0a639d2333050681463be2361473573523f916a0680002b02ba3a50de0004aa8bf0680a615d0a60000cc87611e3c92361463be1473523573f916a0d70000d00d70de04947a60e3864696ad0490002840020c50c932a28850500e17d3e717f38c28c0de0000ca0dc44f4760c00d700000228a2867157cf8061f41b90f315f00e0cf0d10d31802353e90d02331463be0d71ed40f0e63f741011f0d00002eb2ef1d420c7ca8023a710140e0d700006506b2b01ee04d,
0xdd28500e02e3f92b50530542ef0d544a0d500000228a44b0dd1ae28b00e02e8792b518b0540e41af3ca1624e20d90000580d60d92840e244d17f0fc0d30dd2ea2f10530d52f90d60003eb2851800fc0000e00530562ea0410962b60d900000228a44b0550ec0d944d17f2f90fb2ea0545034b25b10d82f10d63190d60000d30023eb15f1800fb0000d93a000205450f2ea0d31fd15f1803e30d90008762f90c30c62ea5035b13260ec0000024ad0de4b40ec0c92840d80dd28500e18044a0d52ef3e33e91fd0de00000228a2860d80dd15f00e1801af44a0c33e91fd3e30ec0000820de0580460e00e22f944d17f0d52f10dd2851803eb0de0000d90dc3a04b55a15a420e0e20000c50ca2f90e000005805c2b80580000020a628a28615f0cf0d31801af50f1fd3e30de00022a0021b107747819915d0822eb2f13201400b80ba05f0c92b53f929402a0331020770002e90020d70774b42fe0c70c928a31e0dd28b02e3f92b53196374df0770000820a58760de0c50c92f10df0db4b54e6077
]
private def chunks_g0_7 : List Nat := [
0x5226b50bb0240008ad41a02606e57201f0004b678900200d7881b25352b162e41314256242d4e77820162b94b30bc06e2c42de1df1e34e58bf09806c41808d1040160000661dd3560e61143611e336083f0160008ca15100200f0b80bc32902402b3230c929629401e0210220dd25a09700d0164b387743800d00008908a0020065f16cb7b37fa5f31f25f614240057417701f6823ad0a181b04503c24f0330964684cb33d5a262b54746d4e15ac6a746c00600000209647819915d0822eb2f13202ba1400b80ba0c906006a29446b0960002e900209601d01e0d50cc19d0d12f10c90a50960000cc03086f4760cc0002ea5033de5b17614e250d5377673dd0d50000c30fb17f2890a50000770c50c90ca2f14b40a50db4b551131c0960d50d12ea50d20509600056e0df1b10d50000070a62ba4b428a44b2860c40cb06c1af06022d46b0262a00770000020770d547819915d0822f13204b64e705c1400b80ba0541c82b508c3f94e10c929402a03322d0330000de0d60824b40d90c92840d8,
0x3011200025d00710a00060f03010800048e00710600049c00710400056b0071030002960301020004530300fe0004970070fc0002940300fb0002a00070e20002a20070df00049d0070d90004860300d60002860070cc00028b0070a500044b0070a100028a00709600083100708a00060403004e00086f03004000029a00703b00000202450703b2b904004a04e2bb2b708c0902082b65720208358400640240002b100203306d06e8272bb2300642b206c08c2e05b44fb25550b4560b957202622d04000003b03304c04d2bb03b00082703003b2ba06206b39d01e50b2b54fb5b482c03b00006d06e0302bb06b23c03b00084041b00e8350330002b10f402400000200d0872080168770335744e70242db2dc85e02057201f1b201f00004003b04d5720240250264380240002c441a02617f1f05721dd3983ac4e40bc5e10400001420020332db2dc85e01f0205721b203300002403304d5720250264380330002c441a00202202604404781b85e01d04023006b8a64f986f2e403300001f,
0x71ab0003940071aa0004ad0071a90000305291a80000302fa1a400004500704500038c0301a000059700719f0004a003019e00039d00719d00029803007500003100703100007500701700000201700200000201401400000201101100007803007800007603007600020803019c0001b203019b00014903014900015f00715f00025100719800061e00719500041200719200047900719100069a00719000051a00718d00051600718b00051858b18400086b00717d00024600717c00023a03017a00024500717800088200717400024000716d00022c00716a00082600716900023100716800027200716300043400716200043300715b00087d00715800049600715100026d00714f00025900713f00025e00713b00084400713700049903013500081b0301330008a500713100043200713000023000712c00087703012900081e0301230004e925312000041800711f0005d703011e00042003011d00086500711c00061000711b0005d200711900049b007117000275007115000269,
0x4404785e01d82012c0330bc8a62e406406b2db06e4700d12e103300032332913703300004001604e03319b5720250261742b94a10ba6b50160002b15071495a516612d03302257206e2b906503300008b08d14950013f14900004004e06d19b1742b32b908e16604a6b50ba2b70983440b327f09a0400005220bc34c0b783565a0204701740002b108e5075a516612d0330220652b906d06e4700b734c0bc2de0642e10d106d0001b70650520662c11732de0b80bb0bc34c4750694520650000652c117406b2e88320bc34b34c0694700dd06500005d0652b52e166316a4b74af06500006d06e12c06b4700b72e834c0bc1b700003c1b619b5220bb0bc3296b53270982b55000614d202202604034c0dd4700400002b108e62e41314256212d0221b62de06219d01d2b250b4170664fb5b42e11b60000bc8634e41461b60002b32b94b308e0bc62e56233016612d0222de1732dc06d06e0644700d12e103c00003c0070070004140071b200023e0071b00003b50071af0001c00071ac0003ab,
0x13b09202b0330bd03a2e72d00b42e31980020000442e30b40c634003a00057204d2d00442e308a1b04c403300041b0442e30b408a1b034002b00019c01404e02b19b17403312919e01d0202dc0400442e30140002040f402417404a6b508e0ba2b734b08c3443430cd03300002b12919e01d0202c40440402e302b00002406d02b0008ca00d01419b6b52e620404b1292e80b80bc32932702b3230c90fb02102243801400001412903301400003c1b601400008008701f0140100170310766f70110100005f31f25895f61424001ab5fb10d0e30e40101814e403a3540f20db3c10a42840c90100000170310110110002431210170310140760140000165f31f25f614240014501f0000170310780160002434fe4bb12201703101419c01612901f04e19e01d0200402e30442dc1980140000b408a34c04000001f03319b0402db2dc04785e02004a4708f501f00004c5225181214bb0b80bb0bc83201504a08932932709801f2d305d5002d44d20220fb08e0c93230400002c441a030022026,
0x2ba4b40160244781994e75134b60141400602b508c1c820137b4e10c91020dd15c21b00d0000de0d56374df2b508c3f902e15f0c92840dd31702400022a2fe4b65130164780142eb0c91020dd51215c21b0160002e90c90d70d50960dd51218015f01600015d00d0580de0d563700e44c2841824df04114c0ec0562b674600d0000cf0d35b300e0002e922a1820d70d514c00e22b82702723300d00000213304500701601f0815f16825f31f25f614224f57417702400d08215d2e987602b0c60cb2f103303a03c5b25ad17f28901d61628700200003c2b308b08d11c01e14f03c00009d11901e15803c00031c0410d51af03a00002002502629c03300056410f0eb0c40c70032f10d50db0a602b0002ba4b400d00d0004684cb32e5a262b3f85384e150c7553f402400000600d0142e90c90cb3200c15121800a500d0000b800f01400000d2e90c70c90770fb01e00d0000ba5e22eb14006006a0c90fb46b00d0002434fe1214bb12207201703107600201408800d04e02412919e00e01d020,
0x5447201d0110dd03f01600000d0932bd01401622212e0634190a022e02027e0c41bb2800214450c909a00d00001d01e0100110a00160002eb5db0bc01400025b10a07b01100000f2f100e0640bc2f20100000ba0c98c516607b0fc00f0002ed2f10bc1bb11851c00e0005ce5e24490020a00b80bb2eb2f114011e4190c906941a0220fb00d00008113614e04e1081a801d02007b5b24720b745611511914f0971a300600051801500601000200d01f38f00e0170310766f70110020005f168f78e7e85f31f25895f61425952131754005fb25357409b10d0e30e423400f7963d600e3574e51bc1ac0c909618359f48118000e00008f09300e00e00056725818080237b10100f0000480d004600e3227f428717f3213e400e0000720816825f168f78e7e85f31f25f61423ad57417700d58959521317549009b2340160495e28ca00f01444f0680c950507515c1a000d0000820480360420996070da4e27158061f40f302914737d4101415120c244f1a511904101600013304500724f00d082,
0x60002434b95144110450074e300652c12019900d00f4684cb5a262b0100395ca1ab0530541400bc6010140984d202613f07b44705c2c10060002d91a306423902030e08a01400001d01e0144470562800bb41707b28312f02e0100000100162221ab2db00f83806c17302212c4d21a300f00001e0142808c50bb28302e2f212f0a32db17301600002502625f41a02e17322801400000e22200f8380642bd2c409111f06c01000001d01e0110a00108381732c441a0268c506400e00e00001600d01f02422200f2eb0140bc08e1661b25be00d0000294450c900f02b02225a08c0972bd41906300f0008c574402605f41925a09702b0000ba62b4280a400f01e0215b54cb09a02047216608e23805e2bd00f00002102527e0c428002900001d01e1232430244b92800bb44728302e41b12f07b41706702400002502625f41a02e17343902400000f0102c42f10bc1732f20100005ce5e24490b82eb2f11400c91020c801e02222205f41909725a01f0004684cb0085a262b5ca5db0bc2f1140,
0x84e1360b816644700807f2cb06606742116802d0a344460327e0cd00800000827e22200d00e05605c2c10080000b14e95965bb0b30a101000006f07907a5f358700600600022300200f0001f22434b951441117003d4e300652c84e12011f07b16644700803927e00f00d00e05c41a02205417a0060002ec00e06200e0000b80d44800fe0dc00f0002eb8380600640d223b2bd11602209127600e0000c35dd04111b6170fe6034d200d00001d02d5d841b00800008008113614e0fe13e0b35b22a707b0b730300622205d4540db5ec85a02011914f08b1ca00600001d01e02d61516806728916202600600000211e1235f31f20060155870080020002430304b95144110450074e35666000085271360b80b900d07c07f52801d02011203942305f1404f208a0912cf6030a300800000d22200e0210250298c52f20641002c400d0000301a450200e00012301024304500e00f02400d0000b10b25304282ac13501d02007c07f5964234725bb0b306311b0a12fc2f505a00800007a008587006,
0x8114e0011360105e20140e50e730714622513786908256c2aa2fd09519401400024300100d01d5140390100100005e23070ba1372fd3053cc3d31c401400000200100822700e4f81204451990ba01422401607b1668c502225f01b22800c0bc06014000e00010a13b13f00200101c09700c5b327e0d40160000b800600100c8f125f01500001e02c0012288c574402641a06a01400008008159c5f15f31431501641f224362214e0020010081464061ec13660c14400e2240105e23070ba30505f03702317b17955d00e00019200800d0205b22a70b707b44c11911514f1a309701000001d02c00100d2285e23070ba0be44908230506006a4380262780972d300e0001920084800b40b728800d00051800100800000100600100000200300900a51800600837458700d07007100e0100060000a80100ae0d601000000318400d00000807007100e00d0f50080000a70aa33201000007307426a00e0004b951441103d4e311d00d0005f32434b951441117003d4e356660011d07b07d010527,
0x44701a01c25f00d00000316603e2834470bb01601f27e2800220663900d42c05b309701600000601901b25f02300000600122744406e0bc41b00c01f00001d02d41741b06701600008100314e00600842813613e5b22a70b40b707b30300e02d16805e0671622a30952d201500000600147205e15b01c11914f08b1ca00e0000451aa00200100e22100d4f81201990144440bc00c8f125f00d0001460020010142220541400bc00c8f125f01400002702c0020080150f101607b13b00c0bb0bc2f101401400025c41700600105601a44701600011f13b00205a01c2c400c0630bc2ef3d32bf3f90a41c41913cc01400008008114e00200113600d0145e230756c0ba0be5ec4490823050542221940952a70b53f901b3e102a2ff0d45f500d00019200800d5b22a70b40b707b2840960c93021a974611a00d0000010145e23070ba0be44908230505422202c1943f901400019200800d0274801a90b40b72840963020c901400000200100e0210250144f81201992800bb00c8f125f00e000080,
0x18859e0290be0330b31031ae4f301600008108508600618c01500000200d01502b0103fd60057617901f59e1251885ad0b50b60df01000019200801007c07f5bb0b40240100005b22ac2a70010080100160b40b707b2210962842880c93021a911a02883b01000000200800d07d07e11590402959660057617918801f59e02b00000200d5ea0b20b756e1b14f602900019200200d5bb0b34775ea0a111527808409c2cf5c90cd0914d72c505a0240002ac00200100d01657622117902401f59e1251273830160002ac1925b20b40b72840962880270c91a930202400000200d0162ac01057601f17959e1251273830160000bd0be30701f0004f82ac1920020010105b22a70b40b757644c1795ad28801d0202221241251193840831a301000000200800d07d07e11502002690401659660057617918859e0bd0be3070160002890060b45ea0160000810850862cf01500000600100806f07907a5985f31f252d1441674b951400d00900a17003d0150234f812011f07b8c40161cc2c92c105c,
0x14775ea0112fc04f0501110140000510520012290110005f31f200200100800d1440104f801612019901414d1d561857617901f01807f41901101d02022244705041a8f10bc14005f0100001100080bb0dc02407b03601800000200100800d0180b80bb0bc2f11404445764c117901407f41901105f0272220140004f80451aa0010230dc02409d0362210140140001660020010df0e201e02225f18759f6010360005b20d40dd5c903909902300000200100800d00c8f102307c07f41910a0110365be09c0a325a2cf01801d01800000100d0360182212ca1590531a902752b2ee03600001d02000147208a05f14003600025f00600102301a28302300000807d07e10a01600000200100800d1364e901014d1d561857617901601f0b50b619202403907b07f0370df03608609e01000056e00d1b14f603900002902b03003700059e0df0021880360000be19a0300000e50e72aa02b0000e60e82aa02900010300d1ae4f30240005ad0061f718556f01f00000200800d07d07e015904115,
0x10954904100030831100d05f0600c91032072d109c39b04100008a1b04c40400004d656d00d08a3454cc08309c42610e15a36236636910b03f00001d01e47603a4d656d03c0cd03f15615a3673b00fd03c00000d36253d1071895a603f0003454944cc00d08309c0d14c942610e15a36236636910b03c0000ba13700d0e20b38840ef1095bf6886c73cd40812813239903a00000200103902002501c43557105122802c22205e06322e0390000721150010941ff5380182220361ca02402e0ba30c30d04f03900008a1b03400360003cd00d18a53d1573b13b20ff02e00022e00205f0631a30834d857108a01b57004f22f02230c0ba45e02400001d01e0180ba1373400e20b33cd0230d12a50e108334101800013412b13913a3a40230004d60180b302302e0e10835710514da0180005e50112d017d30c30b1ca02300010310411702e0d10112d032e17d05553982e22f0180002b900100d0140b20b40b756e4dd09607c28801d02011509422205f3360c956d0211ca2f9050226016000006,
0x7513f67553634ef1374f511354e1261273ec0180000010362221ca02404630c30d04f0240000ba00d3cd18a0230460d11913360460004d856c1961f93a40460002b900200d07c4dd03902518843554f16e36c4f40bc1143ec12654e03900011500d0940fa03901e0460bc4d63d21370390005ba00d0464f51135a01261273ec0460000ba13700d0e20b33353364ef4f10d10fd20b04600000100d04122233a4f10390bc3d24f40c910b4f303900000d03f0ba0391573624ef10b0c94f303900008a1b000d3350410004945693cd62200200d05305e3394f10832021c927154990204f0d131105f2d10390000b20b82b974000200153f74303907c04102002502601c43556d0ba42c04602c22804f0515eb0260001a900122205e4711680420b304609009434804600000d0460cd20b13418f04600030831105f0c328110609c0460003cd00d2075401cf1d93b20420004761150010940fa03c22203f0ba03a02143504102e7661b011388404100042c05305e0404943cd2020410d103b0c9884,
0x2270010820004c300d08100022900108000022800107d0002cc00d07b0002cb00d07a00007b00807900007000807000007d00807800033800d07700033a00d0760002ca00d0750002c800d0720002c600d06f0002ce00d06e00044400106d00043100106c00027a00106b00027900106a00033b00d06800057600d06500033600d06300033900d06200033700d05c00033c00d05a0002830010580004470010560001440060550004f100d05300036c00d04e00036700d04d00036b00d04b00036800d0490004f600d04800053d00d04600053e00d04100039a00d03b0003a200d03900039f00d02600000d02401e0e21370b33353365213cd0d112b13402400000d0413cd33b0240d113403b0c912b52102400000d3355240c913852302400007200200102657603901802543518854f16e4f40bc3ec1f81862280180000725c75bc1150020010944065040180b758d4f63361900bc2a51863ec12554c0ee39239c58f0180000020180bc3404d64d801101b0c910401800007202401e018,
0x21c0060fb00021f0060f400023f0060f300000c00600c00024b00d0f20002ab00f00f00019500d0f10000ca1030ef00046400d0ee00049a0060ec00046a00d0eb00016b00d0e80005dc00d0e700025200d0e500000600d18c0e40004dd00d0e30005200060e10000040020040005eb0060df00052a00d0de0005ea0060dd0004770060dc00090400d0da00001300601300019000d0d70005e300d0d600001200601200051e0060d50006cd00d0d20008c40010d00001860060cf0001530060cb00001b00601b0001880060c80001550060c70002c700d0c60001690080be0002cd00d0b900007100807100007e00807e00007f00807f00007c00807c00033500d0b100033f00d0a70004c100d0a60004c200d0a400033e00d0a000028200109d0004ef00d09b00017900609a00052400d0980003a300d09700060000d09500018500609300001a00601a00001900601900018700609200015400609100001c00601c00022600108f00047200108d0002cf00d0890002c500d088000225001087,
0xe30120250c743554f0c81a20970980bc1413b70f854e0120001150940240bb0bc10810908310713701e02208d0120110b101200001b05a2d504f01201200005e28105f31105a0000244d60760cd07709c4da1bf3b70f70f93b60240000ba02412211e08305a0620b302400057011e11e0001bf1f854d1220003140b104f13702107d0b10000cb0cf58011e00010500d1050000fa00d0fa0000b510311d00000300625600300016c00d11c0001030a80ae11b00000100d24211a00000600800d1fc0080001d500111900016000d1180000060011fe11600000300600800d1a11140000ae0010ae00003e00103e00003d00103d0000a811211200017600111200014a00d1110001360011100000a90010a90000a800d0a80000f00010f00000010080f50f50004b900110f00044600610e00003400d03400038e00d10d00051400110b00040200d10900017e00d1080003d200d10700044300110600016100110200014d00610100013c0061000004110010ff0003c80010fe0004670010fc000,
0xf41190e45ba35f2540da0fc0a84650122db04f05011601601a02002508209e07c07d02c4a526e08b0eb0070001150800190160140b20b70e356e11706908e08f02156d0c90630160006866c60d21010160b20b85434a553f58409f7434e061c01802434b4da34409c0cd3430160000ba02401d01e4950b30e202400008d0248845a74fc50746803a08a4953cd18a54815704904d11302400030805e1ce2d508309c4d10412063e920303a0000c91371b002110326e09c0424cf0240002db0fa04f03c08d03f0ba03a02126f26e09c2d51a902e0400180000500160b70e308e56e06906308f0214a11910160004a507c0160180651f70cf3eb3ec1270160001be05f3b60180000bb0bc10810908356c02c2d508d1a905e05a3085d30211370160000166866c60d201870043c6fd0120240254350c754f0c81a20980bc3b71bf0cb07d01200011509402405f0623b60b40b72a53b20cb3b70fd10c36d0240000f60f73b70620000f80f93b705f0000bc1071090c90d74d801110401b02400007c,
0x2404726c0a601b06a0ef0c50be0dc0c13450200000d501801219f0240280200a70aa02f04712c0ee05908e11501322a01200003a2fc0bf0c00ec02f0000d501802f04719f0240a70aa0200bf0c00ec0200000c10c20ec03a00012c06f05902f0000d501802819f0a40aa02f12c0ee04308b08e11507250001c01306a06b0e015f0280000470df1150944d90bf0c00ec02f0000180280280000d519f0a40aa0200bf0c00ec00c04404718b06f07512107c06a0ca15f26b06b02702800044d01901a02002812c06a0432f90c32f706b75c1f30200000470612f72fc1c10431985e416802802800012106f0470612f72fc1c119801d5e40200000890d501801202002456c0a64d70bf0c00ec04718b0ee08e02f1150120000ab0ad0af0960240000880e505712112c0470b908316801b26c02000018d0120900941150b91db0130120000d50a80180000e10a80160000880e505712112c0470b91680a201b0120000d51100a80100000450070fe0ff10b10f01001703107007110a48c0891100f3,
0xc000c02507c0be0431b457104b0ea02102803a02000030d4da56d0830ce37316306b02106a02a0ca0580c715e3d80210000fa0343db02802603903b12a02500002007c02504a02803a0be01c01b07b08316d17c26c01e0200001b454520f21052e03a00021221452e0280001b530b56d07202830c0431b315b0f159b2880d303a04b0ed3da16f0250250000e90ea02503a0000c30ce3400280000fa0e90ea0250c10c200c03404a02006a02810307b0833450c50200000590280280004da07207504309c15b03400012102004a02817807b01e08334506b0ce0200000381b40880340833db3454c60c557b21020f0970280003cb3e01ba02500030b56d0720750251b319850b4fb5915b714b1ba3e057c2120d357e0200000020010d50e701808358c19f02456c0a602008c0904d70bf0c000c8f10280470ee08e1154de06442902c09d4ca15f0ca06a0250020002dc00c07c34502806a0ca15f06b02702c27102800012109e05802c06b0c30ce3080280000880d50e501858c12110313019f,
0x55254b64902002116805e4cd0d189400a00a0000021721a75a002100002603903b12a0200000530680760ba0c90d109b0fd20b01700005f0623b601200004f05000512c00911616801016a01d01e0870572d10831e407c0e30144934920ba01000005e30e0b70d10140bd87e8941be1f700a07c00f0832d11c720004601000000400927401e02210502e0ba29b00f0005690fa00200901d02e0d817129b00a00000a00200900000900200400000700f10e0020020000170310700710d519f02410a0180e435f1020100a70aa0de0121060d65044f758e4ee4ec20d00204c02002156e0ee07c08b08e2dd08325506b5004ca0c00c20040020000470611b50250bf0c000c02108b0720c602803a02100003402108c0280c603a02100034b09009411501c0dd0c102108b0c61b404b3760c702500011103404304a07b0210000d501858c4ec58e19f0240a720d02056e13006f0ee04312107c06a0590f20210bf4da08325506b02702c24402000030c0c330b06b75c1f30210000470611b50200bf,
0x10801201e0fa02002102100000512c00956c0db43500f02408b08e2da05216801c02d14f00f00012c0e30100140bd01202416a02d1680522da09409e56f01901102400002405205e2da4ce09402400012c1680df00901b01e02d06554643d02405406011657002609c2dc0941510220274cd0d110d0ba29b02400000902729b29c0d13090c43cd20a3ec1973eb3ea13d0270000ba0c93093cd0d120a13402700014f09434421e0ba3090d110d02600000200408703256f0900942d74a614f09c0240000923eb1241253ec01e00004f0500050092da09409e27608001901000000512c00901000f16a01d01e02d1680870510572d10831e407c0e30144934920ba00f00000500900a07c1ca2f90bd02401202502605105230e0d111600f0832d157005401908701e46102e0ba29b00f0002d015b00400905701b2d708308702246102e0ba4a20260000251f93eb1241253ec0250005710923eb1241253ec0250000b20b700930e0510600630c915b01b2d70834a20240000e30140bd0120fa017,
0x7901f0b606c1100d016600b05605041a00a0002c204b0e80e60151100b60b72da1fa59e01403001000007011f0730740e400f0005ba1f200512c0090702c21031100730741129000b300f01200a07c01008b08e2da05216801c02d14f00a0000050090100b20b70630c903349e0db01101000005119d00216802d01200030e4db56e0040831311e401100012c0140090d201001c01b02d16a19d05d01111607d05b2d10831084c70c902530e25587e29b18e1a603b0100005710090240260510523150d10100ba03301101910501d29b0100003cd02301000012c0e30fb0090140d20170db00a01002016801c01b01202d16a19d05d4cd0d101e4ce11607d09406554643d15102229b0ba10d00a0000520040092da09409e01127601902000004510f00400902602d49e0ba0c908d05d56988409117216504901700012c02116802402605105201200a16a01731555254b6491180d102019354900a00000200400949e8f90ba0260000bc0020045f52a403202400012c02d16a19d05d2d6083,
0x80002f944d00200101a03200c02d5002f70a50ce0010000090f00ce03608e15100c00003801800b0000470e101600a00a00000500700700000400900702f0ae0a00af0b049e00a0000aa0ab0ac0a70070000040090051120060000d500100500010e00100300000600100d0ff10b10f00700400903d03e00a00307f07e0715f31f20551c300507900b0010002ac2a713e00b00010311f06e00b5b21102ac0b32a70650b709a5ad1240933030050840995c90d45a100500000200400927727602d08600e00500000512c00600100d06e0090780700795f31f207a05514804900f4f81200d01520a300c05600316600300006606700416806d00c0bc00c0000051100094e911c5bb2a70b30a13fd09506508109a5ad12412509303508408538400f0004e300512c00100d0fb10010111900900a07f07e0715f31f21ad6180651e71c312001f00b07900f00a0001100b50b602902b0a10373121fa59e08508604e00f00011f11d11000b00000512c00600900a1ad00f6451480651e7048010078,
0x50010010005f10010010000710010010000700040090050060070de11b00110600200100004300200200007307450400200400900300500b58c0d60e435f1025d10ae4ee00a07a07c00808b08e00c02d0a51e408309027601a2dd04c56c0af0a05720c20020000cc14f01c0a50d334a0a00c200c0000e100400911a00a00000400900500700111b00100004300100100007010f0040090f500700007307400400900300500b0e400700a10207a0ae07c00808b08e00100c01a0130a92760907450010000d911514f0c002d05c0a01040d300c00010f00200400900306f121008083114
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4,chunks_g0_5,chunks_g0_6,chunks_g0_7]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 396480) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 396480 12 12 4095 255 6360 98 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 396480 rows :=
  refute_of_checkInstance 7 396480 12 12 4095 255 6360 98 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows

end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro w
  have hc := OMA.R45.glue_g0 (fun i j => w.val.testBit (16 * i.val + j.val))
  dsimp only [OMA.R45.HasClique, OMA.R45.edgeBit] at hc
  exact hc
