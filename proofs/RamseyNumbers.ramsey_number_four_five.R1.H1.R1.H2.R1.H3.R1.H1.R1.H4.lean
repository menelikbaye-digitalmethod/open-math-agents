import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R45
def g16Mask : Nat := 0x3571671494d0d4cb2d9c90fcae2f93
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
-- Checker framework above: reused from the merged proof of R1.H1.R1.H2.R1.H4.R1.H4 (akhtyamovpavel). Certificate below: new. Here g16Mask is the 16-vertex graph relabeled by tauF; clique16_transport maps back.
private lemma clique16_transport {n mask G0 : Nat} {rows : Fin n → Fin 16 → Bool}
    (ag : Fin 16 → Fin 16) (hinj : Function.Injective ag)
    (hag : ∀ i j : Fin 16, i ≠ j → symEdge G0 (ag i).val (ag j).val = symEdge g16Mask i.val j.val)
    (h : HasClique n mask (fun i j => rows i (ag j))) :
    ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit G0 i.val j.val = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s, t.image ag, ?_, hs, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit G0 (ag i).val (ag j).val = symEdge G0 (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross x hx j hj
def tauF (i : Fin 16) : Fin 16 := ⟨([8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7] : List Nat).getD i.val 0 % 16, Nat.mod_lt _ (by decide)⟩
lemma tauF_inj : Function.Injective tauF := by decide
lemma tauF_edges : ∀ i j : Fin 16, i ≠ j → symEdge 0xcb94e332f53ae143a3b6933356490b (tauF i).val (tauF j).val = symEdge g16Mask i.val j.val := by
  decide +kernel
def autsL_g0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6],[4,5,2,3,0,1,6],[4,5,2,3,1,0,6],[4,5,3,2,0,1,6],[4,5,3,2,1,0,6],[5,4,2,3,0,1,6],[5,4,2,3,1,0,6],[5,4,3,2,0,1,6],[5,4,3,2,1,0,6]]
def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[6,7,3,0,5,2,1,4,9,13,8,15,10,14,11,12],
[3,6,5,2,7,4,0,1,10,8,12,14,15,9,13,11],
[4,2,1,7,0,6,5,3,11,15,14,8,13,12,10,9],
[2,0,4,5,1,7,3,6,12,10,15,13,11,8,9,14],
[1,4,0,6,2,3,7,5,13,14,9,12,8,11,15,10],
[7,5,6,1,3,0,4,2,14,11,13,10,9,15,12,8],
[5,3,7,4,6,1,2,0,15,12,11,9,14,10,8,13]
]
def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,8),(0,2,8),(0,3,8),(0,4,8),(0,5,8),(0,6,8),(0,7,8),(1,0,8),(1,1,8),(1,2,8),(1,3,8),(1,4,8),(1,5,8),(1,6,8),(1,7,8),(2,0,8),
(2,1,8),(2,2,8),(2,3,8),(2,4,8),(2,5,8),(2,6,8),(2,7,8),(3,0,8),(3,1,8),(3,2,8),(3,3,8),(3,4,8),(3,5,8),(3,6,8),(3,7,8),(4,0,8),
(4,1,8),(4,2,8),(4,3,8),(4,4,8),(4,5,8),(4,6,8),(4,7,8),(5,0,8),(5,1,8),(5,2,8),(5,3,8),(5,4,8),(5,5,8),(5,6,8),(5,7,8),(6,0,8),
(6,1,8),(6,2,8),(6,3,8),(6,4,8),(6,5,8),(6,6,8),(6,7,8),(7,0,8),(7,1,8),(7,2,8),(7,3,8),(7,4,8),(7,5,8),(7,6,8),(7,7,8),(8,0,8),
(8,1,8),(8,2,8),(8,3,8),(8,4,8),(8,5,8),(8,6,8),(8,7,8),(9,0,8),(9,1,8),(9,2,8),(9,3,8),(9,4,8),(9,5,8),(9,6,8),(9,7,8),(10,0,8),
(10,1,8),(10,2,8),(10,3,8),(10,4,8),(10,5,8),(10,6,8),(10,7,8),(11,0,8),(11,1,8),(11,2,8),(11,3,8),(11,4,8),(11,5,8),(11,6,8),(11,7,8),(12,0,8),
(12,1,8),(12,2,8),(12,3,8),(12,4,8),(12,5,8),(12,6,8),(12,7,8),(13,0,8),(13,1,8),(13,2,8),(13,3,8),(13,4,8),(13,5,8),(13,6,8),(13,7,8),(14,0,8),
(14,1,8),(14,2,8),(14,3,8),(14,4,8),(14,5,8),(14,6,8),(14,7,8),(15,0,8),(15,1,8),(15,2,8),(15,3,8),(15,4,8),(15,5,8),(15,6,8),(15,7,8)
]
def rMask_g0 : Nat := 0x13ff3ffe00000010000140000180009e1ee3ffc005d108616d780680085c8657ffff2065f5f9effdf802073f5b96dfff8f627df5bfefff7800000000000000000308d538617df80765bf5f9777d78000000000100000000000000000000094a186e9ffff008421c054afff57fd7fe7ffffff95ff77fffdfffffffffffffffe00d7ffffffffffff002000000342003869f5cffffffffbfffffffffe3f02408000000000f7fffffffffe00fffffffffdfe0051fffffffffe00639000000000000000001400262c00ffffefefffff3feffedffffffffdfedf6efebffd9d37fdf6efabffd9d3ff00000000000000fffffffffeff40ffffffffffffffffffffffffffffffffffffffffffffffffffffffffda45efc2689fff
def sMask_g0 : Nat := 0x628800000000000000000000000000000000000000006a8800000000188018e2006a8800000000000000000000000000000000000000006f880a9120000000006200018c00063036bec003ea0000280fbf2000004000000000000d8aa000000000000062c800000000000018e2006288002a2006f88000620063c8000620000000000000000001aa2000000018a202a448000000052480006a000dac00001006bac00000036fe8003ea0372ec01aa20062880000000000000000000000018a200000001ae2006b8801ba2036be80d8f2032f8801aa20000000000000628800000000000018a200000000000000000002eb006be800062006f8c0bbfb03ef8801bfb196548000000063880000000628800000000000018a20000000d8a2006e88018a20062880f9f2036bc801ae21df7dc000000000000000000000000000000000000001977dc0037b0000000006a000dec0fbfb03afe801bfb
private def chunks_g0_0 : List Nat := [
0xeb5523e612b50e5455000070081452485f000055a4ec5db0000a00a20b731a0685b855a4d55b80005145b865b6956b665c6966b76996b969a6ba69b6bb5ce5000070082485b800002a02b2ae5ce00051437a3791253c53c64e212a68750e5395455000070081452485b800002a02b1a72ae54500068868968a68b2ce2cf1fb53900009709a4e809509632352b00051452b5395455b85ce5db5f06496676706716c46da6e66ea50971905c40a3ff4070715140004cc4ce05f71900050955b509,
0x68a50e38568b1a72cf1fc2002b167000051431a4480a65d03c35cf2cf1eb1fc50e2cc1a76700005140a30a43253d166706f5f15f245119100b00c27425f00566700051450047b00700820025c2cd00552051f2702711916670005146495f00a43d16675002e00070080270294135f000002a02b2c20282e21eb20050e2de1a76670005f006831a0a66673c302a02b10f2c20282e21eb50e4c10ed0d91243e65f00002f02e92e003a66700002e02c02d2c364900051454f55137a3791254e20d8,
0xec0f135035634e0f50713496b70006716b711c3e70ec0f134e6710003844d81210ec3e76b700007107567011b3df0eb34934a0f16710003803811216700003cb3d31225f00005b85db5f067011c11d3e73e40ec0f23a65b800050e3d20ed1223df6700005145002e00070080270294136670005143c45f066767050000700825c00a00527417f50e1451512483950686d44c16d35f00005145f16705f26700005146706aa06806b0716a937a3791101256a84e26a76870eb6883e668912b,
0xc54e85b80c00a15db6716b73c43e76e612a4d80ed59c39a3df39959b0c159a6ea71b71c6c471a40e00814515127b5b800051454d4e15995ca5985c940e71a2cd2d45205c304a51f5c42f65c61ff37971c00051400b00c2921621914dc71b0002001c94dc71a0001a71b52cd6c46ea00054d54f55107107512a12f35834a0f30d80eb0f55523df3993e53560c11261190f04aa37e3e307e12113137a31906f3170a36da2001fb2ca2c405a6e60006c42cd2d42cf0436da0006492e22f60296c4,
0xac0ae39671e71c32149c71d0af0f95f14a25f20ab44844e3c517971c0000c00b43973ca3c90f41244d771e00051450032149c0070080010af15025c26d00a71d0005145af5b06496ea6711f071c0bf50000700800125c5b142200a71c00071c4a23262f60f51c70af1c33492bc2f41c071c0000ab0b12ec3c51e471c00002a02b0242c22dc0b12db1bf1b334e6ea0000a00a10a231a6e60002ba6710250ac0ae4783960c00a10b43972db0f41bf3496710006674e80a16710005144e30ac0c4,
0x520ab2ec3c61e71e42d872300051454d5f26336c77200c00a10b46353977226370f45b96d06385ba6cf6cc6c925434e00a00215b26d25515a06b3e74d718912338c7200002d02d11c672200072054d6c90716cc6e66cd7222846cf7236d00b32d03972d11c672000044849814c72300051472167831b67907e4c137a1237220000b30ab39739d0fb72100051450044e5ba49c3225b967806b67971f0b33972d11b67200004484c117971f00051412f1303e74dc38d37a6b70750684e16e64e8,
0x6326ea4e13c33c46b70bf3e72f45f26c772049c32244e6780ed06b51567939751671f0be4a247d1b42f40000710756c934a3586cc0f56cd35628415b14c24d72000051064902a02b0972c22f407107534a3580f40f53e43564db1241951c012b3972f54c10be2f400049c3223210ed06b0af3e41243801f61f72f42f400072064902a02b0242c272372449c32232106b0af0a22db6ea7213e71e91f64c138c1236ea0000716e62dc0ab0b131b2db07e0445ce7240000bf0c00a10b43cb2db2dc,
0x2db2b30256710003284ca06f72300007f07e31f0ab4ca32f06f71d00051450039600700800125c00a71d0710757206e64e13c46b70a834a3583230f40f50af3e44db6ea12b50e6ea00026e0b10ab26d31b01907e24872000047849c32232106b0af6ea0a272126d71d4753e71e418938071d0005144e13c350954f5515547195100020ed0ec5563e43e73995581240c05593804d75b818a18971c28626d3c40070081450a824829127a0be31b28107e08214e3544dc0f012e3e36ea0005145f1,
0x8271e31e12f71c06f3cb64912471d3871e91ec0242dd6710002bd2b41e41e70332d871d0007221ee1e42ce71c0004e13c46b712f3e76ea00032149c0b80ed4e167100071c2f46714e80686e64e13c40c50ca0bf0a83963253d106f12312e3834d73e307e0820f40f03542f40004d537a3796b712e3e73d31290bf3d26710000ae0ac3962f46ea0bf0c03cb3c43970b40f467106806b0714d53286b70ab3942f40004d771e12637971d7230ab3946717221ee1e42ce6710006496e66711ee1e4,
0x2f455a11f6b73e72f40002f40c40c93976710710754c94180ca0ae6ea4e86e62f40005143960f43494d734a0f11233f04d54e138c38d07e0b86e631a4e80ab72139d4824ca34871d41800b00900a25d4180006491c17222c405471d0001c31f648248200018915d4584ca0000bf6ea0a10b40b84e80ae39671e0f412f4d73cb12312412637a07e71d0ab4ca4c906f4c900031e71c06f64938771d1e91ec0242dd71d0006710bf6ea0a10b40b84e83263270ae0ab3960f43944e26b71234d5068,
0x51423850618d06f06e45f32c44d18c00601d51327613a15d14d0af09839423800015b1602604c90000ca0cb0ae4e80a30a64824180680c431a6e631e5db06f0ea0ef4e239534934a3943e71000750c14dc6da12312538838a1211243c43e471b71a1fc0ed41c35215b17a44a4180004824d555a48200054f5515540ea0ef5564e23953e755710050b4dc3581231250753883791214820004180713263210c10a15db0ea0ef39441800031a6e65db0ea0ef39434a0c10753264180005145b86c5,
0x4ca0003944824dc38c1001213953d10a84820001231253c74c71240c13e44980ed4820000720710683283220c10a15db3180ea0ef0a439445f00050b0c40c52380720684820b20a43182380005146e65db50b0ee0ea0ef3a83e33494d734a3e71000754dc12e1253884db1213c43c337912a1243e40fb50e3480c00822380a445f0c13984ca00b17c19127400400524f2380004604c914a27a4ca00071b50871a1f86c42d42f61c845f0003940c16da71b1fb71a1fc23818a26025d023238000,
0x37938b3c406834a3484983490750820ab3214c70af1233984dc4cb0c93a10a44c900c1554534c900071d4c927a1474c90005144cb0a86ea71d4c900218914726f2791614cb00051425625d00771d00051400300c1552696ea0000c00bf4ca3c845f11a3e74e10ef6da0004d74e20ab06b0683176710004e155a5b80004ca4820003cb3c812f45f0004e823845f6e65db0ee0ef0ea3e74d734a4ca0753e44820ed0a45b80a50c03cb3c812f23800050e3a611c0c93d13c81235b800012411b3c3,
0x4d70f37243260b90b826d18915a3e74c700051450907507e0603583817210ff15a3db25212f14b3c726918a0082847240004c77233f007507e38c0fe0f310038d34d1893db06f26212a4c418a4c70001231253ce7230003493570f372100051471d00300b00c26e4580b871e0005143264c70b90b84dc0fe0f36ea3a134971d15a00a00226d4c70001231254c74c70000ee0ef0ea34a0753210b90b83a167100006b0713224cb0005145b80ee0ef0ea3e76714ca6da3e40ed50e12912a11c4db,
0x3804d73c53c60f312f3f03c772807507e35831f0ff0b839a31e72906f00a18918a26272700071d44a14f19129072900051472871d00c25c25900701b24d72800051400a72418a0b831e32706f08225726300872800067145f1243c712312f4dc3db1007270000ef0ea3947260003ca3c91246710005144cb6e672167155a4d54c70b10ab31a0b831b07e32206f72500a00226d15a3e718938c38b3801254c700051471d00c25925f02172500051400a00218926d72400051471e00a0024c7380,
0x31f2640c906f3c826a26318f4c700051425472513b01b06f24d3223280680c00b12f40ef1463a34fe0ed1a91a83522bf40b72202b4c70003573560d74180003423430d72f400054d54f5515545565585592f44182380ac4c94c70a10b40c00bf72706b0680713280ab72655a4d52380005147217270ab71e00a0027294e467138115a07526d3260b872700072945f7231264dc3ce10012f4e67290003804d77241890ea1210b826f4d532632c07507e06f26225201c72900051472655a4d5727,
0x1200ea07502214c4d535825f07e06f35d3510f94c70004c74c907107524d35817c0ef0ff4d76703433eb07e19126406f26314c35d3520f94c700025472506f01b02124d0682f41464c90a00a30a43184c90002822800c90b84fe1a91a82bf2ba04502b2d14c90004e80ae3c74c771e0ab4c925401b0212822800b84c700007107524d35817c01b0ef3813c634319112a07e25f4c106f0c026326a01c4c90004c70d010707107524d35817c01b0ef0ff3803816702693431173eb0b10ab07e191,
0x72f0003573560f572e0000ab0aa32872d0003c73c813372c0000ae0b00aa31c72b0000c00c331572a0003223210a67290000a10a26e632107172700009809932909800051413841852b00051451052b2384180d51383e371d00300b00c13b25c4dc00400710712e7274c750f4e90710756e624d35817c01b6b74d76703434ec07e0ae72906f25f1910223c42840bf4c700026314c35d3510f97290000ac0c40c54e82742721910c00a15f03c47270004c70ca0bf4cb24d17c01b3804d7259284,
0x32300a0020050c809627227400700801e23e28106852c66752d52f5315345355374e25386670005146496675ce02404421500100200325666700051473a00a00200526773a00051471d00300b00c26725c00473a0000c50c84a673900010d1103757380000e90e73567370000e00dd0df35273600051471d44f00c00725c73500012d1271323857340000c60c43167330007263946b773200051452b71d00b00c13b25c2597300040070212722740a57310000c60c44a67300000b60b70b231f,
0xc83493110860b53137420000db0e13de7410005100c573d55255355573b0d80dc5574dc73f1103ef3c610973d00073d5543e855673f55773d0001191133c57400000e30e939473f00073b0d80db0dc3434dc73d4e63c60dd12311233e3de0e173d00013073d73e1124e53da0cb11b3ca12a11738407f07e31f73d0003803c511773e00006807a07b73c36d4e53da0cb11b12211d3063d50a173d0001121183c538412a73c0003954e23941110df1120ff3de73b00051473a5096e60a10a2735,
0x3c63d310c12c7413780003cc4b31310683cd0b50b331b4bb08212a11c3783db06f73637800051474255b06173d74371d00a00200526774200051400300b00c26e7430000a10a209632374200009b09f31173d00074050906173d11611474273b55455655773f3e50e10e539473b00073b0d80db0dc7413433da73933e0dd4e61277436e674438407f07e31f73b0001171203d074400006807a07b36d38411b1173c574300073b0c50c84993110860b531373b00055255355555774139473b0e7,
0x38072471d00300b1912672821407450007440e20dc0d83433574dc0e74e43980cb7457383c63cb5f01243da7440005143cd3cc4b30e20d81220683da1243803c672471d00300b1912672821407450003953940e00e73577440003784e23940e50e73573490867440e03950c83113130b53780005523cc12c1313e53771257440003780e10e255250a3cc12c1313de3e53cd1320b53114bb0c81294e64be3c64e406f1250fa37749f34f0860cb08f31d3780000d80dc7393573430e74e4378738,
0x66774206173b50b73f3780a10a26e63114bb0860c87457443ef0e10e21281273773d34e63c612e3de10c36b3e506b7363780003ef5523e83ef0000dc0d83573ef0e711c4e43ef00012912b3c53771257450003943950e70fa49d7440003785100c57445524ce3cc3e87454e23941251260e73773490863780000e27450e73574da1207463c512512637a3cd3770b508231074500051472412971d37500300b14e12526d2823c618d7460005144e43981290cb3753993cd1250eb1223c64d5068,
0x1153c574a00050b5577496e60a108648f3110f80f70c83403950dc55255455674900051455571d00300b26726d0041703c54e416e24f0867480c828201e15e27d3a80b51014937490003113130b574800051400a0020052675550005535555530000d40d20cf3a60a139b0ce0cd3507460003787473ef74639b0ce0cd3573780000d60d53577470005146e60a10a273b48f13644f43f00574600007107373173b0005140d013535713b71d00a0022670a10a249d2721363ef00054d50954f551,
0x603103050a166700051437874654d50954f55166706174274973f0e60e474455571d00300b26726d0040121424e439417014024f0867480c828201e18d25427d4e64be08f0b516230d35f06b3780006e60a10a20863110a874474b4bb74574c0dc0d874d0e74e412a11c4e63c64be3da73610c12406f36b74400049d35a0f874d0005523e574c3c54e411a1230e737749d1240ec3da74c00011f12f3c612337737212406807a3da3350eb74c00074a7403f61121183c53c63d412a74b000111,
0x8030b75100074011511738a3881123c674e10f2f436c06a7500005146680d10e50d013574f1151171193f574f00051466a5af5b074f1921345b141f74f00051474266233406c0682f466165b74e0ec65d3c63d336112410c3cb0b50cb50e51012912c3e574f0000ef0ec12f12a4d874e0003580ce0d63a174c0000ef0ec4d874b00074673639c39b0f27490003aa3a80f27460000c50c832b7450000d40d20cf3a60a10b539b0ce33e0787363523a81030c83a974400054d50974200006505d,
0x5140c50c873951013b16645775200051474f7520c50c873913b45744100474f00051475056450b39b48874a7400d606e06a6e933e3437490d31360ee0b53e55006e71936e87520000ce0cc33e5640005625645620005141354fd19275003f04103d56c56b23000c0082447500005142ce4645cf03903a0815d056a5d25695d35672ff08f29c06e56256475000007707866b74575174c2fe4af30207107374f7502f474974e0ec0b50cb3c63d34ef50e51073612912c4e838a10c74f00006a,
0xeb3e637800065c65e65e00051413619350075000051454e55016364b65d67d75367e67f6805691353ef1926674fd6df6dd6db3d21cb1655005690005141346806800005145545565573d21cb16550056900056956756700055574f54e55016375264b75075456450b55455755674f00007707875174c2fe3020732f40ec7490b50cb50e5101047540005146627500776df7512fe6dd6610736db2f43cc65b75365d75000051454d54e55055216364a65164b64f64c64e16300010510737a753,
0x74f56974406055b55d55f56006a2f44ac6d26d156900007306107955b2fe74f00074456906055b56900051473b52b71d41873113b07535831f0f107e2f47440005140770602fe55d55f4af07156006a2f44ac11c11f74b35813b0d61983a81004d813619340e5690005140b60b20b737866755b55d55f74269856d66264a67c74474f0a10a256006e06a56166156a5635670777453022fe0732f465b69565e5696967504af36150e12912a3793c611612810c3d33cb12c0cb4a40f10ef3ae0d8,
0x8175500055d55f74274056006e06a2fc48e4ac30f75407008f5643651121163c610f3e80d70d333e7540004af2fe11711c0863030cb4a40f10ec0ef3f375400075575255b74a74075475200051474752b41873149071d07e13b48e30f0f108f35875500051475255d55f74456006e06a48e4ac75430f0d31361930ec4db11638a08f35813b19840e75400048f33e72a0d77464db1001163e510a1093873c611075400005d3370d70d333e75200051455d55f56006a48e4ac6d26d1744000514,
0xf10ec0ef3503f53e513b10b11871d3c400a00200510d11024127424438737a01518706f23d4f80005143583b313b0ea71d00513852b3f574f1182443f60071360e225e33d34e01907e2417590007580ed0ec3b30ea3e57563c473c10d1103853c338437a06f0a61173354f808613131c3ca0cb4f800051433e13b10071d34e1387580000d70d333e75700010a10b38475600075555b75474a75400051405d0654900d613933e50444019653a53b7553433a50810fa3587550001aa0ec46c336,
0x45417d0c04b273b0005140753587540fa07e3a644b5040c152c64945d52d06146275d00009609509432375c00051400a00200552b06113855b4ad3496d36d45af5b06495b15b24275b35b475b0003433573580f175400051449075a07e30f08f56933e13b71d75900500724125e0157520005141360fa75935813b56900056975756450b7527547474903a875a07e30e09674a7404f84f800051475813675900b13b35713825401b02128275a00051424471d00575900051448e30f4f808f759,
0x75e0004d834f3a60f411c49938d0c07343cb76000051434375435850b0ef0600f10ec50f75f35237873675e2fc3e600a0050eb2744993ae15e15f0cb0c12653cb71b73475e0003a83b20d80f23e675f00051450f73633e34e4cd3e474b0ad37806006a0eb0f23a64ac4993e30c112011c0c03cb73438d71b1253f513a28e15e15f26575e00051475c7473a875273b75b71d00b00c13b75d73106107955d55f4ad2ff3587545600fa06f3a63520c129215e02115f2622542910820070a625a24f,
0x51435210911c0ce0d73e53f312513838776226525824b01576300017a18e28076200075e0732f46d27623580ce0d63a83a610072a4d811d10a11c3cb3e773475e00051474b0ef0f111d10a11c34f34e75f0df4cd3e605d0f20eb3673a64f41120c172a3e33cb12073438d1253f513a1975077620004f44f51204f400011f11a3c612d13038d7610005141931360ec35813b19840e7600005144ad10911b11a6d336511275e13b0ce0d60d73e43a81003e51257601360fa34a6d419819340e,
0x6926937603433a510069200075e0714ad10911b76375f0ff0ef3a575e00075f3e67653cb0cb4944990eb75f0000ce0cd73634375f75f0005147653e63523430f20f40f13b43a67660c13671121323e338d71b1201253f513a76700a29215e15f26576500076228e26515e76700011c1213f376600051413b0d60d73e51251137643e338d12011c3f338713876226525824b01576500013212738776400051435834a13b0ce0d60d70f33e63e50f40eb1134943e30cb1203cb7633673e7132763,
0x51414c15f28228000a4f700069333e48f0d60c13a810069408f4f41091133e54f40004f43c60f14f710a10f1103874f40003e51193673e71164f70007663bb4f40cb3670eb1184f73f53f312b4f40003654d811211611d10a11c3e63e70eb0f14f46940000ec76008f3651121163c610f3e83e711969300051407707806069455b55d55f56006a2fc4ac0a66d176175e6920cc1366934ad0732f46d27606920005140d36d310911b3e60ed3433423a513b0730fa34a6d419319840e693000514,
0x71a71d6c40055550a12cd27052051f6c40003256926d269433e3584a60f10c035074906a06056055d55f73b00051419813b5086940005143a53a413b0d60d75083c11981c92cd52051f27a27015f00627b69200012f12d13038d4f800051407f0817317470793a849175813b1367594f70005144f873b69250b75756475555b55d55f7446cb56006a06e2fc4ac2fd48e0a64f46c511a11e7611144ad3c608f5101306ca0cb4dc6c674613b0d64f50eb4930863554f724b25817400825b4f4000,
0x55c55e75c56006a6920005145c352051f5c42705c500571d06075573b00051469265b69200051430e07875475c74713b6943a85084471c951f2cd5206c40005146926c413b0ce0d66945083a83a665c1c90943c42cd3c352013210f51f4ce27006a00571d69200033e3580780f13506c40005140cc1367600ec65e35833665f13b06a75971d52b0616920005143253184f70943300c16c46926d16d273b7603300003c43c313210f5106c40c03a57466c400051432551073671b09a4ce50806a,
0xbb0a375f13b71d25e0050192706920005143a435065b0f11383c271d0c100300b00c3c125c06165f65e5af5b06491975b121675f00051473b35013871d00c25c06155d2ff55f06f56075e00051413b0ce71d25e00a00513827434e15e07e33832006f73b00049075807e6920004f44904f730f07f0817584f700006f08f56075806555d55f4f700051407807907534e13871d25c00c4f40004f40bb0a33306924f730e0780790757313300005146c46923a53a413b0ce69450873b1c92cd55b,
0x73673100051471d13b3503570d26920000d50cd39b4f70003300c50c70c87450a531631108107f0797310d40d23a63300005143300d40d21373a83a60fd1020944f735234f35113b07e24969207508f30f33000025e75f0150650192584ac2fc1770a30a636769207150b2441716920004ad11b76217a3cb4490c069200051475e4f769275f00c13b33e35013825c06155d2fd55f06f5604f700024971d25e01975f00007806e49056006555f55d75e00069208007849069200051469207275e
]
private def chunks_g0_1 : List Nat := [
0x2491497530005143a850b3e375310510610711e12238d3e411c0ed0eb3ec13b1001984d83f30710f134a1371944147490003304f75556927627490c50c831633000074939b7315640787490005140d60d434365b0f20ee74950b75756430e30f33e75548839c0bb55b4ac06e65c6932fc1140cb51074900007706007874935855b2fc4ac0cb0ec0bc5107617663671321163c64ef1097364e874900051408106a0807513050c707873113943b00100325845000f0c12922740067620003a839b,
0xd676300051474949113b71d44100574900051474913b71d45700513813727041851f0615205235227490005143a44a665b0d213765e35045765f13800c06125c74900051469473013719450233000051433054e16364b67d55067e67f68055455655755850b4e85595db7497473e310510610738c1070007470d47470005145af5b007706007855b55d55f56006a2fc0a77491390d60d41960ee35876200300c5b12161cf1973e83e512d1053d374900051475300400727425802276200025e,
0x900742725802e02c0232af21d04a76b0005140ce0d66941980a876a3a200900742727240e02c0c30242af2d604a76b00025e24941401502a40e76a00051476813b19876925e24941401502a40e76800051400900727425802276900051434335876200b42702e02c2c42af1ab76800051475376200976200051408008144000b00924425e01e01527176700006166b7650006696a07630005141077330c60c433074906a0807630606df65f6f96de65e6db65b4ec6f86f7107000564491332,
0x453a77053b46c5201a751f5004446b20bf75576d0006676987700002724406b206576d00051464a0d10cf66869f1356a34fd19276d64b66976f00b13b44034306565b69555b65c6974ac6986a300051424444124109651f57252057476e4614ba06517344037417676f00066757576e00051476c24424100151f57243852005d57455b57546176d00051400300b26776c0000a50a831176b00051407807706055b6a46a376319276876b00300b2670a50a80a73256a300051476b358343753,
0xf10ef7744227311967740000a60a33b57747460c30c028b7740007747731ab1c42df77400014915e24829274f0c177400021321502c7730000d40d23a83521027720002675b45b54275b602e19602c2af04a5b72100162720a57683a80d210235276800051464b64d64e65065176d06053e55b53d77053a6622676610a165e27265b1363433a60d47710005144ac4616d15206d251f34367213767344467467767677000053d53b53d00051433e33b6786b00d213665b6956796b176d65c697,
0x651450ed7500a409655d24477455f00630f56077606f00d25828200f77900051400400724477800041402702a2aa77100051400300b00c13b7715af5b05b15b27765b376833e1932aa5b402702900421476800002e02f2167760000a10b539c77400051407806007776855b53e00400553a53c7767747723783433587600f10ef7774227311967680000a10a23b57770007750a70a50a832577600042219602c39b4210cc0bf3a67750002fc1077740a70ca42250202c774000772343358760,
0x7500a475e24477400616410730f2fc6930a674a2880c175e0007724f773177856477139b02e02f0261982dc33b33e0f275039c0c373100007806007755b7797627310d673100051477955524976a25e02e02f0260152d50270285022330bf0062727790005140040071372672722581340bf0c239b5100d61661863434af3617600ee11f7667790007720a50a87504a069477200051477907807776219876a00476977200077234335876276200051477824956477102e02619850433b33e491,
0x64d64e65075e76d07806007753e55b53d53a76e39b2670d40d60013437702720f277473100051477276927424925e01e51f2725200a176276e00051477876d2490d651f57249052057406576e76276d00051400913924951f57252057476e76206006549077900046155b76200051413465175e00051473100913924901775e07807776a02e02619876277239b2d50cc0273a65020bf7310000a70a50a832577200051424973150b75756477149000a39b19806576b33b33e49155b1450d20ed,
0x77013806125c77b00051435775413807925c77a0005143a67680d200400575425c07977900072737876e00051449176b33b33e3a80a40d21360ed3577521387740a244f7520000cf0d03576c400051471d55500a0051386c46680cf6693ef41866a76577824443e76b75f13601630f24608f08634e7213ef0005147680a50a13a86c477824430f75f13608f7586c400051476d75f1377690726c475b0a46c400069207907552b0d20fd34e76d0005142723a61367680005146a376873177964b,
0x3954e63930eb19118765b39a38c37a0c365c1752910285030a673100051464a67c7317473ef64977975277c13b7783ef0006c456475239b75200051413b19877177c00051477977b13b19871d41400a00502742777900051477b0d219435013819541177b00051477a35700c13871d77b0005140090041374270270280292c32c219807975477900051464b64d3ef64e00b00c13b6506c475e39b75275c76e77977b7700a500400713706127475452b0210752543ef00051477a64a0d264b350,
0x16228227452c14053a52d4e253b2cf17c46c1c93752aa1de77f00051475971d24975f55500a00575c76b4412740a477d77e66866977f30f4ba08f17517338437511e1303d377e0003780a10a23214bb08f17f4be77f00077e3780a10a248f32115108f49277e00030f48e08f14514734e77e0001000f339577d0005145af5b064975277175971d02f02600800100a21677900051400300b00c5b121677602b0292aa7520005140090040077784fd43f00c76c75c0a50a127430e43e0221620a4,
0xbd6d15206d251f3934440e016255250a2823cc06f0111224453cd0cb77f0003787830bd77d4e37840b40b944f78300026d1424e478112f1624e67840004bd46f7832001102e23cc1f87830004e63d310012e4e378300051454d54659854759946d59a0c30c159b26d59c59d01e14259e7813750bd31308624f14e17c4d678200028239414e78100051475c77f3780a10a00a24bb77d67967877778000527443f16217f4e677f00051450344f1a254646d54778000051430e4ba0a46d16d2393,
0xfe1ba3a142019d78800051478550b55737855468c0dc55368d7860b30bd46f31119d0bf2d52d64210597870005144e211116e5fb1124e324f5fa3c71555f90ca5f843a27e5f768e0b96902ce3946911b942078600051446c48e52078451f0bf44478500077f50b5575540e00dc3a855675c3950a00a430e77f00051426726e54f55155753a73d55453b3950bd46f1c119d42255600055255455655400046d48f1a77840005146dc5096db77f26726e73a55553a73d53b78278330f30e4ba46c,
0x77e00077f0bf0c20c343a26b1423993941400e20eb44934506b78700051446d4bb5f16795f267827d44f3501400b90e739477f00051446c4ba5206d151f6d24443430ca0e639277e00051473177977e50900300b00c77f76b55576c74353a73d53b78766866978846c30e4ba0bd78946d4bb1de73100051437878878946d5f15f227d44f14e0b939426d1427880005140040bf0c20c326b1423993940dc39f3a11017890000bd46f3114bd0bf0c226b0121427884e312e1ef3cc4201d4788000,
0x3fb78b00051473a55571d00300b76c74300453a77953b66978a46c4ba30f5206d151f6d24443430e63923450cb06f5f04b373878a00037878a0bd0b33113134bd0b408626d24f1421404e439978b4e30e43433490da0f23a178a00012f12e3d378b00051477f0b426d1424e43940e16d44e36d312f3c678a00051476b55571d00300b76c74300453a73d77953b77e77e00050b55733b33e5540d978700051466866977e3787870bd0b346f3114bd0bf0c250226b4a61420e43994e31be1ef2d1,
0x24977e00051444050453a1e153b46c77e00051473178777978b77e66866977f55578a71d73d74373100054d50975c77f77f0005145af5b064977975277877900051400b00a71d78b00051477f61961a78b43e2744ba30f51f6d15206d22cd3433931bd1580e60f72af34535003806f1a23fb41100277f0005140a10a24bb43f6795466785473504791a278b0005144fd00400525d00378b0a10a077f77f00051446c4ba30f5206d151f6d24443436310e663039234562e0a606f62c50362b032,
0x47b31852078a0722cc42703e04003a2b50950005141c13a66786793d24c51f878a00051454d68f6db5576de5545536e068c6bc0e00dc6e268d6be6e368e6bf6e46c06e56c16c24276c378a0a527200700823e6e30003a53953a81c11aa0a447478a00051473105d66706530530e77131009476b0a477e66850b5577875540e00dc39577f00051477f5af5b044050400402e02c7710033fb5b177100051400b00900a77102f02e46e02702823300600824477f0005146694bc4ba77e00b009176,
0x73a23e24862851f0166265206252cd6242100592af1c93934e614517f50e78c0005146e309578c78d00500625c09500051427478d4ef78a39372a27200817f24850e14578d0005141001620e025d24975f55451f0755585205592cd5db1c91472af34e04f15140e78d00051400400727427272a78a0e01585525545585595db65b65c3c41875102384ce78c00039374678a0005140a80a509500400727209500051409500500625c09500051427231106000854632373a2485470a20950a651f,
0x51450c3930070221585f01620e02587373421875520720f53e734a11f12112a07538478d00051478d78c72a78f39316224951f5202cd1c92af21b04f78c0005146d26d13c478e10016225d24975f51f14707552034e2cd1b51c940e78f00054d50939a0610ed0eb3950a40a33183c307213234737937a0f11253dc4d612a78e0005144fd50900800106025c23e24862851f0166265206252cd6242100592142af1c91c73934e665b14720065c35637a67267378d0005144fd272060008001,
0x3e412e4ca1314e34c33804c10ea0750be4d76ab6ac6ad6ae6af75f00c25c29118a78d0005146686693d212e4e34c30e10e40e507507134a78c0005140956685e366966a5e266c5df66e66f5dd5dc42778c0a80a70a57723162720720c500700800154625c23e24854762801901647b62605662547862407521075f25005914e21478d1c73923420e609500014714534778d00051427478c00727272a78d65b65c3c478e1871620e015837937a7695527371250724ce4d706f0eb3193990c178c,
0x3c478e1877901584dc3790e70da1911101254ce76906f0723194d70c10eb39978e00051479300400727427272a78a79015834365b0da65c5525543c45571874c771979300051479178f51f0055207922cd50c3433a51756721bd6732ae2af38c38b1fe79300051473a50954f55177f14765b35079065c1454e678e27272a79200051424824900c7910003573500f779000051471d25c00c78f00051478b0a80a70a57723164a04970720c567865b0ed0d967965c5525544c578c3c35573a93d2,
0x5144e13936f77906f86fa6fd6fe2cd77f1a250b33e5570dd55478d0002c303805821140a2c005377f0005145af5b064966e42771d02900300c5b121666f0005143ef54d50954f55177f06106073a78b75c76e0955af5b064966e71d78f00300c0045b12164270290950005140020055b14275b25b45b366e00051409578d79366866966a66c66e66f27478e79178f51f79252050c3433932cd1756721bd6732ae2af38c38b1fe09500051400727272a78e34339315878e00051473a65b65c,
0x5df6e25e26e05e36de3a46db0a455955855455368c0df73619e68d39207268e0a62a379303b0415f02ce2b518771a0c104071b22271b00051465b65c65e3c46601876636646656662cd7924250a65dc6e57935dd6e45df6e25e26e05e36de78a6db7901580da5524ce4c77940000c00c33297930002cc3c31fc7920005142442434fd76c6af0a50a100300c08207e6ae27402178d65b65c65e3c46601871916634dc38c6646656ab1586666ac2cd6ad77f4c81d90a450b3951a20e40eb35478e,
0x5df7935e25e378a0e01585525545104ce5572387950005144e13936f752a1626f85296fa5276fd5246fe2cd5221c951f2c321822204079400051464a13713b64b77871d76913852b07234906175b69c6d469e6d369d78e00055576c71d75d00051471b7471376c43571384f771d0a50a100c2743a801f25407e07f07a2433580f115e3a445b0a475d71b00051454d50954f55178e06173a76e68f0a52740227945b84e13936f752a1586f85296fa5276fd5246fe2cd52251f4255dc6e55dd6e4,
0x77f3934e11001620e06f77595546f85461516fa54734e6fd6fe2cd1c92bc1a250b55777f0005146d265b6d165e3c46606636646656662cd7920a30a677d77f1620e01c975922055215117f1bd1f334e4d80f112f3e777f0003950dc0eb39a3350cb06831c77f00051400400775d66f27275c0a55e80a12745e702201f71b78e54d50954f55179465b65c65e3c46601876636646656662cd7924250a30a65dc77d5dd79575924300300c16219108207e77f39538c1d90eb50b3541a271b000061,
0x76b2720725465477954e16f752a6f85296fa5276fd5246fe5222cc51f42504003a2b377f00051454d65b65e6606636646656664252cc04003a2b379500051427477f06178e65b65c65e3c46606636646656662cd7924250a30a65dc6e577d5dd6e45df6e25e26e05e36de6db79539578a3a80f50cb0f031c35307177f0001621c90e04145521bd1f34c77197950005143935b84e10e06f752a5546f85296fa5276fd5246fe52251f4255dc5dd5df5e25e355755855978e0005144fd44008207e,
0x16e5530005140040c30bf0c226b1703d03cf3ca1317860005146686697837890c30bd46f4bd3130825044bc1f87830003117860c878300051437879674355678366878866955600051446d4bb3105f167907e5f267849c25415578600051450b55755455368c0dc68d7860bd0b374831146f0820bf19d5045022d605978300078350b5575540e00dc3a85565560005147836dc6db7830000a10a26e632107a79600074378378278300075d77f0a10a26e637807a32177f00051477f0a70a5772,
0x6824f01001125407e25731206f7890005147881627812920c146d3103115f107e0a45f228225401b78100051478965b4e16f76f86fa6fd6fe2cd1c92de2aa0a404f05203578121314278100065c65e3c46606636646656662cd7921c90a32aa78104f0520351422137890005144e639365b65c65e6606636646656662cd7920a30a63954540eb0cb39a7880005146db6dc5575540e00dc3a53a80da0d90fe34734e07a78300051476b74378350b5575545530dc78646d3115f10bd5f24e227d,
0x73b75944044113607e0a434e0f31003b455300051477f76e3a810076d25e0192700a473b0610734ad75b6d30d26d434773b00035341807e07a0d210235173b73b0005146680cf66966a35676577f00051476b0a80a577276e2704517680720191360cf25e7214f455600051454d50954f55178179755677f00553a25d78f53b00306155355300078b09575c71b55573a25d06174373d78100051477f00500653a25d78f53b00306155678350b7817434b37827895560005145526bd6bc797000,
0x5b84ec3925596f70a65586f831c31e5546fa62e06f6fd62c6fe62b2cd3fb19e75b00051465b5ca14765c5c93c45c65c45c32cd7921bd0a622031e03806f3fb75b00051468f00c23e06868e68d68c5545575585595db65b65c65e3c46601916633d16646650a46662cd7920a631c31a31e0c006f7467644dc0f710235273b0005147476c43a87901384f778f75c55606107324f52c57c52d57e46257f55600049033e49107e0f70a475a55600051455374713b0d764a25d64b00555513855675c,
0x5296fa5276fd5246fe52242551f76400051476475b2721514984ed6d417f6d33c675b00051406807223e73600855425855815f5593525db0f70f00ed4ce3e33e413176400075b0dd0f77640f00ed3e33e41314c74ce75b00051475b76465b0da0f00f165c3e33583c40757824c773413206f3c331e0a675b0004ce13112c36d3e40820eb34878200051468f5b84ec5596f75586f85546fa68c0df6fd68d3926fe68e0a62cd23e79319e0085f03fb04f1f340e71a76400051410263135263075b,
0x3352cf39a06b4766667920cb78200051477825d7590055464404fd44154708207e0a473b1a235735035a0f87640002ba2bc05804b2cf73b00051406178f73a00200576e27473b5e35e25df5dd5dc75b66366065e65b4e16f752a6f85296fa5276fd5246fe52242551f73a00066466542566675b00051473b75b3a54e678a3a865b0f20f065c65e35735a6600826635046641aa1bc2cd42a7920cb73b00079076475b0a42703a414775b0005146db5576de5546e00da6e24e16e46f752a6e56f8,
0x1406663942cd0c17927800a666500002119137517f12a12725438d07f7990002744fd4401a207e3d33d30005140a40a33114913c26680c16692924bd1913c46d15f06d20c03923ac0cf7980005140052744fd44078207e0827900e80e71a23d30a40a33113c23133920c10c014727778200051473b5f16435f264443f6456476483751913d33c411e1203843d30005144e639300b19161965b4bd37561a65c65e0a467917f1276603956782434dc6630e10d80e219f0eb35208207e1a1664665,
0x7e5f14c35f216f25455600051455654d50954f55178179770273a3d333e49150b6785576795540d90dd3a54e63787017967005556ff25d7430bd3956d40db6d33da13211838c37e13007a3843d30005146686696653d33787963d30005145554b375d54d25d06878953a24f54659853b14054759946d59a59b59c59d59e3754d617c66500051476400c7827887900e80e77983d36654e13920a67804540cb5f07992922820c11403943d300051465b0e765c65e3c4660799663292282664665,
0x5b077964966f66e00625c71d0610037425b121669277602b1952bc5530005145533d355666575d7720a775c0a80a576e0724a027267854613667954754d5094c57953a439278c0e67393d300051400500653a25c53d06153e66500051476b55575d71d53a00374353b73d5566c46924f755600051454d54f5517975566686693cc4b366506824f1404e217c3756796784983500c10e73945560005140be0bd49146f3136680825041f802e4bd66966500051433e49150b7860c867831046d679,
0xe60a40a325d6693c25083960600ad1f84bd76400051473a6c16c06bf6be6bc3381bc4140340382cf7550005143fb1bc62b05462c3fa62e07a44934c14073a00051454d50b5575546bc6be6bf6c06c16c26c323f3fb17036e3701f171b00051413564a56449064b0d474475570200051406007855b55d74253e55f64a56066675153d64b64d53a64e65075e48b13943b0012722570c200f27466f0005145565af5b013948b1345b14fc66600051450443b19613448b55600051478b71b3d35af,
0x66936a78273a0a476478923d1423383361bc1c13fb2aa0310352cd71b0000e00dc39578900046f4bd1f87820007553360e00dc39578000075563163075500051400354158c25e54258d14258e58f5903383361bc1c141476400051473a00354158c25e54258d14258e35858f67259067333836e1bc1015024140c01f84e737512212a3c473a00051423d1420123586726310e667363036e76479873a6c16c06bf6be6bc3381bc1015020c03994e70c11222923c418d73a0005147550056680e4,
0x354158c06506046e54258d58e58f59055471b66866936a7820a831208a25e7641423583386721bc6732a32a236e36f1fa73a00050b55771b00051409555308006a08166f3107713050940a50a176700400653a70253b54d50954f55146e79771b00b25e01273a50b49055717055436e3701f15024140c01c178a33e0dd70200051414266866936a7820a473a54158c76454258d35858e67258f67359036e3381bc1015024140c01f84e737512212a3c473a00078075535873a00051471b668,
0x43e72a4ba51f6d15f05206d21872cd2af39371a15871a00051407d07e36b77100c24618819036f77e00051425923b0027710005147644410a476707c07d25e36b24677106507e25d00a00227423e01e19027236c0a14f87613c47670004404bc18b77100051424951f57275552006557444031277e00a01a01708a5760a10a224625e5780155792830b772f73f0843423440e676700051400300c23e76400051425d00a00201923e25e00808a27230f0a175500051400400500653a23e25c53b,
0x51400207c66005c23d65e01965b4254e16fe6f76fd6f86fa6fa0005140090075e86af6464272725e76ae6450a50a164427475b64301f66378c07c66065e65b78e39315873735864600051476771372a73771278077e77100c21b0560383fa00258c40f58d04858e47258f71059070f4ce70e78c0002d42cd04a78000007507135833634a0dc77e0005146726ab1586736ac3936ad65b4bf65c76700051471a0a80a544100b76427200771a0005147675e80090075e744027427206501f0a177e
]
private def chunks_g0_2 : List Nat := [
0x6fe50442707e03c3fa0380342cf6fe0005146fe05405907107e44b52c01d52d2122cf0386fe0004143fb6fa0342cf71a0000540593fa2c00484252cd03f0382cb6fe00051472a24951f01952025e2cd08a0756fa31905a0550c12cc0a30a628132e31e0130843fa2b10386fd0004143fb0386fa0005146685e36695e271a5df0605dd5dc64676425d00a00242723e0082720a50a163575b6336636326fa21b72a24905678051f01903852025e3fb08a07505a3193fa2cc0c10130a3281646000,
0x75b78a6e306035734365b0da65c4ce3c41876e30000e06e34ce1873c45f06e300044071b48e30e0655540da0a478935775b0005147646fe4fd44150b71b0a80a45546bc7896be6bf6c06c16c26c371a1d836f11911336e4e207c0d833b6fe00051406025d00a00223e0082720a50a16352746fd63307c07d63225e0200192700a471a6fe21b03e03c75b0592cb2c603f6fe00051450401e5f606607e70223c3fa5f501d6245f36255f162622562903062a2cd2cc0a679378a15e1bd33675b000,
0x906025d66300051473a6466fe0090075e86af2725e76ae0a16350a563327463201f6e307c07d52966466344023a06507e66075b00c78c2700a46460006630606630005140020035415422a32a204121a21b42505604822b66400051466000c7992700a466300077124007e66000051451f66452066352266052465e52765b5294e152a52900051478c79807107e44b24023f52c01d52d2602b62b501904903f42579900023b23c75b7980004f87613c478c00036c36d19075b00051476772a,
0x66300051454d50954f55105c06379764655c55e5605556e366300100354125d5420090045e82725e709a46764600051463664650a5556e366300100354125d5420090045915a95e82725e75925aa4672a30bf0c05935ac2745965ad13f01f5975ae4e636f73a6fe08a07c0757997710b479a7893953430d86460000b23074b40bd12f2753ca19079a00031939313c0d82703950bd7990002a236e1fa73a0004fd4b31dc6fe00005d0650603056e300051466300400623e66300051426743876c,
0x33407e2496fd7556fd00051406506044049013955f00055d55f55d00051479c50a55576c06355d79a79d55f25d43830548856208066856724966956a16a4ba79c0005145de66b70208b5dd66a5dc66839b0d413948a2674270015412725420c046b39c1c279d00066966a66a00051479b48839b0d47471390d633748a06007726762d79a35854162c54262b2a22a31c379c0000cf0d133779b0005145e85a91375e748a5aa5ab79a00051455b55c06355e5605556e376c74725d39b1370d1337,
0x4e86de6db66400051466300400500653a13566453d53b7556e348853e66300051456055d06306006576423e33246e5410d40d65424916fd0a807d31234308a75333675500029f3331c26fd00055b55d55d00025c74739b06356055b55d66400051466363679c56055d06379b55f7476fd0090071375e876833752b5e70a10a56350d713a3a827463301f63225975507107577e75415e07e66025266400d66300049007e30f75408a75500051476425d00a00252b76823e0a10a513a3a83390fd,
0x25e07774725d76800a76800001901542e42602879d00051400300b5b17685b21965b34275b46630005140a80a56943a713627227300b64600051464664a64b64d64e65075e66305c6e906d06955b55d6e87556e779d56156379e53e53d53a3ef2490090072720a10a52fd3ef0005143ef00b13b54a7700a12725465475493ef00056756a2fd30e0a879e00051466479c00413579124939b08b13b0d43403430f279d00024176c79c00051455b51f57252046157457575500051466b6df66a668,
0x5b17767680a40a82fd2ff52607352579151f5212af5ce02c2e079d0002e13a719376800051409564679f54a0cf0d01927680a00a252652579d00300b00c13b5b127242734377654613602d02c5483ae2af2e81a66460005142497a051f00a01752125d07725e01579d2835ce0b774f79d00027219201542725e6490777a000051400900727279f0002fd0a70a82fc6940786c47680000a10a52fd6630005146462fd5260a00a10a25252ff66307376800900727264600051424951f5215ce79d,
0x3c51127750005144885af5b01345b14fc7a500051453e53c7a17a406966608025d6490032d55b17a40005147a300300b7435b14227760c302c2d62af04a7a400051425d5af5b00777a239b1345b12d502e02d02c2347a300024925e0d40d63433581497a200079d1962d52e00247a100039b3a60cc79d00051456056106d06956366379e53e64600400500653a13553c79d24925d07707825e7a00180150a00a227c2852830110a80b72ff74f07125b6460002fd2fc0a77a000051400300b13b,
0x7a30770275b47a241439b0261345b25b37a300079d79f7477a20777a60005144fd7a502902706d06979c5727a479d79f1397a72720087a40005147a450200926713439b0d633b0f239c34077472a08b7a40000c00bf3142fd08b5752ae5737a400051400400653a1357a47a77a150b7a516406d0697757a624951f57252157352557552748e4ac52852a7750000290270282337a70002a702e0262d57a600051400300b13b7435b177533b4910c10c32fd6950bd26d3146986962ff170084361,
0x47750606494270290270282c27750004fd4400290270280652c277500051400a66e66e00055b74255d64655577576c7a37a41927a64fd0777a87a924925e2d501502402621b64600002e02c4147a900051400900742702e02c2af21b2c40447a80000690806667a600051425d6491920094277a40005147a47a306966608074725d39b0091342677a30005147a37a600913726713439b0d61967473434276e30780f202902755b39c77472a0c00c32fc4720732dc0bc0304767a300051425d,
0x100224425d06906e2412fc57200d57522657303a2ae2f50890b13027750005605625b30005b25b35b200051466e64977906305c76425d00a0020055b120f3fb02766e00051406505d77566e7a90050067a729e5b102402502600122d66e00051400300b5b15043fb02c77500051466e00300b23966e0005147a950400a66e40129e02666e0005140290270287a72340080262442a506366e0005147023ef5af5b064606305c7757647a966e25d06506046e0290272a5414026646000514009,
0x5b00ab0b156227d2812db5630c30067757a733b1984142a702a04922d5620001493a13a30f277500051477540102602f1982dc0b12db56320f00124421a06d0690520442a856300051400a13925d06e06a24157201701a2467a302a1945633430011342443a106d08b1ab2a82b005a5630002105633ff05b08b2b004904722b5630005142dc0080150ab21126f26b04b0c02e95630005615635610005145020ae2fc5755732ae08b2440080012147a30005140290270285b44145020260ae5b2,
0x5620005147a961d56313561b00500661925d06a06e2495727a302602f1985622dc4222140ab0b101701a02a1942db21105704b2ec2e97390c326a5620005142492a741451f5735211945755252fc5270ae5104941cc5284ac52a7a300051400113400d5621397a32dc0b12db3a17a419833b7531ab0ec33e06d0892a84132b005a5620002a704904422d7a400019702f02b3a22a722d0b10492db7a30005145620022dc25d19702f06e3a22a70d45733a05750ae2fc56200051455d5650025af,
0xb00c5b177656321642202902b20f00577a74255d66e56006906a2bc69219556300006106025c77a00051455b74255d56056113b56656856a66e19477a34306e0772fc3580ae0b00aa0f144427e3b014466e0005022af0ae2fc07841125c77b0490892c466e00002d02c6490770785022143fb06006a0ac0ae09702b2af2fc3020460b40b92ed56300051466e56555b74255d5b356156200300b00c7435b14227760b102c64926d50221406a06e0ac0ae02902b2af3022aa046089420248018,
0x2b105a05b41e08b2f42b214919774c3a20b17a300042f7ad3a20d71973435071490793587ad0000c30ab0b174f7752f47ad00056006d5617a056656a5687ac00051400a00200520f7ab00076a07907752b25d7aa0005144224fc00a13901701a25d06e07725e76a01506d22d7a32b105a05b41e08b2b22f419775335874c0ce0b13a27a80000495732db5750ad0af2fd2830c27a300051466e56066608025d00a0020055b120f66e00051406906a40e25d78b2bc00100502520f66e000514003,
0x55b74255d66e02602f1987ad25d07707825e2f606a0805604682f60005147a82490180157a37ac0ad0b10af7722832882f60a113a0582fc4300ae1955023bb1942f60005140020057ab5b25b47ad0005142dc0b17a325d00a0024227a800024907707825e3020ae0aa50274f1942f43581497a300051441402a02719466e7aa2495727a35b102500100222d66e0005147ab25d07707825e7a27ac0180157a821b22d1340067ad01a7a306d5b333650a56675316a56850c56a7a300025e2497a3,
0x2dc0031340ab0b12413a100d28127d1490c32f408908b3037a300006305c2a366e0005560255655b15625045630807790695b32a355d0635560005145af5b002502e02c64906a0802395b324300355d4010630292a35b10005b164906006a08074255d5565605560005145625040255630807ad5b100300c2165b100071d0692a306155d5602dc0ab0b174f5b100002902b21a56300002a02721a5620005145b102402502600100200322d0250005145625637a92f606025d0027ad5b12f6000,
0x51400200322d7a30005147a85625045637ad0037a374c66e06571d74c00051455b74255d1377ae71d7af2dc74c0b10792db2ae2c204974c0005607ac06d07266372b28600e00f2517af00007707874c5607ac56177225856600e00f56828256a0aa2fc7ae0005b220f5b47a80002dc0ab0b12db74f74c2ae2f41ab74c0007a35657a30005147a306555b74255d1375b35614222dc0031340ab0b124424100d28127d0c37752f408908b3037a300051477966e55b74255d1377475b3561422,
0xb146627d4ff28130b07508f0c32452d855602254d54f55145c7970844b94b61f95560005141371342f47755560005145af5b00252f600900400755674c02e02d02c6492af7ae04a0465657af0037a350877824102b04466e5722c455b55d57308a5b35615752fd06e2fc0c80ae2d72d90b12f60005145b20070465b45b53f94012105b605d06e00c5b755b55d57201456157326e5750ab0b12fc2810ae0190182d922b0447af0005140600777422c41370447a35b25b421b13b3433581ab7ae,
0x55e64a1371342f464b33765b1c713a65c5567750a00ab0aa2914c03c31fe18637a55600027d0a50a12cf4723c40ae7927750000ad0b10af28874c0005564670ac0ae06546674775435708f0f125f3a102201f0b128a55600054d54f5516af71379774c58e50a46713c5935965973433421c755e00055c55e55c00051454d6ae71258f59074c6726ab6736ac36f6ad1fe47237a5766d157b5786d257a74c0005143374ce1c770e34370f57971057847257674c00051446750430c0040ac0ae0ab,
0x3573b30f13b300051477505c05d7b075974700c13b3436c435765b75733e1380f165c0ed3b33407af08672b6e624d3c12913c317a14c1864d77750000ab0b13b32ce04d1a62af3b30000510413ff7b00004580a20b031729106f02225f7af0005142393f94ce0650417752a252b33779b2f413a4cc75765b1dc08a65c37d25f18777500051406377813b3436c465b33e4cc65c0ed11634008672b6e63c377500051400200358c24177858d51f57200d75566e05c0635205745b32af55c04d056,
0x5ad5975ae36f1fe37a4dc6d11c76d23423b30003153290a27b300051406377800c7b20aa0a772b78908634033b33e0ed7b200029102302223a2920860a50a82b53230400af2d27b200051405d05c7757b077804d05600c7af26e7b12910ae0b00aa0a772b47e29206b04801f4720a150027d0532120144043fe0407b10000230222927720a506f5002420532122170187b10000ab0b12ce7af0002af2c304877500051464a13764b64d64e65075e6526537754fc05d05c7477b075913b743343,
0xb056f51a56e51d2d02d851e3963971c63b30000520442237b800051413713b6c433b33e5640ec39f7b70005147720a50a827d0ab0a90a05073167b25935ac06f06b5965ad2422517b613713b1383577b200051454d5975ae7b565b14665c4e337a1847b600034350c1741554e37b500003a0402b57b40003f90a50a728627d0230a923a2d008603a0402b57b20002822920ab7b10005143b37b154d54f5512393f94fc79706561904103b77561c7af61e6206216226234cc7b27b35935ac596,
0xb126d01802001224140324200c01b04806d06f7b14110bf27d3227b951954d6cd51a6cc51d6c951e6c74e36c57ba00051413613813b3507b900051426e74300600824124475505c7b200051400200325d5560005140090040075915a95e85e75925aa5563b355b74261d75564a61c24164b61913b7703fe6096076083b30003b355c0995b356105c7437783b30005143b366e77824300c06577505621151556b02101b51856c7b17b24240ab0b127d2810bf0c30187b72d97b83ff03f47e2ba,
0xda0d83f53941c37c00001c11bc0f03577bf00051464a74713b64b64d6c433b64e65b69565065c69775e3a10ec33e05c7706987be00051475501501801905c05d4202112120ac01427d0c32dd0417b00515875a422b5885a55895a658a5a77bd7476921bf0cd3a17bd00054d54f55169b58b5a879769a7bd1f13d01774d114914a3997bd0005143cf1774bf4d16996956977bd00025d2490197bc00051400b00a25d7bb0005145027750ac0ae0564205155187ba00b0172497ba0005147b20ab,
0x65b6b665c6b86b96ba6bb7c054601e5477c153a5875a453b5885a52a75895a67bf58a5a758b5a83721f83d03e317e0d94d27c00005143fe24254d61903e06f61c2be61e7bf6206216226233721f83d03e317e0d94d27c10005147c03fe61961c61e6206216226233727c121104103b7af7c000051456b01b18456c27d4494e356e0c308656f2d32c003f7c100051400553a5875a401253b5885a54202112542a75895a66cb04d6c97bf58a5a77af6c758b5a80516c537222b1f81fe3d03e31f6,
0x5147b021151501b02051827d4497b80c306b3ff2d103e51c2bb51a7c10005142dd7af0c35cf27d5d06cd00051454601e5477c124251e06f03e2be2bb56f51d21104d0412ce51e0005143fe2aa0482ba56f08f51d32b31d21142004d0c87b152c52f5315345355374e253851e00051451556b6cd51856c51a56e51d6cc51e6c94e36c76c551d00051454d53a5875a459853b5885a55992aa5895a658a5a758b5a833b4d11c155a5595585540dc3941504d23af59e59a59d59b7c1000514726,
0x7923c47c10005146197bd61a7ba24400c21101b02128227d0a57c00005147ba24900821101b0212822420a80a50a777232306f0a23f931603e0ac2d07ba00004103b2ce7bd0000160152122810137ba0004544440a26cd0005144fc7b27ba0ab0b105405926d7bc00c7be7bd54d50954f55179105c79751e0ac0ae4202d10120200c324206f32256f51d51e0005144447c051e6cd7c100553a5875a401225453b5885a54205895a658a5a758b5a833b4d155a5595585540e078933c74508f51e,
0xa10ba27d7cb00051424979113b0866c433e33b3400ed7ca00051474255d62d7c744906c06875524944413b6626c466133b65e65b7c90005147c674255d62d7c744906c06975524944413b6626c466133b65e65b7c80004fc5607c700051405c0633f923e0067c600051462b63e05a62c63f62e64063064163164261661600051424f54d0053f906f2b76106126146156166174d761861600006b08429f7c50000590532147c40005142cd7c16d16d23923931c57c30003c37921f73827c2000,
0x4d04f0442cf2ce7af7720ad2697d00007d04447d151e4200b67d00000a10a24797d10002bc0ac0ae04d2d12d04202b30c005a03e4cb7c52cf7727d000051424f4494ff0057ab4fd0540ac2d10c00c944831a51e5460af5477ba2aa04d7ba0005147ce24f4490057ab4fd2100540ac2d10c04480167b92497cf0005147ca7cc21001675913b6c433e33b0d20ed35734013808678f7ce00051400c0060082447cd00051400513571d78f13b08633e33b3400ed7cc0002100160143ff04f2cd2d4,
0x4b0152162257af0517d000070246c2d60ba7d40000b126b01501901827e21142004d7af05122551e7330b87d000051479154f5510862ac29f7d00057d47d644427e0b873151e4227310007d30ac0ae7d52d10c951e4227d60005145b90586d004b5ba5bc6cf2cf6cc0bf3225be6c95c15c24e36c76c57d50006cd7d37727d205804b2cf7d40007024710c97d30005140ac0ae2d12d00c00c905a27d5465472aa47856f51d21104d4ff2cf7c57727d200020f4fd3fe0560482c056f51d2117d0,
0x4f0197d208f25e7d413813b4a33500d270200054d54f55178c4e377d7877540e47d40002bb06b0842a17d200051442043826c0c301806b43f54601654721747804103f56f2b00862464177b954d51d7d00003787337cf0007ba7020c40c92d17c80000ac0ae2d07ba0005147c87cd7ba7cf7c554d73151f5202a77d07d27d47d60ac0ae0867d525c2d87ab0c951e7310005147727cb00578f0867d37d20ac0ae7d57d20005147d07727cb00527e0a20a62cc7c37d00007d426c0b17d026b056,
0x7976216226237bf26c0b17bd27f21121601851e4440b60ba2d17020005147c02d02d10a77d54cc55406b5585597d60ba0a127d7b172954601e56f51d5472112be04d0412297bf55a4d17bf0005147bf65b3e365c1f83727bf0005144445b851f65b52065c2cd2b13c43722007d600078933e33b0d97d50000ad7c07330b67c00007ca7d00af27f7bd0182117d000051427e1380194a351127f6720d21750b167349d26c4bf0a17d00005147027cf2d02d10ba43e51f5207d076b0a630f2cd454,
0x7d70000c50a72d07d60005147c970205e0660674fc23e0060083f923903e03c00a24f7c00833fa0176cd7ba43e0a20a127c7310005147bb7027317d07c024f4490057c803e4fd0ac2d10c90c031b44807e54647854770200003c0547ab24f06807b29f7d000007b06807a2a17c000051407d0690637c623e03c0062a123907e73100051473161903e03c61a61c70206305c4fc7647bc7bf23d64644108a0c60a82d130f0ba7020007ba7b327f0b17bf0007c87cd4497027d061e54d54f551620,
0x7af0c10a82737dc0000c40c50ac2e27db0005147d95b903c0545ba7ab24f07107306c25423e0087d90005147d244907207107306c3fa23e7644fc5600087d97b355d0667db0a10c144427f0187d90005147da0ad27f0186cd44400a0b627d7db0005142730c627232400a0a627c7da0002d172972772a7d900051462d06105e06623e4fc0087d80830727d205a7d92d17290c07d20000c40c52d40c00cb3247d90007d77d27d60c404f2d40c00cb3247d200051424f24e00a7d80002d02d10cb,
0x2243190490c12ce7de00027c4260a204f7de7de0005142d17d70cb0c90c005a03e27d21000a7bb01a24f27c0830720a22a03fa3287de7df5cf5f75d25f85d45f95d75fa7dd64a13a13964b64d33964e6516507e000042b7af0517df00021b4370514370005142700a82cf4295cf5f70205d25f823d5d45f908a5d75fa7dd13a13933935d35e0df7de00054d5d85fb4e27dd0005145b903c0550545ba21020f7ab01a00b24f07207107306c23e4fc0086cd7db4520a60a23284fe0470422ce2cf,
0x7dc7d97de44907107306c3fa2a023e7644fc6cd0087b37e127d7e20b17df27f7bd04d01821b4440510ba2d36cd0005142730c60a82d10ba44451f5202cd04f42b42603b7e20000a10c144427f0187e100051400a0176cd6cd00051462d06105c06623e7644fc0087e00c40c50ac7de24f44b00a7de0000720713fa2a07e17de0177bd03b0b72cf27104f02042b23d0c108a3197de00028243b2720200a123d28107c08a0c13197e100051401700a7de0c00a12d442527104f02021b23d04d08a,
0x7cf6460c90c42d103c05420f6cd00051461e0ac61c61921020f0160542d10c90c027d7cf0004490720710737917d975527f7dc4fc05c78f75d0b10af32975d00041f75d03e03c7cf7d72c12bb5012d17e20ba72a4bf50c1e814714650e3531b475d0001751743843881ea7e20000d80db0dc3457e10005147b30b10c16467de05c23e7640087dc7dc0007cf7297de0002730a87dc03e03c2c17e27dc00051420f2734260540c604f2d10ba4442cd51f5207dc0005140197bc25c00c7d9000514,
0x2a605104721b2cd04b0bf42b7e30005144490717c007b0685b903c0550547cf4fc23e7645ba2107ab00825401a27e07c0a22a62780470a82cd7e00005147dc7e04490717c007b0685b903c0547cf4fc23e5ba2107ab00825401a27e07c0a22a64250477dc00051462d05e0664fc23e7640087e000a24f0717c007b5b903c0550545ba2107db25445201a07c0a22a64250477e00007cf7d27c07e044b0c47e00007bb6467cf7c04490c90c42d17dc00003c05420f7cf0006cd7bb75d62d061791
]
private def chunks_g0_3 : List Nat := [
0x7d807e08229d0610677cd7e326c0ab0be0bd3137e30005146e60a40a37e303e2d02cc0a952031131351f0c32777e300020f2433f94fd3ff72b0ab07e0820a904f29d2c02ad06704806f7cd2cd32226c0a57e300006306955d7c77e00005140080162777dc00073166561f6cd7dc06107362d4497310005147e07dc62d0ac61e61c6197e37cf7c02d10c90c044b27d07e0825462a154705c4787dc0005147e000b00a7bb05e06625c24f4fc0080717c007b5b90550545ba2a525445207c0a2,
0x24f7e300a62d0610677cd7c805a03e4fd3f90a972b0ab2d10c90c026e0a432506f4022ad08224354601e54725047807f7e300003c0547cf7ab7bb24f0857e50005147c024f00a7e30085465477e50a972b0ab2d12d00b303e7dc2107e30005147c07e60a46e60a37e52104fd0160614255c55c35c47e500051403e2cc52051f2782777e50be0610677e47e500026c41f0be0bd2d12680b20162787e50610677e47e600051474265f13b65e65b3a43ac1a17e50003110c132b2d307f03f2ba7e4,
0x720714fc72d0a40a02703d30005147c07e824f00a3d307d07c0692504fc23e7642a10190a40a007e2700ab7e754d54f55164279736f36e18c3d300051413813a3564aa0d47e70003d303e7c805e0667d22393d30007ab7e74fd3d37d23d30000c90c42d17e80000a90ab7ba2d105a0b30c90c07e550024e07e08206650132147d2c00af0510360482cd7e70a84230180202197e70004517e60211b221952b54d5297e700049c4a01557e600051400854645d54707e4787e50005147e57c07e0,
0x4560be2d141d7ed7427496c413b41d00051451f0165202cc05a7800c70a57722d350006f05121141d02141d0005144255c30485c47ec5c67d85c97b95ca5cc54d4e15cd7ed00007e0822c07ec00051400a0a972b0ab2d02d145632905a0b300c0080af24e07e0825012c04630480662cd4570a826b0190202197eb00007c0692504fc7640190a40a02787ea00051403c0547cf2107ab00b01a24f0684fc0a40a02787e900051462d6406413d303c0550547cf7d02107ab7db00b7bb01a24f05e,
0x2684e83cd1807ef2d332b03f04107f2bf7950000c10c70b750e0d90dd3937ef0005146a90a36a87956a75b855455955879500051474252b7475de1380cf0d233e33d7573470f307e3537ee0005147eb74255d61369e1387c761207061029b04f40713634769c6d469d6d37ed00051406605e7d823e0087eb00051451f57252052257452357605e2cc4fc0a374900051421020f7eb41f0a00a30a441d74951f01652052224e52306641d0005144252705c37645c405e5c574900051445700c764,
0xb20b32d17e30004443167550a40bd06126c7cd7d30000860730857cd78b7d003e7e40bb0a90b230e7d000041d29f06b0a90ab0aa2d10b33180a426c26e7e87d00007d34710be0b326c30e0a441d0005143d300566524f7d07c03d30005147e33d37e97c024f7ea00a7ed41d5dc03e5dd7e47ee0bb0a90b245700c7644566aa0be79524e7ec03f2d30c10c75002d404f3d30002d02d10bc7e40005145f20085f14560be0bd2d14577e47b95df54d54f5515e26e57975e36e46e26e06de6db795,
0x663170ab0be2732702750c101a01828d2397d27c80005147bb6167e978f7917e87c800501951f64603e5200ab0aa7d03170727c56160007d02507d00003153160bd7e90005147e87c864603e05a0a90ab0aa2102cd4733170160bf7d000c7cd4510750a432126d0af7d000050026e4fe23e06f06e0a42a878f45147407504d44e7e64087e21b21b450c3561477d00005147d37d07e862d7c824f64606103e05a0057ab0aa3f951e0a431806f2a852004851f61644713813b3573500d2616000,
0x51f7557d952005c23d76423e4fc08a25d0060a00a30a47cf3162cc4747e864005a6466412b20ab7d052b74713813a3c13591027d000054d54f55164279736f1fe37a38c1757d000051408b06362d7554440b20b37e33015b95bd5ba5bc6160005146165b903c0545ba7ab24f7c878f71d08607300c7c541d0a90ab0aa2882690a20a431841d00051408306c0852547710087c80007e36167c806762d7554446160007c87ed24f7c800051408306c76423e4fc7c72a13fa0060080a30a455d084,
0x7e862d62e64005e06663064123e4fc7640060080a30a43ee0832a10843170ab0be2732700a551f2d452005a2cc3ee00051424f00a3fc2393ee4fe2700480a90ab7ba7e703e05a54d54f55164279736f7d208a0752532b72c53fa47c04d0200af4373ee00023d36e18c7d200051451f01952023d2cc07503e05a2a02102cd0c50bf2d12872730be66d6e13267e766c6e00af54d54f55164263166a43779736f4ce6681fe1906de6db3ee0da15b3923ee0003493560f50f63ee3ee0005147bb791,
0x51424f40800261041d7eb6120707556132fd2480bf00844843700051479151f5202ae2af04d41d00051406905c06d74275579124840306c13a60724f6081386093593562fd1020fd0f70c50ca0bf3b63ee00051462b63e62c63f7313d341d6167d03ee0a07e34fc03c05406c7ab24f3d300051443762d3ee05e06603c05505423e4fc7647c67ab3fc7db0060a424f21008307201a72d2703ee0005143154440ab0be0bd51f75552005e23e4fc7640060080a32732cc0a505a2d4437000514,
0x5530ac0ab2d10c07e550024e07e44e47d04d4147430a47e66781b46794a24c365465555300051461673179141d78b7d978f51f2270055202ae2af04105120f2100560167e37e850072a0952d10ac61600051406c05e40861361061273100051461673106c05e0702ff7550bf24844800861600051479141d78b7d978f51f2270055202ae2af04105120f2100560167e842b2810b473100051443706c79141d78b7d978f51f2270055202ae2af04105120f2100560167e842b09572a0ac2d1616,
0x7e70005147d07e77e864644b0ac07e2d10c04484785f25f17d000051403904204b2107e72c341442500c0ae0ac21f2cc7ea5467b954754d2aa7c30bf31a0af7ed7ee2132501ee1f61fa0753887e700051417e50e4c11506d33946d47ee0003c53c91e57ed0004487d808207e0c00bf3272d40af0572d37ea0000190162134480570bf2cd7e700051455351604b03904251541421000c4137d00190162130510575002cd0bf7d00004250ac0ab45307e07f7d82502c401e0572197d00005147e8,
0x61061261305c4fc0a00a32cc7f10003fb05c0697554037ea00004a0450432257d000043f44e0af08f32e61600004204b2af5530005143ee61606840824f00a00555305e0707317422ff64a1380bf64b4484ad1366d33476d43ee0005147d06e67ea5530b25b903904b5ba41f4140ab00c2695530005147e75b903904204b5ba21041f4140ae0ac00c7ea2690167b90b154d7f00c00bf2d32d40577ea00031a0b828101e7ee2197ed0572d27f00005147e864644b0ac07e2d10c04484785f25f1,
0x5de7c97c900051400a24f08506c0834fc7c755d0662a504e42b2240a50a12cf0553fa0174fe0492ce2a40c108a3197f40005140697e007c4fc7c723d55d0662a52a43fc04e00a4ff42b22407a0a50a10492cd2cc0550a63fa2800207f30005147bb7f17d07ea05005905b22504e21600c00621a7cf7bf0697e03fc2a007e7bf0007bc24921525e75503f08908a05c2bf4fc0757bf6464410c60a82d030f0a60a12ed7bf00051400854654754954a05c06323e7f20005147d07ea05005905b225,
0x5147317c90087ea23e7c706755d73100051405e06c74269e24f13813634769c6d469d6d37ea0003fb73173100051405905b0507c922540c6100666126137c900051400b00a24f08506c7c825c4fc5150170060a00a45162782707ba7c90005147f27bf7ea05005b7c97f100b00a24f08506c08325c4fc0060a00a30a42cc52004351f2242782700490ac0ab2d23260af7bf0007ea3fb73104306c4ff7ea00051462b05005905b62c7f37f422504e21600621a5dc5dd7c905c0663fc7c9000,
0x50f17514650c7f500051417465550c6541474a17f40004c63c71f77f300051454d64b64a7f100051441d04e04c0682142c27d844800c08207e0c00bf41404b7ba2c164606f0c432e44d5012d00200a621341f03f7ea0005147317c95023fb05e06c0702ff4620bf04e44821400873100051462b05905005b62c7c97c755d0660672bd2a53fc7eb23e00a7c808307208400665129e23a54d54f55179775b18236a3711dc7c900051413913a64a33964b64d65164e65065100005e06c62d4497c9,
0x2cf7c35767d10a25785797fa4e33961c01c54e64a84f808f3ee00077d34333b0e47fa0002d02d13973961c67f90005147911367b913801935025e0d708f3592a81c97b90005014782bb0c00bf7f80a10b426f7f80005147d07ea4087f606b0684032af2ae0190532135002257b00410c00bf05607173b5012bb7f80a10b441f26d0ae0b87f36556544a11381c03967ea0007f77c30ae7f541f7f800051452b1380d234e65414665550c3c817511d3847f70000ac0c46467f60007c30a67f44c6,
0x74c0d013b33b33e0f11360ed7ff44f0c00a13a37fb0000b80a23a17ff0005141380197fc13b7590161367fd49d0b80a20b926d7fe0000c00a126a7fd0005146460c90b87fb1387fc13b75901613626a49d0a17fb0003573500d27fc00051469271d2890d013b01633b44f14a7747fb00051401613624613b6c433e7ea00051451551d51651d0005143ee7bb78f7f60057ea00854641354704e40806806b79151f5720197550165205742132af0417ab0567f807156f4fd7b951d0ae7ba420772,
0x69200c13b0d07fb01301880577980033b33e65b1466781360ed65c50f67924d34018408438737a4d31167fb00051406172778f80300713744f3430c00b48010f114a3a38050005147fb06177a2591370757547fb00051400200371d8040005140b80b97ff26d7d91491372f48030005147cd7fb0130188001387fc13b7590161368020a10a249d80000080149d0b80b926d8020000c00b426f80100051469271d0210d013b33b33e1360d20ed24d75434008608f25f8000005147fe7fb69271d,
0x80506172777a8031377353430b40f139f7fe00051469233b33e0f113680244f4540a10b47b78050000b97ff8020005141380197fc7fe13b77875913680026b0a10a249d7fe0000b40b949d8000005140617274188030d213749d26b0b47fe0005147f67fb1380197fc13b0d78005b95ba7fe06141813725e0753531ba1b74147fb0005148007fc0617274188030d213749d25e0c00bf07576d5013533273c01460f31033473440848000005148007595460161365478024780a180000051471d,
0x5145034540071375e844f5e70a10b439f48a1bf06847f24d07f01b2548050005147fe69271d0d000c13b80580345400713744f3430a10b40f139f7fe0005140b80a20b97ff0f164626e3430ab13774f7918030005140051387fc13b0d724924113752b4a30610790730a20b955b2fe32b3a00bd7fe00051451f5725205745225755247fb7fe0b60b780313801926d0a10a24a349d0d27fb00051471d6920b700c13b0d080506177a1373430f180239f7350a18030005147fe71d69200c13b0d0,
0x8067cd8071380d071d80575713b0b80a20b933e6463a21360d20ab48a06824d31d01b07f2547fe0005147fc13b0d77787594571368008070b80a26463a243a0ab06831d34707f0f334e80700049d0a143a26c0680bd31c8070005148061387fc0d780732a4a30d213749d0a143a06831c3470b20bd0f339d8060005140b80a20b96463a20ab74f4186720d213767343a0683474c26d46d380700051469271d80500c0b80a20b964626e0ab74f78f0071375e848a5e706847624d52d52c806000,
0x1368080bf8050ff34e07f07a07e31f5ab00049e3af07e0f334e80800051464661f74f0ae4186720d26736746765c661e5c461c5c36192188068050bf49e3b73af08207e1030f33548060001c915e2198060005141380d071d13b7430ab80633e61f74f78f0040075a95e88075e70bf5aa8055ab15e5c661e2825c461c52c5c361952d2192ce1c45ab00027d2863b73af14c8070005141360fa8050bf27d45001b07e2548060005143b46d46d33c63c518d28252c52d2ce2cf1fb8050005147fe,
0xf36d414f4f46d32503811894f40005147f141806107355b34969c6d46d369d4ad69e8090005146786b01360d26796b17594180610736b272132339d0bd8080008067f631a32107a8060007f67960c00bf80674f4180d280833908207e30880600006831e34706f0f339e34e10307e35d80800051477875913680645f18911726f25e18007f4d234e3270cf0e107b3498060005143c56d36716d40ae3474380688060005147f68027960b90b826d6460ae5ab7fc69213b0d70053a20ab806759,
0x5140a00b30b277f80b80680a34869c6d46d369d69e06177a4580040070ab24d26839c14f80600006807a07b30880b0005146925036786b01360d20d36796b144f6b206177a3395e80685e724d52c01b52d25407f3582b61bf80a00051433233d06a06813624d01b2880ab0bd4918060005146927fc5117f613b0050d77968060b380877f4f433d2390cf06872139d0ab0bd4414f400008207e32777f00051469280951177f6721376736746760614a70ab0bd26839c32d10307b082347351,
0x39c16073500051424d52c01b52d52f25453207577a7541378080005145f20070085465f177a54955b54b54c80600051444f7353230bd00707328824f01b7350005140051387fc13b2492411378095ab0005145ab4f47f60b479632107a31a8061387fc49d0d713b8084f400051471d6920d000c13b8068060005144f47f60d013879671d50300c13b80680c74f33e1360d244f80a0b524d80b4f400051425c7357f60c000713777f80a24024d06880c00051452c01b52d2542ce07f1bf35880a,
0x5147354e34a10750714f831c49a0bf6d43c66d37fb00032131a07173500051474764a64d64e65075e7fb7fe7f66774f47358035ab4f400051471d69200c13b0d080380680832131a07180300051400c0b40bf74f25c13775407525901b02128080800051433b33e0f10ed13644f0b40a10b53a38060008028030f133b8030005145ab0b30a053369271d0d000c13b7358028030f133b7350005147351360d244f3430b40f10ed3a373500051433e73580680807107307225c72d35224a004268,
0x7f60bf73580a0005147fb31c32a07107280a4a351180c6720c87726737354a10b50b46540f33cf6554e21213c812612437b7fb00077d34e0f73533950f580c0005148060b60b70c877d80815b25824b00801925b28101380a00035534f0f50f939480800051473572731c0b50b480307100725802326f26a15a4e41891834c68060007bc26b8030007f67357270b50bf0b450a77d7fb4e374a80306f06b31e7fb0007fe24b25801901626f80300015b3960ae2684e802373f7913441477fe000,
0x6f06b31e8100000750714f876131e3c63cb06f12612437b80f0005144a10750714f849a3c66d46d380e00032a31c07107280e4a380c7720c83214a10b515580d5015021b780c00080e0b60b70c877d80815b25b24a01b01928180e0007273210b50b480650a80e79126b01980e00080d1558084e33970e874a1811034c780e00026a25b02380d0000dc0de39480815a15526f26b25b0238060005147fb78980a32a31c0a80c80710727358064a10b50b44a380300715225826a0237fb000,
0x26b01980f0000f37263940e75575584d155955a80c0005140e00dc0da3940e715a33c26b08f5e85055e71bf47e8060003210a10b50b47fe32731c08480c8068037787fe00051480c5546540f37266554e23943c80e711b5574d180c00080854f5515524e939e15b10325b51039f18115a26b80c0000bf78977d50a4e981074a7fe7fe0007fe80825b24a0e81741474d17fe0005140617fb00c80c7f680a72773578977d0b50b450a4e939e80e74a81080f7fe80825b0e85154e85160ae7227fb,
0x6c76c96cc6cf6d08130ba81450224823e01962828162652c01462552d6242cf21204f0592e98110005140075e80b150027d5e752c52d2ce7b00442ae8140005142d13978130075e85005e70530452ae81300051450224823e05005b1be51f14775505c06b2be3433425201c72b08130005144fd43f71b5461a25474798120005148110b40b109543f0ba00726a79101681100051480f80631c0075e855450a06b5e780c47e4e36c56c76c96cc6cf6d04200360322b02b104d7b02ce811000791,
0x7fe56f51d81157a7890dc0de0ca0bf4e24e53963231246540a86552693c80ba6468140b124826d01957a00055481357a2690b40b181257a00051480c50a4e305c6c574a7cd6c72696c96cc6cf6d057a7915e85e757b0ae7f90ba0c081457a0004fd71b7bd1a22c257b00051451f57201952057426d5760ba5787f957957a0ca57b3721231303c657a0005146e60a18123230ae0a877d3960e815b5574cc28406b5465065471c047981300051431c32932a8110a10a878977d5544e38126c50b1,
0x8140004f87613c61111233728130005142690b143f8124fd00754655450254703c47942019b8110005148117fe0b432156f51d2690b143f8124fd5465545477890dc0de4790ca4e24e51a211250b7fe0000a13233210a856f51d78981355481100051457b55450a80c4e37fe39615b71c0ba0c031a28606b5465065471c04797fe0003970f44e267171c71c0005140ae0ca71b0e73944e46d412f6d33c67fe00051400a0027890dc0de0ca4e23944e539615a12465426d6550ba3c857b000514,
0x31c0862928120a880c8063213270b529200051455480c4e381474a3c54e211f12f68753537237368853412e68953168a68b2ce52f1ee52c8160b52d132739756f08f0eb51d4d126a0e74a41be15942c80c0008153214e30ba56f12f2d139751d3731b10eb26a08f4d10e74a41be15942c81600028127d3d517e81500077d4e38143c63c512f8120000b432156f51d8110a878977d5544e38128148130b14e23c608f13012d32e37a38c0ba11e1752923d524117f14e27d29200011112311a372,
0xb12690a877d3b84e30f58144e24c400051443f4fd4bb5461d95474798060005147fe7f68120ca0bf32132331a49d56f0a867851d6794c406b50a4fc19a19d4792aa03603f2d24c40005144c418a2845065461f75474794c40005144a332a31c6727fe6733cf12118911772426b0b60ba26f1593993970ef0e54d17fe0005140a10a849d5390f76d33b26d47fe0005142927f60b732a31c0c85397896d35546d43940f10e75575584d155955a57a0005143c63c54e253968753900057a7fe32a,
0x16253728253452c53152d52f6b500024216218d4de4de0003c54e21890f30dc0f56b33e54d974012937537e53974508f2421621914de6b40005146c563d1836c76c934e63c6786b063863b6796b163763a6b36356396b46b540a6336326b30007fb0b58124e20f34e371c3967fb0008143c73c812481200051457a6d38146d44e33c73940fe1123af67815067927d37517c7fb0003c54e214e0f381527d4e312e17e74a37557a0005147fb7cd57a5114c40b40b780032332167856f67951d806,
0x12981b0004d96b381a00051427d50052c52d2ce0510442ae8190005142417fb7f66cb6b48164e239481881750a4fc43a78919d5e80c84815e76b40005144984991500fa67227d39567317c0c84c881800051454d4e206b5383253245370c80645343952f653116228252c52d52f8170005140dc6d414e50a6d327d3c501e7ee28206b0c83258160000b56b415a3983943990f46b40005146b46711896d38144de6d43946b508f4d93840ff72611c12a3db6b400051431d74554d4e22f6395538,
0xf31007216b434b67239a6730bf4b580f32b06f0070230bd2586ea8230005143974e356f51d6b46c572e14f6c71596c96cc6cf6d02d11b11be4088220003473490f86b40005144c40b80a20b955526d0b00196b474f7910075e85e78190b581d67115a18981e82181c0bf77d4e339671c4c400051482065465538838412982100034e3973530fb8200000f30f535381f0007f66cb81c81b81e0003983943990f481d0003c567167100081b18981b00007107531d81c00051481a654655388384,
0x6693cd4bd1304be4e608f1620260866b414f1b18251895052501f65e82b55e70260003814e41f41a32b68250000264e41a373750515901924802600051432b0051897f65051f604103d4832c203403802603e05005922a2372ed01c09a7930bf2767ba0260005140056545c20f31000fe7974fd6555c13c04a84e63c85be6b408f06f5bc0686d70865b96d52d14206d369169068e68d68c55471b0e50e44e435618912112a0fb1c85053f11f61312c24d503e1ac2b0824000514061075071822,
0x82300080d15582379124a02382400001617825837918f12b38582300025b80d18f1602483da17880d0005148238208216541001217241896550b826f3c84b43260bd32a0bf4e64a812a06f73438537918a19024a25b0161552588210000618237cd0b864626e0ab82300032751154d5094a10670861211170f37216b43470e43990ec4d182300051456f51d26a8237cd2690bd0ab4416467484fd4380b851132a0bf8243974e36c58146c76c96cc6cf6d02d142069169068e68d68c55471b668
]
private def chunks_g0_4 : List Nat := [
0xfb0fd02339a2840ca02600051402682156f51d82326a00c0087cd4510610710750bd82272175f6541596554e73ce1900260008252690b80bd3238230005143210b864682526d0aa00c0087cd3227bc44e0610728207211528210005140268214e43ca8230617cd8250b83274a10860f31007216b467239a6730bf3cf02600026e6460ab8250005148200ef6541006554b48230b864626d0ab1543ce26e26a1908230005143260bd0ab32a2680bf3c04e64a806f73482400c008823258791023,
0x34a4d70f111b4d58280005144e36c54f86c74e66c90e01626cc55450a6cf6d04208274e40e74e85578270005147f132305f06111f11579378b6463c44e82760b65e35e25df5dd5dc4290380350375082e34832be00c03206f26477f2af24c05901621a82700044107107575f45e15a39915934a0eb0f63428260005147cd00c07107575f8214e71611593420f10eb34a82100019018837911b6708210005140260b40b980032132356f51d0bd82326a00c0087cd0610710754a732982272175f,
0x5082a0005144421624e64921916684bd6698270005148218258232690b80c10bd0ab32a32d8260bf82b8274fd82a08f4421624e64921916684bd6698260003ca45f82b00082d08482b82918882a3814e381482a00051482c79151f0195205050412ae2b003e82d0005140231886af24a6ae1471786ad4d56ac6ab82c00082982a1884e339711f8281594d50eb82b0000f310082839a82a0007910140192508290005148210750718276540f310065539a3c88282487d9014250827000188159,
0x38b3ce38e12d82f00051482d06182e0b864682526d0aa00815a39839910315b0de28639f0bf82d0003263210bd0bf32a82e0005147cd8250b83213270bf32a0bd26932926c5150867785166ea7f94e339772b18126851015982d0000b40b932182a00051456f51d26a8260617cd8238252690b80bd0ab32a44132d4384fd0bf82708608f82a5c20f35c15be5bc5b942069169068e68d68c55471b0e70e434a8260005144e36c54f86c74e66c90e06cc5546cf71b6d01a22d14204830342b52b3,
0x83306b83462b63e62c63f62e6406306416316424d582400040841d83400080d83325818437a37c13383300051418f15b1383da54d83300051483483150c0607276541008336553db0728247348240005142af5087181557175017161b77154d57148340001ba2d183241d03404d05921683300040740805083200083019083000039739a10083100051416113883054d7911471783423791031333da8300001881594db83000064682526d54f5510ab2f67cd15a7970614e472d30772418c06f,
0x6d237e60e17512160d4e460a0e715a60826b6074033fe03c03e47c7ba1d950b83000051482c6b60da1476b85546b96ba6bb4033fe03c03e47c2d01a272b71b8300008243da1241333804d51180f84d10e70e44e43984e334f12f72b37343806f82c0000e80de4d15545578240003260bd0ab32a26883082444143882706f82c79101617814a83380d4e315580d00082482c1881590728354d53790eb1264d78240005146d111b6d24d73420f583500051479123e14a17851f0160145208244e3,
0xe81a235247c06b5532b58260005148243da34534333b1336ab6680e437a6ac6694e36ad13018437344e06f0a14b58260005144c46d90b30a00b202682682a82f82d0b883182b32780d0610868307cd0075e87788335e782c6b60da1470f16b84e46b96ba6bb2af3fe7b483626a26f1551834e380d00015902318822137a1c71fe3e883600051454f5510096d111b11d1227972436d237e0661214e43d00e715a0b633b26f1591884d70f30dc0f439655472b71b8330005148306d111b11d60f,
0x5c21885c13795be5bc5b92d14201ff2ae2c20328300000ba0b50b36468190b90b173526e7cd82c00051482a8260617277ff3436726ab6736ac3796ad12b1263cf4b582c82d0ba0b50b381982600078b8043973990ff15215a39a50126d5531b90b82ce82e82d0001031590f835250e06b0b538026f18982c0005146b60da0f10f06b87ff3a16b93260ba6ba3996bb0eb2af2ae3940ab26818837a3791fe7ff0005142448266b60da1470f10f06b87ff6b93216ba0a10b56bb50a3993fe0ed33e,
0x5345355374e25386160007543608130f84e333e0e483900032932c59308f5967545978380005143945396d46d383700083083706107582c75426a1598300005148362447cd26983383726a1591883433584dc1470ed08f33e2426681916693738370005142430ba0b50b306664627d39452c5350f452d52f53439853172b8370005148300618367cd2698333994e40ba0b50b350027d39452c5356d452d52f5346d32ce5314c11e98300000e70f133b8360000b40b143f83300051482c39726a,
0x4b44e305c0f30e415233e77a77a00051454f55114f67215979724f6735390ca4b527e06b8027e18330000b40b982a83826926a8330b11804384bb80605e3d73111110bd3d480600056f51d83800051400a0020050ba2670b18264e48243da7243981241330cb0b03d68300000da0f03a18260000f00eb0ed3af53700051452c52d52f5315345355374e25385350005140075915e86af5e76ae82659256f51d8300a26e60a00a172743f3238360a88370b18380868396160ba27d52c52d52f531,
0xde0da19b3da5031241330054e24d583b0dc39633b0e483c0005147cd32180683800553a28374c53b54646d54777a0005143944e481d6d40f40eb6d33da1334d559710159683377a00a00583b05c80d34533b06b06f0e473e4e337312f73e0004b54380ae83b0005145415568045425915e805c5e746759259383300077a83371d26a26f05c8381834b477a0000e70f18364d18243da5571245544e20dc83a00051481d39454f55100c6d40f40eb7976d33da1334d537a1010f883326a838184,
0x4d570f70e73e00083039983c8300000b40b983c83c0005140ba0b564683d00a00583074326e7b224100850a14727d0de3da53501312413372b38028418a83000083d05c50a4fc0de19b5030b90b039883d00051471d78b7430b139426d8266d48243da6d339813357a0ae72b3454b506b83d00073e0ba0b56465378243da1241334e24d55971010f85963b78330ae72b4b505c06b7cd78b7e126e3a10b173e00051473e0b40b983c00100200355628327c00401324173e00051477a05c50a4fc,
0x1300c23c684000074c0210af0b183828e3210c283e00083a83005d05c73e8047cd78b50c0da55483c83e83f0af0b12697b28380c94bf31c26c13312806b18138573e0005148260c94bf39f67367283f00083d3943990eb83e0005140b10af26951583851632132632747c0c20861a92cd72b7c183d0005144ba71b66966883c00050a0de0da3da1241334e24d537a4b50dc33b0e44e33961300ca3c683000051473e8300035415568048335420045e871305c5962415e771250a59713c467710,
0x4b56731336723da34311b0dc4e28410005147f64b54946736728400000b70ad7336467f400051473e1226d111b11d6d24e28424e311f3c57f405c50a0dc0db33b3433966686726696734b34b50ae73e0007cd8418047f40b40b93d577a0ba7f40007f48403970af0b10f40f626939249683872b3270867f40000e10f333b84200051406505d37450a6db0dc6dc33b8410008407cd78b0af0b126926e8380c932131c26c4940c253501f15228027b4e37f47f400051448e6680e16694e33754bb,
0x5144e237e0f40f668753906b34468874508668908f68a38f68b18d2ce4061fb8400005147f17337f682664631684049450c0a90c805d05c67239380478b67310226d3cf39217772b44453515828283a00051473e7f47f684105d05c83a7333168260c849450c67211b6735394c273e0000f18268260003780b683a0f182683a00084383a8243da39812472b0b053932a0c883a00012211b11d55a4e23c53d51210b537e53906b0c87e132a5540b081d0e755755855984300051450a7f60da0de,
0x6733db6720e03436b50005147cd6ff60f70060e70160d70360a70460860716206505d30b50a4b54b667312c6723430dc0e04e23944995fb0e75355fa33c5f908f5f836d5f70862ce3424051c316200051480478b26d16250a43a4b54fc5e867319b5e76722c334319d1620004fe1620b56b54e23c584212111c11f3df8403841620005146d36d439483615a71d81853581727d0b00074546b50005143ca4e711f12111c3848406d36d43948360e715a71d6b508f33c0fa1624d2242170162000,
0x50a8410de8430ae3983924e53960e783657b6540f310077d5c20fe33c6554e20bf5c13c84b45be0ba83808f5bc3b75b97ba1e52ce1bf1b322b00700115023d57b0006464b30c974a3c88430005144b53096736723430dc0e04e23948140e74b433c08f8410005147f67f483a0b682664684116205c06350a4b530967308a6723433420e073f33c1620005148243da6b581805d6d48406d339872b0b053932a0c88410008360e70dc4d15545578400004e23941120e74d181800051450a4b5132,
0xf780c00084357b50c8243da81805d05c84284080478b3964e34e411512f8454d137372b0b00ae73f06f3453447e108680c57b0006463cd0ba84500057b84155a05d05c8447cd80478b8458436460ba49448e0e70e44e44e311f8430005148430ba4943926720b06733cf12111c11f3d638c3d77230c384300051426e26d8430c372b0b053506b27d34500701544427e2920058430000c90cb26d8438450000e80de55455755855984400039839215a83671d7fb8430003ca3c811f841000514,
0x8426554e23c81127230ba3727436ff7007017037042412490048110005146464b30c96db3c86dc81433b4e20dc81100051480c05c0634b530a6730b16726464b34940ba1143c880c00051480c7cd50a4b56736723434940dc4e28143c84b40ba8386460b174c26900280c0005147cd05d80480c6468180b482a0b883831c81153500400527e80c00051448e50c4940e70e46724e367381411f11e4e24c23e106b1017e13e98180000af0b131c26926c06b83882a3215b84940c284415239334f,
0x74c14744427b18773e0005144e43947266d44e36d374a12f3723c612e0a73e33960e857b00051473e16257b65b0da0f00f165c55450a80c05d05c8047cd8113943a10eb4e70ba83f1620005140af0b126951583851682a32147c83d0c21a90c03c44722cd4bf1f381100051483c71b8456dc6db80c00051457b80c81105d05c78b8047cd8186460c93c83cd8146db4e26dc71b33b5540dc57b0005140ae0b126e2690c95158384e751682a72239281800051450a8110de0ae0b13924e5396654,
0x8124e20eb0ea39783900051429273e66869f6218246697636204bf3153163726a261e6730630a86a56723c46a612712d61c4e36190ea4e24995fb5350865fa36b5f91315f83745f70652cf8042001f33f92c32a70322920005146996b966869f62169a6ba76362069b6bb6a261e6a56a63fe61c6198240005574cc73e00051405d05c79778b80432932a31c7cd0a808606b73e82a0b46996b983869a6ba74c69b6bb0053fe29261983961c08f61e32e6200ba6215373402920004bf3c4734838,
0x8046ae6af3fb62c62b57b0003e93e710157b00051465b6956b60da0f00f155465c6976b857b29264683c71b0ba0b80a16996b96680e883969a6ba6690a769b6bb37284083d4e33c84bb0e477d6791286784ce35205d8102920008141303c684000051405c0637910045e83fe5e72af2ae1fe1a54d083d0005140af0b12920ae8390c90c053783d6688240e86693c33963b73726540ea6786554e26791253d74c00637cd4c383874c28a18a2920005573e33e437212e4e33c70ea1244e283d000,
0x8470a60a74e23728137e111e08a36a31406508431e8460007fa0e10a74e281284800051455471b6688460e80e76698433da3728474e33c80e11244e28430005146558406540a73968470000c90ba3164940a80e430f4e308a78c8460008434e281411b3c88430000e38423424e339710111f11e3e984300076b7fa4e38148404e23c612d12f37a11e57b71b7d555483d00051468f6680e766937511d3e137757b68c6bc7e10dc68d6be08434368e6bf4c26ab63136a6c06ac6300656c16ad62e,
0x4e33966d38470a60a70ae3723c611f11e12d4e457b0b105c06336a3290652920005144e23948140af0b14e37fa8480e40a70a53434e53920fe1001240ba3b73c16780fb6793e13e23d71321214d584600033b8435545575584d155955a84300051468f68c0de0dc0e078968d4e233c0a80a70a568e8148123964e53920fe1120a20ba3b74d16786793d712112036a3ed06513232336e08a84300083d64605c0638430de84633b48e0dc7890ba4e20a781283d0005146dc8466db8484e3396814,
0x8f6794c383d0000b20a983c2920005141622927f67f483d65b0da0f172665c5543946d46d38466680e86693983720a78403c65393de1324c21620000f10eb0f055773e3e43e305c1314c283706b77284600051483d33b68f84355468c0de0dc0e078968d4e233c0a80a70a574568e08a3164e57720a20b611212432a36b06508431b83d0005575584d155955a8430005140e80e74e43943988426d40a76d33c653912f4c23de13283d0007f657b00051429283d8436680e80e76698468426d4,
0x6b4fd8061a23995030ed80d3528060005140041417912690860bd3138480001281314bb3f10b40ed3998460005147cd5546d37058147238256d57064e30ab0be0bd6d770883c31180c4e87090b86990b41240e470a32a69a4e439934a0bf69b0ed83d06f08f35238510012a4e683d00051437383d00477824219183d00051424f24900519124283d0005140a00a40a383c3183164e53983960af6540e10e465583d4ce05d05c06b3234d76da6da00051413272c3730c90c006f3b733667808a,
0xc06af2914c362c18a8385be62b5bc4115b91f72d080c00039a3990a50af32380c00051426e2693ce0aa81180c5158384e45161292d04d21c00ed47c3990b883f8060005146680e86696da37250a05d05c80478b7cd82580c83c8060ba0eb0ea39e6da00080683d8060000aa81139880c00051483c8028456996b90ba69a6ba84669b6bb8064e33976c513012e0ed6c73733f106f12b34f3798386c908f26a2696cc0bd6cf7486d00862d14d78281be4038060005146d250a0e46d14d780c848,
0x2aa2a70318110005140ab0a90aa8060b30a07f305d50a0de4e53966545c26555c13c84b48385be5bc5b92d02d11fd80c0005147cd80478b26e2690b85158385167f92d047c6547f36557f30005b83928448060005146d26956b60f10f00da6d16976b85542926da71b55773e3e30ab0aa37205d05c12e80478b7cd4e33c78060ea0a40a031831606b06f37313280c8121240c03e43230ed0af4d24e412a6da0005144d73803dc57b5c212a12f6ab6310fd5c14d26ac6300ed6ad62e80c6ae0c9,
0x83d4e40b88494e30e434384871d5036ea1551a20bd42046f1ba84900011f12f3733db06f73684900078748e84850b0ba0b80dc0e083d71d50384633c4e43ca1bf4238492dd4e38141143dd4f813008f37a38c4521741e31d90123fe8460004fc6ea15506f0be4524202dd08d08f1ba2c42ca05b84900051400580d8480005141171154c64e38385c24205c15b95be5bc8460000b482a82383883d00051450a4b36db6dc33b81100100354124454253a46553b8280005144384fc53a19d53b,
0x50371d4521911a24594fd08f00434a25c0868460005147cd4e381411f12f3da37313306f4d53456311590f884863025c34f50362e08608f62c24f38062b52c1f652d2b684c00051451583851647c1a24fd00400514125d4e318484b00051426951583851632632747c0861a24fd00400501024f84a0005147f14e139230e0bc0bd3cd2695155162d11e34fe46c17861926861a84900051468c68d68e6906918466680e76698498064e130e0bc0bd3cd2694245155162d11e31ff4fe3ce174846,
0x54184d54246561961a4410bd4b846a6fe84d0005140ab0aa3074b830a30c8063968380c90b86542882896551903c884d00051484684b00354158c55624154258d5915e851f5725e75205745922af2ae55e55e0005144380ab0aa30743c4b88063968380b365426a6551903c884b00051400400500625c84600080c64684680c0000a00a380684a0005148287cd05d80478b8465548436680e80e76698490b88450b383d84a3993984e40bd32d32332a4bd0ca84b7fd84c8420e43431008484e6,
0x5e73948190f40b539984b00051480c15b15a0194e439439f24a7246d46720726d367338084b00051478f71d2597252f67f45e851556b02101b01806f5e751656c28224a56e0c87721575704a648134239f5711c70f934e2c22c11c080c0005146da72578f71d06f0073458082541556da00026d15a84839834572b0726da0005144fc50a43a4b519b5e86735e76722c334319d55e0001626d96da84a55e0b27f483a16200051480c05c06350a0de55e06584d84b00400623e55e000514002003,
0x754b484f0004fc55e0c919b26884d0b88060ca39319e2cf2cd03084e00051450384d43947c5ba5b984d0005140750718295e85e72c22c32b504d84d00051484b55e4fc0ae19b3964e56545c26555c14b48380750715be5bc5b92d00332b55e71f25e836f23e7d284b0005145415565425a95e85e75aa66e4675ac0ae5ad3965ae65436f73a6550754b484b00051457b7f483a0b60b264682681c84b54180455654205c5e84675e783a00051455e05c78b6da26d0de84b00c0087bc2565e815a,
0x5e85e759282c26a0232840b481c6710bf59345f5961885974c784e00051479175f78f01900c15b82928a26a0b10ba26d85000051455e3965c25c15be5bc5b92d04200370330362b72b506f5e73455e84c478f84e0005144fc55e50a84f19b0de84e0ae3964e56545c26555c14b45be0750718385bc5b92d00370332b32b52cf19a1f20bf50e36f36e12955e00064684e84e00051405c50a0de84b64684e5415568335425e87135965e771259746766e71034234370f0f570e4e236f73a4d511a,
0x8518520073458084c425471d1556da00007281031c31a0bf85200078f66580f80a80d8103458510008468445b882a82d79178f80f01980d26d3430c90b810210380a39a82d0005140075e85e782c85182d0b072b25450306b5151c05162bb2c12d105382d00084680d34310382d82d00085182c0b881d73585247e2c22c347c0bf04d0582eb8510001c01bf2d285200026d8190b581d67115a2541541834e385100051455e66d6e107507183866c6e072b66a80666884e6de0de8506db007591,
0x8544fe7916af84e6ae0ca39327101f7675013431df1004e382d00031549484e0c184e0005141780164e73c811a6551744e265444e0f60c14a28540005140cb72a49484e67279178f67317538c38b1254c24e206b3453440f58530005140075e844e5005e71524724e31de11a71f4e206b3453440f584e0005148080cb72a4946726733cf11c11f4c382d00026884117811b4fe3c51e31e22d380800084e82d6da4e18060ae0b03298527350b13453440c30f58414e211b6da00051482a6da0b8,
0x80d3436721021036733db39a4e737937a61612b1306da4c382a0bf80f6160000750718388506da00084f78b80455e6da6468080e80de5544e855755e0005148080ba0b88527353453440b40f54c48513945035e81bf5e72ce2d304e0432ae8080004e139282d07507183882984e80831d0cb80800051479178f51f7d982952025026a52c1720cb72a52d4c24c14724751e88290005140075915e85e759284e3154760c15cf4485d084e0004e10ca5937615964e359777d34384e00082d853268,
0x11a06b4d78080000750716da3c83cb4f86da00017811b7916701886da0005140b361680807507183826a82d8210bd83d82332b6da0bf6af82b6ae1886ad6ac6ab3434d583561600026982182d00051482a6da0075915a95e85e75925aa8088290b882582f00c71d80800032a3290bd8290005935ac5965ad5975ae3433424d584884171d25483515507239734f0fb80800051479178f7d984680f26f80d01434334563107263083462e62b62c6da0005140e80de84455455a5574e80ab0aa71e,
0x4fc26843819b84d8230005147f150a0010020035411340b345250328325654250954f5510b40624b746930d3098331f607d09a5965115971621bf77e8230005143074b40bd6556543968080b88210025414525425154665168210005144fc43919b51547c5168210007e94970ca0e039380800051478b8046164e17e95b88060cb8440ae0ca2683936da80879151f1785203c83cb2cd1741f05016160005145e85915a95e75925aa5935ac5965ad5975ae3433420f58311000e00fb4e34ce34f,
0x5003210af6460c94724bf1a90311a76732c241f49c50e6725dc0ea1ea4995dd06b5df37b5e21165e34e88230005146163944e28216735ae6725ad5ac4724993155350c17d044e2d15ba5b982300037937a1258210005147e950a6a45935ac5965ad5975ae3e737937a1191254c769f6a06a26460c96162683cd4d702319007107225825524a7b67b600079178f1476da0000eb0ea39761600055e61605c50a0de84b64682107583882350c7e98060cb0ca6da39326a27613f55e0000b30b8823
]
private def chunks_g0_5 : List Nat := [
0x5aa2af2ae59204d7b60ba27227d66d53566c31c66a5935ac6685965ad5575975ae7197190006164e28215ae5ad5ac32a31c0a85352cf42b0580532d17b600051483a55e65b0da0f10f065c50a05c6da78b8040075915a95e85e75925aa7b682c80282382d82a82e4e47ff45f55e0005146da8296160750716af34a6ae6726ab6ad6736ac82d0007357930b46163948230005147b682307507182d6164e234a8216726737b600051483f72a7354480af52c64652d0c947682d00051482383f72a,
0x5ac5930725ad5965ae5978213e73804ce4d711705c0ea2383960e85370005141478465370f15e86165e74e23948215ae5ad5ac7b33164720b10a85203c451f1872715370007916da14705c25d76414700051472a0f15374bf3166730a86723c412d1324e33c777d0ea0a63584e249973507507205c36c37c1255370005140cb0c95373c364666d66c66a6685573e43e31241334e237a0ea12e4e353700051484654f5515547270a20a00a16996b905c69a6ba69b6bb7910090075915a95e85e7,
0xf54e34e212d1233cb37c1247ff00037a8214d53c61304e377d0fd34539a1037ff0005147f17970606ff55a60f84655e70084460e0a270160d70360a7047916085e86af6075e76ae2af2ae7616726ab6736ac6ad31c0723453441c77b60003433421c776100050c5b88068440a70a66da3930fd4e311f11a7613c54e20753260c132108a31e0723453440f571900034334277d0f54e34e211a6da0005146d21476956b60da0f10f05546d15915a95e86976b87195e75aa5925370a30a47e9318,
0x5b84948068440a70a639331c0f70fd53907234f11a34505c4cd7897b60005140a232a31c0a85355398376d35fb6d45fa3955f95f85f72ce2cf1c471900051453784a7190a27277b67ff05c8234d537937a6ab6316ac6306ad62e6ae6af79176462c51f62b5204142ae1fe53700051470e71467367270f71571071671271771371879176451f4145207612ae8230005147b332a31c0a80725357ff0ba6460b15398376d35fb6d45fa3955f95f85f72cf7af1c47ff0005147ff67367234334277d,
0x11911708f3d830f0b18330002f66462f60006168394e20a78143954e33c80fd1314ce82e00082d55e06106377906505d4cf33250a0e80a30a40a039630e3160e42f64ce0c912c72c82d0007b655e06006505d73e4cf50a0e80a30a40a039630e3160e42f64ce0c912c72c82d0005148466491470250090075637a856266e8047b60000b20bb57b31655e00051479716206006184655e53757b7f47b61470f15e85e782d0a07e95370007193943164720a81a91a68372b582d00084a71981c50c,
0x3e011e10b11836a82d0008128140a74e37fa7b60000f00f10da55255482d3e13e10000b67337330008337b606006505d4cf33833250a82e3390e80ba0c972a73f0e33163154e20a80b181439530f4e30fd10008a08f4ce4994c336c13112936d3e10840fb3523e100006106377906505d4cf33833250a82e0e80ba0c93160a883312212011e4e30ea0e47264e249908636b36d11311208f3c730f0a60b13d88330004bf5093c406713112c1324e33c73e00ea0e472677d0a649935808636b36d,
0x8124e30ca7fa84d0005144e20258424fc4e339600100213d0ae27c4b30b474a84d0007917647a90251741737ad28384b00051400900400724383f00005c05d7798350005520de8304e28424e33968350ca3da3c610f83000010910c3da83000006006505d82d83055283a82d0005146bc6bd5af5b002546702702c29e83a00010b10a11f3d43c50b48350004b58334e33c88428304e211b83000012c11436a8330007b64e28424e33970f60f43423961010a73393c68400dc12d12f83637a3d6,
0x4e28424e311e11f3c50b10c148e0e73e083010b10a5523d483a0a63d400079143a16a84b00036a8331184b53d60a68300000ae0ca6da30f48e7fa3934e30f781478c11f4e208a08f3c50e349c4a20c182d0005140b80ba82d84d8307b60a14e28424e33978330f60f43423961010ae0ca3393c684078981312f37a8363e011e36a1183d484b00900483f15923908a27635e13f7b600051484664902584e7a80097bb84e00051480455600105c0630095625632a384e00083083550a0de84d814,
0xb864684d00050c54d50954f55106011f3d436e0753070bd0be8083184973973920720dc10334980800051484e5af5b03e10005145375af2f65b07333e10253d406006184e3d400051483583006383a3d484e84a0654fc29e00302e7a94010043d400002702966e83a0005147797cd0653e083f3fb0020037a77a929e8300008148124e30ca7fa7b600002a02702c2a93e000084e06006505d7b650c5b880682d8443154943d41098144e37fa0e40fd0a748e33c4b40b108f3093d400054f551,
0x82336f3f14e38084b40750717216ab6ac6ad6ae6af7917647d925e3f10005140a30a40a03184970721000f372139334b6ab0bf6ac6ad6ae6af7917645567d923e23d00808a45180800051465584d6548083f10a40a050c49711f36e07535381f34e3dc0f93f100011a82184d0003f10a30a40a039250c31849711f07236e07508a81f34b4d710280800051450a6c58086c70b384d3970750718386c936e6703806cc1294d537a6cf0f810112e6d03f12d11be1b12b62b51f63f10003074a10ab,
0x6d56466d30c93dd82010084f0005140b384f65565482007183882226a8220005143c884e84f67372c6720aa34326880d18878f84f00051437a4d53796ab63184f6ac63062e6ad6ae6af79162c51f62b5202af2ae1fe84f00084f8298380b826a82519084f00082a8293cf0b826d82518c84f0005147f16ff11d11b60f70060e70160d70360a7047916086af5e86076ae5e72af2ae7616726ab6736ac8086ad82a3843cf12184e0000750716708080003f17e98290a00b830a6460ab3f1000514,
0x5148346d311a11b6d44e33c877d72a0a877207282249806f67836f6791254c584f0004e280881f8340007904973930a83f10003f16d905c80478b3d00a30a40a031631849750c84f06f0728224e384d11f80835381f34e3dc0f93d00008500f334b82200051482250c7e984f3d04e38503930ca0bf4cb7216ab6316ac6306ad62e6ae6af79162c78f62b1758343801723d000079010085000051411f11e11a6558086548204a10c96463d00af3d000051467367272e3573490726d707172d734,
0x60f12170060e36e70160d07508a70360a4a17047916086af5e86076ae5e72af2ae7611fe6ab0fd6ac4a86ad0a84c880e00051484f36f50c5b880e6a48516548536556d311b1251136d43c838c0c90cb12164639236e6a208a6a069f5595585540df39334b0a80723186a40008343574970fd0a83938530004e311f11a8084e23c53534a10f60af3976460c98510003164940a83930fd1024e380e3960a680e00051482367349467284f00051472750c3f184f67367272e3496da0727723f1000,
0x3cf84e11f7ff0005144d537937a8216ab6314e26ac6306876887ff4c262e6ad6ae6af79162c51f62b5202af2ae1fe7ff00007168981f82a68a7903c568b3db1292ce1301fa4e33841f62c22bf1b77ff00051467367272e3573563494e20716a405c80478b82a4c439478f71d0f900734e2541554c40004b450a0e011a12d3db6a40005143f105c6a40a25117ff6738236724a33f100051436f80e4d537a7ff6ab6316ac6306ad62e6ae6af79162c76451f62b4145201fe2ae7ff0005147f16ff,
0x6cd0005145024720071de50080e0004c24e28340727e13455540e65575595588080005148518503930ca0bf4cb7216ab6316ac6306ad62e6ae6af79162c78f62b1754373801724370004b536f8087ff0005144c47ff05c4b536f80837a4d56ab6316ac6306ad62e6ae6af79162c76451f62b4145201fe2ae4c40005148516546554b407580836e12512138c8080005147ff80478b6ff60f70060e70160d70360a7047916080076af5e86076ae5e72af2ae82c04d7616ab6ac6ad47607182a841,
0x1450005144c479150251f1461f25205012b11ba4c400051400718644e2581554c400037c37b12543700051471671071771271871379151f5202ae2af1c73f10005143d03f14c450c5b843767384f67205c72e4946da3490ca0bf4cb3d00005147ff05c8044373154948086d384d11b6d44e33c85c20e40c35c16cd4986b46786794c38385be5bc5b942069169068e68d68c5543e455743700051484680450961f0720715354c380e5e762b1b75e850147879162c78f7e21de0502b02bf6cd036,
0x2ae2af1fe3e200014537937a8214e20ea72e6160eb4e312e1304c43c60cb0c90bf3963d510212b3e21450004c24bf0b50710ba4a13d50b91293c54c400051470e71467367272e35735670f7154e23493f15fb5350720714a35fa4375f91321331165f85f71450b92ce3941ab1c32b02ae1f21450003153163c41450a805c50a4b40e012c3e20f23ed73f0c14c455643a1450005140075e842b5e74724670314c40005147320c14c44e349c14500718144e1450007915021451ed1f25002c11b4,
0x79130a74300900705c2568040263500d90ed0ec3a30260003573561c77ff0005146cd70e71467367235735670f7153f16cd00082137937a3e26cd4c405c8047ff6cd00051472e35765b34965c07207137973272d6460c92688206541000ef6553dd3dc3c812a1904c33850bf18f83124a14a7ff0000a30a43187320004c472e3574ce3490e00720713dd1304b40a30a43186cd0005146ab6316ac6306ad62e6ae6af79162c51f62b5202ae2af1fe4c40005146996b969a6ba69b6bb7915e85e7,
0x4940a23df4376b513205c3db34e1003e20005147f16ff60f70060e70160d70360a7046087916075e82ae5e73df0005141455103d04bf3165b80c88083936d311a11b0fd0f76d43df7661013ca3af72a3d00003d07194b53cf05c11f12111c3843d00007196468213794b53cf4e24c205c81f07253953578b3457e10c828132a18c0b080c32581e3d000051465b6956b665c6976b837937a4bf3e21450005143d065b6956b665c6976b81456cd6d97e98296990a00b30b80b969a64669b0ab,
0x73f5fb8148435fa5545f97890e05f833c5f72ce1c33df4d111311237b3c706b74536c08f3e200051465b6956b665c6976b83d07e93164e25355fb8145fa5f95f85f73e24e37260af4fd4ba43e1d851f4725203d00007f40c82ce3943952cf1c43e20005140a26996b90b80b969a6ba69b6bb7913fe24100900300c8254057bd3d00005140610608463e179702657b7f455e73381c3d067367272e3573563493b04e23940725355fb0f95fa5f95f85f72ce1c33e265b1ab65c2ae2b04371f2026,
0x6723d006505d83380843751f5725205743e24723164945e765b5e865c5780a850a43a13c3d00002cd3c41f35780006cd5764e35787f47335796463433420f53b04993e20b03e20005147910090042392410038080006cd7260ea0b93b06cd0003433428423b04990b90b83e26460b06cd00051455e7e90b30a04e372c3c830a4b40aa1310bd4b33714a66db1191000fe6dc37033f08f4370008463573564a372e3493d04940b90a20b86460b03e255e0b30ab7f330a05c3d00005144e2535394,
0x6a568a6a668b61c2ce6191fa2a72ae1f85e75045e800a27e6cd0008467195104374b58213794c274006b4d10e673f3445790005147f13df6ff60f7bd70060e70160d70360a7046083fe6074370005147e931531650c3e28465790b14370c83930f71023920b072b5115391216d311b3ca6d472a3ae3e20004374e23c584211f4e343700051443e4fd48e51f1a15204725790008144e37fa0e40a848e0b13cf12138c38b12543700051406505d8084b551f0a85202cd3934721bd3e2000514673,
0x7017006ff37937a4c43d00003d05101453e24370a04b505c05d78b8047cd8298250b81450005146cd5796ff60f3df70060e70160d70360a7046087916070090040075e83fe4372415e703b0b400c2af47653527d42b0ba0532d15b90560585ba22a2cf02224a28406b0a74b543700082137a4e28424e31303db0f77774b505c05d8355798005790005147f473357964606505d8084b536f51f7040a274052070336a7017006ff82137a4d14e24c23c566869f6216875357636206886a261e689,
0x55e4735e71fe5e84742a75560a403c03e2d02b183b06b5790000ab0bd30e43700051406505d8084ce51f0d813c5204d73df5e75e876423e00623901a24608473283b4383170ab3e20002ae2af1fe3df0005143d065b6956b665c6976b86996b969a6ba69b6bb7915a95e85e72ae2af5aa5ac5ad5ae37937a1fe3d00005143d070e71467367234334270f7153f13d00005147f13d04d56ff60f3df70060e76170160d70360a7046087916075e82af5e73d00005146ab6ac6ad6ae6af791704703,
0x3e20005143e252051f79144600400c2413e20004737612af2a703c03e1a57ba48e3e20005147f154f55170e71482367353705d67235735670f7153f13df0005146d26d137970e71467367270f71571071671271771371879151f5202ae2af7ff06505d8334e30ea0ef4c44374c03df3e23723dc1193790004e27263e23714c01310b13c86460c94c40003df1133723e200082137937a3e24c43790003e24e272e0d805d4ce3e20005144373e284672e4d757952051f44624100c3e20005143df,
0x8f0b047f47e0493d00005145af8355b08300253790005141455af3e18355b006502583083a29e02c02e02d2a302b1c77647a91c70005140040073f97a31c700051479714557b3d037950c3e23df6ab6316ac6306ad62e6ae6af79162c51f62b52041d2ae2af3f14374961c733b0e40e61a539646c0ae14500051446182d3922cc0e67c348e33b8430bf1c755449619d0dc7af4e205117242b0080017f223e3ee05d3f10003433420f53e24374e26da7b68140bf0c94e36460fe0b13af3940f9,
0x3df80478b0ae3920e633b84355468c19d0dc68d3fb4e268e81268f0c951e4223e200064648e0c90e40e63973920f80ca34e7d430f08f3df0005147cd3163d04723df4fe5e70a85e84b505d8043e226c0b146c48e1a13d000026b3cf1773e20002cd3931bd3df0005147cd52051f4440046af5e883f77843e6ae5e70650033df7673d027b4373d00000a80c83df2698381524a14e30af11f3cf3df0000b10ab3cf1e22ce2d90303df0005144fe5e87fa3937670045e70f710227b24234e3920b1,
0x3253220ab0a483826957900051430e48e0a46680e66698494c40005144032af7cd3f14c405d80457930e48e0a46680e66698493f10000ae4373922cc1020e67c333c0bf06f73232226983857900051441d0ae3922cc0e67c333b8430bf55419d3fb00100313e4512840a48381744b44c400030e8280a441d0005143e206505d3f10ae0ca48e7fa6684e366911e36a3f10005144618063922cc7971450e67c306333b8430bf3e255406519d0dc3fb4e200113e8122840c90174503f1000514,
0x45371456697b62494e20e10e214e4e33973921df0ca2d18401b11e33774ff0863df0005147cd6726ab6316736ac6303d06ad62e57b6ae6af62c62b3f152051f2490034c43e20ae0ca48e3df7fa66806505d4e366936a11e3d000051480639250900b7971020e639333b8430bf5540dc4e281411b8121dd4e33c70c90fe1123af67867937517c40827d08654636b54705d2e93e27753e20005144c44370ae3921020e639384333c0bf55457962a06f6293fb62419c6257ba6265b92695ba4c4,
0x5d6aa8385be8046a95bc4205b93d700051450954f55155a0e28441454e20638148127cd4e30c90fe0e53af3946780af6793d74c317583874c3d700051452051f3df0ae3923e22497783df0005147cd0037973e28435546a77890dc6a80bf4e281411b8121dd4e33c70c95c20fe1551125c13af6786794c33755be17c5bc4ff5b90862d036b19c6aa4206a93e20005140e24e28148124e33c70c90c00fe1550e53af39467874c0b10af6792793d718a3e200051448e09543e50954f5516680c9,
0x4ce3e24e33c71001323dd3e200011f12d8333dc3dd0650fa34950e08611d36b3e20005147cd83f7780650037b534957928a08606b02323a3df0005147cd30e48e09554f55116241d0a46680c905d6698043cd26911d5154bb5160bf7e83931e38504fe4e31741620003df4fe3d748e09546c0c97b64e20e10e219f4e33921740ca30f3c68132cf08f1f05013d70005140ae3922cc7c30bf3d78435546a70dc19c6a84e281411b8121724e33c70c95c20fe1121e55c13af4ff67808667936b4c3,
0x864782a10453df0004fe2cc7c30bf3df8435540db0df19c41d33c3f14fc0a44740fe11a1743dd1304f84c508f17344e0fe0004e33c70fe4c43dd1323f24d712111808636e36b08f11d4c30fe0005146d31091126d56d772106533d36a6781766793fc3751f84c400051400100380413e45105d2840a48381744b441d00051466869f1a40e26697632a76a26a56a63df41d0010032443df0005143f13f90333e219d6d38141724ce6d53c71f26d740841d0007cd05d57934906b3f10003f919d,
0x5797b23d50b126d3c581517e14c28616200051450c3d034349457b3d76d94371620ae3920fe52041d51f4740033df0e20dc8435540fe0003f13df3e23df0002497784740000bf0c03938311007224e31df41d0005146d16d311a8126d26d54e33c70b34946d71120c972106583f36a2491e100b5043e20005143df66869f6216697636206a261e6a56a661c6193f93e20312aa3df0008435540df33c3dd3df3c71323f24d712111808636e36b08f11d4c33df0001df0ae12d4f82d04d708f19c,
0xfd3dc3dd12a50e0d955473e71b05d80457906b06f34b3df0004e33961301023dd3df0005146d37056188146d57066174e36d77086150ee70961470a6126103d76726ab6316736ac6306ad62e6ae6af40862c62b3d70005147210ea06505d83f3484080d97184ce7177147167153d70005147cd8394e20c98141124e34ba3727260ee1250af0b13af3d86786794c356f51d74c28a18a3d00005147cd6d46160d80ea6d30c00c95544e33966460e255773e37205d13012e80478b3c437306f772,
0x3d783913252043737a51f47427b1911620002cc7c33d70007cd3d04376d93d73df5373e24ba3724c45793f14e339613012e3dd36a0df0654ce34913308436b3d00001161183f25370000ef0ee3dc3f13f100051400100347445113c0a450a4c40005143f106541d66869f62166976362037236a6a261e6a56a661c23961900b2444015461f85472a93f100033d3320d941d0003f18503dd13212a4ce50e0d93f10007cd05d80434906b32273256f51d2693e20005147cd67267337a3df0ef0e4,
0x48f1300bf3c43df00030e4ba4e30a40ef3ce3dc1193df0005146160d80ea0cb5544e34bf83c12d6730b03c46724a30a705d50a3d00005143c31623164bf1161336731323724ba6723733c40a85373d00d80eb0ea3e43960e21620005146d23df4e23dd6d14373c34ba3e23d050a4c40af0dd3f13b53d00008147234e30b10ab7265370007cd0c23d005d8043df8127230c33df0003164e23dd0bd7d38502697784e31843df00030936b08f0864b43498330653d00005141627cd3d00bf0c03c4,
0x1286724d239f0ec0f50004fe54f5513c506b53553908657b6cb7197e128174535a35426e5548160f508f0c35576b33e535b81d1290fa4d20f500072b0b053932a0c81620005140fe65b65c16257b7f455e7333164bf7266460c86733c467213212d3c33de0b03b04a30d80e205d55473e0fe0005141623d03df8143e24e37263f10ae0b04bf3b067367216200051483c4ba5546db0d96dc48f7d50c23f10004370aa0a34ba3ce1133e20005144e24370aa4ba83c3df6db5541146dc0d937a4bf,
0x5540dc3de0005143d07cd6726734c237a5355396890c874568a3de68b4b52ce05d06b78b8047e13252815540b56b384381d6680e90e21a31426693e534580d3df1fa71d1911fb40223608f1f681a3d00003733db08f0fa34e3df0000a50a23233d606583f27e27f1893de0005144d53430dc5548436680e26694e53981323c63733db74508f0fa34e05d0654cd8333d00005147cd65b6956b67260d80eb65c6976b85546998246b955773e69a6ba3e405d69b6bb80478b1627194740f54c2673,
0x1253723b30008434d16b35541170e04d933c08f3f100051471967267337a3e51253e500026d3b33d03cf84333b4d17455540e011733c4d908f3e500051462173f1426203e561e68c61c68d61968e69069120f3b351e3b300032539406f06b34b3470fa3e20003950fa15e3477b15353d00005146876d46d33c50f56883de8423df0e23d03da16205d0656b50a70a153931b0f50005147f166869f6216ff60f76362070060e6a261e70160d6a570360a6a670460861c6076193fe3df00084333b,
0x3b311c1213df38433b84308f55433c0e00f500051465b6956b67260ec14965c6976b834e35047482408f4de3734d212a4de0007861174de4de0003e53e500005d06583f5023db0a10a231b3b03ae5351b227f5001504c400051443a4b54b61f15414685423db0005147cd78b8043f13e53b36540ff0e565633c3db4d165806f73c3c938512a3b30007193f10005144fc50a43a26d4b55e83d06735e70c867248135719d3e50005143e571934935726d8483d071d7458170b56713f16683b3669
]
private def chunks_g0_6 : List Nat := [
0x35774d3b30004e28144e38503950950a10a20a83230950000957260b90b43d06460ba3c877a0950003b30ca7b63c70ba12409581839426d0e533b8487fb71d0950003e26468280b80ba3b33c80b477a3b30003d03944e20e53b333b33c3094b56a408f3e200082a0b156f51d2693d00005143940e533b84384855471d68c15568d68e6906914201ba1b92ce0420392a73b300073355e0957cd7f465a6cb57b5650f53944e24c481478b3f180426d26e3e53d00c874532a0b03e20c36714de,
0x3b30005147cd78b8040956d45d86d35d73b33e23d03c53e565b69572661665c6974e30ba0b569974a26d69a37269b12e4743d557a6793506780950005143de8420e23960b00ae72b5117fe5355d45035d21f65cf2ce3e50005146460b80ba6163de8288420e24e34a13973966c556f51d6c726a6c914f6cc6cf6d02d14201b14ff06b3458485030320362b10382cf0ca4a327e1593e20005140264e20a16e60a27cd08632349d3213b30a867856f51d8480dc53967974c5544bb71b6696683b3,
0x26a0bf08684c13014f4be4e608f79038184818824f14500051409505d0653b30a10a23e23e53df65b6956b60d865c6976b855482473e0950005143de8423df6680e24e36698473723df0005146460ba6163de8426683b56696784bb6793e50003ae4e28143e24e30a77fa3b20d90ee0f74cf3b082e0cb3e200009550a3b34e28143e24e33e56678280b87260d90b43ae3b30005140b00ae4b53b06736723e50003c78121241120ba0b536b31b0863e20000d80db3de8428283963df0ae3da6b5,
0x82441d0f20ee3973de0005147cd6460b83de65b69565c69769969a69b47400300b3b305d50a4b38116db7876dc3b300083d3b30ef3996b40ed0863507486ea0bd3b30005148287cd05d80478b83d3b35113de8506720e467333b50b84811711871d3cf3c96ea0ca0bd3aa7486b40863de00034372184808671d7486ea0bd3de0004a139756f51d6b42690860bd7483b30005141456166d43de8426d36680e30e24e33976693960aa6468288450b805d3e53b880478b4a10bd56f51d32a7484bd,
0xb10ab71c1450005144b44e33c809056f51d5c20fe5c15be5bc5b92d11454e20aa2d03c71fd1450000e10db0d833c0ff0fd3420f63990b130a7ba0ae1fd4e514500012636f3711310fe0004658331d736f2d11dc2a32a50590f50005143d40261c70633797970fe0f50950b30a01453b30ab0aa8127f305d0653df6545c26555c13c84b43c772c56f51d5be4b55bc5b92d17ba1fd0950005143967f94e33971035b96d06c58335ba6cf6c74d76cc0866c93083df00051465b6956b665c6976b8,
0x1453b36546554b456f51d0830903df3e572a0d90ee0d834d0fd0df4c43154990ab1450000cb0c93b74c40003e23d40cb0c939230c0db0b10ab3943e50005144944b56726733e20005140b30ba0b530c0b17263d43940db3980ae0b03df0010022833df00051443b43a0093df0000e50ff33c3d40005144e36c58336c74b50cb0c00c93964b61c74fc43b19c1822d04396d06c96cf6cc3b300051400113e2842861821c70005141456c56558336544b56c70ae7f93965b96d05ba6cf6cc6c9307,
0x51e0cb0c00c93960de0db0df35453706380449c4fc43919a5154785163b30003073530b10ab0fb73f3af4e274a49c0f211a07c3eb4f85370005144b51144e536b00200355626018851e00043a4391814e50005146545c26555c14b45be56f51d07e07f07a5bc4de3df5b90670637cd83f4e543a30900274c3df0005147ba5094b40cb0c00c956f51d30b31b0b10b330c39206706119c7cd4fc74c0024e50003e50c930c30b0b14de00030930a0b13e50000ef0ee0d834c3df000514095066067,
0x1570c30b10ab31d74a07f49c6786793754c112315700026926c26e0ba1815295102791571570005147f93970f45b91035ba4992690ab3b300050a1453b380b51e4b55373df83372b0651450004b43c813107e07f36a3703091190b13ce5370005140ae3df4e34b43c73c85c256f51d5c15be5bc5b92d02d11fd51e0005146c56556543967f93976c70de0db0df5b96d01035ba6cf3496cc0650816c983330843936e07d0015411ee12f44e5424694e60c23df0005143df3b34e306606508207e,
0x54f55114505c05e05d7cd09580478b06872b3df1570c00c926e8250b131b07e51e6546554c36796784980f30e133e14500051450f74a49c6786793754c112351e0005143df4e33967f95b95ba2690b10ab71c3df0005146546553c73c83b31245b95ba2690b10ab81d4e21b91ad7af3df0002d02d11fd3b30001574e33c73b33c872c1245104c20ab26926c1521570005143b30c30b10ab31d07f4c36796784980f30e133e3b300026926c26e1520ba5105291862793b30005146556543963b3,
0xd151e00051465465565653705c05e05d7cd80455a0b10ab0c351e60e1570c90ba60f06807f31d15700051457a0e41370d233e80313b60f0000ae0b072b07a60d7787b760e00045426b7ca01960d00049439f0ef57a00032151e0b051e00051478b26e0c926c1373a07570d155a0006574ae53700051e0b10ab65715705c05e05d80478b7be26d7787bc1570005144ae0ab05c05e3224c306b6796784980f30e133e51e00051406906831b07e4ae4c305e6796784980f30e133e157000514509,
0x7be26d7787bc60f00051449c32267813606b67944e71f61700051406831b07e49c67813667944e71f61500039d0d351e49c05e6c861400051460f05e61d53f6c853d46353a5b961c5ba61961206a60e39d13a26900100225460f0005147553fe6071df6084ac60961200051451e39d0b10ab0c360e74a8143c511f12f37237312e06f60f08f6c805d7473e36c413b77875f60f00051449c3226780b06793213d505d0ba4ac60f0005140680b10ab0c331d07f49c67813667944e71f60e000757,
0x72b6573c75b91245ba50d26a1ad7af4ff1b914f3a369700051460d8126186573c750d5b906b5ba26a18f5061fd2d31b904703d3a32a71ba6c433b33e0ed69900072b0ae0b060d7787b760d0005142695155166570ae26c3a01376970003b33c76570000ea84261800051405c06953f5e053d53a5dd5dc6126546556565376140005144e96c56126c74636c86120005141574e96c56c760f05c06961d53f6c846353d53a61c61261960f00060f0ae0c00c96140b10ab6176156c805e05d80478b,
0x6c56c761761205e05d74780451e39d0b10ab74a60d67111f37212e3e36c41350d013b24469224101901626f14500051453f5e053d53a5dd6125dc61200006806a72b69a61739d0d30d151e34e05e0d530133d0826170000b10ab69967112f1ee2d12d05014637f905b04c05c4764ff6171790bf3c661700007e07f6c883f05e55651e39d0b10ab6996711ee2d12d005b04c4082b503642018301b25e69a0002d27af2d304c6990005146546556563c853705e05d7cd51e8046970b10ab699068,
0xb10ab65360d3c511f3c31d32d02d21ee69b0005265c84f469a00039e60f0ae6126e905e05d51e80439d60d0b160f00051448a5b31011370cf55d33243a06506680461200051460f5b348955d61239d13a0d151e08306606783f33243c24813900100d24e60f0005140b10ab74a6996711ee11f12f2d172237309008f3098130bf3b61361b65006120006e905e05d80451e65239d6530b10ab74a6996711ee11f2d12d037205b0361d42c360f00051414564a64d64e65075e50a61460f6974e9,
0x30930b0ae0c939e6996711ee2d12d072204c4ff5514fc23d0371832cf26a0bf01c3b628413618300051400100316b00e2443c60100bf28455100054f55154f00051464a6c564d6c764e65069b60f4896c86a451e8143d539d0aa0ae0b130974a3c508f73811f3733d500008306606779b3320d448a0c90c030c31b0ab6a400051451e81450a39d0b10ab0c374a3c573811f37337208f12e3090c93d530b67906567880478b74780726d17e3d50006e956505e05d60f7cd81480478b55a65269a,
0xd41390ae33713a0f624026400116d24e16b3834d772c12c18300051451e39d0b10ab1835510ae48a1370cf0d443a3328040651830003c710f10c3c53c655169b0c36ab4fc1d32d02d204703d0572a72cc2a80560ba08f2f048c1e91b34f655100051400100316c77847428400d01701828627f0c96ab00051439e3c86576125b90bf5ba60f26a00116c28469b00051418f28413618050e60f00051407a07e07f50d30930b0bf0c94c139e6790f46783b65510005143d574a07a07e07f73883f,
0x6120002697cd60f0005143c86575b95ba60e0bf3c60ab60f2697cd13a06748d60e00051416c28a7cd13a06748d60f00051460f26a00116c28460e00051448a1370cf0d20d443a33d0010030650667593d50006971571570001836e905e05d51e80478b69a39d6520b10ab6533d572b60d0681830006120c33d53c71d32d02d22cc0473d50005653d560e6150c93d50005146995655516c53d56c76176120003c83c76571d30472cc5510005144895b355d1830900830660676a479b39e332612,
0x4890ba61507e07f4de3d50005144d137382608a48c30b75306513741861500016c3d53d500051430a30748d0c913a0d730c43c06507e00255645833b1370af8264186120000c30c030a60e0005142845ba5b92d04663d507e07f4de3d50005141832860c90ba48a4671371f284b4bf3d50005140090172491830005141836541576556565373d50ae3c710c10f60e0c90c061200116c28428615348b0650668041570005144fc1d32d05b95ba4396a460f0b12d21b948c3a107f0d40d60ee343,
0x7225ba5b961200051460e3d50664de33208a0d413948a3370c913a43b26400100f2863d50005146120ab0b13d54fc61769769b3c73c974a11f12f3734d13c308a0ba48c4de6150ec06500b7647478070073d500010c1d33c52d02d21ee04703d0572cc2a82a70ba08a05648c2f01e91b34f669b0005145426545416553c71d32d02d25b91b904703d0575ba48c2a843908f69700051407c30948c4de0c907e48943915423d26d0096170005140010035415423d53c73c965574a11f12f6543c3,
0x5e752013a0d72a32af7541c808a2d125f05800f01f2d42840bf6ac0000d40f22f46ab00051407d07c07e56530d3325b30b10d413955d48d06213a3362405075411c31c85422a66a40005140663320d40d513933748a13a0d32400015415426a439e69b07d46b1c21c841969b0005146546553c73c872c65710c10e16c5b91b83f25ba29e1ad28a03d7af6a400048939e0f20f609008326416d00f6120bf3cb6176150b10b431969b00010c1334d76170003c73c911511f4d16150005142843b6,
0x1476546553c73c86575b95ba61507d3333086a414700051461556510c10f16c0015415b369728454255d0ab0623c60bf48a4671b761500051448d28a13a6970005144fc79769754f0b148d43c13a61500051448939e6a48126ab3320658466ac14748d43c13a1470005140ab0b16152f448a52b33741865b0ed13a0d714765c75400708a25f0226120bf3c611018737a1470005141370d210379143a7647bc3b626f0bf14a3c661510f6150005140010020035415562415421375e851f48a337,
0x69700051400100354124454253a46553b69b0004b43c807f23d17036e37013169700051464a75e64d65064e61500051450a55248854f6680cf13579b66948a4384fd00100354153754206308962d79a33662c1a362b2a253700051424443f0bf0671576544890904be44216d53700065565653715700075556a43e1470005145655405e11456e76bd7976bc54f6e864a64d64e6501573d51475b30ae0b055d48a1370cf0d443a3320020654541450006e905c3d50005145b355d06379b3d569b,
0x3c0395ba4762690bd5440003960de0db3546b454300051400100200354154254354405c05d05e2565370005145376bc6156bd50954f4b36976db6a46dc0015415424656b36196b561a6ad0950660f53c84e34b45c256f51d0905c16ac5be0ca5bc6575b90f50000c96463050666b50004674b51d86b300051430600307d08243f2440f54b407f0906ac0bf0c23096ad00044249213f6ac00051443800400623e6a400051406306769b64609543800443a0c930608269711583316f36e43907f,
0x51453b6681a253a6692ba3cd5f11ec5f23752441846bb00003c0391d72b550b1a26ba00034e6b40f80dc3576b90002d12ba2bf0536b80005146546553c86ad5465981805475993844c36b659a50b59b1d959c2bc2ba33e1ba6ad0000e41a07212ba1a26b600050b33e11810038549206f6b500024443f24308277f3130b86ad5290bf31427106f0217362693930c10bd7266ad0005445011552d16970e40e14995100bd18826c6ad00051434050b33e6781b66792ba3841d96970005145b9,
0x400526c24f0c301044e46d5f25f16b900051456f51d4205b96d05bc6cf5be6cc5c16c95c26c74e36c56ad0005143da6546553c86b961961a2686ad3da0005144fd00400524f01050125426a54659818017d5475994c32aa59a1ba59b59c33e4d61406b900051450f3976b90de0da3da4fd00400524f01026925445226a5465980b814f5475994e146d59a11f11a0c159b3ca59c11d4d63da00051453b6ba53a2d15012686bb50b1141113801181d93da2ba17404505005321f7b40232213da,
0x1574ae4636541d703950b4620d10be39d5440005147cd6460c90ba54406843e51f5204725e703c5e86bb26c43f0c35440005146ba5b95445ba3112690c35440005145016bb24443f01b0c326c5e85e77b42d00bc4ff03b4242e50306ba00051468c61568d50954f68e05c05d05e6907cd78b6460956910686ad3da0c90ba6b95296196ba61a5016bb24443f0210c327126c4240c25e80415e72d93da00051400754626c5470c34786bb00051403c03d5b95442d95ba3112690c16ba0005144fd,
0x6a30001a21a039e6b414f6a300043e69a50954f0956270005147f153762805d06a74255d4ae6e946375514743e6151d76e803c5676626fc60950b6e75616616fb6080cf54465e6073cd65b4031884d56f86f74d500051454405d06a06e7426274ae4637553006250cb0bc6246b96190391d761a46250b43e06c6a30ba5440005144fd0044445020ba0542d56b90005145444fd0040050066b906806c7cc50954f09554400051424f6b90100c025446d5f25f16b900051461961a54405e06c742,
0x44923701c6da00054f59c55471b6b61a234e6d700051424324443f77f01b0217d00820b824d3136ba5296cd5e80235e77b422103b0534076cd0002710bf4492770bd6cd00051413813b7fc6ba0006270162446b954f0956b900051413b6c433b39c14a6b900051451603c03d0395156a306806c06b78b6270140162542550190232276a30005147b42b56a34084ff00900783f02343f40763263363405e7cd60f0bd0c13132d30827d00532af2370566a30006a350b1d71d93c838417d128380,
0x1144ad69e69d69c4d70d210334f5440005148466b605e06c24f52c57c52d57e46257f6b600025d6b60f50680867cc30154f0956b600051424f01b2545465986a354759950954f46d59a55459b71b59c59d66814059e6694d637517c6b600051413513b13633e6a300051453b53a2684d56a32d150146305e6467cd78b6b90686cd0075465980165475994782ba59a04059b2d02bb6d706f74769a1366da0ca27131402108271d33d1386b634e4d500026c5020c105926b0202450823130bd7bd,
0x1a10d04186ff00009554f6ea00051461a00400561925d6cd0687cc09554f6cd00051424f01b0112696cd0be0c30c946d5026da6d414014e6d333e4c16786796cd0004984991b26da00051426a6cd6ad54f55409571b07f07e6681406693cd17d4e20bd31146f0c103832b0bf47006f2572621801424d634a3990f86cd00051413513b50b39c49116e14f0bd50d6cd0005141576c86546c74e96c56b60005145444d54fd0040050066b605d06a06e7421574ae30175513565424850b39c086111,
0x4fd43e03c03d0391d76622b650b6610890d10cf65e34265b6cd0005145446b605d05e7cd78b6466cd4fd6277000c970155a0be0c343f54613654748f49847519f5440005148386ea26907e0be0c383f24344954652c54752d4757010005142686b907f07e2436ff54f55471b6686693cd18037437512e4e30e10e40e534a70000051413651e74733d3486c419f0e113b39e39d44114f0bd4ff6ff0005140686276ea51f69a5206ff2686b96270005147f10c961547255a0c343f1367ea48f086,
0x7cd78b6464d500400513525d50b13b33e49167867955a0687cc0f500024f16e01037e2691170bd3c54c10c155a0005144fd6274d555a0be0c343f54613654749848f47519f4d50004d52686b907e2436ff4d50004d54d50005141350d00cf6c472113b34e2441365440005143da54405c0697427556b64ae4636cd06c6467004fd43e2411d766213b50b6610cf65e34365b3da0005147f17424ae0046cd24979108613b3017700ba7000005146cd00400613524850b0891111153636cd000514,
0x62700005d0654d533207a07b0810d40d63403363da33e0f20fa01215050144e74c0a10a53ad0c30ab78c50f1b91b82d32a91b655a00051423d25e0033da00064650b76b1453da4d555d74456056a56156714500005d0653320d40d63373430860f23404d500051406807b0810803333320d40d60f233633e0fa1363a50ba0a14715001b63da00051425d7cc13b6a307a33e4912546780a401016f0216792803840a61183c71450005141450f55376283da6e76bd7976bc54f6e86e93d505d05e,
0x3367000008047960685296ff3274713130a60a43d70450432aa73b2cf0320583fb2d005b6ff0005140c92774545020c30be0a662b46d5353d762c0507020316ff0005147f15895a658a5a758b5a84cc6bc6be6bf6c06c16c229f6c33fb05b05929e08079655a3274543210c06cd0000af0b02d02d22cc04755a00051453a61551e13553d14554053f55a80478b84625d69a7cc08613b6a307a34033e2546780d20ed5156795166b94c36273273c80a665714500016f1843756b90000c00c33ab,
0x72d51f00d00f5202800a20a60af3172cd3220c37c169982b67105765711f7040000a50a73227030005146ff07b08129f0594137026151353326fd70200054f5907003343351c870200051424851f00d52046c0a00a10a227c6ff00029f36b1f96cd00014550954f6ea79706807a07b6cd76b6466ff0650813da7020120ba0c95015292775020c305505446d2cd29e03114500047170155473e7001423353363381017020005147f16bc6be6bf6c06c16c229e6c30593fb70100055471b0e50e4,
0x3500b0212432190805297967090005145461805473754c34782aa1ef70900051406608536a7083f923e2390083ff03170907b36b23a18b70800051470400962144e62001761e2480063fe61c61970900051400100254154229e6cd07b08470472d3225350b027c7080000a172a70400051400400500653a5875a453b5885a514506c08508356023e84655d00154158c06554258d29e58e58f7025895a670458a5a754f5905a858b7974cc1450005140016151353321396fd07b084248703257,
0x82b1820af25528000f73e0000e10e30e235572300051407b36b72200154171254206629e36a6cd7220003f923a70906636a23918b7220005147127cd7095460160a10a55472aa0340382d42cd2cf1e30ab0aa3c43c327b27918e7090005147f16bc6be6bf6c06c16c23f96c371900055473e7130005143ff24400300b3f92430310350807965292cd2190a502144e71200051454f66866970809507b36b70a0010032447080003f97cd23a7090a10c00c352927770a0005147093ff44e244031,
0x74d00051453762806806b56106c70355d05d62672978b6250a162473273e20f0075467ca7ce5470167ea01504a0592aa08647205678f7f873e0005143ff24413b6ba6c425433e33b02101b65b1a728065c2cd0a67c173e00050954f72279770806805e6ea70800051471971366866970800783f06609571270800007a0836ea7220005147087226ea06706636a73e3f923923e0083ff0310353fe01744e0a10a52cd7080005140f550900100254124354229e6cd08472370372d4e25350fe3c8,
0x3ff24400300b13b3f923903103506569a6ba6c42cd25433e3330a75151b62cc5162c003673e0005147cd0070015461363f923a5470162aa03877a06578b69a78678733e13b1ba71d34e13877a0006c40d01ba34e7870004782ba0a50322cd7860002392a978b05608150147823d0a10a502078027b0c377a00051406706679b33213923924300177500051474d3ff24400300b13b3f923903103506569a6c42cd33e33b7720ed0843407610005147cd00700123e08623a0164747ca00b065239,
0x656c433e33b0d20ed33734008674d0005147cd05d53706b78b69a77273e24413b6ba6c433b33e65b0ed0d265c3407543c408608f78f25f1871914dc73e0005140077ca51f7ea5200862cd78f6ba13852b75f7fc08f3591c91bd41473e00051470861573e07a08376153762806b56177255d05d62678b69a77a6250075466247ce7ca54720f04a7ea2aa0867b978f7080005143ff2444fd13b6c433e33b65b1a765c2cd7c104f0ae47277a00056076155d76100051473e56055d77576107b77a
]
private def chunks_g0_7 : List Nat := [
0x8123923d13901e3383320e70e577749c50f0a578c27b0ab77a0007bb69a77a6c40d00cf34e7861a00407ba55a4a377a00051433e33375813b77a71d13834e0f37860320402cc55a0a70aa3b277a0002ba2bc1ba7860006533fb4cc03c1d82a14ce1be77a00051474d53762806b05d73e62677278b69a6257326247610075467ca54751f01573b52004003f2bb2b12150567610005142446ba13b2546c402101b33e33b2800ed0af55a3407bd04003e0862c276100051474d24400300b13b239,
0x15934078700051453b46350100302101b5dc0687c05e153a5dd4fc7d00535df2217b823904003a0657af47c2790a679000005003c7c078700051454f06c06671383f6bc6be6bf6c06c16c26c32393fb00a03c03e2d07ba0b00aa27e53577a00051464a61564d64e65076106c77576100051451e76107a06807b77a24400300b13b23906569a6ba6c425433e3335150d20ed5167871b62d12c062704044f55a76100050040b62704032755a7870005147cd00700154613665223a54701677a065,
0x3d770800078d33e0d97080005145e15657085dc6195dd61c5e061e76162054f62172262279762377a7cd6ea06807b71336b6bc6be6bf6c06c16c26c323a79024400b2390657967875295e00005140075465981803fb5475994d203c47859a59c59b7900002447875000a57905012ba02104027b55a0c332778700003c03d0393fb7af0231882790ae0aa5107891593407900005147f114554f61978707b79761c3fb61e0236207906225b903d0396235ba7af36b44e28a1880a50ae0aa510789,
0xa30a42793130c377d00073b7891a278d34e0d978d0004ce33515978700051477a6240c00c362527762618862951062a15933577d0003133270a40a673b3d703277a00051464600700154659801e07b18054759923d4bb59a08159b59c76103c03d0395022270c95353130a47610005012ba1a202134e35027077d0a476100051471350b6bc6be6bf6c06c170800754601e3fb54723d03c0817c078b2ba05903f2157080005142447cd02100b3fa24303c1d70653fb50f7080237897940a31a8,
0x58e58f59071366866936b0fe5394e20c10e10e34a21ef00023e23a75b76125418218536a3c611178d00051443e72a51f01701a5202893d70a677d00007b08123a75b8337d236f76100051400800123e70800051409576b06807b1ef0010032441ef00051423a1ef0a00a10a279653543f06508100723923d00a01e2801ef0005147cd52927170866866936b76124443f00b02124350106503c1a077d50f63264363364463564563764763864834e3751a21ef2c31ef00077d3fb02318878778d,
0x56055d77579076b51e74d07b23a1840075460161365476970a147848f49c1a018400051427101e23d0816970d06c434e13b0f31001a07864410400a42d03b20a669700051433333e75813b3a544125d0eb0a413873b3b271a0400a603c2d069700051424443f13b00b0a12430656ba6c425450b33e3335150210d20ed5162716272d16971741841143f018400051400100324479000051450954f7227971ef06705e06683f76470824343f00a0a10a577d07b5292712700a478d54158c54258d,
0x23d1ef0005140a00a143f54613654748f49847519f1840001455e04fd1ef61518407a08351e69756074d55d14500073e55d14756156769700018406806b06c7726466970867860a156a7de56705d56155d18400051473243e51f75552005d2cd78672900754613672a78f5471387f773b7fc34e5010401ba2b17860005142444fd6156ba13b2546c402101324d2801840a60687c133b65c65b78600051469743e75505d7ea24413b6c434033e33b0ed6970000a10a20ba32130105d697000514,
0x31f78c31d6696d30ae0c93c672c7384ce7380005140a00a10a26e606569779023900b1392443321360d04983b50e16970005140051353320d633e13627c28301069700051476b5e000553a13553b6970a00a10a248f1364482830105e000069707f07e3320d40d635833e0fa0ec3a569700051430f46c48e08f52051f47413b33e0d20ec3586970005147f17904fd6151841ef24400b13b23906507e7fc6c430f83633e08f0d23365e00005140071ef07f23d01501e2711ef00043e30f01508f,
0x7b207f07e33833d3480e50e23b66fa00051424101517351f23d50c52008f2cc7383f92a80387b200004003e03a2b54080651443487380005147387867b233e0d613b33224106551f72b5202cd2cc6fa05a6fa0000d00cf79406572134972b0e219f3ba2b37af03f7b200051423900b00a13918324134851f0e119f5202b42cd6fa05a05505955a2d13b52880c37940005143f92aa0380342cd52003251f2b324106500b23978600051407f07e3da23901501e13927b3323480ab0b16680cf6d4,
0xc90ae82b6577ca0005140046a313625d33e0650d63327b90005147b50653320d613933b33e24e7b60104fe2cd2a700d0140580383fb29e2120597b70001a71aa2a97b600051424f72b01101052c28428a74c52d0c30ab7af8122cf3c63c51fb7b50005147907cd6fa24400b13b23906507e72b7fc6c46ba33b83633e24d65b0d252c01b65c52d74c3c37b23c410f1324ce6fa0000a80a53c228328414c55a17a4d71c01f22b57b20005147cd0075461365476fa0a80a50a747b4a050e0d613b,
0x6677509079b83f33200500653a23e7080d413926453b54100f24e54252c0106fa00d29e52d24807f3367d47d30a10a22835e000047049215e1c441205405a04f22c7d400074c7ca0aa0ae31d7d300028a2840ab7af0c32cf67182b1fb4ca3c67ca0000110100a50a72846fa0005146975e07cd51e6fa00400553a13553b7b97ca0a80a50a74517ce00b24d24e0655e00000110102847ce0005147b707f07e3da3320120d40d613974c35833e24e0fa0ec52c3ad52d0ab7af2cf31f78c31d057,
0x51406706609023e6ff54158c07f54258d58e58f5907137006684e36698334be36e12f7f80005146ea07e07f5293da7ea1427f33d75c35c45c65c95ca5cc4e15cd7f30000a60a328828378c0c14e33940e17f30005147f150b7131706bc36e3706be6bf6c06c16c229e6c31f13fb7ea0005145895a674c58a5a758b5a87136bc6be6bf6c06c16c26c323e3fb06709507f07e7de36a70129e0542d02d105a7d42cd1e14e141d1aa7010000aa0ae31d7de0000a00ba31f7d40005146155e0067,
0xa40a10a247528052d52c1ef00051400400500653a5875a453b5885a57010015467085470672aa6ea07f07e23d2a901501e7f305676b46d7ea0a166827b6690c30c136a82b2d11f97010005145895a658a5a758b5a836a1f84d33751c167933d6787f30005147fa7f358970158a0a80a56fa58b24d7130656bc24e6be00b6bf4516c00676c16c223e6c37010005147f30a50a76fa76b28406706623e6ff54158c07f54225058d7ea58e14358f3965907007f30007f37f87f30000a10a22837fa,
0x3967fe0005146738336724e33360e580c00023d36e36f18c8080007fb00f3f90370312a87fe00051424240251f1765203737927fb0005142446ea00b07e2437d40005140070080015467085470676ea07f07e23d23901501e00b00a1ef74c7de7d47ea0a832b50827a7f83f92a903803405621903204a23122801c1ef00051461961c61e6206217136bc6be6bf6c06c13fb03e03c7ba7f800027b0ab31f31d78c0c94e33c73c869981d1b93b37ea0000a00a17d46717ee7d400051476b4411ef,
0x3fb6256241ef00051466866936a80e6bc7196be6bf6c06c16c26c323e3fb8081f12a42a504180d00051480d7fe71971366866936a80e07f3190b10ab73f3376720e40e66734e339611e0ae4bf7fe00080c36e4ce0e44e311e12f3c480e0005147f161961c61e6206217136bc6be6bf6c06c16c26c323e7f83fb03e03c55a2d02834300a303f27e01d21228905972a2a407f80d00056f51d0a50a728450028355a7fe03e03a5024087f800e7fe00051471971366866936a7fe07f80c4ce0e40e6,
0x5472a92aa2b30560485017c307f70176b71b2cd3d77881400a60a31c949a8100e70e835f0e700072b28a2cc7c30ab0a54757c300051483f2436ea5465295477fe4fd20f2aa72b0562d021104d2b30487c30a80a577247532306f0ab0af24527701e45b0c97f96546556573c87fe0005e003903b2117fe0002b42b304804003f2cc2b60a60a303c05931c7d75e000051456055d5e054f51d7977011ef7d406706609083f24300a7fa7fe4fd43f0a530f07f80d71350b6ac62a23e8086291d8626,
0x613556907f08f7b530f78556900051453a54053d53f05e05d25d24f6a36fa7b57b500051456953a54053d53f05e05d25d24f6a352c0110106fa52d7d356900050b70105e05d78b76b74725d24f33d6a30110d256925749206f56900051474424f52c57c16e52d57e4ad57f70100051450954f51d6286aa05d05e7976266a97cd6ea78b6256a807e07f6246a783f7fe55400553a24f53b52c01152d0e76fa2577d306f71b6681406694be4f84e30e50e434a0e700051483f6ea54f005546797,
0x33e5e000051483f56961961a61c7857fe24343f00b24405e09066363407f06a6337d863252c5e052d5690005145461365475497fe55d54b56154c56748f1470d007f06a3475e019f7fe00005e05d74776b34833d0e219f3515e006f07f30f7fe00051461d05e05d78b74751e72b24354613654734833d0e10e219f3ba2b37af03f7850005145694fd56556155d05e05d78b74751e72b40024354613654734833d2aa0e10e26d40563b63ba6d30a50c10c30ab82b3c53c665712f569000514005,
0x7381441b02a840805a4970005147590a80a513b6ba4974a07fc24d65b0ec0d252c01b65c52d3c37b249700051478575913b6ba33e33b24d0d265b65c3c43c31323e84dc1911252424d71447fe00051400713633e13b24971d51f1385203472cd6d47c16d317317537e7850005140d00cf6c469272134913b5ab0e26d475951f3ba6d31365200b10ab3b63c50a50c33c62cd6991fb5ab00064676b30e73330f0a414508f5e005d7624ac4ad4621dd75f0005145e013b77875f5e00007546c40d2,
0x33254113954224e29e01000d50104605605422056900055d56006a06e0707a04a00000a00a16e61ef4634ad4624ae1e41ef0005141ef05d06577506783f0057087fa4480101ef00056056149700005d6971ef00056f1ef5370e76e605d06a55d56a5615675650e70005140e761562856964a07e08e64d75f7cd51e64e56565056165255d05d6265e074772b62508f6246534970040057b50e70005145ab7fe0a80a532355a0af49700754613654733e50e47b13b24971d51f17313852050c347,
0x5ab00054454400051400400513550b7015690005145695ab55d56006a77075513b4744740005147cd05d06583f5ab79023900b1392443325461360cf0d05473486d40e16d350f49c0a56977380813da78c01501e0ab27b5ab0007867947380004fd44119f0a42b43c62cf71a1f012d03e0595107d76970005147cd00553a13553b3327b90d40d613933e24e6fa0105ab0817b734346c7b65ab00051433652c0110fa0ec52d7d33a55ab0005144a005d06577506783f00653a13570823e76453b,
0x66866936a1824e336c14b0e50e417b4ce50d3dc1310a41293c82784c30c04740005147f17087646bc7192446be0666bf2436c000a6c16c22a06c30413fb03e2d00a60a344f3262ce0c14740006151ef4745ab6976a305e7751ef00051455d4636e65604975e65375655675e54fd1475e403903c57760c4627b460b0a37496082cc6076a300051453a84653d06756953f54069700051454400400524f25d0106a32545ab0005145ab54413633e13b71d13834e3470f35440002446ba25424d01b,
0xba51652d2d12cf0500530352a30fe0005140fe7136bc7196be6bf6c06c16c26c323e3fb03e03c2d05012a00a70a301703b2cf04f2b40597d74440818081d81f136a0fe0005146dc6db36a0fe43f0a580d77d0810fe00051462162061e61c6197193ff6326436336446976a30a564580d64708164872a0fe65583311e6544ce4bf0e60ae3960fe0003c84e30fe0e14d60fe00044e49c0e11533486a300051467863867963763544e4c318269700051424f25c2546e601752c51552d516474713,
0x7386e624f52952c01001152d5012544525460a65472792aa0580562b408275f7c37af04773800076b46d0c32cf3130a475f00051406505d0813da0125017004747015465472aa2a905673800044e7fa2cd0a57010000570550582c47000000420470462b847400051406605e06783f7087640fe00500653a8466a623e53b6a554158c54258d29e58e58f59071366869f7636a26ff08170080c3344ce36f0e93381bc2a373a0fe00051424300a4740fe0a00a10a27fa50028544831b5150a852c,
0x72b7097137197f850203e03c2d06d700051423a66862166962036b61e61c6193f970970a7090004fd76b2716467b278603c77a5020c977a0007902ba4785017cd77978b6ea54f01f0210407977594412d06d70a40a623931c77f0c07b20005146286aa6266a96256a86246a77862ba4780a559a79459b72b6d74fd6d70002d03d704004820f7940007cf21475f72b78620f2aa0567860007b403b04155a7af2132d232101e0c227b7860004fd76b04127121301e75f0005147cd00400553a53b,
0x24424308270a76b43f7123d75c35c45c65c95ca5cc4e15cd6d700008207e0a60a332731c0c071200072b70a7127092d055a03903d3217af0a527927b02270a0005147123ff62862662562477a20f5b90465ba3d744e0a571200077a50101f0a577201b44806f0ab24727902377a0007943d77ec04577a00051470a5297123ff62862662562420f7c42ac0565017ec01b0483d340821f04d70a0007090822d055a03c3213275020c070a0007b403e7090005140075465985475996d723908277a,
0x28527c5158380a80135166d754158c54258d2a058e58f59071370a0e373f1a539550d4fd1790b14e31ef28e1566d70003343370e470a00023e1ef01d83317923a8083c607d08a1852426d700036c4e317b14b50d1ef0005140070017f214500051400a0022390fe0005141450e71ef50954f7970fe6ea7cd7387906d706505d08183f23923d00b24454601501e54770a7124780a10e700070a4780a527127b0b17ea7de7120007cd70047422321903b04103c2b670a0005147cd6e678b5296d7,
0x55d5e706377a3372390d706506635752b27c28350352c01301b52d24107c2b63581bf7b200005c06955d56a49756556778600051400254153756027c28354255d01301f66e06333773807c08a24277a0002a23361c373800051450954f05c0637977120095915a95e87385e700254158c5925aa27c54258d52c58e52d58f4765905935ac5965ad5975ae4ce71200023906506631c6ea07d77f23a0ba0cb0232867380007646d70650666ea7bb55607d77f23e2460ba01d27d7120005140fe283,
0x3ae50d4990a64ca6127b228400f00e2454ff44b0900c95013c81e46120005147b25ba2455b90902a02a11c87b200002000f2502861790c93c87b20003da2467b22842861540c961261200051400e16044b3b60c96543c86557b20005147865600a00a10a255d71206361579b7b27647b50027b628327c3320d40d53370d33ae3b514b71200051400200306506625d7b600051423e13a3376720d20d467333906506625d1385113ae3b56d46186d307c23d3811897b50005145600095e8137,
0xa60a30d77b27b76ab34372a3b90ee7b200007c07d3363da78c3332460f90f63ae50d4993b20c015e3c828017d7b70007b207c07d3363330f90f63ae50d4993b20c00ae0ff31450b09011150f7b200024800d4ff4490ae4fd30f03903b0902a07b200051461224851f00d5207b20a60a327c6120007b22cc4ff44b44927c03a04c0c94fd29e2d10af0560542d321b4130517b20000a43a72870ab00f24508a2507a20180904537b200007c07d3363330f66120a43a70ab5071c81c32a6612,
0x80e07c08a30f0ae44444900d3dd0005147b24ce33771480c12c0e371507c08a3c71323736d16d239249471671771866e1a529e1e14fe2cc2a800d1c54083dd1e53dd0000e60e43967b200051413479b3320d41390d60d533713a0d36120a56357b26337c363207c07d7b73363330a40f23a40ab5071c31c82a661200051424872a51f5202cd7c116a4ce4cc72c1147c30005147b733307d24851f00d5204ff2cd2cc05a03a41321b04d7b70000f60f250d4994ca0c03cb3c813011a12d3f07b7,
0x2b771500005c06955d75543e4975657140000a70a30a66d706d05c2ff6d700056055d06376423e6d707c07d23d23a01d4494ff0ae0cb4fd3140397142d161579b33350b1b11d650d6d700051454f52979727180802064250164109064071a63f63e71400066e6122390fe72a65177d0ae44401701a2896d700006506631e7bc08a23d66e0006126157b56120000f56ea76454f0667976d761200051453700200354158c56054258d55d58e7b606358f61259054f55271366866936a3dd0a70a3,
0x7163f97190377136687b26694ce36a83380c3c708a1322ab2a83731e171500051461513a3376720d467333906679150843751f51349652065b47365c1fe37a37a00051461271561513a3370d43390650667bc79125d71a23d51f13808a5203592cd1bd6120005143d754f52079751f44443e7f83f90300312cf21b0387150000a80a527371561254f0af55a7977167197137b273f3376120007f803e50271600051414500613a61561233755a0d43390650667bc70950823d3f908a033038036,
0x13a0d775408a25f01f0227160a772b30f3dd00028428a2d02cc0c10472d271600007c07d07e6d72d02cc0470422b67150000a30a631c3270cb6d70007b43f90330362b53dd0005147643dd23e6d737a07c07d71561513a79b33333710167233967306507e8083346546553c710c10e38037a00051454f7978086736726126bc7196be6bf6c06c13fb03e03c2d07150007133373360e96120006120a437a54f6ea7970662390fe7150a577d0ab3153197f808a71980d71337a00051428527355a,
0x71671807c08a7b561513733713a7b701f02228428a72a0a50c182b30f4ca7ca0ab50d1af37a00024525f0657b70006ea54f59006679724571301f0227b22844ce72a83372c7b500071754f5907977136127b27180005146151373377387170000a70a371607c07d2a20414fd29f0ae04e47671600051471659054f6af6ea7976ae06671366866936a80e08a31930f2450b176773f33771600051461513733773808a30f0ae4764994724941a67160005142390660653dd7156ea61513752b337,
0x4132a20cb04e4080102832882890c182b17d3c63c51fb7160000a17fa27c0107120003dd0a00a10a27ce27c3dd0005143dd07d29f04a0592cc04c4086fa3d71351343326fd3dd0005142486ff58951f00d58a5202cc3dd54f59058b7977133dd0005146151353320d41393373dd4ff44b44904c0c92d15b90545ba41374c7382d308a0572a83dd0000a40ab3dd08a2507a20120904533dd00026431900f0a52873dd00051471271456055d06337a0095e85e73dd00254158c54258d2a358e58f,
0x26300f26408a7c37a23360540905012a00121c35057020004137387c300054f59058b5527137b500007c07d71654f5907977136127b271800061579b3326fd71600025c0a30a671607d07a29f0595020ae4fd7027020006ff2480ae00d27e71600006d05c06906b7a03dd00051437a61a00400500653a58761953d5883dd78605c74253f56954037a00051456055d06384676423e06554158c54258d29e58e58f3dd0a70a30a67127162486ff00d0ae4493dd00070807c07d29f04a0592cd502,
0x36a08a8331313c772c36b13272a0843733176d10be6d273f4940b10c93122730a87d300051423e24800254158c7b651f00d54258d52058e2cc58f7184fd29e7a254f5903d75520a80a57132876687b200f66961236a08a2647fb7a200051461571679b0843323170d41390b133726300f24508a7c37a23360540905012a00181c35057a200003a04003e22671800051400500653a58784623e53b58806554158c54258d29e58e58f7027186ff58958a7b561571679b0843323170d41390b1337,
0x7a38854f7977b26bc7196be7ea6bf6c06c16c23fb6c37a20007136127b27b200051461579b3883320d413933723913a5415427c37ea29e71638800003e03c2d07ea0005140650667b625d24623e52b13a6723346736548086553c710e3883891903880005147ea7a261513a3370d20d43390650667b67bc24925d23d51f13808a5203590fd1023ba3b64370a52cd71a1bd7a200051454f7226ea7970667d36bc7196be6bf6c06c16c26c33fb03e03c2d07ea0005147136687b270a6696124ce,
0x8a5203592cd1bd4c600051407c07d07a33355f0650667b625d25e24678c23e52b4c675b67210b1896733c438d11038d0005147f10f50fe3325600d41390d555d33723913a0f654125c3b05420ae7c34fd55f03c7e82a01c855f00053554f72279777d71370a7f20e907c33680d0e406650f78c77d0000f56ea0630660fe80d27e08a0ae30f7f20005147647f10e76bc7197a26be6bf6c06c16c26c323e3fb03c2a003b7bd2cf04f42b0c13260650fe76123927e77d0ae77d0005147a207c07d
]
private def chunks_g0_8 : List Nat := [
0x52b5162d00364157ec1c877d0002a37177020005140a60a70a355f07c07a3367022395415422a371755f00008206506632732635752b78c0cb0f150350f1bf0ff47f3a50b170200055f0650667542f435752b08a50330f1a90ae47255f0005142393325415422a373808a31930f0b10ae7bd47249429e1aa55f0005147647027a20a70a30a677d61579b38d4c60fe3320d41390d533723913a24800d27c27e72a0ae48e0ee0f23b938d0005140650667b67bc25d71a24923e23d13852b51f13a,
0x36b12636f7b20005140636bc7196be6bf6c06c12a32a20417b200051477d07c7b26bc7196be6bf6c06c12a32a204177d0005146ea06623900354158c7d354258d59058e58f77d00051461513779b33713a0d755f77d7a208a7c323924554100f01f54228426328a2a30a50840c130f3330ab1c87bd29f55f00051406506652b2f47b765b01f02265c28a2843c30c30c10a582b3c413310f4ce7c30005147025425412400650667547a200051413707c07b07a70233354254124023b065066515,
0x6584632777d0ba3880091378073370fb3880007643883880000d40d53370d30f63ae7c30005140650663273260cb0ba6460b177d5e75e87647b623e7bb24601d27d77d00051450247e47f1374183361bf77d00051453527c00a0050fe27d0650660ba77f6ea55f0005143dd56055d06338d0090045e85e755f54f7226af79777d6ae0a70a30a67b25356ea0660fe23928027c54158c76754258d58e58f59071361233708a73f3190c138d00051407c07d7b271361266870a0e36726694e2673,
0xf537a3370d41943323fb7b637a00051413a19723e4137b602c2a537a0005140090040071373371972a302c5620f50005147f10f50e714563637a38d0a00a10a278656055d06355f61579b3887c37a208a0090045e81375e733777a13a24006506652b28325f01f0e70005147647a213a3370d20d433206506625d1383b53ae6187a200051477d7647a213a3370d43320650667bc3da7c300051424823e00d00227c7a20005140095e81375e733713a0d77a277d00051407c07a07d3337c3332,
0x77a0005143ff77819306c08e07038d2ff5621cb16650e5100bf38d0004ad2ff4ae11a36212d5100bf44844e1795620000aa0ab30039d06e0e134938d00002c56238800037a37974255d5605b35654657a519237a00006706337937900051438837a00100200354d50938d00900455f2a302c56237a00002902f02b21b55f0007b638d2a302902f29e23402d38d00002c02729e38d00051413479b37a55d5605b348856537a0005143885b20045b43f938800051423e3fb0060273f938800079b,
0xca4427fe0007fe79008e07080c06e3000a30aa4fd50b43f7d31ca2d74ae0c11154af7fe00025424d01f01324280c00008b06d7f87d37c34fd08e5650aa0ab3015612da0c00c928600f0232477fe0007f27f82d70a46632737f80000bd0be31330108e7f80005650ab5b35612d77f200003903d2b67d30005537002b62a80477c30000d00d11924fd56556138d08b08906d77a7a20ab39d0e50e134a38d0002fe2ff0af0c228327c01f0132427a200008506b241401246198023358343265149,
0x1663005100ca77a0002297a22ff4fd19250b1ca4ad1121d61113c74760ca77a00022908619277a22900006d07024480d00008608506b2412462f677800d02308926577a01802822980d43080e2290000af0b030280e00022950b4301ca0b84ac17817736880d00051401a03903d2262c413702e1982293583431492290005014ae1d77fe0007fe08608506b77824124608906d02377a7f826503d2c41983583431497f80007fe08977808e07080c06e3000aa4fd50b1ca4ae1d711450151001f,
0x51400200355f80d22906806a06977924d24308e00d00e08230125401f24701d77a38d4fd3ff2ff56572b7b83e65612d90c00c92862290007b40282212b50390437ec77a0000c243f3210af3e60000bc0be0b327938d00077a38d24324508908b01f00f2297f83e64fd2290005141340281927d34307f250b4401ca0b848e43e4ac00d16a25214917734a3630eb0ea11111b3e63e60005650aa0ab5b35612842da0c00bf3047f800038d7f838d00051477a08924483f08e06c80c2ff56206e,
0x81528455f0ca2f281400051481400908908b06d2fe2ff0c20af0b181521b40155f19308e2f23010ae0c980781400051474300c42426902b1975152ed3bb5170c95193018150005143ff02b81300c4240b18145b70440194238140003fe2a70190704232a805281400077880d2ff08e81144e5010c20bf0462d92a805281300001f2424020130180524484230c281100051413706806a0692b53ff24302b19307e0823013e613834934e1ad5012d714b0c34487b400024d25401b0132185b73e6,
0x51481619755f39d3a000c13b7432690c902130124208e1463438170005142d74242da7c313a08e3010c92dc3a21968160005143ff83f02b2d742404600c13a7cd80d39d08e2a81bb30006e2b53e61ad13834b8130000860852ac2a704a8110007b47a20860852ac2af04a7a20005148147a23ff83f81302b00c4240b12fe81107006f08f2af3000440ae2d97a20002ff8114200462a72a808e05244e2d90bf81100008906d7a27a200051413881424308908b06d2fe2ff2450c20af0b101f022,
0x55f7b40007b408908b06d81319755f74381808e2a72ac04a7b400030030106e0c90b33493ab0d88180005144242d72da7c313a08e30030106e0c93493c10db8130003ff5650ab02b5612d70462a708e30006e2b534734e1ad7b400051406806a0695b17b41373492b53ff83f08e0ab02b34e2d71ad5b10005142295b27a85b45b502e02d1964fd5b65655617a20aa0ab8130695b13ff83f08e02b0823014242da0c913a3a222900051481181308908b06d81724501f0222697f800c55f813000,
0x27c2832d70134030470422b67a20005b108908b06d2fe2ff0af0b10c27b42d77a28167c30d20d40cd08e3ae3010db4c45b100051402b55f00b00c7437a82690c902d5153012ed5175197b40005148172fe2ff2d75af0ae0cc0cd0af0c25b08133b51391b87a87a20005143ff02b19321400c7cd80d08e2ff0bf49849c44e44814b5b10005140090040073881372291340cc0cd5b27a85b45b502e02d1964fd5b65655615b17a28117b42290005140aa0ab7b424308b06d24501f0222697f800c,
0x5b45b200200341180d06e2ff0bf0ca81330050b5654977c37a208e0892445b10001ca4ad4b01128130005144fd5655610ae5b17c381302b55f3ff00b00c06d0892452fe0210b12695b100051421400c80d2ff0bf7f80892fe7a20b100a2d74743fe2a801905777381300051424375013949833d0e10e23b67f800051400200355f80d2ff0bf7a208924344875013900e49833d28414b0e23b67c30005145b100200355f80d2ff0bf7a208944875079000e49808e28414b49c5b10002fe0af0b1,
0x30076008f81a00006d0892ff2fe0af0c227c7ce8180005145b102c02a0277ab4fd56549781721a3ff00b08b06d08955f2ff2fe0af0b10c227c2832d72dc5150135175193010c90ba4445b10005140080015b220f5b55b681601501601721026926a74c05b0c326b0ae0c92f08170003fe5b78160005145025b10080015b22145b45b502b4fd5b65657c349701621004e4ff01326926a0b10c32fe4750895b10004035b77c30002aa07008e2ff0bf47547849849c1ad7a20005145b1029028192,
0x4204ae1ed5620008260bf21402a3e081847508e04b47882600002f02b8188260002fe74c01201025081a0007a233d2a919681800056250281a0ae8188250702ff0bf7ce44856200077c33e8250001930d281a81a00002a1945625620005141644ad16e11211124f4493c706e0cb3613c811b82400051456556750b56a16446c4ac4ad1dd16e4ff82300081a5104491cc01001174c2fe0893e082156208e77c34356433e39f0ec56200008f06f2558210000ae8185000bf2ff07006f77c34333e,
0x2147a877602981182e00051438802c0017a882d00051400b24124601a82800056206a0697790702ff8288265025b14491943e051008e1cc4ae4ad1795620000bf0ca75049850e82c8265004487f81cb08e4ad4ae44e1798260005140080015b28265b48260000e20e13b682c0005140050061357a724f0105b10bf0ca7507ce8260018280005021943e051008e1cc4ae5011ed5b10005145b10050061358247a750b82381a4970895620011368254d20701652ff8265024491943e001051008e,
0xa42698420000bf0c03048400005650ab49726983d00001001225083b00082508b08983625e24901583a00008608583682524908901525e83900051456206c06b0860682f68310050061357a783624983383477c01508925e56200051400300b13b77634033b2a72ac1ac83600083319877c4142ac7a408905b2ca83400034033b0ed82508975335835f10383300051482882d83082e5020020037900c924180d08930425e0bf0ca0182832fc0b88310005b27a85b402e811830000514008001,
0x1393a233d0d38390005144242695b102b5150105195004075170c004e2d85b100051400154613683a83907054854a84521402b8475b108e33d2a919654800051450b48f1640bf0c06634704b12d604e40801042026a1f00144ae40308e04a2a98470005143e008e5b150b48f1640bf4ae47016f0555018450000aa83d30001006e24f5b10005025b11943e001051008e24f1cc4ae06e11430050b0aa54a00054a08b08954883b84283d84466384026c0be0c13035480003a72e11988440000bd,
0x4308e40324e01784800084850224f40806e04e04304c23340302d2d50b82832890b40bf01a82b23718f17836184800051452c01152e84840301400d26a84800004504a2d52b40b808e45225506e84800075048f84700006908b0898248408397ce0bc0ca30483a00024f25006e1703633671128390005650aa0ab4975b108b08984083b7ce28324f80e06e5b10005145b113483951501024f06e3002fc51908e0b35173e07f22d840804e5b100051428828a00f00e25106e3002fc08e0b8253,
0x5b125400113683d84548f41121484002d02b0822a954800007e07f3e02b641102d2a92ab0525b10005485b10860858345480005325b183408b82577c56477919375033b06e2aa0ed02e02f75225801140704b7f27744377322d75b100083683425d06e8340000705b150254a02c19408951083b1cc83a50b0aa0ab74c83d30228a06e00f00e2515b100083911416e4ae36408e1f32ab83a0005145b150b16483a8476630c00bf2d62fd4708483e005508e5014ae16f5b100084801016f4084ae,
0x55f4034972d704783a0005143ff02b02a1932d75025b982513a83408e30006e24f41125419534734e14b82500051424313933d3480e20e13ba83400042423302d2dc0c982524f06e3002fc5bd0b85bb28882500074200d00e19319540327928a0450445bb2dd5bd80030006e82500051406a06905e24f57f57c54a57d3ff5b102a19325441119534e34714b5b100051400800142483d5b202f01b0135b52185b65b754a0005140050061357a75d654806806a0695d577924f5d107054a0105cf,
0x51504e0c92d85171ad51934e84900051481601921384884500854a01621440821004e8450003ff08b0898452508450000520442a88480005145b182500800154a83d5b242424f5b502f06e5b630081608e0177a824582d02d02123482500082508b08984524f25006e2fc80e3020b428302001824282500051457f57c57d83a02c02a38819400b55f21b2d72dc0582ad2a82ab08e30030106e0b30c92b74941951a81ac3548450005022b684083a28400e4200570472a883a00001b0130ab565,
0x5b250200100200323341123406a06e02e84550b1ca8490a04a08250008494080391d62d73640be0bd2d84412752730438400bf40308b44201a24e08e7fe4ae1858490005144fd00200d01d24143e06756a0b374255d56727544313413a5b30bd08b39d80d2d72dc43f1a02420b80bf2894921568490007f20580aa0392b930008e8450005144fd0aa0ab56549782500a0021387ab82d5b202d5025b55b684506a0692b58493ff24302b19307e2d734734e1ad82500051400813683d42426e347,
0x2f56100051438801a00a0175482fc0ae0b03152892830c354a0000ba0b828954800037974255d22956253354854a08606806b0858312f62290005328258332f64fd5650aa0ab56154a06a06977954a00051483a00800154a42484902b02c7ab81754a00051484b0ab84952c52e83a24479060f01b83a00008b08906d83a83a00002a3883ff82808b84b0004085025530c97f22d804e8490005145b40281920275b200200355679023406a06e08b1988338330005140708250295b4028192027,
0xd20fd1023b68490005144132c213a1953563590d20fd1023b68350005148252f683557274255d84949756106e6497bb55620f56100051400900713782d83a2f456206e5735752fc0aa0ae8338490006494185631952c283a0004994761a683300051406b06c8252f683551f57274255d49756100913782d2f45625215735255755272fc5280ae5101664ac52a8310005142418160035b65b25b58250002af2ae02f56200051479157256102c02a54a7ab8175610005020ae2fc5755732af2ae,
0xc30ba27d84e00084e06e30084b08e84e0005142b535604e1380cd0f121025f50380202301f0af2fd28439f0bf84e0005145020ae84d00800141324801601521021304e4080134200470572a884d00084d06e8490bf2fd2ff0ab32c0b874355f2c22dc02d84d0005143002fc08e57584b4132ae00c13a5735728162425b65b55b200200f84c5064002ab13935e35d1c584d00002e02d23484c00051402919755f00300b00c20f24526319635e35d15f84b00051483519755f00c25c138356359,
0x6c06e5b084e25c0250cd19513a5032c53420af05a0550f12ee7f239f2ff0bf85400030008e2ab2c805a85300051425c35613a84e00051484d13700900784e2ae84f85385108e00230006e2c219535613a25925f01f84d00024540002201f04a0462842d82d70c385300051420f5b22ae02d5b52c25b606e8162fc5725755738510000aa0ae0b04762da0430420b12d82d90c30440492ed84f00051455f56319700300c02d1963425b284e5b50aa0ae5b64998334a58160ea0eb0d847214439e,
0xb854803a43001d0464098450005145027a723484c13a8172fc30057557357224106c08e2c803a71883101d50b8452ff4770bf0b80ba42e4350458310001db1ca4b08310000cb0ca0ae2fd49250b44256a1ca5674b149716d39c8173423441028170001ac2d81a81d74e98170005144fd56583156107005e74255d49784d82d02c02a19400b00900a81755f8540aa0ae0b044949985513a5072480140132892830c35610004a53420eb0d80ea0b139f39e0ec0f10c33b585500051485355d5af,
0x5024130ae0cb0ca02f4fd84f2d62fd04e5755732af06c40801000d01426a8170005145610290280275b42ae2c25b205d06e00100200374255d80d1921348310091378458172412f451f5725215735255755272fd5280ca5101664ac52a56100051406c84d84f50b1ca81713a85408e7fe4ae01f1144425100ca8170002632450228540003428178335103a00bc0bd1142753c81888170004977a056756a84f00056584f49784d0005142fc30057557357224124206c08e00f01f26345c506,
0x1fc77c0002ae85569300008f06d07030277c33e0b475054500051481706d07077c56433e51e33b5450d27500ed0ec2aa02f5070c30c13a34970a17320a556550b16474a6933a300081702c19484d8555735215755252fd5270ca5104941cc5284ac52a8170002a82b005a8550005147ab00400619702f3426816958455650ae0aa0b049728b8550b13b03b10f184d00051484f50b2d51646868314ac3615750ba0b61161125732a706c4d70eb0ea0d839e84500068269668369868446c685831,
0x14b56100051456102c02a7ab3ff25c0085610005145022a38352c255d7798465af0680bf02d4fd5b02ff7ab5650ab5b14975610000290280272c25450005145610040050068467a724805d06e51f57274255d1353a33002fc5455756985732a869302f1972a708308e77c50b56549781784d69669534233c3441023a300051437384d1fc50618e26400b01a01784c54848584d0004b037b1cf84d00002c05505a4855060ba0b80112d804e4ff4090ab0172888170005141644b0112171364506,
0x39f5610002fc4b06981326963625b10005143a300684624806e5722fc5750b60b25732f62a806c2ff0c550244905a0115065610005144fd0ac0a950219482d34200b55f40100806c2484494991443a300051406906a8464fd3ff0ac00700850225c82d00a2290005140e75af5b002537a2293a306906806a8465457794fd07005e72b74256102f02b1973ff00700813625c00a13882d3563595020cf0fd1028183ba0ab0e700051456100900783f82d3ff08e2c219302d1953477ab34e24d254,
0xcf3567490005140ac0a94624ad5cf6d35d06d44494991378450005b356079b5654888180005145af02902f02b5b002537a2295613a306d0702aa3a300037905d05e3e156100051474255d8171975616933a350200500684613502c19424806e3425726816958450ad5650a90b049727e00d14426b3b11493a30007f60c506c2fd2ff0b28170005140090040074fd82d21a0ac0a90b002d2f30c80c62ff2f606c69300051456155d0041374fd3420ad5650ac6954975101665b106e3560cd0f1,
0x13a05954100f24854226300d7c54497c500051440124145770804d51f0c82442cf52005a0387c60027b600d33227e0d40b048a2cc0a285700051405c05d05e7cd25c57b7916ea13852b50251f51e3595201bd2a884d00051474255d6158185375e65e55e474975585684d4fd3fe84560706c60824160913b77074900051400400624885600051461903b04161a61c61d43e0b20b72ce84d00051406a06906857765f84684565e4fd65b03b04170946229a0b20bb07f54474927013b3a40d00d1,
0x3e213c84d00071373f70a7c600084d7087646ff7c50ac0a954f6ea5027970668590fe7c64440b63db0a227e28c5350c83207c500051451f5202a805a04f3ff21b0387c600d27e0b02cc0b60a23db7c600051400500685623e51f00d52027e2a80b005a2cc0b60a23db8590005144fd00500623e5416ff5424656ff00051461579b7c500500684685623e06500d54133254213929e71626400f2630848584656ff7c50000ac0a94498580005144fd0ac0a95028570663320d4139337400239245,
0x5147c584d05e53705c05d06f57b7337f455e6ea7cd51e5e025c74708f13880f52b3537720fd6183b45e00005147087646ff0ad0ac0a950284d0050065875a484685623e5885a506551f00d54158c5895a652027e54258d58a5a70b029e85754f7b55a879758f36a58e1f14b584d00051461579b3320d451048a0a24942cc65b1f265c3c385700051484d61579b8570667750fe33208a0d41393e545533633723913a24800d14927e4940a284d0006ea54f0900667977c671943a3db0b6444,
0x2395e70035415422a208a7b72ce0a90b20bb44027330f0c40a54678190007f455e7bd7be0000b70ad0c730f7b70005145e00090040075e84fd5e70ad0ac0a97be7b754f6ea7970662395415424677197c671372273f4763374d06721e66734c25e000051461513751081933713a7b70664002398545415427160844764991af7b70005142f465b65c37d1872457b706552b7b700037d37374037d0007c533777551e81900077d08a7c500005e05c05d7336ea2443ff7b08197be0532d37047be,
0x7bd0b70ad0c743e2cf51f52041254f7978594bc6bc0c46be4403056bf0176c06c16c26c33fa3fb03c4120007131a570a85900050231504f0c127342b43f0c600d08a2e923e8081f11d84bc4bc0005144fe7624fd7be04161577579b7c508a33248e0d413965b33644065c1490c44bf4125784120005140a90b20bb27343e72a51f27552001401a7182434402cc08a0c40a33153090c18540007b72ce0a90b20bb27343e30f72a0c52d327550205301401a05922584d00051483f0090075e803b,
0x664bc00061579b50b5e04925021bd1d85105e00005140a90b20bb27051f52952061579b4885e00a35022cc03e7880007bd0b70ad0c72cf4bc61579b50b5e05021d85100d41bd3323a80660c64414bc0005147f60c40664904401395e000051470854f5297972702710c66460660900fe3058596bc6be6bf6c06c16c26c33fb03c04f3fa56b59f02056c5a023d56e5a108a0815705a278840b5715a30dd36c34e1dc1a250b4bc0005145e06197be03b04161a05e0668190fe70876484d090854,
0xe90e900051471661579b07d07b33283b0d413933773824e0d305905452c00d00e48f52d7170a52d42cf38d84d00005a04f22c71700051453b7be03b53a4bc0095e884d5e76151373370d785906677523907c5417175424bc0006467308590005145e07bd0b70c752927181901f06606507e77164600c0c644184d0005144402390c600327081900003b0410ad0a92ce7be0005140b20bb52927000300c23906608231323a38d0235e00007647887bd4bc0b70ad0c72cf5e05292700c6312646
]
private def chunks_g0_9 : List Nat := [
0x8207e85c54f7977c671930907c3ff7b00532ce2ac04d85c00051413761579b33733351e0f607c3b147f1c385c00070876450285a0667b64574013f90c804d0382cf85b00051485a61579b33213924340023907d54171654285a00084d54f7977c67193db0b60c652927885a00072207f0ad0ac31d84d0005140040068460ad23e50208106554131d54207b29e29f0591bc0005144fd00400684670823e08106554158c54258d46529e58e84d58f54f59079761271367267336f73a1bc338339,
0xc32d93140a53a30005143a37f17494120e905e05c05d06857b7cd8464bc6463784fd0c603b0417093117165e883f5e708207e4763135440be0bc5292d22790c70222710e90005024560c30c13132d30820530592b471600051472b0ad0a97be31d4bc07f45685854452c52d2ce0512b34750c367181d1fa1f61c31bf4dd4bc00051483f0070823ff7b00532ce2ac04d4bc0005144bc0e90ad0ac0a91bc85b0090075e85e785c23940083f54107c07d54231d3e571607a54f7b27970e9000066,
0x7e5cf5d04480c369967103f1f63ff6321e963338437e63411512305e3753a30005142a35b354255d54123908207e06506623a2c241203f4bc61513741879b3371bf3333b10f641200054f7977c67194b518836b36d74a4bc00051447f0a97af07c5cf0347cd5d04817710c80c601f2824120005144fd3a32a35425416a423956008055d2c206604003257b6460b60c62cc32a0a63a300053706a0692c283f43f03f0823a357b6464800c60c33133a300051405e07055b5e68405e54805e40c1,
0xc80c63e531d24607a2a054254123e01d54406523976165179754f5440002bf7bb27d0320a103f78c2cd2ce75b1d51d23c654400051453762806a0690680ac6cb84672b44931d52c07f52d4622ce05e7cd5447bb78f50741224324408201b41003d0577cf3ff2cf6240500c86252ad62606f26b3250c367181d81b15a4bc0005145465985475992b347559a0c359b67181d59c59d1f61bf59e34737e6d46d34120005140090040075e85e73a30ad0a95650ac48041206a0690682c283f72b476,
0x54f6316426297974ce62a7490005145024bc03c06654454f79771607f2a07c65426c16bc5416c06be43a6bf71600051430931d07a2a07c66c16bc6c06be6bf71600061579b33250b0d41d85105440004576460c64bc0005145650ad0a90ac5024bc7647085b355d54453a1bc53b1bc00054485a7b60663f94574010c80340382cf54400051403c54471606661579b77533207c13931d23907a5412a054254400051454f84d7972a07c65426c16bc5416c06be43a6bf71600051424445707c07d,
0xbb27852900d61579b24e33213977500051444931d00352c00d00e0b70c727852d7170c629b3207b67750005147f60c40c50663053120907614fd46e00623e4135410545422a076100051461961a0fe4407887497164132a30b754254165154f5297977b243f0c10c048678003823422003276100074255d61581875b0005147167f60c40c50663054403120907494132a362454254162565162654f62979762a7c671600051403c62b63e2a062c63f62454262e64054163064123e625651626,
0x7031262d08262c84062b43f4130081bc00051450203c70a05e56d5e656c5e556b5e421100843f63463363240a07e07f2437d800a52c22b52d03f29a56d0006467cd7bb4bc0c65073110c10c332b31307f0822c141006f02124570a00051476475b7087615024bc06677561903c54461a54f0fe7887977160b70c75292708192710c63053120902a05426c15416c06bf6be6bc71370a1a10e361249907c07b78d6120005144fd00684623e0815415422a505905429f2a07c007d09083b72f775,
0x2290007f68170703a30005142295104fd1660285451925b406e50b5b211411600200313436580d7b784f2d939f0440471ab22b2f401f08e2452290005140ad5654972d90490440472295b45b200200313422b80d39f01f1ab2424945725755732290003ff21a06d02e6937a38512290005141bc5af5b002537a56106a0690687425458462294fd02a1930ad0a90ac2c231d50202d19507f0071377ab34934e25424d14b1bc0005147f13a31bc61253706a0690688464fd70956d7f60c40c505e,
0x2ae2c21a95cb0005147557426931375e85e72ae5c36075c46085c76095c94ac4945cb5cd5c700051444479106c0b24494625d05cf69300051456d5af56106c0705b074255d3a37b702522950202702c19402a7ab5101cc69384685606e51f5728555215735255755274ac49452852a2290005144fd82d8580a956500b4992ff4ad4976120c84442423fe24828d0b60080202db04904722b6930005145721440271724943625751f35732a86120002f673356d00051400900400713782d2292ae,
0x3374d085867217b6734c20e30005144fd00903e1a15103371f11310e32c836b0844990b22924441760e30005140090045e85e72ae2a35420325412c223906570a00051475b0ac7f60c40c50663123050905c70090044405c70005147647086ff61961a0fe4408547492ae2a303203103022d2cf0385c70002296285377f15c77f63a305e2290005145c705e6ea05c05d7f473355e7cd78b5cb69a50279125c31651f7d980f0c85202816262cd0136250556242115c70005141375e82f44185e7,
0x842460840005142a079151a5185152310654c67b68037d90a23fd28166e01d0842462310002a50fe3320596ab2313330842310005147bb1390653321a10005140660fe0e32a50540592a009008351a7b75185151a14fd54423154f0b20bb79730f2730a54b36b30e300051444952c52d2ce03f23023101d2310005148580a952c52d2ce1a103f23023101d1a10003f984800d22b3fe0481a100051462454254123962523e43a65162654f62979762a71355466866936a0e30ad0a97c673f083,
0x3e049744408e0b60e32db0012110470572a81bc0005140a90b24444944ac6866816958310e900025525406e0e30005140e91bc2290845af5b002537a0840007f175b5c708408400051470a76470850208400500653a84685623e53b06551f54100d6ff5205428580a92a527e0540b02a08577220840005140e37f473355e6ea2447914bc45761579b51f0c81a15200844012313f900200d7b627e8570b00840000340382cf23100051403e03c2b023154254123943a0654c67d90a228166e014,
0x28d01e0152424c60005140040074fd3ff0ad0a90ac08931d2920005141bc00900400713782d5101662920a90b243e4944ac4726866816856826846831bc0005144762fe4ad4990095cf0895da2435d908e5d75d55d14486632da2d90c32295b41921d603d03a5b200280c06e7342bb36219311b4d23ca1e92920003ff84822900051450202c02719402a7ad5101cc0e94492fe4ad2ff1bc4996120890c882d3ff24200b01e28d1bc0005145020e731d4994494ad006135070089010011823612,
0x24f1cc1bc4fd3ff5650ad0a90014974ad26b01e26140217d1f33691bc00051400613501001125a0141bc0a938d4b24711f41bc0005147420e74994ad00400500616e52c01417d51c6d353850250b4b20846d453602a81a53408953252e4750b50c32771bc0005143a356d0700857b71bc02902b29250202c1947ad5101cc0e931d2ff4994494ad0890c852c6125383e04c644453608e00613501001116e0b65348230e353249700113652e26b26c4d22e90c312817e3ca0e90005143ff82d00b,
0x685225444ad1376d34996d45220005b35601bc5650cf4885c70005144494625d05cf5440005140a90b20bb27013b3ac3a40cf52200052052229200048a5601bc0005143795af74255d5b002537a0e906806906a7790704c61bc00900400713783f82d51008207e1662925b40295b200224d25400d00e01f77a26101d0e90004fd2925650ad0a94974ad4762d90524022ad1871e73692920005140ac0c40c53120828408471921354fd4c60005145023e05af02c02a08207e0271945b07ad510,
0xc87394811b00f70000c67304811b06ab0005146726734c26d36d439466e3476b46780f735467934b65415282106f65538438518a0f700015a0f12818060b666e00051423923a0806515104b56ab66e1597190ad6193f161c61e6206216223406230dc78936b4e20a74ca65100051452c53552d4766b30007137870e46ab00076b6463785290c62714c81581914e666e00018836d36b11465100051413700c13b6ba73085973925402101b7b161200051474255d52365f61529265e5c751f65b,
0x31d0816ab6b46b40006464bc0c617c4c870a0005147cd06806a6ab44952c52d14e6726734c26b46464bc0c617c4c86ff0005140ad72b7af6d34126d424439417c4c80c82cf3951c46b400026c6e65292776ab0005145104996d46d36510c873945714e14e0002cf3c61f36510005145e87cd83f7780090075e708008207e61254f6b379765106824d4ff4480f74fd64637803b0390c65294813130340c32112da0210a527161200051472b0ad31d0f75104996d46ab6d32813c518937e1273c6,
0x6b40005140ad71627f3f11b26736721626d37496d44ca12811b3940a73c44e112d74b71600036d36b1117490003f14e21625397390dc0f37133350e20eb3921620001b25101b20000650810fe74527e5390a20a64ca78c36d7160005147164e21623c55396870a568868968a68b2ce1b250017e50e1503980db0e27131b20001b21e950e1b20005147165fb5356d30c85fa6d48373955f95f85f72ce2cf1c47160004c832a1230a20a636d4ca7160005145d07cd5355cf14e6726734c270a0ad,
0x31d5ab0813b10005140cf0d20d433233e08013b25d7584571380c80c634e3b40f37160005147cd74951064a67c0c80c63b16ff3c56513c65cf5d027f18d7b113978b0650817163383b10005144574a613b7490005146d36d43b17167bb74769a74b7491311263ea3b100010c6531091d23c30a73c42cf1f374b00051406508123932b00b1391a10c62445125461f15474842a91a37160005144bc37813b1078590cf6ff0006ff6b443a7cd54f44979707b07a7166463780c65293113132770c3,
0x69a72b0c87855e00005096ea5220005145220670637907cd3b10a90b20bb4414fd31100b6125296b48195e00822773130c33b100051406806a70932a6b450227703c0c30c131332b08207f2435465472bb2ba06f03f2452d201e0a626b6b400051400783f7d40823130c338d0bc0222cc27b0c72d203f03d0442ba6b400051413b64a67c8591070cf6120005146125026b464a67c61551e6ff64d0ad74b64e6506523b106806a5ab3b100043a3b13b100007f07a0ad0ac31d74b0007163b1086,
0x5e50be5e439c2d60500591be5101f44b208b2a908244475555e0005143b155e06708574255d7558456155c743e1475370b60b25675444970092673b100051452255e7f47336156465e061d75561c24161913b3fe77060760960855e00051406351e7905e00090075e883f7781375e706513b6ba69a7fc3436c447233e1a91a740b5e00005145025e005d78b69a3164440c851f5202cd05a04f0552cc0b072b60d81073e2bb5e000051474d44952c52d14e0cf0d20d41a133e33213b065457759,
0x51455643a3f11b24ca67316267216200051444931d08152c01055672b52d2546ab2ce41241200051461553a13553d5695e00ad54053f06351e1a14d544952c52d14e0d20d433e33d13b06525d1a10004d57cc4d50007f174b60d5ab7167b91a10867490c80c66b406574775a25480501027f1a10003325046fd0592312ac6b40005ab31d0815ab00006806a5ab60d0005146464bc0c613b4915e00005140a90bb4bc49113b56900051406708574255d5448456151355c70b25695375e626c,
0x1351a100051452365f6f960c29265e60b51f65b6086f86076f72cd7c10a31a113527076c1b200039b3a40d61a10005143b100400500653a5a450253b5a555e1a150954f5220637971620a90b20bb5293112770c30c131332b08608107f24f52c57c01052d25457e54659858054759958259a58358559b58659c59d4d659e1620005141626463780c65293112770c331308644952c52d14e6726734c270a16200084d0ad5a64125a70680865355a827f27e36b0b01620817453095390a24ca162,
0x10e1b20002cf3c40571d54661b200082a0b90b407131a1a100051455d5235c55de53e66b29253d66a51f53a6685c45dd5c35dc4250e96646e76e86e979a16215765448907a6c80904ad6c72ff10c6c50ca3c71620000b60b70e774f1620005600a20a106806a06931a0e90005554f739b0d484e7510810e70005140e751c0840e97f11620ac0c40c57f606708574255d6151a12ff4620705cf5b35605d056755530548879a24f1350801470840005140b20bb1b24ac3a37556d156043e6d21a1,
0x14b0e70005147087647d852c52d0e71b20ca0bf50031b0c91d50750903b10520440512b92b72cc03f0362d62a30590e70002b82b60c40c90540502d13b100051444e4895156545166553c86571d50005142cf1b21d53070c150044e0355154665161b20000750902b82b63200540597e81d50000522b303f04921b42503800d4fc1b20000e72ce0c91b239c07548c1b32cf0521c42b33a51bf0ed0eb3470e70000ca0bf6715001e91b350e1b30005144896546553c87561b20ca72c3c74ca380,
0x55b5de53e52360c53d29260b53a51f5dd6085dc6074253b10005143b10e706a06050a6df66b4ad65f10966a65e66865b6de4ec6db0e700007180b0720c00cb3223b10005140e78046521d50611d20075e81375e741852b24d71d52c13b01b52d2542b50753582b61bf0e70006641b26531d500051478f6ba52b1386720d23503476736d481f6d307538025e3811891d20004ad4621d21b200051416206105e06679b84650a0e70090075e813724e5e733713a24054116b54250d702075489771,
0x534183522bb1c053f0005144d576413a3373340d40fd3393a50667b679171a1461b750153f0000e73b106006184641206807107b07279b7297030c03270a63280c182b6714ca3c612f12a50f3c765738473c1214ec1a82cd7c10e70005143f105e0664124d513a3373390d441200051425c23e0024d50005140090075e813783f24e5e733713a24000200354100d2705420a870227107501f2544120005141d20075e81375e741852b71d24d13b01b52c25452d0752b52b63581bf3f1000514,
0x4c90005148464c955e50a4896546557563c410d10f3854c90000ca0bf32256900051453706c6460c92684dc0071370232f44182580d000c39c24a14a55e00051478f79152b1380d20cf35039c0d714a1033444dc0005147037290c053f06c78b4c978f79152b1387f751f0d235034e5015201b71ba2af4c90005140840071378092f452b65b71d65c13b4c93c450f7341304dc4c900051479b56055d53f0090075e81375e733713a0d30d777151501f5162712762d16b80130237d02572ae066,
0x65e60766465b2980a16f86f736160b07106c49c2f40d260d0004624ad1e560b0008461a172760b53755e6523f11d505e1d500006b55e06855e00060b0714c980478b69a60b0003f14c907509008e31f0b831a31e0bf60b0005144896541570665e013a4d57710095152405165414665424c90005140e74c95ab0600618463f141205e06650a5e013a4d500900777d24024e07516b48977150d14b0e70003373390d45e00007624ac4624ad1dd5ab0000710730725694c90604ae4637624ac1df,
0x3c73c81b73b36ea0005145e85e77027150360332b56c40005145e013a4d50095e82405e75417025426ba0003b15ab6b40005140600775de53e5f42fe53d5f353a5f15dd5dc4260b43b15ab1d500051474f0610735de53e5f453d5f353a5f15dd5dc4260b43b15ab1b20005140e76621b274f0610730b44624ad5cf6d35d06d44484981360e70005141d506007807755d15762d65460d56079a66448970862c07162b2fe1b22a20b42a30515001b20005146e906a6fc6096e87556616fb6086e7,
0x6d7552fd4b16091f06082996077160005604896ea0005141d58466ea7155de5f45dd5f35dc5f14260b40bf2fe2ff08a1d500005c6ff07c07d6ba06607e3ef0c90b83277150005146ff00913777d7c533707513a77101f26425f06652b6ff0005146b405c6ea6ff00913777d7c533707513a77101f26425f06652b6ea0005147644d513a3375e006625d7bc1383da07508a3533590fd6ff00051407c07d6ba06607e3ef0c93086d76c47644d555625d3da13a52b1380193532706540a865571a,
0x55d1571bc6541376ea5440717150006ff07c07d6ba06655107e6461d50a20ba3271d500051448a06606513755643a55100051473c1377644d55023da25d45713a1380190a83532711b70205011d50005140e71451b21d507207171606005c71584679b6ff07c07d6ba0666460c930877f73c0a66721376737644d57b63da80825d13a6526531380193532706540fd0a86553aa71a2315511be2cb0e70003373364180d70f13a40a83a578c0ff50f73c00051455d1574ae4633006540ca6ea069,
0x1815201a90c14c351f40b24a1ea18638a1a90005145027bb44478f8467e931609f51f52b13880f0845206720d234e0c16731b74bf5014787e20130502bf2b075d0364bf00051470372962660d70462513762450244478f7cf7f75017160005142f451065b73465c3c460d0005141d51576e96626546e86e766472707860d5f40005143b14ac7556d14446d21374941d50005141451b21d506906d3d505c7556e85de5f48566e75f35dd6645f15dc6634261b200071579b0601d58461d5000514,
0x48a72741255107113751033753f13a0e700077141218107273e70372953f70453f00041207207b7037343c63c475611b36d73e0005145027087644d541213a0720713373345e07036541b70fd0663a565550125d25865b0ea14613865c3b22713c40a618e3c755100051455148a5e013713a4d548a0005376281a91a90005f47155f40005140610735444ad1376d34996d473c0005145f406005e84678b3f169a0720710683157164bf0071375e85cb51049441852b5e70f125625447239f00c,
0x7f60c55510600668465e06ba13a0754d577100901f27410700051455d16256075539b79a2480d413a33755100053f10755d1d51bc5600b60d439b10700006006684648a6ba1076ff07c1070005146460c61b21373374a60d753f0007644571b20005141073780b60a106679f5e04d513a1070005147f156041210755c0720710665e013a0d74d577100900713701f25724051018600300e73418138a7da0a52743c60c61131254ee1070002702710a81a90005140e773c1b21a95f479b060846,
0x3285690c30c182b6996714ca3c61fb12f2cd2cf6570421620005145511570720786544624ad5cf6d35d06d41070af2fe07550f4631e41070005144b03000715bd60b2d05b95ba5bc55100051474f0610730ad0af4ad4626d35cf6d45d01070784b030060b5bd2d05b95ba5bc16200051449a44a1381070000e710774f0610730b76b40e700010716255106005c05e6463f173306810700051453e6e91d553d6e80b653a6e764666406c0a154479f5510007f605e1623a316200051479b1070c4,
0x81c3096590774d513a3346546556561070007151070ae10700051453762816273c3165e65de53e4bf5e553d5e453a5dd5dc4cb4ad5446d31376d449916200051407106c06846375579100920f7cf0560462af4cb00051484506c0687556931372f465b65e65c6614ac6624bf00051406005c05e84674778b3f169a0720710683153160b14bf7330c860d1370d279178f01913845535076d81f3b43160005147164bf13749457a39f6b74bf0000ac0ae16210706005c05e78b3f169a0720714cb,
0x25415422a31af07207126377102218600e1813c70b00a728038a0004764991af1af0005140ad0ac81c3160090075e81375e733751013a0d777151501f1815164bf0666ba24026408a5415422a038a0724764991af31600025718638a3851ea1281295003ca3c97930b038a00051452b73973025f7b152c01b52d71d2cf2ce08a05270221b2314bf0005144d576413a3373345e00d20d40fd0667b61b27bb25d0c60c88051383b423d35981f08a35031600051455d1075600ad0ac65a79a74f,
0x38a0003223c75690c071a3c81b73b338a00051448a1af4d576470850213a3375e06720d20667b667325d1b238a6521380a80720713531b70fd5013594bf08a72772935081f3b20b055a32805a05b0c32d41af00025e80801865323121821b0314bf0001d231c6ff0af07c31d38a0005140091375e85103375e713a0d738a06641852b4a60a84bf4761af31c2a30a255a0331af00007207125901f18125f4bf08a7023362312c32c41bf4bf00072773460d3c43c607b11b75636d4bf000514240,
0x5007c10c084167165711f0e70005692577290ae00e0c03282d10b17d082b6712cd7c165711f38a00051441852b38a07207132877151501f51625f2d04bf3223520c01c06b81c000051408a13a6ba70233606603303652b7af4151c34bf00051472b3f10ac6ff07c6ba70207e7715155162d00330362b538a0005147644d513a3375e06720667b667325d13838a1d26ff07c07e8083346546553c710c10e3801d20005140720713283340b16540fd6553593c738a08a25e80810c10e3c538b18c
]
private def chunks_g0_10 : List Nat := [
0x6547216550de0da4b43927271620000720713285693220b15390c012682b1af00051424e52c16252d0752b52b636e1f61fa4da2a319b16200010717b4e213d0d80db39239672714b43916200051477124051554158c51654258d46658e10700051461f64a67c61564d64e6500e716210706006161e84661c6193161af0ae1d20090071375e83375e713a0d30d71c00662406ba0020035410755427714c92a351501f51625f08a72738a07224d52c01300e52d27a2797af2b50a80b10510492cf,
0x2a32c26bc6156c119b0360326be5096c04da2b02d26bf07c1f64b74da0004cb6710c00c927d4cb00018c1fa2816990c94cb0001d206644c1072a34bf4ff44b1e604e0c93c52d31fa1d200051452c17b52d3803c52b52ce1f64bf0005146c15426c05416bf4b443943b6555150c96545167f944c00051436e31618c54223f54138a00051452207d07c36e1d23167715155167ba0360332b51d20002a373a31600051400c18c26644c01d1d20000af0b13261c00005141af16206652207e082543,
0x6736724da00224f17b4e214d13d33755100023d4da62962a33733615d4da00037112c3c772c1320c00c938e28450418a1f54115440005143fb23d18c62437062512c62672c4de4da00051455623d80825d67367277e15d15a3561d20005145e80090075915a95e75925aa5935ac5965ad5975ae4ce36f6bc5906be58f1621d20758383165425414cb38a06607e5221620002406600665224cb0005141c01d20725354da3284cb7711075150665165227ba07c36e3161fa0332ce1d20005147f1,
0x4d60d00051469376470860d4da38e00254124f5420722a32a23281fa3c56711e60c07df4da00051400c06625e52218c0823c512612539169300051436c65512c65437139606671c25d7bb0c00c927d28653514c15b3495510005140710758381d209057a0665f455167300a67224f41152c60d52d37112c3c772c1320c938e4771f538e0004da17b4e214d13d33760d00051436f8083165415425f400051462b63e62c63f62e64063064163164236f8084ce00224f17b13d4e257a000514544,
0x3982bf1b961f00051424f7d800a00244c3d37bf60d00051406652208207c1af5436547267216558064b47275510005144da84661f61e36f5f461c60d6194bf4ff24f0023fb0300330342d221b4140517eb2ae07c4da00051484661f61e67361c6726195514da60d6b74ff24f0023fb0300330342d221b4140517eb2ae07c4da00051452c17b52d4e23c52ce2b514d1fa3563372a319b6b70000725351af32860d07c2a32c22ae03260d00060d3c56711e60c07df60d0000b10ab18c1fa2ce235,
0x6544683960c971c4da0003225695390c012682b4da0000840667b67bb52264680807e0820c907c30876e6bf5292706c00a86c17cf6b879438e0005140ac0ae1624d576470838e1c04da62b63e62c63f62e6406306416316424ce36f6bc59062a6be58f62970269355116200051461f5351af44c54158c54258d58e4b44666550546544683960c971c7020005146b762444c6256264394b45156551825166544b67f90c944c0003d37bf6b700051460d52c17b52d4e23c53802ce0db1fa1f6396,
0x52000a51f44c2716b713f3933950d855100003003103222444c00051457a08484632054f62b08a16262c31b7d862e0c052c01d17b63027652d4e26314772cf14d4ce05905404f35613d40a2ba02019b21721003f2170007ea38e44c53517b57a61f4e214d0d80db34239207c1a138e00007107557a4da00051460d62b63e07262c63f4da32862e6400c163064142632263164205044c4ce54158c59054258d58f58e4662d60540c946844c0005144da44c5416c35426c26c06bf4b4466655054,
0x4ce8590c42175355510b757a60d61f00258c25458d51558e51630c2a00c17ef1ea5002170003d373161f00051462454254162562630c5550c144c5002cd04f60d00051457a62454254180862507c62626855543b01a44c4fe57a0005146b758c58d58e30c4680590542d42d62a004f03b7bd42b0c157a0005147408375397376d31261256d43ca3951290fa3ec55100051438e7f60c40c506621707253532f5518375396d35fb6d45fa3955f95f85f72cf2ce1c438e0005140b70c13d7324272,
0xfc4da00036f36c37112c38e0005145e762b63e5e862c63f7084d576462e6404da6306416316424ce36f6bc59062a6be58f62938e0cb0ca57a69378970221760d52c53501d17b52d2764e23c62cf13d0553fa1ef18521700051460d6b700258c24f58d55158e3074660c103c42660d0005147f162454223154121b6255dc6e56265dd6e42685df6e21905e26e03cd5e36de6db70200060d50060d00006652257b08277f3080a66930007d82175510c13073260a660d00004f0502d457a000514,
0x5fb82b5fa0c15f95f85f72cf42b0357300005147647152310c00c927200a23444c27c0362cc0a27160005147154e21264e73cb3c865512d6544ce3961037150005140f639739a6540fd6554ce72c7150000a80a52737040000667b652264671a0820c90bf3082730a860d00051452c53501d52d2b54bf0667b652257b64671a3fb0820c90ca0360323272cc0b84bf00051438e17b4e214d4da62a13d6293fb62419b03603262535635362667214b2686734390cb4bf0b72cc4bf000339337334,
0x68b0005143d752004804951f2a427107c00f44571600051468a6bf6be6bc4da7150a632627c0c153982b12668b00051450a4b480b6556543976894e21261133cd68a0006160f60db3446890005143fb6246256874ff7d824f03003422001923d23507c2ae05104121b68700051468707250a4393074b45156555166546880cb0ca3972687301614e23550db6870007f12d061519c39668800051470462662962a4da7160cb0a63267304e25396870c168868968a68b2cf42b035687000514126,
0x35c1aa7310002cd22001903552923521b2ae04173000051468b32f0c10a16713d718c44c28100a68b00051427200a27c44c0a23d768b00026755526844c01a2206870005140c00cb27200a24f41107232460d44c2310362203d751f5260b72922d252403f2ae42605160d0003fb2a37160b75397bd1e64262ce05160d00051460d38e6870025416c324f4115426c20726c068b0ca0bf70450a4b468a6550c96544b63961c71c700051468b0c00cb0c927c3227160a250a4b44b66551c7654396,
0x8a0c10b431973700025425740d0170404257330005145f10525f32275f502025473100051468b5f10525f32355f502025468b00022f21b71868b0005145426c12315416c06876bf6be6bc4da55468b68700051424f44b00a71a00051468b0a671a27227c00a68b00051471a0a173144c23424f2cd22003552921b2ae03f7bd2350c115d01832c7c808a5f433667367271a00051473000a03203003128227d5042c22eb21b0460370417bd1dc1a52ba22f2350c155878a15d32c55915f08a5b8,
0x46850a0c10b70487801f527268b7312a20410524261c700007c08a40379901a13f2767310007405393cd12671600051425451556b59f51656c5a056e5a15705a25715a34d93840de67934f67868b0005145024d50841c76bf60d6be6bc4da5f50a60a23d732f7160497da0c12ce2d304e5f500027c28000f0a15f668b0495f325402023522704d5f50005145f57375f304d03b5f121b5f300051471a4d53d72cd50a0a668b04d7317337371c38370c132c08a5f473867367268b0002a22ce07c,
0x4b45b96555ba65428439613e4bf00051462454254162562650a2680232845158385164b46886556541c70005147644d57081c70710758385f41d26730660906724bf0c50ca0bf70428450a5f524f71a25000a0c954472c18c12c37012c00051452c00e52d3fb2b519b35634914d5f500051432031e0b84bf52c52d2cf2b52b603f04905242521b00d2313fb4bf0005144ff24f0023fb2310307304bf0005144bf1c70c57f60c406638e71a60d0726872a33fb0026c34116c26c05f57164b630c,
0x5f50c40c954408a07c71a0a13193d70c10a655131e54400060d2d42d105405f05c05768b2a212612b19007c4e23c62106161f01dc4e30e11bb4ed39a3460fb71a0003cb3c81f068b0005145cf1e65d24e25d45d85d75d800002302227668700004e05342b60d00004a0467e85f500024e0725517290c13283260a654400006652264635707c0c90da0de76e6933923570005140c50ca0bf59027258f0c91c72a373a0754bf70400c7711075150665165222d107c0535001c70005144fc466,
0x10700c16170235605319b2bf1610005142a373a4fc71a4660f60eb0025b93425ba07c2545440005146bf6c06c12a36c273a6c335754424000c35700064628227d54f51006612c44b01f0727225517712570b40c138a08a07c3195510000c00c979f7300004e239513f1261132743cd0c971a0005144fc3573fc24054452c53517b52d2b54e20480d814d34207c6e63d75290cb27142568701f7093fa2220565440005145445e864644b28227d5e705e5d807201f0225f62cf2573fa5f3057544,
0x214cb69300051451f5295204725440005107891614e73cb18712d2763c80c60b63ac27114a3570001881262763c618716100051416221712c0090075915a97305925aa5935ac5965ad5975ae36f4ce6bc59062a6be58f6291c778968716152c53552d2b52cf5445510753574fc71a13d12c00019b19e35639539a0f65510002b636e31619e1fb4e65440005145510c416107583836e31645f5426c15416c04cb6bf1902681610005143574b46556543975445425412684395155162d17f9693,
0x70273a2552cf77150107c00c05705868b52273712612b1901ff06642b4e221d4da7231dc1b44ed5f60001613cb3c812d1610006462722740660a101f44b5045440725d825545c7370a60412ea4250485f300051459058f58e58d58c3576462722740665f60a101f44b3fc2403fa07278000c2550575f33570005146933570096727024cb6733fa73a6894764c21e63570000725d82552cf07c68b1261904e227668915839a68900001f1522763971597020005140090c60b654427027100300c,
0x5f60005141be52c68952d4d54562cf05c0555f34782d15100c11f482b1be0004490721be06c0685221be00076470868a1be23121b03c03e7ea2d12c10a660d7bd3290c11be0005145f61be59051058f58e58d58c3d36b71f47343cb1be00051452c53517b52d4c26516890005144491be3377150a627e32700207b3d36b75227c95f60005f32cf2d45d81be2a03971b71be0001bd05539a2d11be5f30005145e86870095e72a34676b35f33576931614ce5f64764c21e63570005141610725d8,
0x47d5df0c15e27405e34c75510003d305904e21670a00051424e08277f0b86d752927170a23103040e42500c02103c03b4106d70003d37cf41f05942003f02021570a0006d73d77ea04803220f6d70005141be5f644968a70870a51071a5cf5f75d25f85d45f95d75fa7dd1be0002cf6511f31263cb71a0002a02a50547150005146726734b570a5cf5f75d25f85d45f95d75fa7dd70a00042b2cf0a11bd39a3953930eb70a00005e06852268a00051452c53568952d4d505e14e6726734c270a,
0x51457a5e762b63e5e862c63f1be0710752174ff25044924f12c00a00205c05e52207e24e00801e70a25323103306f2be1be00051452c52d2cf71a0552175f612c57b05e2170002d15f305951012c05c05e2b452207e2170005141be21762e64062805c05e53768a63064178b64673b5227f663164255152c52d2cf05505a2bb2d15012d08520590130a60b827126801d01c2371ff3cb3c81851be0005144ff6d700870a6242310300336252be6268522680b80162cd4250555515dc03b4785dd,
0x41f2680bf03f01d0142ce2131a10c12712690206d700051462423103562541447562600c01b2695010c10572ce5f600051407107583821752c6b352d12c2cf2b52b605c05e53770005203f0495226467f64755f37e81a17277fd82b6ad01d01401c1ff0362212170004255295f30005144ff21712c50231c81c0096870b95445512712a373a1e61873c62170005145422310300335412224cb00c55100051405c05e53778b52207e24e25200754601e4493ee54725323103306f2be217000,
0x4e226861672e0a680637800001f01b0132712580b80768524810005140845cf0615d024e5f60c43780c654427127048101f00c04b04d41037800077f0b852927101f5010390425f35f600051450278b7f65f65cf5d03ee23103041400c41304e03b2d47e75f30571a12d33ee0005144ff2b52cf5f66d74753215f10520b85f221352927144e0205f60005146d776e52927173100c17b4143c64e205850118514b50f6d700041370a7e81ff5013cb3c81857310005145b90575ba2ce4530c170a,
0x30f52942a27803000300c2113570005142c12bb0675f15f224324400b2170000920933141be0005140840610608461be21737812c5026b30090076873575422315413ee0301616932722742670a101f5445511610005141614b551070255151f5442925260a252431c2ae5d81610005142cf47603703507222f50600c23b24001f06627452269307b30877f0a63ee00051453762868a05c05e78b6465223ee0075916873785924ff2cf4764815937f625559644e50168b85259770a1260b801d,
0x24324400b5ca0005147f15c35c45c65c95ca5cc4e15cd5c90005142542590085f600001301b2704810000350372bb3ee0005143123140c40c60b630f52927807b00300b00c6ab24323954605e5473112b30c103f2ce37800051403a5cf03903b62f5d021708d83831244231435762b57a62c2bd62e0592d10c60b630f52927807f07a00b24325201e3570005143572d02d10433782b007a31e0b852921f00824324d00a35700006708679031e0b80a62cd6ad2310352be3780005140c40c60b6,
0x5cd0005145b968b5bc1265be3c65c11f05c24e37020005146d70b831e5350837907cd5ca54601e54722704103f2142bc0386d700051430f07a52931e5c93d70a66d75ca05e50a4b34386ac6696686d700051400800154621f2695477bd0c14756d70005145cc05e0670fe5f65155163ee2d16b82a00530402bb5cd00051437808d5cc05e0670fe5f651556b59f51656c5a03ee56e5a12a05705a25715a336c4cd1dc50b1a53553530de3780005145ca54654773b0402be2bd2bb0565cc000514,
0x3753871131fc3c673700057a7312a92d405405a2bb73300083808d3124707020c40c60b630f52907a5c931e3d742a2de0a67312312d67020007022d17317377390b873344f70200051431230f53a83852907a53b5c921f42a24d4701ff0530c40114e768b2a922c2571c81c21c600b35d2560677390005140015465472a946d04a7333d746c52907a21f31e1ff0a682b2690c17370000b80a10b431e71673300057a0592a97310004fd3572cf3785cd83808d7023124422d16d757a05a0592bd,
0x5295cd0002a92bb04a04c3d746c4ff07b80b3270a674700051474582a0055157165164ff24d04c5462bb5477160007290a174500056e5a15705a25715a373924d73c0b60b73107160a173c00051473c73e2275cf5f75d25f85d45f95d75fa7dd73c0000440522cd73e0002a92bb2ba03604846c52907b7c006821f36d1ff73c0005147f154659854759946d59a59b59c59d4d859e7390005142592547f10840670015465980645475992a946d2aa59a23105659b2142bb59c59d04d1fe59e2cf,
0x7394cd24e59000b01758f58e58d58c21404d22023404873c0007167373cb3c882b73c7022a946d04a7800c146c68b52950127b1857160002d42d168b73c00012612b4e237f6161224e17370005147165b95ba7375f170273e5f24712d344e0860c14537160002a946d78005868b2aa1260675394530c17370005012d17022a904a46c52907b21f1ff3c836b16f71600004505346c21f5297020005145cd00500653a53b70273373751556b59f01001251656c5a073c2d171674704505346c21f,
0x2135d81fa22604846c08107b7c037036d1f974b00051440a3fa00174900051473c5b92a95ba0560462aa46c06752923b22000373c0007024712d407b03546c29e04673c00051473c5b96016395ba60263a60363b60563c60663d7392550114ff24e04b04200b46c2205297390005147497022d45f173e0355f22d346529e74b73c73c0005142553fa01100f4482800c10a627b3d751f52074b0005142a92bb78003746573c40a3fa00174900051456b59f01056c5a04ff56e5a15705a25715a3,
0x412332a07cd06774b0005145f16326435f263364443f6356456376476386487393fa25500e74b0007184ff21703b21700051456b59f56c5a056e5a15705a25715a34d87390005145357182bb2175f10535d87bd1ea1dc5f22d42d142c4bb50b2435ca3ee0c40c11a50677c04aa49643e1481a50005144fd00500671673953573c74b7024712d407b0863ee46c2a029e0485d82267160005140842a92bb5cd78003774946556b59f01256c5a056e5a15705a25715a34cd59058f58e58d58c214,
0x4ba1766050005145f16326435f26336446356456376476386484d874d0005144ff2176036056067585f16325f263325574d43f63517b6374e263814c34f21700051474b74d00123b23906700b2be2340407580005ca25506700e23b74d00051400c00817b40e2554e206714c14d35574b00073768b2170005141a521752c52d2cf3ee74b7375014663cb3c801301b1a91851a500051474b0fe2bb74904056b59f48101356c5a00c627156e5a16e30205705a25715a34cd59058f58e58d58c213,
0x6160ed3485c10005145b96016d05bc6026cf5be6036cc5c16c95c26c74e36c55be0005142171a56676050b60b86065b95ba44e00800154623b54706746d0392cf2e80580402be1a50005145014785f15f243f00501027c6060000b40a17404b360500057a73303e03c2bb21700051471661961a0fe1a55b960163903d0395ba60263a2ce2cf05821753571842c60568b1264e23c66161f039350f1bb1a50005140c460363b31044060563c0c100b60663d74d2bd2be0460672205294731dc36a,
0x5141a550027e27f0080b001501e3d744d5c983744424c15005f06406724253a14253b33e33d2a92aa1c15c100051452c53552d4751a500051416105f0640621be83f5cd05d1a560483808d5be3123145c10c40b60c630f5295c92782cd42a00300b00c57a05a2402392772bd06753a31153b0c174036a7821610005142d15c16050b85c25f15f243f2830055c100051446d5000b86190012ed61a03f0402394422bd00b01e0592352132315c200030f08107b73745f3c84e737011e4e10f2,
0x6035c11a500a27f24501e6050005147f15985c259966869f62159a76362059b6a261e59c59d6a559e6a637437561c6192a92aa1f860300051457a73e2d32ce0455cf3d742a5d00b027f27e01960200051460161961a61c0fe61e5c16206215c222b03f0402ce2d25cf0b05d027e6010005142a97805cd3ff0012393f900b0384010833200c628d2780156010005140055875c158858958a58b5c222b0483d70b027e5350113202570c600b28c5cd0005147f159859959a59b59c59d4d259e5c2,
0x82b7f965765465563b00051400500653a74c53b82b7402a91266393c563a00012945f3741f963900027e42c0b004c2d06060000ac0ad7405cd0b63205390831251263753ca1295cd0005146025cd0936060016390056a65c16a55c26a269f6a05cd00060505e36a36b23923a18b6390005146065ca24305e08300b36a36b32012618b0c63c63c529424718d60600051430400553a22b53b2a97800483d70b027e32e01105d22c36a6cd03760600051460105e60553a53b2a95cd5cd0005145ca,
0x5140084312881ff00a0fe3cb3c824505e13017f3756cf0005146db6231137976dc6224e255762061655461e39378961c0dd61933e3ff05e06700800143c7196670005146676db7406dc0b10b455750055400800168c63c26968d0fe68f68e63c0005146675005ca2430b405e08300a82b36a32018b54866700051400800163c00a0fe24505d05e01e6031a563d3d00af0b16e632e32c08666700027f63b0ae63d00051474c63b00182b0b00ae1ff28943027e21101601c03603222163c000514,
0x3c873763a0006064780a10b482b63b7401260b03c63c553963912f2b44b404c05d8102bb6390005145f157a0450535f260600501201063d0af0b427c6060005145ca24305e06700b0172a022023160600051483808d5cd2d163a5f157a04505363c5f26065ca24308300a3200b854828301a0b421f82b1905cd00051400500674c21f63b0b00ae2896060146060003d70ae2e56020b163c00063a63c6cf82b12673753963a0005140af0b16676cf3ff24300a74c22b28904001d7ba27e6cf000,
0x66700051400b0170ad0a927863d63a0c62a947a6195c261c62161e62066700004a05942a63d0005145ca2433ff7bd05e06700b00a2a023122d03f0400322ce2cc5cf0b05d027e63c00001201027f63a0005142d150163963c63d63a0af0b100500653a28b53b0ae2a93d704a63900057a04505363c63c00047863d0af0b16676cf63a5ca2430ae0670173d73285c909231963a00051400800160305e06736a24047d1821ff3c86cf00082b12673753963d0005145ca24305e00a36a27e182535
]
private def chunks_g0_11 : List Nat := [
0x56e5a10b65705a25715a374d31b53553942c5fb5f75fa5f85f95c10005145c10b663c5ca2433ff05e06700b00a7be2a023122d04003f2d22ce0b05cf27e5d05c10005145985996051a531b27f8375391501267393ca12963c0007f159a59b59c59d73959e60500051463c0080015986675992d460505e0672400fe00b0172780c65c159a59b59c59d73959e5c10005c11a509227e3240b05c10006056030921a52bb2173ee42c21403a04d2aa60500066723905e6056030921a52bb21704c42c,
0x51400800171666700003903d2ce63900005804b2cf5cd0005145cd6390ac0ad7405c166740a0080017166036cf1a50c647b23121104d1fe2ce42c71a3d91fa5c100005e06723b7160001a531b27f83753915012650e3ca1296cf00051460263c5f16326430b65cf5f75f26336445d05f866731b5395f95fb5fa66700051427f0a16356456376476386484d266869f7636a26a56a65ca24305e06700a30c27e0b06716991fa18c4106670002cf2ce05263c00051463a56b59f5c156c5a057a602,
0xae0ac67181d82b1263c64e212f4e31ad1b92ce74d0005147376a05f163264363c57a5f26336445cf5f70425d05f827f71a24e44800b00a63564522027e63764701a0b063864867181d4d21420e521d74d04c1ee2d274d0005146025095b95cd2a95ba2aa0467806cf3d70576670b02ce3ff5cf0055d027e7370005395f95fb5fa71a0005142aa2a966752605e0540463ff5000050066a60a17166a550a0036a284c2206a051f00d13c69f29227f27e5240b04d16711776a00005be6046cf000,
0xb83d75295c966e00032a77f0c666e0005145f650108400a0ac7590075e840a5e763c6b35f75f871a72b24e44867181d66e06681e0262810b63d75295c902600051450257a40a00870841045668a72b6716991fa75900007181c72b0ac63b74d0000af0b10ad32932c1c01a10ae60483809008f78c3c75be3c83b33b300051408406483f5c15b95cd5ba6cf74d0ad7587592cd2cf2d40435c100068b1263c64e21f06164e33931bb7590005140b482a44e05d00874c0050fe75800063974074d,
0x21a2cf21c01e5cf27f5d00f90005140075e85e76b328228102225507272b67181d18d15e4e674d0005140f981c5b95cd5026b35ba00724e5f671a68a0025f82405f700c63c21b0f900051405405557a21a2cf2d400804e4190f900051474d02675975a50257a75b2ba07272b44963b67181d52c68912952d4d57392ce06f0f90fa1bf3590260002bb05b05a2d475b00051401f0090075e85e76b328266e24e83753971a6d35f86d45f73952ce2cf1c475a0000ae0ac63b75900006652266e0b0,
0xb13290260005141af81c5e80f95e76b33b331d31c72b07c08a63b52244d06601f0223207710b80c600c54427a0f900051483753971a6d35f86d45f73952ce2cf1c43b30005024d568927f44918c5393ca1261af0005145b95cd5ba77100c21b63263c57a6335f70425026b36355f821800927d71a54431c0b80f90005145c106005f0613b38460265b96395ba6cf5f600a0f90ae0ac16267181d82b1af05e1291265223c637e74e12f1213c74e17287270260005140f966e74d50257a054055,
0xfe0050fe0005141af0673297cd5b95cd28b5ba00a0020056cf75823927781051f5295cc5202a73290007cd32928b50132182a3773290005147cd27751500a00200551f52951626c2432395200a55468107f55472bb3770005147cd83808d28843131e00a0020055355d807a0862692432392cf42c06b05a04f2be2bd2311fe0592120167dc7d10483fe1dc37237537711d32900032c32608d1af0000840610603290f90005141615e102606305c6360620841450605df8461625dd5dc0f90af,
0x6895e84d51d90005144494ff0095e85e75442710225512a33161e61873c61620000af0b10ad1d90ae0c00c906532908406173516205c06500005f06406231b32132483808306b7cd0fe74c32900051406005d0650840fe06231b53527c00854674c5475158384785160650005140f954f05f06406279783f32905d0fe27e28b52c5350060087cd17b52d0674e22cf14d37760483808d5be2834300b53195295c942a04f6513ff2b43d61d91f536a1d90004a20ea14b7585013ad1bb377000514,
0x52072a3d72730a60c63db3fc0004442780c65c93db3d70a63fc00050254469379f79372a60e0a65c93d73ad0000552cf2cd0423770005015cd1e650205503c0542cf2e20420ba2df1e60005140095e85e73291e607237779327c47e2720020ba5443ad1a902241c22f2220660310463fc1e600051400a00204003620f2180463ad0005140840070a60a20613285440c127128402237700051446743954254132900047631c0390420af0b94725f31e600072207531c1620b91620005146b35e7,
0x51405c14512c1d91624bc5158385163ad50254401f2713ad0005145e75e84497640721e63ad3ad0005140b40ba0b927227c00a4bc0005143ad3fc2714440205c907c3d723d0a65414665423ad00051451f5203d70a64b54b45781743fc0005147f10840e746347c79327c05c54f0027976b712c0320364492cd2c13b304f1c042642b03b3ad0005144bc0b70663fc79327c27300a0c627d1e600051416277100c1e60b73ad5e75e84bc0663fc79327c27300a0c627d1620005143fc51f529,
0x6fe00154179024d54206708371555100051452051f43e5c94bc00051483808d30f44206807f01e4ff25203b00b00a21123023103f41a3fc0000c00c93103ad0000840618463ad1e61620c912c64605e1620000b71a11e60005144bc5e73775e85397647081d91e61624498380725515293fc72a7351620004445c95f32cd03e04f2bb55100051454f05e68a7975224490265295c952c6892cd52d45604f4750c35390005145026b354400727101f16205e68a5224ff4485c95f303b0c32e54bc,
0x482123d77dc0c31be2d62bb0a608d31e44d00065108d30f66e06827f24d44d01e44d0006517331be65100030f47052904f27746d0c166e00051465150954654746d2a973b0c304827746c52965100051424d25425606b06851500b02146c30e5162825207d00c651f2d12770c37294ea7367e139565100052942a5c957800051455137703e04f5351a50c357800800126c28b0a65510005ca06757883808d22c31e00e0a643857800040a2bb48109231231e0c60a630757800051427e0a6438,
0x44d4fd46c0056fe01001125554654773b2a90483fc00051442c0305cf5f76895d25f824d5d45f95d75fa7dd6fe00051400154621454704d2aa6890005145cc53b53a44d0005147cd3775e75fc5375ea5fd5ec5fe5ee5ff5ef60044d4fd4bc5ca03e3d72cd04f6513fc2bb0921be06b81030f3120a66ab6bb0c30c63113fc0005141a552c53552d2b32b403f0592ce0c127726c7dc0136262126256246510005147cd00553a53753b44d52c53501001152d2cf04f05a71746d2a92aa2b3059231,
0x2773d731e2a946d6000a60590c33cf50a4652d31fb19e4e672800051453b03e53a4bc3d72cd55104f2bb83808d30f44207a31e0a643800100f7175510006fe0921be55171a0a627e31e53555100051443850a00179013443f54d5090c30674b871a00051457830f08d0926fe61944d61a06743e5f60172432390016fe0005144fd46c0066fe42c03004229e0482ba40f23373e01204d2132340036fe0005140fe01001125925506754654773b2a90486fe00051405e6287cd3fc57830f06f08d,
0x592d372a6d46d33c63c51fb66e0003953941c472a0005147337285f104f5f22df2cf5205cf5f751f5d05d25f82770c34485d45f95d75fa7dd72800051446d2bb0c305a2772df51f5207280000921be30f47052904f27746d0c36fe0005143fc0fe6fe3775514fd00672874d54654772a46d0921be0c330f27752955100051425401063a24d66e09272a04f2cf5cf5f75d25f85d45f95d75fa7dd74d0002a92ba2bb04805a2cd72a00051454f5fc08d7975fd30f47066e5fe5295c907a04f5ff,
0x51452c1a500d52d4380a62ea28b03f0c12ce6fe0005140087cd43f2430670176fe40a5cd6390c12e54c01dc17b74b50b4e20e11dc0005145f15f25ca43f2430676fe52c52d63c0c12e54c01dc4ba36a17672800036c3714c011e4c000042c71803b2b06fe0005144fd00666e57830f46c08d09252051f2776fe73e03129e4650460482334320a644501122604d2340032133fa01266e00046d2a90c30c104604a2d463a3ee7496fe0005146fe37772808d30f47066e52904f27746d2a90c3,
0x1dc00051455105d0fe66e61961a4bc2cd3d71dc5e737705a04f5ea7287335ec83808d5ee44231230f6ac5ef52907a0a66fe27e43052c03f52d2ce2b40c163d27700801d22c00f21262462562662962a7131a23b03bb14d1a200051450a4b34386db6ac6dc6ac00051443f1a500127e4380a67330002bb0921be09330f3124425290816fe5014780200c32777cd06747d30703b0410a627e53501d2b441b63d7280005148190c600b2786fe00042a57830f08d0927281dc6fe42c7180392bb1dc,
0x5510005147905ca7cd76b54626c5470be0bd43744131131357800b0c109303e03c26b2bb01e08d2451dc0001a21dc05e5377cd5514bc5ca3d70bc0a326c2680bd0163112710c101e26b1a20005147cd53a53b2172770be0bd43746f5c95782cd3d77310380a32d655100051451f52952046c2170005141dc00653a53b2175295c92772cd3d70bd0a32de4650381dc00051446c52051f2770bd43727806700300b2402170005144bc3d70bc0a31be50a4b34386ac6db08d6dc21742a57813c48e,
0x68d68e6906912d60c346d3115f10c85f26ad44844e0107280000500592a96fe0005141dc4fd2170062770be0bd27800300b6fe05e30e76b3135780935e75fc5ea5fd5ec5fe5ee5ff5ef6004ea68c68d68e6906912d605005905b2bd1dc00051424006776b46f50a4b34fc6db19d6dc4916fe00051461961a1dc4bc05e06766e42a03e03c2cc0bc0a33063050936fe7e40500592bd1dc0005145295510a50a80a343f00800101624023a00b0932753170be66e00051443850a4b313c6db48e6dc,
0x43e30e0160c82686ad6bb73100051450242a42157805d05e7970640156914373fc26b6900c268e68d68c55471b83c6681736694bb3fc0005147cd00553a53726c53b72846c30e0c87314217337280000300310322b342c5357330005145e75fc6fe5375ea5fd5ec5fe5ee5ff5ef6004ea68c68d68e6906912d66ad0c346d5f104f0445f225644e00b02101b01221524e04806b2287e15f74e25f85fb5f95fa73100051454f5375780681a25e75fc6fe5ea5fd5ec5fe5ee5ff5ef6004ea68c,
0x46d48f19a7280005c919948e71a0005140a876b27806700300b2406510005144fd4bc5510a50a743f2cc5467185471a55510005144b343800154179043f5420670c27bd7402a571a1d842a5785515510000591d82d33cf1da1d800051405d05e6285377cd76b72826c4fd5ca4bc3fc5465985e75fc03e03c5475995ea5fd6515ec5fe5ee5ff5ef6004ea68c68d68e6906917310684ff6bb03b0c82113118386053fc0005146ad2bb4786bb0920c22d126b05901e2b42455cf00a5d02516bb,
0x3b5390005144497312cd05e53952c1a552252d5292b303f2ce0c127751314d3954991bd1bd00043a4b513f1f34ef74b00051452051f4445c97310007f12cc0a30a70a60e72cd31c50904f7220722bb6510005141dc51f52952031552205e3fc7647087042cd3d704f0a30a642631c0c15353b31dc00070455100050a43a3e213c3fc0004254445c91dc00051408406206483f1a21dc3fc0fe55100653a53b21765150a4b34656db5426dc54171a72842a0c25fc26b5fd1705fe3cf5ff6001a2,
0x43a26868e6aa68a05e6907bb78f6915390bd27000c1500dc0c126b32b0752ba03f2d30591f42163cf1ff18938b0dc00008405004f0ab0be0bd6653d37e37e42cd42501c4810c72322d304115000050047b18079550e4c50591f40d92164ec3a40411fe11b0dc21538b1501893dc0dc0002712cd04f74b53768a05e68e1bd6900bc6913cd2685390bd45702161f4200c17ef5001801bd00026b32b01e07540a61f00051443a26c06906800c00801d61f4577d83d37bb0bb07e0598327cf20f47d,
0x5375424673e20004b530a4fc1fe0c344850007107207b19a50e12836d18123c2550233dc0003cd2681881fe0005224fe05e4fc3e21991bd0005145027311dc03e5dc6e503c2cc5dd6e46515df6e25e26e05e36de6db4e868c68d0dc5295223fc05e0dc0005144441bd0dc15043a68a44952c52d1fe0c24756da6d46d34c24c11e80dc0002ce81c7bd03f2bf1fe0005140020035415375567b62785423db4b50c667346667208349924f13d1500005140bc3cd0dc00353727830a0bd0dc000514,
0x30a50a4b50bd0be1bd27026800c1882404b90821fe00051468a05e5225c94255dc7096e55dd2cc6e45df0bc6e25e22686e05e30236de6db1fe4e851068c15968d4c568e69069153961f2e52210bd00c2731fe00004103b2d92b60c707539744e15261f0004674fe0c206a2d903f0412c253900027139a1584c50005146b33dc68a05e47644824e52207e5c95f370903903b2bf2e503f0c10c32d926803402322122200c3dc00051450a1bd3dc5c95f36db6e56dc6de6e46e06e23dc000514541,
0x51049418765b3c465c1870005140020035417041a95420222a31fe4255c976751049418765b3c465c1fe00004103b7bd2a247607c0723154450c10a627c1fe0005140dc0090075e85e75441fe3dc6b353905e06624e0722570221a900300c2400dc0005145220075c95f34c507107277227101f02225553900070931c2cc0a64c50005140a30a427000300c3dc4255c952205e0662403dc0003dc68a05e7095222cc5c93dc0004cb24001f0662715227725c90722cc7093dc0005143e23dc1fe,
0x5021877641dc43a03c2781500bd1870003fc5291870001555027317641dc03e03c7042cc2cd0a30a604f4c50f95350710723b32c10c103b42b1550005145e86af0095e76ae5441fe0a40a327000300c1876602405c907c5158380664253d72cc32b5167090c70723280be7f91521554a61550005146b31fe1875c907c07d4254c50711620665390a75510a52cc00c0406602c251560d5162c01fe00027178c01f79853900051438e24000c7043b316116216200051452206624000c7041a9767,
0x3e2d12bd0501bd00003f0402d92d31d80502bd1bd0005140840600611a284618750243a0027b64543db0b818700008406168a05e6460b831c8291a20005140840095e80615e73e22670b847e15568a05e31c82918700051446750a4b519b6734a36721550005141a206006105f8460dc05c14515550a30a4b51870095e85e75443e24671bd2675c907c4253091dc83807e07a4cb70900c2700bd6b347603b0342c222203f0222c42530900dc0001dc0c74b44e51dc00069327132901f1dc000,
0x1fe2d30c30ba3100e60000b90b444f1fe00051451f29252446c2a70380342a842c08d01025454601554726b46d0b41420000b30bd3117480b409326b14239f3990e60f81013510e600046d2aa04d0b442c26b1401423941dc0005145e75fc6fe5375ea5fd26c5ec5fe5ee5ff5ef6004ea68c68d68e6906912d60c30ba3101bd00051450a4b30fe3056db0ba0b60b86dc3060931bd53a53b4657285420b454126b1703cf3ca1161311283861160005144fd43800154143f5420b41bd43203c1d8,
0x3c03e5ea5fd5ec5fe5ee5ff5ef6004ea68c68d68e6906913993fc0b782a6ad0e40007bd26b21101e8382bb06b06f0934427486bb0c83fc0000bd0b27486ad0932bb3990005144215986911dc5996900b30bd0b268e31168d59a68c59b55459c59d71b59e6686693cd4bd37412e1314e34ea0e40e400014273321f1dc0000162680c30ba3101bd00003b7bd42c0c11a514200051461a7cd0055376190e61bd0e600051426c42169179769068e68d68c55471b0e673314221f1dc5f10530515f2,
0x7c07527027152200c01f7160e40005140dc5260e40a10a00a20e606305c06214508406031c84653507127c00a0021622720660ba0b652277f0dc0005140e600400779f43f0b60607350e60000e60840600616657351a231a76e7087645350720667da0e600051406405f3100ba0b60e600527e7121a55f25f10e60005144fd43f5465471a527e0fe05e05d76b3214798108386cf0402bd3572d142c0590e600051418706206405f83f11653705e05d7cd0e626c4fd5ca5461bd5470e45e75fc,
0x62421475f0410152130f000051405f06006168f8460e612c05e68e68a6465227f668d0c952968c5c95545f35dc7095dd2cc5df0a65e277f31a5e35575585595b861649a0f10f039434c0c107f3260e60000a40a30e605e68a5225295c95f32cc7090e600051476470827070451f3d75200e600051406305c06214508406084612c0a40a30a00e476427070451f3d75200e40005140095915a95e85e75925aa5935ac5965ad5975ae36f4ce6bc62a6be6296bf1c76c03d76c16c25203166c351f,
0x7137d511600051443f2435ca0a500b0671be2cd3d70260a63711a91a236c2202711825cd0382553fa00f1a200083808d0833120c428918b3c84e711e15c4e16160ed3481a900052901a01717630f2763c437b08d18e2551a20000fe11606718743f0a52cd1be3d73570a63785031af03f0c12ce11600051400800123900b1620165290172756670a808d30f1870002701a922021f0a801e23104121316200076b1be3d75cc0a608d31e32e30f07b11600051453705e05d75c5ca7cd628626625,
0x76b30e3d75c91bd00051400354158c27a54258d29e58e58f59055471366814366939236a65b65c83c3d15c91f82de14300051424000b27a01118721f2de3d72cc04d0a50c522646d03605329e2d10561a200044c21429e04822623404d1870005145465980a454759946d2a90a53d75f55c904a04631230e2d108d6056671620005144fd4bc0f00fe1160a40a33d70a576b43f06700800124066e00b2701160005141161a200800118723976b00b3d71620a652901a0172890c476f6db6dc,
0x1124e7d044c08629f37000051421f46c3d72cd0a61bd00b25701128024e02107a73c3ee3fa1bd0005142582207cd25654f05803801104d0810dc4fc29e22627c4ff3b30a17c007b07a0c17023fa2bb56b59f01256c5a023f1a20c456e5a15705a25715a34cd36d7361fd78a3957411bd0001a236a37016f1173d81a20001821f53d81a20005140672401a200b0261623713d70a61a971636c1821620000a80a71a21a20005c918701124a1be0c56fa1620000a40a31bd16205e0671a2143143,
0x7393ee7491610004fe1873d721f2aa0a604d2310561a93fa6051a20100122d123f74708118700083808d07a3124ff0c42882890c182b2ce17d3c53c61fb1a90003fa6050102d14ff2267473b30810c11a21a20003d70670a62403711a971636c18218700051416200354158c54258d29e58e58f59055471366866936a6cd18709321f4fe22007b04d4ff0110102572582551bd0c56fa1620003d71a90a61bd0005c91e183c18700051416276b1be0261bd37000b2581870111620002402570fe,
0xa362a3d76291c714000051452051f3dc5c912c52205e1160005140e668f0840645ec3ad5ea5e711600500653a53b21714316153705e05d62868e76b62668d62568c62455421471b1405c930f08d1625f10515f22132540120e60005143d746c50905c05e0680cb0a631a1be31e44a08d52c01014025452d45249a5465980c40e854759947749b2aa59a1c159b35259c1400002a973b04816200051416200154659854759946d2a959a0a578059b1be16159c59d18759e5c904a04630f2d108d,
0xa10a00a21160840645ec3ad83f3105ea0c45e714000553a71253b54646d5470e40005144fd14043f0fe00800154623954700b1a51617187d676b5b95ba7166cf14000028001e14323123423503f16100021421304114300031054f05e05d79776b32181083808d3574422cf6d71400000607276e61e60c55353b31160005140e60090040075915a95e87305e75925aa5935ac5955965ad0845975ae06006111614005e68a0957f65295f33dc7092cc0ca0a668781077f2570e600012c36f4ce,
0x39539a0eb16200051414050a4654b33062316db6dc71a46c2cd22007b03503700b24e40d01116100051405e05d25600b25701124d06846c44c7d02d61400005140840bf0c50ca46d5f17025f22d64717ce44c09344846c56907a1160005140e605e05d1160bf46d3105f10b85f244f0e60005141161be1fe25600b2570113b324d11600051454654746d2aa0b42316892cf2ce72a6d46d33c53c61fb11600051450a4653054b30c46db6dc7280bf0b474a4b408d47049219e0e60005140e40e6,
0x7024717e80935b95695ba6cf1410005141be14150a4654b36db6dc71a2cd18739339a41d0f214100051405e05d14053754659854759946d2a92aa59a78005603859b2d659c59d04a59e46c1616ad42014116f3753741f81410004e33846b51411410005140c40bb1616db7836dc33e1610007823741610005147f157c57e5805825835854d65861160005140e62171161be16216154659854759946d2a959a78059b18759c05e05d7362aa5541c971b3523500e80e600050a46519e187000393
]
private def chunks_g0_12 : List Nat := [
0x5992a92aa59a05659b2d159c59d1f959e3746db6dc33d33e1c10e600051425600300b25701124d5d45d25cf22618783808d6ad84247046f03818700051425451501251626f26d2272d118f0b83270861870362140511ff2a93901f91870002bb2c105118700051450a4b34653050b86db5426dc54112b06773649208d4394b416f12b00051443c2400bd00b28f18b01a37111312b37f38680b17124a12b00051446d3100b85f15f244f28305d8384b34b416f1610005142171410bf0c546d310,
0x59b59c3503520e80e800016132182a59a82b59b18059c18750b3753741a012e4e31870005141d76db4e33846b56dc1870002bb2ba0401610005144b36ac43808d5414b45421d746614100051405e05d5377cd5ca12b5461415475155162bb2ba04012b0008424524410b876c14100051460483808d0620a00b35be26a8423125ca1be2d14413118270b85460b449150354782b6680402bd1801f966937412b00051461a0050066190e65d61410b21610bf0b41be82b12b05e05d187546598547,
0x7cd5ca26854601654721f4fe27103b80b01e2b31430400382be12b0000c431276c6e330508d05e5cc4410bb12b0000e812b1be1870c43126e330508d05e44d0e800051462f14154f05e05d0dc5cc35762e83808d2cf62c31244262b6d71870005140bf0c50ca31043f0b800154643854705d4793210406048382d05be12b0005140b20e80bf31043f0b800800143805e05d3233218428380e80005141411be05e05d53712b7cd5ca2685555465980b854759918783808d84244131182759a491,
0x6607e0950e00005140077081a200051418700200354124d54200d00e27022c0bd0532d71870004fc26814122c0310352cd18700002301c7d81410005144b43076550be0bd6548200da3933a40e00e000051454f0bf0c50ca0e83215690727092d05b903d5ba2d244e6670b90952cc5295c912b0006048387225be7092d00e800051408462f0640623ad62e83f62c62b0e64fd0e84bc12b0bf0c50ca43f2cc00154604003a26843854701605d4fe2b380b0e60005142cd1be12b14105e05d537,
0x53768a69052264678b7096915295c90c96ad2712cd2683cd0e850103c03903d0dd00701e2130dd0000dd44e4ff70a01d0dd0000dd0dd00051451501f0205167d76b803f2132150590e80004fc42044e26805806003c0390e840740e2be01d0dd06f8421f01914e34ee82278e0da0dd0003c44e611d0dd1160dd0005142af64608463264306106063364478b63564563764763864811624e40807e77f6870b822273e00c4532210c10532d30e80001a212c0e06048387220e85be7090cb7d7187,
0x24d54200e22c0500532a31a90005144b46556548201870025412545425154665161870005144394fc51519b5166b818700051468a05e53768e70952278b6462686905245c60b869129277f6ad51f82a3215c40e85c324e14152c57c01d17d26352d57e22181006f5800417252645824232d358305340c1f938337f18d6794e467815a3470e80005140070085465981805475990e80e059a50159b03c03959c4081160e80005145150e851626416106f0e80008106391610e00005140e068e05e,
0x7e5221a90005141a900254180405b04c24d5420662a32b62b500d0530494252b41fe4b782b1fa1f937112b0000bb0b20c557b0c406676c30c2700be27501a26727413c13f3930e80005145dc6e512b5dd6e45df6e25e26e05e36de6db4e868c68d0dd57b0c405e06676c12c30c0bb0b20be2752703cd01a1782674e113c0dd0000dd5265c80e80c90b364612c05e0dd0003cd0e81a21878387226cf7097d71a92681bd06607e5220e800051414122c05323201d24d24e00a1bd000514002541,
0x2b411605940811600051424e14101d52c57c2571c752d57e85206f0bf0b458026432c1e682b5820bd22117d5832152d11bd0532b41f937f3836791281856784d74e33480fc0fc0005142150532b41f937f6796783481b81c23972150002e42e30582150000360370332d42b505b1e60003213237358388421c70005295f35c91870001a250a12c0e812b0c90be64630c06612b0005141877220758381a96cf2d11c700212b24d0bf0ca00e28412b0004fc2681bd05b04c0362b51c7000066,
0x12b54218746607583822c05b2a313145f3cb3c836e12d12b0001ff36f3711311310000500532a318700068700e24f12b0005145b95ba6cf43977130738e0030bd2732750c119082b1160005142d12d45b90575ba2d36cf4393070030bd0c12730fc0005140dd12b68a53705e41f5227f678b64660c1870c90b860a52626877f52429251f6086070fc0070085465981c75475990bf0b459a1e682b59b1f918059c1167e82e42d30570dd0001bd11604e1160002318102be1f900021f4190591bd,
0x51412b0fc72218730700c0bd2732750bf1bd0fc0000c90be30c12b0005140fc0bf0ca1167f96546553c86570fc0005145b95ba6cf4394bf5415421160005140fc11612b2684fc1bd1e607583813163204505005303519a6332ae2c22cd63507d19b30d4b90b928332e3b500a0906544cb32d6551900bd3ce0fc00051418730738e00c0bd19027382b0c11bd0005141074d500918700051450122c02301c07523e76423d80824f01964200a6417d064063f63e408220034131000514002541,
0x2cd7c11741783c80e600051400b0217d02712762cd7c11741783c80e60005148043f164a07107264d0e632832264e2d15010e42d00c16502a005b82b6521ff3fb65765336f1810e40005145b95ba77125400c13a1385083347fc1ba0e60006b82d00360e40005140dd8460e779b8043f180b07107272d48943939c2685154dc5161525cb2d13371c80dd0006ff07d07e3080dd00050954f7970dc5ed0e40e605f0610608460dd05c63614550a12c5900e858f0fc0661a93ef5220c907d3080dc,
0x1461c83350fc00006608e55d3075600e80005146460c930a0a41b21373374a60d70e60005140e60dd55d56079a4d513a33748d6720bd6736746766771b21d508e0b24c90dd0005147f15e06ba13a0d70754d57710095152405160035410e45422d12a04661c80a43a90e60000bb0b22753a92703a414a0e40000660dd57b53f0dd0005140dd0a40a30a00e45510a513b3a73a43a90ed0dd0005140e46ff07c07e0e65b97005ba2cd77152000c51f2700e40005142d15014810e627527051f520,
0x2752730b40e76343315d663308b5d563225801c4075d25cf1310003b14614ac1d11e32d612b0005141a279b0dd06007855d5de53e0e656053d39c79a53a7645dd0fc5dc15765448912b5e013a23e5415422d61c82a32a50590dd00007e08e75524912b0000bb0b23b12707550fc00055b0b30bc3b12fc0e60008460dd0b30be0fc0e60e80660bb55d1d55600c40c07432730dd0005145e06ba08413a0d70754d577150700973013751524031530a1d551600354107c0a42705424123ac7c007b,
0x15e1c44291100006736741b200051651819b00051455b1526d939d6d80bd4ee1103646d36d46d515200051413109015239d0bd2734286b20b43024af4643033090ca08b4b112a1101fb6b14ee2d429b6b01e71b04d61310005140d30d70f670670536336412a1103ec15200051413164625e0b80bd39d13a0d30f615226c28b00213100051462d62c62b4141520ca0bf4b03b66171031520005141522d641f1c80022d72885165151520005145420385414292690201520005147f155b742441,
0xc40fc0005141576544895bd5196c819b6c75156c51105bc3c85b912b6572d15265c81310080014fc43a84223d0ca42801e0384291100001310781520b44261ec1b64ed1310005140846654af46430330907172b0ca6155de5dd08b50a5dc1520904b11fb42916d18d23d1520005567bb4f41520005147f108415700300c13b7647076155de53e6544fc43943a84226907953d5bd6c867762d4ee0be23d53a5bc6c767662c1101d439c5dd5b96c51b262b1525dc3c86720906573362c40ca4ef,
0x51412b0b30b50b60b776c74f43800127343f0c80874424b116d12b0001100730766b40e612b00051443856700314752365f6f929265e51f65b2706f80c86f72713c416d11000051450a1576756ed5b36541b248967207408c6ec3054885676eb0ba0c90d11353a01470be65f07a4ad65e10965b4f10fc0005140840e70dd06107976507355d5de53e6df70766a56053d66850a79a53a6de5dd0fc6db5dc1571106540b30be3b14ac1d539d10a0c00d34ed0dd00011039c1100000b20fc1d576c,
0x5b30e61570fc6544890744384fd4885673060010d114708839d07f43f0c146448c1a30e60000e61311103060b60913050e60005145de66b5dd66a5dc66839c1310b60c63b17554614ac2701d100341f13100051439b1392674275411c25422d613100051453a13553d48853e12b00051412b1311103b15de0767554614ac5dd0e61d11095dc41f0032700c82713c616d0e60005147f10b30b50b60b761513166b66a66839b1392672720011310005144384fd3055417bd63908c5422a0131000,
0x1393326680d10cf6693390677cd76b7904415ca0a454613654712b3ad1310c63123100920a10c335128b2771a40a651f2cc52012b0000fc13114734808623a7dc0c347849c1a01310000e20e135149c0936273350eb14700008d30f4424be07a17f3484bb0e20e10c33ba28b0a61310001be3510e21a43482be0865cd3142bb08d12b0005142432390011100005140a20a00a143f13648f0d03b53ae0e10fc00051450a0e605f0640624880d113543800169b2430671393390e600051455d12b,
0x1bd00051454613654748f33d5490d633e05e55b54b54c15200051406408c51b74419b51525454613654748f54954c54b12b00051450b7860a00a10a248f84767813667927c44f52c16e05d52d52f4c15300e60005140dd0e656055d05f0640620fe83f12b00653a13553b3321390d61311520a11473100b60dd0005141520d654254124006776b4910a42312aa0310352cd15200029e6fd09325701124e07b46c48e1aa1520000a00a271214700051400113624033e0671310005141104fd00b,
0xb13b33e4916780d20a46791d41be09381006b3400a624d0ed7ce6271d500025701117124e38738606812e30f38508d1d40005147441a706848e4ac6d26d11bd00051424d52c57c16e52d57e4ad57f1a700051451c12b1521bd1d15eb7445ea5e71a70a563463363240b2a904876242a0680c424d31201008d25412b00051448f46d3100c60c427842a13b1a73a41a700051451f7552925231d100051450b05d05e25676b00b13b33e4916780c631249050409208d19625725467917116f385,
0xa421506806b30f44d08d0f00003470e119f34e2b42b308d04831e2cc0a62150005141d118443e06a06865f6f95c51d565e5c450b48f65b5c30a56f82cd6f73c47920a34624ad1d61f90005140d034769c19f6d44626d369e69d1d50005146786b013667943f6b16b21840000fc1840a10b606831056a06456755d4970fc0007147861bd00051461a00400513561950b0e612b05c0694ac48e65c65b12b00051412b1d50641bd54613654748f54954c54b12b0005141521bd05d05e25676b757,
0x3ad1d50005141d11846e96096e86086e76071bd06806b06c2982411a413b3521bd0005141d506a06e29803a1a44620b21576b665434f1bd0000fc1d118443e06a0681d50fc00051405d06405e5ca54613654735013b0d64410fc3470e20e119f35112b4ff4752b42b309309204803f0402462ce01614f01c0c235b2222cf1c90fc0000bd0bb39d12b00006806b43e4ba3511731a43743752bd2be1f80fc00051412b4fd1bd0fc1f905d06405e83f76b5ca0f054613615203e5470d035013b441,
0x5141360d33e81193e70ec48e06a0681a71190005145374fd5e65e55e42141bd48f46d1360d30530513e82d62131191130b30123c544e0b71c80000c039c4b24711c81ff3e81bd0005141bd1846e96756ed48f1d56e81b208c0916e76726ec6eb4ea0c08403010700c433e39b0d618400051415233d2431391d500006405e5ca1521bd0005146dc5371350d00d16db4fd0fc1bd05d06405e83f5ca5461365478003501d513b0d64412410683480e119f12b2b32ce03f0fc00001601526826b,
0x1c80c606824e16e01b4c18420fc00033b46c7841c80001c806806b33b1401d40ec0c00c239f14000024e16e01b01137e2571170933400ed6271be0c80c28423c51c80001bd1fe7740ed33b06824e16e01b37e25411707f3c572f8421bd00044f3100b81bd0005145375e66e95eb6756ed5e56e85ea1b25e46e75e76722144216ec6eb1191523ad1a72d66786b005367946d6b16b211900051433d48f1390d60bf33e1be06c25724e0111a70005145375e608c0915e51c85e411921448f1bd119,
0x84011913543e6626fc6096616fb60865e60765b2996f86f73621520c40c50b279c2ff06c0f00001846b61f04631520005141196626fc6096616fb60865e60765b29933c6f86f73621521bd0ba0c43016b611900051439b5371392671bd0005144610045ea5e71523a733b3f006c1301840c80b22ff1520006b64ae1840005141c913b22015200067a67914000051448e4ac6d26d11190005145370fc18450b00400500653a53b11905d06405e15251e25600b13b33e4916780d26791bd140310,
0x49c44e1360e90005140b70b618413650027263c00a5cf27c5d01840005144ed3a61390d52742723ae17f6d43c66d31840005143b14ac6d16d21840a40a85ab3a527107207306c0d734515f24b24a00c0d700051413b0d724b34415f0d70005142703a413b1840004634ae1df15200005f05d06105c05e5370e778b3f184669a0720687e973255e1190005146680d00cf66a66b76505f05d05e4180fc0005140840f00fc05c06967b06d3d50881d15eb6756ed1406e81b26786e76726ec6eb4ea,
0x6c70e75156c50ab0aa5bc4f63c75b91192d056050a39d1d313a4fc28a16c0e90005146e906906d6636e86b66e71190007e30b31fd3c80f00005144634ae6ea06906d0dd6626fc6096616fb60865e60765b2996f81f06f73620e90004ac7621520dd0005140dc6150dd0f01190fc55d1d153e6df6e953d6de6e853a6db6e76640e90d767b6f00a11406784ed6ef6ee0d70005140d76096626fc0a10a00a26080e70e96070740766616fb29865e65b6f86f736160b06c7721844631575b96545ba,
0xe774f0740766756ed5bf6596ca51b1b211919b6726545156ec6c71405bc6eb6c56e95b93656e829c60b6e76d65d306806c4ea77249756656856a4ac15213640a63c5cf5d05d214000051434f4d811d11c3e43c50f46d36d515200051455b56050a6ea3346cb13a6ca25b23b6c716c6c536514000065565611900051467b6f01406786ef6ee0e90a90ac5c051c0e75950740760885945bf51b19b5155bc5b929c29d04c05b46259253059152f42c52c0e90005141576540e95bd5196c807419b,
0x5c36f86f71bd0a52cd7c11520003b61bd29b07006f3251bd0001fc1c53eb1bd00052d52f1840005144ac2fc06f6633b650e11d11c3e43630f46d36d51520005141d14636ea5b95375ba15249c18454c54b1bd5461c806e06a25534f0dd0b526a39e1600dd00051425434e1381c80005475491bd00051455d0d74ae6e94970a50a16156e85650dd6e76df0fc06a5c56de34e5c46db1380d55c34523e32cd0b011e7c11840005146786b01366796b144e6b21520005140a90ad0ac5c065a6cb51c,
0xaa0a90710723280f000008433e0640d633d0e900051455d1d170d70c70b0e90845656756ed5b34971b26e96726e86ec6e76eb4ea0ac1576b66146540dd0dd0005145de53e0e953d14053a1575dd6545dc0dd5bd5196c807407507119b6c70e75156c55335d66d90ab0aa5bc3c75325d56d85b91842d052c1bd0f05d25cf15229a6786b01366794076b10440526b246121928406a07e0227d80e900051456050a39d1d313a7c728a16c1bd0005146e96e86e76b61520a465f6f95c565e5c465b,
0x665e013a4d577100924e24001b01300e27a1290005140840640e933d0fe0671390d611000653a24013153b54154229e6fd09326372d01100f1526541b86554667032800b03c716c1714cc15200050f4891477032800b00af74a4d24cc10a16c3c31520005140a90ad0ac1400840e906406783f33d0fe1390d611000653a63a23b13153b54154229e6fd09325501127f27e24e0b007b1294cc74a74036c12900016c3c91704d210a12937b1290000e705f14000005e05d0e905f0610e73f10ab,
0xf3402580930fb0005145d00100115cf74c2570933400ed0fb33b07f1570ae0b03bb2833b00c314f2890fb00028a2840c330d1476fa7ca15700007a08633b3330ed1520005650fe3320ab0aa5b312955c24e08408307a33b0ee0f239d34014773209313100001001128a1290005140f01291520840e906408d06733d1390d611000653a13124026453b54100f54225729e6fd0930f000005f0610600750716ba3f108e15200051412915205f0610601401a20ab0aa72d3263070720a20a43f1,
0xbf39f26b15e18d1704d419100051425701124e07a33b65b0ed65c34008626402174c37d18e1913871520005147cd00508d0a90ad0ac13125701124e27e07a0b033b65b0d90ed0ec65c34039f0860a226437d3c318e13100006b0933400ed33b07f31f72f0c63ac1310005140fe3320d50d613911000653a53b19b0671520fb24e0a90ad0ac0112570933400ed33b07f31f72f0c63ac0fb0000fb1310fb00051424026454100f54225729e0936fd19b0005140fb24e07a15233b2402640ed003,
0x5156b901051638424e06b06838525733b17110e0ed3e43400861311520ad0ac63a10e0004c31c063a0ae0c065715200072d0a913100051408d0fb05e53705d5ca7cd00525600b13b1311520ab0aa12924e06b07a33b0ed34008645d4583170b80fb00051415209306b34024e0ed52c01001133b52d74c07f2ce31f19115726114f50d16e17c4d31520000ae0b028828331e5030c30a545a39f14f1bf49a1910005144620841292840050620640c315725667100b1912578107ca0b81570000a5,
0x3700ab0aa0a93221b626c3ab0a10fb0000c00bf3082cd0a11b60001572311b61570002ad2ab1c21c200056970326c4390b163a1b60002ac2aa1b61b200008609324e25701119b00051424019b33409265425765538517116c4cc1910005140ad0ac63a25415706771619b33409265425765538517116c4cc15700015709325701124e08607b33433b0ee1570001523330ed15733b3bc3ac0810a20b67511570000c60c85042311c22ac15700029e6fd15200051405e05d5ca00525625400b13b,
0x32b5094d55915a95e85e75aa5925ac5935ad5965ae5974ce0e700051400c45e0e767367233733615d0e700036e36f18c0e70005146150dd0f005c0620630840e70600ab0aa0a96ff07c6ba07e0663283071c00720a06c47b676423e3da25d13a52b51367218c67336e3c938110c0dd0005140f06780d21360d36790fb05f0610601403370ab0aa05e53778b3f169a06b0683170f000051408406483f0fb10e0fe3320d50d613911000653a53b19119b0671523401b25420ed0385411c2092157,
0x5ae4ce1400005146bc5906be58f6bf1876c000c6c16c26c30fb0095915a95e820f5e710e5925aa07d7b30f05935ac08a5965ad3195975ae0a528702302221025304a17b4fe4d714414d34210e00010e0d70f93155440af07c27a23f38a18c1863c910e0004fc0f008a07c3190a528702302223c21025304a0134fe10e0003fb05b6b721001d0fb00051452207d07c0e732b6bc6be6bf6c06c16c20f06c37bb3fb20f0540592a10e70005145a95e85e75aa2a35ac5ad5ae36f73a0f00005140e7,
0x32767169907d1fa0492ae10e00051410724077138e58f00254101f59025f5424da08a2a33167386736721070000d752208474f07c3e532b31d0a83b30e80005140ab0aa72d3073260720a40a00e755a0e838e10e5544da5585595b865b65c3c31524d55074530095e801f2402645e754108a54273873a6726730e700051400c1521570fb0360370332b72b508a1f27d215200051400224f00e00d27a1570005140095915a95e85e75925aa14031554407c27a38a1861520005935ac5965ad597,
0x3ca10e5fa4da6735f96725f84a53565f70c30de2ce7df3551bf2bf1b910e0003cf3d90a810e0005140095e85e71916b30e806638e10710e00c5441520723b31550a81871070005023294b54b41811910000b00a747e15515500032827a02302218707c07d5c930947f2cc2190a50570372a02a160d18700047208405c0710b17d03b321d21e0380582a34665d80a57df1870004ff31d08a07c25347201f0425011520005140d708481c74f5e80a20a15e70f947e31c27d0723b30b60ba7030a7,
0xa07e34b84b704c05b2b61871fa2a31b20005141b263e05b63f7e864030b6410a46421578081b20005141870632a30fb2a205100222b42d0490bf3d71b20000330362b51870005145e80f05e70330362b50f00005141073e50ab0a40a00f93151520af5295e85c95e73d748047f0a505142d15200076431527852915200031c81c0af1070005141c00e712c1074d510e44931d07c52206638e17b4c24e267314d6724da3420d80e70005145350723b30e827f06638e18c3c54e41261255fb15d
]
private def chunks_g0_13 : List Nat := [
0x7712405155415165422a05d805142b08a00051438a00c27a1863c918c1fa23f2a354154215200008a07c15208a00027d0a53e243b1b20005143154725447d044502302224c21e00c21d0382a34675d80a57df15200051444b4ff72b0ad0b60c631d54408a07c25347202201f03004227a3fa00310e0004d576410e44931d07c52206638e1d917b0c83c528d18c0fb0005140e70750716048381a972b5be2d01520f012c4d57641d20ab1b20900af32c0bf2830020fb0330370362b70e70001b2,
0x44824e24d0660025220820fb0a20a55443d75c90fb00060e4b54b943d1880fb0007220e80721316b33b31550fb0c80e706652280432577207b60e4b543d4b91880e700025738e1b20230220b60e75440e70001917030fb0000ad1c00e80000e73b35001550a53e260e24026f67118c0e70000e72a30310352190e70005d80512ce0e700051405c0630621450840606e05df8466de5dd6db5dc0e70a90ad0ac81c0fb0095e85e76b30e806638e10e3b30720c81551b20b654408a47f3e51520a5,
0xb85161501450007727030a70a50a80663242780b614500001801925410e0005146150dd66879b66a7650fb00051450954f66c06006179766a72b1a266808a0fb5e75e87640f931c1074490af10e4b550a43a67313d6724990f90000846e60617313d70a815728d4572787eb01301925410e0000ab30a7b30f90a20a42785290f90005145020090fb0ab0a930a7b34800f972755a0af5441875c93d70a550005105347f07544e5155162a108238e1ea50e4c31b46554a26540fb00051431c6b3,
0x55b55c09c09709a5606466e306684630c76c09f2730e70005140e755b55c5b35600f909b7976bd54f6bc48a5c706009b00051406106706356569b43a4380040f90005141a230a09909f09b0f976450243a0027b628c3db09d09b00051400900427227309d00300c6a424006006632a0f90005140840d766d6e15405e10fb50954f0f90600615df66c7977220728460e81a25dd66a1315dc66853508a3b31450095e80e75e70e700051476450227f10e14550a43a0025567b67c84543db515,
0x79784612c66a5dd0ab6685dc1520f908a7270a41451500095915a95e80f05e70751875925aa5931405ac5965905ad59758f5ae58e36f58d58c1550665220825437210da80608a00051424e24052c57c17b52d57e4d75805835821550005147644d515715062b63e05b62c63f62e6406306416316424ce6bc6be6bf6c06c12103d301d1500000720713281520001871573fb1500007ba55a3266048385be1450005140d73070750716048381a95be4de2d02d17f90f005b6544d55f465572c0f9,
0x12c0005141074766b331c0e824e24d4480820f70fc55a54418704c5c97ab21012c0230c327948000c04d2180f70005142d13df05600c21812c0000b50b83df67181d26d72415d15a18c4dd0fc0000dd0fc0fb0000f90d75405e10840617420dd0fc0f900055b06705d05c06109b0f078175c78b7cd09926e0f900009d09e32a0f000009c09764609b00009b08a0f055b09c09706764608a0000d75405e10840fb0615090f00005141a20e70d766d6e15405e10840ac0ae0fb50954f06066c5df,
0x15001d15000024e24d7eb8321a92d182f8207211b715000003404b04d2d712c0005145e80075e70f70a90ab8294800af12c71e0b860a0b326d74326e14001926a60801d60724e2181a908282f5017ff8201ba15935a0f70005147f15155167f96546556573c814000051454455a5c918720f2d96ad12c0513282b540706f57c57e58058258358558614000c21805650101f2197c26d16d23928061c534b12c0005142790222197c26d16d23928061c534b14000051404d04e21821000c023279,
0x2cc05a05b2191520ab6ab00c00821812c15524e3d31a90361312b706f15000051457c01d79757e2105806910365826902b758358568e06f58668d25868c5545585595b865b65c3c318a1f238015500051431c1074490af52c26b31d52d02001e50144e7cf0362b706f82132801c0c326a15200051452660a52429251f6086071503df3d00b30b526b1074491a55f104f5f221944e02015000051400c00821815031c1071a126b0fc50044e04f02021915000005e0b30ab82914012c0af0b826a,
0xa880a6a706f0af5545585595b87264e339671c0c931b1a915049c5460ec5473944751ae1250005140f76e66a95295c93d76a82cc0a57720a86a732306f5540af55832b5590755b872565b65c3c314e1500070081256ab0ab0f700051450045144e00c01b0217e624e4482191b50ec0ed0820ab39835b27915b1500005140a91250075e84485e76b314e0005024494571f24c24c817c1250005140f750278f1500a90ad85826b52c52d14e6726733cf4c218938b38c1250f70005141505295c9,
0x2d017c52450015231a2920520441870b851f21942026d0201520000d70bf0c075917c0005145b90575ba2cf6cf0bf44e15b0005295c92cc3d70bf5001520521872196ad44e1400200c926d15900051462b63e05b62c63f62e6406306416316424c768c68d68e6906917cf2107e801c28615200024e4ff4481a90820bf0c00e832763b0fc0423d70fc00051408a08400854605e3df5470c90c04751a526e7201c70b147826d0420197ee7f07ed55a14e0005147276a95295c93d76a82cc0a5772,
0x1410f800051454654747b0561457e50c91250005140f80083df26e0c90f80005141250e83260f85295c92cc3d70bf50044e5151405160c947d26e26d7434500530202187ec21904d03604f21040801d0f800008408a0b30b806106005e14082f32844e82006f0bf82285072135039a0f80f80005147f96546556573c81450005148381a96ad6cf26924e2d000c01d03703318726a05b0b315512500051412514e0fc52c52d1520b10af1c01a114573580a7936ad1e60fc0005142ce15915b526,
0x5405e16286aa0fb50954f68a05e05c05d66c6e05df79709572b78b84666a5dd60c6685dc6de6db0f77f60f80075915a95e85e75925aa5935ac5965ad5975ae12523868c6a70da0de68d6a880639668e6a96906916ad0e83981410ab14e31a44e0b815426d0950000c017c6991b914e00080478b32671e0b815a26d14100072e3491250005295c93d70fc00051478f0fc0ab0f86e66266a90a45295c96256a83d76246a70bf77220f55412532306f5585004510af55900c5b82797c41502101a9,
0x1983bf0f80005142dc50732c13a0b80f027a0f800051400d00e0091390e725c0bf0c013a01d2ff0f028f27a2750b80ab3a20f700012b0bd2d74874ab1bb0f000050083502a0e70005147c700313455f0f52a34d519413a3370de0005143e106605e1a209b55f00300b00c2400da0002a32a502c09b00051455b55c0980958463e106605e5607c71a20030e755f4672a502c09800005d06037a0980003790610950007f108a5370f909555b05e05c05d09b0980f078108a0005140840d766d6e1,
0x1500005142872840bd5156f65072d713a5176f539d5196f44ae6f36f16f214e0002ff4ad0bf28412514125124f01f12500016b1794e94ae14b0752fe0b949a5031951410005144ac4ca10911a4e94ae3c808e0c928600913924f49b14b1250006632870a40a82ff0fb00000e00f2510f900024d00d00e0f76e627a0a40a82ff0f70000f782d2c202d19521a1933470f94ad2ff16b0bf28414b1794e90f70005140f80e72871370bd35650713a0f90000bf0c00f80ab0bd2d52702754280b814f,
0xd01d2d527041525c0b81951373bf3493560f60f800024d30407d2fd1500b41500005140f00bd13a50714e0005140f70f82870bd50713a1695130f80000bf0c08400f824d07d2fd1500b40f800051400d0f825c13a01d1690f05132750ab0f800051455600913782d83a12500051406c0700f70f90690fb12514e0bf0c02fd0b415000d0f824813a01d0f028f2750b80ab3a22d72dc39d1b80f70005140da57c00957f13757d82d2b502d1953490f80f800051424f00982d2c22ae7d00492dd,
0x3561370e700051415215500c55f28527315a0a20af0092fe1500e70754ad0694ae11a4ac0e700020f82d02d2c215a00024f25102215900025f25c02215500051428428700c02125f15200051412500200313406c07055f0f90f70f82ff0ca0bf0a82870f70000a30fb0a40a006927a24d00d0f80000f70ac0c40c52d52ff02e0bb4280f70005140f82ff0ca0bf0f728415001f13716625f13a1694db0f700051425c84913a1691cc1944db1500005140f80aa0bc0ca14e27527342815002e198,
0x915a20f02b55f02d40b7430690b82fd18700051425c24f54500c01d55f26a2d74870130582185b718700051415500c13a55f15a00924f84901d02a19421035605b1952ee2c505515500025f15525c28401f15500051400a7ab13815a82d64902d19706c2b53563596101370d21020fd35307508e15241f72b0ac3ba3b60c10ab2fe1520001520a30ca2ff1520005140e761361124f7d800a06982d3a366384915200007006d64978b20f1500005142ff0c50bf0a80e700a13815a82d197849,
0x1020fd61035307508e26401e2506116132ff0ca0c50bf3b60e70005140de0f75b21505b51525b61870e70a30ca0a62ff50306c02d20f0097bb0e70005141890e70a40a05335321a11550bf0c066306924d52c52e19100b00955f25c13a01d21028f2750af0ab29451316918c82b3c94af1fd0752e710e5b70e70005140ac81706924d52c52e19100b2732700c001a2751a100020f82d02d2b51910000720710683003a318900041f0ae0ac1870720713001870005141550bf0c02ff0ab32c187,
0x13a25f41901f08e2590de00051450225c45424f00d02a19482d13a84e13919540b0693424440f180215500051415015250225c45402a19482d00c13a84e7bb13955f21b1950cd06c2c505840b24f22b0690133424440f180215200051400913720f82d15a02d19647e02b19755f40b35600c0690cd25f34201f0f122b80204647215200051400a00213882d15a50219713735610e00051400700850225c82d00a0f70005140e700700800170813625c15000a7ab13815a64919706c359356191,
0x19402a02c82d5101bc1cc06a10e13a4a53426955b11252fe0c10b142610e0000bd0ab0be0a328c2752d501a0b827012500024845601a00d4490bd0ab0be27510e0005140f500913706a3885102ae4801660e70f74762ff2fe8330420430a70c70c10b14942d82720ba0e70000bd0ab0be0a34282d602e04521a0f70005144b02fc5b100900400718657569538834213a19724a2ae5725730e70005145458460da74255d0e70f710e0de15200313412555f06c07015500913782d2c202d195356,
0x35875310e0005140ca0ae0cb2fd14e5752a32ae06c57324957214e00051402a5754266630b42d605b2b02c157304757246979106c14e00010e14e10e0005143022fc0b40b90b728330001718324808e13a15235d35e84c2c92c81c515500006a08009b09b00002c2c92c805a1520005140ca0ae0cb2ff0a32d614e2a346a09b1940bd08033727513a01a24814e00051406a3a314e42827502e01a79124813a01d15240340804314e00005b1942c82b034208e1ac2c139e1a81520005140e7502,
0x1870f02fc3023005750b40b957328557279108e5040c918921a2ed02810e0000452d80a80a02ff1890000420472b61870005145af07207107306c1890ca0ae0cb3a35b07a92492fd0250de7ad57257507757325e5620150180275017fa2d605505b2b22b102f14e00051413a0ca0ae0cb2ff0a30f02d82757d001d0f000051413915510e7a702802713a2a35022ae0ca0ae0cb3a32fd57557357279106c2ff7d30a30f02d827504504301d22410e00010e07114e50202a19421b1bc19806c343,
0xe70005141664ae4f81813625011df0f00005141871a10f04805100e71661920281a21a94940b20b72fe0e70008330ab0be0a30b20bb39c27027514a1a90005141a213a3428330ab0be0a32d839c1ac1a200051423018101f4ae24c26457208e5732f45758337e91a20005143a30ca0ae0cb0f02fd68757524a5735720f00005142fc3025750b40b90b757328328557201f14e24c2d713a0bd0b13422728330c91892ed4260281a10000a80a02ff14e00051410e3885022ae2a341384c3a314e,
0x181a200007110e1811a22fc3023000b710e0000ae0ca0cb1a22a384c07006d3a324925e41425800d01800f50127604b05801a22a1a200008402a02719407242621b0c01981a106c5602a046a2d60c105b4692b00471a200079125e2f43581491a100050202a02719421b1bc1980703433587531810005140f507006d13756d2583000f05101661864ae36136711f10e0000220230ca0ae0cb2760f000051410e0f50091373882ae0e707106c56d0f03005100ca0ae0cb2fd68757524b573572,
0x6963613621321810005145b75725735752fc2fd7a00ca41f4948330aa10e0007ae2af0f500051400313455f09b0e710e1810090f513738807006d2ae1872f656d2f425800e7d01b22fc3020b80ba0b427c2d80a00e70000f08334800be0a32d81b20001a21810ca0cb0ae1b23a30c42a356002702c2d51810001b202a02719442621b1981a10700905603362a046a6ea0c11b94691b20002ae2a318707006d24925800d00f4080432d80a30a62801b20002fc3020b40b90b728330009024925e,
0x5141551b706c2f656d7915721ba50202a54a42641f6631550001b20ca5ce2fd5735751ba0001b75027c33a30ca0ae1b52fd41f7fa1b700051402a1943881b200b51055f21b1cc1521981b61a108e4ae3651324b10a70c741f7de1b700012d36236411a1b60005142fc3020b40b90b72833000711b57c324838800c13955f1551550000130182501b500051400913738820f02e02d0f507006c10e5ce2ae1973426951811b22fc3020b40b942e1b40000ae41f4266631b2000514472510698166,
0xa0027ad82d7c75b202e02d06a5b45b50f55b607006c1b413710e5ce2ae21b19700c3426951813a31b230008e26326402210e0005147c35021b57ab0195723a32501ba0142fc3022107fd0b904a5ce2ae21b2ef04e00c8422e81b40000f55022af2f656d0c904a0462d82f10a60a22fc0f50000e77c75b206a5b45b55b61b41550702f656d7911b70c91c780e0b841f2fc0a61550001c282d20f02e02d2af04a0462f11c700001a0172891c200051450202a02719438800b21b1a11981b7000,
0x2af04704912504e22601401326a2890a61550002d82f10a612500051410e0070080017085b206a5b424857201601521012507025e00b82d20f56204a10e0001551255020ca0ae2fd41f5750a05732ff56206c12500051402c82d7ab00b01a01725e06c1253a30ca0cb2fd2ff26a0a01250004564550b112541f2ff0a71250002fc3025750b40b75733005ce0711b515502c05b7ab2f054815500021456208e02f19715574c41f2e114e15500051400a7ad26226419635d35e15f155000514155,
0xb73000710901b52f654828301615500051415502a02c19418123e07006d2f41a22be7607aa05b05a13b1b23585100ef0f11cc1f236136711f7661550000ca0cb0ae2e41b20005141987761a100b1a20005147ab0010031345725af1815b00700de56050a3371bc07816316a1971a24ac0cb0ae5752d657305b2b018100024925e1a12f41491983367aa06d18100051441350202f02b0cb0ae15500100313400d84c41407056050a2d62d516316a04e0c44ac2250b81c21550007c70703a32c4,
0x50202a1941bc06c1b54491b70b21c81b700023e06c1b51ba3a35021941c80b70b22fe1ba0002fd4940c74a44551491c80001ba4135020ca0cb0ae2ff2fd0a026a2d601404e4081ba00002a02c1941b70ca0cb0ae2ff2fd0a026a2d601601401a21622504e1ba0004565101cc1b64ae08e15202f1973421b41494a434a0c174c1442e14490bd1b70004552500b10c11442e14990bd1b40005142fc3025750b40b90b75733005ce0711b574c28313601684454814e7a11810001552fc3020b40b9,
0x9b0005142481555721811b72f656d1b250245602a1942f45106951cc1b41981a21a10031550005141ba6866814ac6826836846852b11f236717711f1b44ae0711b40006985756965733612b11f21ba0000ae0ca0cb2fd5750b85731c25ce1ba1d27762b105b05a1b21b200051400100d1472d61d21d20005621ba0005141ba00100313400d1b70ae0ca0cb1d12fd5751475732d65ce1d241384c04e2d52250b81c21b700002c05b2d52b00b804e1c22251d20003a30c456039b2d51961d1000,
0x30009008e1b27c77e006a2bd2b424f6106116132ff0bf75049f4981ae1b200051455d00113451f00d07952352124f1b506a5604682a450a0c90c416316a1a14b010f10c3641b20005141552f655600100313406a0805601bc2a450a0c916316a1a14b016c50625805b07d46b1a20000ae0ca1812d60b805b2832bd0b407d30d1a10003c42df10f1fb3671810005147c77e006a7bb25d69200c1957762bc1550005140de07707806074255d10e0040050061357a715506a08009b7c71971345e0,
0xaf0ca47a7500c949826a82c0a88441a100007e08225a1b20004545101cc1a272b1b41a20001a20141ed12d4202124b10a505b2ee1a20003c74ae13207e3642b453852e57d53257f5344995361a20001a21a15101b21cc7e07c706a24f45401480e1b43004b007e1f22bd1a10005140a62d541f26a0b81350bc4994ad14417216e4ec1b400051413400d1bc24f06a1b20005141b20ca0cb1b400113400d24f06a0805604682a450a16316a1a11a10007c706a07024f2ff0140a326a1b4000514,
0x3040905560781d404704922b1f90001ea0784b016c1fd5061ea00024f55609000e8402841ea00051400900421a1e60001d418116a1d40003363380d41d90000b90b42831d50005144254fe2df18113565f1c465d3a565b1d400051457d57f5812ff5820bf50075049850e5841655864ad1d300007e0823011d20000c90c02e01ba0000a80a42ff1b70005b54255b65b71b400074c0af01d2891a200051451f1b55211a107824f52c57c00d0147e01557c71b20702b41a257d57f74f2ff8520c2,
0x3473480d523e00051450074240b24d02d19557c2b469257d07057f2ff2fe0c223d0005140011342155002b440c61000923256050a16323824d0782bd03a04c2d623c00061116b6134ad23800051400106a24d5566110706132ff2fe0c223200051406907d7e01341d956030330100100321550a46b5191634b22171f91bc4671941f90005140840290277d353e2d753c0c153a2730bd4ad16b1e74ff21700002e02d7a32150005142a41e61f951583b51742655f2d70c11f90001ea1d50ca,
0x5142672150031342920695602981ba0cb0c90c00280277d32ee7a62b503a2670001bc4671942980005000b50c00c329206a5601bc46719429200051425640b24d00d0281e650227827719413a1bc3a00701b72920007e07c75000b55b206a23d40b07e02d0282541e683b1b51b42670001d21f923c7c706a24823d1f900051400713624f23e52c57c24802c02d4112480005142b455d0840070015af52e57d5b053257f02509b5342fe7ad15553607023f2ff1650c250e2480004ad53823f,
0x2a90740762bd30004c2d66e60a60a345244a0130101b42670005145b40040050067a71f900051402e02c02d1962b340b2bc0070081360707a721415504e2e32d61b71550005141554211b76e62e12de0c366327752351f5211550000cb0c90c03a63b70d00e234715500051408409b0791f92670070080011367a77e07c712706a02c02d4111270001551ba0705021941a15101cc1270c30b527712700051455d50e0845002e05af1281270010ba5b036944402509b0827ab7c707924806a127,
0x5140b50c31ba27827729900613a55f3a02da1941ba0005601b70702990005147c75b206a1f91552671ba2990071e626700051429b50024d0b50c329d29c00629929a2990004fd1b401307425429d00051441f26c00629c00051400813629a29926c0c30be46d50e4750741654784ae4ad1e429b00051429b6e60a50c327728b29951f0a602f5212e72df05a29900046d07407672929b00021442102f6e62990c346d07407672929a00051428b2770a651f5212de1b709208d3002990001d22b4,
0x1d1270005144650720733070c350042607c00677125b08016c2a43671ee1ba0005141271ba06907d5607c700113450a1632674650740764663014ae3000bc4ad16b1e44ff1270000281924880740764663013000390bc2244ad16b2670005142670010031342155001ba02819240b08106a0805602a448803d0744661ba0005141e61ba08106a08056029e2a440c0741396ea4663381b91ba00051425624d57c00d00e1ba1d22b42a957d07407657f25440d01004c2d65605510702ff1ba000,
0x763002bd0ae0b00aa04c27e1c22d800e04b04225521801029b0002675000b50c30c029a27728b00d24d08108080e2a907826700051400613a55f3a02da19429a00007c0695b350a56516307407630080e0ae0bc27e4ad16b26700051407a07b0683015b35607c756546600113407207350a6ea3003071630b00c34ae6d02836c56ce6c66cc6ca1ba00051412707a07b0683015607c746600113421550a6ea1634ae6d06c56c66ca6cc6ce1ba02902819203948822407207300e2a525b0801b2
]
private def chunks_g0_14 : List Nat := [
0x7e0c050e3214781650af4af4ae17e1ee4231ea00026c0b10ab31d23200051450040b0b50c30c002d1951e650226c19400c13a62734929a0d81ea0005140010031342151e626708409b07910c29206950a2981630c90c00ae7a624f16b7ce4ad55f0be2dc10c0005141ea1d25002b461023250a2981632380ae24d0783004b010c10f16c36425809010c00051406907d50a29830830346b1630ae5190b14b21ea51583b51755f2d71ea0002671d229b06907d29e3080742670002b42a940c074,
0x6a0691ea26729b00700813623207e2ae26c4240c90c019726e1394c43a20db0cd34710c0000ab0c347547849c4981ad2ae00051450040b0b50c30c002d1951e626c42100c13a29a1943ab0cc0d834729b0005141d223224d40b02d2b42a940c07407600b2542bd01004c21b2d804b26700051400713623e2322a93e002e02d1964212bc33d0ae0700e282c3518400932320000740763000ae0b00aa50345227e19514b34e2320000840de0791ea1d223d2481ea0005141ea007008136248232,
0x56056507407630046680e0ae0aa0392ea1a100008409b17e0790697d35602d70b10ab2fe17e00051440b2925af52308108007823c5b010c2b42bd03a17e00010c49756056506a0691ea7270de07917e1d224823d10c00017e56050024d40b23d0c002d19507e1e66922542991b501b27817e00051400700800113617e7c707e24817e0005142ae1a10c050e4783211650af4ae4af17e1ee50517e00050227702c1941a11a10000740763000b00aa50345244a19549a4a114b1ea00051410c4fc,
0x2ab2da0520b12d926700084c0ae2ab1a105207f2b857d57f2fe2ff0af0bf31a26700051400300c21423c0003003010931a10005146190281f919261b1275b25657900010035b349707006a0f924d5030af0b017e1d233d24313912700051417e2da0c00c92dc28684c00917e0000ab0c32fe49828407f14b49c17e00055d0740761ea30006a0ae0b00aa5602ea4660391270005141271ba10c0280270291f95b200100313421517e1a140b06a0805b35602b456503907446610c00007c0695b3,
0x5607c72a24671340ae50a1d93023001630b15bd4b02d716c5b91b95065bb1bd17e00012717e06a5b356056529212700017e1ea49756517e00051400700800121426700051426724d29b0ae0c90c050e44f1cb0af17e07e49e45013917e0002543004ae01b09209317917e36401c18526117e0002da0c30b10ab50e2fe1cb07f4ae4ad25417929b0000740761ea3000810ae0aa2da2fe0b12920001d22670741ea1a10810ae0aa2da2fe0b126700051456583f5b323c06a84c24d25657c070267,
0x8409b07929b17e72b24d57c1bd5607962f407e23e2d40af44f5030c21956923090700c04a84595024a31581270001a214b3b93b80f630900025430006f1b701b01001327a00e01c5b21f92100452e704c2b519534734e14b2f40005142d72da5b91877d31bd25401b01001321812c2b519534734e14b1bd0001bd07e5bd5bb2d41a20af0c044f1bd0002fe30257f06f57d2b62b505202d2b92d40000b10ab2fe29b0005147c780413409050a16316b36336412f10f3c71bd00051407806a080,
0x51406907d7e02a246700313404405250a1581635bd07e6661d90c930346b4b221717e0c11bd2920bd2732851350b83a72de1981580004ad4ff1e729200051416b00d4ad0bd27300400621f1bd0005142d703d0c91b95b939e2d65bb1d52df0bf0ca3b62e71c617e0003014894667d30c00c91b97a13360cf15800051461d12707c06907d29b5b35607c75652922d72da0031342a25b91583014890c91b92dc33684c1371270005145bd07e5bb6661d90c91b930d39d74c13a158000514127,
0xbe0c349850e1cb23f53653453252e2b547602d0280c92d52170005141d221723e0281f91927d32b55b22d81b113439c21700051421700323c41f00421700051425621707000423821700041f2d600d0454252181fe02e2fe57f57d2b62b90522380004111950282d604521700d01301426a21700051421f00601d4252758000bd2fe2170005147c72a213450a16316b2383636101e92b537e1f61d900051408a06a0800787c74676661340c917e13925724e00e1bd0003513480e20f439c17e,
0x9b07915856006906a6e624d2172560702992d42f41bd0040060116fa2142ff0f81580000be0c32ff2736fa2f40005141d92701bd27351f0c05212e52d400051400300b00c01b2117762161877d36492de29921700051400400683b1292880a61d90002752700141bd0005141581bd24d57c1d92172d72da1877d32381d22d400300c01b26915800051426725607023f2d400400622042400d2d400041f21800d2d400012c02e0582b923f0000c00c90cb7432dc7ce84c73023800051421752c,
0x452d60c92da0c32f407c06907d2a62f400025448f0742f40003113152f42da2382380003091d230a07609383f4fd4437a701d3150005b241f5b431100051400e13425717e13930a00006907d3063010743090005140be0c32f40697c713450a16316b4ad2f400049843f07444e49c14b2f400051400323c5b20045b441f2e500051456006a06924d6e62d400323c5b20041f929d2d40005142560702992d41bd2732702f40c051f2e55212d40005140040060116fa2142ff0f82d4000514084,
0x1df4252640001a80ef42533a14a1a80004ae0281927fe03d2c54ed2a61f01ec3692380005142a584c19600933913a2633fd26400f1580005141271582d42e52382f43060694fc30913407407650a4663001630bc4ae4ff4ad1e41270004657a519230900024d06a0806660c92da0be0c34483060005141d230924d24e06a1394fc13417e0760933062f40005142382f400400608106a08084c2142a400d04421f2380000be38d0c929a31500051423800400601013584c2147a72d500d21f044,
0x2e71280005147420740763000b00aa0ae49a50347c4a15111ad0ea0f31674622ea4ae4ad1941ed11a1233f01230005147c74fd41f6e61b451f5212de1b72991502bc07419335034734e0f312700051410c19302a02b26712707a07b0681ba3015607c72e53094661340720736ea50a30046a2a31630cb0bc0c34ae6d06c56c66ca6cc6ce44e07c0871580801b277123800613a01d1a842c04b1e41ad2344f219510d3593690fd1284f310c00051413779f0ba2641a84f112d1883691a800016a,
0x2ae02b1cb2674ae4ad44e4481791ba0005142381ba2b302b2da4240c00c90cb13a3b73a20db1ba00051483f2434210080c926e2380005140840de15019107961029b1581ba1a86116132ff74f0af0c249d15800034707e08234e1ad2c02d704e1ba0000d20d30cc7503a00c01580005144976e65651230de6492b515072b07929961015829b6136111a81d212812800025225324e01e1a80002ff74f0a50af31a15800007e1287501930c02ba2e604212800034734e0821ad2c02ba04e04504c,
0x21102f1d200002b02a2da1ba0002b32ba34734e1ad1580005145f65155172ba2bf02b12800051400100313455f29a50710c00051410c00a0020051387ad82d5b27c702e02d1965b406906a0681271281581d21ba2383470de83f33d4210d10e10e20ae3ba0de0005141230de1501910796101a861161374f2ff0af0c249d0de00034729b07f34e0e133d1230790de23800051413619324324e21b12300c01b0de26907929b1ba0005141581231ba1361933ff1580003471ba0be0c329b50e07f,
0x71377a802e3e613834e3471580f302b0523500702ff2c52b70c874f1ad3bd2437ec0ff0821b135b08200051482d02a00900a2ba2b340b26b05504201e01521923800051400400500663a4217a726b40f25925402a05574f01e0152b32363e004b04204e2bc0704062ad0821d20005145af02d1955b07ad34e3470ea0f33500702ff0c81d200400663a42126b25925419474f01e3bd3e02510ff0821b235b14f1b200051420f00b00942126b28c1943bd3ac1540b82542db0080150491b9218,
0x82d02e1b22ba2bc0462992e61b200002b1932bf34e3470460f32e63502991b20005140820d21360d30cc19339f0fa1b240b2ba2b300200513803904b4fc3ff2bc07074f3590820005145af02d1950285b07ad25424d51501b01051725655f3ff74f3592a00701b200051408200100200325424d00e1b219534e34714b08200050312840b24d0b074f02b02a0100135650842d95b304405280d2ff2b70c82930202197b803a01d5062610931b20005144fc5b21f91b21d22385b54212d95b6009,
0x25655120f0702ff00e0f82f400051400400601050221423c25408d00d1b72782d400051440c2a907500a07423d23d0002ae2a924807424800051400700800102b02a2142ae00051423813634e3470f30e10ea3503a42992a300024d25401001b4812562992380005140ac0ad0a92fe07f51b0824975606e656574f1b202d1950287ab5f623824d01001301b2562990702782ff0090a50a720f28700e08200051400700113663a20f34e34700b0170f327835029923800051412800a0051387ad,
0x82ae7a72b32ba04b0422bc2de29912700051407f07e2d40070080012ae7a73162d40001552483160005140020051387ad5b202e1f912712700051440b24d02b02a19357c3162d431c0703200744fd24319213933d2d40002172b555157d2ff57f3200002565ca61207431c0000c40c531607008d2f63160004c62ff07457f2b557d31600051402d1950287ab2a307f07e24824d23d57c02b02a2f47db0c40c505246e5042b807478b57d07057f3202f40005142d45604fd074075502217009,
0x400632a0012484fc24800051424d7a732a74255d2a923d0745607c729813432a00002b02a21423c00d27832a00051431100100324d27000d3290002d451b2d400051400200531132800051415824d2545150105172d42f42ba1933204f734734e14b2d40000d034734e0e132000002d0282d52f400001301b0c60b62702d40005140070080012ae1367a731113515802d1952d534734e0c60b60f30ea3a41580002b32ba50315804b0424f70b80c62de1580005145606e62f41272d4238007,
0x28c0c300410c07e00051407e08106a08072f5605b34fc0826660010020031340780c60c450a2981630741270ad0a92fe06a0005141270040061352787a751f00d52124e2de13902e1983382a43a41d41490c728d12700055f55b27000d24e01701a25527516c3064b036502a02c0bc2b47494ad1e41270005653090820000821273282d407e07f72f31624840b02b02a32a32931c0c80bb0902ff07e00051400400623332a0005140070080012ae7a74fc31631600051402d0282f40c60c4329,
0x51455f27327012751f16a1ba2da5212150271943882a41e62de3a01391811980d13380c73a428d1491d40000c10c330d12700051406a07a07b06851b5b35607c70820010020030720731271d408108066f2480c60b60c430655f2a52a07150462e606a0005140040062787a751f2de52130600002f02e2a52480005142541282f407b51502d0280c60c45172a12a002f02b1e62bb43405b1d40005141310ac0ad07e25412851502d0285172a002b55f1e663a12700051408180e7513030c6285,
0x24f16d00900427418100007307209b0874b130410f0cb4b00720002980870740761270c84b110f36736512f1270002731271ba10c2da2150730272d51e60b618112700051400400613551c7a71d40c60b60c427829816a0870744ac18151b52307330677102f5152a05172480002d539b1961d400051427855d00100d16a24d2514ac06916d5603c43643690c74ca30d2fe0bc1810005147a60800780c60b60c41d40040061353062787a702e19851f16a2a43a45211810c748c28d149080000,
0xde5b00860730850255658487a407c25649702f2dc42f0890c33030de0000800f90aa0ab2910de0002fe63a0892540800000520442b207e00002e02d41607c0002d92db02c0720005147f10d76a15405e10dd66869f76306a0005145af5b00250de51c06a07c06907d5605b34fc08200100200313450a1630720ac0ad0a92984694af74f07680e07e5031951f651106900008024855f1270c50c40721810bb0b22732700c016a2753c401a16d2740720005142fe4ad2ff0ad0b716b1090873c4,
0xf80f80003161814977a05650a074f1810000ac0ae30031600018118100052306906900006d0702562a40005141812a400631607308508407c08c5041810000f93060aa0ab2913160002fe74f08908425708c30600038855f2da0ab74f08412708c0f929b2570892a40000af0b15031ba29a28b02d0281e62480000720de55f3882da0ab74f0841270f929b08924d25722900d09102803d1612c00520442b740404c18100008608524125682800d08927d3030c312700051455d0040065af7a7,
0x3d40ea3310005140690010020031345af0ac0ae3160b15b01a131c0760920c30c90f92fe5652ff0de2840895b300925624d82601032c0002dc3a219732900002c84c1810005141810f831c0f90de0ae2868400bf08b0932ff25424d0ab57f57c01057d38855f2b52dc02d0de0000de0720de00007306b5b308231c00055d1810f90de31c38855f74f2fe2ff2da0845650890935b380c0e324d2290130282425030200b028d2860c80c33010de0000aa0ab29a29131c00049756056506b74f0f9,
0x7630d3020bc32c0005140f829800900479f7300bf30d27408b01f25432c0001814112d50270f80000de2a45605b350a08216374f0794af0a94694664ae1ee0de0005140de00913918132c4970f87a05650a074f0de0003292db0de0ab74f08432c33133208608525626008901a80e24b27e00e32c0002fe2ff08008922925424d02800d5032420b002030028d0c833200051413431c2fe2ff08008922925424d02802700d50340b2420b004419302042a28d0b80c80de1a11390c33a13af49c,
0x3010c53330005140be0bc2860091391813293330000722b70893030be1ba21522d2dc02f2b700074f3312fe08940b25424d1933204f734734e14b33200008608507c4162d519819234033b39b0f23310005335d63310843120722b70880893033020bc31200051425640b0520852b75d524d5cf5d12b700031208925640b08519324d32048f0c084030a0913120003020cb0ca3033120913120005140790733025320bc30308b24d40b52c02a19352e30a2b509133100066630974f07932c091,
0x13a1373a23c10cd0db34923800051466349723856574f0790735330a40a30a90ab5322871ea15952c01c1d952e21055f5b51915b60091812f505b7c301325425a08b1d90005142380a42730040061812e002b02a21423800051474f79e4fd0851358232380005141340de3124975602a466332c74f79e56708556a2fe2380890de0000a00a40a37a028706b0f932c0005142f433232c5d62a431231c0f95d53330760f80090043882722b55cf5d124d08b2b78403120000840932b7840333314,
0x3c10db0df34b31200051408607308506b7b707c3013002d54220cb0b00b100982828b0061d90005140de5b27c71f92a41d93123112d500402c84c0de00051426e74f2f508608506b07c26025631642208900982801a80e24b27e0113120002fe08925424d0100135b58165b62f50005140a90aa0ab30006b2f51a10b326e55f2dc42419613a3a23c10cd0db0df34b26e00051400400618126e4242692db02f02b01722d4fe04926e00051423855f00400624f1292f50005142dc42402c84c196,
0x2a21433300007308579e33100051431213433308607308531c0842560877b73013000cb2482f43313120005143330af0b10ad2485034520ae02d0283292dc13902b55f1e642f0100c024f1a13330002f45033320b90c22fd2a450a3091630794ac10910a10b16a36337e4fe11f08b1e23662a61e333300051432c1812d502702919232a39b27213933200051479f00432c0005144fc5b22a41f91d93123112d500402c84c3120005140af0b150302d1954222dc00913955f19732900626c0ae,
0x1930870d046a34e0c10e53a13360005145b23111f90042d518134200051413433233619621539b02b0d00d12bf2c53533591bb3370002d50292bf2dc03d0c12db3360004975602a466331232c18133506c06b2f62567a00880a00a226027c01d01c01424a3350005141b72852730a20a60068467a00fb7a725f2590760f92e002084802a21333500056556609b56807656a7a03120000de3124975602a46633330af5652850731b70de00051433132c1b71812852730a60060fb7a70f92e002b,
0x2c22db33707e2dc3560ab2bf0281950492b235725f25940502000d01728112800051400613a21a3591391c43a135700051450042f1393a11c435934b13a0f625c35b0880f60000470572b235600051402f02b55f19722d00619525f2593533591563370002a450a5b316308209b07656608713156856a4ac1097563c511f2c200051402c02d84c19621550300902b1930b04152c213a3a20ab8070c31a151c0ac51b07212807e0871280005143422f41343373322a433630919621509b39b02b,
0xac0ae1a10c04c42f01283a20ab2e93af1ae1280000cd0df3591280004154050490f60005140de3353360e81284fc5b22a426e1f93370f602c02e02d84c07c1965032c522d00906c0b01930528072ff2d90bf0de0005144222db2dc35600913907e2bf1950492b20f606b3162b042105a0f60003562ff2bf3570f60cc3af0db3b70ca0b051128527e1cd0c84ad2834ae1790f60005140c30bf42126b19405a36e84e2b013a3570933590ce3011c40c83bd35700025f25902036e000514134128,
0x1280002db22302f1973362220aa0ab3293c10cd0df0db34b2220002fe2ff74f0893350bf42126b01e0152512420111d20492222a805a22200007306c2a74160493360004240ab74f22306c06b08682831663a2110570472a822300042429b2ff0893350bf26b01e01524263a1d221104905722322300049847531a0b03b72f01ae33500051407006d06f31626c0ab0b174f26b2aa01519824133e13526e0007a725c2590e80172db0f602f19712807009241613131604963a21812800036e26b,
0x172220de0002e06630a50a107006d06f2fc7320a650319534e3500d60f31003b426e0001d907006d06f2232e00a12fc0a65031952a33500731982aa1d900031656507907329b80e28b2230005146632e056556607907356829b56a7a02fd0760a724f2f057c1d974f57f0a957d1291915b51395b63b722201601721025a28a05b08b14c4113471951d90004fe5b72220000ad74c1290135b54fe5b65b71d900051442234213912826e2220af0b11d950328b2dc3291950ae1973c10db0df34b,
0x6929b2db00b5af0ab5b047749b4ad5b20de5cf5da1f90755d92ab5d75d55d144a0b03360c34b267111b1fb3623360002f03b71ae3360005141e666600613a5b521b8284aa35e5b603819806c0ab1c48162ff3a10171344200ac0c84213bd1943350005140080011362ae7a725f2a92ab01e08826e0af0b145826e00026b0ae8402f03b705a1c526735e19726e00008409b1280005140de0070080011362ae1817a77c75b212849726e1d956556625c2590e856807656a31613163a5b57a85b6,
0x51408408c50446e13919249034700051412807408d08c26e33518150446e13919249026e0005140090044403350005145655b349726e02c02e02d18150300900400783f0b00af24555f22d0880222c50522862d984026e00051435750400913926e3365123471680b12db0521c43353a113426e0002ab2c902935700035e33f0d13360005b21f92ab2a905708833525f3573360d30cc35e3a11c433500051406c06b82826013501a33f0f624b15f19735d3570004864aa19734700051455d,
0x6190280291f961d61b40b2dc5b20890ab12729b12700051402b19384861d2dc6191f91920ab61b5b233d12708929b2b700051402c02d07c18150308e0830090040070b00af55f23808483f24556508808902249730329b2862da0c023800051474f07407529b57f5d62b557d57c24d15908b0fb2868402b72382380005140f802e07c19618108e08300432c33566307534213439b0d11923a24280bd0c131f0f80005143470742f608e5040090f84976633330082ae7a72e00f80000f82f40f8,
0xde26e0df09008d2f60df0005140f82381200740730752f672b29b08e50400913924f5120df1684971b756656856a4ac1571765b227a2221f90115b65b50df0003292dc1973c10df0db34d0df0005140845656c808c4975040091395121681270af0b10ad5033292dc19502813402b1975112ab3b81206c64ac3626c50b42b70ae4213bb1941200002f03c71fc2b70005142db1270082ae7a72ab2a908b0894af1fb3623691221270002b71272ab2a908b0894af1fb362369122127000514,
0x7430ab74f08481129b2ff08915723c42102b0ac0bf40b2327507a212000051483f00708c2f51570005144970a25657a007307974f07629b5d62b52915d55cf1595d112700051412013b0848114fd0041354900911276631b776812000042184079d1270005145b21200731f94223112e54fc00413502b4217a115584008b1200006630a232c7a041107612000006d06f0702f608d0f802d2bc1932ae3502540d001b33e24d0730f80005144227a821675249700402b0732232bc6e62a31950f8
]
private def chunks_g0_15 : List Nat := [
0xa612000051401b02100300b00c13b7761271953507500a12fc7320a62800f80005140df00300b00c13b7765b27c71f90f812812007006d06f08d12725919502d01b0213504227500a17727322820df0004152bc02b12700025f02125908c07450445d02c02d1965034153361200b00af02b5650ab49726d01e15e40b22b3a10880460cc2a88070578402d91200005144904fd1351200005140f81205044227a821649766300402b42f1361d908c08e2f60f800002c02d1965031200b00af127,
0x4213c70ca1200005144975600f866315784f79e12006b29900300b00c13b5b27761f97684fd1350f80000e61200281200006630760747a00a00b80b60ba7353010881570005144fd84f79e0040051350e606b09329950b48e46c1646816954ac8316862780c94b24711e30e60005030a27a02fd0760a812002702926732a2731200005146634fd84f56000606b4151b702f02b2e112000051408d07006d06f7725f60f82a400813612019541512702f0f800034e3506940f31000c60a43b2300,
0x3b80bd2b70005145034150b802f02b2fd4ac46c48e41622d68169506c01e83126e6862e14460bd4ad16e1dd4ff2910000bf0c226b26e00051400300b00c13b5b231177625f1f900413502150b25916408c1d95034150b802b4ac46c48e68169583168644626e0881272a906c1551d900051423883613b0c90c306c42176802c1202ab26e0004714b21e323800051400519502d25935721602b1972a93590888360831202e184026c4210c119426b3bd15e1d90000c68424202ff4ad055112111,
0x4ac25c0005142145072f541905a05506b2110120170f64237b70c125c2ee8441362850b82fd2780ca25c0002b736e7b70c426b34700002b02a2143350002e10c62b708c2ab25c06c06b2602ac2a72f504919735932977326301201e01184260d33300051413901a35d24b15f3290002141522f500025c1205074190100bd0174ad44a4ff4050b81dd4ac25c00019725c35925c0002594ae16f2b700025c2ab02b1202a901015616f0882b70b84ac46c1e02383f50c911326c4ad0bd25c00044a,
0x2fd6816950ca8312786863290005140c40c60b64ac48e2786816956868312f500051400406c06b24b25608826001a26308c2b736e7b70c40c628d22f00033702f02b19708c22d22f2ab2a919505a0883591c511306c06b2603292631130002f52e10c633312b4ad1121111133f61130001bb15642d3330008404340c62910c30bd4714b24ad29216e2f50003a039d0fd29100034733529108c1952ab2a925c08802f19733384026c4210c30c10554714b226b1f41ff0121703cf4dd42010b0b6,
0xc71d71631ca4e81d70004ae4ac1d74e84ed10a1d70005143091d91130280270291f919250332a4155b250b0b843e13400d1ca4ac48e51f52a52852752552147322f25c06c7cd41608819826034014a1130004ff4ad1d625c0000bd0be27539c14a22f0005144fd00400613518125f50b1642f525c2b700113400f08c22f1135074193290bd4ad16e4ff44a0b84ac46c1dd1130003290c30c12d63470bf1be2fd24a0b81c232900028c28d0b81704ac46c3ca1e33470005142872850b84ac48e,
0x51400600813a41f55f1343471953593530ff0fd10010b0c40c610c39f2730c11150004ae1111151143e73f713036236410b5113f20b80ea2643444662bf2c10f406c02d1c535a2c909110b0002c52bf05805523434700051432967c54e16367d55067e67f6804e85545573290005140d00d10cf1351633593533111d900100313416955f3e84dd1cc1661cd2342c52bf05832900025f2591561d90005140280270291f91925032c52e52672bf5b20b80580571342fc2fd22d0ca1931ba2d90c1,
0x900400713713a82d41f55f13436f4ae3001141113703262fd4ac0ca4ea2da2640bd2bf4f319581f35335910b0ff10b0000b80ba3263010bd08874a1fe3260005143700095af0b80ba5b028f3011280230930910882573700002fd2704ac0ca16a4ea37000041f7420c40c610c2734280c102e2d91e607e36f00025f25901f2b700018111525f25936e2372b70c40c60b628d2fd0c711500051441f00f01f00124a55f00d01750721a23782d07e22704c2d60c30ba2734ac0c61744ae237000,
0x4593740000c64ae30010b0b80ba4523011560884591fe56939f10b00051455d2fd4ac1345af0280ff0fd0ca11a3742915b039f2485010bd0de0c24fd1744260764251931de10b4f24ed72310b0001bb1df2b237400025f25936e23723700051410b00400613525f25936e0101154ae3001853624b11740ca24a32600f26e26c3350bd27e0b84fe1df47808836911d1e34ed2c00d31953533591d91d900028c2780b83260000c40c60b628d2fd0c711500051400c25f2590211110005141152b7,
0x1360f635034e4230ce1000c14e83ed50e10d10b0005140011342a45602a04896f56f26f46f310b0005143110011342a455f2a04896f56f26f46f30ff0005141130740761113291d71d93110011343370fd0091372b782d13a36f3004ae2370ff5032c52bf0b80581f04ac26441611a50a36406c0fd0001953533590ff10b0ff00051437042827300912d02e21a4b107e0ca0c22d923700051434718119523713a3533590ff0fd10b3742732fd2fc0c20ca39f0fd0000b80b645228c3001560ca,
0xff67c16367d67e67f68050a2a40013111351644e80ff0005146f60ff10d4fc3110702a400650869413602f3504151950ff0005140011345152a450a10b51c0c40b651b4ac51716a2a032655f00410d0005144664894ae6f56f16f46f26f310b0005140c64ae6f10ff00400613516f01218110b02f02b10d0011342a44664896f56f26f46f30ff0005144fc0702a441613619535034e0ce1006f24e86f36f46f547826e4ef13010d10f38710d00051450741510b1954fc2160702a4139017182,
0x933010c90ba10c4ac0be11a4ad10f0005014520b84ac11a11f1df3c54730ab10d0005b310b0826f60764523000b00ff00051408d0920873160e81315f60f80fd0ff0011342a42c25600fd0005147c75b22a40701f95b500807c5b620f0175b740521802f0ff00051400300b00c7c77767a807012702d0fd00051463a0040f80005140f80fd08d0920875f60ff00300b00c13b01b4fc5b23117760701f900412733519502d3502160d21360d375040c22509104e35a2d60ed0ba6270d3000514,
0x25f2b736e13027f4d915614b34b13000051413a1694dd1d700025f2b736e18527f3821791300000c40c627a29301825a01a82d2d907e35621521a22b0281270005031cd1955111130005140ff0c40c60b60a94ac10f50a2a016a3562782d95e95e70ff00051474206a10f0e82a45af3162fc3377a05b00b002550328c02d0280090041e682d07e2d910f00009306b4ad11a11b36610f0005144ae0ff6f110d10f6f63001310b05031954a15116f26f36f46f52c11f736111a11f3c50ff00006b,
0x36e0f826b0ab0015073371d900051467c16367d11367e0b00b867f1302fc68009350a1d906b1d71f00ab00400650726c3370011d70000ff5b21f95b55b622201301825126b01f1f000051425925a00613a1690ff5b21f95b55b622201a7a81961ce3ea1d90000f80ff5b21f95b55b622201301825127f01f1d700051400155f0ff0ff0000c40c91a11300004973121270005140ff1131630b00b850a2fc09306b0f91273010c910c0be0c328413041534713a1691371663e80ff0001951cd1d7,
0x51467110d0b850319502d02851140012101713936224233618516d1564e910d0004ac2fc11f06b3c73c84ad12410d0005b21f95b55b68160ff0177a824518101f0ff00026a01a0167a82431810880238402840ff0001110e81d70ff0ae1300e80005141d90ff7c75b21f95b55b61f025900855f10d0c60b60a94ac10f0ff00010d4ae10d00051407c2228165b70b80b60ba1ea21832706c02f0884052560081f00000130170187a826b07c01f06c25107c0005141340ff0ff000514004006259,
0x55d0692a90888402ee04c05a22621404902f2a722006c0174091d700011183d3354202a90550570882142dd21384004e01e42b7ce16d00051400100f10f2840b88405031130931954b05065111f71110005140ff00113455f10d10f0b850311328319502d8405110934b02c81f710d0002fd2fc0bf06b2840f910f0005145155172d87f210d1631130b82fd2fc0bf06b1060f900d0184ff04c2ee43607e10d00024210f4fe1850434ff1793823831061060004e91563360ee34633c0d110f000,
0x4ac5114001e00174fe1060002fc06b0931d90f92424fe01f02018127f2c91f00490f601d4172591631061060004ac4ad1e21e31093c93cf3691322590005141391683ea2370004362d905a1f000000d01825127f01f1d90000ab7f21ba02f1977a32911953591d70005140ae0ac0c910d0040061817a725f35716d0205150105172d81d700100f1d90b82fd2fc1f00bf06b60d4ff41904301740510d0000ab7f227902b04e0172251f00004580ab27c44a8400830882561d90004fc335423742,
0x2780b001a2fc09324715e39f1021943c243419825900082d2d907e35621522b21a0281d900051413916833615e3e939f18d0cf3765571d70004ac4ad4b211b10600051407c5155171060c60b60a90f81d70b02fc06b1d90f927a07c00051450328c02d0280094001d70005145b21f907c00401226b07c00007c5b58165b607c0005140011341d70f855f1060b80ba5032d819502d02840000913901727e3362422413fe15606c0430453b949a2b414f08845a1060001060b050311319502d028,
0x17d27a0001f02fc28a06b0930ab0c310627a00051416416325941902f02b1971cf7a31951cd4dd2640005141391683e32590000b00ae0aa50345811327e1950b14ac5111e01214fe3c51721f00002832840b01d700051455f10c1d90ab0091391813363572591d70b80ba54827e1c201d00e0f62d97170550f60001d70b050311327e0281954ac00d3fe5111e01d70002fc06b0930f92840c310654e16355055426400d2424fe1d71f007e35604922b1d700025127f1d72640001150c60b628c,
0x6800f64211371664ea10d0001941cc4ea0f600051410d67c07c0f65b21f91321814213571940554200c60b60a91f016367d1cc67e4ea67f68007c00026b1814214ac28c27817701535702a3e005a0550b03c53c908822c2fc1724ca06b25136918e1f000051400900400740055f82d02e2d921b07e1320005140011340f600400613518125f26400f27a0c60b60a91152781f04ac17716a2fc3c53cf3c90934ca1323690f60005141d727a0030b80ba54828c4580bd27e00d24a06b0934ad4b2,
0x83f24508802201f3048402840ca0e800009108c3010d30005141280d30fd5eb1270e808c0745195655b307c0b10af50345819513a4a707c00051407c13b00300b00c5b225f1f90211320ae0ac0c942026a83d16d00783f02208828484007c00016d77604602c02d2a82a721450305706c0b82dd4fe04e0144ff16d0007a82ab16d16d00013233542126b02c19401e2162ab19705542022b0c61953bd35915e13200051400400782d4002d902d84822b0460572a813200051467c16367d67e67f,
0xb10af0c91a15031135196c802d1955175112d702b1972a93b80886c68406c52ee3c71f71270005140010030fd1810ae0b10af1a15031135196c80281955175112d702b1972a93b80886c68406c52ee3c71f71180005141182fd0fd0ca0171a12fc43e4fe51909313551749348e2d81ac0fd0005140b81fe5031130880281953044fd5110ca13550b16f1183c711800051430930f0ca0bf1a12fc51906b5170fd2d80067ce7d07a746c0fd00024324543e0200890132520fd000514009004007,
0x8400880862a924d33501d11800010f1110b84592830bf1110005140e80fd1185650ae74c5b300c0060080ff1d510f0fd0005141183091d52fd0ca2fc10f0933115b21351f948e4932d646c1ac1180005140080012ae1367a72693110c113584446d50b8420881641183040b80ca2fc10631c11800045250302d1952ab3b53ae1206180831180005145151185b21f91270fd4fd2d62ae13550b16f1644ae3c85195171320ca2fd3040b408846d0fd0003c71fd1712ee5068400931320005140ae,
0x62d729d0ab11800050344f02d0bf2ab2a945905202042313200051455d0035af0821812565b006c24d0f901313201013055f2425190205172932d70bd8262ff11800051412711811100318125606c24d1321110005b30820820000ae0ca2fd1be0b830a5031930282a913200026a4fc1115b20ca1f92fd1180b81180005140080012ae1367a726a4202a901619604633d3fe1351270000880893031200001115b226a1f91180b82fd2fc0bf09331c28430301c08924d11100008450328302d,
0x8400ca5195172d72ee29b7094261d30001f01d32b41d300055d06902a4031870452d81f00003032fe08b57f57d2b92b42b805216d0005b23111f929b2d747423f2181320005140070080012ae7a75b211124f83b1b501b3115b529b5b64245b702f2181180004fc0740761ea3012d60881552bd2b404c1110005140840d30820e80fd1203e01115151180080012ae2677a72a902f8111552320fd00051455d1185b21f91320b82fd0ca0bf1302fc75050e50051909331c1cb02b33551724d106,
0x51452c57c52e16d02c02d2b516d0000741304520ca0b82fd1d30005145151181d30741303010ca08b2fd24d0b81fe57c50316d02d1180005141d301f00900425182d57c01301b26455f1320f925f2fe16d57f02d57d2b51d300023225f08b25f0000287d32b55032d80b80434fe26400023f1e621525f0000691fe0134fe1870452d823f00026130184001d5195172d82d723229b4260457b82212b604c2320000287092b522104323200051424f1b583b57c01b1f055f1811d308b304301,
0x2562fd08e0bf25450023f1fe00024f74206a1b501b1f025d08e30108b1fe5002fd0bf2210005140070080011b583b24f7a75b23115b501b29b5b64245b702f2181d30005141a80070080012ae13626974c7a74fc31142026a0c11358448428244ed1651804ad4b23c81e408b4751a80005141181d316d1a800700800124f74c7a731142026a2d601147401440302c05505b2b922104e1180000c91d52fd0ca0bf28428315901c00e0110af2681a80005143032fe08b53353216d24f1a800916d,
0x714ac25d26011b1886701a800006d0702211180005140fd0790731180d31a83032fe08b53322153208e1fe0070080012ae1361d37a732026945284229b0b88442fd0bf0fd00051424d25452c1fe52e1fe00051471d78b80464913b7a877b00422100051401301b01025608e1fe2b62b526404902d40300901f1e621c0521fe00002a19450040b0bf1952fd3490b814b4a11fe0005141a85151d31fe2211a800051400900401f82d25101301b1fe55f08b26123201c1fe00074255d06a24d1fe,
0x4a00b40914100002802702919232a48e49344343e14a1a80005140070082ae1367a74fd84413515500006d06f08d7453163003010a60865032a31951410005140fd1410d309208708d3163010861a80070080012ae7a74fc1551112a90fd00051424d25401001b3112a413450a1636f610b1a80005140840790731187c700100313450a1631a85156f610b09051971d64925d18351708b0041372d84b25637542d76940bd1064ad1412921410001a808b2212540901a80003033014b21d5090,
0x70080012ae13624f7a75b21591a208b50e7271654ac11d11c3c836311a0fd0003043030a774c8440d00cf82c3491a20001b583b15a5b55b62220b80a06e611328f08b4ad4b217d15900010f15a2850b80a628715900e0110135b22221f95b55b610f00001b02125115a0007fa2fd0ca10f2845b21590111f915a1a230316d08b25422108e10f0005144262734fd5af02b02a00300b5b021715a07915a0005141410d366315756579e84f5673312990931be56a1551a84fd46c4710e66fa043,
0x47247f1ab1bd0005024441941c81bd00015a1d31bd4441b516d0005147c729813415900014115916d15a1bd4441b514100051401f00900413725182d55f4944722da83329b0bd0be1bd1bd0005145034541951374a31a200051416d00900413782d5104721661b61874ac3c82d81e316d00024f44401400d26a16d0005140070011d345426a0b80164441590000c60b651c3302fd0c73032fe16d08b0a908e2d41410000a70a32ff10f0005140c40c90fd4975601410840730791181b766310f,
0x2d0c375228b7780e60000e608706f0706e67322fc0a650311344a1954ac4ad5111721e04fe0e60005141b766315756515556756a2fd1180040061357a70e600300b13b7767680e60005144fd5515b40035b21180005140841a20790730b81be1410071375600a65101181661b62fd1bd6633c71860fb28415a0fb00051400900400713715982d4941184722fd1bd16d1418331870be4201ba2da2151e602914100050244424f19449414434a3490f11be0005141bd0c70090041374a482d494,
0x32624b2774fe0c601c0bd27e0b050b48e1641714ac2380c38470893671e211f11c17041a4ae19808c3400ed0f21604f635c0ef16d0005140b80b60ba5030d345a32d02d02815500613528b8360bd27e01401c24b15700082840015500051400900400783082d00379026024155f0890140232da1182650b60ba0183031d51410001182fc0b10ab0b012027c0c31180004fd02819241648e19814a3401180000fd4975600e607308606b06c56579e56708708d56a7cd2fc30e0a60c6503321301,
0x50b48e22f1d61ca4ad1be00029b24829a2da2fe82d0aa0a901728a1c80005145b24213117a829b1941f913901701a26c25a13a29a08c3ab0cd0d834d2ab3bb34c1c40af1494231be00051400800101526c31126b0b11bd00024d00d0134212543e008c15700051408b0913e042100100d24d14100051407308608531c1411572fc1bd82882d82e83000379026024155f0142da1181180005140061357a783626016d0141a20b00aa27e1bd00051450b48e1646816954ac6868311a2000514444,
0x51408000342110d2324ac08808929b23850b0be22108000024d01b02c3e025475208e23200032618174255d0820bd22150b29b0b108908008c23d3e00442d90800005141644ac4ad16e1dd4ff2210005141c81be43e2224fe2412170700011d31be0005b21f95b55b62170005140f91342481d31fe2d904904440b1d300002a0273ff1fe00027729a1d60001200893152fe1d30001411bd2a41be1570891be00051400300b42182d1c800051418155f1be00d0f91341c84fd0280271922262da,
0x19200313400d2da50b48e22f1ca25c0f900083f24d09108c01401325a15700051408906d29b1ba2da56355f21500c15a26974c0a92fe0f90005141be1350067a70801411a21d215708708929b1ba28b26c0b00af0f913400d2152fe0a928a01722e22504c2ad05a2da19739d29114633c08000051400601500126b26c0b11d20005144fe2770800012ae42110d02c4ac2322a909108c23d0ab0b14ad1d211b11a1e038908000074206a8472380c323d00008408808929b23850b0be221232000,
0x16355050a0f615a5542a44261be1930450441cb0d00cf3204ea08b1e02514ff0422c05011cd0202351981d03f41e00001e025a01d2331cd12d23f17d1e000038938f12d12d0001e001d2331cd23f17917d3891e000050d50e3827230e106312d4d97420d023f00026141b0201e00004e85571be0001921ca4e815a0005140010091373882da29b2700c60bd0f91631664ea1570004ad4ae4ac11a0f900051408208000900400782d0f92224fe43e2170032a41d30800005141570f94fd311029,
0x4ea13414600024d25401312d0001c855f12d12631108b00d24d1260001ea80e0c628c12d00051431113400d24d0872512fd1260bc3011200c71260004ff2fe0c70c20f954e16355015a0f65544261be1931cb0d00d10cf4ea10514625a50104b2341cd12d23f1261781e43ea50c4d90ee1260005142481cd2331693ea14650c1744e90e115634b1460001460f235414600024812d11b12650c3ea1460f235424800023f2480005142224fe21700313455f1571d627829b0c60bd2fe0f90c154e,
0x4e812d0003033010c71580005140060012ae13601526c10d26b1560c10bd84412d00051400608b0930911417a712d2fc0011d22ae10d1580f91110bc1110005144fe27755d08029b14608b0911e01584740012ae1114780c314600024d2540101e000051414615622116310d4e81341460004ac4ad11a11b3661560005140bc0bd3032d63260c104500300b2e17761460005141260070011bd2172221260005141e012d12608b0871372fd1460bc3011200c71260005142fe0c70f916316610d,
0x7c0002a93e08478480b42d91a100029b0b10892a93e08482d91460005144004fd1c81c28163fe2170011d314100051400900440012d0005143274521a14a16f64ae08b0936f182a6f26f36f46f52d81110090040071e683f20f24d1931ea30a1110005141111260121e026b0011110005141c83114fd28c00113474f0bd29a28b1260001ea0aa2a914163a0453fe1110005140800740760792fc1260040061357a714611112d29b80e28b08000051412d1e00872fd1580bc15616310d164134
]
private def chunks_g0_16 : List Nat := [
0x7408c84824521b01f02200c28428a83d0c31061070000a90c64ad2e61721dd4ff0fd00051408001952651f0df52552108d07408c2a824501f0e60b60b726d0fb0004200550572d90b10b40af1ba81521b0e60000844a36490750b80b908e45b0df0005147425b781621807410707513b72b7545100a90b30901b672c0800005140df07c0fd0fb0e61180800b80b60ba5031130d302d02819551111108d07412d14100613528b14650b2d61a111708b08936336816e1e72924090bd00b1c2326,
0xb326d8141c00fb0000b60b726d1110005141230760a90ad0b674f26d0195b721800c24a40502302202b21024c04e0872b310700051474255d0690841284a307c0790b80057ad29b02e1ba74321b0fb00051455d06a0690930910886e65af24e2432575b007412300e0253160a910d4ad17a36536111a0df0000fb0fd0800190df07408c08883f0800004ac2221755110b02fc0934722b53494941a60fd0000fb2224ac0191755110af0b026d2d92fc0fd06f1074722b53494941a60fb000514,
0xaf0b826d1180002fc22206f0192fd0bf0fd2131131238481174202ed0130af26d0c90d326f25301602121b0fd0000460572a81170000841282b507929b25010701421011300051400702e1370fd0841283491912c307929b1072100230142862520c908e2d83011ad08b34e7500fd00004c04a04e2e71070001230930fb28428601f0c92450d30fd0000230222470fb00051442110d0071370800fb4ac0fd2221560a90ab4ae1ba17421b26900c08000020f0fb3880df1078160191113010ba,
0x14100713717a0848160df51f5212a70700fb84028428601f0130c92530d30800005141233491281502b564907961029b17a5b721800c7434240c90b819704e3b82d81ad17a0005140191185111671753621910b417a08b7b48152d721b1ad1933b517a00074f4af61312f6114ae25208e1910008000b475017a0005141410ae1231282b57c307961001929b1b525026901461100c00826a80161321b0c980719314100051408481651f0195211182132a70708481172ed8408010df016141000,
0x1b72fd1282e12de42807902b19304413b23c5053a71370c734982c06f0005141671754ac1070005650fd10712307607451c0a90ad7ac51b74f1b20fd00051421755d12822247e47250207c0790190af1374a45054941ab1070005140ac0ae1231281502b564911307966300729b10721001402325228608e0c930108b50032175050e0af1cb5054af1e90fd00055d0694970a10a26e656a0a006d7862ff49a10f1b72ef2f31930c53b582c0f33a75685660df0005143110800ac0ae0fd526525,
0x195211181112a707407331647c4a11314212ea1ad1373b006f0005145b78162182af5af07307131600c5b01c824a40502202b24c2bc0871070005655665680fd0005144fd3110730a00a10a25114831670a80df5b72182b100c40502b2bc2e808804c2c60df00051420f55b51f02c1751075213612a72b118a0740df04c1fd2ea2e82eb3162ae1fc2723cb0ba0df0002102c60160910882570df0002fc2221075110a60b03280800005140800df4972220191070fd5114fd0a62fc06f076663,
0x42110719429b26c00813a29a3bb0cd1070000732b040513105b27e21001d10700051451f5210800842a702e20f0098280910887cd2a933508000074255d07107307710e31613180e0df08020f02d08000051400b00901a4211bd21005b55f2b00df00051482d20f4212ea02e0075cf2b15d104c07c21002308001901827c2550b40883030800001112620d30800000ba0b527d07c00051407c00a0020051387ad7c75b221782d02e02d1961f906f06b06c08064952656a5250df0fd49710751f,
0x8c2450ff0191182138481172ed42080102101621b0ff0005144fc42102e18100c23c02174c83d4202fe2ff0461172a721382601508984b0ff00006c5d308008000051400b00900a18110751f01a0175212100df06c5d30800df00010e0770df0840ae0ac31608d08c5480ff4850b304c4770df0000df4211bd0891fe0df00051429b80e10e42126c1bd19413a29a3bb0cd10e0005140ac7fd28828300810e0005b781621818107702f80e10707107429b2492dc07008e0b6132107000514316,
0xcd1380191110e601f0132450d30b307c0220000910882430ff0000cd1110ad0182d984811722b0cd0000cd01f0132450d30b307c0cd0004201d51172d90cd00029b80e2f21973a03bb0cd0750005140ae0ac3160ff00707508408d08c0e82450ba0b502228602200007507429b3022af08e1070190181d507500051426225202301326a2690ba0b313a3c149b14c1070005140ff07507480e29b3022af1b52690b408e42000c00813a1812841380193b82132501b935c34c14c0ff00008408d,
0x10723001e02f2aa06d08924c0df0000272a702f19840533b08608934033e0ed10e00022422d22b04b10700042030004705708d2a80e60007764222aa0b60ba06d0d34202ab0550df00007707107380e25b27e0110cd00051421741f0df82d7a802e19602d0225b781621807700c80e0cd06c0710732b131613124a4212ea02304c21002200051408029b0ae0ac31642426930251902b5150b45172ed0cd0005140754211370800005140805755725730224210071370750770842a70ff0702a8,
0x13601680129050e17f1651733cb3611fd11100002c2d50b60ba0d33012d608805b2bd1130005140df51f52111307707107380e31613127e0cd0130df0002a708402f19877621442433b0171940b12110552a808708d56433e31639f0ec1130000df3160ae0ac07108408c08d10e21402f2aa2a70888408362ac24b23404301104921301274c83d30242b08901e24c0df0003e002c0882ab84005505a2ee10e00051426c4210ab0b102c63a26b0cd0840df00b24b01127e0b880e07210e049047,
0x5a31330442001001226e2ee0ca26c27e0bd0df0004fc21442102f2aa2a706d0888402ac7a10c93044b22380ca3611711fd50611700007107312811321442102f19711124a0111170b60ba1303010d32d60ca0881182be1c635d3553440ee1110003aa39c7361180007a12f40b52262d604e11700051411125b51f0115211172b10b67a12f40b52262d604c1110003000cb2d626a04e01a01622622502d11700051455d0690170100121113000cb0ca0d33012d608804e22602d2f42252bd0b8,
0x1401621622504e1230001232bd13007008e5692ff12f8420b484475012300051416364c1644e864e75e64f1320004ae4af4b112f12f0005142be24977600b1300005145af06d08b8400b85b03042830250ca1365068440111b70bd2502d64ff01e04340612300010d26c11107711751083b1f44203c81ed1110001130741170005140840d31132a908d0882ab30405542001001227e26e0bd2e128c77600b11100051406c0df11108450b16411702c1132d508c08d0b60ba0b82a92ab088055,
0x1701040922602d0cc00051455d0695af0b60b70b20c53a35b01d42fe2ff06f0cc0ce07708707033e0cc0005140d30db01001222621302d04940922000b1410002690db08d07414150b0883048400ca2e14b00bd1124ad0db0005142a912718140700b0112571410005143010882b419602d1812260030114390e313617e3513480db0db0001280842d607783b12321442104e3a32b640842026a0470144031230000ba0b57a113000019402c2d50b65480ba0b82694202d605505b1111231c2,
0x4e2d80ba0b50b331b44b2ee0881392ad4a933f1c50e600051422604902d40900b01722011300026974c83d2ff0e629b0bf2131130ba0b854828301612701e08924c0e60005142db18100b44b45c01111300002c11108c0d33003160ba0b50b30b010d2e94ad27e4ae1791e44201110000db26c0b129b0ab07763a3e042006d0552ab1110000ae31608d07410e0db0001302d61321230cc19402c1171132d550b08d08c0b60b83e02ab11108877c3040ca0cc0004212140cc02f04e0d31410db,
0x892ff25b0c801100f28d10724c0491492a833c1c40df00040a2550570470112a84ff07004b2a70cc0005144fc5b206e1f90220040050061353350df0cc0e60ac0b60a90ad10d42163a2fe4ad02c07742208400b11108c0911230b54b212411b3610220005142e95da5cf1230b027e0115d125b5d50895d77504985d91230002f04b01e51230002a906d2ab2ff05a0c848528c0b01110000e608407783b29b2690e60005141114213161352140ae51908d07408c02f0e6515010012517213113,
0x890490471528530d30b00b52ed0e60005142da26774255d06a08213406d5750b129b0ab57327f2d908957200e04404924a21a43213a1390b08023005061ab08c3463442ab1c50df0005145260b60b70ac0a95252db2fe0770840cc80d55f21a2292ff1390890c83a135628d0df52104951f22b2420200cc0003fe2a81c414934633c0d10df00051463a0061350df0cc08d08c2a95042ab0891393a13361c40cc0000cc06d0892ff25b0c80114344ff02f04b4100cc00011119408c39f0cc06d,
0x7780e29b28828b83b3160740e600051455f21b21a1390df0e61d50773022fe0aa0df0003ff08480d0880e611108c0d35010ba0b50b304b2e90e60002ab0582d742d7f21460b52c82d804c4ff47700e00d54824a01d11100084031642d08c0582ab0e60005145150170df0ae3165195172d729b0ab07708f2ff0843ff2420bf08c08900f2ee2ab24a33613a1c535d0df0000df07780e29b28b29a0df0003ff3fe82580d0842420200df0e60ba0d32ab1520581462d70df0002dc0b129b2db,
0xb30b027e1230001d511308c0d33000b50b02831130002a90872ab1132db2d90ba0b805a0551202d82882c822c0ab04e00e4ff11300005742d22b0b50491202d81111130aa0ab28832f0b81130004774ff54800e00d01d24a11300004e04c2b01110000ae31651908c08d0db2a92ab0888407ce1111d542d2830570b82db0db00051418150051501208205c51755b1111132ee08927c0b842f1393364a91c51110007f20b302f2d823504e11311300025280e29b42e0172d702f235220049111,
0x4486710b50db00063a80d2ff0c828d0200182420df0005140cc7a70280270290060df0ac0a90ad2d92fe03d07722b80d2ff0c828d0200182420cc0005140e60df5151071d522b01d03d5482db0df0004325020db0b008c3000e600051474255d0695af0ae3165b051906f5172d70ab29b07708f0842ff08c0bf42e2ee0b803a4770df00043229a0b00b80ab48547703a0db0005140cc0df0060e60840db1130101241230aa0ab0b32a928b0b90b812032f0cc00027e63a0b912400008c0d3300,
0x13a0d51d50e63020770d500051480d08408c0e68400880ff33d1390e60002831d70b800e4857180e60005145155172d70b10ab29b07708f0842ff08c0bf7f80893572c807e0e67182db0d50b83b53ae14b0d500035d33f1c50e60005022da0b129b2d90770520440df2a80287a70e60df00008707008d80d0ab2583163000110b027e0df0005140ac0a90ad5022fe2d90770440df0db84808707080d2a713519833e0db0005147a70281920064320db80d0b008c07e8130892554d200e1cb1e9,
0xe00d24b0df00051400601028b27e0ab0db0000d510e2a908884015501201027c7f202f7a42350d500051412d84802b02a1932d77f20b12db0ba0cc13501201023527c19884033e0880d50004002411c20cc0005140cc02b02a1930db0df0ae3165190d51245155172d70b10ab29b07708f8482ff1132db0bf27c0ba28500d0101893fe08f0005140e674206a19307708f08484808c1132838400bf0882ff0ab28800613a8341240000b90b82db1130001d53020e60005140287a719232a,
0x2f1070492a805840a41008912700082880d21a8481240007a702971803d7cd48508908c2c11230001230ae31608d08c1130d50287a70270297182342267cd4852c812c0ba1200b10d50005141240ae3165150d55195170d50005142830b58400bf0cc08800625828800f0ab2801240005140b811380e4855047181398482ab8022a91c40893361130005141241230b811380e0b048550430071813908d8484a92ab2a91c508933612300027e0ab29a28b12400007707107380e31613127e10e,
0x10e11307c07e2c122503a07c00000d0df24206c01f29b2551d908911300019621507e10e08c07c00d0df24206c01f29b25508910e00007c0ff1203012550b601f28124201807c00083f24533f08915e26210e00051400900484821a2150d500074255d06a0690ae0ac3168402fc08c2860e80ba08f00051418108f06c0df10e0840d50ac0a90ad0b627e07227f80e0b01237a412419811308780d2a913519333e0720005147a408c09119812400613501234033b1270ed08733e1240007a4848,
0xbe0b20bd3c827518808f0000b40b928527c0bd07c0005140fd5b307200900413738855f07c07780e08f0752da0d50b10ab29b2d974f06c05204409b07e2b008725802300f21c21e02d04c2ea0720001e62150d50005140ae0ac3163020e65190b15152d751708f0000280750ae0ac3163020740710b17d32d70750000752da0710730b10ab2d92ea03d03a2c107500080d0840ff0fb08f2da0b10ab2d939f0d502803d19207c10e24550401f0b60b843007c00051474213419208c13739f,
0x5221850501812700007c3023030ca0f02fe08b25825708e1232550d52d60f701f4290525052b601804c4041240007d346607012f16315a1230001592da08f0700df07c31d32b0bd08f0001130743000d330108825700e00f0f024e2da07307c2d912302803d1257d01112242280521130000d509b10e05204407e1132d60870d311125700e00f22a22802d1230000b73030910882570236872750c81130000ba0b532c10e00051409b5100731661b608f74f4ad4990b71d507c16b14b4e908f,
0x452d80e700051406f00900410e13738855f1130e707312708f12457c00e00d0df1230b40b91d528501f12d0287d342e2d72d80450bd40404c2b60522eb4060ca09030008f0002d60d504521940405204c2b612d0002fe30230357f0ca08b57d2572b608e1232550d501f0524291230000b20b72fe1270005141242d75b91877d31272d60d50b41d519301f5bb5bd3003010ca08b42950e1cb1ec68b12400051474206a3022fe3030ca0f05af0a308b2582575b008e0253112550d501f429058,
0x2d71980bd27501d83204340301a1b524e10750111319308e1603520e70002d52d60b81260ca12302a05b38821b40d2bd1c200e24983208e04b2bb12300012321a1c24031870432d72b64080bd04927523301d1230005141811f01930451c21b500d28983224e04c11312300f08e21c5010584282340bd19528e13a3b83be1bb1230002b104b12c1984300bd3521951603bf12300025525808e1130005145af0b40b91d55b01b50980e71284262d50950ba1f00e70000280277d342e3324030ba,
0x2260492d90ca4290582d70bd3bf1c61ac34512600051421921f05813a2d735d0bd1c63bf1250002a53391971240000297182a50df06c1230002b42bd04c1070005141280731270e700613583b1327a713039c0e61d52d52d62fe3030b854808b2880bd28c0ca82b10702a19405b1f440d00e8321b11e74d70e60001071c22494031870450435012b408e10700010724940318704550140c08e10700000d17824e36111318f10700055f0e72fe3020b330308b1230280271927d37a723412539c,
0x1a112b00025812408512400000e00f27e28027c0bf12600051425825706c1391241240000ba0b52f43321250005140d312602b1932a52c806c1230df2582d62d500f04c0450b812c22612d19500613a12522a12f4280bd12b2d72da1bb0ca3be1230001980583522d71c60bd3bf12f0005141c21392201251981250004194051c212d0005142bd40c5001231390b42d62d512404c0b806c1c224b0df40e00f22602f19812c19512600613540539c1c61ac34512600027e2800ca12c00012504c,
0x42600613583b01007408d08c07c08250b2ab31428b06e0ca77c07c00002b02a0452d707c00d0104033fe07411700051411712b0730860850890840cc0df3133030870061351321230bd1d531450b28b01216f0ca2653c71710cc0005141811280870880d33010740830cc0df3130061351321230bd4b25071971ff51312b00027e27c84012300012b06f12812d5002a91170b407712330211700002b02a0452a512312d06c3007cd07412d0005140730860850840822442a930113519308d1a7,
0x50413907c0004320e712d12b12400e7182c80730857cd0e700008409b07312d00008830107408324124633b34014a12b0005140e71170870883043018400ca51907428328550b5158135170bd2d70e700008409b0e70770e70000cc1932b42bd03a11700051417e30a13924e0cc0005142d62d50b80cc07c10719317e30a13924e07c00051407c1280870883043010744fd35700613550b77c0ca28b28c0bd12612324a00d07c00051418155d5af08b0895b030130306f5bd0b41d55bb5b9117,
0xc628324b01307c00006c29907200051402213400100200307207806e0820220005140721250e607c0b20b70b62f40e700900408f0820ff80d3144434fd0c819244150b06c1ca4b225c4ad17d0720005141812d50270291927a723432a39c39b1981390f250409130307708244350b33b01d1ca06c25c0e700007c0d307c00008407708f0e61810e600051407c08f83f00900408408280d24555f0e801f1d51201d907c00008f07708f00051418107c0280270291927a732a2341980e70b839b,
0x51407c00a0020051387ad5b227238802e02d1f90ba0b64261933ae3b50e10ea0f37680720a83450f50f40740d33c030108825715f4290521c52ca07c00051427c07c00b00c01b2830b70b612774f27207101125b07c0005142850720a807c0df1815b21f908f0ba2f62e00743351930067a81393a63af0d07230e107377712707c00008f0b70b656d3032e02e209105248408f0001477fa7a842618333519307401d30129021008850e1cb1ec4ae3cb18508f00051400410e32c0a2273687,
0x82b3cb68b0b117f2e442928010701106c24b0ef00051400b13b7762e10720a80e807112d3000e70ba0cb2e002c02d4320ea0002ff06d2be3524984751ae0e80005142e155d0690080010743010882be50e49c4781656d04ae6c56c66ca6cc6ce8422890161803cb68b17f2e442928004c01147524a0730e70000b70b612774f2e00711963a63af7230e60005145b27ab00513802c02e02d2173ae2672ef2e819707204e2100167c35b71b40742b12181ae13b35f3523450870ef14e33135508f,
0xe613528001e26515f3aa1c60f41603b24351950f30003523510d60ea00001001125b0e60005142fe1070f900800164a0c12e416364c28e28805a64e01e21464f1971cf75e23720f25201008f0000840f307707c00051456a5265250220a24975600a10a00fd06e56707707c0070080012ae1365b21f908f0e60ea1812e00ba0ef12d0f307029910f8440d082c3ae02200024925e0150f30005140d30070080747a71813003010a708850e49c4781656d04ae6c56c66ca6cc6ce289288016180,
0xef10e0fd2e02e210f0f374f0c128e09602f0582142bb05a0960005145082be2f600700800101e5af1817a705a2355b02d52aa21423409605f19719555d0693be0de1c41c507735f34f1000960005147a81b41390150162660915121681764ac10f00051410f1352be0f335234f0d61003a80f300051400102f0582142c105a10f0000c60c428c10e0000cb28c28b0c60c32e00fd0005140ef0cb28b0c350e4781654ae4ac1731df4fe0ef0000ef0d30ea2bd08f0730f37a81b41c20ef000514,
0x3aa3a50d31030f43583b20f10f10001201c53aa3a51c67462e30c61200002e22e40c61c63a91200003aa3a51c60f40f23483b207319526343516010f0000f302c02d1961c54323a83aa0c41c62f14350460164fe0fd0002e42df04a0f30007a81b402d01643504c1c62eb1c53aa3c00d00ef0000ae28b27e29b01b0cd7a882d02d4320de00007c18108d0960ae22356527e0770e62172220150162652662100910ea2bd14c05b4321953b23b01020960005140964fd2aa13519833e096000077,
0x5b1c64210ea0c40d30de00051400b13b7763522be1c60960005140ca26c0bd84426e0154fe27813b3a93a41ac08f0005144a07320a77a04970a606d07100a0051387ad77621782d02d2be2aa22207701501621004c04a2eb2ea2af0cb08f3520ea13b0912660710001c51c63c008f00051409600b13b7763522be2aa0770de08f0cb28b27e0c350e0e81650710734ac0e61731b40710005140ef1350fd1200f11c52e42df04c05b2eb0492132c401e08d0e70d328008f0e607308f00010f,
0x882ac41e0772ca1e236836718f0e800051400b7762be2b108883608f07411d4ae4ed1df16f42008f00044412d4944994491440960008360772ca3681e208f0005142d609608f0ca42102c05b2d507c00b77621604e0e712d06c2be2b10881e34b207c0004ff4ad16e11b1093cd0e700007c06c4ad11a11b3c82f50c70772fe07c00007c0de2bd0884b21e34fe46c01501607726607c0000d309108c2f51580770de0002fd06d07011809618134207c0de2bd0d30910c40c64b2326460178096
]
private def chunks_g0_17 : List Nat := [
0xc60e806c08f05b05a0f10740770734ae11f11a3671f24f37e14ea10a4ed16f17125b07c00046d0870882ad0f10005141321362ae4ac4ad84411a0c64ae07446c50b2210e800008f0e80f10740ef0774ae02f11f2be2b10881e336808f00046d46c48e50b1e31ac0870883693413400ce1000f12ab08c4ae1df16f4200f10000551f34204ea16f10a4f60f10004210e802f0ef46d50b1a20870882ad05521101216f4ae08c15208916d2660e80000740f94ae0732b02c11df0ef00041c2be2b1,
0x21b3ff02e0887ab21a15610627e28c13908c1720c833f2ab2222420582172d71340c34e93330e800002a1ba8480b12d90e30005140040050060db27e28b1720114fe24a2321dd0e308c3e01462ea02d07c0005140070080011362ae7c75b206e1f92fc07107c0aa0ae0b026c10d4210b14ac19402c26b0967ab01527e22221713501124a74f08f06c0704ad14611a11b09108c36607100051424b0038364210910883e008f00051441f1353281324ac07c0bc0cb26c4210c319402c7a1844096,
0x10d0f10d502b07c0005144ac0f406c0854fc13410c50a0b116a4af4694fe1e20850005141c855f0f14ac0f406c0854fc46a0020b127e4af46900d1e24fe0fd0002fe0f90ad0f400051416310d13450a0f606c2da29b0f10005140040050060db0cd28b29b0cd00051408206c0702ff0e307c16310d0020030d513427e0f600d43242a1d60490b12d907c0000e321521a0e80005140e34ad4ac11a10907c0e83ff0091e60d508882d02e02d0801560fb21b08908c00c26307c0005141c80e355f,
0x8d0855650770cd2170f12224ac0f45d307310f00b00c82d20f77602d2ea2f35cf5d11180fd2551740214ae2820c60f400027e33501950027f0c10ad4ae45317411800025855f0fd10f7ab27e1723c67343d61213c50b10ad47d4734ae1df10f00051418102c02d0192f22ea0b15cf27f5d110f00051400902382d20f21002d04a2ea1110fd0005145b254e16364c1f955064e64f75e55455725920f1961ce3e30f10005140020030df25828000f08500007c4a007c00007c0740770cd0850fd,
0x1770cd0000cd0770cd00051410f1340020030df27e0091370d53881ba0b12d90444fe16a4ea50a0e80740774af17711f26536518610f00080d0e80e800051421722210f4211c802c38855f7ab01a28c27e21052c17205b4ad53052e1188281fe08810f0000ef0740730c60c82c12ec05511800051400982d20f02e02d2ea2f35cf10f55f4012f20770b14af74f1770fd26510f00051400c10f0ff83610f0000770740805d30735d10fd25b17401f4ae0c60c87b110f0005147a00a756049706d,
0x6e5655b307c0005142fc0ae0aa0b007c0d00d10cf1353b03bb0e20b10cd5654975b30e821710d2220f40090ff38820f02e02d0e32ea00c13b10f3452a71a607c00007006c0b10fb15630626308c10f00080d21b0e30e300026b7420aa01910d27e4ac1721773c50f40005140020030e10e880d0091390e327e3ff0df06c29b08935535d08c0e800074f0747230cd00051407c0f40cd16310d0020031340df27e1371664ea07c0005144ac10f0040050060db0cd27e74c01108f00d17226b3c5,
0x1a21644ac08f0cb0ca2382fd0910880701a71932a92aa02e08f00027708f0a30bc4372d623806c63d0450430910882b408f00055d22106c30e08f0a684f3dd27e08d23d0e608608f00008f1710110e842133502c0f42d510f0c64ae11808f00016f1df42011800008d08c2ab2a905a0880892c823802f0c32ac60d10f00036711f1e236508d08c2ab2c705a0f40005144ac00313400f1811d40e884723d0c30912d62a90450e800008708824c08916d2663671700e80000825600e300007c078,
0xe840e18125877602f10f0110f44471180c15070734ad4071dd0e80003034af1e209111f4844ae0c61180001c20177db40a05810f0004fe2df01705840a0f400051400b13b7760f42be51f0e82df05a10f0c14af74f11f1770e64ae2810c40e800028e02140a2552880570c421317736718e1715f010f0000e85210c152528e52702152840a2883450461200e80004fe0e80c144607310609119b0f400030374f0910e640c12c02d04602122b0e80005140e34fd46c06e1350040050062fc50b,
0xc44ae0d330111f1741070864af4530c111b0005145af02b02a1933350455b02e523321f13416a2df1812f450a39c0520c40700d30ea2c71c60f40005140f44fe2df0e702b02a19333523313416a2f450a39c0c40700d30ef0ea1c60e700011b02c02d32a04e0e72260730e60e70002d50c44ae0d311f11a2bd3673c61fc11b00051474255d06a0690450431e304a64a5af5000e74b22d55b00bf0860910c406f0e62bd82b02222405b0c10494464532270180f40000a35600a6070085335500,
0x11b0002de1983a414a0ed0f21060912bd3511c610600010646006c10600051442100605b26c2bd0c10913030fa00002c2154210f40000a30a628b27e0c10e674f0e80005145af0cb0ca5b02fd06f0870e754e16364c16413255064e0a30a64a064f08575e3352595547765582be40e55913b5db0e81961ce3e30e700040c0d30c412074635f3520fa0e80004ac52a0e82d60e70f45001251e304a4b22d511b0910c410782b0730c14460e70004fe11b02e2152de0bd0bb4ae2691741250002d5,
0x2781983a70c14af28d1770bb0005145000e80f41322d54ac1060bc2d60fa00313439c0432773260bd04300000d16a50a0bb0de0431ac4073a406c6940430000bd0bb1200d31070bb0002de1983a414a0ed0f21120910de4602fd0700de0002bd3511c61120005141060c327729c16a0031344e850a1204ad11a11236510600007306c50740e02f1200005142d67ab0fa00600313439c1064fe2773260c111810600016a4e850a11b0c61062211ac06c3a46941060004ae0d30f912411f171367,
0x1774af0c700051413416a4e80de0000be3654ae1710c725b63a0be00017411f25b3671710be00051455d0e61ba0040055af02b02a2ae1930be0c342c7a75b007e50213006f2d915608f0c70ef4ae04c11f2a636806c11d2cb4ed04b16f5010bb00051404302b02a19333543323c2330de1341814ac0bb0bc0c350e11c11d10a1de3673684fe09100d27e4480a61244e81710430001321cb0e850e0de0004ac0bb0bd0de4fe1181de0c150e0bb00000d16a02827e0a62d54e80c611b0de000434,
0x5142ea43204e01913821001427f0c13bb3be0d21023520430005140040050061350e70430870882fd7a01581320bc4ac1560730e60bb0f42d50be00300b29c7767c74212252160c32e106c1941970c84ae02111f11a1743673685011330424f32b11ae1ad3550210004fe24c0210425010210005140be0054fe27732624a24c0c30c800f42b4ae4fc04211f06c50136736801218f2660be0005140c706a0be0de0054ae7a74fc29c11f17406c0c336850142b17804b04241e1110be0001150c7,
0x1f01400004321b02e21a7ab01a0170be0d20870882fd7a00c21583110bc0c310c74f04300025540a04b0580d20c30e70a70a62e22df10e1df4ae0d200031110c00d0734070e70000c727541f2d500f0c64294ae0c211f4af0d200051400b0090a70a62e21c210e0c70004260cb0bf2762fd08725510f00f0a641f0be00051400300b00c13b77606f3117a882d2140a76634a00a30a602d1970870bb2be0430cb0f31c50be0d00e23b20430003aa3a51c614a2100be00034535f3520ec0bb000,
0x51441f2580f00be20f7ab0c701a1391761c20522100c42130455121770913673681561fd0732b00be00004341f2582fc6870be20f7ab0c701a27e0522761722133c617718e3670430005141810f302402a0020190522130be00051423c68700b00c25525721677601f0d302d2f32740c60430005144265eb06f0435e90090d51e65e741f02e02d0a70a30a66634a00872be01468725525701f17409127636617801400051474206a2fc1370cb0c32ea2f204c1972103bb023014138255280,
0x13400d16a0c350a44827350e06c07311c1de3672b02df1eb3c611a1e54ae42c0c67690c70000a72e51ba0c32730c84ae44e1740be0000870882fd7a01562e51ba0730c32730c84ae0ef11f1743673685011781fd1df21d2b20580580000430870882fd1580430005140433112d62e513416a04550a0be1580910cc07306c2b00ea1c64eb11d1221fd3860430002fd07025800f2761784b24eb0911600ea0be0005140a70a30a65607a00700850430be00b23c68725525701b01f0d32820c4043,
0x1400002b0c84ae11f4af0c250075050e1de02b0005142712fd5af00f5b025525806f01f6f60704a018110b2d50c602b00051401402b02a1930430cb0bc0580be0c700300b00c2e520f7760a602d2f32f20c32720c64ae44e1740140005140c706f0a64a02580850cc21413a0e74ae0ef11f11a3673c61fc18e4290c70005140e77ab20f27e10e1391761724f54ad14c1440733440e700051402e02d1814282f200a0c60c32720e70005140fd00976907320f0f902e0c64280cc00051441f1ba,
0x4fb20d20a1cd3f82fb2040580005140582f807605f0740870880ba0c60c90c30b109e0bd2f920774255d06a0697a020a5af5b006f7ad3110772951342a620928327c0130df06c0f915716343215a1954261933ae3b514b05800020e20c2fa0580002032022012950430005144ac0142224fe21700200313455f27002b0870882fd7a01580ca0c80bc4ae0f90ef11f11a11e1df0733674af3684665010c211d13306c42624b0df02a19316c00f18f4f24ea24c2660d413713a3e942c1541ae355,
0x1812712760776dd2d501a0146db0c421a3cd0d31cb18f38738638512e0d40005140cc0856df1be0f66dd0cf2da6db4ea3cd1051041333cc3860910d33030c60c12730cd0007a00a30a60a70700850850000f110d0d00d10cf0a30a63bb3b00e20e10cd34f0c17500cc00056050a0c70000bc0cb0be0a65600a80720850720001be0f60cf2da4ea0c310475050e0be0005146df0870882fd7a01580ca50a1be0f60d00cf6dd2da4ea6db0c31661051043cc4261811930440452d9058202201295,
0xd400051450c01801501903d64a64b1661cc14a1495af33a3605b013b0d61980257a43ea3e94141691cf1081ee18d07421437c3f300f1331002554e006d0190000cd06d0882fd1580cd0005140cd55d06f00300b00c13b0cc3110f120f7760ca0a30a64a00d00f30bb0e23b21c52b12be2ca0440cd00051455f0cd0ca2fd0702580f00d40a60855b20f11b40d10cf0e716921433502c38821b7ab10f0cd0005b22373e81f920f1051963ea0e70005144fd41f74255d0691be3282fc00f06f6df,
0x320d20520455d06a0692960c75af5b002207c2fc01454e1665505540cd0cb0724ea06d7a002400051401a1394f920b20a20929701900001801a01750104b2b141e04c01800001826526600f21c05241a1981d03f401950c37c14a1334df01800017812139101900051421a0185af05c09f0bd64a54e0245015b055d2fc2fd3016df7a055020f04b5530ca0c35540df2342b107c27e27d1be1cd04c6dd0d42cb21d6db05707e21c0191781773911084fa2062083f84fb2090180002022014fb,
0xf02582570701132a27c701f0d54290520210005145024720091374948330a30f72da0190005140cb0bc01850247213749483301800019402c02a0961e601800051407c08f0770760742fc02101454e16364c55064e64f75e0c75540cd0cb0bc0180cc00308555f0be0140005146df06d0887a03113280f61be0030d00d10cf6dd55f3a04ea6db0c31661051043d24262731810c61930584fe00d12342c01804301902420a20929529620701800051420f7ab2f92f707707605f07409f64a001,
0x83b5023350ca2fd0702af2c418704922b0240007a802d0f50704a02fd3110800ca0240005140241340ce7c705800455f0190ae0ca2fd0210210005020ae0ca2fd07024925e04302b0cf0580005140240041355020ae0ca0431d12fd0700904a02a24661870572df02400024925e76a19802b0bb1021033aa04300055f0190ae0ca2fd0210240c707024925e41419802b0bb0cf1021033aa02400035834314902b0000241630240004ac1094ad0a331132816a4fe27002b249090024000514009,
0xe0554072df04204200051474206f38800b02b0490a65600854a03a31c724902b0002d641f05b00f40d04900027127601a02b0004445000965104941b50a30aa1cc2d61594ac05b1f410740d0241c838841f21b01a00d1980d225002b08e0240005141350112508391494f034a0eb02400002c02a08b1e602d0965100a30aa1cc2d64b21f402100051402402108b02d50200455f0190190005140ca2fd06d5607c746b1340c71634ac4b216a1e34fe02d00051400300b00c7c7776024004005,
0x841f953e0770785b253c7d32fc00200313453a0190180b029b0ae2f20180005140cb0bc5024721374948330190005140185024721371bc4940858332da0bd22f2700180005145af0ca5b02fd01806f0096872582571130700904a001f4662740c40180005141810435022344110010700904a019802f4660c40e43322dc2fe0c101800051401408412d09b0770782fc01801902a19402c0217ab1e60240ae0ca02b2fd00613583b04204300300b7762be05b05a2e40140000700907c7255749,
0x7707404201f07302a06c0df25802323422671804b2c101f0006870230f02752da0bd0c802c02300016315a0420004ae4ac11f0ef3671db16c4e802c0000c746a2a016303d4ac46910a0c150e75002a00051402a00904202c0911582fd6870701130c701f1632714ac16a01f00024e25700e0420000df25824e68709115802c00018123402a19802a00056008502b0001170910d308c0e415616315a02a0005140e31a880d84f1920ff09139c48e13933d0ed0240000780931a802100051412d,
0x43e50b48e0e316a06c4ea24611414a4e934034110002300015607443e50b00d25c02a0005140231370240740ef4ae02c11f3683671fd1db0de4fe24b1df06c2a102400043e0e30fb16a06c2654ea24617718836802400002323443e48e0e319806c34024614a02300051474255d06a0ef0030745af7184ae5b000d0df06f4fe06c4a01df46602300001f02b0cb0422da4ac0c343f27350075033207450e0c61de4ae44e4fe17401f00051400532a0210005141f95b20020031340210242fc02b,
0x8401801907908b02d0237d35024720241370a349483301800051402d0422da5024724ac4b21371e34941a92d802400029b0b00ae2f202300051401f0b00aa0ae2ea2f24325cf03a0b10091370235600857a006d01f00002302b2d90ff0824ac02480d0fb02a06c4ad1563061dd2b00230005141631664ea02b00025841c08902e07e22e02a0003032fe0c35d327c5d102400007707502300001f0870882fd7a00ca0422da4ac0231a807407715801f0005140c30bc27302a0c8024023077137,
0x8d51d0242d97af7ba03a01f00003f07e22b0240003ff01f0232d90442294fe2b008d00d01a2a042c04b04c21d01f0000ae02269981d73e1b30230000c90c032402200051450a5405e155254f0dd1390d13390210000920930b184829f2d97af0450ae04c2cc01f00051401455f5af5b002501806205f06424483f05e0671812a501900001412809501800051455b74255d06a06964a5af5b002506f0220710140281f90270291920215b200200313401807806e0e30140005142fc01f12d128,
0x40232452000f0ba51f44500f0005140142447f108a5417b006654202701f3170b10ab7af7bd6995cf04e04d29e0c35d021d05444801a3b30832780c84660280005140147f10b00aa13427e12652c00d53513d52d24a50d7af17b4b802700001f7b00283ff05329f0930272d92dd0ae02201f0000140b10ad30731756f08d51d31902702700051401400903b7be7af30730c56f60408d51d5be3190272d01450400c94322d90af0280000b00ae2832d90c202700001446a0b10ab01f6392a056f,
0x4e11e14fe17625719b13e02a49502902b00013c41d4fe1aa02b0000ae0ac39239641d0ee02a0000b00aa27e12600d24a0290005141350dd02800054f5a879736a6cd01f0005140140195375427f108a0d762f06205f06483f7901100670216bc1346bd01f62b62c62e00f0920930286fe29f00f00051401461961c61e62062162262336a36b12218b4e124741d13f0f234102800001402846a2a57150b105405956f08d51d00f02403e0272d200f0005140147903ff8482d306604f0270c32a8,
0x8d3393342a01b802b0005140142ce6995cf5f70c35d05d25f84485d45f95d75fa7dd02c0005140a30a60a727e52c00d52d4fe2cf04804f43202b00051401461a0285877b561958858a5890190005140145af0195b00040060251817a701806205f06429e05e05d25601800051401400f00400653a5875a402b5af1817a75b002501806205f06429e05e05d25600f0000147f108a5375420d75405e102853b5885a506205f06454f5895a679758a5a758b5a802b02b00029e01f50a36a09302b,
0x6392a056f08d51d02404300001430c0ba0b61401453076cf04200051401455c02d08a5af5b002509802d00001406205f06402383f5b356056530509c09e09d28c02d00001405e05d25602300051401401800f53754258d7f108a58e0d706205f06458f5405e183f0195ca24306702b54f59079771362162061e61c61929e0233ff00f0005140dd6151390d133902b00051454f59079771366866936a6cd09302b0ae3170b10ab0230230000147f102b54f3177970b10ab71902c71305107e73f,
0x27c5160a853531b0ba2d16060270005140140210a10a00a258e50028527e58f6320a852c53559063352d31b71363c0ba0b61d55c18383716a36970210000210493ff04529e0270b10ab02c7b022904408d0923fe2a071500d01a05642c21d1110210004653f983f02104254f0ae79702704500051408a0015410b00aa54227e00d3fe04504429f0270930270005140140430b00aa27e52c53513d52d50d03d4b828b17b0490000147af04103d2a056f08d51d02403d0000140420b10ab02c7bd,
0x27e0184480237d524454f50d0b00b553a5875a479781253b5885a50c87f35080230000140290450b10ab02c04963a5000c381d67104b60408d5be22b0482a81c41fb4d40290000147490566a004b00084804405108d2b040571500d13c42c27f4d17ed17704900030c28b0b80450000140ae0ac0223de4d111e1223c80430000145ca24306702b54f7970210ae0ac0270430450210003ff0450b10ab02c7b022908d0922a04b40221ee67104500051401483f7fa00b0a10a00a2515838500285,
0x2900001422b22d83818202003836c23618c04500004219a0b102c4d27bd07e1e90926710c30ba3240290005140140a10a250027c03552c53552d31b2cf0ba0b60a77fa1400230000140d74fc0a10a00a227c53531b0b602714724302100051401400100200354158c02d00f01854258d7f108a5370d706205f0645405e183f02100653a5875a402801953b5885a554f58f29e5895a679758e58a5a750a58b5a801f36a0930430290670867e10df7f30232a70b30b20aa04614500f000514014,
0x320362a822c19e0114d433c27e0d90b04d267112a02900003503119a2a808d09204b0b80b90b030c26b32402c0b505181d2b019c4a934f0ee15434423b15d04c00051427e52c52d2cf04b0060e604b0005142433fe00b01728c4390c804b00051401461961a61c24361e00b62062162262336a0290b027e28c52c53552d04964303519a6442cf4d20c864864764549828314b1824e30290005002b40b42ce6397bd26b03f0454323cf1f10490000290425000b102c0c36397bd26b03f671045,
0x24c08d09223b24a5150125163ee2bb0330367af23622804101c3fe2a921e04a0290000140a10a00a21a527e05800051426c0b126b01504e53a04c53b05500051411024100b04e0005140142a92aa5875a45885a57f304c0005140140210290675ca53a5875a453b5885a55895a658a5a758b5a84cc36a04c03119a2a733e19d0290002a92aa19d1f84d304c0000290a00aa0ab04202900051401402350a02904c5003ff0b50b40065875a463a5885a523b5895a660408d5be58a5a722b58b5a8,
0x3f904c04700051401403062462562662962a71366869f62166976362036a6a261e6a56a611061c00b6192a904706704e4011761f83720300000550470ab04700028b7dc0b023a3170930550000140b173f3390474d008d0550b07fb01e27f28d1a50a80c35c104700001427e28c1a50a80c35c105500023b33415304700001450a26c0550b106726b01501e24c4fe08d0920301990327af4e10471e23ee2bb4e423619c1c334403000051401402900854654705826c4fc0550b106726b01501e,
0x2400051401400653a5875a424053b5885a52a95895a658a5a758b5a87136bc6be6bf6c06c101f0930410470b10c363a73723b22b08d0486014fe3d71c20b005500028b3170b00470000aa0ab3170410005140140085465470304fc0470673fd0413f92a95875a45885a55895a658a5a758b5a801f5c20930550aa0ab31703000001400f1a505e27e0af27f63a01501e23b24c08d05500051461903b04161a7af05504100051401404761961a11061c82861e0936207727326217137d5047000
]
private def chunks_g0_18 : List Nat := [
0x36a0650b027e52c53552d2b42ce03f4320451f13cf04500002c67103f04506500051401426c4b80063ff61961c61e62062162262305b0933170b027e53517b50d0d814d49605b00036b23a19005b00051401408a5420aa0ab0a906205f54143c30700656f60451d5be3ff22b2d00400550005140140a50553ff61961c61e6206217136bc6be6bf6c06c10390ab04131909203d00001402405f31908d4c05c10657bd6392a003900051401403d0b15cf03903b5d02a027e56f08d51d0b002402c,
0xb00af2cc19c34f39272604b00071373f7233343940e506900024023b0170650005143f929e0067c43fd29f0510930410470b102c7af0b05cf27e5d00470005140145ca53a5875a453b5885a55895a658a5a758b5a871305536a4fc29e6cd0937327727d505b00003119a2a733e19d05500051401450003d0675ca53a04c53b03d00051401403d4fc50a05505b0b10c326b0453ff00663a23b6045be22b03203622c2cc0110b027e03d0005140147bd63961961a61c11061e00b620621622623,
0x7ba2cc2a904602a0005140140303f929e0065a45a55a65a701f0930221451406cf23b03900051401461961a61c11061e62062162262336a0290930220431453170416390b103000023a36b18b02900051401402903003d05b06704761961a61c11061e00b62062162271362336a04b4fc0240410a409327823a01a0240000390240a70a831727809301a23a02400003119a4fe33d1761484e104b0005140470350312a84fe08d09206504100611004b01750a0697010ad04700001471904b19a,
0x5140140476c103d6c00065875a45885a55895a658a5a758b5a871336a6bc0436be0936bf36b43c3df1220b10c04d10d972649c68856f60451d5be03d00011003d04b03d0005145f10350315f23fe2a801708d7fa43904b00002a11003d0350312cd2a80bf08d0923220470005140143ff00803d71971366866936a02909302214514023b6cf03d00043c3df0b10c00220c90934b631b23a02982808318b74a36d03d0005140140065875a42405885a55895a658a5a758b5a871302a36a19c04b,
0x5b001a0005140140170dd02811002b1390675ca8281360930863513480e201700051401454f7970240ae0ac02a06701a01758704c5885f15895f258a05b14758b02150a0550170005141105ca04e3f900b54651f0174015475200382a92a805608d5010170005140fe7cd61961a1105ca82804e00b01509301a01702274c26a1452946390a401a00003003902a02a00051403d0ab02a11004331709323a01a4fe4460310083ff02a00051404b0a03ff43c00804300051400602a0a043c02a000,
0x51401401a01808459a06206459b60359c6db6dc33d33e1c102400051401401a0180840071360620640e932051e23e0d008d0e20e13500ea02113b1b00934ff47524614f35b1c94022cf01e0a526e0210000aa0ab0a93ba02100051401401a5af0185b00255b21f902105e05c5617cd06483f3e002401800001a3352142aa02f02400051401401a7c73f955c0040050060843350620642a918102e00b2aa24006702100051400100200302d01801800051401405f06006108a8460da5af025,
0x4d7723fe3b30160b12121af05908642c32e0ae02202f00001401a01808454d05c0ad0b606431b06b3b33240c80b032302e00001401a08405c0680640210240256e602a0b60a931b02500001401a01808442054d06283847802a00051401401a0183f908454d52905c0645c90250ae0ac1454780220c908d6ad07f09331b0a438d3230af02a00b00a24645e01c01e25102500001401a01808a06424545b01e02a00051401401a01808454d0070626ab0b10ab47531a1a50b027f2cc7ee7ed025,
0x83f04b00001401a01801501e08a3fe24206204808d2ba04700001401a01808403002a2ee54d05c06447883f56f51d21104d47506b7720222cf42c05a04300051401401a01808454d05c0aa0a95790644782d002a09209306b56f51d82821124504d2b30482a84fe0162120396d11736d250e84a3921511c635b03d0000187f13c37921f71fd38f03900001814554d03000001802f54d0aa0a90b314502f00051401401a01808454d00705c0641a502e47802a56f08d51d6e67d10a221106b048,
0x65224165301621024605908668903d0130ab0414a74aa0b800a00001401a01808402f0620137780ac42128d7720c62cf3b41c90130000b10af4a703d00051401401a0180130842ce7f171006206470f7cd02283f70e6712143e81fa01300001401a01808406206483f42c4210137725012cf08d1c935e0130000b00ae3b002f00051401401a01854d54f02400705c02f03d1a504b02a47804356f51d0b00ae0a721147927e04d04800a42c4fe7cb05900a00001401a0180ad0ac08a27f062064,
0x1e01600051401401a0184fd01300705c08a6282aa0642a905600a6240380346256260162cf02126c0b126b01501e0472190680482b300a00001401a01808405c0ae0ac0bf06447547806806b08d2a83245f502100001401a01808405c0aa0ab0a90642d083f03626c2ba2b308d06806b2a802204a2d101600001401a01855c09909756508a49706206426c83f01300051401401a0180847115405e100702505c7f106404700a64a0dd61551e0cf13602164d0d006b64e3500ea6501c113b0e2,
0x7f162562626c0b163926b01501e0160250b002e0dd6150cf39f1a32ce2d203301600051401401a01808454d62162200705c0ad0646231dc63960303e1a502e2d22cc5c903f2422ba08d02e00001401a0180840217f106206462162262360331a3231a50c83b302500001401a01801608405e05c7f10b006402162162262360347831a08d07a2420160000187f10dd6150d00cf39f3b01a319f2ce02100051401401a0180842d054261904003a06206454161a2ba2b383f08d07a08326b2425ca,
0x27779682a24208d01600051401401a01808405c0b07f10640216a90a781002a1360dd0ea0d00cf0e202f02100051401401a01808481054d54f62162205c06444d79762308d56f60451d5be6a860331e2116a72ed06803b5540402cf8432be65b65c37337220002a00051401401a0184fc0840076197f105c06426c42161a61c0b103c61e02102a62062162260362302100051401401805c0ad51c7be63926721103e51551851a2bb2ba06b03f2d20b002531a0e00a5025000514014018007624,
0x2100051401401a01808401605c0640ae0ac7ea02162462562602513651e0e90d035002a6392d00330361a42b30ea06b01600001403d0b10af0633b849d0e11000bf3b202a00001401a01808454d05c0643df0c00220c906b31b02500051401401a01826708400761914305c7f17bd06461c01501e0af61e02162062162262360331a32106808d24202100051401401a0180840b11367f10620dd0d049d8000bf27b02100051401401a01801602508400705c0217ea2144211437bd01501e0b1,
0x180076286aa7f10d75405e161e6200160aa0ab0a97ea02a26c6260a062527762401514301600051401401a01808402a61905c7f106461c61e62062162262360357909206b02e62462562660f51583851647802a00051401401a01826708400703b0620641432b32b401501e0400482457ba00b05622002e00051401401a01808400713605c51e7f10640e96150d035013b0d60216260a062562414301501e27b2410a506882c34802a00051401826939d3a20ae7f15156540c95166556573c8,
0xc908a06206445002e00001401a01808454d05c0ab06412902a24d06806b0225793df0a173202a00051401401a01808462f54d00754605c06462e54760362c2aa2a957962b05609209306b2d047803025156f51d0b328a2694316a904d6a82266a75545585595b865b65c3c31f718e38f38248202a00051401401a0180040067f108a0d706206475c73d26c09c09a31001600051401401a01805c08a7cd06483f5ca54659854759900a61961c01601375c73d26c09c09a31000a00051401401a,
0x1e02e2514757ee08d0927ed2bb02a00001401854d05c06b3b33250c802e00051401401a01808454d00405c47808d56f51d74c02a0aa0ab5792d003043126c09306b0b304d6a96ab7dc2b36a80360486a72122a855403984365c65b02a00051401401854d00705c1a527e27f0b001e2d004303803403622802a00051401401a01808454d05c6280ae0ac06402e02a5460255476262aa2a96036250561a562404302500051401401a01808454d06225600b02e1451406cf25402e0000140180c0,
0xc809332d02e00001401a01803b08403c54d05c08c21183f04d26c2ce0c367181d1fa1f61bf1c33f503b00001854d0a50a13d703c00001a01808403803608c2a82cc06807f72f03b00051401401a0180846326430626336446356456376476386484d203900051401401a01808400453a05c5405e10ac7f106453b50044f4502540280b00b60c608d32509306b24d52c52d2ce8480525292b92ad63d02e00051401401a01808454d00454605c0645472a92aa60305602a0ad0a91a527e27f0b0,
0x25600b02e0aa0ab0a912926c24d1470a406806b31800400051401401a01802e08454d00405c83e0f825408d6045be03b50044f1d70b001124d06806b3b384877202c26c02e00001401a01808454d08c0390622a922b04803b03c2d06ad03603b00051401401a01808454d0040b006206428b27e2a90c35350112d131e22c0590a703642103b00051401401a01808454d00405c65a6cb0ad06463a2546586c902e08d6045be11903965422b40c2aa6c70486c503b0b028b27e0c353501131e257,
0x6206483f26b0160c31451404396cf0250003074b818c07f4b701600051401401a01808454d0aa0ab0620640057cd00c06700a0130424fc30752956f60451d5c95be4302cc03601300001401a08400a0af0620643074b883f07f26b4b718c01300001401a01808454d0a00a406206452927883f00a00001401a01808454d06206483f26c28b0a227752900500051401401a01805e05d05c7f17cd00a00400553a5875a401653b5885a50135895a66aa5405e158a5a702858b5a854f79702502a,
0x1a0184fc08450a02554d0090660620b027e52c53501d52d02a23a0160933ff2b461961c61e62062162262336a04952957863d03e0541f12d12bb0c38384b843017b1f53d600900051401401a01808454d0060350620642cf83f24326e0c20160c326a8381ef74a18236a01600001401a01808428354d06283850019a49849c14b02a00051401401a01802508454d1160622d068850003319c65419a65549f4b409307a23a4ff01d02500001401802554d0c20b40fc02500001401a01808454d,
0x24e44e07a01b00001401a01808427c28354d06206453501b14031b02e0ba01b00051401401a01808454d00c00606206424424306700901602750002e02500900001401a01808454d0620645290fc83f2780a802e00051401401a01808454d0b00a706227c28352c5358381ef52d71f1792cf3c61eb02500051401401a01808454d0a10a50620645290fc83f5c90b05782cd27e37705a04f52c53501d3ff52d23a6192b409361c63d2bb61e8386202126216c17136c06bc6bf6be016000514014,
0x50015405123000900051401401a01808454d0b106206483f27e52c53502a52d0c32ce0102d105104405021f57857257657401000001401a0100840620642b401000051401401854d5b95ba4396cf01100001401a0180842d106206405983f43203603f3ff01001122c01000051401401a01801b08454d0b00a706206483f27e52c53552d2cf63c2ce0575000582b40c352963d2d102500001401801b54d0a50a10fc01b00051401401a01801b08454d0dc0af0a206206402e0fc00b2436fa0f8,
0x1a01808454d5e70a503c0c30620645e83770b02d127e63d52c5352b452d02500051401401a0180844fc01154d00706206426b01501e0100c380b2d10300b027e52c52d2b404a05943221f1420360252bb30809301000051401401a08408d08c07f0624b702511040200b03821802500051401401a0180845871700625885c258958b58a02500001401a01808406247807a07f7ee4b701000001401a01808401300906206400583f0b10254fc01126b50a0100b002c2d003068803619c0c3398,
0x51401401a0183b00d10e10e208a3bb0620640c30ea83f1103b909327e00b14f24602a00051401401a0180840b002f7f10620646d483f6d328b27e3c60b152c3c552d2ce2cf1fb02500051401401a0180845cd5b90622aa5ba63974c01300001401a01801008a06206434807a47849c1a02a94010560100000e182c3b50b001000051401401a01808454d54f06206479783f0090130085460055470b10100585295c95780251a527f27e01e0b055a02e7ea05a00b21924004c067009000514014,
0x6206403d1a303f33808107f2ba0250000182d22ce03a03d00001a0184013f923103b00051401401a01800708a26b0640150fe48b3260c602a00051401401a0180840097f10620640dd1350d00cf61583f11000b13902b0677cd5ca54613654701003d26c48b0ab0c10c302a39f26b0b00b855a0e501e69903b4891a308d4020090005140070a10a50d103d0ab0a43bb2770af01528d03d00001a01802a0af55a03b2cf03a0333f903d00001401a01808405a0370620643f983f7bd21403b000,
0x61e23023600b6208383ee19e62109209334133f24615c03e00051401401a01804108a0c606206483f24032600b04100001401808a06206432431b30b09207a08136e04100001401a0180840620642aa04c2310380c840232509203e00051401401a01808454d54f0dc06206479783f05857802e5c900b2cc23924003e04c06702a00051401401a0180847f10620646150dd02883f1100d00cf00b13902b0677cd24454602a1365470250a50c849e32628d01502500001401a01803b084639025,
0x69981d54d06206467183f02405802a52902400051401401a0180844fc06206483f26b0410452a92aa04c3ff59802459902400051401401a01808454d54f0dc06606706279783f0fe24003e00b04323b51563a5163ff60559859904500001401a01808454d08c07a07f06283f31f72f0c652927804300051401401a01808454d6191a31da06206461a5c283f0455ca06704100051401401a01808454d0620645001a583f27f27e01501e0b002a0414fc50a06703e6196397bd03d61a61c03f110,
0x5003ff5ca83f01661963906726b61c40a61e59f6205a06216225a16235a236a0295a309336c16118c0814b702400051401401a01800503e08454d0c306206402483f0b027e52c53552d2ce2b402a4fc0260416197bd03f61a2335ca1d860302400051401401a01808454d06606706283f24000b04328c10e23b0c84b602618236c02600051401401a0180840620642aa83f04c2311100c800b28c04100051401401854d0a10a55295c92cd72a1626d41c46d34e43c61fb02a00001401a018084,
0x30d08107f25401200001401a01802a0430840b006206469983f0510447b821f02057a2540c808132630b04100051401401a08400c00601606206402a0430264fc24483f0b003103506726b03e0392190c80203265f675108101600051401401854d57252957457603e00051401401854d2310fc21857657257403900051401401a01808406206483f28c27e0c852c63c52d02a00051401401a01854d61961c61e62062162203962302600051401401a01802408454d00c006008062064043110,
0x1600001401a0392190840c802006206425483f08132630b01600051401401a0180050164fc50a08403119a06206403e50e83f0412ce02c5cf0b05d027e00500001401a0180511e908a3cf0620641e883f21f04100051401600b02a0b00a202e01600051401401a01808454d06206483f24324045053a06719b0b653b5295c957804f0502cd2ad77209201600001401a01801608454d0050620640c383f0120a10a560201200051401401a4fc08403106206403e83f26b04100b24324019b012,
0x7c73f97f108a55c5a47ce0d70620645a54485405e129e5a607b02801f5a701600051401401a01808454d0dc0060ac0620643f97191100fe0310237132cc6680336692ce36a02915b09303002201200001401a0180847ea54d63903d03f7ba06206403003a83f0c922631b53500900051401401a0180090847f10ad0a906202554f7970245f15f201200500c0067cd04302a0670b001602e0a200500001401a0184fc08450a03103506206419a03e83f50e26b0166397bd03d03f1e92bf4b7081,
0x69f66976336a6a26a56a61100290930223220301406cf02300051401401a01808401654d06250000874c51583851647802000001401854d0b40bf0fc01600051401401854d5f15f20120af0160b40bf0fc01200001401a01808427c28354d06206453514031b0c901600001401a01801208454d4fc01106206417c2d003083f0360330c922631b53501200001401801254d0a103c5295c901200001401a01808400954d01206206401683f03102303e2cc21f0330512ce01200051401401a018,
0x230a05295c92cc27901c7182a901f01600001a12901c23a01c00001401a01808401126954d06247883801600001401854d0bf01617c0fc0110a001200001401801202054d0090bf17c0fc0110a100900051401401a01808402200954d0620640932a901f5000230080113df4780c907a31b00900051401401a0183f908454d5a40645a501f5a65a701f00001401a01808454d0620640223220301406cf02200051401401a01808454d6245775405e10620646250fe6260056290ac62a713668,
0xc000703b0132d01a40400ea2340932316534cf02900500051401a0070ab0210a40a05080113f914301501e27b00700051401401a0180840380342310620647802cd53383f2b403253122618452c01100001a01808454d54f7970090ab01202209209301601c0a00b301103000900051401401a01808454d06206452983f5c92cc01c00623a01d7183f903603322601c00001401a01827908a01c06206483f21f7180532ad29f03701c00051401401a01808454d54f06206479750083f008016,
0x2d54279701b4bf50a0090005140140180040057f108a00100200300f06202d07a0d78384481d700e00700051401401a0180047f108a00100200353706206402d0d75405e102811079002b06700500051401401a01800408a06206483f0fe00555c5b356056530543809c09d09e00628c28b00b73d24006700400051401401a01808462f7f10620640d783f5405e10175770050ae0ac62e62c62b00964a6150dd02864d6680d00d111064e66900b02b1396500676527cd5ca5461365470100bf,
0x806402d54279700c0b50b41400306716396cf29e4b40541ee2d900900051401401a0180040057f108a00100200354100f53706206402d54283f5295782777ea0c329e03005400c00051401401a01800400500c0060087f108a00254100f53702d0620645420d783f02629e0100fc5780c20540304660c307f2d74697b00080005140040050b500100200300f02d57703005604621803e0100000140180040050a10a50947f100f0fc00b0005140180040050077f100100200354100f53754f,
0x57f108a00100200354158c53754f06402d54258d7970d75405e158e58f01959071366862166962036a61e61c61929e6cd0090005140180040050097f100100200300f02d0d700a0ab0100080080005140140180040057f100100200354100f53754f02d5427970d750a1164bf2d707f8380512834690af01000051401401a01800400500b7f108a00100200300f53700806206402d00c83f0b404228b0670b825630b08100800051401401a01800400500900b7f108a00100200354153754f,
0xa7f153754f50a79700a00051401401a0180040050c00b57f108a00100200300f00c06206402d00683f3ff5787ea00c0005140140180040056bc7f108a0010020035376bd06202d1400306cf4b430865509365425539613e00a00051401401800400500800a6327f108a00153754f0c000b09a63306279714003050a6356cf6374b430863865509365425534f13e0080005140180040057f108a00100200354153754f02d5427970d702209300901050a4bf0ab00700a00051401401a018004,
0x4622000c00051401401a01800400552c00d00e7f108a00100200354100f53752d06206402d54280b4662b483f0d72d107f83805904a30d4302890931bf01d17d25802f21f4e70671c310110335d00c00051401401a01800400516b7f108a00100200354100f53706206402d54283f57863d0542d80c32777cd17b0674b800b00051401401a0180040050090a10a50947f108a00100f07d0910932cf83f57804f05a40d00a00051401401800400808a00106250000b00c00a008000018004005,
0x354153754f06206402d54279783f0d750a13d4e200c00e0c30b527700b00629e02600600051401401a01800400500e7f108a00100200354153700b06402d54229e0d761902661a00e00051401401a0180040050b47f108a00100200354153706206402d54283f2ce05104400e4662d183805028921f01d00e00051401401a01800408a00100200354153706206402d54283f63929e05405622000e00051401401a01800400508a00100200306206402d83f2b400b0b50b42ce39400c054056
]
private def chunks_g0_19 : List Nat := [
0x4251602c2a07b000800051401401a0180040050067f108a00100200300f06206402d0fc83f5290c80c527800800051401401a0180040050060097f108a00100200354158c00f53754f07d09302d54258d7970d75405e158e0ad0ac0a958f04301959079006906700700051401401a0180040050087f108a00100200354100f53706206402d54283f0d70aa0ae0b027e12652c00d53552d0065002830075150db5161104660a70272cf57804f00600051401401a01800400500a7f108a001002,
0x51401401a0180040050060070087f108a00100200353754f06206402d79783f0d750a0ad0ac0a90b027e28c52c13d0c852d3953942cf2ce1c400100051401401a0180040050060070087f108a00100200354100f5370b20b60b706206402d54230530b83f0ac08107f25625406751563a
]
def chunks_g0 : List Nat := List.flatten [chunks_g0_0,chunks_g0_1,chunks_g0_2,chunks_g0_3,chunks_g0_4,chunks_g0_5,chunks_g0_6,chunks_g0_7,chunks_g0_8,chunks_g0_9,chunks_g0_10,chunks_g0_11,chunks_g0_12,chunks_g0_13,chunks_g0_14,chunks_g0_15,chunks_g0_16,chunks_g0_17,chunks_g0_18,chunks_g0_19]
private lemma autL_ok_g0 : autsL_g0.all (checkAuto 7 396480) = true := by decide +kernel
private lemma autG_ok_g0 : autsG_g0.all (checkAuto 16 g16Mask) = true := by decide +kernel
private lemma spec_ok_g0 : specs_g0.all (fun sp => decide (sp.1 < autsL_g0.length) && decide (sp.2.1 < autsG_g0.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g0 : checkInstance 7 396480 12 12 4095 127 5937 73 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 = true := by
  decide +kernel
lemma glue_g0 (rows : Fin 7 → Fin 16 → Bool) : HasClique 7 396480 rows :=
  refute_of_checkInstance 7 396480 12 12 4095 127 5937 73 autsL_g0 autsG_g0 specs_g0 rMask_g0 sMask_g0 chunks_g0 autL_ok_g0 autG_ok_g0 spec_ok_g0 chk_g0 rows


end OMA.R45

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro w
  have hc := OMA.R45.clique16_transport (G0 := 0xcb94e332f53ae143a3b6933356490b)
    (rows := fun i j => w.val.testBit (16 * i.val + j.val)) OMA.R45.tauF OMA.R45.tauF_inj
    OMA.R45.tauF_edges (OMA.R45.glue_g0 _)
  dsimp only [OMA.R45.edgeBit] at hc
  exact hc
