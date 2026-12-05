import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm

/-! Kernel-checked bit-packed resolution refutation for R(5,5) 75-var SAT leaves on Fin 17. -/

namespace OMA.R55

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

def BitStream.take (k chunkBits : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    if k ≤ rem then
      some (Nat.land cur (Nat.sub (Nat.shiftLeft 1 k) 1), .mk (Nat.shiftRight cur k) (rem - k) chunks)
    else
      match chunks with
      | [] => none
      | w :: ws =>
        let need := k - rem
        let hi := Nat.land w (Nat.sub (Nat.shiftLeft 1 need) 1)
        some (Nat.lor cur (Nat.shiftLeft hi rem), .mk (Nat.shiftRight w need) (chunkBits - need) ws)

def BitStream.takeLen (chunkBits : Nat) (st : BitStream) : Option (Nat × BitStream) :=
  match st.take 5 chunkBits with
  | none => none
  | some (k, st1) =>
    if Nat.beq k 31 then
      match st1.take 8 chunkBits with
      | none => none
      | some (e, st2) => some (31 + e, st2)
    else some (k, st1)

def runChain (tokBits chunkBits : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) : Nat → Option ((Nat × Nat) × BitStream)
  | 0 => some (acc, st)
  | k + 1 =>
    match st.take tokBits chunkBits with
    | none => none
    | some (sl, st1) =>
      match resStep acc (t.get sl) with
      | none => none
      | some acc' => runChain tokBits chunkBits t st1 acc' k

private lemma runChain_sound {a : Nat → Bool} {tokBits chunkBits : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ k st acc res st', validCl a acc →
      runChain tokBits chunkBits t st acc k = some (res, st') → validCl a res
  | 0, _, acc, res, _, hacc, h => by
    simp only [runChain, Option.some.injEq] at h
    have heq : acc = res := congrArg Prod.fst h
    exact heq ▸ hacc
  | k + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.take tokBits chunkBits with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨sl, st1⟩
      rw [hnext] at h
      dsimp only at h
      cases hres : resStep acc (t.get sl) with
      | none => rw [hres] at h; cases h
      | some acc' =>
        rw [hres] at h
        have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
        exact runChain_sound ht k st1 acc' res st' hacc' h

def runSteps (tokBits chunkBits : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.take tokBits chunkBits with
    | none => false
    | some (dst, st1) =>
      match st1.takeLen chunkBits with
      | none => false
      | some (clen, st2) =>
        match st2.take tokBits chunkBits with
        | none => false
        | some (h0, st3) =>
          match runChain tokBits chunkBits t st3 (t.get h0) clen with
          | none => false
          | some ((p, n), st4) =>
            match Nat.beq p 0, Nat.beq n 0 with
            | true, true => true
            | _, _ => runSteps tokBits chunkBits (t.set dst (p, n)) st4 s

theorem runSteps_sound {a : Nat → Bool} {tokBits chunkBits : Nat} :
    ∀ steps t st, t.All (validCl a) →
      runSteps tokBits chunkBits t st steps = true → False
  | 0, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, ht, h => by
    unfold runSteps at h
    cases h1 : st.take tokBits chunkBits with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dst, st1⟩; rw [h1] at h; dsimp only at h
      cases h2 : st1.takeLen chunkBits with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨clen, st2⟩; rw [h2] at h; dsimp only at h
        cases h3 : st2.take tokBits chunkBits with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨h0, st3⟩; rw [h3] at h; dsimp only at h
          cases h4 : runChain tokBits chunkBits t st3 (t.get h0) clen with
          | none => rw [h4] at h; cases h
          | some p4 =>
            rcases p4 with ⟨⟨p, n⟩, st4⟩; rw [h4] at h; dsimp only at h
            have hcl : validCl a (p, n) := runChain_sound ht clen st3 (t.get h0) (p, n) st4 (t.get_all ht h0) h4
            cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · rw [hb1, hb2] at h; exact runSteps_sound s _ st4 (t.set_all ht dst (p, n) hcl) h
            · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
              have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
              obtain ⟨v, hv⟩ := hcl.2
              rw [hc1, hc2] at hv
              simp at hv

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

def symEb10 (m i j : Nat) : Bool :=
  if i < j then m.testBit (j * (j - 1) / 2 + i)
  else if j < i then m.testBit (i * (i - 1) / 2 + j)
  else false

def edgeStatus (g u v : Nat) : Nat :=
  if u == 0 then (if v < 7 then 1 else 0)
  else if v < 7 then (v - 1) * (v - 2) / 2 + (u - 1) + 2
  else if u < 7 then 15 + (u - 1) * 10 + (v - 7) + 2
  else if g.testBit ((v - 7) * (v - 8) / 2 + (u - 7)) then 0 else 1

def symEdgeStatus (g u v : Nat) : Nat :=
  if u < v then edgeStatus g u v else edgeStatus g v u

def edgesA : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)]

def fin17 (x : Nat) : Fin 17 := ⟨x % 17, Nat.mod_lt _ (by omega)⟩

def aOf (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] (k : Nat) : Bool :=
  if k < 15 then
    let p := edgesA.getD k (0, 0)
    decide (H.Adj (fin17 (1 + p.1)) (fin17 (1 + p.2)))
  else if _h : k < 75 then
    let a := (k - 15) / 10
    let w := (k - 15) % 10
    decide (H.Adj ⟨1 + a, by omega⟩ ⟨7 + w, by omega⟩)
  else false

private lemma edgesA_lookup_tab :
    ∀ u v : Fin 7, 0 < u.1 → u.1 < v.1 →
      (v.1 - 1) * (v.1 - 2) / 2 + (u.1 - 1) < 15 ∧
      edgesA.getD ((v.1 - 1) * (v.1 - 2) / 2 + (u.1 - 1)) (0, 0) = (u.1 - 1, v.1 - 1) := by
  decide

private lemma edgeStatus_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Nat} (huv : u < v) (hv : v < 17) :
    let st := edgeStatus g u v
    (st = 0 → ¬ H.Adj ⟨u, by omega⟩ ⟨v, hv⟩) ∧
    (st = 1 → H.Adj ⟨u, by omega⟩ ⟨v, hv⟩) ∧
    (∀ k, st = k + 2 → k < 75 ∧ (aOf H k = true ↔ H.Adj ⟨u, by omega⟩ ⟨v, hv⟩)) := by
  unfold edgeStatus
  by_cases hu0 : u = 0
  · subst hu0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hv7 : v < 7
    · simp only [hv7, ↓reduceIte]
      refine ⟨(fun h => by cases h), fun _ => ?_, fun k hk => by omega⟩
      have hsub := hN0 ⟨v - 1, by omega⟩
      have hv' : (⟨1 + (v - 1), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
      have hz : (0 : Fin 17) = ⟨0, by omega⟩ := rfl
      rw [← hz, ← hv']; exact hsub
    · simp only [hv7, ↓reduceIte]
      refine ⟨fun _ => ?_, (fun h => by cases h), fun k hk => by omega⟩
      have hsub := hW0 ⟨v - 7, by omega⟩
      have hv' : (⟨7 + (v - 7), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
      have hz : (0 : Fin 17) = ⟨0, by omega⟩ := rfl
      rw [← hz, ← hv']; exact hsub
  · have hbu : (u == 0) = false := beq_false_of_ne hu0
    simp only [hbu, Bool.false_eq_true, ↓reduceIte]
    by_cases hv7 : v < 7
    · simp only [hv7, ↓reduceIte]
      have htab := edgesA_lookup_tab ⟨u, by omega⟩ ⟨v, hv7⟩ (by dsimp; omega) huv
      dsimp only at htab
      refine ⟨fun h => by omega, fun h => by omega, fun k hk => ?_⟩
      have hk_eq : k = (v - 1) * (v - 2) / 2 + (u - 1) := by omega
      subst hk_eq
      refine ⟨by omega, ?_⟩
      unfold aOf
      rw [if_pos htab.1]; dsimp only
      rw [htab.2, decide_eq_true_eq]
      have hu' : fin17 (1 + (u - 1)) = ⟨u, by omega⟩ := Fin.ext (by dsimp [fin17]; omega)
      have hv' : fin17 (1 + (v - 1)) = ⟨v, hv⟩ := Fin.ext (by dsimp [fin17]; omega)
      rw [hu', hv']
    · simp only [hv7, ↓reduceIte]
      by_cases hu7 : u < 7
      · simp only [hu7, ↓reduceIte]
        refine ⟨fun h => by omega, fun h => by omega, fun k hk => ?_⟩
        have hk_eq : k = 15 + (u - 1) * 10 + (v - 7) := by omega
        have hk15 : ¬ (k < 15) := by omega
        have hk75 : k < 75 := by omega
        refine ⟨hk75, ?_⟩
        unfold aOf
        rw [if_neg hk15, dif_pos hk75, decide_eq_true_eq]
        have hu' : (⟨1 + (k - 15) / 10, by omega⟩ : Fin 17) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv' : (⟨7 + (k - 15) % 10, by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
        rw [hu', hv']
      · simp only [hu7, ↓reduceIte]
        have hw := hW ⟨u - 7, by omega⟩ ⟨v - 7, by omega⟩ (by dsimp; omega)
        dsimp only at hw
        have hu' : (⟨7 + (u - 7), by omega⟩ : Fin 17) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv' : (⟨7 + (v - 7), by omega⟩ : Fin 17) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
        have hsub1 : v - 7 - 1 = v - 8 := by omega
        rw [hu', hv', hsub1] at hw
        cases htb : g.testBit ((v - 7) * (v - 8) / 2 + (u - 7))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨(fun h => by cases h), fun _ => hw.mpr htb, fun k hk => by omega⟩
        · simp only [↓reduceIte]
          refine ⟨(fun _ hadj => by rw [hw.mp hadj] at htb; cases htb), (fun h => by cases h), fun k hk => by omega⟩

private lemma symEdgeStatus_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Nat} (hu : u < 17) (hv : v < 17) (hne : u ≠ v) :
    let st := symEdgeStatus g u v
    (st = 0 → ¬ H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (st = 1 → H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (∀ k, st = k + 2 → k < 75 ∧ (aOf H k = true ↔ H.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := by
  unfold symEdgeStatus
  by_cases huv : u < v
  · simp only [huv, ↓reduceIte]
    exact edgeStatus_sound hN0 hW0 hW huv hv
  · have hvu : v < u := by omega
    simp only [huv, ↓reduceIte]
    have h := edgeStatus_sound hN0 hW0 hW hvu hu
    refine ⟨fun h0 hadj => h.1 h0 ((H.adj_comm _ _).mp hadj), fun h1 => (H.adj_comm _ _).mp (h.2.1 h1), fun k hk => ?_⟩
    obtain ⟨hlt, hiff⟩ := h.2.2 k hk
    exact ⟨hlt, hiff.trans (H.adj_comm _ _)⟩

def bitsToListAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, idx, m =>
    let rest := bitsToListAux n (idx + 1) (m >>> 1)
    if Nat.beq (m &&& 1) 1 then idx :: rest else rest

def bitsToList (n m : Nat) : List Nat := bitsToListAux n 0 m

private lemma bitsToListAux_spec :
    ∀ (n idx m : Nat),
      (∀ x ∈ bitsToListAux n idx m, idx ≤ x ∧ x < idx + n ∧ m.testBit (x - idx) = true) ∧
      (bitsToListAux n idx m).Pairwise (· < ·)
  | 0, idx, m => by simp [bitsToListAux]
  | n + 1, idx, m => by
    have ih := bitsToListAux_spec n (idx + 1) (m >>> 1)
    have hsr : m >>> 1 = m / 2 := by simp [Nat.shiftRight_eq_div_pow]
    unfold bitsToListAux
    by_cases h1 : Nat.beq (m &&& 1) 1
    · have hm0 : m.testBit 0 = true := by
        have heq : m &&& 1 = 1 := Nat.eq_of_beq_eq_true h1
        have htb : (m &&& 1).testBit 0 = true := by rw [heq]; rfl
        rw [Nat.testBit_and] at htb
        cases hm : m.testBit 0 <;> simp [hm] at htb
        rfl
      simp only [h1, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨le_rfl, by omega, ?_⟩
          simpa using hm0
        · have hxih := ih.1 x hx'
          refine ⟨by omega, by omega, ?_⟩
          have hsub : x - idx = (x - (idx + 1)) + 1 := by omega
          rw [hsub, Nat.testBit_succ, ← hsr]
          exact hxih.2.2
      · exact List.pairwise_cons.mpr ⟨fun y hy => by have := (ih.1 y hy).1; omega, ih.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => ?_, ih.2⟩
      have hxih := ih.1 x hx
      refine ⟨by omega, by omega, ?_⟩
      have hsub : x - idx = (x - (idx + 1)) + 1 := by omega
      rw [hsub, Nat.testBit_succ, ← hsr]
      exact hxih.2.2

private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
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

def addClqPairsWith (g : Nat) (isH : Bool) (u : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let st := edgeStatus g u v
    if isH then
      if st == 0 then none
      else if st == 1 then addClqPairsWith g isH u vs acc
      else addClqPairsWith g isH u vs (acc ||| bit (st - 2))
    else
      if st == 1 then none
      else if st == 0 then addClqPairsWith g isH u vs acc
      else addClqPairsWith g isH u vs (acc ||| bit (st - 2))

def addClqPairs (g : Nat) (isH : Bool) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: vs, acc =>
    match addClqPairsWith g isH u vs acc with
    | none => none
    | some acc' => addClqPairs g isH vs acc'

def clqClause (g w : Nat) : Option (Nat × Nat) :=
  let isH := w.testBit 0
  let sMask := w >>> 1
  let verts := bitsToList 17 sMask
  if verts.length == (if isH then 5 else 4) then
    match addClqPairs g isH verts 0 with
    | none => none
    | some m => some (if isH then (0, m) else (m, 0))
  else none

private lemma addClqPairsWith_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isH : Bool) (u : Nat) (hu : u < 17) :
    ∀ vs acc res,
      (∀ v ∈ vs, u < v ∧ v < 17) →
      (∀ k, acc.testBit k = true → k < 75) →
      addClqPairsWith g isH u vs acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isH) →
        ∀ v, ∀ (_hv : v ∈ vs) (hv17 : v < 17),
          if isH then H.Adj ⟨u, hu⟩ ⟨v, hv17⟩ else ¬ H.Adj ⟨u, hu⟩ ⟨v, hv17⟩) := by
  intro vs
  induction vs with
  | nil =>
    intro acc res _ hacc hres
    simp only [addClqPairsWith, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ v hv => by cases hv⟩
  | cons v vs ih =>
    intro acc res hlt hacc hres
    have hvlt := hlt v List.mem_cons_self
    have hvslt : ∀ w ∈ vs, u < w ∧ w < 17 := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    have hst := edgeStatus_sound hN0 hW0 hW hvlt.1 hvlt.2
    unfold addClqPairsWith at hres
    dsimp only at hres
    cases isH with
    | true =>
      simp only [↓reduceIte] at hres
      by_cases hs0 : edgeStatus g u v == 0
      · simp [hs0] at hres
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs1 : edgeStatus g u v == 1
        · simp only [hs1, ↓reduceIte] at hres
          have hih := ih acc res hvslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hst.2.1 (beq_iff_eq.mp hs1)
          · exact hih.2.2 hall w hw' hw17
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : edgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : edgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := edgeStatus g u v - 2
          have hsk : edgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res hvslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            exact (hst.2.2 k hsk).2.mp (hall k (hih.2.1 k hbit))
          · exact hih.2.2 hall w hw' hw17
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hs1 : edgeStatus g u v == 1
      · simp [hs1] at hres
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs0 : edgeStatus g u v == 0
        · simp only [hs0, ↓reduceIte] at hres
          have hih := ih acc res hvslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hst.1 (beq_iff_eq.mp hs0)
          · exact hih.2.2 hall w hw' hw17
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : edgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : edgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := edgeStatus g u v - 2
          have hsk : edgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res hvslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall w hw hw17 => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            have hf : aOf H k = false := hall k (hih.2.1 k hbit)
            intro hadj
            have ht : aOf H k = true := (hst.2.2 k hsk).2.mpr hadj
            rw [hf] at ht; cases ht
          · exact hih.2.2 hall w hw' hw17

private lemma addClqPairs_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isH : Bool) :
    ∀ L acc res,
      L.Pairwise (· < ·) →
      (∀ x ∈ L, x < 17) →
      (∀ k, acc.testBit k = true → k < 75) →
      addClqPairs g isH L acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isH) →
        ∀ u v, ∀ (_hu : u ∈ L) (_hv : v ∈ L) (hu17 : u < 17) (hv17 : v < 17), u < v →
          if isH then H.Adj ⟨u, hu17⟩ ⟨v, hv17⟩ else ¬ H.Adj ⟨u, hu17⟩ ⟨v, hv17⟩) := by
  intro L
  induction L with
  | nil =>
    intro acc res _ _ hacc hres
    simp only [addClqPairs, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ _ _ hu => by cases hu⟩
  | cons u vs ih =>
    intro acc res hpw hlt hacc hres
    have hu17 : u < 17 := hlt u List.mem_cons_self
    have hvslt : ∀ x ∈ vs, x < 17 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hpws := List.pairwise_cons.mp hpw
    have hlt_u : ∀ v ∈ vs, u < v ∧ v < 17 := fun v hv => ⟨hpws.1 v hv, hvslt v hv⟩
    unfold addClqPairs at hres
    cases hw : addClqPairsWith g isH u vs acc with
    | none => rw [hw] at hres; cases hres
    | some acc' =>
      rw [hw] at hres; dsimp only at hres
      have hw_s := addClqPairsWith_sound hN0 hW0 hW isH u hu17 vs acc acc' hlt_u hacc hw
      have hih := ih acc' res hpws.2 hvslt hw_s.1 hres
      refine ⟨hih.1, fun k hk => hih.2.1 k (hw_s.2.1 k hk), fun hall x y hx hy hx17 hy17 hxy => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hw_s.2.2 (fun k hk => hall k (hih.2.1 k hk)) y hy' hy17
      · have := (hlt_u x hx').1; omega
      · exact hih.2.2 hall x y hx' hy' hx17 hy17 hxy

private lemma clqClause_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {w : Nat} {cl : Nat × Nat} (hcl : clqClause g w = some cl) :
    validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  unfold clqClause at hcl
  dsimp only at hcl
  set isH := w.testBit 0
  set verts := bitsToList 17 (w >>> 1)
  have hspec := bitsToListAux_spec 17 0 (w >>> 1)
  have hlt17 : ∀ x ∈ verts, x < 17 := fun x hx => by have := (hspec.1 x hx).2.1; omega
  have hpw : verts.Pairwise (· < ·) := hspec.2
  by_cases hlen : verts.length == (if isH then 5 else 4)
  · simp only [hlen, ↓reduceIte] at hcl
    have hlen' : verts.length = if isH then 5 else 4 := beq_iff_eq.mp hlen
    cases hp : addClqPairs g isH verts 0 with
    | none => rw [hp] at hcl; cases hcl
    | some m =>
      rw [hp] at hcl; dsimp only at hcl
      injection hcl with hcl_eq; subst hcl_eq
      have hacc0 : ∀ k, (0 : Nat).testBit k = true → k < 75 := fun _ hk => by simp at hk
      have hs := addClqPairs_sound hN0 hW0 hW isH verts 0 m hpw hlt17 hacc0 hp
      obtain ⟨S, hScard, hSmem⟩ := list_to_finset_fin hpw hlt17
      cases his : isH with
      | true =>
        simp only [his, ↓reduceIte] at hlen' ⊢
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · by_contra hno
          have hall : ∀ k, m.testBit k = true → aOf H k = true := by
            intro k hk
            cases hak : aOf H k
            · exact False.elim (hno ⟨k, Or.inr ⟨hk, hak⟩⟩)
            · rfl
          have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
          have hclq : H.IsNClique 5 S := by
            refine ⟨fun x hx y hy hxy => ?_, by rw [hScard, hlen']⟩
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · have := hadj x.1 y.1 ((hSmem x).mp hx) ((hSmem y).mp hy) x.2 y.2 hlt
              simpa [his] using this
            · have := hadj y.1 x.1 ((hSmem y).mp hy) ((hSmem x).mp hx) y.2 x.2 hgt
              simp only [his, ↓reduceIte] at this
              exact (H.adj_comm _ _).mp this
          exact hK5 S hclq
        · intro v hv
          rcases hv with h0 | hm
          · simp at h0
          · exact hs.1 v hm
      | false =>
        simp only [his, Bool.false_eq_true, ↓reduceIte] at hlen' ⊢
        refine ⟨⟨by simp, ?_⟩, ?_⟩
        · by_contra hno
          have hall : ∀ k, m.testBit k = true → aOf H k = false := by
            intro k hk
            cases hak : aOf H k
            · rfl
            · exact False.elim (hno ⟨k, Or.inl ⟨hk, hak⟩⟩)
          have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
          have hclq : Hᶜ.IsNClique 4 S := by
            refine ⟨fun x hx y hy hxy => ?_, by rw [hScard, hlen']⟩
            refine ⟨hxy, ?_⟩
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · have := hadj x.1 y.1 ((hSmem x).mp hx) ((hSmem y).mp hy) x.2 y.2 hlt
              simpa [his] using this
            · have := hadj y.1 x.1 ((hSmem y).mp hy) ((hSmem x).mp hx) y.2 x.2 hgt
              simp only [his, Bool.false_eq_true, ↓reduceIte] at this
              intro hadjx; exact this ((H.adj_comm _ _).mp hadjx)
          exact hI4 S hclq
        · intro v hv
          rcases hv with hm | h0
          · exact hs.1 v hm
          · simp at h0
  · simp [hlen] at hcl

def addDegVerts (g : Nat) (isUpper : Bool) (v : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: us, acc =>
    let st := symEdgeStatus g u v
    if isUpper then
      if st == 0 then none
      else if st == 1 then addDegVerts g isUpper v us acc
      else addDegVerts g isUpper v us (acc ||| bit (st - 2))
    else
      if st == 1 then none
      else if st == 0 then addDegVerts g isUpper v us acc
      else addDegVerts g isUpper v us (acc ||| bit (st - 2))

def degClause (g w : Nat) : Option (Nat × Nat) :=
  let isUpper := w.testBit 0
  let v := (w >>> 1) &&& 31
  let tMask := w >>> 6
  if v < 17 then
    if tMask.testBit v then none
    else
      let verts := bitsToList 17 tMask
      if verts.length == (if isUpper then 8 else 11) then
        match addDegVerts g isUpper v verts 0 with
        | none => none
        | some m => some (if isUpper then (0, m) else (m, 0))
      else none
  else none

private lemma addDegVerts_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (isUpper : Bool) (v : Nat) (hv : v < 17) :
    ∀ us acc res,
      (∀ u ∈ us, u < 17 ∧ u ≠ v) →
      (∀ k, acc.testBit k = true → k < 75) →
      addDegVerts g isUpper v us acc = some res →
      (∀ k, res.testBit k = true → k < 75) ∧
      (∀ k, acc.testBit k = true → res.testBit k = true) ∧
      ((∀ k, res.testBit k = true → aOf H k = isUpper) →
        ∀ u, ∀ (_hu : u ∈ us) (hu17 : u < 17),
          if isUpper then H.Adj ⟨v, hv⟩ ⟨u, hu17⟩ else ¬ H.Adj ⟨v, hv⟩ ⟨u, hu17⟩) := by
  intro us
  induction us with
  | nil =>
    intro acc res _ hacc hres
    simp only [addDegVerts, Option.some.injEq] at hres
    subst hres
    exact ⟨hacc, fun _ hk => hk, fun _ u hu => by cases hu⟩
  | cons u us ih =>
    intro acc res hlt hacc hres
    have hult := hlt u List.mem_cons_self
    have huslt : ∀ w ∈ us, w < 17 ∧ w ≠ v := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    have hst := symEdgeStatus_sound hN0 hW0 hW hult.1 hv hult.2
    unfold addDegVerts at hres
    dsimp only at hres
    cases isUpper with
    | true =>
      simp only [↓reduceIte] at hres
      by_cases hs0 : symEdgeStatus g u v == 0
      · simp [hs0] at hres
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs1 : symEdgeStatus g u v == 1
        · simp only [hs1, ↓reduceIte] at hres
          have hih := ih acc res huslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (H.adj_comm _ _).mp (hst.2.1 (beq_iff_eq.mp hs1))
          · exact hih.2.2 hall x hx' hx17
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : symEdgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : symEdgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := symEdgeStatus g u v - 2
          have hsk : symEdgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res huslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            exact (H.adj_comm _ _).mp ((hst.2.2 k hsk).2.mp (hall k (hih.2.1 k hbit)))
          · exact hih.2.2 hall x hx' hx17
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hs1 : symEdgeStatus g u v == 1
      · simp [hs1] at hres
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hs0 : symEdgeStatus g u v == 0
        · simp only [hs0, ↓reduceIte] at hres
          have hih := ih acc res huslt hacc hres
          refine ⟨hih.1, hih.2.1, fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro hadj; exact hst.1 (beq_iff_eq.mp hs0) ((H.adj_comm _ _).mp hadj)
          · exact hih.2.2 hall x hx' hx17
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hres
          have hsne0 : symEdgeStatus g u v ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
          have hsne1 : symEdgeStatus g u v ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          set k := symEdgeStatus g u v - 2
          have hsk : symEdgeStatus g u v = k + 2 := by omega
          have hk75 := (hst.2.2 k hsk).1
          have hacc' : ∀ j, (acc ||| bit k).testBit j = true → j < 75 := by
            intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at hj
            rcases hj with hja | rfl
            · exact hacc j hja
            · exact hk75
          have hih := ih (acc ||| bit k) res huslt hacc' hres
          refine ⟨hih.1, fun j hj => hih.2.1 j (by rw [Nat.testBit_or, hj, Bool.true_or]), fun hall x hx hx17 => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hbit : (acc ||| bit k).testBit k = true := by simp [Nat.testBit_or, testBit_bit]
            have hf : aOf H k = false := hall k (hih.2.1 k hbit)
            intro hadj
            have ht : aOf H k = true := (hst.2.2 k hsk).2.mpr ((H.adj_comm _ _).mp hadj)
            rw [hf] at ht; cases ht
          · exact hih.2.2 hall x hx' hx17

private lemma degClause_sound {g : Nat} {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {w : Nat} {cl : Nat × Nat} (hcl : degClause g w = some cl) :
    validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  unfold degClause at hcl
  dsimp only at hcl
  set isUpper := w.testBit 0
  set v := (w >>> 1) &&& 31
  set tMask := w >>> 6
  by_cases hv : v < 17
  · simp only [hv, ↓reduceIte] at hcl
    by_cases hv_mem : tMask.testBit v
    · simp [hv_mem] at hcl
    · simp only [hv_mem, Bool.false_eq_true, ↓reduceIte] at hcl
      set verts := bitsToList 17 tMask
      have hspec := bitsToListAux_spec 17 0 tMask
      have hlt17 : ∀ x ∈ verts, x < 17 := fun x hx => by have := (hspec.1 x hx).2.1; omega
      have hne_v : ∀ x ∈ verts, x < 17 ∧ x ≠ v := by
        intro x hx
        have hxs := hspec.1 x hx
        refine ⟨by omega, ?_⟩
        intro hxv; subst hxv
        exact hv_mem (by simpa using hxs.2.2)
      by_cases hlen : verts.length == (if isUpper then 8 else 11)
      · simp only [hlen, ↓reduceIte] at hcl
        have hlen' : verts.length = if isUpper then 8 else 11 := beq_iff_eq.mp hlen
        cases hp : addDegVerts g isUpper v verts 0 with
        | none => rw [hp] at hcl; cases hcl
        | some m =>
          rw [hp] at hcl; dsimp only at hcl
          injection hcl with hcl_eq; subst hcl_eq
          have hacc0 : ∀ k, (0 : Nat).testBit k = true → k < 75 := fun _ hk => by simp at hk
          have hs := addDegVerts_sound hN0 hW0 hW isUpper v hv verts 0 m hne_v hacc0 hp
          obtain ⟨T, hTcard, hTmem⟩ := list_to_finset_fin hspec.2 hlt17
          change T.card = verts.length at hTcard
          cases his : isUpper with
          | true =>
            simp only [his, ↓reduceIte] at hlen' ⊢
            refine ⟨⟨by simp, ?_⟩, ?_⟩
            · by_contra hno
              have hall : ∀ k, m.testBit k = true → aOf H k = true := by
                intro k hk
                cases hak : aOf H k
                · exact False.elim (hno ⟨k, Or.inr ⟨hk, hak⟩⟩)
                · rfl
              have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
              have hsub : T ⊆ H.neighborFinset ⟨v, hv⟩ := by
                intro x hx
                rw [SimpleGraph.mem_neighborFinset]
                simpa [his] using hadj x.1 ((hTmem x).mp hx) x.2
              have h8 : 8 ≤ H.degree ⟨v, hv⟩ := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hlen', ← hTcard]
                exact Finset.card_le_card hsub
              have hle7 := (hDeg ⟨v, hv⟩).2
              omega
            · intro k hk
              rcases hk with h0 | hm
              · simp at h0
              · exact hs.1 k hm
          | false =>
            simp only [his, Bool.false_eq_true, ↓reduceIte] at hlen' ⊢
            refine ⟨⟨by simp, ?_⟩, ?_⟩
            · by_contra hno
              have hall : ∀ k, m.testBit k = true → aOf H k = false := by
                intro k hk
                cases hak : aOf H k
                · rfl
                · exact False.elim (hno ⟨k, Or.inl ⟨hk, hak⟩⟩)
              have hadj := hs.2.2 (fun k hk => by rw [his]; exact hall k hk)
              have hdisj : Disjoint (H.neighborFinset ⟨v, hv⟩) T := by
                rw [Finset.disjoint_left]
                intro x hxN hxT
                rw [SimpleGraph.mem_neighborFinset] at hxN
                have hna := hadj x.1 ((hTmem x).mp hxT) x.2
                simp only [his, Bool.false_eq_true, ↓reduceIte] at hna
                exact hna hxN
              have hv_nmem_T : (⟨v, hv⟩ : Fin 17) ∉ T := by
                intro hmem
                exact (hne_v v ((hTmem ⟨v, hv⟩).mp hmem)).2 rfl
              have hsub : H.neighborFinset ⟨v, hv⟩ ∪ T ⊆ Finset.univ.erase ⟨v, hv⟩ := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
                rcases hx with hxN | hxT
                · exact (H.ne_of_adj ((H.mem_neighborFinset _ _).mp hxN)).symm
                · intro hxv; subst hxv; exact hv_nmem_T hxT
              have h16 : (Finset.univ.erase (⟨v, hv⟩ : Fin 17)).card = 16 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, hTcard, hlen', h16] at hc
              have hge6 := (hDeg ⟨v, hv⟩).1
              omega
            · intro k hk
              rcases hk with hm | h0
              · exact hs.1 k hm
              · simp at h0
      · simp [hlen] at hcl
  · simp [hv] at hcl

def h3Clauses : List (Nat × Nat) :=
  ((List.range 6).map fun a =>
    let b := bit (15 + a * 10)
    if a < 2 then (b, 0) else (0, b)) ++
  ([(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)].map fun p =>
    (bit (15 + 0 * 10 + 7) ||| bit (15 + 1 * 10 + 7),
     bit (15 + p.1 * 10 + 7) ||| bit (15 + p.2 * 10 + 7)))

private lemma aOf_AW {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj] {a w : Nat}
    (ha : a < 6) (hw : w < 10) :
    aOf H (15 + a * 10 + w) = true ↔ H.Adj ⟨1 + a, by omega⟩ ⟨7 + w, by omega⟩ := by
  have h15 : ¬ (15 + a * 10 + w < 15) := by omega
  have h75 : 15 + a * 10 + w < 75 := by omega
  unfold aOf
  rw [if_neg h15, dif_pos h75, decide_eq_true_eq]
  have ha' : (⟨1 + (15 + a * 10 + w - 15) / 10, by omega⟩ : Fin 17) = ⟨1 + a, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hw' : (⟨7 + (15 + a * 10 + w - 15) % 10, by omega⟩ : Fin 17) = ⟨7 + w, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [ha', hw']

private lemma h3Clauses_sound {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (h0 : ∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2)
    (h14 : H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1) :
    ∀ cl ∈ h3Clauses, validCl (aOf H) cl ∧ allBitsBelow 75 cl := by
  intro cl hcl
  unfold h3Clauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with hA | hB
  · rw [List.mem_map] at hA
    rcases hA with ⟨a, ha, rfl⟩
    have ha6 : a < 6 := List.mem_range.mp ha
    have hbit : 15 + a * 10 < 75 := by omega
    have hiff := aOf_AW ha6 (by omega : 0 < 10) (H := H)
    have h7 : (⟨7 + 0, by omega⟩ : Fin 17) = 7 := rfl
    rw [h7, h0 ⟨a, ha6⟩] at hiff
    by_cases ha2 : a < 2
    · simp only [ha2, ↓reduceIte]
      refine ⟨⟨by simp, ⟨15 + a * 10, Or.inl ⟨by simp [testBit_bit], ?_⟩⟩⟩, fun v hv => ?_⟩
      · exact hiff.mpr ha2
      · rcases hv with hv1 | hv2
        · rw [testBit_bit, decide_eq_true_eq] at hv1; omega
        · simp at hv2
    · simp only [ha2, ↓reduceIte]
      refine ⟨⟨by simp, ⟨15 + a * 10, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩⟩, fun v hv => ?_⟩
      · cases hb : aOf H (15 + a * 10 + 0)
        · rfl
        · exact False.elim (ha2 (hiff.mp hb))
      · rcases hv with hv1 | hv2
        · simp at hv1
        · rw [testBit_bit, decide_eq_true_eq] at hv2; omega
  · rw [List.mem_map] at hB
    rcases hB with ⟨⟨a1, a2⟩, ha12, rfl⟩
    have ha_bounds : 2 ≤ a1 ∧ a1 < a2 ∧ a2 < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha12
      rcases ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hdisj : (bit (15 + 0 * 10 + 7) ||| bit (15 + 1 * 10 + 7)) &&&
        (bit (15 + a1 * 10 + 7) ||| bit (15 + a2 * 10 + 7)) = 0 := by
      refine land_lor_bit
        (land_bit_lor (land_bit_zero_of_ne (by omega)) (land_bit_zero_of_ne (by omega)))
        (land_bit_lor (land_bit_zero_of_ne (by omega)) (land_bit_zero_of_ne (by omega)))
    refine ⟨⟨hdisj, ?_⟩, fun v hv => ?_⟩
    · have ha0 := aOf_AW (by omega : 0 < 6) (by omega : 7 < 10) (H := H)
      have ha1 := aOf_AW (by omega : 1 < 6) (by omega : 7 < 10) (H := H)
      have h14_0 : (⟨1 + 0, by omega⟩ : Fin 17) = 1 := rfl
      have h14_1 : (⟨1 + 1, by omega⟩ : Fin 17) = 2 := rfl
      have h14_7 : (⟨7 + 7, by omega⟩ : Fin 17) = 14 := rfl
      rw [h14_0, h14_7] at ha0; rw [h14_1, h14_7] at ha1
      rcases h14 with h1 | h2 | hcard
      · exact ⟨22, Or.inl ⟨by simp [Nat.testBit_or, testBit_bit], ha0.mpr h1⟩⟩
      · exact ⟨32, Or.inl ⟨by simp [Nat.testBit_or, testBit_bit], ha1.mpr h2⟩⟩
      · by_cases hx1 : aOf H (15 + a1 * 10 + 7) = false
        · exact ⟨15 + a1 * 10 + 7, Or.inr ⟨by simp [Nat.testBit_or, testBit_bit], hx1⟩⟩
        · by_cases hx2 : aOf H (15 + a2 * 10 + 7) = false
          · exact ⟨15 + a2 * 10 + 7, Or.inr ⟨by simp [Nat.testBit_or, testBit_bit], hx2⟩⟩
          · exfalso
            have ht1 : H.Adj ⟨1 + a1, by omega⟩ 14 :=
              (aOf_AW (by omega : a1 < 6) (by omega : 7 < 10) (H := H)).mp (Bool.eq_true_of_not_eq_false hx1)
            have ht2 : H.Adj ⟨1 + a2, by omega⟩ 14 :=
              (aOf_AW (by omega : a2 < 6) (by omega : 7 < 10) (H := H)).mp (Bool.eq_true_of_not_eq_false hx2)
            let f1 : Fin 6 := ⟨a1, by omega⟩
            let f2 : Fin 6 := ⟨a2, by omega⟩
            have hne : f1 ≠ f2 := by
              intro h; have hv' := congrArg Fin.val h; dsimp [f1, f2] at hv'; omega
            let S := Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14
            have hm1 : f1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
            have hm2 : f2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩
            have hle2 : ({f1, f2} : Finset (Fin 6)).card ≤ S.card :=
              Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hm2⟩)
            rw [Finset.card_pair hne] at hle2
            change S.card ≤ 1 at hcard
            omega
    · rcases hv with h1 | h2
      · simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with rfl | rfl <;> omega
      · simp only [Nat.testBit_or, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with rfl | rfl <;> omega

def IsAutoA (fixA2 : Bool) (p : Fin 6 → Fin 6) : Prop :=
  Function.Injective p ∧
  (fixA2 = true → ∀ a : Fin 6, decide ((p a).1 < 2) = decide (a.1 < 2))

def IsAutoW (g : Nat) (fixW07 : Bool) (p : Fin 10 → Fin 10) : Prop :=
  Function.Injective p ∧
  (∀ i j : Fin 10, i ≠ j → symEb10 g (p i).1 (p j).1 = symEb10 g i.1 j.1) ∧
  (fixW07 = true → (p 0).1 = 0 ∧ (p 7).1 = 7)

private lemma isAutoA_id (fixA2 : Bool) : IsAutoA fixA2 id :=
  ⟨Function.injective_id, fun _ _ => rfl⟩

private lemma isAutoA_comp {fixA2 : Bool} {p q : Fin 6 → Fin 6}
    (hp : IsAutoA fixA2 p) (hq : IsAutoA fixA2 q) : IsAutoA fixA2 (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun hf a => (hp.2 hf (q a)).trans (hq.2 hf a)⟩

private lemma isAutoW_id (g : Nat) (fixW07 : Bool) : IsAutoW g fixW07 id :=
  ⟨Function.injective_id, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private lemma isAutoW_comp {g : Nat} {fixW07 : Bool} {p q : Fin 10 → Fin 10}
    (hp : IsAutoW g fixW07 p) (hq : IsAutoW g fixW07 q) : IsAutoW g fixW07 (p ∘ q) :=
  ⟨hp.1.comp hq.1,
   fun i j hij => (hp.2.1 (q i) (q j) (fun h => hij (hq.1 h))).trans (hq.2.1 i j hij),
   fun hf => by
     have hq07 := hq.2.2 hf
     have hp07 := hp.2.2 hf
     have hq0 : q 0 = 0 := Fin.ext hq07.1
     have hq7 : q 7 = 7 := Fin.ext hq07.2
     refine ⟨?_, ?_⟩
     · change (p (q 0)).1 = 0; rw [hq0, hp07.1]
     · change (p (q 7)).1 = 7; rw [hq7, hp07.2]⟩

def lift17Fun (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10) (k : Fin 17) : Fin 17 :=
  if k.1 = 0 then 0
  else if hk : k.1 < 7 then ⟨1 + (pA ⟨k.1 - 1, by omega⟩).1, by omega⟩
  else ⟨7 + (pW ⟨k.1 - 7, by omega⟩).1, by omega⟩

private lemma lift17Fun_inj {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) :
    Function.Injective (lift17Fun pA pW) := by
  intro a b hab
  unfold lift17Fun at hab
  by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
  · exact Fin.ext (by omega)
  · simp only [ha0, ↓reduceIte, hb0] at hab
    split_ifs at hab <;> have h0 := congrArg Fin.val hab <;> dsimp at h0 <;> omega
  · simp only [ha0, ↓reduceIte, hb0] at hab
    split_ifs at hab <;> have h0 := congrArg Fin.val hab <;> dsimp at h0 <;> omega
  · simp only [ha0, ↓reduceIte, hb0] at hab
    by_cases ha7 : a.1 < 7 <;> by_cases hb7 : b.1 < 7
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv
      have hp : pA ⟨a.1 - 1, by omega⟩ = pA ⟨b.1 - 1, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (hpA hp); dsimp at hinj
      exact Fin.ext (by omega)
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv; omega
    · simp only [ha7, hb7, ↓reduceDIte] at hab
      have hv := congrArg Fin.val hab; dsimp at hv
      have hp : pW ⟨a.1 - 7, by omega⟩ = pW ⟨b.1 - 7, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (hpW hp); dsimp at hinj
      exact Fin.ext (by omega)

noncomputable def lift17Equiv {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) : Fin 17 ≃ Fin 17 :=
  Equiv.ofBijective (lift17Fun pA pW)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨lift17Fun_inj hpA hpW, rfl⟩)

private lemma lift17Equiv_zero {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) :
    lift17Equiv hpA hpW 0 = 0 := by
  simp [lift17Equiv, lift17Fun]

private lemma lift17Equiv_A {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) (i : Fin 6) :
    lift17Equiv hpA hpW ⟨1 + i.1, by omega⟩ = ⟨1 + (pA i).1, by omega⟩ := by
  apply Fin.ext
  simp only [lift17Equiv, Equiv.ofBijective_apply, lift17Fun]
  have h1 : (1 + i.1) ≠ 0 := by omega
  have h2 : 1 + i.1 < 7 := by omega
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  have hi : (⟨1 + i.1 - 1, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
  rw [hi]

private lemma lift17Equiv_W {pA : Fin 6 → Fin 6} {pW : Fin 10 → Fin 10}
    (hpA : Function.Injective pA) (hpW : Function.Injective pW) (w : Fin 10) :
    lift17Equiv hpA hpW ⟨7 + w.1, by omega⟩ = ⟨7 + (pW w).1, by omega⟩ := by
  apply Fin.ext
  simp only [lift17Equiv, Equiv.ofBijective_apply, lift17Fun]
  have h1 : (7 + w.1) ≠ 0 := by omega
  have h2 : ¬ (7 + w.1 < 7) := by omega
  simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  have hw : (⟨7 + w.1 - 7, by omega⟩ : Fin 10) = w := Fin.ext (by dsimp; omega)
  rw [hw]

private lemma comap_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : Nat) (hCF : G.CliqueFree n)
    (e : α ≃ β) : (G.comap e).CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hTcl ha hb (fun h => hxy (congrArg e h))

private lemma comap_compl_cliqueFree {α β : Type*} {G : SimpleGraph β} (n : Nat) (hCF : Gᶜ.CliqueFree n)
    (e : α ≃ β) : (G.comap e)ᶜ.CliqueFree n := by
  classical
  intro T ⟨hTcl, hTc⟩
  refine hCF (T.image e) ⟨?_, by rw [Finset.card_image_of_injective _ e.injective, hTc]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h := hTcl ha hb (fun h => hxy (congrArg e h))
  exact ⟨hxy, h.2⟩

private lemma comap_degree_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph β} [DecidableRel G.Adj] (e : α ≃ β) [DecidableRel (G.comap e).Adj]
    (a : α) : (G.comap e).degree a = G.degree (e a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e x) (fun x hx => by
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx ⊢; exact hx)
    (fun x1 _ x2 _ h => e.injective h) (fun y hy => ⟨e.symm y, by
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hy ⊢
      exact hy, e.apply_symm_apply y⟩)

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

def adjAW (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10) (i j : Nat) : Bool :=
  if h : i < 6 ∧ j < 10 then
    decide (H.Adj ⟨1 + (pA ⟨i, h.1⟩).1, by omega⟩ ⟨7 + (pW ⟨j, h.2⟩).1, by omega⟩)
  else false

private lemma exists_max_nat (B : Nat) (P : Nat → Prop) (hne : ∃ n, P n)
    (hbd : ∀ n, P n → n ≤ B) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  have hEx : ∃ d, d ≤ B ∧ P (B - d) := by
    obtain ⟨n, hn⟩ := hne
    have hnb := hbd n hn
    exact ⟨B - n, by omega, by rwa [show B - (B - n) = n by omega]⟩
  let d0 := Nat.find hEx
  have hd0 := Nat.find_spec hEx
  refine ⟨B - d0, hd0.2, fun n hn => ?_⟩
  have hnb := hbd n hn
  by_contra hlt
  have hdlt : B - n < d0 := by omega
  have hspec := Nat.find_min hEx hdlt
  exact hspec ⟨by omega, by rwa [show B - (B - n) = n by omega]⟩

private lemma exists_lexmax_orbit (g : Nat) (fixA2 fixW07 : Bool) (symOrder : List (Nat × Nat))
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] :
    ∃ (pA0 : Fin 6 → Fin 6) (pW0 : Fin 10 → Fin 10),
      IsAutoA fixA2 pA0 ∧ IsAutoW g fixW07 pW0 ∧
      ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
        IsAutoA fixA2 al → IsAutoW g fixW07 aw →
        lexValNat (adjAW H (pA0 ∘ al) (pW0 ∘ aw)) symOrder ≤
        lexValNat (adjAW H pA0 pW0) symOrder := by
  let P : Nat → Prop := fun m =>
    ∃ (pA : Fin 6 → Fin 6) (pW : Fin 10 → Fin 10),
      IsAutoA fixA2 pA ∧ IsAutoW g fixW07 pW ∧ lexValNat (adjAW H pA pW) symOrder = m
  have hne : ∃ m, P m := ⟨lexValNat (adjAW H id id) symOrder, id, id, isAutoA_id fixA2, isAutoW_id g fixW07, rfl⟩
  have hbd : ∀ m, P m → m ≤ 2 ^ symOrder.length := by
    rintro m ⟨pA, pW, _, _, rfl⟩
    exact Nat.le_of_lt (lexValNat_lt _ _)
  obtain ⟨m, ⟨pA0, pW0, hpA0, hpW0, hm0⟩, hmax⟩ := exists_max_nat (2 ^ symOrder.length) P hne hbd
  refine ⟨pA0, pW0, hpA0, hpW0, fun al aw hal haw => ?_⟩
  have h1 := isAutoA_comp hpA0 hal
  have h2 := isAutoW_comp hpW0 haw
  rw [hm0]
  exact hmax _ ⟨pA0 ∘ al, pW0 ∘ aw, h1, h2, rfl⟩

def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

def checkAutoA (fixA2 : Bool) (p : List Nat) : Bool :=
  (List.range 6).all (fun i =>
    decide (getAt p i < 6) &&
    (if fixA2 then decide (getAt p i < 2) == decide (i < 2) else true) &&
    (List.range 6).all (fun j =>
      if i == j then true else decide (getAt p i != getAt p j)))

def checkAutoW (g : Nat) (fixW07 : Bool) (p : List Nat) : Bool :=
  (if fixW07 then decide (getAt p 0 == 0) && decide (getAt p 7 == 7) else true) &&
  (List.range 10).all (fun i =>
    decide (getAt p i < 10) &&
    (List.range 10).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEb10 g (getAt p i) (getAt p j) == symEb10 g i j)))

private lemma checkAutoA_lt {fixA2 : Bool} {p : List Nat} (hc : checkAutoA fixA2 p = true)
    {i : Nat} (hi : i < 6) : getAt p i < 6 := by
  unfold checkAutoA at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1.1

private lemma checkAutoA_isAuto {fixA2 : Bool} {p : List Nat} (hc : checkAutoA fixA2 p = true) :
    IsAutoA fixA2 (fun i => ⟨getAt p i.1, checkAutoA_lt hc i.2⟩) := by
  have hpair : ∀ i j : Fin 6, i ≠ j → getAt p i.1 ≠ getAt p j.1 := by
    intro i j hij
    unfold checkAutoA at hc
    have h1 := List.all_eq_true.mp hc i.1 (List.mem_range.mpr i.2)
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.1 (List.mem_range.mpr j.2)
    have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, decide_eq_true_eq] at h2
    exact h2
  refine ⟨fun i j hij => by by_contra hne; exact hpair i j hne (congrArg Fin.val hij), fun hf a => ?_⟩
  unfold checkAutoA at hc
  have h1 := List.all_eq_true.mp hc a.1 (List.mem_range.mpr a.2)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  have hfix := h1.1.2
  rw [hf] at hfix
  simpa using hfix

private lemma checkAutoW_lt {g : Nat} {fixW07 : Bool} {p : List Nat} (hc : checkAutoW g fixW07 p = true)
    {i : Nat} (hi : i < 10) : getAt p i < 10 := by
  unfold checkAutoW at hc
  rw [Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1

private lemma checkAutoW_isAuto {g : Nat} {fixW07 : Bool} {p : List Nat} (hc : checkAutoW g fixW07 p = true) :
    IsAutoW g fixW07 (fun i => ⟨getAt p i.1, checkAutoW_lt hc i.2⟩) := by
  unfold checkAutoW at hc
  rw [Bool.and_eq_true] at hc
  have hpair : ∀ i j : Fin 10, i ≠ j →
      getAt p i.1 ≠ getAt p j.1 ∧
      symEb10 g (getAt p i.1) (getAt p j.1) = symEb10 g i.1 j.1 := by
    intro i j hij
    have h1 := List.all_eq_true.mp hc.2 i.1 (List.mem_range.mpr i.2)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.1 (List.mem_range.mpr j.2)
    have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => by by_contra hne; exact (hpair i j hne).1 (congrArg Fin.val hij),
    fun i j hij => (hpair i j hij).2, fun hf => ?_⟩
  have h07 := hc.1
  rw [hf] at h07
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h07
  exact h07

def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := 15 + i * 10 + j
      let v := 15 + getAt al i * 10 + getAt ag j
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

def symClausesAux (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsA.getD ai []
    let ag := autsW.getD gi []
    let pairs := diffPairsAux al ag symOrder d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux symOrder autsA autsW specs nv'

private lemma symChainClauses_sound {al ag : List Nat}
    (hal : ∀ i < 6, getAt al i < 6) (hag : ∀ j < 10, getAt ag j < 10)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      75 ≤ nv →
      (∀ (i j : Nat), i < 6 → j < 10 →
        a (15 + i * 10 + j) = r1 i j ∧ a (15 + getAt al i * 10 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < 6 ∧ p.2 < 10) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ 75 ≤ p ∧ a p = prefOk) →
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
    have hij : i < 6 ∧ j < 10 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < 6 ∧ p.2 < 10 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := 15 + i * 10 + j
      set v := 15 + getAt al i * 10 + getAt ag j
      have hu_lt : u < 75 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < 75 := by have := hal i hij.1; have := hag j hij.2; omega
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
          have ha1_rows : ∀ (i' j' : Nat), i' < 6 → j' < 10 →
              a1 (15 + i' * 10 + j') = r1 i' j' ∧ a1 (15 + getAt al i' * 10 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : 15 + i' * 10 + j' < nv := by omega
            have h2 : 15 + getAt al i' * 10 + getAt ag j' < nv := by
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

private lemma symClausesAux_sound {g : Nat} {fixA2 fixW07 : Bool}
    {symOrder : List (Nat × Nat)} (hOrd : ∀ p ∈ symOrder, p.1 < 6 ∧ p.2 < 10)
    {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hLex : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA fixA2 al → IsAutoW g fixW07 aw →
      lexValNat (adjAW H al aw) symOrder ≤ lexValNat (adjAW H id id) symOrder)
    {autsA autsW : List (List Nat)}
    (hAutsA : autsA.all (checkAutoA fixA2) = true)
    (hAutsW : autsW.all (checkAutoW g fixW07) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      75 ≤ nv →
      (∀ (i j : Nat), i < 6 → j < 10 →
        a (15 + i * 10 + j) = adjAW H id id i j) →
      (∀ sp ∈ specs, sp.1 < autsA.length ∧ sp.2.1 < autsW.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux symOrder autsA autsW specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsA.length ∧ s.2.1 < autsW.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsA.getD ai [] ∈ autsA := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have haw_mem : autsW.getD gi [] ∈ autsW := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAutoA fixA2 (autsA.getD ai []) = true :=
      List.all_eq_true.mp hAutsA _ hal_mem
    have haw_chk : checkAutoW g fixW07 (autsW.getD gi []) = true :=
      List.all_eq_true.mp hAutsW _ haw_mem
    let alFn : Fin 6 → Fin 6 := fun i => ⟨getAt (autsA.getD ai []) i.1, checkAutoA_lt hal_chk i.2⟩
    let awFn : Fin 10 → Fin 10 := fun j => ⟨getAt (autsW.getD gi []) j.1, checkAutoW_lt haw_chk j.2⟩
    have hlex1 := hLex alFn awFn (checkAutoA_isAuto hal_chk) (checkAutoW_isAuto haw_chk)
    have ha_ext : ∀ i j, i < 6 → j < 10 →
        a (15 + i * 10 + j) = adjAW H id id i j ∧
        a (15 + getAt (autsA.getD ai []) i * 10 + getAt (autsW.getD gi []) j) = adjAW H alFn awFn i j := by
      intro i j hi hj
      constructor
      · exact ha i j hi hj
      · have hltA := checkAutoA_lt hal_chk hi
        have hltW := checkAutoW_lt haw_chk hj
        have h1 := ha (getAt (autsA.getD ai []) i) (getAt (autsW.getD gi []) j) hltA hltW
        rw [h1]
        unfold adjAW
        rw [dif_pos ⟨hltA, hltW⟩, dif_pos ⟨hi, hj⟩]
        rfl
    have hchain := symChainClauses_sound
      (fun i hi => checkAutoA_lt hal_chk hi)
      (fun j hj => checkAutoW_lt haw_chk hj)
      symOrder d none nv a true hnv ha_ext hOrd
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsA.getD ai []) (autsW.getD gi []) symOrder d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i j : Nat), i < 6 → j < 10 → a1 (15 + i * 10 + j) = adjAW H id id i j := by
      intro i j hi hj
      have hlt : 15 + i * 10 + j < nv := by omega
      rw [ha1_agree _ hlt, ha i j hi hj]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2

def extraClause : Nat × Bool → Nat × Nat
  | (v, true) => (bit v, 0)
  | (v, false) => (0, bit v)

private lemma extraClause_sound {a : Nat → Bool} {nv : Nat} {p : Nat × Bool}
    (hlt : p.1 < nv) (ha : a p.1 = p.2) :
    validCl a (extraClause p) ∧ allBitsBelow nv (extraClause p) := by
  rcases p with ⟨v, b⟩
  dsimp only at hlt ha
  cases b <;> dsimp only [extraClause]
  · refine ⟨⟨by simp, ⟨v, Or.inr ⟨by simp [testBit_bit], ha⟩⟩⟩, ?_⟩
    intro w hw
    rcases hw with h1 | h2
    · simp at h1
    · simp only [testBit_bit, decide_eq_true_eq] at h2; omega
  · refine ⟨⟨by simp, ⟨v, Or.inl ⟨by simp [testBit_bit], ha⟩⟩⟩, ?_⟩
    intro w hw
    rcases hw with h1 | h2
    · simp only [testBit_bit, decide_eq_true_eq] at h1; omega
    · simp at h2

def checkInstanceExtra (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat)
    (extra : List (Nat × Bool)) (chunks : List Nat) : Bool :=
  let clqCls := clqWits.filterMap (clqClause g)
  let degCls := degWits.filterMap (degClause g)
  let h3Cls := if isH3 then filterMask h3Mask h3Clauses else []
  let symCls := filterMask sMask (symClausesAux symOrder autsA autsW specs 75)
  let extraCls := extra.map extraClause
  match loadTree depth (clqCls ++ degCls ++ h3Cls ++ symCls ++ extraCls) with
  | none => false
  | some t => runSteps tokBits chunkBits t (.mk 0 0 chunks) steps

def checkInstance (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat) (chunks : List Nat) : Bool :=
  checkInstanceExtra g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask [] chunks

private lemma mem_filterMap_exists {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (hy : y ∈ xs.filterMap f) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp at hy
  | cons x rest ih =>
    simp only [List.filterMap_cons] at hy
    cases hx : f x with
    | none =>
      rw [hx] at hy; dsimp only at hy
      obtain ⟨z, hz, hfz⟩ := ih hy
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | some v =>
      rw [hx] at hy; dsimp only at hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨z, hz, hfz⟩ := ih hrest
        exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩

private lemma W_adj_symEb10 {g : Nat} {H : SimpleGraph (Fin 17)}
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    {u v : Fin 10} (huv : u ≠ v) :
    H.Adj ⟨7 + u.1, by omega⟩ ⟨7 + v.1, by omega⟩ ↔ symEb10 g u.1 v.1 = false := by
  unfold symEb10
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hidx : v.1 * (v.1 - 1) / 2 + u.1 = v.1 * (v.1 - 1) / 2 + u.1 := rfl
    simp only [hlt, ↓reduceIte]
    exact hW u v hlt
  · exact False.elim (huv (Fin.ext heq))
  · have hn : ¬ (u.1 < v.1) := by omega
    simp only [hn, hgt, ↓reduceIte]
    exact (H.adj_comm _ _).trans (hW v u hgt)

theorem with_canonical_lexmax (g : Nat) (isH3 : Bool) (symOrder : List (Nat × Nat))
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3 : isH3 = true →
      (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1))
    {P : Prop}
    (hcont : ∀ (H' : SimpleGraph (Fin 17)) [DecidableRel H'.Adj],
      H'.CliqueFree 5 →
      H'ᶜ.CliqueFree 4 →
      (∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7) →
      (∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩) →
      (∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩) →
      (∀ i j : Fin 10, i.1 < j.1 →
        (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false)) →
      (isH3 = true →
        (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
        (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1)) →
      (∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
        IsAutoA isH3 al → IsAutoW g isH3 aw →
        lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder) →
      P) :
    P := by
  obtain ⟨pA0, pW0, hpA0, hpW0, hLex0⟩ := exists_lexmax_orbit g isH3 isH3 symOrder H
  let e : Fin 17 ≃ Fin 17 := lift17Equiv hpA0.1 hpW0.1
  let H' : SimpleGraph (Fin 17) := H.comap e
  have : DecidableRel H'.Adj := Classical.decRel H'.Adj
  have hK5' : H'.CliqueFree 5 := comap_cliqueFree 5 hK5 e
  have hI4' : H'ᶜ.CliqueFree 4 := comap_compl_cliqueFree 4 hI4 e
  have hDeg' : ∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7 := fun v => by
    rw [comap_degree_eq]; exact hDeg (e v)
  have hN0' : ∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩ := fun i => by
    change H.Adj (e 0) (e ⟨1 + i.1, by omega⟩)
    rw [lift17Equiv_zero, lift17Equiv_A]; exact hN0 (pA0 i)
  have hW0' : ∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩ := fun w => by
    change ¬ H.Adj (e 0) (e ⟨7 + w.1, by omega⟩)
    rw [lift17Equiv_zero, lift17Equiv_W]; exact hW0 (pW0 w)
  have hW' : ∀ i j : Fin 10, i.1 < j.1 →
      (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false) := by
    intro i j hij
    have hne : i ≠ j := Fin.ne_of_lt hij
    change H.Adj (e ⟨7 + i.1, by omega⟩) (e ⟨7 + j.1, by omega⟩) ↔ _
    rw [lift17Equiv_W, lift17Equiv_W, W_adj_symEb10 hW (hpW0.1.ne hne), hpW0.2.1 i j hne]
    simp [symEb10, hij]
  have hH3' : isH3 = true →
      (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1) := by
    intro his
    obtain ⟨h0, h14⟩ := hH3 his
    have hpA2 := hpA0.2 his
    have hpW07 := hpW0.2.2 his
    have hw0_eq : (⟨7 + (pW0 0).1, by omega⟩ : Fin 17) = 7 := Fin.ext (by dsimp; omega)
    have hw7_eq : (⟨7 + (pW0 7).1, by omega⟩ : Fin 17) = 14 := Fin.ext (by dsimp; omega)
    have h0' : ∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2 := by
      intro a
      change H.Adj (e ⟨1 + a.1, by omega⟩) (e ⟨7 + (0 : Fin 10).1, by omega⟩) ↔ a.1 < 2
      rw [lift17Equiv_A, lift17Equiv_W, hw0_eq, h0 (pA0 a)]
      have hd := hpA2 a
      simpa using hd
    have h14' : H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1 := by
      have h1_0 : (1 : Fin 17) = ⟨1 + (0 : Fin 6).1, by omega⟩ := rfl
      have h2_1 : (2 : Fin 17) = ⟨1 + (1 : Fin 6).1, by omega⟩ := rfl
      have h_adj14 : ∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 14 ↔ H.Adj ⟨1 + (pA0 a).1, by omega⟩ 14 := by
        intro a
        change H.Adj (e ⟨1 + a.1, by omega⟩) (e ⟨7 + (7 : Fin 10).1, by omega⟩) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W, hw7_eq]
      have hp0 : (pA0 0).1 < 2 := of_decide_eq_true ((hpA2 0).trans (by decide))
      have hp1 : (pA0 1).1 < 2 := of_decide_eq_true ((hpA2 1).trans (by decide))
      have hpne : pA0 0 ≠ pA0 1 := hpA0.1.ne (by decide)
      have hp01_val : (pA0 0).1 ≠ (pA0 1).1 := Fin.val_ne_of_ne hpne
      rcases h14 with hA1 | hA2 | hcard
      · by_cases h0z : (pA0 0).1 = 0
        · left
          rw [h1_0, h_adj14 0]
          have hx : (⟨1 + (pA0 0).1, by omega⟩ : Fin 17) = 1 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA1
        · right; left
          rw [h2_1, h_adj14 1]
          have hp1z : (pA0 1).1 = 0 := by omega
          have hx : (⟨1 + (pA0 1).1, by omega⟩ : Fin 17) = 1 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA1
      · by_cases h0o : (pA0 0).1 = 1
        · left
          rw [h1_0, h_adj14 0]
          have hx : (⟨1 + (pA0 0).1, by omega⟩ : Fin 17) = 2 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA2
        · right; left
          rw [h2_1, h_adj14 1]
          have hp1o : (pA0 1).1 = 1 := by omega
          have hx : (⟨1 + (pA0 1).1, by omega⟩ : Fin 17) = 2 := Fin.ext (by dsimp; omega)
          rw [hx]; exact hA2
      · right; right
        calc (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card
            ≤ (Finset.univ.filter fun b : Fin 6 => H.Adj ⟨1 + b.1, by omega⟩ 14).card := by
              refine Finset.card_le_card_of_injOn (fun a => pA0 a) (fun a ha => ?_) (fun a _ b _ h => hpA0.1 h)
              simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha ⊢
              exact (h_adj14 a).mp ha
          _ ≤ 1 := hcard
    exact ⟨h0', h14'⟩
  have hLex' : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA isH3 al → IsAutoW g isH3 aw →
      lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder := by
    intro al aw hal haw
    have eq1 : adjAW H' al aw = adjAW H (pA0 ∘ al) (pW0 ∘ aw) := by
      funext i j
      unfold adjAW
      by_cases hij : i < 6 ∧ j < 10
      · simp only [hij]
        apply decide_eq_decide.mpr
        change H.Adj (e (⟨1 + (al ⟨i, hij.1⟩).1, by omega⟩ : Fin 17)) (e (⟨7 + (aw ⟨j, hij.2⟩).1, by omega⟩ : Fin 17)) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W]; rfl
      · simp [hij]
    have eq2 : adjAW H' id id = adjAW H pA0 pW0 := by
      funext i j
      unfold adjAW
      by_cases hij : i < 6 ∧ j < 10
      · simp only [hij]
        apply decide_eq_decide.mpr
        change H.Adj (e (⟨1 + (id (⟨i, hij.1⟩ : Fin 6)).1, by omega⟩ : Fin 17)) (e (⟨7 + (id (⟨j, hij.2⟩ : Fin 10)).1, by omega⟩ : Fin 17)) ↔ _
        rw [lift17Equiv_A, lift17Equiv_W]; rfl
      · simp [hij]
    rw [eq1, eq2]
    exact hLex0 al aw hal haw
  exact hcont H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex'

theorem refute_canonical (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat)
    (extra : List (Nat × Bool)) (chunks : List Nat)
    (hOrd : symOrder.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true)
    (hAutsA : autsA.all (checkAutoA isH3) = true)
    (hAutsW : autsW.all (checkAutoW g isH3) = true)
    (hSpec : specs.all (fun sp => decide (sp.1 < autsA.length) && decide (sp.2.1 < autsW.length)) = true)
    (hCheck : checkInstanceExtra g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask extra chunks = true)
    (H' : SimpleGraph (Fin 17)) [DecidableRel H'.Adj]
    (hK5' : H'.CliqueFree 5) (hI4' : H'ᶜ.CliqueFree 4)
    (hDeg' : ∀ v : Fin 17, 6 ≤ H'.degree v ∧ H'.degree v ≤ 7)
    (hN0' : ∀ i : Fin 6, H'.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0' : ∀ w : Fin 10, ¬ H'.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW' : ∀ i j : Fin 10, i.1 < j.1 →
      (H'.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3' : isH3 = true →
      (∀ a : Fin 6, H'.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H'.Adj 1 14 ∨ H'.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H'.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1))
    (hLex' : ∀ (al : Fin 6 → Fin 6) (aw : Fin 10 → Fin 10),
      IsAutoA isH3 al → IsAutoW g isH3 aw →
      lexValNat (adjAW H' al aw) symOrder ≤ lexValNat (adjAW H' id id) symOrder)
    (hExtra : ∀ p ∈ extra, p.1 < 75 ∧ aOf H' p.1 = p.2) :
    False := by
  have hOrd' : ∀ p ∈ symOrder, p.1 < 6 ∧ p.2 < 10 := by
    intro p hp
    have h1 := List.all_eq_true.mp hOrd p hp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  have hSpec' : ∀ sp ∈ specs, sp.1 < autsA.length ∧ sp.2.1 < autsW.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  let a0 := aOf H'
  have ha0 : ∀ (i j : Nat), i < 6 → j < 10 → a0 (15 + i * 10 + j) = adjAW H' id id i j := by
    intro i j hi hj
    simp only [a0, adjAW, hi, hj, and_self, ↓reduceDIte, id_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact aOf_AW hi hj
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hOrd' hLex' hAutsA hAutsW specs 75 a0 le_rfl ha0 hSpec'
  have hAllValid : ∀ cl ∈ clqWits.filterMap (clqClause g) ++
      degWits.filterMap (degClause g) ++
      (if isH3 then filterMask h3Mask h3Clauses else []) ++
      filterMask sMask (symClausesAux symOrder autsA autsW specs 75) ++
      extra.map extraClause, validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1234 | h5
    · rw [List.mem_append] at h1234
      rcases h1234 with h123 | h4
      · rw [List.mem_append] at h123
        rcases h123 with h12 | h3m
        · rw [List.mem_append] at h12
          rcases h12 with h1 | h2
          · obtain ⟨w, _, hw⟩ := mem_filterMap_exists h1
            have hclq := clqClause_sound hK5' hI4' hN0' hW0' hW' hw
            exact validCl_agree hclq.1 hclq.2 hAgree
          · obtain ⟨w, _, hw⟩ := mem_filterMap_exists h2
            have hdeg := degClause_sound hDeg' hN0' hW0' hW' hw
            exact validCl_agree hdeg.1 hdeg.2 hAgree
        · by_cases his : isH3
          · simp only [his, ↓reduceIte] at h3m
            have hm := mem_filterMask h3m
            obtain ⟨h0', h14'⟩ := hH3' his
            have hh3 := h3Clauses_sound h0' h14' cl hm
            exact validCl_agree hh3.1 hh3.2 hAgree
          · simp [his] at h3m
      · exact hSym cl (mem_filterMask h4)
    · rw [List.mem_map] at h5
      rcases h5 with ⟨p, hp, rfl⟩
      have hex := hExtra p hp
      have hex_sound := extraClause_sound hex.1 hex.2
      exact validCl_agree hex_sound.1 hex_sound.2 hAgree
  unfold checkInstanceExtra at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (clqWits.filterMap (clqClause g) ++
      degWits.filterMap (degClause g) ++
      (if isH3 then filterMask h3Mask h3Clauses else []) ++
      filterMask sMask (symClausesAux symOrder autsA autsW specs 75) ++
      extra.map extraClause) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ (loadTree_all hAllValid hload) hCheck

theorem refute_of_checkInstance (g depth tokBits chunkBits steps : Nat) (isH3 : Bool)
    (clqWits degWits : List Nat) (h3Mask : Nat)
    (symOrder : List (Nat × Nat)) (autsA autsW : List (List Nat))
    (specs : List (Nat × Nat × Nat)) (sMask : Nat) (chunks : List Nat)
    (hOrd : symOrder.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true)
    (hAutsA : autsA.all (checkAutoA isH3) = true)
    (hAutsW : autsW.all (checkAutoW g isH3) = true)
    (hSpec : specs.all (fun sp => decide (sp.1 < autsA.length) && decide (sp.2.1 < autsW.length)) = true)
    (hCheck : checkInstance g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask chunks = true)
    (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj]
    (hK5 : H.CliqueFree 5) (hI4 : Hᶜ.CliqueFree 4)
    (hDeg : ∀ v : Fin 17, 6 ≤ H.degree v ∧ H.degree v ≤ 7)
    (hN0 : ∀ i : Fin 6, H.Adj 0 ⟨1 + i.1, by omega⟩)
    (hW0 : ∀ w : Fin 10, ¬ H.Adj 0 ⟨7 + w.1, by omega⟩)
    (hW : ∀ i j : Fin 10, i.1 < j.1 →
      (H.Adj ⟨7 + i.1, by omega⟩ ⟨7 + j.1, by omega⟩ ↔ g.testBit (j.1 * (j.1 - 1) / 2 + i.1) = false))
    (hH3 : isH3 = true →
      (∀ a : Fin 6, H.Adj ⟨1 + a.1, by omega⟩ 7 ↔ a.1 < 2) ∧
      (H.Adj 1 14 ∨ H.Adj 2 14 ∨ (Finset.univ.filter fun a : Fin 6 => H.Adj ⟨1 + a.1, by omega⟩ 14).card ≤ 1)) :
    False :=
  with_canonical_lexmax g isH3 symOrder H hK5 hI4 hDeg hN0 hW0 hW hH3 fun H' _ hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' =>
    refute_canonical g depth tokBits chunkBits steps isH3 clqWits degWits h3Mask symOrder autsA autsW specs sMask [] chunks
      hOrd hAutsA hAutsW hSpec hCheck H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun _ hp => by cases hp)

end OMA.R55

private def clqWits_g7 : List Nat := [63,95,159,111,175,207,119,183,215,231,123,187,219,235,243,3845,197381,7685,15369,61449,245777,245793,245825,245889,3377,196889,196913,57425,57489,57441,57505,57537,114849,180273,180369,180321,180385,180417,229473,229537,229569,4388,4420,4484,4424,4488,4400,4432,4496,4448,4512,4544,8460,8484,8516,8580,8520,16652,16676,16708,16772,33036,33060,33092,33156,8728,8744,8776,8840,8752,8784,8848,8800,8864,16916,16932,16964,17028,16920,16936,16968,17032,16944,16976,17040,16992,17056,17088,33292,33304,33320,33352,33416,33328,33360,33424,33376,33440,17428,17444,17476,17540,33804,33860,33924,66584,66600,66632,66696,132108,132120,132136,132168,132232,18452,18468,18500,18564,34828,34836,34852,34884,34948,67620,67652,67716,67624,67720,133132,133140,133156,133188,133252,133144,133160,133192,133256,133168,69652,69668,69700,69764,69672,69680,69712,69776,69728,69792,135188,135204,135236,135300,135192,135208,135240,135304,135216,135248,135312,135264,135328,73748,139276,139284,139336,568,600,664,616,680,2092,4148,4180,4244,4208,4272]
private def degWits_g7 : List Nat := [6407055,6407823,6407951,6409743,6529425,6530577,484755,485011,486035,486547,490515,456853,452373,453397,453909,456981,454165,456213,457237,457749,1950103,1950487,1952791,1803161,1803929,1804953,1807001,1805465,1807513,1808537,1804057,1805081,1807129,1805593,1807641,1808665,1805849,1807897,1808921,1809433,7734171,7734683,7735707,7737755,7734939,7735963,7738011,7736475,7738523,7739547,7735067,7736091,7738139,7736603,7738651,7739675,7736859,7738907,7739931,7740443,7210781,7213853,7212317,7214365,7215389,7212573,7214621,7215645,7216157,5792671,5793183,5794207,5796255,5793439,5794463,5796511,5794975,5797023,5798047,5793567,5796639,5795103,5797151,5795359,5797407,5798431,5798943,3697057,3699105,3700897,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,61251,63299,2127683,2156355,64323,2128707,121667,2153283,6314819,2157379,2159427,122179,2153795,6315331,2159939,2160963,2218307,6347075,65091,192067,323139,2158147,2387523,325187,2160195,2389571,2418243,326211,2161219,2390595,383555,2415171,6576707,2419267,2421315,384067,2415683,4512835,2421827,2422851,2480195,6608963,724677,921285,1707717,235205,1709765,755397,952005,1738437,984773,1771205,6883013,3016389,5113541,3802821,5899973,6948549,432837,756421,953029,1739461,985797,1772229,2820805,3017413,3803845,5900997,6949573,758469,955077,1741509,3805893,5903045,758981,760005,956613,1743045,989381,2824389,1806533,986693,2559557,988741,3081797,760389,1284677,989765,3083333,6633541,2371015,4468167,5254599,6303175,2176455,2373063,4470215,1586631,6305223,6563271,4471239,2636231,4733383,6564295,6826439,1847751,2896327,3940807,6037959,1354951,1846471,6565063,3421383,5518535,6567111,6038727,1849543,1910983,3942599,6039751,113991,4275527,372039,2207047,4533575,5320007,6368583,5778759,4306247,2438471,4535623,5322055,6370631,2897223,3683655,5780807,6829383,6628679,4307271,4536647,4798791,5323079,6371655,5781831,6629703,375879,1162311,1621063,4537415,5323847,3486791,5583943,2472007,4569159,5355591,6633543,7419975,797641,1321929,2370505,4467657,1584073,2632649,4729801,3156937,5254089,6302665,2372553,4469705,6304713,4989897,5514185,6562761,5776329,6824905,7349193,1845705,3680713,5777865,367305,1153737,1612489,5282505,1645257,2403017,1845961,3418825,5515977,6564553,3680969,5778121,7350985,3420873,5518025,374985,1620169,1677513,6592713,3709129,5806281,7379145,1906889,5839049,3938505,3713225,3745993,3942601,113481,4275017,6306633,4299593,4528969,6363977,4303689,863049,4533065,1649481,2698057,4795209,5319497,6368073,1846089,3681097,5778249,4305737,4535113,6370121,6566729,6628169,6890313,4307273,6371657,4561225,5347657,6396233,1907017,6625609,7412041,6035785,6400329,6629705,7416137,375369,4504137,5290569,4536905,5323337,5782089,4561481,1677897,5347913,6396489,5806665,1907273,5577289,6625865,3742281,5839433,7412297,6036041,1878601,3713609,5810761,1911369,5581385,6629961,3746377,5843529,3942985,6040137,3486281,5583433,7418441,7615049,4569161,7387209,6633545,7419977,6658121,5871689,7444553,6068297,4003913,6101065,8132681,1610699,1643467,1840075,2888651,4985803,3675083,5772235,6820811,1611211,1643979,1840587,3413451,5510603,6559179,3675595,5772747,6821323,3936715,6033867,366283,1152715,1382091,1644235,1872587,1905355,3936971,6034123,1905867,3937483,6034635,4298571,6362955,6395211,5805387,1905995,6624587,7411019,6034763,4560459,5346891,6395467,5805643,7378507,1906251,6624843,5838411,6886987,7411275,6035019,7607883,7443531,6067275,4002891,6100043,7672907,2886605,4983757,6556621,3673037,6818765,1838541,4984269,3673549,5770701,6819277,3934669,6031821,364237,1150669,1347277,1380045,2428621,3215053,3411661,5508813,6557389,3673805,7343821,1903309,3934925,6032077,7080653,7604941,1903821,3935437,6032589,3967181,6064333,3999949,6097101,6127821,6360909,5771085,1903949,6032717,1904205,6032973,6917197,4000845,6097997]
private def symOrder_g7 : List (Nat × Nat) := [(0,1),(0,4),(0,0),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,1),(1,4),(1,0),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(1,9),(2,1),(2,4),(2,0),(2,2),(2,3),(2,5),(2,6),(2,7),(2,8),(2,9),(3,1),(3,4),(3,0),(3,2),(3,3),(3,5),(3,6),(3,7),(3,8),(3,9),(4,1),(4,4),(4,0),(4,2),(4,3),(4,5),(4,6),(4,7),(4,8),(4,9),(5,1),(5,4),(5,0),(5,2),(5,3),(5,5),(5,6),(5,7),(5,8),(5,9)]
private def autsA_g7 : List (List Nat) := [[0,1,2,3,4,5],[1,0,2,3,4,5],[0,2,1,3,4,5],[0,1,3,2,4,5],[0,1,2,4,3,5],[0,1,2,3,5,4]]
private def autsW_g7 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,4,5,7,6,8,9],[0,1,2,3,4,5,7,6,9,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,6,7,9,8],[0,1,3,2,4,5,7,6,8,9],[0,1,3,2,4,5,7,6,9,8],[5,4,2,3,1,0,8,9,6,7],[5,4,2,3,1,0,8,9,7,6],[5,4,2,3,1,0,9,8,6,7],[5,4,2,3,1,0,9,8,7,6],[5,4,3,2,1,0,8,9,6,7],[5,4,3,2,1,0,8,9,7,6],[5,4,3,2,1,0,9,8,6,7],[5,4,3,2,1,0,9,8,7,6]]
private def specs_g7 : List (Nat × Nat × Nat) := [(1,0,16),(2,0,16),(3,0,16),(4,0,16),(5,0,16),(0,1,16),(0,2,16),(0,3,16),(0,4,16),(0,5,16),(0,6,16),(0,7,16),(0,8,16),(0,9,16),(0,10,16),(0,11,16),(0,12,16),(0,13,16),(0,14,16),(0,15,16)]
private def chunks_g7 : List Nat := [
0x56e3bd7019c68a2ecb5a9ab4ad4c6adab71deb80ce3351705ad4d5a56a6356d5b8ef5c0671928b32d6a6ad2b531ab6adc77ae0338c545796b535695a98d5b18a569cad318c52b045616a5a5314f18b4f95662acb5a9ab4ad4b4a629e31ab63169f2bd65716a5a5314f18c62d3e571ca92d6a6ad0b42a485416b53168540ca72d6a6ad0b4a60a7294c5ad4c5a5305310a52d4b4a60a519405ad4d5a56a5a5314f18d5b18b4f940b27cb52d298a78c63169f27ce4f16b535695a98d5b18a4f1c9d318c527444e16a5a5314f18b4f938626cb5a9ab4ad4c6ad89b3134631341260c526024b96b535695a98d5b12e6258c625824a96a5a5314f18b4f92a6250c525024996b535695a9694c53c6356c62d3e49ac922d4b4a629e318c5a7c9239225ad4d5a56a6356c629227240c631490111e5a9694c53c62d3e47988d2d6a6ad2b531ab6234c4618c46048b2d4b4a629e3169f22cc4518a4504892d6a6ad06118c25ad4c3008602d6a6ad0b4a605f28be5ad4c5a5302f105e2d4b4a605d18ba5ad4d5a1682e105c2d6a62d05b18b65a9682d085a2d29816442c96b535682b0c562d6a615442a96b535685a5302a14542d6a62d29814c82996a5a530290c522d6a6ad0b414482896b53168280c502d4b413c4279694c09c2138b5a9ab413462696b530982130b512c2259694c0942128b499ecbb385820b05ad4d5a0923124b5a984810905ad4d5a1694c08e511cb5a98b4a6046208c5a9694c08a3114b5a9ab42d04420885ad4c5a086310cb52d04210845a5302088412d6a62d05b18805ad4d5a56a6356d5b8ef5c08090fc770fc21e16b535695a98d5b56e3bd701e243b1dc3b08703b87010dcb5a9ab4ad4c6adab71deb80dd21b0ee1b04322d6a6ad2b52d298a78c6adab73169f1deb80c9c1896a5a5314f18c62d3e3b86280c0b5a9ab4ad4c6adab731477ae030505e6318a3b85e30b8b52d298a78c5a7c2e305a5ad4d5a56a5a5314f5326356d5b98b4fd403bd714dd395085e1805c1886407602c2d6a6ad2b531ab6adc77ae02b4856630ee15082a2d4b4a629e3169f0a4c1496b535695a98d5b56e3bd701984aa094b5a9ab4ad4c6adab71deb80cc1f503e5ad4d5a56a6356d5b8ef5c06607280e2d6a6ad2b531ab6adc77ae03303540696b535695a98d5b56e3bd7019818a030b5a9ab4ad4c6adab71deb80cc0950125ad4d5a56a6356d5b8ef5c0660428082d6a6ad2b531ab6adc77ae03301540296b535695a9694c53c6356d5b98b4f8ef5c0660a036749bc7509f33d97718a02ad9c16044168062c13219112580576fdd575dc1765c371067c222d6a6ad2b52d298a7a9931ab6adcc5a7c77ae0330501b3a4de0b02d3a84f99ecb14055b3803160392641003c321d80d2245ca729b310970886604844a44a72b52a2890f4310e2749c0286fe1116b53d4d5a56a5a5314f5326356d5b98b4fd523bd7019d720a036749bc1605a7509f33d96280ab670062c0724c82007a52195563b01a449722e5395d5366212e569280bd2222024360442cacc3bf088b52d298a78c5a7ea0a84b10501b378b20e5a4c96b535695a9694c53d4c98d5b56e62d3f500ef5c0581686550962590574e1894de42d2d6a6ad2b52d298a7a9931ab6adcc5a7ea01deb80b01b3a4de0b42b0e8c4a869b2ca9cd85a5ad4d5a56a5a5314f18d5b56e62d3f500ef5c0660a036749d4278a02a81a4c85a5854244f02d2d6a6ad2b52d298a78c6adab73169f1deb80ceb9312970501b3a4de0b2963a84f99c0f04050156ce1cc972540d4391144c5c2749405c9918d1d200bc4d4a204aa52ceba1b0f52440e23cf61cf9325ad4e5a5314f18c62d3f505523b97355d43511715240b32d6a6ad2b52d298a78c6adab73169f1deb80cc1406ce93a84f140557980d7f88f7f0457f45d7e8895fca76200fe4c96b535695a9694c53c6356d5b98b4f8ef5c066108280d9d26f1d427ccf658ab670b816064448122587407820580e6169884a93255a628ca603b0cc31824fe3fa22144228bb430388513c37f0b0b5a9ea6ad2b52d298a78c6adab73169faa477ae033ae4210501b3a4de0b04f0c432aac890244b0e80f040b01cc2d31095798634ecb94c2ba0a094429111c412220c3af05be4c96b535695a9694c53c6356d5b98b4fd403bd71509640a036749bc10962169d427cce1c8a02ad9c01c141615e538152d9207c9f649857c2c2d6a6ad2b52d298a78c6adab73169fa8077ae01406ce937aa12c8213a84f99cb10b450156ce0e4c4a5c03a5a0a0b0ab46d1cb78632547380c9323e9d10f8585ad4d5a56a5a5314f18d5b56e62d3f500ef5c06750964108280d9d26f162169d427ccf658726252e280ab670074b0b9050580516623332481fc4993222039408bc501e8f80f16f24835f0b0b5a9ab4ad4b4a60c6adab731477ae0330501b3a4ea13c501540a2cc5e8f49d8f09067365996b535695a9686356d5b98a3bd70198280d9d27509e280aa05334483364ec7d82ccb5a9ab4ad4b4a629e31ab6adcc5a7ea01deb80cc1406ce937821a84b22c4ea13e67b2c2d0e450156ce3129700c5917296828f20b0992cc4634449a0680280937c078b792417f8585ad4d5a56a5a5314f18d5b56e62d3f500ef5c066040280d9d26f04350965511627509e16872280aa6252e01d2cd3d47520c692a484a0e6d4d4a1df2ccb5a9ab433849340a4c96b535685a530208880a0366f4cf670b22e038e0b0b5a9ab4ad4b4a629e31ab6adcc5a7ea01deb80cc1406ce9378ea13c501540d01432a84b22c439f0425ad4d5a56a5a5314f5326356d5b98b4fd403bd70198282885950965511634e5366252e150574b0427409e2b1bb33d961cd9c028082dc140d974598704c956058b2531e2d3c97255464f92431bec920f041f06cb5a9ab4ad4b4a629e31ab63169f96c923f4f9245e5d16b531694c53c6318b4f8ee0a0633389f67008259742419c231664c956058b2d3d4631a4a9212a39bea03f2ccb5a9ab4ad4b4a629ea64c6adab73169f1deb80cc1401667b2c4f142ce010ea16c4b0b0b22c69ca6e0a34ec533c4702c59298f169e4b92aa327c9218df64907813f9745ad4d5a1694c53d4c98c62d3f500ef5096458828741bb4e09f338734d80967188470544cc140d966241a66788e09f06cb5a9ab42d29833847348e5996b535695a9694c53d4c98d5b56e62d3f500ef5c0660a1d06ed7f605425916227cce1cd834e00967536620544580b050ae2d8876116657497240e12490ea08b2208362bf06cb52d298a7a99318c5a7ea01dea12c8b112c8eafec0a72c1a6cc40a88b255f615c73b0ade4c8a246803e5996b535695a9694c18d5b56e3bd70198100100a533c992d4b4a629ea64c5a7ea0a84b2afe9ca6cc42288b254ab2501a991c5ad4d5a56a6356d5b98a3bd70199fe452044881048203115cb5a9ab4ad4b4a629ea64c6adab73169f1deb80cc310c889084143a0dd1444f99ecb036ce16c57a6e9c2c03c0e804024580a811b7ee4baaebb82e5bb2e1b9836b8ae7b8ee8b02c10b0f43c45917c0bb14a2b0a9a20e5c9949d2401929f8585ad4f535695a9694c53c6356d5b98b4fd523bd70199894b82818865558434b0a26e9d13389f6701a2d8ae150204b02d4d1184c920531ea4716621cc835a8251196669922388a058cfc570486bb74b9b7adbb70c5996b53d4d5a56a5a5314f18d5b56e62d3f548ef5c0660a0ae6252e1886555842288554b1ba740213391c2792d6701a2d82d2d4c246086090d67b1f07a9224781c27f264b5a9ab4ad4b4a629e31ab6adcc5a7c77ae03399ecb312970a8511584fb3a9603c100345b1d8960588c238042547344d10278940091e1385929863039fa7f02e1158815f91c5ad4d5a56a5a5314f18d5b56e62d3e3bd715c878268d26201e080503a92c4bd7889a1e8917e61984411284e10c428000df238b5a9ea6ad2b52d298a7a9931ab6adcc5a7ea91deb80ceb9050310caab22421144dd3a267b2c4fb380d15c3c1346903c102c2ba0a075a7065af29b2fcc3abcc41d873ab897450b62510c448701df8ae5ad4f535695a9694c53d4c98d5b56e62d3f548ef5c0660a063559ba7401333d962787425d9c07820580e74e5366212a2b8ec471724cbd045a609d92809214880e029f15cb5a9ea6ad2b52d298a7a9931ab6adcc5a7ea91deb80cc142c0102c4091429caacdda6cb999cc4b38952ac5b4c2c022ec1800458045d4d0122657f5f4914086bb08161c05be4c96b535695a9694c53c6356c62d3e53310c1312c51227ea055fd8160d84c59383713c42a276e8e05c5bd6ddb807f264b5a98b4a629e3169f374e8050c418c4f7f1fe799fd1148f2ac5d5fd8a29ae4716a5a5314f18b4f896078203992a2b8c6ff3cc459568cc4572d4b4a629e3169f460102ac957a08b48d82b96b535695a9694c53c6356d5b98b4f8ef5c028288a02b9b933d9c47062190438084b5a9ab4ad4b4a629e31ab6adcc5a7ea01deb80cea12cacb2c43b0f03d016e4716b539694c53c6318b4fd415496750d54c1dcb5a9ab4ad4b4a629e31ab63169fa80140cc5015c5137021a84b22c4390ec3c01721096b535695a9686356c0a066280ae289b933d97670420891c3b8542601f6084b5a9ab40f04d03ca4716a5a5314f18b4f80a048222c05207ac772d6a7a9ab4ad4b4a629e31ab6adcc5a7ea9052ab0ceb92245015c513700d99ecbb385a084a51dc8e1d0bb01409160ba270c70f429312dfb92eab82e5baeecb9ae10d6e7b8a2eba2e323ec0b0499b081920f8425a9694c53d4c98b4f8205812b4e1894db0c71a4750a2bc19765a9694c53d4c98b4f81b658b40ac5e4788422c56ef18e1a9614e5366252e559174b1ea350243b00a8e8d232d7409f2e8b5a9ab4ad4b4a629ea64c6adab73169f30cbe052b80cc5015c513700d99ecb1d4a5b3876168050ec4c2c010a729b31096239de44d102ac9e0083be4716a5a5314f18b4f938529888592aec0deee884a73c8e2d6a7a9ab4ad4b4a629e31ab6adcc5a7ea9052ab08433ae48914057144dc03667b2ece168ba23874360b91dc0fe3b96b535695a9694c53c6356c62d3e0480a068b42c14a4702a4157e081f27e85248dc97501972dd7765cd73dd06f9b829837c8e2d6a7a9ab4ad4b4a629e31ab6adcc5a7ea923c7b1d858296aa3d6b80cc8e310ab0a5314c01019895048a24350e4289e2740c08f91c5ad4f535695a9694c53c6356c62d3f54d5e0a1b955d5c284cf6581b6714a2d0ee5d82a47c5a2108a63bb63d86a7a91c6252e091574b2fe082fc2f9e82f2f64f2264b00a980cc31f1dcb5a98b4a629e3169f050dc14267b2c0db38bb0ec090142920858b7eeaafee0baee3bb2e2b87a5d96a5a5314f5326318b4f9604e0286e14b4e4cf65d37671894b8b54b0204a8124b22485bb4479eebe007cbb2d6a62d298a7a99318c5a7e67b2c50b38760345a0144c0ec101dc9c2188242c963129b75c2e2c29c00f8ee5ad4d5a56a5a5314f5326356c62d3e348ea1e09a580515e17e0853957d37571883b92e4e10c8678ba2d4b4a629e3169f055db23c7e1ecf558ee5ad4f535695a9694c53c6356d5b98b4fd520a55619d722b8a0289126e01b33d9c2d0423487826850078203ad78618ee0df084b5a9ea62d298a7a99318c5a7ea937014aae67b2c50b380d16821b78ba3600901476160662ee1710812a6e9c2c0290d6eabb2eb09f842325bc3a55f5655a5360b5a9ab42d298a78c5a7c0db784f024052085804029b92eab96ebbb2e6b9ee837ce03704e14c5403003e5d96b53d4d5a56a5a5314f5326356d5b98b4fd536f01b658b55557044c222139706d583200a3b0b0330254dd385806a14dd9755d613f2e8b5a9ea62d298a7a99318c5a7ea9050dcaac5099ecb2e40db385a0844c0ec0f2c0101d29c1de9b72cbe310951d8960551022c944782be10d5f574204139241dcb52d298a78c5a7c05050dc0340999ecbb385816821844422e876856141dcc40a49504361096b53d4d5a56a5a5314f5326356d5b98b4fd534d932475555c0621986444d38b6e4772d4b4a62993141437267b2ece1605a2e821312e4baa9bb96eba70b0bb035b9a17b9c82ba381096b53d4d5a56a5a5314f5326356d5b98b4fd52148286e55533d975c067670b0448b45d020580ec4ad390842e0ad36210f609260351287c1ea4881c480422c8bd1e08ccb0ee2ff084b52d298a78c5a7c1103c2941755e15412aaac2e425c9765f986550caa2d6a6ad2b52d298a78c6ad8c5a7c2e0bc30039c4496b535685a0ac2a8a02889e068aea15cb5a9ea6ad2b52d298a78c6adab73169fa82a9390e215814a842eaaab80c42f0cc3003b60a16b53d4d5a56a5a5314f5326356d5b98b4fd52599c4725715c828718aa6c0782681e08162580eb55d3834d3614574625783292e5f986130e757903571285b222862244010c3800633f050b5a9ab4ad4b4a629e31ab63169f4500f0408049d2625d0e4310f2709d27c06c103561723297431a6baaec21416a5a5314f18c62d3e4b0e887a248997e6198443100409124a90a0054262d6a7a9ab4ad4b4a629ea64c6adab73169faa4e2390e3360b31585515eb8ae4280984c0ec1003cb02c474a72aba6cc4230963f01440d2c45864ab2adabcbe2010f42d0d2789c01c67e0a16b53d4d5a56a5a5314f5326356d5b98b4fd52711c86c1c6131660a0ac2a8ae260775c02007962580e955d394d9884b1f81455928d5b57d605f4b2534c62d82621d626b888a1534400d7c282d6a6ad2b52d298a78c6adab73169f190c41303bb2eb90400f40c961d1150a0134aca243d0b4349e2700702f8505ad4d5a56a5a5314f18d5b56e62d3e6252f5c8554b5740801e95a2a4b0ec5f55f5716e5b20c1401a3494487a168693c4e00e11f0a16c1b1055946920d25ad4d5a1694c18c628b6530b0620cc0801e5612c3b02c299c4721b03a17e5f0ea39a596058331086b38b8b40d9610e21403fc282d6a62d2609405b2a0c5ad4c5a18c6298826076560200792c3a20609a0c9d4c1280b7340cb5a9ab4ad4b4a629e31ab63169f192ba3104cb2d032b08c0400f04d22258941d90b448121c40d1acf83d8f523c910381be9d16b5316927cb02d95062d6a6318c5130c40400f2b0962507442d791917a231222893a9a065ad4f535685a5314f5326318b4fd525984c711c86c1c6260ac2a8762b81e08160588e94e5574d9884b1f80a0b40988481a0c85a24b5958bd2f2460c8912745109fc142d6a62d25d940432af45ad4c5a4af2788655e4b5a9ea6ad2b52d298a78c6adab73169faa4c41301303c1010874259ca5ac64ab6af30cbe200884588c75aaaae0339465910ca6350d7008470dfad695a2a0814435acb5a9ab4ad4b4a629e31ab63169f270c41300f040742589401c9e43dca71eafab4644ad1528ba8316b53d4d5a56a5a5314f5326356c62d3f549b0719c472166130762b0aa261605881e08539558e94d9884b2268821a7e13c4a3940a00e2d14a2e8267b88447bb227f40cb5a9ab4ad4b4a629e31ab63169f1cc9544d10434c32f8c0278942008821402c1f85ad4d5a56a5a5314f5326356c62d3e5984c6c1c6711c826077658aa2b8ac07820585394d9884b2060a1fa7c9227e1200714a831284e2588b25a86900369440909fc1468d7a1dda01a0c5ad4f535695a9694c53d4c98d5b18b4fd535fd80131c4720286c1c659d82260762b0aa581634e5574d98846203615896320c819144880ee558e4e3b821f40cb5a9ea6ad0b4a629ea64c63169faa426388e4360e32cc4c0ec57b2c5503c102c0b11d29caae9b310965e56b250ac4410b25414ab064abaaf2f8c020077488ec3c48c16e5017f8285ad4f535695a9694c53d4c98d5b18b4fd52711c86c1c6598981d8ae2b5962a81e08160588e94e5574d9884b158c01280712a85b915790d5697a320ee5b16e761e22dca0463260a122349f039f050b5a9ab42d298a7a99318c5a7d792cc26388e4360e31303b1585503c102c074a729b310965ac732548b2f90d6008018d1e07fad65ad4f535695a9694c53d4c98d5b18b4fd525984c711c86c1c6260762b8ac2a81e081605880e3a53955d366212cb593c85b94e455f568c88aa569614446026f19e22dca12a08cc38cfd6b2d6a6ad0b4a629e318c5a7cc41303b03c101d09643d1244c9425407729c8abc86ab4642dcb64552b4b06e2888c04de33c8f11705b5ac2feb596b535685a5302f9e82d8bd2825e3ab00f04064ab874456af200be4b945ad4c5a5314f5326318b4f84c6c1c6598981d820585394d9884b2f289a244e61792d6a62d298a7a993169f2cc26360e32948f1303b040b0a729b310f75e5cabaf25ad4d5a56a5a5314f5326356c62d3e6c1c6711c85994a260764e5962a8ae07820580e94e5366212a4b2248592ebe1865f180401103ba2c0122a460be321e877ca22d8afdca2d6a6ad2b52d298a78c6adab73169f218992ccbf2f4c4a5eb81de960cd7c178ee3d05c1e85f5d8025f8ae11446b14cb28abf040f93ec3d0a8932c8090a447ebe16b539694c53c6318b4fd5355166a2ccb4a6299318c5a729b310964410d5e56bcc10e5074078e70715802d6a6ad2b52d298a7a9931ab63169f27a9c23ca5a6cc4250f75f8455e45e118ee3d2c532c5c2880200faf25ad4d5a56a5a5314f18d5b18b4f8284a12e4f2fcbaaf2229382313b629966ba1a221440170f72d6a7a9ab4ad4b4a629ea64c6adab73169faa4e3390d838857158550244b3dc26a569c4ce9b2c41003cc4aa8951cc8bae0271093b18e0c2ad31464a24350e4289d2780816f84c5ad4f535695a9694c53d4c98d5b56e62d3f5484c719c8711b14a8ae2b0ab4e0134d896999885882007917555564a8e75c5727ba7631bf8f33fa2291e558ba98a320a3145113a868cfcf72d0c531297a5923041302510a2893b5a765a9694c53c62d3e099894bd96049174b04e078203992a7b8c6f31568c8ec3302593dcb52d298a78c5a7cc4a5c09a580f041234c0951d8942ac1244111429e6ab2ba1c07103767b96b53d4d5a56a5a5314f18d5b18b4fd522598809d975501e081162d0663992a13a60919563b41c090d47c1ea4881c481ee0ff09cb52d298a78c5a7ede18cc412ecb1cc102560e2ad191d86604a61396b535685a5314f53262d3e721c66c1c42b8ad4a8aa04d3825a674d81e081883992a130c6ff4582d0262145407f098b5a9ab42d298a7a993169f390e3360e215c56a54550269c12d33a6c0f040c41cc954d013098ab859e81680be1316b535685a5314f53262d3e6c1c4721c765d2a2a8ae2b53804d3625a666201e082303992a9a0263b04d0b3d02d027c262d6a7a9ab4ad4b4a629ea64c6adab73169faa6c5360e2390e3a545515c56a7009a6c4b4ccc40481303c102c473256aaaaeb8ae4264411142827119807faacae8701c40d16f84c5ad4d5a1694c18c628b452a14c00bc7a0bebf58e482027e58d5fd81625837600b5a9ea6ad2b52d298a7a9931ab6adcc5a7ea944111428d8388e438eaa0c69515ab8ae69ca6c13049e3168a58b2acae8701c56b09f84e5ad4f535695a9694c53d4c98d5b56e62d3f54938721c66c1c5628ac2bd2a2a8134e09699d365881e098255555639d715c84c4f2268713af18b452c5956574382d62e04e488d87f8cfc262d6a6ad0b4a6299314d8388e438e951545615e9c7fa018029bab05d114121c1885940d29f8f196b53d4d5a56a5a5314f18d5b56e62d3f549386c1c4721c74a8aa2b0ae040122313a25a6686a265881f5555639d715c84cff403560bb5d2fa3894c06887c262d6a62d298318c52945a5f57e1789009981316b535695a9694c53c6356c62d3e049894bd2c0812a9a1568c25e5121a872144e93c046d342d4b47a21310889a5bc07840f2d4b4a629ea64c5a7c3a12e9ca6e0a310134cebf22c954d1e31cde42aea8ba668d2641a09e42d4b47ec428a08f196a5a5314f53262d3f505bc31d42590e7153fd165382d08427d3609d5342d4b4a629e3169f0e8c412d332553db78631cd342ade38a66928689e893d2d4b478c428188f1a381a26824d0b5a9ab42d298a78c5a7ea03104b0eaa1794344f073790522ad3318dfa108a58a8cc32cc823c4611d7901fa665a968f20850491e4b793c0a785a9694c53c62d3e6209713156f288503c12318e69241e52d4b446ede18c737e84289911316b535685a5314f18b4fd40625961d0961ed43050a455c4e8da396f0c64a8e7133f4228b452c5847afcbf8be7a0b62f0020ff828b52d298a78c5a7ebf828c412c952ac8b89c5a7ec73b791a944f138c68d0e71492272d4b4a629e3169fa81e5a844b3105a82abf22c9589ea88a4631cd1aac14629155f8344a12a82d4b4a629e3169f3104baa0958206349073829d0516b535695a9694c53d4c98d5b56e62d3f5024a8e54259167515976f0c74e570198e751c0c0c536f18843b89e099e2790b62e00a13faa0b52d298a78c5a7cc412de5aa095496de18c7378def2bc839dbc920ea82d4b4a629e3169fafc8b255e54bca5a9694c53c62d3e7da0845a29d2d6a7a9ab4ad4b4a629e31ab6adcc5a7ea92c8b01545615eaa0eab80ec3c02714ad7e080410b5eccb3453396b535695a98d5b18a7d1fc48a65b2d6a7a9ab4ad4b4a629ea64c6adab73169faa45aafc0daa85bae02ca6a5b442a8a5430a74b0a729b312972548ca5804058509884399ca6b0cdb3605410f8585ad4e5a5314f18c62d3f5485c164b75fd542d5348801b540082c5da155d575dd81b14562f2a82d6a62d298a64c6314b01605ba729b3108c058509883899ca6b0cd936052bdda5a9694c53d4c98b4f87c4a960625394db2a82d6a7a9ab4ad4b4a629ea64c6ad8c5a7ea90b2bf16a9aaa80d16e5b44c9ea542eaa2c5bb4c9288040f8b0a729b312972329605a621402ff2d96a5a53022d8a65882511460126ed2d4b4a60cf344452d8a5ad4c5a18c21d501506d74dd5765d6baa0b5a98b4a6299318c52c05bafe9ca6cc4a5c8c2529605850aa2c329a6700af544c00b0e96f01e4b0cb52d298364d8148b5416b53d4d5a56a5a5314f5326356d5b98b4fd535f8b44e5541601b4ad715cd342dd3a181614e5366252e4612a4a52c0b008284c421cce2c94d304b75d5775e57b5f08ec0b04370a8091b6400c8078f7e5b2d16716076b780f2cce5ad4c5a5300b4cf310a66c0e96f01eb988b5a9ab42d2983182a0fae9ba804baeec2883633cd311e34e96b535695a9694c53c6356c62d3e86a16879384f52b0a68b4a62993169a218a5ad4f535695a9694c5326356d5bd7f6012c2d5536098806d554d1355c5841658762d3a1705e1801c01f0b0b5a9ea6ad0b4a629ea64c62c096168c4046e9ba80da6883bac5b26a9fbb2a9aa836a765c1403b36cd93605414a9505fd3b6f5d20888112d6a62d2983189d29819b1d14e96b531694c01c0581a531e952d6a731aa8198d4a96812d29d2d425ad4f5306a7,
0x5853178e7b4eceb42d2600e018396580e020fa1818d16d39131894bc2e0801e4a8f2bd2fa9a8802806e09e01605003070041f43031a2da72263129785c102541614d7e880e0e5961e0701518808dd36fdc97544d705cb75dd9735c373dc5745c6190ac02061139654e70040501c99c02624eb39e2614ace13ad0b4ad35e42e2729c2c18823d260a8110f45f07c475dd9d1cbc020280e5960e80e020581a004625bf725d5135c172dd7765c3735c573dc774581608361e070190acc42f2c491e171394e2ca7289c4c5840c867c0200c7d00804318c48b626a7100e828018396580403808160696fdc9755c172dd7765c3735c573dc7740361d8122a01c040e44718c1a87c119044d83b1711ad114013f06c0301c040b0151ee2f30460180e0205901104ff981d0500307267b2c2e14c0201c040d0e5312dfb92eab384eb42d289ae0b96ebb4e9c178b02c83bbb009b86e60d43eb8ae73d2e3ba05cb02c106c1d118ce10c0528ac23748f0649b2710d1af8360a0060e4ce2a00e02036010761501214956040a672d9d685a5698bc2e9e82e09990081cb2c7d0d00706c2c2d01008c9b24c0225913438951a4c55b075194c32fc804511d228151e3a010280e0043e868160ea5a02034ad84b18a5fa2488a18329004a9288a0e4615c23050030707d0d0070101b0b0c60422da7226008722ac93024952b11242c23138a039474124c22f480221220348b5e97e0dc4004c27e01028018a8038080db42d133e2e91a22bbec08c1400c1c99ecb1f434150070101b0b0c60422da722600823020951209443480134741e4e515ace13ad0b4ad3174153d08d170f50322c0bf8040a0060e5965e97e3e8682a00e02036160e43a96863021168044a12b4e21a24c4c5c98a5f0f00a91446a6c7d9ea51024361f43581a0614019f1341400c1c08c7d0d05401c040b008318108b495a7226008e51d0494788b5e9355f83710013e0040a09c2a0a2011002072cb124645f067289201839338fb1698d4e44cb5a681b96a09d9cd1241400c1c99ecb1f4230d0540102c318080422d2569c898484551622d7e1e4672d57a4d6ce0dc13f0900a0060e4cf658fa118682a00e02058630100845a4ad391309072d9c270a23b0182dafcc11161ba58090cc05f1201400c1c14c7d0d0540102c020c60422d1d095a7226120491912c22d7a4d43716c5004f624006b5a683ec5a1b8a0635385a827132c4905003070531f434150040b008318108b4742569c5fa2622d2c1916b4d0b50dc5004f4240280e4cf6585c298682a00e0203616160728214e59c275a028c4d69005698ec2e8bc2412a0b116119284da58858cc0914496847c230500307267b2c2e14c34150070101b0b0b0394100269cb384eb405125226b4802b4c761745e054232289c4c10a198122893108f8900a0060e0950bdd22a0094bc4c268683ec5a63538f0d0030a8080ba9c2c8300a409406801838088081609b0b8354b98d135385805414812f0b0030700f044040ec2a068090a521602801838020a80381c299ca270a21a0361609426805006c1400c1c99c04150070382e14ce5b384eb42d2b4c5e1204a1c83423c1627196119272b0c4b7eea89ae0bae9c2c2ec286e1b8ee209f8680a0060e4ce1a036020a80381c170a6479cb6709d680a369004265a61d89a5a0bd168203482d4e18a4e44c329884b12a88a284a04fc48050030105401c0e0b8533944e0f49c0d181a0280e330392ec40f4140703d128720d0a1a02801839338082a00e0d81c170a672d9c275a028ae7690042608d699682f2d8c4e43d05003072670105401c0e0b853396ce13ad0662d2b4c5e5c9951192b2b0c4b92ea89ae5bae9c2c2ecb98a3b9ee804f8680a0060e4cf658082a00e0705c299cb6709d680a22c5a514859698b43b0bc0d8e41a11eb9aec23138c4b0e9583a212d03e5c67a8d60944d4e160155bf755c175dd970dc42df06c1400c1c99ecbb62d906c041500703853396ce13ad0162d20b2d31c85e058341192762083b6810b8c2ab7eeab82ebbb2e1b8823e1a028170a6b991e0b138ba1c3400c1c0440f0103b0a81a0242948580a0060e4ce020a80381c170a672d9c275a1695a62f0362332acb11e4e02d706c1400c1c99ecb0105401c0e0b853396ceb4051162d28a6d31685e0741b31011b7ee4baa261dae0b96eba70bd2c0b20eeecb86e60d6e2b9c09b8ee815843e0d82801839338082a00e0705c299cb6709d685a5698bc0d85456020b912a4782d806c1400c1c99c04150070382e14ce5b384eb42d2b4c5e4ad272708f662a0d8280e5961800e2a0fb139641dd380d44c6252e1542e0d872728a6040e402156470583107a09a7a49b1a20b5007f0101407030010071507d89cb20ee9c06a26312970aa1706ce514c081c88e2ac2c1892524da8634226a403e0dc4e593194e44cd2844d31c2c1644104c41102801838270a21800e2a008260fb139641dd3913188151560281653d41b00c1c0c07d89cb20ee9c898c40a81b14439014a70120020280e5976c5b21800e2a0fb13964728774e0a61c0351301062094390361e8422c844312416d11249b6003f06c1400c1cb2ed8b66271f4542c83ba701a898c4a5c2a85c08024726b893b69210e43d06f6110280e00e2a06072c4e3e964298701dd38040351309439188098361a042208443135844a4249b5be06c1cb2ed8b6520022da224936bd2110280e5976c5b204042312416d11249b44c0841cb2ed8b640867893b692140420a0381844e3e9640d539131894b8550b810390422083631318229966608622019906cc93204810420427249a7044b5ed1082706c1cb2c1189c7d2c82aa7226a5e17b781b4dd1f0e43d0d01390340a039658a42a042038602ac4e589641dd39131894b8550b8440d010165bc0da6e8f87a1a027d01c1400c520c05589cb12ca9c898c40a82c29c4915c91181bd6ec4827923b0580a0060e596470e713962291f25911f4e44c620547e920070aa53bec4a13c0c0721e89209a461bf86005003070301542c14a272c41629cb227a9c898c40a906121f51cdbca8ae0a0060e5962d8a4538602ac4e589ce59078110a81dd380d01113188098821b9921a1ac220080c036498e4d401fc4905003070520c05589cb12ca9c898c40a8492442c120cf3449e181d51ce23b8580a006160602a8a42444e589654e44c6205415892301666813c578515e57b5f3ee278b47382611082221900286809f1241400c1c14a221cdd430920a0060e5976c5b2180aa2944e589654e44c6252e150570b9703018e4f17648c4b120e6de89e211ce098442a07a2c81039352d3126315b49286fc2c0b8302c8b1a72263102a294490b0f63a01a68340e596300bc1805c589641e1e47607a2e00ad1249123c9e270300b81a30342408c1805c671905896419068028aeb0b01400c1c088541480e0b82ca72263129785c491f40f040b401c755b069258c32fcc2314731c8652049543d1221413e0382801838160a4110a81081c5285d4e44c6252e24c2e3e81e0800e048e64a0c2208263bc2cf40b5e01c1400c1c0382e14c611786f23ce3271ab1c98570c20a038c20e4d5106f050030700e0b8533748f370d20a0d3af2bdaf8e227186128726a9981644e394e70b075a700989873310132f04911010014942010a0af8c20a0060e59629058110a81081c5285c29d39131894b8925642e078204a80e39928869f83c8ac0b2d04788c7a9f2c20b209a9c145795ed7c2245221418640d4512c229f01c1400c1cb2e2d14822150490ec0e046e9b7ee4ba8a50b853b82e5bacb2bb03ab9ae1026e7b88320f2e8b8d6515813e1602801839658a8108a437c4c110583081c170a74e45a590921d87408dd36fdc975013705cb75879765cd7086573dc5745c7600ad60acac4312479384c03361097c2205003072cb312970b02214854086171840e124531f40f0406f1687101c7325212602161086322877254ac3f11e1e4760581223c6a3d42fe3782801839658a83e81e081683a92cb60d25f9846198a3b0e4398ca8b919045c710500307267b3813312970b02215217184491f40f040b41bc752596c1a4c22fe0830cc51c88c1cc654a5172548043c17e3782801838211894b8a50b81c0801e038e64a41831c26452764a95886a3c9b14581bc14072cb0c0a7152272c4b20329c0ee263102a0143d04c420d0c832c46b0c20a0060e596110a42a04230860538ab13962595381dc4c6205438810160b41e8b83f088a92aaa80de4c9225d9a22413ceac460d8e615f0b00372dd9759da1f94f1b15440fc440feac087e00c2c04c44108cc0d15154d575588676c8875dc1605c180ae5905838826210886ba471050031482215021038711862d0b0131084435c463560308b42e1e47a0bc41c41400c1cb2c3b12452150c4046e9b7ee4ba80e0b2e0b96eb0b8532caec0eae6b8409b9ee20f032ba2e3b0056b05656218923c98272c206433e308280183815076290a81081207062172c490a4b2124418828018a42a04205862070a61124220501cb2c30152272c4b20ec2c0c43d04c34110cc334488862018583f088388b8a2a96a628e433b6eb910d0c41400c1c0b8521502102c220c0572c4b20ec2c184311c47e1704452d4c51d45219db75c88e044018fe363923218031f844759da765cb219431b0715216388fe4429a22180304d441714a519491bddd221d850fc018d83fb9431bc1cb2c2c184130f53f30c2018881619a1a2802e3aced3b29f0fe4429ad18448118d53384420ae0e5961e858098882186866a031050030702e1482115229acc31088570e8b20b049312011028018383ec5a258a45a0580801e6212839bccf40c64517262bcf570af580c23ba77a15c1003cc420cac43513479361c4802881260c358d64115c14070520b831150570ee2a134b01f4750402c2d0c45b069258bf308c51c865000812009543fa188060e5960480e1718808dd36fdc97544d705cb75d3916dd9735c21e06573dc5745c7600ad60b12c41304e11f610320bf15c7c20c1610ac0a0060e596170a42a063169641d8740480e1e02374dc9755cb75dd8195ccb42cb739077470310501c148540b0c4a5e170c4070ee2a1d47d040b42596c1a4bf308c51c865000812009543f81882801838110961704229058620923e81e080e64a3ccf40c645062a00269d9584aa6c86945c0c4030702a4cc62482801838620961d0a40782039928f43cc450c618a763bc43100c1cb2c7d312970c0b42b217034b94793603c10314762550d44c7128812b8620e077150ea3e8e661968b6202200c092b007180e0a006270a2278a42a0167084140845307060e028019c22a1be291b4270a227816a08414070e138052154db1385013c0a50380a0062a0382901c2a9b4270a227816b0701437c543644e14450030e0e0281884429842270a0018382a9c02a0a2063403050520882100ce014c4e140541440c5862019c26f8ac308814084031381c088e13805013c0a50380a0a82b042019be270a006202200cd936c5618420a0a20189c709c02809e05201c0703189cb12ca9c898c40ac2100c221f9b86e5b26d4562489f05c493605c3b05f797401860108063f03933c4e589654e44c620561504430d9c760ae2f1de2f81054b822b0aa73ec220c42100c7e072cb08a272c4b20f4571705b0f0f21645e000a9704556fc482ec9170f4309e82e1dc215c30084031f81c89cb12ca9c898c40ac2a0880515c403d0f117c59008a9705bf70c561249262ba11062108063f03933d9713962591d8771df675381e0bc2f87f1300a0402621a84209ac24b7ed9153e15c30084031f81cb2e272c4b20f4393b0ef3b83f17c3c178082a5c11585539ee1106201d97139625953913188158541094e5400a1c87a761de770262f8bc210680619020ec212a03100c7e072cb89cb12ca9c898c40ac2a0849274c9f73849109d11584f04c3d014403d0f117d8b00f84254062018fc0e5971396259539131881585410892211b04fba42b09ec50261e80a201e8788bfd0843100c7e072272c4b2a72263102b0a9cf27dcd15817088056685f3c4ec16ee10828188fc0e4cf1396259539131881585430806540b56759e09da2215a7141e0300bc030421a00a219ae6a08e20ab6aeab82b8d551b185b8e56f077c03731d01bc42b862308fc0e44e589654e44c620562b95c4910c2b006dd13ed9892e4540315c311840389cb1218b215822a70178989f3102b0a80571c4966447274d43390a440a4d95c0a060300c23f0060e5976c44e589e16c9641ed39131894b8561542e2b9e62c80054b8449122df0922438e669ac2a1fd6d14249b30395bc8f86fc572a0311847e072cb89cb12c803180573ccf01643d000a96f9c21244824891334d63f8a141780193e4f0628944e595391318849a12a2a41414856088553c0f30c41c16627000b2a7226310a9248577009f27825b0ae4c9227f20a4490a92a0860880318060a150188383f4cf65db04344e58db22b164161894b8561542e01953670267386e220a66b00c20a8aa3a98a595c0b93e3898a7b90e8812690db41df00c141fc6ca2dde0bc9d241fb0c49f2481a1487e381e57062540fc0e44e58964430582b18815854018b6798b254924dd3664f89301c0ef21207f8fe36024a186e2803e07f2a4312a07e072272c4b22182c158c405c2b0a89f00c403cc596d0498060678c9d428881c41250c371401f01f9520a0623f03913962595391318815b6c4936e4f82e2a36224bf532181cb2c3189cb12ca9c898c40a8862a07e1845d3cc603b43d10003a0fc0a0622944e589654e44c62056150fc4911a829225738c4fb882488af29b0fd1946b0a22e0261b8680180fc7e050520549f26d122787e38fc0a039658a45490c490fc0a93c4f9368930861845d0c4ed3ce272c4b20f4400f29c016260acc479520a039658a45706313962590994e44c620544c91a82922430c22e9da7987a200b401e8863f48941044c8282915c1883965db046c4e58964265b27da0b4e0956d1231358062582158544990c805856258d645936513e6c092e2140d10e56f23e9b8721e94409887c860502e14c522b83107267b2ed83ace52c4b2132d90eeceb4039a72d289ad33105d1782a014a91f892235003eedab0093b06c2b12c6b22c9b289f361121241d118a433857e43028188a5139640ad384f93713218f03c2f138a378840910d21f81489cb12ca9c898c40a82b020533944e0e40270980a063139625953913188150560e0a457156040a6759ca270a21c805507031b2e272c81ba72263101c1e073130920549f2510927a20865087c8861bc4204b20e03818ccf65c4e589640ddb14e0e63c5b313188150574e8fc4f9296d212841fa7f13c47898249f0f8950434303502410868028866a082acd9c280b60e887c4c054311ee272c8f83fa9c246268861a7cc6a108121fa03f02933d960e06313962590374e0e63c44c6252e150570b9b0540982a0a2fd1ca2e0a609810470e47f1fa48be64127a31318d288213f130173985cb3862602818ccf139625953913188159320e0984f9288493cf60c2f5092f6924fd02e2a641c2a0310726789cb12c84ca709f898c40ac944249e2661e248d81261ba9320a326178a80bb4e2f8c21895c761e2589642dd39131881500a1ed966d9c27009c298aa27815d3601416a272c4b299c1bb3a9c394e6898530e0540ec13038080844c2a0720d09f300bc0150942087f1320a0631396259539131894b85415c2e2643e30bdc540b5671e0769cc6c8262f0a80d884108101a11c3900a219a820b1ac61263127a15f1303013015180613c05a7e4e26124488607f44e591154e18913244c0505215a6708831062272c81ba7073898c42501c1305539c4fb42d2b4ed4b56d61806115df824891228fe02f838248900f88570505212ecb89cb18a0b206ed8a7073b6626b68c40a82b49463a8d1c1c818b8300a0622b038110a425c4e589640dd3839c4c6205615098f78c2f48c6f5892f81244502f4e9fce3bc68d91e5313a3901488214601784385fc4c050a81683187e272c4b213e9c36ce7898530e0c4a5c2b85c0516cf43c45f16408870496289274c1b238726318d188934941fe26028188ac0d897338442944e589656753873c4c29870620261583854084028866b9a8238820411c39318c68c449a4a0bf0701412c3115a670885289cb12c81bb3acfa707339ed189838156d3b50c404ed50aed61841c130947c1e97ac9218c4905de346dc72747229910428c02f14021c4be0e0291396259036258a54e0e7131881585492a38318c439031213014b2c311585289cb12c839a703d39e2604c531543408422124cd328371040ac04465990660262188c2088e220189088a8108cb320cc10c4111c0c4043139654e44c621155f928f80850ea81c046deb2e272c4b20a82ba7226a5e1706c3d0e4130d13c23932983608dbd139625905415d391352f0ba3447248d06c148ac20a03618c4e589654e44c6252e150570b9d20a098721bc398736f2349211d60501b1303189cb12ca9c898c40a82b084a8050513a4de99ece17022afc8a250ea155f02ba04124458145d0700be0a02826036749d46f0ab33d9c2b8701d44e590586205705441b1f41406c4c0c0b4318e93a8de8b44f12c5099ecba700d03c10b3a261cc5c310942642222ac02d9e8b04ab7f8632e518314764bc57b08a2048711b01710f8ae0d898749d46f0962a870078203e8e818c5a161884a12a899f84b509989cb108fa0a036261d2751bc1889e2a8a04cc4e588061c384c0501b3a4ea3784f1545099ecbb600db3ad91704c0880900edab00b616099b04c4046ea3182cbae2dbb0360cc8426a15846c2240a6274190cf8980b96c088663e9033232bf05c96196c0d9bc75070261691396271301406ce9378ea13e670e0551400db3a2d1702c3129785c102d89605c8c132e260280d9d26f1d42609f33d961c0aa2857e06d9d168b8161894b9164ac2e078e89a85c562cc232ce2f274628ce8a8ec5f55f5716e5b1b08902e87a263713603920bf8a7cb61c42c4350b3109f26c9d41c9424c9601d86c0280d9d26f1d41c09f33d962a8a006d9d168586252f0b8200792a3a2ea4b0983b17d579b0961724998b572165b0e20bf1301406ce9378ea0e0551404c03c10459221d0952b0644d22260280d9d26f1d41c098278aa2801e0801b168e8161884aa2487a264d926baa2e001b05f18042f575264c40501b3a4de3a838130300c4c613e67b2c5003c10b3874254761711243d132f81726c93362af2e4c5ab8b72d86c1b8f50289023d67179750efaea5844e630a2d06c00d8ae015d6d6081610c6b048b1603608ac3b1340f1454348ea1457835b02d0b82f0386632682dad822d409312cb0501312c8a09c5203c101cc94798634c0931c91042911300c12f07621c8801763b96b535695a98d5b56e3bd7013a4270580f1d17e1afc068160714a38a4b5a9ab4ad4c6adab71deb8ae42850505ad4d5a56a6356d5b8ef5c5735d28c52d6a72d298a78c63169faa477aad45a16a5a5314f18b4fd41511e282d4b4a629e3169fa82a13c4e5a5314c98b4d92262d2960c2e5ad4d5a56a6356d5b8ef5c0674a28332d6a6ad2b531ab6adc77ae033a4d50a96b535695a98d5b56e3bd7019d24a850b5a9ab4ad4c6adab71deb80ce9054220b82102d6a6ad2b531ab6adc77ae033a3d50716b535695a98d5b56e3bd7019d1ca834b5a9ab4ad4c6adab71deb80ce8d54125ad4d5a56a6356d5b8ef5c067462a082d6a6ad2b531ab6adc77ae033a2950396b535695a98d5b56e3bd7019d12a818b5a9ab4ad4c6adab71deb80ce8854065ad4d5a56a6356d5b8ef5c06743aa0105c10016b535695a98d5b56e3bd7019d0ca7f4b5a9ab4ad4c6adab71deb80ce8553f85ad4d5a56a6356d5b8ef5c0674229fb2d6a6ad2b531ab6adc77ae033a0d4fd16b535695a98d5b56e3bd7019d04a794b5a9ab4ad4c6adab71deb80ce8153c85ad4d5a56a6356d5b8ef5c0674029e32d6a6ad2b531ab6adc77ae0339fd4ef16b535695a98d5b56e3bd7019cfca774b5a9ab4ad4c6adab71deb80ce7d53b85ad4d5a56a6356d5b8ef5c0673e29db2d6a6ad2b531ab6adc77ae0339ed4ed16b535695a98d5b56e3bd7019cf4a764b5a9ab4ad4c6adab71deb80ce7953b05ad4d5a56a6356d5b8ef5c0673c29d72d6a6ad2b531ab6adc77ae0339dd4eb16b535695a98d5b56e3bd7019ceca72cb5a9ab4ad4c6adab71deb80ce7553945ad4d5a56a6356d5b8ef5c0673a29c92d6a6ad2b531ab6adc77ae0339cd4e416b535695a98d5b56e3bd7019ce4a71cb5a9ab4ad4c6adab71deb80ce71534e5ad4d5a56a6356d5b8ef5c0673829a32d6a6ad2b531ab6adc77ae0339bd4d016b535695a98d5b56e3bd7019cdca670b5a9ab4ad4c6adab71deb80ce6d53365ad4d5a56a6356d5b8ef5c06736299a2d6a6ad2b531ab6adc77ae0339ad4cc96b535695a98d5b56e3bd7019cd4a64cb5a9ab4ad4c6adab71deb80ce6953165ad4d5a56a6356d5b8ef5c06734298a2d6a6ad2b531ab6adc77ae0339994c496b535695a98d5b56e3bd7019ccaa620b5a9ab4ad4c6adab71deb80ce64530e5ad4d5a56a6356d5b8ef5c06730a9822d6a6ad2b531ab6adc77ae0339814bf16b535695a98d5b56e3bd7019cbea5f4b5a9ab4ad4c6adab71deb80ce5e52f85ad4d5a56a6356d5b8ef5c0672ea97a2d6a6ad2b531ab6adc77ae0339714bc96b535695a98d5b56e3bd7019cb4a5b4b5a9ab4ad4c6adab71deb80ce5852d85ad4d5a56a6356d5b8ef5c0672ba96b2d6a6ad2b531ab6adc77ae0339594b416b535695a98d5b56e3bd7019caaa59cb5a9ab4ad4c6adab71deb80ce5452cc5ad4d5a56a6356d5b8ef5c06729a9652d6a6ad2b531ab6adc77ae0339494a716b535695a98d5b56e3bd7019ca2a4e8b5a9ab4ad4c6adab71deb80ce50526a5ad4d5a56a6356d5b8ef5c06727a9342d6a6ad2b531ab6adc77ae03393949596b535695a98d5b56e3bd7019c9aa49cb5a9ab4ad4c6adab71deb80ce4c524c5ad4d5a56a6356d5b8ef5c06725a9232d6a6ad2b531ab6adc77ae03392948316b535695a98d5b56e3bd7019c8ea40cb5a9ab4ad4c6adab71deb80ce4652045ad4d5a56a6356d5b8ef5c06722a9012d6a6ad2b531ab6adc77ae03391147b96b535695a98d5b56e3bd7019c86a3d8b5a9ab4ad4c6adab71deb80ce4251d05ad4d5a56a6356d5b8ef5c06720a8e32d6a6ad2b531ab6adc77ae03390147116b535695a98d5b56e3bd7019c7ea374b5a9ab4ad4c6adab71deb80ce3b51b85ad4d5a56a6356d5b8ef5c0671d28d32d6a6ad2b531ab6adc77ae0338e546916b535695a98d5b56e3bd7019c70a344b5a9ab4ad4c6adab71deb80ce3751a05ad4d5a56a6356d5b8ef5c0671b28cf2d6a6ad2b531ab6adc77ae0338d546396b535695a98d5b,
0x1400c1c0080404c00128010400f2c0b11ca9c0c22631093014092b4061480e14ce71399665d981185e23d2703f8000a0060e00402026000940082007960588e54e061131884980a0495a758a6071cc27344d0b3e468ba22bbe05f0181400c1c008130004a0041003cb02c472a7030898c424c942ac051cceb398531380e2b5906459211c5f241fc03f80a0a03802026000940082007960395391318849982601788522088908401104380b901403008040180139ce61540901d200838098740b98913538591c0705003072cb0080012801398e71485514c0e2b4060feea046e405aebb96ec0dae68360e212e7ba3c030280183965db16c808098002509c03002048605953913188039260edb490dc010500307002010130004a0244e0c01d2ca9c898c401c1a1c889480ba1882114ceb14994d80e0a0060e4ce01008098000489c180343959d685a56980e290aac93302f0bece88c2383fb01c1400c1c0080404c003ac0914c30068726899217c5d6904511c1ea00e1580c1018070042008280183933d96098002503a0ad9c180741f5d408dc96fdd6390ed72dc176179735c21adcf715d1719043dc6007f01c1400c1c99ecb0080404c0012ace138010e83e3ac530a406ba811b92dfbac72b96e0bb2e6b8435b9ee2ba2e3140051701e110ce11ca3688a10df8020a0060e4ce0100809800251656709d4e44c62056558343911c009d6298a0028b803974050b505928928c4c708efe120c783fc010501c010130004a63062494936354038280e008098001d1654e44c620560d0e439982601780c12849a22852204410e02e401050030700404c0813800018c489a9c2c0b20c0090e80700640003801026731ce0018913538581641d01ac0201400c1c99ecb0080404c1db384e00030018c402626a70b00e83e3ac53162eabaeec0d40b1701e110ce11c0803f80e01839658040998808c4d4e1601fdd3755c96fdd772dc1765cd7086d73dc5745c7600664241b609350ac22485844e8320df0181400c1c99ecb0080404c00004eb3981d16053b383001c090ac1003cb01da9c8980c06c06258122890e4309b03f8000a0060e4cf658040200003802759cc0e8b0298a16709c185a004da415da6332525b0b82f819d0301c04cb22c439203a0a038010262900e069ce2709e0e860589641c800f0001400c1c99ecb0080404c0714809034060ace72c2ce1384fa72d000226b4858b4c1b0400f25876074a2048664a4b61705f8a423e0e80803856078204b25095036806d0c43c9c103a01839658045b118340f50a201b0500414c5514806281a0a0060e00809836581634e0611301a008a425820079283980e8c2323191507e00705002010eb398531385000500082801008098560b82a27036758a628002c06c1400c1c010130e85212c2b2c81a05c391cc4f060947d0637d88a46ea0d804099cc738aa1894170501c99c0204c07a5e170344e398e71543103c101cc9405ed306c1d16acfb47006828018380100809988589cd4b8602942e04b0031c2c4527613cc1d05003070040400f01c5225073798637a08a4c1c0d8280180402026271cc738a4298aa0402c2f844d193ad0120c1cc1700e270c02e0bc0e0b4c098280e4ce0200e0581b6702b680b8085a44a5a60b81009c40d05003070020102e14cb103c1001ceb39c302505213c73799e818c8a4c2c0b83814872590c1505003008132741511dfc241711485d1141e68260a006012f6bc0be482de290ba46840b0541400c02800907f4475b8521742450260a00601008731ce038a4298101781a4e826fec0023920b7480d0501c99c5f172d3b3ed138260a00601016731ce068a42a8a60705e4eb3823adc4834f102c1400c02398e71485514c0e0bd715bc9011dfc17d70801a0a0060e4ce01009675a1695a6059d629810178bed1b404e920bdae2238ba2283d902c1400c1c99c021484fb3ad0b4ad302c2f17da36809d2419b11d77a0160a0060e4cf658041580e3e8605a45a635391352f0b81e081284b21c88a264e0260a8240b836068da5c850550f45b41d0488f081207a9f23516e372dc291cc1259c2d0afc070500300804014c40ac7d0c00d5884e13ceb14c0c004ad88360100889a1c889380a8365103a00a82ac89e281d6f054141381d5915e16840164f1403a0a0060100802988158fa1801aaf89c279d6298180095b10740344d0e4449c074a40341b1084132160d806669966488e2281c60741400c1c99c02035134449c0316a16969b404fb4824b4c5f90360183965804021894b82e4e42e068840a944369905c882140184e88ece41c158f494155b0541400c1c99c0201005004c4a5c420ac4e85c7d03c103983025852038062507358e1216acfb46d317e102d8903e46a8301be0a808401380a8260d8025210e381eea04c1400c1c00804138411b8e639c521540e018162744b25cc42158117da3840b60ac903d4f903c101cc943011321c0d1086a83023e0d82801838010086252e099390b82a2710a730a4399804381a02884158204a4242d2c3a0540400487291020745b56ce0a8084e0260a8024383aad1c130501c0084e214e61ccc021d60482a0a0060e596010086252e4e42e0a8020289c428dc159cc078202912c0700c399823d41c23b022c82601f04c0421c700741316d01302a01808158fa1818d16d391352f0b81e0812c4a226872224e02c039000090e0e82a098b6808e00df80707267012ce1405b40cc0e8262e0b6a20b47a141b0726701044058a4408f716c70b38d710945682a01808158fa181686345b4e44d4bc2e078204b12889a1c889380b00e0082e0902b901c702e6ddb72db202e0a0060109c730a40714c70581c99c02010011103735c4250ece1405b1701f702a018563e8606345b4e44d4bc2e0812c4a226872224e00e090885119a1b994209982108a05700700c1cb2c020ac7d0c0b431a2da7226a5e170400f2589444d0e4446d270b9314281c007038a6028aa1e8b605c903d46c06f80e0a0060e4ce010a4159d6730fa29d9c275a169060630b969c5b4e16c2ec4d4bc2e0801e4b02e120d84a1367a92046bbe22af0cf8e415f01c1400c1c0541b0107d0c0c68b69c898c4a5e170400f0585301c9522c7412536259132512ee0080a0060e4cf658040d8080b00e3e8a6181686345b4e44c6252e45c2e0801e4a8e8249726283a4a2268812c4e81c291cd6709d680a169019698b82ea1a8f0ec51024ee0d87a91a0a8cfc1505003072cb0081b0101601c7d14c302d0c68b69c898c4a5c8b85c1003c951d0492e4c545d2c2590f44c80288124489b038261e817240f51b20e11d6e1386e04d8116457e0e82801838250080b00e0801e3e8a63a0e41818d16d39131884592a49892892204b1285ea1640245e06c1400c1c99c023ace701052b384eb42d213c7db4c3031a2da72263129785c1003c950580a0385b17d825f16d0a025276bcaf6be11d6f640720df82c0a0060e4cf6580417008039d6739614e0fa478a56709d685a427c4c185a66252e2f1170b9ea0801e4a9580b08c7db12c398a145780dc522e0d81283e220243b1100021a4a0bfc160501c99c0211ce707eceb42d217ed358360a03933804759ce0200e170a56709d685a45811f69d382f44c62158bb938b993a2f84bb058140726700807
]
private lemma ord_ok_g7 : symOrder_g7.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g7 : autsA_g7.all (OMA.R55.checkAutoA false) = true := by decide +kernel
private lemma autW_ok_g7 : autsW_g7.all (OMA.R55.checkAutoW 4139306683456 false) = true := by decide +kernel
private lemma spec_ok_g7 : specs_g7.all (fun sp => decide (sp.1 < autsA_g7.length) && decide (sp.2.1 < autsW_g7.length)) = true := by decide +kernel
set_option maxRecDepth 2000000 in
private lemma chk_g7 : OMA.R55.checkInstance 4139306683456 10 10 65536 716 false clqWits_g7 degWits_g7 0 symOrder_g7 autsA_g7 autsW_g7 specs_g7 2161895304410265252924326947772907801418506864405154654172668720828930792513999747907511287850610324297548208566557590198472520234288396233776629754022598023668145109346506403241155344959503717179400575229392789980132137601922504074738008077 chunks_g7 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H2 := by
  intro H _ hK5 hI4 hDeg hN0 hW0 hW
  exact OMA.R55.refute_of_checkInstance 4139306683456 10 10 65536 716 false clqWits_g7 degWits_g7 0 symOrder_g7 autsA_g7 autsW_g7 specs_g7 2161895304410265252924326947772907801418506864405154654172668720828930792513999747907511287850610324297548208566557590198472520234288396233776629754022598023668145109346506403241155344959503717179400575229392789980132137601922504074738008077 chunks_g7 ord_ok_g7 autA_ok_g7 autW_ok_g7 spec_ok_g7 chk_g7 H hK5 hI4 hDeg hN0 hW0 hW (fun h => by cases h)
