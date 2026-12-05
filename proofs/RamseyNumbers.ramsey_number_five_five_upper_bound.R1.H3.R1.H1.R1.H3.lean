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

private def symOrder_g15 : List (Nat × Nat) := [(0,7),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(1,7),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,7),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,8),(2,9),(3,7),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,8),(3,9),(4,7),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,8),(4,9),(5,7),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,8),(5,9)]
private def autsA_g15 : List (List Nat) := [[0,1,2,3,4,5],[1,0,2,3,4,5],[0,1,3,2,4,5],[0,1,2,4,3,5],[0,1,2,3,5,4]]
private def autsW_g15 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,9,8],[0,1,2,3,5,4,6,7,8,9],[0,1,2,3,5,4,6,7,9,8],[0,1,3,2,4,5,6,7,8,9],[0,1,3,2,4,5,6,7,9,8],[0,1,3,2,5,4,6,7,8,9],[0,1,3,2,5,4,6,7,9,8]]
private def specs_g15 : List (Nat × Nat × Nat) := [(1,0,16),(2,0,16),(3,0,16),(4,0,16),(0,1,16),(0,2,16),(0,3,16),(0,4,16),(0,5,16),(0,6,16),(0,7,16)]
private lemma ord_ok_g15 : symOrder_g15.all (fun p => decide (p.1 < 6) && decide (p.2 < 10)) = true := by decide +kernel
private lemma autA_ok_g15 : autsA_g15.all (OMA.R55.checkAutoA true) = true := by decide +kernel
private lemma autW_ok_g15 : autsW_g15.all (OMA.R55.checkAutoW 4139306683584 true) = true := by decide +kernel
private lemma spec_ok_g15 : specs_g15.all (fun sp => decide (sp.1 < autsA_g15.length) && decide (sp.2.1 < autsW_g15.length)) = true := by decide +kernel

private def clqWits_b0 : List Nat := [63,95,159,111,175,207,231,219,235,243,3845,3849,197381,197385,15369,15393,61457,245777,1805,2829,66317,131853,3341,3681,7265,11361,4400,4432,4496,8496,8528,16688,16720,16784,33120,33184,33216,4628,4676,4632,4688,4752,8724,8728,16916,16920,33292,33348,33412,33320,33352,33416,17428,17432,33804,33828,33860,33924,33832,33864,33928,66580,66584,66608,66640,132116,132120,132144,132176,132240,18452,34828,34852,34884,34948,34856,34888,67604,67608,67632,133140,133144,133168,69644,69668,69672,69704,135180,135204,135236,135208,135240,73740,73764,73796,73768,139276,139300,139332,139396,139304,368,32812,65592,131128]
private def degWits_b0 : List Nat := [6398865,6399377,6399633,6401169,6401553,6405137,484243,484755,487827,485011,486547,486675,489747,486931,490515,451989,452245,453781,453397,456981,454165,456213,1934231,1934743,1935767,1937815,1934999,1936535,1938583,1936151,1803161,1809433,7740443,131036,5792671,5793439,5794463,5794975,5793567,3695521,3697825,3696417,3697441,3697953,3698209,3700257,3701793,61251,161603,554819,2127683,4224835,112451,177987,309059,571203,2144067,162627,2128707,191299,193347,422723,439107,6337347,6370115,451395,2258243,946499,2519363,6467907,6861123,2160195,455747,2290755,2421827,2683971,61125,2127557,4224709,2143941,4241093,64197,96965,162501,293573,2128581,4225733,113349,178885,309957,2144965,4242117,211653,342725,2177733,4274885,408261,2243269,6306501,2405061,4502213,6337221,4289733,2651333,4748485,6321349,2274501,4371653,2405573,4502725,2667717,4764869,620741,2193605,4290757,424133,686277,2259141,4356293,817349,2390213,4487365,2652357,4749509,243909,374981,2209989,4307141,440517,702661,2275525,4372677,833733,2406597,4503749,2668741,4765893,6338757,473285,2308293,4405445,2439365,4536517,4798661,6371525,932037,2504901,4602053,2767045,6437061,6568133,6830277,6402245,6598853,6860997,227909,244293,2210373,4307525,473669,6371909,489541,751685,882757,2455621,6387781,2340933,4438085,2472005,4569157,2734149,4831301,997445,2570309,6502469,6633541,6895685,5638599,121545,187081,318153,2153161,4250313,219849,350921,2185929,4283081,416457,6314697,236233,367305,2202313,4299465,6331081,252105,383177,645321,448713,710857,2283721,4380873,841929,2414793,4511945,2676937,4774089,481481,2316489,4413641,874697,2447561,4544713,2709705,4806857,940233,2513097,4610249,6445257,6576329,6838473,760009,2332873,4430025,891081,2463945,4561097,4823241,6396105,6592713,6854857,121673,219977,236361,367433,252233,383305,645449,743753,2316617,4413769,760137,2333001,4430153,252489,383561,2218569,4315721,481865,2316873,4414025,6380105,2333257,4430409,2464329,4561481,6396489,776265,2349129,4446281,907337,2480201,4577353,2742345,4839497,1005641,2578505,4675657,2840649,4937801,6510665,6641737,6903881,4954185,6527049,6658121,6920265,218955,350027,464715,2561355,6379083,6395467,6640715,6902859,6657099,6919243]
private def extra_b0 : List (Nat × Bool) := [(22,false)]
private def chunks_b0 : List Nat := [
0x188c562f19c6c70075a240188846650000808063611c0a0b198c81170062b178ce363803ad1200f442211e8c0002021b06c051e020643b350674d902e2b178ce363803add70935e03d108847a332808086cd8ec833a6350cc6408d0170f88e363b1f90006445c8026238d8e00eb4068a328000e04010145c33031b08e328a44a2107189ac5a2b13843802c471b1c01d680d1465000100a2e198c40c6c3591c651388c3e0c2d1589c21a03e238d8e00eb40665000100a2e198c40c6c238c8cc090103a0a89b00b178ce363803ad1200cca00020240a2e198c4d86b190090a844189c502903e80587e36380004028b80c470503813bf2e18018f04e27158bc671b1c01d680d1422118000866028c4b45592d0e881a0e8403f90561c15c5101b0f88e363b1f900002f224705715605c3e23158bc671b1c01d6eb849af01a284423328006c6609010740f170ccd80a35ec464473b9c8e7b3029281a06249ec229bdc45e3119848ac4e2d080afc0987c562f19c6c70075a2401a284423060280c49582d166b22811822932c98b017f20742387c462b178ce363b1f9000eb75c24d780d1422119940031330107436c89c8e66c050ef6247d96cc7805250340c493dc3b709b582d166b22811822932c98b017f200d7c2587c462b178ce363803add70935e031108cca00330e86c731d8101e2e199b015b123ecb6605250340c493d84c285a04efcc0128b077c0989c562f19c6c70075a034508847349b47c341d0f842414c4e2b178ce363803ad01a2844238e4c6612f0fcaca41127d02787c471b1c01d680d1465001987436021c8e60f1d8b8666b0511c1a9804efcc1088a8b47c1121017c2587c471b1d8fc80075baed780cca00188d8cc3ac89c8e66c050ef62473b8f36605250342404098277e6085037c0989c562f19c6c70075a034508846002d154cd2a0d5343a100fd3ac13c3e238d8ec7e400191050348f0d306fd62e0961c19b510370f88e363b1f9000eb4068a006446c0a23810843e088d61602592c4b90cc813687c08170f88c5e338d8ec7e4003ad121960991011a50a83420a45007a8130e0029830ae401623158bc671b1c01d6890068ad108847a3020081a080004db0d66a04864b9d21b45a2b1384007e00c3e23158bc671b1c01d689007a21108f4600010342408196900a04d28dc3248d485b544c00f813138ac5e338d8e00eb44803456884423d1800040d090141032026906e1337d5aaf58a807c7e112181fc2788c562f19c6c70075a2401a2b442211e8c0002068481032d21b440b86989daa2b080b5ae01f09e27158bc671b1c01d6890068ad108847a301034103b0003c6404d28646fc52453ea61aaa074201faa827c0187c471b1d8fc8644d4707e1f118ac5e338d8ec7e4003ad1200d15a21108f47a4d30081a081d8c83391e28001fa7d41d99e4cd53482ab71f3446a11281f437e00c3e23138ac5e338d8ec7e4003ad1200d15a21108f460206e9011a61d8cb4fa80ce44d3c50986f25c4266a841960c5441e1dac87c2028cc070b656c10afc1f87c462b178ce363b1f9000eb44803456884423d18081a00d20234c3b1969f50193b64437c5e2133547d5b109a035088509a19f09e1f11c6c763f2001d6ebb5e03d168cca3309644d43c366c74c77d969f00dc471b1c01d680d14131d0081a8725f103673390edb6317ab21eef81aa584e2b08700588c4e2b178ce363803ad01a2844234384c043a25f1036731d9381a176d0c52cc77a1684f1f9a4d83a1f08037c1b88e36380203098089c871d05c97c40d9cc760d18a6088c5a0370f88c562f19c6c70075a2401e884423d199424022721c624b0284c646cd2e9f53aa180189216e281fc2788e363803ad01a2874870112f881b391cc76177c3dd90f56d8d462961589c21b0bf1783c3106f1189c562f19c6c70075a0345088460d438089c3a1892e5f1c4b07d6b2e0e8418c4413bd003e17c471b1c01d680d148701138744b6d469b2681f1086a1198370f88e363b1f9000eb4068a4385c1a12188c8d86d010872794ca9e0987acc070361e670ac4e1016c0c13e02c3e23138ac5e338d8ec7e4003ad018884687068082e12028c4646c36e4f2995379e0987acc07036251097ee81fb084fc4388093344e83df268c25c3e23138ac5e338d8ec7e4003ad01a2844230021c1a020b8480a32189b0db93ca654de782f932c27a3ee6039720e842ec43089344a842b2384be21cca0021cc3e23138ac5e338d8ec7e4003ad018884617438340412028c4646c36e4f2995379e0981b3d1f43c64b1072ea1f08f86f11be09269062766183d8ac5e338d8e00eb4068a1108ec576000fc2250daa2e41cc4e2b178c00eb44803112237c9a41a10ac5b0de0621bc4627158bc671b1c01d680d142211a1c1a020901426311ba58de9f0bbbcbf74b95843e1d083b04ec404f85f138bc671b1c01d68900665438340479098480a37189bd2c9f441fb7c9a42a0d08291386c0e03f0b9d574109e1f11c6c763f2001d680d15a2d184c0487068142431191b0dba5c9e9f5394ca9e1464cd59e8fbac0ba9606ce810b44e2b08067c045a2da44a095205f11c6c70075a034521c1a1218a593e9c763bd8827158405af1a84f0f88c5e338d8ec7e4003add70935e65091c32993366c464773a0e07205c8178d8e018e90e1e068c4ce63521a12c132a96941006e1f178ce363803ad1200d146504a58046731efd42544e8c04a052c0a82086130b0263857807c2789c562f1801d6890062211a08fe1a4086c38098027158be3004062239f149217484f0f88e363b1f900080f45a3c8878003a36648d5a6098ef507639e58f0a3266af58210a834abb82b26d1c0bf0696cb49548904821c3e238d8ec7e4003ad01a2b2200438e8f2683704c1a151f3906a112094015a09e1f11c6c763f2001d680d15910021c7479371a084130a38c6a112682b8b909e238d8e00eb4068a43878746e341087c111a84dbb109e27158bc671b1c01d6890068a1108d0e3a0787862a44b5aeb81db487c2021dfa0108851386c380703f87b0f8ac5e338c01d6890062232801429630ed41830128155dc51c1242e2fc8870f88c562f8d8ec7e4003add76bc07a21168ccb91000e8d9923503f63a63b87876193b7172c393c660987d0c0d04215dc1413693490f4c3bf5689fc3d87c562f1801d6890062211818b2ab60f70f88e363b1f9000eb75daf01a28ca0f00644286cdaec482771c8f4228f228d0bbbf56786989c562f1801d680c4423a287e4cb22e2b160101888308c30870f88e363b1f9000eb4068a0021f223a371e4d01e06855c83e1a844825005683d87c471b1d8fc80075a034564400871d1b8f2682107828e31a8447a4d05643d88e363803ad01a290e3a371a132421f0446ae0807b0f88c562f19c6c763f2001d689007a21108f4665010009c48e282b2233040cb49a50c8ece016d4933540bf001cf4e10ce1f1189c562f19c6c763f2001d6890068ad108847a3328083c19090cc1032366932753a8562af56ca07cde431f84427e02c3e23158bc671b1d8fc80075bae126bc07a21108f46650107810331e644d86ad8e98efb2d380fc3d8ac5e338d8e00eb407a21108f463b010643c32d2696a7a7a07b0f88c562f19c6c763f2001d6ebb5e03d108847a332e4400020c9b0d5b1d369c1e774f568ba0c30d6c13e1e010783220ce23158bc671b1c01d6890068ad108847a3328782433042e5acd86a0cb486d138b45610f07b0f88e363b1f9000eb75daf01e8b46650f0cc7991361ab63a6d91df4f80f61f118ac5e338d8ec7e4003ad1200f442211e8c103b0f0c8d9a4d2e4f4e17399332c78f07b0f88c562f19c6c763f2001d689007a21108f4791090342acf5b820d86ac96e099a64de9f50733b6af2c3ed628cac8d0af87b118ac5e338d8e00eb44803456884423d199404200c848660869b55aeb819690da2b1689c2003f0ce1f11c6c763f2001d6ebb5e03d168cca19198f3226c356c74db23be9f019c3e23158bc671b1d8fc80075a2401e884423d1808103b0c8c8d9a4d2e4f4e17399332c7800f8670f88c4e2b178ce363b1f9000eb75c24d780d15a21108f4665c88480002101b0d5920434028b6d8e9b6ba73bea0e6764f6587235211e1464cd5eb0b6953096033520d041441ec117883e19c3e23138ac5e338d8ec7e4003ad1200d15a21108f4665108486608191b349a5c9e532a703c69c99a9d5a8f58562de043784c1878202010f8830f88c562f19c6c763f2001d6eb849af01e884423d19944208198f3226c356c74db23be9c03e21c3e23158be363b1f900080f4422d18ec4232366934b93d385ce64ccb1e3221c3e23138ac5e338d8ec7e4003ad1200d15a21168f223b361ab25a6d3ea0e7963c13147abd616cad820de143c10106182be21438009c02180b0f88e363b1f9000eb4068ad168c42024a0486431361b74b93ca654e078d393353ab486b146a56740a0627158b42013f0161f11c6c763f2001d680f45a3328012890439382421190c4d9a51864f2995381bcf1a7266a4fbab51eb0b45b4a9c52e512280837e022a9591db54dee14a6529e32e13c71b1c01266acf5accc28d0a3c4e2b178ce363803ad01a2844232a96aef78b18683e1d08514b87c471b1d8fc80075a03450012887091384232189b0db93ca654e06f52a414ca73233a062b168404e80ccc0499983d057d218ac5e3003ad018884762bb0fd165db9b54f87c471b1d8fc80075a65df8012887091384232360c3279453d54d89c562f19c6c70075a03450884664b95c6c01f218fc2333261f118ac5e338d8ec7e4003ad01888466552a1c0094270484231191b06193ca1c0de5f445caed6121a40c2a7df847d2187c471b1d8fc80040094439382421191b32794caa95000ecc933307ac297138ce363803ad019977c004a21d344e09215062118870646c368c04e02ca970f88c562f19c6c763f2001d6ebb5e031108cca3a0021c9c2152644d9b13ba794a0f4a0536a5d30de813e94c3e238d8ec7e4003add76bc07a2d19950e941d0009c21520ef220d3b1ccd86ac97172db1d365cefa82666073abd628cb45b4ba5484450108fd4b87c471b1d8fc800407a2d1a1c740027085483bc89ccd86ac97172da6cbea09998d5a5358a32b154268edc0553611f4a627158bc60075a24018884799411fc381a0d8260a3c3e23138ac5e338d8ec7e4003add76bc068a1108cca00438e89c0f10a9077913b1ccd992e2e5b63973b9313c390c29770154d986f3650f8742094519650a800e158048d1f0efd2987c462b17c6c763f20010188800871d13842a41de44e792e2e5b2e4ccc06119b52e1f118ac5f1b1d8fc80040622188c8743b3605ce793267172d97b291199940091989c562f19c6c70075a2401a2844562de1b0b82100783610a2330f88e363b1f9000eb75daf019946612c88e8786c3bec6687c3e238d8e0192097c50b71381c2593b0f88c4e2b178ce363803ad01a2844233280042314b1393e3a34281196aae5a6d60f0f874c81043984ba0c183ef7c274d0090a1c0ef88711c6c70075a03453f996277f8ac203580394188e363803ad01a29dcc315bc05a1013badc9fc5e338c01d6890ca6b368c05e055a5b1189c562f19c6c70075a2401a284423328009c211d0c4ce6831969f664653f46b5d0d1fc209d158c0da051783fd1989c562f19c6c70075a03450884770af8683e100edba463c471b1c03109e462631d25939b8623b0aae8272336a9b993b138ac5e338d8e00eb4068a1108cf27e2a96af177b18683e1d08593988c562f19c6c70075a2401a28442332820243172ba9824e288445a6b368c05e05e1fb178ce30075a243e9f8f24925015679c3e23158bc671b1c01d680c4423328004263188e86e7137a59de5fb95dac243481877e9e538c00be96c4627178ce363803ad1200cca001098c623a1b9bd10e9df2690685420703607139acda30178140be96c562f1801d680c44232fdcaec645a23138ac5e338d8e00eb4068a1108cbf73b8d80861f1f84665fc3e27158bc671b1c01d689006221199400211898c1f6aae5ac3a5f43984ba0c180145ea92485c70a804f98f0f88c4e2b178ce363b1f9000eb406221199400211899caa63763d5f85faedb8347f4e960a9991864d52a8cc65823e63c4e2b178ce363803ad01a284423b7db6bc1a0f87421233e1f118bc671b1d8fc80075bae126bcca21319d0e1941c64c0a6c1cec4ef931e238d8e00eb4068a340842631319087c111a99df5131e2f19c600eb75c24d7994e4761c0146039361df63134627158bc671b1c01d680d142211a20bf5db71a0ce110fdb2867c4e2b178ce363803ad01a284423b7db6d55e0f87434109a231189c562f19c6c70075a0345088466e098c58ac931dbedb5e0f8743410c98f0f88c4e2b178ce363b1f9000eb4062211994be3100576dc1a3fa74b1992a0c326a854e5b3003f31f1b1c0309000424b247138bc0e12c4387c462f19c6c763f2001d6eb849af01997221237000d83ad89dd3c2106851c7b54e0d484de70a7cb49550150ba963181472a40df8870f8ac5f1803add76bc0622329b362774f189106352f1470490cd8c789c562f19c6c70075a0345088477bb40683a108283158bc60075a031108c1e642ede969fc3f1803addfaa872a63a7b0f88e363b1f9000eb75daf019972212371b075b13ba707c21dc055368c6f9541e5f717843b6db853787c471b1d8fc80075baed780cca2100048dd911d1b027b16e374ee9b4e0d7421c5e338c01d6890e4761c8e00aa4e62b178ce363803add70935e03450884665099b0cdb13ba6d389eb70c4243cb399c2242391d8723b1c01417e9bc4e2b178c00eb448031108d3a813fa08361a0e02629ec3950b00c1a770f88c4e2b178ce363b1f9000eb4062211a6c277bb68c723660d1fe9258da83369cc4e2b178ce363803ad01a2844233217ed01a0e84229bc3e23138ac5e338d8ec7e4003add70935e03450884665376440012360eb620f4c9ddb9be4d21506840e06c121d43884ce5d06186f21f08908e4761c8e00a2ff10eff79bd126b0f88c4e2b178ce363b1f9000eb4062211dead40f4c8c72221b20750e61da833621c562f1801d680c44230797cc97a5a67118ac5e338d8e00eb406221184874be5e2f57ebb2584c1e5f325eae6ec4e2b178ce363803ad01a2844232a96af7680d074201fbe502787c462b178ce363b1f9000eb75c24d780f442211e8cca00026c42632c89a825a61de9ce6771c818dc09f0061f118ac5e338d8ec7e4003add70935e03d108847a3328200833d8e44d412d30f0efb2d3807c2787c471b1d8fc80075a034519400131d04866313a8c8d86d1864f29954ee5f309f4f6f333bd13ef8561016a83359dce057c0188c4e2b178ce363803ad01a284423090c4ea4b72ba1cee644954b525a1d10341d0f843c75c4e2b178ce363803ad01a28442344cfe83243407c2267a051138ac5e3003ad01888465f32509489c3e23138ac5e338d8ec7e4003ad01a284423090c54275773ade4899c9927f24a01a03e111f9bf29933589c561008f9d7138ac5e338d8e00eb4068a1108cb53e9e48c3a1f0d042689c4627158bc671b1c01d6890068a1108cca12189d5d8ef449567b220d07c202b359b4602f0300fceb8ac5e3003ad0188847372fce1489c462b178ce363803ad1200d1422119942431449d5d2ed964e67120339a0222d359b4602f0300fceb89c562f19c6c70075a0345088473c9dc84ce680887e75344e27158bc671b1c01d680d14221197e713d9107c341d084ceb87c471b1d8fc8647259409242587c471b1d8fc80075baed780d15a2d199400756004d1274399db8bc1e1f1096a1d20c7622fc91df2c39cc2693899dfe67359bce6746a9bdb6df3d9f1f6e0224219f84f0f88e363b1f9000eb75daf328cf2392366c4ee3c386526c000eb75dafd8194a65c4627158bc671b1c01d680d14221180026312228496f47cbd96a5a8fcda681a0e87c21e09e2b178c00eb4062211cba626452d7118ac5e338d8e00eb4062211a8496447bbd56ac0974c0bf422627158bc671b1c01d680d14221195435350f8403b33930311c6c700d424b2226180f34913138ac5e338d8e00eb4068a1108d6a440d3026b330f87421460627158bc671b1c01d680d14221197d6b34339a0221f994d818ac5e3003ad01888471e2fc754b5c4e2b178ce363803ad01a28442398c725f303407cce1199130f88e363b1f9000eb4068ac8e4a344425b69b6d90584f2f96391087c3508e82788c562f1801d680c442322035bce15a83cc9478113138ac5e338d8e00eb4068a1108cb5290d52c3e100ed2a6b5c3e23138ac5e338d8ec7e4003add70935e034508847913664b61b13b911bee27246d6a55a4ca0341d080d4ec721c0e40a17f22623138ac5e338d8e00eb4068a1108c424494524341d0807e9c642d373044c4627158bc671b1c01d680d142211884aadc2fd2a91270f99cd011b9130f88c4e2b178ce363b1f9000eb75c24d780d15a21108f474795d164da4189a03fb0c884763923bc6c783e3b1c876361c0e40a1bf10e1f11c6c763f2001d6ebb5e0310ec088003a8e85ec05d0c82592ca5c0187c471b1d8fc80075a33c882f2594090288ef60623158bc671b1c01d680c442360b0d804b5d0c659379c17d8555d627158bc671b1c01d680d142211956773d910743e1a084e5987c471b1d8fc80075baed780f45a31080361b13a9dc5e44d30c7251b1e469127639ea38b961c9272f984ca6d349c016ab7f99db6af35b7cde733b9ecfad7705ad616d2a97228f7c8994380637b23b84ef88c562f19c6c70075a031108d76bc5faf57c4b5a954b54ca46b158bc60075a031108c1e5fa3296b88c562f19c6c70075baed780c4423509ab604b190cd8cc56431d313197193444c3e23158bc671b1d8fc80075a03d108847a336690ca04c88cc88215092d8cc56431d3131971900be21c4e2b178ce363803ad01a28442395cb6591b0d07c3a109a87138ac5e338d8e00eb4068a1108cab3599c78341f0e842698c3e23158bc671b1d8fc80075a03d108847a300110ea6cd21974a3ac8e4c61a7ca0cc049d379c53cc360305884925a876bb6dba6373ba10c8e405a14f887158bc60075a240188b7fb5be967025ebf39318ac5f180203d108b46003ae934a44449cf51c52485f5532271b1c011d8e0e0544e1f118ac5e338d8ec7e4003ad01e884423d19b34865d2800eb911864f4fa91d0cc0438389bf2aa14f27d3aa0cbe636bbc2492f33b6deeaf7d9adbe733b9ecfee373ba2248e405a1ff913138ac5e338d8e00eb4068a1108c4244dd8443f3a9f076341a0e5590a64dfefb79bde913158bc60075a031108c86459ca5f585b69138d8e00eb4068a10913761148848a434b910644c4e2b178c0f88042893887158bc671803ad1200c4423031d4d8651838eb87c562f19c6c70075bae126bc062211ec362061826073b23b8e8eb73ae23158bc671b1c01d6eb849af01e884423d181361b1001b85e08199ab4cb51e6c8efa7f0030f88c56338d8ec7e4003ad0188cd865c88c0660488130f88c56338d8ec7e4003ad01e8847a3190bf246ad31b87194d39dc723c0268dd87c471b1c01090ef4e7341bb0f8ac5e338d8e00eb75c24d780f442211e8c0c00371b131b0d88c8726ad91df4da7e8000203d168f486c29b30f88e363b1f9000eb722301919566e0080f45a3d21b8a65e363b418d180f8d8ed0e831a400e27158b0080c00653003178cd78b5f8ac5e8c5a3
]
set_option maxRecDepth 2000000 in
private lemma chk_b0 : OMA.R55.checkInstanceExtra 4139306683584 9 9 65536 240 true clqWits_b0 degWits_b0 127 symOrder_g15 autsA_g15 autsW_g15 specs_g15 43322963970637732180912721627235682926286890604614480768963510712359154485598638892089198633472651085008255192871533195593965525 extra_b0 chunks_b0 = true := by
  decide +kernel

private def clqWits_b1 : List Nat := [231,235,243,60,92,156,3845,3849,197385,15365,15369,61457,245777,3341,197169,197217,28713,28745,28809,28769,28833,28865,4400,4432,8496,8528,8592,16720,16784,33072,33104,33168,33120,33184,33216,4620,4628,4644,4676,4740,8716,8724,8740,8772,8836,16908,16916,16932,16964,17028,33320,33352,33416,33832,33864,33928,34856,34888,34952,69652,69668,69700,135188,135204,135236,73740,73748,73764,73796,139276,139284,139300,139332,652,660,8244,16412,16428,16436,65612,65620,65684,131156,131220]
private def degWits_b1 : List Nat := [6399761,6401297,6401553,6405137,1938071,1939607,1936151,1938199,1936663,1939735,1938967,1939991,1940503,1804057,1805081,1807129,1805593,1807641,1808665,1807897,1808921,1809433,7738139,7740443,7209885,7210653,1156931,1157955,1160003,1286979,3253059,1158467,1160515,1287491,1680707,3253571,1161539,1288515,1681731,3254595,1290563,1683779,3256643,1810755,3383619,3776835,1158723,1160771,1287747,1161795,1288771,3254851,1290819,1684035,3256899,1811011,3383875,3777091,1289283,1682499,3255363,1291331,1684547,3257411,3384387,3777603,1292355,1685571,3258435,3385411,3778627,1814595,3387459,3780675,3907651,932421,899141,2994245,7359815,7361863,7362887,7363655,7493703,7751751,7753799,416585,6314825,449097,6347337,481865,6380105,6445641,6838857,6969417,7100489,6313803,923467,6575435,6837579,3020107,5117259,6346315,6379083,955979,988747,921421,3018061,5115213,953933,986701]
private def extra_b1 : List (Nat × Bool) := [(22,true),(18,true)]
private def chunks_b1 : List Nat := [
0x616eef6e032b8680010084cf4e4cc61881959d2b16973558030b777b70195c3400080426725230b199a1a4a0a4a952a07898ada3c3a402c2dddedc06d9da570d00db01982c9a319087270b4a542d28492312d00e16eef6e036ced006d809593014ec505c9980e2a2c50070b777b701b67695c34036cb0ad99a1a4a00a54a950a636c0585bdb80db3b4ae63b64e582ab02c2dddedcd057003a566c34019d8a0b700e16eef6e036ced2b868013ed9411963194c698968950070b777b70195c04002750082028b2224658ad58a511218416e0185bbbdb80cae00041210cc591122c4c897001c2c5c6c7dedc06d9dad0206dcc212257db02080a2c040100b80616262e363eeef6e036ced36ab86826d816a040e85166b4283cb85ebec00aa1530b212978d23210c865226018806fc070b0f1317777b701b41b7315c34b475b0d0040cce7e803898ac6ca3040ac2c4c5dddedc06d9da573a56db1b979a2c02636518a03e16262e36eef6e036ced36abedeb016a046b8eec360502132b201ed9838bad93c185c901fc130b13171b777b701b6769b76f580b50235c7761b0110098f416cd85901c67a158d8fa040db984573746c7214b07c2dedc06202ad447430f482e262ad2e0b10130b777b70195f501024200a58b18d96390d1caa18a509183ae0585bbbdb80cae0812100a05173658ccc65652ad202c2dddedc065791092c66632b562984702e161e2e3eeef6e03681036e610ab86820f6a04b604011523a1d55857561aa69c039a50d019ab2787a43133149644077c0b0b171b1f777b701b676b4081b73084895f6f5020441000b18e3e09091817a0985898dbdb80db3b4ae1a3c164fb7ac621859aeccc7b0334498254a0bb05c2c5c7dddedc06d9dad0206d21d4dbd61e08d76c02d82a4347aaaeac35380af08b281040b0b777b70195f544c441020ae4998b1c0985bdb80c1a5010608c2dddedc0657130426d5d42b1f278914110802622a2954b08e16f6e030691eaea2d2e1412921f1d9e07238132cc470b131f777b70195c3757584c7b535cc09870ac21899b6068b0ca0c2d190a94328d30104413e0985878b8fbbbdb80da040da42263daba8604c3856d8b010c8868f555d58706a0e01f32c30dd44541082846161ef6e030689eaeb6a136baeec11a2a084447f0b1317777b7019b730348cb4c354ac997168a0584478cdb2e39858b8fbbbdb80da040db98439b9cae1a74ac3daba846d8519e26371f2e58ca868f555d58706a140ff13c2dddedc06d0570d0b2d236cd5853428272c311298de16eef6e031036e666e72b868f1d2b67eaea14098594b0b131a224164921a387807c4f0b131b1f777b701b4081b730895c34e87b57508db0a04e0c9d756cf5005ecee6e8d8e42813e27858b8fbbbdb80da040db98439b9c1a3c759e51a8d826048e87555d58706a15e13c4c5c6c7d0206dcc21226164191a02701616f6e031036e666e706ea1d67943332a22423a187d04f0b777b70195c4db83425f0b1d6035051e1b85898bbdb80cd2d054308e86528c841cf14c2dddedc06206dcccdce576e0d097c75802cd4792b484456cf296747430fe89e16eef6e36e666e73706ab67e5e56485aac0c4370b13171b1f777b701b4081b73084895dbb544c7f51e0b09dcde8c5283475b02d50d2f6fef9454c313850f059acfec8606e9c4be1b8b8fa040da43a828868f62a14c2c4c5c6c7dddedc06d0206dcc212257266e1fd50d2bd41d6c375e33d327327d300b74b8b75952500c4e6b1c5f134347b111f89e16262e363eeef6e0368103690ab9e0b2a0eeaea061fd40c59530cb4b216143eb727017d7f0b777b70195e0755f8b09cc455eda3f858b8d8fbbbdb80da0db984244ae3daadcd83ef0e6f4584e629416a8697a1be0dc2c5c7dedc06d06d212f25d5142a6a56161e2e363eeef6e03681036e610912baa0f1bb713eaea36161a5fdf29a8afb0559ad69c0682fc370b0f171b1f777b701b4081b730848898ddb87b5751b0ad29f5d0c02d656150cedee141497d82aeb4d4e0342fe3f898b8d8fa040db9842443e043cc1ec5c7d0206d2143d447af4b01e076a1f8d7f0b777b70195c9dbb5750b0ad29d8c455e9585898bbbbdb80caedc6ebe12f8f2eb0059a8fec056d0d231737c2c4c5dddedc06206dcccdce3a56cf1d290b6763684347287944480fdb0616262eeef6e36b71b8eafab2a85c0b97f0b13171f777b701b41b4855cdf55b875b00579e1cde8c49cb02d50bc94a853cbf85bdb80c5c49aa521680bc2c4c5dddedc066d57266ed51dd32b277d74305854242e290bc2f62e363e81036e610912b9a1980b0070f1b1f4081b7308af2eed0cce4d81dcb385bdb80c405e4baa2654958c2dddedc06206dcccdce57d456cfd56e24290b2e767a7d2c6768434744480ff2ae16eef6e031036e666e72bb71b84bac03cbe6a162515a4222b6794b3a1a387f8df0b7b7019a5a11ca90ca519083989585bbbdb80c40db999b9cafaa6e4efcfaf0e9a990959e5e5460564c27b37c5c7d0206d21d4a94743aa52536e666e767aa94eb0b777b7019b73337395db964eb54de05f9ecb0c4555b3f2cb8a493282f27a6f85bdb80c4daa2a615c2c4c5c6c7dddedc06d0206dcc212257097f807c6ed42c3158021f6c70333456bebf2e51530c06f9d6161e262e363eeef6e03681036e610912beaea25010f362f643a3b1618dee0609b869d01fcdf0b13171f777b701b41b730855c7d65bb5751b17de1cde8c4b3212958cd50bca85007e9585bbbdb80caeddaba9a2e8ec625894ac4c2b15f6dcccdcecf562ab616363ef6e036836e61118158ab0570b13171b1f777b701b4081b73084895c05b9bc797961b354d17e05dc9550b8a4902c0beb3898cb02eb2458c2dddedcd46f5ec8735f4afe263300baf117b0b13171b1f777b701b4081b73084895c05bdbb57507b45b1d1d8d0c4b17cf5009acc0bebf85898d8fbdb80da0db999a459c3daba8be487c76a8199e36562b95fc2c4c5c6c7dddedc06d0206dcc21cd22ce5702016e1f6c34706f7e777b4a54cf25266003fb7e16eef6e0336e666e72b84babcbe3725162a679515b4d5c30b13171b1f777b701b4081b73087348b395c0751bb54087db0d1bf45d9d0c528b1533cacc098541fedf85898b8d8fbbbdb80da040db984244aef0e6f43edc03aa4fa862945990d868a85e542807f6fc2dddedc06576e6f7071d52772d4b5d1df837616262e36eef6e031036e666e72b8eb737b838b93613ea6993201ee7d9e90baf1f9e0781fed7131b1f4081b7308acc5ed4642c6ed9d678587898b8d8fbbbdb80da040db984244aedce0e2e44fa9be043ed9c1a4c04a7e79595c6a701a0dfdfc2c4c6dddedc066dcc571e70716c27df605e1796fe16262e363eeef6e03681036e610912b8137b838b90f93ea366fb01ea01359fb830b0f171f777b701b4081b485b9c5c894f350feb2b8d4e036fbf898abec02c4d3c2c3c6c7dddedc06d0206dcc226f71723d26d440b9ba36390dc696162e3ef6e03681036e610e6e764301367d4a1a3d5534741b733474b4d5ccaedb999b9d9eae557c2c5c7dedc06d0206d21253c3faa6e46ee43689b7171b7f233080a418b8dbada41985dfddd0ccc86d2686363e90b4b171b3859d898b942ca
]
set_option maxRecDepth 2000000 in
private lemma chk_b1 : OMA.R55.checkInstanceExtra 4139306683584 8 8 65536 115 true clqWits_b1 degWits_b1 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 43322963970688216001351852053726415386322638307934892402979069846812600807010444803791930196577696344207309655877248496422617088 extra_b1 chunks_b1 = true := by
  decide +kernel

private def clqWits_b2 : List Nat := [63,175,207,119,231,235,243,60,156,3849,197381,197385,15369,61445,61457,245765,245777,1805,197169,197217,14417,14433,14529,28809,28769,28833,28865,45077,53269,114709,213153,213185,4400,4432,4496,8496,8528,8592,16688,33168,33120,33184,4620,4628,4644,4676,4740,4632,8716,8724,8740,8772,8836,8728,16908,16916,16932,16964,17028,16920,33320,33352,33416,17488,17552,33840,33872,33888,33952,33984,66608,66640,66704,132144,132176,132240,18444,18452,18468,18500,18564,18456,18576,34856,34888,34952,67596,67604,67620,67652,67716,133132,133140,133156,133188,133252,69644,69668,69764,69672,69704,69768,135180,135204,135236,135300,135192,135208,135240,135304,73740,73748,73764,73796,73860,73752,73768,139276,139284,139300,139332,139396,139304,2076,2188,2100,2196,4140,8236,16428]
private def degWits_b2 : List Nat := [6399377,6400401,6399633,6400657,6401169,6399761,6401297,6401553,6405137,484243,484755,485779,487827,452373,453397,455445,453909,455957,456981,454165,456213,457237,457749,1934999,1936023,1936919,1939991,1940503,1804953,1804057,1805081,1807129,1805593,1807641,1808665,1805849,1807897,1808921,1809433,7735067,7736091,7738139,7736603,7738651,7739675,7738907,7739931,7740443,7209885,7210653,7211677,7213725,5794591,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,1093443,1095491,1107779,1222467,1615683,3188547,1096515,1223491,1616707,3189571,1225539,1618755,3191619,1237827,3203907,1483587,1745731,3318595,1876803,3711811,5808963,7381827,1109315,1224003,1617219,3190083,1111363,1226051,1619267,3192131,1631555,3204419,1484099,1746243,3319107,3712323,7382339,1227075,1620291,3193155,1239363,3205443,1485123,1747267,3320131,3713347,7383363,1241411,3207491,1487171,1749315,3322179,3715395,7385411,1499459,1761603,3334467,3727683,3580227,3842371,7512387,1111619,3192387,5289539,1238595,3204675,1484355,1746499,3319363,3193411,1239619,3205699,1485379,1747523,3320387,7383619,1241667,3207747,1487427,1749571,3322435,3715651,7385667,1761859,3334723,3727939,3580483,3842627,7512643,1113155,1240131,3206211,1485891,1748035,3320899,3714115,7384131,1242179,3208259,5305411,1487939,1750083,3322947,3716163,1762371,3335235,3728451,3580995,3843139,1243203,3209283,1488963,1751107,3323971,3717187,1763395,3336259,3729475,3582019,3844163,7514179,1503299,1765443,3338307,3731523,3584067,3846211,7516227,3596355,3858499,48837,61125,63173,112325,177861,190149,2156229,4253381,113349,584901,2160837,243909,374981,637125,2209989,454853,4257349,4777541,4258373,375365,2210373,4307525,4766277,6339141,4780613,897605,4633157,5026373,6599237,6861381,588869,898117,4782149,2340933,899141,2472005,2734149,4831301,964677,4634693,4896837,6469701,5027909,6600773,6862917,5042245,1028165,2994245,5091397,3059781,5156933,6729797,6991941,7123013,6379847,7425095,7490631,7539783,4000839,7427143,4397769,6363849,6494409,6887625,351049,4283209,6314825,6429513,481609,874825,2709833,6445385,6576457,6838601,989513,6953289,481865,4545097,6380105,6838857,989769,1005641,2578505,4675657,6510665,6641737,6903881,6969417,7100489,3086409,5183561,464715,2496331,6821707,988491,2561355,3020107,5117259,6690123,6952267,7083339,6379083,6837835,7214155,462669,921421,4591437,6557517,6819661,986445,2559309,4656461,6622541,3018061,5115213,6688077,6950221,7081293,986701,3083341,5180493,7146573]
private def extra_b2 : List (Nat × Bool) := [(22,true),(18,false),(17,true),(27,true)]
private def chunks_b2 : List Nat := [
0x1bdf3fa3d2274500003e3068089803a0cfa2f2c9b8e956ad571349c4f4ae401bef3fa3d427452c968b500007c60df2794044cf302cac5b0c1887d78bb85ec03d2a2551219178d43609f01ef77de7f47a7d4274500003e30682405419f45e59371d0d95cad5593c9c4d4aec05bdf3fa3d2274500003e30682c04051b43c74ae56c249f032724ac02deefbcfe8f4fa84e8a00007c60d0c8240a36010e95aae47939204f8ee005bdf3fa403e3068651f3092809402def9fd1e913ac968000400c0c4c00810b742058600e861e83aa01def9fd1e9f52391a8c13a2966b45af179fc6e800006060083017424120c145b9e4566bd2e4f4f94200414156ae2693d2a17f046f7cfe8f4fa91c8d13a2964b45af3fa0181f00c0c014318ba43de985c11429e4566a5055ab89a4f4a827c19bdf3fa44e8a00004060c9fcb631381a15c303050a90628919d407bef3fa3d427452c968b50002c0c01060607c3031158085bbc00edc3d2a2252b5f178ecf61c01f80f7bbef3fa3d3ea472344e8a592d16bcfe80000c012603c160c088e956ae0874ba6081c9f2725b859352a54b183fc19bdf3fa3d2274500030301b0440c011a2854812448c5460f85c64b7053b9e175b07ef77de7f47a7d427452c968b5000f40c011f0c06c110b8d148339c96edb9096f7cfe8f4fa91c8d13a2964b45af3fa00006018024c07d00b6110874ba60888884abd08ef77de7f47a7d427452c968b5000f8603606018020f88d00b76d2a254f75ed0477de7f47a84e8a592d4000b030f86056bc16fb3007ef7cfe8f489d14000300498620802c183a56ab89c398fcc19bddf79fd1e9f5000200b0493264399393958f066f77de7f4fa8120103014093b9a4a6281a0fbc0dbddf79fd3ea472344e8a5a2d79fd0048610dd2e9830108f49014153c8acd43fb02ef781c2f3fa3d3ea472351827452c966b45a90c52450002c32181f2187b0d284060e4f57015628103f8177bbef3fa7d4090602a79159a86a54c066f7cfe8f4fa91c8d13a2968b5e7f4016184374ba60c129401f010cc6c519067a09dd928160ba1e303f7be7f4c364402971819bddf79fd3ea000240230060d808064923d260f9fc62701fa01b7fc0e179fd1e9f52391a27452c966b45a8a48bd9008607c0f1a168be6ad76e044520e1f803e0fdef9fd1e90076416019d8c2632688178b8bd3ba7c628919a8aa0fdef9fd2040081a7f189c4b434a036f77fc0f3fa44e8a000c00218078d146a45088c0d0418a24671eb01b7bbfe070785e7f47a7d48e46a304e8a592cd68b5218a48a002c010020b2e8f8600f1a1a848c20308a14313b1bef613f036f77fc0f3fa3d20400cc64d102c17584a25008c62763784a80fdf79fd3ea46a304e8a592cd68b521824303eb9d8ab971b95947a8917a653463359b0c81300f8337bbef3fa3d3ea472351827452cd68b5e2f3f8dd00003c18100582505d20516f93d3e500657368b4f422082faf0bc952e2e433e01f4175745ee59023bee070bcfe8f4fa91c8d4622c4e8a592cd68b5218a48bcfe800018010802c1204e916fa6111a03c105f2aaf1722e5d9289206db10490400e9d8b97d15f83f7bbef3fa3d3ea46a304eb259ad0860007830021005824085b089512b288917266335b9dc5a670a81fc23bddf79fd1e9f52391a27452c968b5e7f40000c008401609024a2253d99f48b633e9820ab553da54bcba3bae0eca509f8477de7f4fa91c8d13a2964b45a9179fd00604013d2e983caa11170d3a9d5eb75c2dd8e83f7bbef3fa3d3ea472351627452c968b5e7f40000f06004200b04812513389748b6552e8b467d3ea2e96e4a3b170222b0a05fc23bddf70385e7f47a7d48e46a311627452c966b45a90c53c522f18000c0084016090216ca6052a72f95c9a9a1c1e2e1a1044c5d900b466162faf173b6251240c4820074fc31be8f7c1fc0e179fd1e9f52391a8b13acd68b51491576b72f92f573136f77de7f47a7d48d4589d64b4000300210058240928894ccb654159ec622d19a54285d5bae89405f07ef7cfe8f4fa91c8d13a2964b45af3fa0000c004080f4301fa43de9830c45b0403a57368b4f4bebb5e2e4ee783b29427e0cdf79fd1ea13a2964b5001587d6e0bdb2b43b1a8bc1d20779fd027452c96a0006004603e31010b603153c1fbdf3fa44e8a592d16a010c0f8080f430f44c0c95cda2d3d0f86ac0cdf7a84e09f183c0f57b38eec82f070d6cce137a800603703080cf5000543006101fe7ec83c404deefb7fc0e0f0bcfe8f4fa91c8d4622c4e8a592cd68b5218a48a00065d8ac0faeda8a8953dc622d12f18d05c4151a91422312018801d246d896b75c1dcf12018f80f7bbef3fa3d3ea472351827452c966b45a90f8bcfe3740000300810200b04a0ba40a2616f93d3e508010552fd8c42bb5e152047733c20f0153409fc03bef3fa7d48e4689d14b25a2d79fd0e58401254e958fa655ea5441bddf6ff81c2f3fa3d3ea472351627452c966b45a8a48bcfe800002041d0d05c1005827a44ce9ab55cab1c80c105520eb36848da92c7e26861faf82bbd0b7c07d44c0411bddf6ff81c2f3fa3d3ea47235188b13ac966b45a90c524500024164c29aad5cad1f8989c0601c84825b045501fe03f389d66b4e2f1b8e8838437bbee070bcfe8f4fa91c8d4609d14b259ad16a43149179fd0000607c010201d0dd21ef4c0a2c081302e0a2ddb6d759178d41c20811352bd4282b89f1c16f8137fc0e179fd3ea46a304eb35a2d48629001fd018f13652620df7a3d400ec958b76f385f7bc0e179fd1e9f52391a8c13a2964b35a2d486292280126070c0f8a0861e8142e0a1904040818e4083e0bf086fbd400b2f8ed07530cb7be7f47a7d48e4689d14b25a2d79fd00018802040c0f80e86e90f7a6252805c14102f8809d1c810b0bc4f5e2b8ea3b060bc1c765f87fc59e8f5001205c5c9d4186640b15a3b578841c0e179fd1e9f52391a27452c966b45a8a48bd92d1407c5fdc0402e3b10642fd44a044bc0e179fd3ea472344eb35a2d45245dbebc4af106fbd400b4597b3e33a9c2fe713a2964b5000a86036008d07c3a1705dc04deefbcfe8f4fa91c8d13a2964b45af3fa00000880120b4193015d22df4c090e1095531d400f8077de7f47a84eb25a002c6092a254f75b68877de8f5003b2092d95816805ef77de7f47a7d427452c968b5000607c0400a187a209248dfc1947958985bb7ec41bddf6ff81c2f3fa3d3ea472351827452c966b45a90c52450000408181f01d0c3d0288014212616ed76dac8bcfe354003b1f9413077c41bdf3fa3d3ea002491f0e054f0b9e397979707533032421ec910220df79fd1e9f52391a8c13a2964b35a2d78bcfe3740000102025068229933a5c9e9f2b9654ea584aa07f026f77dbfe0f9fd1e9f52391a8c13a2964b35a2d48645000607c6200a180e3d0249246fe08065211a27978b3a6d3e804821070eecf6537087c09bef5003c7563ad60c10f4138021831013b2582e841204def9fd1e900988152f8717408a0270385e7f4fa91c8d4609d14b259ad16a4314f148bc6e38f87a051e5c31bddf70385e7f47a7d48e46a304e8a592cd68b5218a48bcfe80000e861f7487bd302e68fe0cb2200dc0a3ad6176ba1aa94f12f2fa53a821f0870385e7f4fa91c8d4609d14b259ad16a43149147c851e8147884b01fd1ea00011205c5b9d4cc0c4813d1ea00179747533030e04deefb7fc0e0f0bcfe8f4fa91c8d4609d14b259ad16a431491401d92c0649c092ea407c1a27978b2ac5d0d8843d02e834da71e0844884070eeac75f1ce85be02deefbcfe8f4fa800020084013002d82cacff78077dbfe070bcfe8f4fa91c8d4622c4eb259ad16a4314f148bc6000400409261850fc7008105a331cab958aa1313480064a953484ad1df88e23f00ef77de7f47a7d40000840120203c1bb2562d82e002df70385e7f47a7d48e46a31162759ad16a4314800c20943930642c1c2b15b93ce674938d548fc804d0391af20ff03ef77dbfe070bcfe8f4fa91c8d4622c4e8a59ad16a43149179fd0000042009260095cac550e04c4043a200c61e974d2e718996d89704063cceb75d12857e02deefbcfe8f4fa84e8a592cd68b5e2f18003e1b0c05571ba15ad23de3a24c3132ddd7a10deefbcfe8f4fa800010484022617fc00ac5b05c003bee070bcfe9f52391a8c13a2964b35a2d48629e29179fc6e821c13c7e494fa5cae9f2fa8542a8140fe11deefb81c2f3fa3d3ea472351827452c966b45a90c53c522f3f8dd000138020929931580210418c287e3f27a5cae9f2fa8542a8143be10f389d66b4e2f1873c7442005ea001885430061403bddf79fd1e9f52391a8c4589d64b35a2d48645288dc00010c00814f93284478861ebe9c0ea7897c3495269717e783467b444708077c01bddf6ff81c2f3fa3d3ea46a304eb259ad16a43148606e0000809f20a32845f4e0753c4bc3c2797c345058ac04cc0339df1e19f28ef77de7f4fa91c8d13a2964b35a2d79fd00c00002020519422e0753c4781a43263a5d4e9807c6fbdf3fa7c6017d9431bddf79fd3ea472344e8a592cd68b5e29179fc6e800002021a061b4e41d38c5c61729047c09439578fd2168cfa616ea057c05bdf3fa3d227452c966b45af178c000080868187695c7cfd0d3f074c11b9709ab0278e530892f8c57e78529dd7c11f0c6f7cfe8f489d14b35a7178c8f4a8e8685e279055cb01713002e360a58bebf601d8eea519a246e05f1bef781c2f3fa7d48e46a2c4e8a592cd68b514f148bcfe37400001010d05c1807bb8aec11f068825134a6357d42074fa489188ac1c1df0c70385e7f47a7d48e4689d66b45a8a48a5f3f6b6069def0385e7f47a7d48d4622c4eb35a2d48629e2f191e954b1a8825e2f94180bf5e124b6e47d19ceec1c782fca3e847a49265c2f17d7e70ffa0c45d0d1717cbd2f9792890d7a1205e6017d2250d6f77de7f47a7d427452c96a0000808c23a1a0b8301a779047c0943954709657937818f3fa7d48e4689d66b45af148bc660a24722d1986a21adeefbcfe8f4fa91c8d4609d14b259ad16bc5e7f1ba04e0000404611d0d05cb10c3bc823e04a1cabc7e4f4b95d3e5f502be18f389d66b4e2f1873c744a031bdf3fa3d3ea47235188b13ac966b45a90c8a0000bd5ecde743d0c21843a247a39168cf47a42f6789447081352a9031057c05bdf3fa3d3ea472344e8a5a2d48bd900007c60d0cbdde43a75b8404964a97cb45e279643e01f00fa09c58ecac4ba39211c05bddf79fd1e9f52391a27592cd68b522803b202328447884430f40251313e032964aba4bc5927bc0b4502f87c1fe01def0385e7f47a7d48e4689d14b259ad16a292280003d901361b834710e8322834a58aa5a2fee00be02e070bcfe9f52391a8c13a2964b35a2d48629e29179fc6e8188a63436f1f93d2e574f9654ea014aa07f34f0385e7f4fa91c8d4609d14b259ad16a4314f148bc61f14c0a541ef2f8fcae46cc5e7f47a7d48e4689d68b522a4521d927968be5e2c87e428deefb81c2f3fa3d3ea472344e8a592cd68b5149140001ec8a068020495dd83a0c8812c552d17f7007f0179c4eb35a7178cc1369cafbddf79fd1e9f52391a8c13ac966b45a90f8a45e30000202ec825e6200ca54a8e627978b3a719f1d1009f1470385e7f47a7d48e46a304e8a592cd68b5218a78a45e7f1ba04e2c14fb25dc671f93d2e574f97d42a1540a0df106f7cfe913a2964b35a2d78bc61f00002021a080aeec608a0e0a618a2466a8d00bce2759ad38bc660f6450a6540c4668968a381c2f3fa3d3ea472344e8a59ad16a292286475d94b168bfb8a95f7bbfe070bcfe8f4fa91c8d4609d14b259ad16a4314f148bc62c7647c0000808ba34103b084c11e8cc0aa8299454e23379d8241bf1070385e7f47a7d48e46a304e8a592cd68b5218a78a45e3064744e2c764ba1e4894c0b8c2a71f93cbe5027c41c0e179fd02759ad4525aec97c3cb0f6f77fc0e0f0bcfe8f4fa91c8d4609d14b259ad16a4314914000179f647ce60c8091e9527950bc59d36800ba7108f04833072246e1df017a04e5726f64205c306781c2f3fa3d3ea472351827452c966b45a90c52452c7647c5d210f40a531e0652057269702003f016f77de7f47a7d48e4689d14b259ad16a45007640265088f07c86420f4a2532235db6df011c8f2202e2592a5027978b21f0bf807d0275ff64bc952b9342081070385e7f47a7d48e4689d66b45a8a48a6aec9a4c5b8286ce802deefbcfe9f52391a27452c966b45af148bcfe37400002170d0d43e0495402206c9b78fd2198b7a616ea02fc0288438cc62a721b7cfe9f52391a27452cd68b5e2f3f8dd0ec8808898e3f53a5d3a8837dc0e179fd1e9f52351827592cd68b5218a4b1d904974a620c30b30b81070385e7f4fa91c8d4589d66b45a8a48bd9209ab5640d8920204bd95cd5c0e179fd1e9f52391a2759ad16a292296bb3b62fc4d5bddf6ff81c2f3fa3d3ea47235188b13ac966b45a90c53c522f180001ecb9c04dd2271c5832168cc2aa52f164de760826d3a22d50fc0c26c68f01254cf8b7c05bddf70385e7f47a7d48d4609d64b35a2d4862900007b2e76e974b06a01024a786c28b3c02e070bcfe8f4fa91c8d4609d14b259ad16a43149147c00217647a051e14ca2022b97025e017a3b2582e88084023e9cd5e7f47a7d48d4609d66b421f178dc7e476795cb2c978273210cc5a02100b7dc0e179fd3ea472351827452c966b45a90c53c522f3f8dd00494c41c7e4f4b95d3e5953a8052a81fc41bfe070bcfe9f5235182759ad16a4314e310e26158c41d31070385e7f47a7d48e46a304e8a592cd68b5218a48a3e1ef640a5348164bda5d00b7de7f4fa91c8d4609d14b259ad16bc5e7f1ba000ec984022e1a0e8823e04a1cabc7e4f4b95d3ea263960bf00efb81c2f3fa3d3ea472351827452c966b45a90c53c522f3f8dd00076404043571f93d2198b795d3eef688409ef76cda9739804f4203a294ec6f081352a542c97b4a35f00efbd5dfa90cf5bee070bcfe9f52351827592cd68b5218a4127ac05fce9cda69539973a79fd1e9f52391a8c13ac966b45a90c8bd910294ec6f081351e952a164bda5d083ce27592d4abd44c192fbddff03cfe8f4fa9188b1388fb2a03d278ea00101d08cb62ca612a5c5f040be4d6ef441be05f70473dff0385e7f4fa91a8c13acd68b5218a70426076044121070385e713ac966b51494f9601ea15586de070bcfe9f52391a8c13a2964b35a2d486292280801d930a1d123e210105c341d107a6a138ac62370710c3e7f47a7d48e46a304eb259ad16a43228cc722d1ee8cb3a1a10b7dc0e179fd1e9f52391a8c4589d14b259ad16a431491401d93690878181c0c8580929e4f399d23124204d4b254aa54010b8683a2087fc05bedff0385e7f47a7d48e46a304e8a592cd68b5218a48a0036f64885327160ba09cd0fb37923e8804690070dd123d0c8085c341d1043fe42f3fa3d3ea47235182759ad16a432293cb3d96117b4f20cef77dbfe079fd1e9f509d14b259ad16bc5e3108c29700065a9d9ed76da2c9660b868c122174a6586102550a4538f846c31e8b4a351ee53a969c39848d42df0079fd1e9f5235182759ad087c5e372395cb2f16427161ef7cfe8f4fa91a8c13acd6843e2f18f0335eb017413e416795cb4c2492a5f2d9719819f30b7bbef3fa7d427592cd686508908c23c432107a5129b399fd922592e71220489bef3fa84e8a592d47d4ba75429e2f1d8d41cf28ef7cfe9f52391a27452c968b522908c21969334683a1732830d6208f91039168cc35d0cf0385e7f47a7d48e4689d66b45a8a48bb52fec2041def0385e7f47a7d48d4609d14b35a2d48629ec908c20028a5c74340cb099041381dcb04ec900fc33bee070bcfe8f4fa91c8d13a2964b35a2d45245388b869d9298247db0da97f4c2def0385e7f47a7d48d4609d66b45a90c524230947b2cb63860e25d2c13b25a4bf0385e7f4fa91a8c13acd68b5218a4e1d9c799f21138f0385e7f4fa91a8c13acd68b5218a7b27738646070def0385e7f47a7d48e4689d14b35a2d4524530800a2d266b29ac3a1a0bba3b0da97fa51def9fd3e36810c3bddf79fd1e9f52351827452c966b45af178c420014474191a184a64e04ac47c71173209e39e5f239409f28f0385e7f47a7d48e4689d66b45a8a48bb0daf64bf138ef781c2f3fa44e8a59ad16a29e2f18843a1a0e064c1640b85819b0677be7f489d144228f6450342210590c30ef77dbfe070bcfe8f4fa91c8d4609d64b35a2d4862922b3596c721003b3e30c110ba582993b3609cd08c400e289845a331c8f743a42f087ca3e7f47a7d48d4609d66b4e2f1913c81df2959cb27c4c3bddf79fd1e9f52351827452c966b45a90f8bc666b1c8400ec960ba53048fa963de472b965e2c84c0fe51f3fa7d48d4609d66b421f178dc71c0b0642d198e43120c6ff81c2f3fa7d48d4622c4eb35a2d48629141108c61ca0982049cb5c89c0e179fd3ea46a304eb35a2d48629cc19f2af226ff81c2f3fa7d48d4609d66b45a90c52703b8a04d9990a37fc1f3fa3d3ea47235182759ad16a4322aa14c333c090e3a927ea2e41dff0385e7f4fa91a8c13acd68b5218a4e07711838419798a04e41089f7bbfe0707cfe8f4fa91c8c3280114b35a2d4a2282271592d466355a2d3e30d182c22c177198bc2e284c231003823e00def9fd1e9f5235188a59ad08465e2f19863a4bb4994d6f18d1825162139623927f2397ca00f94781c1f3fa7d48e462cd68b5f18a089843b99f1f0626f781c1f3fa3d3ea47233b200329b514b35a2d4a2c3643405044e28d38cc14b938ba58c6007d2fc0e0f9fd3ea4723166b45af645044c21df06f4bef77dc0e0f9fd3ea472351811452c966b45a8f85044e29140bc61ef1d0d932ef7cfe961995a4ca289ca3bde0707cfe8f4fa91c8cec909868a59ad16a6d1d0a089c5683238c34609952e4e2e9631801f32f1c6433540d83bfe03044cb01ca25109710038463551b52fc0e0f9fd3ea47233c6b35a2d7b228221b584321c0b31b336ef781c1f3fa7d48e4633484cb59ad16bd9f18a0886d610c8702cc6dd87bfe0707cfe9f5239189760acd68b5339845044c262c4c201183acc2e0707cfe9f523918b35a2d7b2282261ce077c5412fbfe10881c2520977bbef3fa7d48a592cd68b5e2f1a8665088f78e8689977be7f47a7d48e46a30848a592cd68b5a19108ac21d19590caf18bbb23436a5f61b52ff8cbbddf6ff81c1f3fa7d48e46335968a592cd68b521767c7dda18a089c536f7b8c97a3f7e8a3de3b044de0f0b084787339873019f6103bc416170383e7f4fa91c8c59ad16a2822623127073077de7f522964b45a8f812542aa61697e0707cfe8f4fa91c8c27174b0b35a2d45044c60b31d236ef77de7f47a7d48e46a3114b259ad16a3aa19138a4528f19a4d0ec8d0cb451ef1f91caa315396982f96b700df32efbcfe9f52391a8c452c966b45a8f88845049568949a5520ca6dde5ccbbddf6ff81e7f47a7d48e46a3117e3452cd68b5170d0744422d1359b4daec0904b2f96820d6132b4983604837ca3bdf3fa3d3ea47235180062b058cc26278d87eb13a2966b45a8e85c342211485b4d816bc42df79fd3ea4723514b259ad16a3ee2f3c13c6e8154a698ea74fa5c7446085bfe070bd3ea47235188be1f1087ce14914840613c44fbfe070bd3ea47235188b0070c83c4e71088629139140d3006f781c2f3fa3d3ea4723514b35a2d58ac661311863a170a48be31a00369b02d6c01bddf70385e7f4fa91c8d45b1582c26230c008a592cd68b5f18e85c3ee28a48a3404f18ab4c2a6e77448dd92c209728ab873c744077c01bddf70385e7f4fa91c8d45a2964b35a2d58ac26230c003a170fb8bcf14917c609e37406855dceeb76482584298514bf53a7d2e3a203ff4cdeeff81c1e179fd3ea4723516c362b058cc26278c01ebf670f89ce1410852451381ba00e070bcfe8f4fa91c8d452cd68b51d0b8682922fb369b02d53d9bef3fa7d48e46a2964b35a2d47dc5e78278dd02a94d31d4e9f4b8e88c7b381c2f3fa3d3ea47234828a59ad16a3a170d05245e8ed3605aafaf7dbfe070bcfe8f4fa91c8d4590514b259ad16a3e14914125529ee777ba4c12c904f082c44c03fe8ef781c2f3fa3d3ea472358ac16330988c3f1800828a59ad16a3a170d05245a26d3605af0037dbfe070bcfe9f52391a8b20a2964b35a2d47dc51491413c62aee777ba259202026588e78e8802fd137deaa18fa884a1f9d66b45af179fc6e87478e8a522bd3ea4622f8641290783c2e80ba1c0e0f185c6
]
set_option maxRecDepth 2000000 in
private lemma chk_b2 : OMA.R55.checkInstanceExtra 4139306683584 9 9 65536 246 true clqWits_b2 degWits_b2 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 600671465656697347144737851672607235719603280658556164673031958175270458884096 extra_b2 chunks_b2 = true := by
  decide +kernel

private def clqWits_b3 : List Nat := [175,207,119,183,215,231,235,243,60,197381,197385,15393,15425,61445,61457,245765,245777,66317,14481,28745,28809,28769,28865,213065,213129,213089,213153,213185,4400,4432,4496,8496,8528,8592,16688,16720,33072,33104,33168,33120,33184,33216,4620,4628,4644,4676,4740,8716,8724,8740,8772,8836,16908,16916,16932,16964,17028,33320,33352,33416,17432,17552,33832,33864,33928,66584,66640,66704,132120,132176,132240,18444,18452,18468,18500,18564,34856,34888,67604,67620,67652,67716,133132,133140,133156,133188,133252,69652,69668,69700,69672,135188,135204,135236,73748,73764,73796,73860,73768,139276,139284,139300,139332,139396,588,660,2196,4140,8220,8236,8268,8244,16412,16428,65580,131116]
private def degWits_b3 : List Nat := [6399377,6401169,6399761,6401297,6401553,6405137,485011,486035,486547,488595,489619,452373,453397,455445,453909,455957,456981,454165,456213,457749,1934231,1934999,1804057,1805081,1807129,1805593,1807641,1808665,1805849,1807897,1808921,1809433,7738139,7736603,7738651,7739675,7736859,7738907,7739931,7740443,7209885,7210653,7211677,7213725,5794463,5794975,5794591,5795103,5797151,5798175,5795359,5797407,5798943,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701793,1093443,1095491,1107779,1222467,1615683,3188547,1096515,1108803,1223491,1354563,1616707,3189571,1110851,1225539,1618755,3191619,1237827,1631043,3203907,5301059,1483587,3318595,3711811,7381827,1109315,1224003,1617219,1111363,1226051,1238339,1631555,3204419,1484099,1746243,3319107,3712323,1227075,1620291,1239363,1632579,3205443,1485123,1747267,3320131,3713347,7383363,1241411,1634627,3207491,1487171,1749315,3322179,3715395,7385411,1499459,1761603,3334467,3727683,3580227,5677379,7512387,1109571,1224259,1111619,3192387,1238595,1631811,1484355,3319363,3712579,1227331,1620547,3193411,1239619,1485379,3320387,3713603,7383619,1241667,1487427,3322435,3715651,7385667,1499715,1761859,3334723,3580483,3842627,7512643,1240131,1633347,3206211,1485891,3320899,3714115,7384131,1242179,1635395,3208259,1487939,1750083,3322947,3716163,7386179,1500227,1762371,3335235,3580995,7513155,1243203,3209283,5306435,1488963,1751107,3323971,3717187,7387203,1501251,1763395,3336259,3582019,3844163,7514179,1503299,1765443,3338307,3584067,3846211,7516227,3596355,7774275,95941,96965,162501,293573,619717,2192581,4289733,620741,2193605,4290757,4291141,4749893,473669,6371909,6830661,489541,997445,2570309,6895685,6699077,1510727,1512775,7423303,1513799,5904711,6035783,7424327,7426375,7490631,7427143,1529927,7428167,121545,252105,383177,645321,6314825,6379849,6445385,6838601,383561,4315721,4512329,4774473,6347337,6396489,2349129,907337,2480201,2742345,6477897,6608969,6871113,350027,6313803,464715,6362955,6821707,4543819,6444363,6575435,6837579,988491,2561355,4658507,6493515,6624587,6886731,5117259,6690123,7083339,5149771,855885,921421,4591437,4984653,6819661,986445,3018061,5115213,6950221,7081293]
private def extra_b3 : List (Nat × Bool) := [(22,true),(18,false),(17,true),(27,false)]
private def chunks_b3 : List Nat := [
0x61f51aa016934ba60069e6890061f51a9d56ac489e4e00005a4068040605020e87f1580cc16c35276781d9f1b9a0149829124fe05f0061f158bc66a353aa120ed3e9e4ea7052281380b480d018120330270140c4a4021499d02e1f118ac5e3351a9d5090769f4f27538291409c0002d203402030301203302767b3e0505680694726214a0550b847c0b87c562f51a9d50913c9d1380005a40680ca4048ac06604e401fca055249cc9e19e0170f8ac5e3351a9d56ac483b4fa793a9c148a04e260000b480d0080c700402818743f5b0386e974d0d5364923c21068228154ac510d87fc0987d46a754241d8980002d203402031c0100e4a1b816119ecf844689624a08a5a043958a21801f8175000016901a974d9c4e07c3ea35426016901a011c3d40a0458135000016901a01088d00e354a280b87c5e3351a9d50913e9e148980002d203402031b8e1ea9723c749c802a94102512b06fc04c3e2b178cd46a754241da7d3c9d148a04e260000b480d0080c0c3a910e21cfc1aa508f2a271fc929904f80f0fa8d4ea8483b1300005a406e974c0191439f92a1c69c9d9ecf80ce60ad00d12c4943144ac1802f80f0fa8d4ea8483b4ea704c00016901ba5d300644fc950e34e4ecf67c064c239490da0289583003f01e1f158cd46a754244fa745026016901ba5d3006450e7e4a871a7271fd024927944ac1af00f0f8ac5e3351a9d5090769f4f27538291409c05a406ccc0241969464f1a8293884063114100852601fc0387d46a8483b130000a0401808120f820e21433170582234150bc2970161f158bc66a353aad58913e9e4ea7052270200c0409028fd6c0e0440c6e32810b41855be007c0b87c562f19a8d4eab56241da7d3c9d4e0a45027030100602044080a3e1e048167a3e2b0aa452e99ad809f02e1f51a9d56ac489e4e09800050200c0409198407eb6070c9268f04194c6ac2ac2470374ba6c8e4941027c1187c562f19a8d4ea8483b4fa793a291409c4c00030200a04018081309810e046323304468964b924948243948acae09f84351a9d58913c9c000140409040fd6c0e19031268f2a994c6aca82350244f2771f90c8e48e0ec562f19a8d5890769f4f27538291409c0c3c02808463e3302d5960461f51aa120ec4c000200c04097bbd9e42e0b0cc7011150bc6814b0170fa8d50980003010240833040141f32268e80e321b8b42a76150bc6813c813158bc66a0483b4fa793a291409c10020481060071d0c80c23a8130fa8d50900a03010241f1e2681c2d1968230f8ac5e3351a9d56ac483b4fa793a9c148a04e0001808120e0404060071d0c80c3e3204a620546994de3157955525241126c01bf02e2b178cd46ac483b4fa793a9c148a04e3c032a47c0b904b0fa8d502007188b838e0ec3ea353aa0002012030104821318ba28ca8b191980eaf560d4a453401fc94494c702187d46a754003184010090180a6317178446437480c4ca7654ab06a532aa610a49e04b50244f2771f90c89dce11c3ea355ab122793a9cc7e401c080480c0518082291631328c8cd92562d8783fd843158bc66a353ab120ed3e9e4ea70522813800c609010bc20061f9b92031329dd580c2af8218ac5e3351a9d56ac489f4f2753829138f8047a3e02c7eac54998aa5d22db3410c562f19a8d48913e9e4e8a44e09011340e3a190dc5b792adcea0ec462b178cd46a4483b4fa793a9c148a04e26000240433020c0c8071d0c80c8f318bcd8aa2aaacac87264fc1be08d40913c9dc7e432278381f11a9120ec0063048bc606c1d4fc8f40681750244f2771f9000024049219644ee2f46380989c563351ab1227d3a9c14098121c0223d168d19814421f018c5683e0ee40789c5824043207674cc6010011404c3e27158bc66a355ab120ed3e9e4ea705228138241c300f8e80c3e038149c088b2d063e02e27158c120241d9d18190241f02884bd52701438090122c6411283b10241d8003809cee78799f0568055486823138b0e024059d4623c4066300c808c02e2b178cd46ac489f4f2753829c789f2191c92d87f6b90130f8ac5e3351a9d56ac483b4fa793a9c148a04e09010124a057d49a484d1d018783e3d1f016ac54990a645129f4b646a985fc0587c4e2b178cd46a8489f4f2745228138700405043e0200e0ea34408e10813404c4e2b178cd40913e9e4e8a04e1f04e7462652fd6621dc3e2b178cd46a755ab120ed3e9e4ea70538f1409f2026030273a1c1fa31148b5b0ccbe6518e486408ad57092f908f83b0f8ac5e3351a9d56ac489f4f27538291409c0e09ce8141d2327048be65188207e7c1f56ab84902f823138bc60933a1c04a291a8e18084c8202f551e12c4e2b178cd4090769f4f2745228138433a1c0481874304517cca31acd70562207701d88d46ab56241da793a9c1f674399ed09f33fa21fe8c7948d0542187d46a84c091984004fd173f870ff24340587c4e2b178cd46a755ab120ed3e9e4ea705228138980e09198425638961221e1d0f1a474061f221121247230ca310fd80935e0df8430f88c562f19a8d4ea8483b4fa793a29c78a04f9013000c63a048185e233b644623235c9256381b2588f3f3624423e12c3e2b178cd46a755ab120ed3e9e4ea7052281389801a1010274433170401e38268e80c3e3d1f70983bf11b0511219a8248ed18c428761a08fc2189c562f19a8120ed3e9e4e8a45027000e812061788cec3148880d94fc04b0f8ac5e3351a9d5090769f4f2745228130000e09198b89038880407430159a518913199552530915afe0bf0862b178cd46a755ab120ed3e9e4ea705228138980c3c128247c56198b8f47d05aa4c85b299182405f0861f138ac5e3351aad58913e9e4ea705027136743807048cd1c8c0f809e05f328c6b2b41f007c0589c562f19a8d56ac483b4fa793a9c148a04e26ce870123347a3918200f8c0bc641d0187c7a3e81c21510f1207a11f03e27158bc66a356244fa793a9c1409c4c09ce870668f47230401f16008be6518d65683ef00b10241de84139d0e67b448ccfe8c603a1e523410160033b9e0498f3e2f051c3987c562f19a8d4eab56241da7d3c9d4e0a45027009080c3e3d1f0382c1c826292f1e02d58a933114aa5db6037c1387c562f19a8d4ea8483b4fa793a9c148a04e00cee78382c00e7c84062044a5d0004138720a39949007f2a928a04f248642fe39c3e23158bc66a353aad5890769f4f27538291409c001c160073b9e2167c0c3c1f68014392c90144572651e26f12717900555516c1d423808fc8187c562f19a8d56ac483b4fa793a9c148a04e1c0081484061f486419ecfc7c803c1c82bc2cc3e2b178cd46a754241da7d3c9d148a04e41009080c440e024ac2c83c7097a0e000966339ac4cc8b322c104bd46a4489d4e2ad5c532aa15004c592f0f8ac5e3351a9d56ac483b4fa793a9c148a04e410087058420481878561f2ad5c7a3e198aa5d22db013e44c562f19a8d56ac483b4fa793a9c14e585027cb8980242030f8f87dcce6f388726213a41c462b178cd46a755ab120ed3e9e4ea70522813800c652036847da23d68e8b41a311078102080fc7987c562f19a8d4eab56241da7d3c9d4e0a72c2813e5c4c010e6648409030f8f87dcdc3652252b671088726037c598ac5e3351ab120ed3e9e4ea70522813e840da21f02c4ba316544ba932950b80b202f118ac5e3351a9d56ac483b4fa793a9c148a04e00580187c7a569488941c8b351a9d58913a9c0018c7cad2a194b80b68970f8ac5e3351a9d5090769f4f27538291409c019dcf0073e42030704b0b943ec9c081c828a473409fcac512493c344b0af87311a005081588c562f19a8d4eac483b4fa793a9c148a04e00276773c06cf8f9687e3f91ca5a00450fc08c3e23138ac5e3351a9d56ac483b4fa793a9c148a04e00d0804399dd11080c3e160e48057263be184e40958a24bc0e143d86108384ba3a2d04e027f12e20483b006773c63cfe828547382c4b87c4627158bc66a355ab120ed3e9e4ea70522813800039dcf10b3e061f1604b068d968c7a0050e4fcb43682ec8220e038c85e08077c399d2d19cc262302351665322c145a002a14a721988468e46674cc65322bce5ac3e23158bc66a355ab120ed3e9e4ea70522813803420112e773da22167c58062c8e47c403d15c98f42c1854ba031e8e8b411e104881010f963158bc66a353aad5890769f4f2753829cb0a04f97130034206d10f8587c3e8e480572616144a52f145188417e70039bcc85fcb1a9281833a592167118ac5e3351a9d56ac483b4fa793a9c148a04e00036773da11f67f447ad0148c7a34651682642f0f0200bf2c627158bc66a0489f4f2745027abd62aa220f8383956915f138ac5e3350244fa793a28139f96858b308aca1f07072c742062352241d8033b9ecf8b347442968290d1661f158bc66a353aad5890769f4f2753829cb0a04f9713000039dcf664859f030f8f87dcd900f657318b3403912bcc9c5a30a94a0854013047e25c4627158bc66a356241da7d3c9d4e0a450270024926063607c7d42aa93325ac4e2b178cd46a755ab120ed3e9e4ea7053961409f2e2645a3c679d3099c4201c0e64844b030f8f87dcde710e842604fcaf88006773c63cfe8014716627158bc66a353aad5890769f4f2753829cb0a32e26118f8679d3099cf87d00e67362510e04979c43a10980df12801208b368c4a0047a4cda311ea0489e4ee3f21913a9c0387d46a803a40036cc00c3ea354260000446331637870df240b9bae00e1f178cd46a8483b4fa78520011b58023a6b9344b100ea0489e4ee3f203ac89e103ad46ac489e4ea731f901fad87476c9b074241a8c0560e21370f89c562f19a8d56ac483b4fa793a9c14e3c5027c809b3a250008c662cc89e32469182d83a911f8e00c3e6e0ac1ccc5a1f8be22b307fc5987c4e2b178cd46ab56241da7d3c9d4e0a71e2813e404c250008f3a3316018743f5b64cec691807522386e33056652f83ab95911077c5987c4e2b178cd46ab56244fa793a9c1409c7c2500135b8cc161f96858b3596c622378701c01f166a356244ea7072231f0c4580b262cd82cc3e2b178cd46a754241da7d3c9d148a04d9d1280046333d138701d241a45ccb269f90c512b6180be4dc4e2f56241b0c73a4e4b26522931e080c85ea7c09b8ac5e3351a9120ed3e9e4e8a45184c1159c48c562f19a8d5890769f4f2753829c78a04f90118187e425b64725611ea356244f275398fc80e87eb6c99d1842c3e2f19a8d56ac483b4fa793a9c148f84a003e0fc02d86d675b24e6508c987e598e7a23c4e2b19a8d4eab56244fa745058431e8f87d2895950a72f29082422b83a983da488834652e02c0be23c3ea353aa122793b8fc80984a00d2035daec27349c6e81c08c6e4ac8a14f0491aa67a00c5e3351a91227d3c294d9250c8528958aa500dc04787d46a8489e4ee3f202500644f0751804446e61a83856e5a0030fa8d50913c9dc7e400025c89e0ea300888c1e35070addd411e1f158bc66a353aad5890769f4f2753829c78a04f90130940191c91e0eab6181a4663f088752292030e0ccd532abd62532b219024c0ff88f158bc66a352241da7d3c9d148a30056beb83b87c4e2b178cd46ab56241da7d3c9d4e0a71e2813e404d9dc89df24755b0fc0c3e08a49208b198bd6a59671f9685fb308ac60e0e077c2389c562f19a8d58913e9e4ea70538f13e40c191cee48ccb61fdaee570118383bb08e1f51aad58913c9d4e63f2026128447e3a5b64ce876190c1243300399ca351583b800c3e2b178cd46a754241da7d3c9d148a04e06000446448733946e2dbcdccaae7d8470fa8d50902200243b81e1649230f89c562f19a8d4eab56244fa793a9c1409c4c25088007c3219a4926640f921aa6518ac15f5e2b154988406f9230f89c562f19a8d4ea8489f4f2745027130440032198dc2c384924d361f6a1946249af789189c562f19a8d56ac483b4fa793a9cc78a04f90136744a11191207e3a5b1f3263e3b0c1209219800ca5facd70440e0e56c2fe00c3e2b178cd46a754244fa793a29138473a3226921c82d2c954a17ab9230f8ac5e3351a9d56ac483b4fa793a9c148a04e25089200d9d270c86e3e3d1359c5a3f214a055bd81fc9b89c66ac483618e749c984824c6a21321792a3ca844b58ac5e3351a91227d3c9d1489c5b9db9de4aaf26e1f138ac5e3351aad5890769f4f27538291409c4c250881b3a32198f924933d0c0bc640f93490d318ad017e48c562f19a8d48913e9e4e8a44e2dce964a055bd409bab120989c371c0412e3ca5a491a8d58913e9e4ea732d8fcbe404d99268447e3a5b1d327308e1f158bc66a353aad5890769f4f27538291409c0c09128f8f87dcdbadc4d175044724826124a96031211005629ac027e11c562f19a8d4eac483b4fa793a9c148a04e061f120c4854394cacb03297017a2462b178cd40913e9e4e8a04f5ed2194b80b71230f88c562f19a8d4eab56241da7d3c9d4e0a4502712819d6e268825d43e59930225a24157385658994b80b06f847138ac5e3351a9d56ac483b4fa793a9c148a04e8543818a66a1f1e8f848081088207a6870161fa701fc9189c56a4959c25a693622418b118ac5e3351aad5890769f4f27538291409c0c3e3d2cc98a1501066f382d02cc5c2d61f138ac5e3351aad5890769f4f2753829cb0a04f9713664f2741d0187c7c3ee6c9acd3f2d1c058b2d8ecc1f0e0881c15f26e1f158bc66a355ab120ed3e9e4ea705228138187c4d3f33c80d0b137138ac5e3351a91227d3c9d1409d684fce952d222b407c1c1cb3d8fd87c4e2b178cd46a755ab120ed3e9e4ea705396c78a04f97c809b279d12e656c3f030f8727a3eacf364c26b35c058709390a4a28155517bb708146a62095c860ea508832652e02c7fe79c3e2f19a8d4ea8489f4f0a44b9d26ba49c864292cac5125140aa1bb937522424674a61027189d87c562f19a8d4eab56241da7d3c9d4e0a4502703094819d1f340b04d28180b3b26ea54ca8271450c526e2b178cd46a4489f4f2745227ce9ecb24a28156f71201004a112e1f51aa132e4fc5206a0489f4f2772d8fcbe4331913cac4d87c562f19a8d56ac483b4fa793a9c14e3c5027c80984a4026e4724753cad87e061f2d18ec8593040fe25c562f19a8d48913e9e4e8a04f9d5a57ca95d7ad3547cca096d87c562f19a8d4eab56244fa793a9c1489c804d60e757ebe190b580375b0fc197c2af49b8ac5e3351a91227d3c9d1489cb3792ab56d8ac5ea0489e4e89c623616055415c562f19a8d58913e9e4ea732c2813e5c4c25206609a3219a4c62b6cead0be651f567a4dc3ea354c7641016465b62b178cd40913e9e4e8a04f9d2f996c2d5a61f158bc66a353aad5890769f4f2753829cb0a04f972066332c56130c9a741d0187c7c3ee6d887b2c928a055bd847c9b89c562f19a8d56ac483b4fa793a9c148a04e061f1e8f8b42cdced823210408b75e167158bc66a0489f4f2745227ba176eec5a627158bc66a0489f4f274522730198f776bc5b4401d1183a87bc562f19a8d56ac483b4fa793a9c14e3c5027c864c9a061f9f329626e1f158bc66a355ab1227d3c9d4e0a04e3e1c89480266131588b326162c4652e02f84dc3ea354244fa793b96c7e5f2040132e4fd98c89e6226c3ea355a463108187c4e2b178cd46ab56244fa793a9c1489c803e3d1f07e4d132fd839d5a2d6d56f2e916e774119082009f1362b178cd46a4489f4f27452272a942e2d5ae27158bc66a0489f4f27452273019ae172b58744620074d6987c4e2b178cd46ab56244fa793a9c14e3c4f902690322753c8f8667c1f89968b263e74c066b85cad61d118801c11f1361f138ac5e3351aa1227d3c9d1489d919d3019ae172b58744620075d6987c562f19a8d4ea8483b4fa793a29140b87033c1e13045628b26cb2c3e2b178cd46a755ab1227d3c9d4e0a72c27cbe60803e3e0fc9a32130cd7ec0608b46f9db9de4aa07f26e1f158bc66a353aad58913e9e4ea732c2813e5d8ac35f3118425206907c7c3e934eb98cce6d644f2a126d20df26e1f51aa1227d3c9dcb63f2f90c8e609ab93f3c9b87d46ab56244fa793a9ccb63f2f9020097223e1ce63327c3eacf364c26b1586be6230965a401f93711a8d56ac483b4f270f47c1fcf67d3620910203c9e49678ac5e3351a9d56ac489f4f275382913960f47c1fac8c2a754140b260215b34b22f82cb022c62b178cd46a4483b4fa793a2914098cc603da1ca24b2b61a8b2c5e3351a91227d3c2925670a24b2b06da7bc3ea354244fa793b96c7e5f2025c8e609abf630c4643349d09b87c562f51a9d56ac489f4f2753996c789f2f90d20f84b91188c8599816a4c1633600dc921501f937158bc66a355ab120ed3e9e4ea70538f1409f20061f9f32840c8e4ee40c462b178cd46ab56241da7d3c9d4e0a72d8f1409f2f90030fcf994c966074743f1ec804d9ace4793a20840893b08f9030f8ac5e3351a9d5090769f4f27452285dae066bc1c2f5742ec160ca383f61f51aa1227d3d96cb83330bf630cc64267103138a49a483e4136905a32060c1987c562f19a8d4ea8483b4fa793a29c78a320b75ae9164b35b2d02d913c8e0662ec160ca201f12e27158bc6634498e138972a281481c4cd1262f19a81b8c85a9f4f6585397cc0e0662e0b3c2da8d56ad3e9e4ea732d8fcbe40807ecd6b322793b8ee43bcce603acc4e2b1a241893178ccb8b2f8ac5e40590
]
set_option maxRecDepth 2000000 in
private lemma chk_b3 : OMA.R55.checkInstanceExtra 4139306683584 9 9 65536 215 true clqWits_b3 degWits_b3 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 600671462960702680429673872205777453131258264919819199725932685617127051231232 extra_b3 chunks_b3 = true := by
  decide +kernel

private def clqWits_b4 : List Nat := [63,159,207,119,183,215,231,235,243,60,3849,197381,197385,15369,15377,15393,15425,15489,61445,61457,245765,245777,3633,3681,197169,197217,11289,11337,11401,11313,11345,11361,11457,45077,53269,213129,213089,213153,213185,4400,4432,4496,8496,8528,8592,16688,16720,16784,33072,33104,33168,33120,33184,33216,4632,8716,8724,8740,8772,8836,8728,16908,16916,16932,16964,17028,16920,33320,33352,33416,17420,17428,17444,17476,17540,33832,33864,33928,66572,66580,66596,66628,66692,66584,66704,132108,132116,132132,132164,132228,18444,18452,18468,18500,18456,34856,34888,34952,67604,67652,67716,133132,133140,133156,133188,133252,69672,135192,135208,135240,73748,73764,73796,73860,73768,73800,139276,139284,139300,139332,139396,139288,139304,540,596,660,1052,1076,1108,2076,8236,16428,65564,65620,131116]
private def degWits_b4 : List Nat := [6399377,6399633,6401169,6399761,6401297,6401553,6405137,485139,486163,488211,486675,488723,489747,486931,488979,490003,490515,453397,454165,457237,457749,1934231,1934743,1935767,1937815,1934999,1936535,1938583,1939607,1803161,1806745,1804057,1805081,1807129,1805593,1807641,1808665,1805849,1807897,1808921,1809433,7734683,7736475,7738523,7739547,7735067,7736091,7738139,7736603,7738651,7739675,7736859,7738907,7739931,7740443,7209885,7210653,7211677,7213725,5793439,5795103,5797151,5795359,5797407,5798431,5798943,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,1191747,1193795,1206083,1451843,1713987,3286851,1194819,1207107,1452867,1715011,3287875,1209155,1454915,1717059,3289923,1467203,1729347,3302211,3547971,3810115,7480131,1207619,1453379,1715523,3288387,1209667,1455427,1717571,3290435,1729859,3302723,3548483,3810627,7480643,1210691,1456451,1718595,3291459,1468739,1730883,3303747,3549507,3811651,7481667,1470787,1732931,3305795,3551555,3813699,7483715,3563843,3825987,1207875,1715779,1209923,1717827,1467971,1730115,3302979,3810883,1210947,1456707,1718851,3291715,1468995,1731139,3304003,3549763,3811907,7481923,1471043,1733187,3306051,3551811,3813955,7483971,3564099,3826243,1469507,1731651,3304515,3550275,3812419,7482435,1471555,1733699,3306563,3552323,3814467,7484483,3564611,1472579,1734723,3307587,3553347,3815491,7485507,3565635,3827779,3567683,112325,113349,242373,2208453,2209989,374341,6567493,4749893,375365,6339141,4995653,6568517,6830661,897605,6599237,898117,6599749,4880453,505925,899141,2472005,6469701,5027909,6600773,6862917,5126213,6699077,6961221,7092293,2994245,6664261,6729797,7123013,1215943,3280327,5770695,1709511,1840583,5786823,1856711,6034631,7605575,1414471,7607623,7636295,7734599,7608647,7639367,7569735,7766343,1428551,7425095,7736391,1430599,5428295,7492679,7623751,7738439,7570503,1431623,7493703,7624775,7571527,6541383,7458887,6131783,121545,252105,383177,645321,121673,6314825,6560585,383305,6347081,5118281,383561,2218569,4315721,4512329,6347337,6380105,6838857,514121,4446281,907337,2480201,4577353,4642889,5036105,6871113,5134409,6969417,7100489,6658121,7149641,104395,235211,4298443,6313803,366411,6559563,6821707,2676043,6837579,890187,4560203,5018955,6853963,6952267,7083339,6346315,6379083,6837835,890443,4560459,6395467,6624843,906315,6411339,6902859,7099467,2987083,5084235,6919243,7148619,364365,4984653,6557517,6819661,888141,5016909,5115213,6950221,7081293,6622797,7146573]
private def extra_b4 : List (Nat × Bool) := [(22,true),(18,false),(17,false),(19,true)]
private def chunks_b4 : List Nat := [
0x5f23c7a1e94993bfe0f08308a432253e9888a01086c13d90381c1f6fbfe00146b0580beea75400020f193ae61251659c5891f7ca5e0f08308a432208d1046a65006c420983fc7bc1f6fbbde0146b0580be001d0c85532834144521911114a9f9086c13c0e785c3e2717dbee00a3582c05f8d468330e8088230030c96a5b1f0bca980f70b87c4f70046202182d9725b168f85d69707783edf77bc028d60b017c003a154ca0a22d12947b2209261ae070787c4e2fb7ddeff80051ac1602fd7c35ea0d067d50000832750d193ae610eb2992cb2b99cb29447160984626cc00e4e38032a7432d8f086090b0afc33c0e0fb7ddeff80051ac1602fba9d5001d0ca550d064148f47190ea452210cafd79fd2910d06798484592c1c26011f0ef0785c3e2717dbeef78051ac1602fd7c35ea0d067d50000832303a8e049d73086992573b19d288e079309a070e832906ac68fd70b75a0bc5c0804cf857e1ae0f0f89c5f680582c05f8d468330010c6e0f03e36a15335503bc0e170fdbeef7fc000020c8f4733020078ce762ba511c4624ad56e5b16877419e1713ddef64b30b0683b840cc0e14079a1ee0707dbeef7fc0028d60b017c003a194aa1a0c8f54ca705034c9303b1dc8a4467cfccc6b0700fc81c1e1f138bedf77bfcfe800a3582c05faf86a3419803be3901780c83df08308a442181c808ef4918bf53a1a08138309f8f783c3e2717dbef00a3582c05faf86a3419800a0572477f29e0f08308a0725a0a9dc2070787c4e2fb7ddef00a3582c05faf86a3419800e8652a86804a605238c8762291086502401e7f8904827c7bc1e1f138bedf77bc02c1602fd7c351a0cc001a18808b8481f8c12a94471309a071ca086e0fc6d20186a05f8e783c3e2717da0160b017e351a0cc00a6a081cec09c2c873c2e2fb804305a2e07c5b17951431f7000b40a1e9061c1f6fbbde0146b0580be001d0ca55012381448228f5694a1f1104970d70b87edf77bc028d60b03a9d50c993ae612c86996cd3319cae76070741e27d06783c3e2717dbeef7fc0028d60b017ebe1a8d066003a194aa02068291c4521910ae48a5cfc0f4a048f71288350d94013f0d70b87c4e2fb7ddef00a3582c05f8d066001d80950411b828b4b65c170903f16e0f0a76f06781c1e1717dbeef7fc0028d60af800120a06460310142a1ddff07841845860ec6e72adaac5e771133852593484423e02e070785c3e2717dbeef7fc0028d60b017ebe1a8d06600010c062120a42a1d0c3a194aa3b55aa9500a068e8ee2b151144808ad8bc44291b28a785d69164d21118f86781edf7fc0028d60b03a9d5000c062140115c32648d75cc25969334b05547e805c0e0f0f89c5f6fbfe00146b0580bf5f0d7903419f2400141880860570cb30b08f258e63a50270308a072272ab811f0cf0383c2e1f138bedf77bfe00146b0580bf5f0d46833000c4043009050ae742a994728f0682a3a58289159e1a0c8e889a555aa67e2c151ac1022170a7c33c4e2fb7ddeff80051ac1600d400120a0c076392ab3598692c9dcb068106473edf77bfe00146b057c00478c024142c331a474329a4b278050708b71cf03dbeff80051ac160753aa020d048287518993ae611c95c8059945c63c0f6fbfe00146b0581d4ea84828020d1d4703920090afd7309665631c0c7de0065b4460142a9611e82070b87c4e2fb7ddeff879fd00146b0580bf5f0d7a83419f5460020d04828701c1d449d71d184622e58acf4a2d17946da8f147a4964d0801cc025f18fbc00c9678c028552c23d039e070785c5f6fbbdff000a3582be01048283088c5e29081df7cafe01cf859a0c2c9a48a11ad9c85e291102fc61c0e0f0b8bedf77bfe00146b057c000905060023a154cb118bc52100d050ecae45ad9c85e2214a8d205968348d66d9f857c73c0e0fb7ddeff80051ac1602f800120a0680475181926a709115d92742a994144521911113fa51080fe30e070b87c4e2fb7ddeff80051ac1602fd7c35ea0d067d50006804120a0e0ea24eb9846125031c07659659d0caab55028562a22822b62f10f8c381c1e1f138bedf77bfe00146b0580bf5f0d468330009024143a95da0c92c9d0aa6599028a045219127e0704860dc13f187b402c05ff2393ca461c49c0f6fbfe00146b0581d4ea80004120a0c0481a3243235d72b984b2d2669dce8a7e06b81c2e27b7ddeff80051ac160753aa021206824143275cc2302bca0b23965b38cc772c1a01c1e080a013e30e0707dbeef7fc0028d60b017c0018048281a01090ae7432954c928538281a902c9dc8a4322345113f330d81c0ff1cf0b89edf77bfe0240905060c966198ee58340383c10144c61c1f6fbbdff000a3582c05f000342409050c8742a9954e0d051dc8a432233d113f330d81c01f187bc00d066b48aa562c23d026e0707dbeef7fc0028d60b017dd4ea800340209050c9228a75cae6197965a0cd331d0aa6507034146b229127e0ff1270383edf80051ac1602fd7dc8e480004120a098481a180ee570aeff83c20c228dd4e3ae5230f74525cf417e1ae07b7ddf000a3580bfe472400260d04828303a19476a7054ae143ae5230f640d89381c1f6fbfe001468004c120a00860571d890351def943c039ae0e94e741bf8419c0d70b89edf77bfe000090504c1a32b2598663b960d00e0f0405150d7b7ddeff879fd001602ff91c90002bd226090506e8f5396074cfe5230cc7b0d6c35ed00b017fc8e48015037570e8f4b1870383c3e2717dbeef80051ac1602fd7c351a0cc00120a00860651301a6511eff83c20c228dd4c393112e7a073d9111815f13707da0146b0580be000308b4ea2910f68c718b81c1e1f138bedf77bfe1e7f40051ac1602fd7c351a0cc000af48982414228dc0d3288a9bbe401cf80f68c2252fc2300af8c3ddeff3fa3d21a331888082070b87c5f8006cd63b40a44ea2510383c3e2717dbeef7f9fd00146b0580bf5f0d46833002914c0af49d8724547036973f03940f60942060cc6b0703fc61c0e0fb7dff000a3582c05ff5391d5e48002414010ed50373a1e819d7f0984b2cd2bc97bfe001f89b81c3e2717dbeef7fc3cfe800b0580bf5f0d4683300239289509053d255269300e0218098b0ca671d4b31a06f80b81c1e170f89c5f6fbbdff000b0580bf5f0d7903419f2400120a1940e5f1816198ca671d4b31d8577cede007f841837a9aa95342160ac7408e52304e42110bfc61c0e1f138bedf77bfe00160b017e351a0cc00120a1946108031d4b2cbc0c381c1e170f89c5f6fbbe00160b017e351a0cc000709050ca3099447be75f0327c276060dd54a9a10b056090403fc61c0e0fb7ddeff80051a0009050ca3b2cb3596763aaaa2e37ef833c1e1c0c381c2e1f138bedf77bfe1e7f400582c05faf86a34198012a8e4a04829e92a93498072f8084c58663299c5994468ec66078741c270ef80b81c2e1fb7ddeff80057ebe004be292209050be652cb3596762b1d4cc0f0e8384fc1370383edf77bfe1e7f400582c05fafb91c9002551c9409053d2552693004581233194ce3b166152b331381c0c1bd454f421b0eb948c0ff80bda01602ff91c9002986e7a1d2b1624f6f782820a70383c3e2717dbeef80051ac1602fc6a341980024650101a4a3befaa3c037f0833802e070787c4e2fb7ddf000a3582c05faf86a341980024073297c043b88ccbbfe0f08306ea6a11d87209c282fc0400542095a30170387c4e2fb7ddeff800582c05f8d0666c200984802180008f01193be0504339d8ae5607ae87f802eb28b0683b87c27e00e070b87c4e2fb7ddeff800582c05f8d0664013090043000405de47192e8903f2e6171c2a0989f1607f3670385c3e2717dbeef7fc002c1602fc6bc81a0cf922612008600080bbe0504191b0ae48201d592cf2c1a0efcd086835bcc36a713e28148205427c90a7c81c0e1f138bedf77bfe1e7f400582c05faf86a3419a392895200984802007a4984d77c0a08073a960beca67974ec0f09f9b385c3e2717dbf000b0580bf1a8d0666c4e27c4e29040a13d42ef03dbeef7fc04c24010c202ef1917574482e102040e070b87c4e2fb7ddf0008980430004047c5b2a03852a25189c5169b97785c3e27c0020eb609d4228b928a9c0e170f89c5f6fc002c1602fc683313008610177c0a083f201db060f1689c27b2070385c3e2717dbf000b0580bf1a0cc4c0218405de3fc2e2c5a2709dc81c0e1f13dbeef7fc002c05f8cc480200150800b2c898acd068960d1053bbc4ec672b87fc26e07138bedf77bfe00146b058035ea7544c240100081057899017d72b7612e5767b40d0773c1a44007f2a7bc028d130906000238c882bc510387c4f6fbbde01602ff9033e4924ba40e572f9a17e773e632e070f89edf77bfe00146b0580bfea0cfaa24010004c323202e0af1eb9d4c25968344ec5733960d0770f82fc4dc0f6fc0028d010c082327a3c8a8b1970b87eef78044830000c87e482e25092bc168f8b61690cbda0146b0580bfea723abc91d89848003a8e0a861ebf291942a70b87c4e2fb7ddeff800582c05faf86a341996596d12c1a0ee94478415caf25934540736a713e281482017e54e070b89edf77bfe00146b0581d4ea89004002a098c80b82bc7ae5730965a4d02c1a0ee66080383c2804f89bda01602ff91c9e5224e64e070b87c4e2fb7ddeff879fd00160b017ebe1a8d06694472544c24010c000f126127d24d2502e0a075e160b25f2db481c76078744e1ff2a098026e070b87edf77bfe00146890043000104642679120b83f4a125785b1f0b42da1370f89edf77bc02c05ff2067c9590917a492e90395cbe6f382fcfb0cb87c4f6fbbde0146b017fc819f247624180015c411d72919cb1f2f0925de6f382fcfe89b81c2e1f138bedf77bfe00146b0580bf5f0d46833010c000fb7f3f048472b3adf0411daec905c1f898708c4511488071932da07607e0cd8274e09fc49c2e1f138bed00b0580bf1a0cc26ad3b6171627809b81edf7fc0028d60b017ebeea723abc9010c000f87dbf9f8eb208ec48751315da059191848bd73d01fc49c0e170f89c5f6fbbdff0f3fa002c1602fd7c351a0cd288e4a933d2592681da2cb6856cbe5832badf8243b2bc1e2b362713e27148203fe26e07b7ddeff80051a0218001d6fc7f3edf0411dab4ec243316da0bb2c9212ba1270385c3e2717dbeef7fc0028d60b017e3419838043075bf1fcfb7c0ed5a393b090905cc2e2c4e05f1270385c3e2717dbf000a341c0218001f6f820af5763e175cad22913a8b024e070f89c5f6fbfe00146b0580bf5f0d7a9c81a0cfabc9ef0c0000237990a82676bfcf20ed84efae4030891288f2412f9a4d5d01f983e222284be02e1f138bedf780582c05faf86a3328f78b024471333b2127bcf84a130c4dc2e1f138bedf780582c05faf86a343e778a45939839162c1323c9bb8c09b87c4e2fb4028d60b017ebe1af53903419f57929530a43ae4b3d7288bcb03f3499c3e70b87c4e2fb7dff000a3582c05faf86bc81a0cf93de2c94916264a23f9a4b2681f70291627d47e6144ec89cc438efc4a4f1f93ca1df39f138bedf780582c01a94493de2c099826e07b7dff000a3582c05ff5391d5e480800302a779f26f7b105d2732815c90bb128f8c3d7e52300be6fe1f17dbef00b057e3429778b225589785c3e2717dbef00b0580bf5f0d4688e4af789a522ca2f702ca9cf81c2e1f138bedf7fc0028d60b017ebe1a8d0043032153bde27b3a548f90778c83e6379211c9526948b3b814a7fcbe40af9bf81c2e1f138bedf80051a02000c0c8547b3e41c415daf45c3eb4dc84e295168dfc0e170f89c5f6fbfe001602ff91c9000c0c854ef1ccde02761e41c70371d6ea2b175c45abd5b8becf76211e90fa5e614529cd0df80bdbef00b017fc8e4f78f2942815c91cd38f339503cf0b87c4e2fb7de0160b017ebe1a8cca249ef160488e2667451a4b1e787c4f6fbc02c05f8cca048ef15c48c1270785c3e2717e0010100060642a77bbfe09c6c01c284f285462714db07d78b09ac6c0cf0807ce7c3e2717dbef00a3582c05faf86bd4e40d067d5e480800302a778f3d731985288fe6929164b26f307607439101fe6fe2717dbef00a3582c01af53aa5124f5fbdd82c16494521350c7c0e1f138bedf800582c05f8d46833000c0c8543798c0cf53e038e695016405c2e2804706e16778eb7741f389c5f680582c05f0d5288e2613404c0170b87c4e2fb7de0160b017ebee40d067c928123bc5738f28724305658bf7f13e0b873e070b87c4e2fb7e00160b017e351a0ccc6002a0c0c9de033d5ac6f159b87075baddc52a213da80be6fe170f89c5f6fbbde0160b017e34198395bde3b0e4de7124173178513e0dfc2e1f138bed00b0580bf1a0cf1227c9b4e3ee0080061de33188b615419381c2e1f138bedf7fc0028d60b017ebe1af5069d50015061de3cf5cc25929129163b7418cea2c686e0ae4d4703fcc7c2e1f138bedf77bc028d60b017ebe1af5069d518000a9de3cf5cc25929128c664282389bb8de0a41c132d837cc7c2e1fbbde0118000a9de631881c642b99c3a0f13c4c9c3e2717dbeef780582c05f8d06625241732af3270b87c4e2fb7ddef00b0580bf5f0d4686f18000a9de631d8c425071211c9526ee37829f18fb0960987ddeff57ac0230007b09e472b055654e07138bedf77bfe00146b058035090006014833f6063b799515eae3b1d59ed02c1a0b2691000fc61c3e2717dbef00a3582c05faf86bc81a0cf923a3b8ecf5ca4611470ad3b3499e592b2412a96259300e09f2a70385c3e2717dbeef7fc3d5eb00a3582c0ea757d9df0004bc0307b9e7aefa1dba8a86415ab4ec6f30b0fc2c53113c1c284f285462714d84d6d02cf612c2df1870b87c4e2fb7ddeff87abd60146b0581d4ea803d8791df5cc82b569d8c7d82cb419a662b038509e50a8cd62714d8427e6100a3476642a184a54e070b87c4e2fb7ddeff87abd60146b0580bf1af5391d5e4aad5eaef61e4de76151d4e06eebb259ed03a1a4b3d84b8812dcd3411f98fa0c0e04be64f6fbbdfeaf580580bfe4727d8793098c707537190a4964b9ff9a572873031a30f0b8bedf77bfd5eb00a3582be1dfb0e06e631412e91459345e72b19387c4e2fb7ddeff57ac028d60b017ebe1a0cc77ec56aa0de761c98ca4934b25c967fbf78c7c3e2717dbef00b0580bf5f0d468336313d2c8f4a1349607621cec63e1f138bedf77bfd5eb00a3582c05faf86bd41a0cfabec3c8efafd82a1491659ed18d5aa837b19884f311cc1c6438a6534982f81cc21ff30f73b6138f0b8bf0320a547dd319387c4e2fb4028d60b017ebe1a8d37db7229841503270b87c4e2fb7ddeff57ac02c1602fd7c35e40d067c91c1c0ddec17b18ea08281bc5b731383ccf8fc1728865f05047cc7edf78051ac160753aa79eb950a5d84b25c9e5062c4a9c0e1713dbeef7fc3d5eb0084801eceff80607d323ba003a3e1c4a263080a138801704ce001f1870787c4e2fb402c1602fd7c3519e802044d91b419e1920385c3e2717ddeff87abd601f66945c705604cde2862a85464f3109c536cc9c7ddeff57ac026ef6054ea838703dbf000a3582c0ea7540012181f7ae64403c2064e1f13dbeef7fabd601602fc67ec38190a85131a158c5037a5d281f2c958ced0d99383c3e2717dbeef7fabcfebf40051ac1602fd7c35e40d067c9297b3b0934bfa497cd321c55c203001c8a7ae62290e38001949c0c0ef993ddeff57afd87738150a5d84b25cac5767b8e1c2e1f138bedf77bfe1eaf58051a123e0efd83a572bcea6e150545da559944c62f085b85001f4070385c3e2717dbeef7fc3d5eb00b0580bfe40d067c9e52242430007b118791c3b8faac3b1beb991c38b4262813a8427e7de1713ddeff57ace02bf61dc327d59f785c3e2717dbeef7fc3cfe800a3582c05faf86bc81a0cf927ae5114fa91f4eb8c0072fe785c5d0984850a113e0ef3853b778281bf3ef0b87c4e2fb7ddeff879fd00146b0580bf5f0d7903419f24f5ca22a011de92601cbf9f171242612142844f83bce14edde0a067cfbc3e27b7ddeff57ac02c05ff2067c9287b394570cc433ed00a3582c05fafb91c93d7291245460ece47d81e787c4e2fb7ddeff57ac02c1602fc6a34f61cb6a6434ede672e1f138bedf77bfd5eb00b0580bf1a8d0a5ecdb966272e07b7dff000a3582c0ea75400121875c623a383c20054297612e962813d8ba1870b87c4e2fb7ddeff3fa002c1602fd7c351a0cd8e62279b81cc8281bd2895471309be90397c1e1d13827ca9c3e2717da0146b0580bf5f0d46833229100e43810f85c3e2717dbeef7fc3d5eb00b0580bf5f0d46833f677fc0a522028c0312c041ae9c4f8a410274e81fc63c3e2717dbef00b0580bf1a8cf5451d63463c0e170f89c5f6fbbdff0f579fd7e800a3582c05fafb903419f2794890004bd88c1c0c158ae1dbb8ec6fae61f222d0989f17812ffa51c56278544fe30e070b87c4e2fb7ddeff87abcfebf400582c05faf86bc81a0cf9212007b39489381dc60ee69e6b4e60f48c4a08e2b13d9e1533e0f182d10f8c387c4f6fbbdfeaf3fafd001602ff9033e4b17d3caf613c328e2bd863c3e2717dbeef7fc3d5e7f5fa0028d60b017ebe1af206833e49eb94890004bd845460ecfa703be6870ad540234e60f48c460c83214b6a21f1870b87ed00b017fc8e49eb948c1884c842d583c63c2e1fb7e001602ff91c9139eb949d460d9c31e0cea6e7218c06230080781c1e1f138bedf77bfe0d4000051abe60b017e541a8cc69c8091e5b8e07338f923a3be6876703d72b4da722a31a64c302a95ad81e15ccf399d4df1b8a350bfc01eef7f9fd019697a4a0594925b076378644d3e070b87c4e2fb7dff046af982c05f805a8001af506634e475792546ef7fc0da6c905b63b45d6c8a7a0575cc3d849a5ca1cd2b92c91ccbf64c4e9cecf6f2f986be646be54e1f138bedf7948b35b46af982c05f9146a34051877f245f07ddeff3fa3d20a302b948b09eb81edf83500001469e9c2e4729047654738e9e54e170f89c5f6fbbdff046af982c05f8d46634e4727948c4591465bddded8529c506e8a87769338ae673b1b3000ff2a70b86ae57aac543cac564a892a70387c4e2fb7ddeff87abd7ec00b0580bf9d8d4667a6f389a6703bb60925dd5ecf5c2e1f138bedf77bfe13befaf982c05ff806a331a7214bc92221f98d33416021cd6ba452e9c4f9349459290a77011f69f0f89c5f6fbbdf3b60b017e3519b4ca263d53da7eef7a94d058cd954beef7e70a263d5154bc0e170f89c5f6fbbdff000b50008d60b017f3b204e06a331a78bc6df20af17a482e0b47f7d0460f0b843d0b043e6520a53fe5f2077cf5c1f6d6d1abe609154a72061e947ae1f13dbeef7b017e33e472795cb9d9a0b1cde705f9f29df0f89edf77bd80bf19f2393cae5ea0a263e6f382fcf94ef85c3e2717dbeef7fc3bec1602ffc035198d3623a20694a263086ab40d74e2753e271482003f38e070b87c4f6fc1a80046b017e33e472402123cb71c0e6718e856703b8ef94ad379d833e00f0383c2e1f138bedf7fc024dc70399c6d4002357cc1602fc77df198d15cab57f805439379dafd8725d73105f05114893bf0ce0f2cf68160b29313f9e787c4f6fbd80bf19f2393cbe6944b0196d7381c2e1f138bedf77c1a80046b0580bf198d002dd6d365b63b20b5856ad1c9bced5c09aec505c50e204e0bf00f0b87c4e2fb7dc2e60b017ebd198d0b82dc43eb9c3e2717dbef1930580bf1a8d37bba2936b7c2e1f138bedf72b95ec1602fc54761c9bc6634c4e20b936b70383c2e1f138bedf835002d615b54ee3a7237bbe70f03605c131427942a3138a6bd5fae1ac6c0cf0827c03c4e2fb7de8d60b006bd4eaf5db1d825164a426836383c3e2717dbeef7f9fd0be60b017e3519ecf4644307a41546c70385c3e2717dbeef7fc17cc1602fc02d4000d46634e439f93dff0358d058080a138d7d00b880136f389b15b43f339a9748928b25226ef7702c13fb5b85c3e2717dbef46af982c05f9146a331a01c86881e2a4ec6f1561f1248cd6f81c2e1f138bedf77bfe0e172395a80046b0580bf200ec82331a2bd5cbd3b0e4545c2461403ee7e070b87c4e2fb7ddeff8005a8c1602ffbed61a8cfc05834040509c6be805c4009b89b1e6c70f89c5f6fbbded360b017e63288d467b22035a0d6e070b87c4e2fb7ddeff80057cc1602fda800efec06a331a723c0de6b724b068080a138d7d00b9b087e6735229726928b252deee0581ff6c70b87c4e2fb7de8d5f30580bf228d7a8331a01faa436c0a95e3b161e0e289dc75c95d84ba4c9605f6c70b87c4e2fb7dcc1602fc6634ad8b15e7637e23125c936383ed36af981e122030ed7e170f89c5f6fbbdff069af982c05f98ca23519f2021c914283424443f339bcee787fa1d2e880fdadc2e1f138bedf77bfe1a55f30580bf2e924803519f2359a108724882843a8399cde773fa01fe8f480fed3e070b87c4e2fb7ddeff83511ac1602fc00331a72393ca44a2d18d315b5402d6098b884b95b904b84816b8707843784fc03c2e27c050364f15adc2e27b7e1e252087c628f327bcbe4635781c2e1f138bedf77bfe08d5f30580bf6a0006634e434f922b3bf29128b22b55c201f904c5c2f5e970902dc1e10de13f00a34823b192b5a476335781edf8779ce46a70387c4f6fbbdff046af982c05f80067c8e4f2b9689459175ee1729047632579d9a4682c7379c17e7827da7c3e2717dbeef7964d2c1602fc6a34dcb465c0e1f138bedf77bfe1eaf5b51a6d76c7b1acd5f88c582c05f8d46600196c4803ad2944c7a901f80385c3e2717dbf118a357cc1602ff60411d8d469c85772475ca45a308bd6f904c5c425cf865c2e1f138bc6e38cc63d31a0d4103260c781c3e2717dbeef7fc3d5eb60b017ed569b5db0d61a8cfd800d86c4803ad2944c7a9e8035e77386a07b1e0f0b87c4e2fb7ddeff80ad7cc1602ffbfaf1a8cfc040d2944c610d06c850444e1b7c20c00fec387c4e2fb7ddef60b017e3519e94d058d8bb4bc1e1f138bedf77bfcfe85f30580bf1a8cf4a44da183d20aa69787c4f6fbbdec05f8cf91c9e572f5e5131f342fcee7cb5fc3e27b7ddef602fc67c8e4f2b97af341639a17e773e5afe1f138bedf77bd82c05f8d467b02e9275ced7f0383c2e1f138bedf77bfe1eaf3fafd0d469b5db0d646af982c05fb5483ecef8ec683519f23e3e0542b55dc93b8e8e1cad422c8bd6f927140131767c01af307a675e1391b0323df0070b89c5f80a052a337cb85c3e20c11a3bf88a95e771d1c057a86fc785c3e27c0608d208ed5c771d1c351f1098a04ea18fc785c3e20b85abd2fc7ddeff57af6dec34967728eb70f89c5f6fb982c05f8d467a72eea19a8f6b0580bfea723abc9eb7291aa46f0f89c5f69c0ee3a60b017e3519e6999ae170f8c3018c389c5ea8babc3e27245c9,
0x400ef050163000919209e1910172c00003bc14058c16a325b1018a900808060100013c2255e2895c802a32996603b958f0612b8828000080008640610c88414405c0f0d2516806e01bf1f6fa7c89c542d099c0600008340a1201940202230c16ab6191000c702808000400834a8ca65ae8ae613c294c0563b88200300004241b0190022500013c20c220dc0a033e1f8023b111c9567714b38ae6108d402022a09400046578418441b9382a0103180ac775584152a7150b070087a8a340501000b90d02810c8bc512b9005446859a257ec24e204000100a120d9fca0500010b86486824c43905110824303a21bed6380d8447d3d858e8634995cbad2d8140400020340a12181196cb5200c80cc0200d021068081c1a2a010b852310c014a55d1982c3b6895cc21c901400040906c064020381a1b018c0830019000c325a8145a0417a4060e2e148c40a2203cfc7c1d8042cab39088520d1d1e448366a175a4573087340d011509c1a07170a4620a8288801030599e0f120e084d42e9d0f2293a8a1e7a07808823aef1106e5403aad52a767b28ba2c151d0ea08144c1e3b390be203008081c0f00801909f2a32d946163181929b2fbc00022e1481e0107028c8c84fb1888412a01c00cf2b24cae26a000040f009911a0e0c94830544d115141d43c2c3c5767158c0776697f9a760fe81dd8e6a5c41e01110c80b070621a8d2090ca80744268945a0e9b1ff0316ad89097ec603a022201dcce96c0d8e8e33514d84b0e8081e1800951348a0c8c4be762aa48aece2b180ee1f90641e1900b2596642aa3430be2ba5fb0c0c170a46200838140d320e488412181dac88000d8e8e0709a8dc341540b019128041c640d83c325222f8418442081c94864b18d2e482b88ca360783c020e3206d0c9631a4c3c9150644a01071901fe106110824303a202f0d22928b4e9363fe062d6d3a06c131e681e5c29188020e05034c8392210486e003b85ac88370006c7435408682ac03c0412008398e182a280e0e12848026407225300ff083088412181d101786928b41911074d8ff139e452723c338ac603b87c0be0e06111b23673903a0c0b9121a072d064d8ff818b541906111b2e92110320c22395ae42710d8263c72242e5c29190240a21988124420a21be226b0d9c0f011509c12128042a6404f85920c2f954ec437fc0c5b207170a46232028884121b81ac88212c12020480460325cad4802f230145a081f9648eff801d9aa9c87d402010485d168520064c09011500217181196c4007324be555a0fd86767fbf81e27098e04904049bcd40c22105b5e04894020ef08c0360c2205d8283202d97310862e05a2e040b0422952798e7e5f26c2e2500f84601b0c8300a441b9647e4774905db0d2d92c2f30b808a84e2305481b008c0364007215861a383804010d9001c832a1189c15483804305cad97032230b4b23f23c01fa00ef241e1b31004325c29034600a0d1100ae02c8fc8e411236c6c746e802002d098aa086a75701c0209038305400948369d1d874be553b2bceece2b8f64016695cc2cc2b1dcc0203874042509038021829153c20c1b86c3a5f3b03d523a532a8582b0409c442d81c2b61b010481c0112860a454f0b3018563b9806eab548414e2c150205022174208235d8749425297841844039043a80d808240e0c150021bf08953a312aa4922572b33a00166b30ae56499063dff0044a0c090dc88ed75bb1c8dc6f16c825a4c890bc36114436022e0481c18051882c54220053a3b551d9a457308724010103824160c150370a0ea44a0011297c00fe7804050a67f78a901838b60a591109e0cc12956144f888c3a122e1882c3a050354ea955910822a16358106b110ba1c5084d436120706ca48ceff83c20c220dd083b55440e47617b344457308a4237070481c8c4277c77e00df8418441bc40e4e46e3b05e41110906d50d970240e051891884220347710392a9562f3b088527913aa0561b35b58f46d6915cc211f06ddc36778836022a048300e2038305265324ee563017caa760fa8301865324ee563017caa760fa4305c0b0299e5f2a9d800fe21c29418301dcac5c310401a6d0da02c02091502c52649d81c676277fc1e1061106ed9531047024a03804122a03989dff005993e13b030883772298823812482c022e048a80e0518834c4069382a162a93cd018210e03b30b3c1e2f2148a0f450e890144320911ac07048610180104828441bb109c150b0bd662e590b43a38160915443209d80ec90c171c26a3a1e453e0b009e015041188867090506ea75429876f4149ccf2361210c823a03818ecc90c170d4e1f07424140a9106e16172c45a1d1c0ac48f55490c82283b01ceac90c170a46a70e82cf17b0d9ee30e8081015230b428161c0a8484381c1cbed0b009e61523048283753aa14c3b7c10834c9651d8ee069058043b2a058a46207181cc9659d8aa5f2b8f4c160115076aa3b324b80a22340ae610e301c1d0103bbc0b1805976405c8c958b0103805de4f02d2040180c97290e83805de058c03a40628c96ab7169648e3f2c0f82d10b03805de058c170b6169648e3f2c0f82cd0e8084a0e0e990fa7b4018c928f5038040e0e990630d22924a44b12a692ddff0784184421ba5d0da03a20d83c1b168941381bfc5a03f12a3c4a02070753496322389e472aa08accc2e0e414431a408555188081c1d322344a452494bb057243359cb85b154be5616a191476efbffc043f083382547a38040e0e954c88dec15c3cd245159a2527920aa4712903c02070c03a03200140c325a8b45e04607460b85cad85c321680ce0301038601e0ea0d38325cad56e2f168221ed57874040e0e8c080c15b2e5710c168b864470422d1ddf29783c20c224405821520a7cc73f2f9003e1e010386019200148e591fa38a4954a12c981d26a1464565ab305a767fe03a0c748dc41d200c168b7178b86405381460b85b0fc8e5916c01fe76486404190723c3a640f2f1426356a81c520e8083264249151a4bec13062c826831b4e97410d103c1b04cb00ec03890572294898ce2b3189a5111a8628e478643a022a91cc88dec079904f5e959985c0510c6902151c4260e2c643c482b91caa266313c4a70f00832300e8786631030c972b55b8bc5a0887ac201d200c172321899819e151f7fc0a18970040a1811062b00343c64b95aadc5e2d043c6640182e56cb8170c85aa30444058b1886404300f0c51c944ac34964c03968ca4d1990186325aadcb03e168fc2d90f030048e4a110610d25b680e092d19448430b1a6065472512a028692c8a4c03ae16c5a168fcb03e0b40665501074321e1811d70b45b9005e3e170c84808618abbe4f1a78087e10664621d0c970a4020523860472aae168b7200bc7c2e1909010c3218a89e34c07832021807480310f11cb23f47148664d618c96a581f0b42d40e8311c94011121a4b2281db409329a42cd19f0f89ed00b017e33699c0201ae062201ad8620016a85aa01d8061e01d2861deef7f9fd1e92437e1e30c33e1e20b07da0146b0581d4eaf5ce8df680580bfe472798685fb402c05ff2393ca342b87c4e2fb402c1602fc6a33d6a86bc3e2717da0160b017e3519e89509e1f138bed00b0580bf1a8cf40a8470f89c5f680582c05f8d0679450d387c4e2fb402c1602fc6833c82a0fc3e2717da0160b017e3419e3d506e1f138bed00b0580bf1a0cf1ca82f0f89c5f680582c05f8d0678d541387c4e2fb402c1602fc6833c62a07c3e2717da0160b017e3419e25502e1f138bed00b0580bf1a0cf0ca80f0f89c5f680582c05f8d06785540387c4e2fb402c1602fc6833c1a9ffc3e2717da0160b017e3419e014fee1f138bed00b0580bf1a0cefaa7ef0f89c5f680582c05f8d0677c53f387c4e2fb402c1602fc6833bda9f7c3e2717da0160b017e3419de94fae1f138bed00b0580bf1a0cef2a7c806e817c006e017b806de17b006dc17a806d617a006ca179806c8179006c4178806c0178006ba177806b4177706ae176f06ac176706aa175f06a8175706a6174f06a4174706a2173f06a01737069e172f069c1727069a171f069817170696170f06941707069216ff068e16f7068c16ef068a16e7068816df068616d7068416cf068216c7068016bf067e16b7067816a703dbf09b0d91c0f6fc26a363f03dbf09a0d8dc0f6fc266362f03dbf0990d89c0f6fc262361f03dbf0980d7dc0f6fc25c35ef03dbf0968d79c0f6fc25835df03dbf0958d75c0f6fc254358703dbf0948d5dc0f6fc24e356f03dbf0930d59c0f6fc24a352f03dbf0920d47c0f6fc246351703dbf0908d43c0f6fc240350703dbf08f8d3fc0f6fc23c34f703dbf08e8d3bc0f6fc23834e703dbf08d8d35c0f6fc23434c703dbf08c8d2dc0f6fc230348703dbf08b8d19c0f6fc22c345f03dbf08a8d15c0f6fc228344f03dbf0898d0dc0f6fc224342f03dbf0888d09c0f6fc220341f03dbf0878d05c0f6fc21c340f03dbf0868d01c0f6fc21633ff03dbf0850cfdc0f6fc21233ef03dbf0840cf9c0f6fc20e33dfc14613d7c14413cfc14213afc14013a7c13e139fc1381378010c10000106137001041367b8008111a7de7f09a3de003f08ce440198007b09940074098bdc690987dc680983dc67097fdc003288b9ed00b017c60216fda015faf8be42d7b8b812cfb8b612c7bcb212bfbcb012b7bcae12afbcac12a7bc0055114bde520947de510943de50093fde4f093bde0027089bed00b057c4d2133da01602f898425fb402bf5f12c84af7928248f7920247f791c246f78008c222fb4028d60af88a5227b402c05f11084100a34822200051a3b10ec003708df85c517885fc2e20b842ee170c5a216f0b8a2c10b385c4158857c2e18a842ae171452214f0b882810a385c313884fedf8004443117b7e001108c43c4e2fb402c1600d44071070785c3e2717dbf000a3582c05fafba9c81a0cfabc90003d54974976099d7121939580c6637078e138b4ba9c099a818451b8f2861218087c7bc3e27b402c05f8cc3e70ff0f89ed00b017e330b9c2e010a842a01098427edf8048412e083020ce002c20b00024209e1f138bed00b0580bf1a8d06608582387c4e2fb402c1602fc6a341981d607e1f138bed00b0580bf1a8d06606581b89c5f680582c01a814e05e1f17da0160afc6804381387c4f680580bf1980ce03e1f138bedf78051ac1602fc6bd41a0cfaa403275c32541e9d594cb309640c5824a3fa19e070787c4e2fb7ddeff80051ac1602fd7c35ea0d067d500194aa740c8f4ea4005034c84521913ae8803d2a7e61210d8e0a094974b2d010f95385c3e2717dbeef78051ac1602fc6bd41a0cfaa020c8f4ea301c06848cb6575cc259031dcb0323404172b75a8b45e08145b433e40e0707dbeef7fc3cfe800a3582c05f753aa000c8083c641cf5cc240f49248c4d260f6524e0650ea44340a201c3608f8f787c4e2fb4028d60b017ebe1af206833e4a539a6425f310e452201ee49e0707dbf000a3582c0
]
set_option maxRecDepth 2000000 in
private lemma chk_b4 : OMA.R55.checkInstanceExtra 4139306683584 9 9 65536 575 true clqWits_b4 degWits_b4 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 874900289964130669157363043003762391928653944060181387422767197204919762411351801261142775673900761088 extra_b4 chunks_b4 = true := by
  decide +kernel

private def clqWits_b5 : List Nat := [63,159,175,207,183,215,231,235,243,60,156,3849,197381,197385,15369,15377,15393,15425,15489,61457,245765,245777,196877,3633,3681,197217,7265,28713,28745,28809,28769,28833,28865,213065,213129,213089,213153,213185,229397,4400,4432,4496,8496,8528,8592,16688,16720,16784,33072,33104,33168,33120,33184,33216,4620,4628,4644,4676,4740,8716,8724,8740,8772,8836,8728,16908,16932,16964,17028,16920,33320,33352,33416,17428,17444,17476,17540,17432,33832,33864,33928,66580,66596,66628,66692,66704,132108,132116,132132,132164,132228,132120,132232,132240,18444,18452,18468,18500,18564,34856,34888,34952,67604,67620,67652,67716,67728,133132,133140,133156,133188,133252,133144,133264,69668,69700,69764,69672,69768,135188,135204,135236,135300,135192,135208,135240,135304,73764,73796,73860,73800,73864,139276,139284,139300,139332,139396,139288,139304,139336,139400,1052,1076,1108,1172,2076,2100,2132,2196,4124,4140,8220,8236]
private def degWits_b5 : List Nat := [6399377,6399633,6401169,6399761,6401297,6401553,6405137,485139,486163,486675,486931,490515,453397,454165,457237,457749,1936151,1938711,1939735,1936919,1939991,1940503,1805081,1805849,1808921,1809433,7736475,7738523,7739547,7735067,7736091,7738139,7736603,7738651,7739675,7736859,7738907,7739931,7740443,7209885,7210653,3696033,3696289,3696417,3697441,3699489,3697953,3700001,3701025,3698209,3700257,3701281,3701793,1077059,1584963,3157827,1079107,1587011,3159875,1599299,3172163,3680067,7350083,1080131,1588035,3160899,1600323,3173187,5270339,3681091,7351107,1602371,3175235,3683139,7353155,3695427,1600835,3173699,3681603,7351619,1602883,3175747,3683651,7353667,1603907,3176771,3684675,7354691,1601091,3173955,3681859,7351875,1603139,3176003,3683907,7353923,3177027,3684931,7354947,7326466,7330818,159429,190149,2156229,419525,113349,408261,6306501,2159301,242373,2208453,4305605,6337221,243909,440517,766149,2732229,6402245,932421,963141,975429,6698053,6404165,964677,3029061,5126213,6699077,5138501,5140549,3059781,5156933,6729797,5189701,7221317,3072069,5169221,1445319,1738183,1770951,3802567,5899719,5639367,1283271,1414343,1166663,1168711,1169735,1297479,1428551,7736391,1299527,1430599,7738439,1300551,1431623,7739463,629193,121545,2185929,4283081,416457,4348617,6314697,4299465,6363849,891081,4823241,121673,6314825,6331209,4594505,4315465,4806985,6445385,6576457,6838601,6461769,6854985,5118281,252489,383561,2218569,4315721,875081,4807241,6380105,6838857,6396489,6494793,514121,4446281,4577353,4642889,6871113,4937801,6510665,5068873,6641737,6903881,6969417,7100489,6527049,6658121,6920265,5183561,235339,4298571,923467,6821707,4773195,6837579,4429131,4560203,4822347,955723,4625739,6853963,988491,6624587,5117259,6690123,6952267,7083339,6837835,6395467,4838475,6902859,6968395,7099467,6657099,5182539,6755403,7017547,397261,363981,429517,462285,855501,4525517,921037,4591053,6557133,364237,4296397,6360781,4558029,4820173,6622413,6884557,921421,6819661,6393165,953677,986445,6622541,3018061,5115213,6688077,6950221,7081293,6393421,986701,6884941,5115469,6523981,6917197,7113805,3083341,5180493,6753357,7015501,7146573]
private def extra_b5 : List (Nat × Bool) := [(22,true),(18,false),(17,false),(19,false)]
private def chunks_b5 : List Nat := [
0x3ca0604c0400018a85e375dae9704c0f07cb2080a8e888793e9f014522a07760000f2818130100008031a82d185f0a81898bb140b972b70f0e8882025a08fe7a2915039e01807940c098080004150bc6ebb5d2e0981f0f1641015220e8f27d3e148a80a0eec0801e503026002f8182a9e04a7140400f281813020a85e3700200001e503027cbe680976ba5c07c3c08210ec8a8544224a6000e925381528834688b091709aa001f8000805081003ca0604c0404038404c2b1c98898095c8ec8a0e881003ca477a81e0ef6181c01e503397cd010985639e79d141000f281813e5f34044c079a8c669e8043a216e9401e01e503026025bae576350f0806e082f8104c2b2d9c0f0770c8703170800795cbe6808a014530f4c8700b748dfd0e8bc1e01e50302602170a098261587070b04807940c09a3bd4020a814089e130ac7238319a7d84a33138784f0485f00700f2818130110972ba261882a2716ad840441d07c1084419eca8520486f20500f281813e5f34040d05a702a62262dd723b228790a884494c007e170a03850530447a653805ba475e87441be0400f281813477a8820bf60ac1ca0101004010790d92c6200a4b057162c020f010040c40628a4ba5e260c8aa26158e46c711e9ae4040780420c821b1c80c414980c20202014823605c00442228104045cae96c1f10014a05430ed0e2020086c26158e40671358f0703d3993c2847700816c72093c4615610b080020001084b95d2d83e2002c8048d011d8786d1e8f9487010cc768a10111a6e08080fcc07f3803cf0200848c664b2052400815854818807980fe70079e3902008482c1823d0038247ac4a2220fb0d14038e40e384009856673013980f47f3bd601e780c72040801880c514868b42615808e5ec1e1b0a03d0a11b602027301e8f0873bd60600f3c803948200701a188fc4241f61a2a1ae603f9c01e78e44c2b1b1d1290e6090600f47f398cc9647ac03cf1490020031c9584c2b391b0cfec1e0e07a4723053a81f68c1808118c3ddeff8793ade5f379fd2847fbbdff0f275bcbe6f3fa108ef875ba7d4ea911ac1d86c765b52230fc0308d759add730761bf1a8d34a81a6b35bae60ec37e351a69108b088023acd6eb983b0df8cc695d40cf59add730761bf198d2b08456b35bae60ec37e331a535089d66b75cc1d86fc6634a62111acd6eb983b0df8cc6945421f59add730761bf198d2888436b35bae60ec37e331a501085184cc284184c8283184c0282184bc27f184b427d184b027c184ac27b184a827a184a4279184a02781849c277d5480276d547c275d5478274d5474273d5470272d546c271d546826fd546426ed546026dd545c26cd545826bd545426ad5450269d544c268d54482670380cdaa8884cbaa8804c9aa8784c7a9f6bec462d4fb5f4230ea7daf9118353ed7c08bfa9f6bdc45ed4fb5ec22eea7daf5116b53ed7a08b3a9f6bcc458d4fb5e422bea7daf1115be1d600260600f875800971953e0004b08a7f000254452f68c1806519448e02811804ff7001222277bc008d112872024fc0e81247b583b018300c8523fb582306018c846f7180245f717c244f7000bc220fbca611ffb583b0df8c1805030fbdac1d80c1804f28f7dac1183009c41e7bc9411dfbc9211d7b583b0dfa7c60c0241c73ed60ec060c02394709f22046e0020846df0eb27c7e317fc3ac3e10bbe1d61e885bf0eb00076315fc13e3a10abe03908a3e038089fe0001b084dabd70bc420d5eb45c20feaf582d107b57ad158833abd68a0418f68c04c20b6b35ac1d80cc3050a7b428109ea4181060001410500012104eb35bae60ec37e331a8d0109046b35bae60ec37e331a8d00e903eb35bae60ec37e331a8d00c9036b75cc1d86fc6a05301759add730761bf198d4680f639000c046813ddeff8758005642038d6807f339c0101948080f301357acd6eb983b0df8cc6830a351e91411689c5413883f55edf77bfe1e4eb797cde760ec37e9f183000052e67a79deb0080c90044011c1e63f603909cf8981fc09abd66b75cc1d86fc66341854abe2daf0a82627ae441fedf77bfe1dfeb783c3e2608c180001d80c08630778e404d5eb35bae60ec37e331a0c2a55faf5705a2a1384e204d66b75ded60ec363bf198d764344f8c18048d991c0e46980fdc0005834d6400ea7dbf0eb30761b1d927c080300f281814260002aec1f8e88820d9a7b000d4eb35bedf875983b0d88cf640300f2818142601366421c0f4723e0f6009a9d56b35baef6fbbdff0eff5bc1e1f130761bf198d4689f18300060100728181426055389e2411c7c390383cc660f18380816852283c7c11f81353aad66b75dedf77bfe1d6e9f5183b0df8cc6a344f8c18004018580200e5030284c0aa713c48238f8720707dbee56847a4c2e4e2554115d58589fc1fa9d5eb35baef6fbfe1d660ec37e331a8d13e3060010061600803940c0a1302a9c4f1208e3e1c81c3227078a83c4aab057c1fa9d66b75dedf830761bf198d4689f18300061600803940c0a055389e2411c7207561f15201f0cabd14b0103f53acd6fb7e1d660ec36233d900c03ca060509804d99087a381f0e43d8026a755acd6ebbdbeef7fc3c9d6f2f9bcec1d86fc66351a27c60c00b00401caf403029ea0a88d3c482381c1e63f603808c38122437e04d5eb35baef6fbd83b0df8cc680400f28281915562ba4a983f53aad66b75dedf77bfe1e4eb797cde760ec37e331a8d13e306000c2c010072bd0c306053d44c0a88d3c481f0e48f6fb45c80e934783c0863f640a147b16f81353abd66b75dedf77bfe1d660ec37e331a8d060c00180401ca0605098150c88d3c3e1c91edf68b924d1e0f13d6c95570af81353acd6ebbdbeef7fc3acc1d86fc6635e00d3829f183002c010072818140abc07e3a22011d0034f2708e4803e5b25951bf0d2094e487f8dc85318d4a2bf01ab8f8ab10dfdac118301464e50983fa9d500795cbe6f3c2c70b6a755acd6ebbdbeef7fc3c9d6f2f9bcec1d86fc66351a27c60c00080394c2f430de00c0a3a3d43f1d1102a0311a789047cb64b2a07482500863f603a050a449ec1e35f026a757acd6ebbdbeef7fc3acc1d86fc66351a27c60c00080394f006051d03f1d1102a03118649196c96552094020aab15d25067c09acd6ebbdec1d86fc6634a792aa2b0cea757acd6ebbdbeff830761bf198d01e9e4e09eb7575726872aa1b00794147412b804d4eb35dedf875983b0df8d3940c0a0e07a420fc007a9f6fbbdff0eb30761b1d9000520320005984365041d2eb2280b669e1b8f0086607947c01d5eb35bae1804c082d988be5c2e5ab009abd6eb860135a0bd662e9a2409acd6ebbdbeff875983b0df8cc6a30600f87247ba94ee13016a759add77b7e1d660ec37e331a8d13e306000c004014b31944308005d44c0a9549002232787c3923dd017e01f6b0761b1d90c180010c811001a2a11c164bdaa66201d5eb35baef7b0761bf198d4624029ddeed69158a01f22a6b35baef6fbbdff0eb30761bf198d4689f18300584c0a914642920120a6ca083f004464f0f87247ba827c09a9f68005203023bc86e70832d403d4fb408001480c862c65841cca01fbbdff0eb220b46f091e9043f87593e3a220fc866166a759add77b583b0d8efc6635d90d13e30600180800083b82a232400c8fb34f6c07acd6ebbdbf0eb30761bf198d060c005a70843d1c52cc765a08fddeff8758603c1b84c925f07a82ba9f6fc3ac9f18300002902091961011b94743f2a4409a9d5eb35baef6fbbdff0f275fade5ec79bcec1d86c77e331aec8689f183000c23007a45210297adda042400c8fb34f0f06e130afb059d9ed15ccc92974c45c2f5a8d7c080fed84afabd66b75cc1d86fc6634a957c5ab166af59add77b583b0df8cc68306015c5b5fa418e015d66b75dedf730761bf198d78034e0a7c60c03f02c0c00e195c08150199789c6e3aa124a700f81357acd6ebbdbeef7fc3acc1d86c77e33d90d060c03f02c08573213c2a63490b11c4bdaa72903c1b8b4260bf0aeaf59add77bbe1d660ec37e331a0c14c660a8b6be381ed96815d66b75dedf875983b0df8cc68306015cc7411c0f68722beb35baef830761bf198d2a438aaacafabd66b75dedf7fc3acc1d86fc66341830140510a8b0c74216d20703da5e459abd66b75dedf875983b0d8efc67b21a0c1807e2ba8d424e026d53948a08f06e2d09f409acd6ebbdbef60ec363bf19ec86830601f81657476db6b52a098ec57d5eb35baef6fc183b0df8cc6830600b0c742a50b6923813d1c262ab95f57acd6ebbe0c1d86fc663418592c438a95604e2d1504e62cf77bfe1d63b9b10a0f2ba053edf80c18000008644624409d04b97160a5c23d66b75ded60ec37e351a0c1819f32e4da2cd5eb8520f161053add77b7e1d660ec363bf1aec93e30600000219119200647406cd3c3c1b83f423d66b75ded60ec363bf198d765c01a7053e30601f816060000786102906447b52581007c432f194fc704f88fdac1d80c18064022989ea0dc6e564bf70c0be6636054a1951ed8204f78c0ae5124854a01f680401ca0a1001a9f6fbbdff0eb27c0200080108019723887e3a66968de12a003ddeff8758f06d43160208087bbdff0eb00008400c8919a7836a18b0107067ddeff8758f26e43844b28207bbdff0eb1bcf4882d049024d4eb35baef6fbbdff0eb30761bf198d460c00200432e0228e47c47201bae17529f033acd6fbd83b0d88cf65b3000136852121759ac72594c3330cfbbdff0eb1fce4520819d052f77bfe1d63c9b90e5908a0bbacd6ebbdbeef7fc3acc1d86fc663518300fc0b1f0e4806e325c2ea53c11759add77bd83b0df8cc6a112c94f00c206a7dbf0eb27c60c000b6db23f1d151bcd026a7da01e5011c6500ea755acd6ebbdbeef7fc3c9d6f2f9bcec1d86c77e331aec8689f18300000400b61b5e9127acc20bf6038900323ecd3db43b174fe6831182b5b8dcd8377bcde90033be4141e1a451ff80759add77bd83b0df8cc685dac9489560697757acd6ebbddf0eb30761bf198d0607f31182c153138a8274346af59add730761bf198d0615fa957ab827150b4271316a755abd66b75dedf77bfe1dfeb783c3e260ec363bf198d764344f8c1807900011b0da30f30480bf183b9c480191f669e3122cfb0c831148013580a0fe0514aa84f53a918077e40d57b7ddeff877fade0f0f8983b0dfa7c60c0e7837c6488750c5acd6ebbdec1d86fc663412184ba620859494f30eb35baef6fb983b0d8efc6635d970069c14f8c180673018c474ad9ed787b6e26e38db9e3990ca0703f98be1d63f8f446430eb35baef6fbd83b0df8cc68306008c9548af98e023d66b75deef830761bf198d0e438af182c2e2eeaf59add77b983b0df8cc6830ad182af4faf09c5a2a09cc47abd66b75deef7b0761b1df8cf643418000464c19154b2012eecd784a30186af4fac09c541301f807e1d63c21820430eaf59add77b7ddeff875983b0d8efc67b21a27c60c00008c084c2a8c890592eecd3c69178048ab9251805b4da7a1827e01f875ba7d4ea838a0ed66b75dedf875983b0df8cc6a306011c7c39ba40bbacd6ebbdbeef7fc3bfd6f0787c4c1d86c77e331aec860c02eecf6876f18caf464b57465acd6ebbdbf0eb30761bf198d460c01f0e4ab6f23c4bbacd6ebbdbeff875983b0df8cc6a30601f8163e1c954b374325fec55d66b75dedf77bfe1dfeb783c3e260ec363bf198d7643060046de6405f8c8e76d9ed3a55d4eaf59add77b7ddef60ec37e331a8d13e30602000004119208e0723269c2240d0c4d25929da6ef76140ac262f00915724a300b69e1ff11eb35baef730761bf198d4636eb89a1831d66b75deef875983b0df8cc6a793721ee4e18ea759adf6fbd83b0d88cf647e05a640004dab87981a127381a3125964a6552912847d11eaf59add77c183b0df8cc683012174aa7211d504e2d098aac752aeb35baef6fb983b0df8cc68306019cc063a53cbbed60ec37e30606d8ec325228ca0ca2d804baf25fbbe1d63c9b90e1130cbddeff875848cd3c9b8b28708a863eef7fc0f06d2c154c24d5eb35baef6fbbdff060ec37e331a8c180803092c3447350c8f2311404c5673b9f035abd66b75df060ec363bf198d764303f2676a1a3c9cef2281704c577ec06b53edf87593e241d0fc8843e5011bec027b460c0679975e521ea7dbf01830000046eb7102743d09448d127b460c038994865128904a1126af59add77bbe0c1d86fc6634180957a602a9c8f154b189c5413b09759aef7b0761bf1a148b04a122849acd77b983b0df8d04a553699cc024609759add77c3acc1d86fc663408218ff62695757acd6ebbddf060ec37e331a1c8f024300b6a9012ea755abd66b75dedf77bfe1d660ec363bf198d764344f8c1800002097960ce68e87e442608177b33f2789192caafc94605f0b48b4da7d029999cc13540a327d38ab034573c2c3df026a8f875820cabed181744c5521375baef875983b0df8d4723e102841eef7fc3ac6125a0c723e08a499edf875983b0dfa7c60c026120ca251d0fc88cf8097e1d64f930743f226bce4cd66b75dedf77bfe0c1d86fc6635e00d3829f183010025e191c0e46269a4c44ce27178e32b71e40be4c60ec363b2d9a6ca80d5eb35baef77bfe0c1d86fc66345faf8946016d329e7899a7ddeff875983b0d8eff65c0e0a7cfc9926f0f6a252cf10985a5fb3494603c21821c12fbbdff0eb6d9484c2d2fcc02537334f086083c4beef792cc28326ed84aa42d249babd66b75dedf830761b1df8cc6bb2183036a99238c86279140b8262bb6e49bacd6ebbe1d660ec37e331a8450f6c60cb59add77c183b0df8cc6b663cd9d631f77c3adb60d1e59a6d3c21820a12eb35ac1d80cf6db7dceeb781a506b9404081357acd6ebbdbeef7fc3acc1d86fc66351a0c180817e9e8e804cb90f2625148b096614184cd42e23e6b6db7dcee8627939de433e04566f0231d66b75dedf77bfe1dceeb0761bf1a8d13e3060120cbdecd204f47438e884a50259dba04d4fb7e1d64f8c180d700351acd21f8e8a8e006a759aef6b0761bf1a35cd200670c49a021934c091006b35baef6fbbdff0eff5bc1e1f130761b1df8cc6bb218303667e4f20f6880022336c76f198c306e325a817e04d5eb35baef7b0761bf198d460592594ef17d1584c517c9a3359adf77bd83b0d88cf644b30ecf69b6db86373041eaf59ae60ec37e3417915722d022c08c1d86c765b33f27900be5d915480d66b7dbeef7fc3bfd6f0787c4c1d86c467b2183009661d9ed36c760c78cc7a406a7dbf0eb27c60c01f8e8d2d7d795088d6713753abd66b75dedf7fc183b0d8efc6bb21a0c180696bb3800d5e6739a2813d1d32e43c9894522c2584c5c6a1891f669b0af8c757ac186681a13db1d9465b26ae85b2668c759add77b7e1d660ec37e331a8c1802518a1d017cbb11c1664c0d84ba9d66b75dedf7fc183b0df8cc6bc01a7053e3060120cace6b9fb8632349e874d56a668e871d1140ec592594f8c25e3e042fe69db288276d66b75def60ec37e351a0c098d0cee6da71d4eb35baef6fbbdff0eb30761bf198d468066934da2d71f0e4624b30847232d66b75def60ec37e331a8c6fe112cb063acd6ebbdbee60ec37e331a8c1806e345d2fa642382e431d4eaf59add77b7e0c1d86fc6a344f8c180ce6b8006448230c4d27a1d351aa9b3a11c8797c98a45813350957e2d4184fc01abd66b75deef7fc3b9dd60ec37e331a92cc22eef59ace79a1ab53abd66b75dedf77bfe1d660ec37e351a27c60c0188019cd7349e874d46ae6b9874e765c1a3221e4c522c099a85b211709552ac3e334dc594384453e32d6ebbe0c1d86fc6a7939895225d4eaf59add77b7ddeff875983b0df8cc6a344f8c180bd5f82c96611718f6ca65217c62d72d1a474d53a64f2e2c9fcf914af43a02f21ff356b35baef77bd83b0df8d4686226651843d66b75dedf77bd83b0df8cc6bc0e0a7c60c024194fc0be198d5061371a0c825b893389e196a755abd66b75dedf875ba7d460ec37e331a8d060c003349a6d16b80399ce350c4022c1966c521321919fc715f8b5067939c02d77b3241e0dcfeabfe748a9c8c7c63acd6fbbdec1d86c467b22598767b4db6dc31b981c753aad5eb35baef6fc3add3ea30761bf198d4683060019a4d368801afcc18f380232218a5fc463b4010679399a93a2ebddacc90683f55ffcf9d4e5142bf356b35bae60ec37e351a0c2472592230d471c53cd5abd66b75cc1d86fc6a341861f078617c94bb228233da30602a559007f9907abd66b75df0eb0c10687402745613178b85abf81db57acd77c3ac303f034523e1caa5587c219d9062ccd84d7e2da90f57ac590a962441eab59add77b583b0df8cc68306002cc73d3acf09d0591db55abd66b75dedf77bfe1dfeb783a7e1ea78983b0df8cc6a341830063cce71d858837f11864733ca745013170bef76b5f9905be38341faaffe7cea728a16f8cb57acf68c180ab572b44f007fa865acd6ebbdbeef7fc3b9dd60ec37e331aa7c60c024197bc7e058e48663541b8d064bb7463abd66b75cc1d86fc66351a0c06208193461abd66b75df0eb30761bf1a8d399ce3b19506fe2327b0432c4e13102f46404f2734e8a0263c91494ba09f3b2b957007f8e03acd6ebbddeff877fade0f0f8983b0df8cc69e32718e6d3806ab59add730761bf198d1fe63839d6107c9dbdffaad66b75cc1d86fc66349b9d6707c84b5ffacd6ebbddeff8773addd60ec37e331a8f87243ef11edf742cd5fdabd66b7e08c1c9ccf29d1404c542b593519acd6ebbddef60ec37e331ade09661bcb53babd62b95a27223355abd66b75df060ec37e331a1f8160d1c98d5cad559f04f3d9e1d49d05ca0d83b0dfa7c900b3298cbacd6ebbe1d660ec37e331af0069c14f84b0a483f02f863e1c90cc6a83271edfc6e1db53abd66bbdbf060ec37e344fb39ae00183026ad10134c91cc3f738720d3b2b95a27e80183b0d8ecb669d29fb55abd66b75dedf830761b1df8d764344fb00900b32a0cec7e7f3fc9e5c526db1629548e769b302f9db59add730761bf1a8d13e4805997218e281d9e76f6b0761bf4fb00900b32a0e008c5a0f55eef7fc3bfd6f0787c5e305a817aae783440dd66b75ded60ec37e351a303199b41e45a83d56b35baef6b0761bf1a8d13ec024400ec5041835198ccde3ea83d57c3add3ea756026806a9ff003b0cedaad66b75cc1d86fc6a344f9231b8c28401fe76863357ae148b05e132e6f53abd66b75dedf7fc183b0df8d4689f00339ae30601a4747a6a354e997cdcd4999d148b05e1302fcd757acd6ebbdbef60ec37e351a27f3fa2180a458c0098b57e4b9a920a19a516db735d56af59edf77bfe1dfeb783c3e260ec37e9f310c074c0cbcd4906505f8f39bd5eb35baef6fbbdec1d86c77e331aec86807c98c0522c6004c5abf259866b9a23ed367e9ab0761b1d926767b5366b59add730761bf198d36db7dccd5735d56b35baef730761bf1a8d13ed03168f384832940172cbeaf59add77b7dec1d86c77e35d970069c14fe5f50442667464c02426767c3daf136ca4f34353edf87593ed06a3587e5449a759add77bd83b0df8d4686909168a9a6695355acd6ebbddeff877fade0f0f8983b0df8d4689f379a734483282fc7834ea7dbca6b8dafa9d57b7ddeff877fade0f0f8983b0dfa7d02d51f9135ecf2419417e3c34359add77bd83b0df8d46812d29696cfd66b75deef7fc3acc1d86fc6a346798898124468503240eab59add77bbdff0eff5bc1e1f130761bf1a8d13f9e40a233648d399417e3d33f53acd6ebbdbeef7fc3b9d6eeb0761bf198d4689f03343bcce1d0ff3c4467e99dacd6ebbdec1d86fc6a34cf694245a667b55abd66b75dedf730761bf1a8d13e6f34e73479e1930090652802ef9ed66b75dee60ec37e351a678dfa05e7b59add77b983b0df8d46996cc9bd7af60ec37fc0e0a7f8464fb0761b1d96cd3e54ffb75ec113075baee08b83acd6ec85b2
]
set_option maxRecDepth 2000000 in
private lemma chk_b5 : OMA.R55.checkInstanceExtra 4139306683584 9 9 65536 382 true clqWits_b5 degWits_b5 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 21040577265691690075203767812176990311362441723793245199566457509569309989029331107359990239594128313503635931944255570970502494158848 extra_b5 chunks_b5 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H3_R1_H1_R1.H3 := by
  intro H _ hK5 hI4 hDeg hN0 hW0 hW h0 h14
  refine OMA.R55.with_canonical_lexmax 4139306683584 true symOrder_g15 H hK5 hI4 hDeg hN0 hW0 hW (fun _ => ⟨h0, h14⟩) ?_
  intro H' _ hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex'
  by_cases h22t : OMA.R55.aOf H' 22 = true
  · by_cases h18t : OMA.R55.aOf H' 18 = true
    · exact OMA.R55.refute_canonical 4139306683584 8 8 65536 115 true clqWits_b1 degWits_b1 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 43322963970688216001351852053726415386322638307934892402979069846812600807010444803791930196577696344207309655877248496422617088 extra_b1 chunks_b1 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b1 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; { exact ⟨by decide, h22t⟩ }; { exact ⟨by decide, h18t⟩ })
    · have h18f : OMA.R55.aOf H' 18 = false := Bool.eq_false_iff.mpr h18t
      by_cases h17t : OMA.R55.aOf H' 17 = true
      · by_cases h27t : OMA.R55.aOf H' 27 = true
        · exact OMA.R55.refute_canonical 4139306683584 9 9 65536 246 true clqWits_b2 degWits_b2 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 600671465656697347144737851672607235719603280658556164673031958175270458884096 extra_b2 chunks_b2 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b2 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b2, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; { exact ⟨by decide, h22t⟩ }; { exact ⟨by decide, h18f⟩ }; { exact ⟨by decide, h17t⟩ }; { exact ⟨by decide, h27t⟩ })
        · have h27f : OMA.R55.aOf H' 27 = false := Bool.eq_false_iff.mpr h27t
          exact OMA.R55.refute_canonical 4139306683584 9 9 65536 215 true clqWits_b3 degWits_b3 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 600671462960702680429673872205777453131258264919819199725932685617127051231232 extra_b3 chunks_b3 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b3 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; { exact ⟨by decide, h22t⟩ }; { exact ⟨by decide, h18f⟩ }; { exact ⟨by decide, h17t⟩ }; { exact ⟨by decide, h27f⟩ })
      · have h17f : OMA.R55.aOf H' 17 = false := Bool.eq_false_iff.mpr h17t
        by_cases h19t : OMA.R55.aOf H' 19 = true
        · exact OMA.R55.refute_canonical 4139306683584 9 9 65536 575 true clqWits_b4 degWits_b4 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 874900289964130669157363043003762391928653944060181387422767197204919762411351801261142775673900761088 extra_b4 chunks_b4 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b4 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b4, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; { exact ⟨by decide, h22t⟩ }; { exact ⟨by decide, h18f⟩ }; { exact ⟨by decide, h17f⟩ }; { exact ⟨by decide, h19t⟩ })
        · have h19f : OMA.R55.aOf H' 19 = false := Bool.eq_false_iff.mpr h19t
          exact OMA.R55.refute_canonical 4139306683584 9 9 65536 382 true clqWits_b5 degWits_b5 63 symOrder_g15 autsA_g15 autsW_g15 specs_g15 21040577265691690075203767812176990311362441723793245199566457509569309989029331107359990239594128313503635931944255570970502494158848 extra_b5 chunks_b5 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b5 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b5, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl; { exact ⟨by decide, h22t⟩ }; { exact ⟨by decide, h18f⟩ }; { exact ⟨by decide, h17f⟩ }; { exact ⟨by decide, h19f⟩ })
  · have h22f : OMA.R55.aOf H' 22 = false := Bool.eq_false_iff.mpr h22t
    exact OMA.R55.refute_canonical 4139306683584 9 9 65536 240 true clqWits_b0 degWits_b0 127 symOrder_g15 autsA_g15 autsW_g15 specs_g15 43322963970637732180912721627235682926286890604614480768963510712359154485598638892089198633472651085008255192871533195593965525 extra_b0 chunks_b0 ord_ok_g15 autA_ok_g15 autW_ok_g15 spec_ok_g15 chk_b0 H' hK5' hI4' hDeg' hN0' hW0' hW' hH3' hLex' (fun p hp => by simp only [extra_b0, List.mem_singleton] at hp; rcases hp with rfl; exact ⟨by decide, h22f⟩)
