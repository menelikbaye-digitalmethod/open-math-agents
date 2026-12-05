import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Resolution verifier adapted from the accepted proof of
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.
namespace OMA.RamseyCubeBlocks
def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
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
def replay (bits mask perChunkM1 : Nat) (tree : BTree (Nat × Nat))
    (stream : BitStream) (steps chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some tree
  | n + 1 => do
      let (dest + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (first + 1, stream) ← stream.next bits mask perChunkM1 | none
      let (clause, stream) ← runChain bits mask perChunkM1 tree stream (tree.get first) chainFuel
      replay bits mask perChunkM1 (tree.set dest clause) stream n chainFuel

theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps tree stream fuel result, tree.All (validCl a) →
      replay bits mask perChunkM1 tree stream steps fuel = some result → result.All (validCl a)
  | 0, _, _, _, _, hin, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hin
  | n + 1, tree, stream, fuel, result, hin, h => by
      cases hd : stream.next bits mask perChunkM1 with
      | none => simp [replay, hd] at h
      | some d =>
        rcases d with ⟨dest, stream₁⟩
        cases dest with
        | zero => simp [replay, hd] at h
        | succ dest =>
          cases hf : stream₁.next bits mask perChunkM1 with
          | none => simp [replay, hd, hf] at h
          | some f =>
            rcases f with ⟨first, stream₂⟩
            cases first with
            | zero => simp [replay, hd, hf] at h
            | succ first =>
              cases hc : runChain bits mask perChunkM1 tree stream₂ (tree.get first) fuel with
              | none => simp [replay, hd, hf, hc] at h
              | some x =>
                rcases x with ⟨clause, stream₃⟩
                have hcl := runChain_sound hin fuel stream₂ (tree.get first) clause stream₃
                  (tree.get_all hin first) hc
                exact replay_sound n _ _ fuel result (tree.set_all hin dest clause hcl)
                  (by simpa [replay, hd, hf, hc] using h)

def blockCheck (depth bits mask perChunkM1 steps fuel baseMask importMask : Nat)
    (F units known : List (Nat × Nat)) (exports : List (Nat × (Nat × Nat))) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => false
  | some tree =>
    match replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => false
    | some result => exports.all fun e => decide (result.get e.1 = e.2)

theorem block_sound {a : Nat → Bool} {depth bits mask perChunkM1 steps fuel baseMask importMask : Nat}
    {F units known : List (Nat × Nat)} {exports : List (Nat × (Nat × Nat))} {chunks : List Nat}
    (hF : ∀ cl ∈ F, validCl a cl) (hU : ∀ cl ∈ units, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl)
    (h : blockCheck depth bits mask perChunkM1 steps fuel baseMask importMask F units known exports chunks = true) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  have hstart : ∀ cl ∈ filterMask baseMask F ++ (units ++ filterMask importMask known), validCl a cl := by
    intro cl hc
    simp only [List.mem_append] at hc
    rcases hc with hf | hu | hk
    · exact hF cl (mem_filterMask hf)
    · exact hU cl hu
    · exact hK cl (mem_filterMask hk)
  cases hl : loadTree depth (filterMask baseMask F ++ (units ++ filterMask importMask known)) with
  | none => simp only [blockCheck, hl, Bool.false_eq_true] at h
  | some tree =>
    cases hr : replay bits mask perChunkM1 tree (.mk 0 0 chunks) steps fuel with
    | none => simp only [blockCheck, hl, hr, Bool.false_eq_true] at h
    | some result =>
      have hall := replay_sound steps tree (.mk 0 0 chunks) fuel result (loadTree_all hstart hl) hr
      have hout : exports.all (fun e => decide (result.get e.1 = e.2)) = true := by
        simpa only [blockCheck, hl, hr] using h
      intro cl hc
      obtain ⟨⟨slot, pair⟩, hmem, rfl⟩ := List.mem_map.mp hc
      have heq : result.get slot = pair := of_decide_eq_true (List.all_eq_true.mp hout _ hmem)
      rw [← heq]
      exact result.get_all hall slot

theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)

private def stream0_0 : List Nat := [
  0xbf400b9152570447d8e4bee43bf000b8ee511c4f13812051a24cc32bec00b8ee5be44910957be800b91fc7e091be400b8ee45993d10846070176b22b0000c036e6b5c324d545040c3002e515044bd6f4050bd000bd2da2b2d80030cb78acb7002e4b941304af5920443d9ec59d4f1540c59af8002e511c4eba2e9392f70022a8acbf8a800b905312959570410095bbd800b9248948f6bd4000481669af4002e4b94471384d56d5c00af3002f1bc800b95e579056bc400b95ed7ac55bc0004e2ea3daef002e4b944911dfc8b800b8eee0453e4f0f5300002e0c08b8b8002e34d12703aee000711c2ccbb400b944b131ecbb000b944713c4e68aeb002e4b964392047ba800b8ee4562400081290ee900057192acb7000b6edcb6c00b944f139f4ba000b94561504c7eae70007b1dc76636e6002e35d1715cc6e8ec008ea3b30a3a,
  0x2e3b92fd05812052d069e46be003a1a80bfc771c4784f9336940d0401e0802b9d12e0241c9d700002e305c314b927076ff002e3b92d594af8b427c3cafcbdab021c687697a5b861bf400b8d607dcd6bf0001c86e16e0a824711d0896459200ef80006e1c85b81e07002e3b96f8910f6bf0293d6ef0c14900d4a0424049c4905da71045479eef002efbd4111104379da6106ef002e3b92456944110803592460301459ef5112fc001355141069400b8ee4b96f1bc2f6580042f6f87b167910553d966032fc05814bd041695e73d4bd002ef53c10bf000b8ee4b944713c4ebeafc00958131f6392fb90aee68c0e090264b1350a6fa002e3b92ec7b151560440095cbe800b92e5bf491325fc7f45624400b92e555afa12c4c59dfd7f892244aa39c4311af692252b55664082bbf80ca607222ae685c91000872048b88efe002f1,
  0x17e956d08e3aa12c3800030d252029b5057845b53ab0e002e3b91b0c0ed35254a0382e0a40c34935c1011aab056d5bf160579ae7e1f30ac030d002e4b96d16a707c18f209825c21aa03c37151294b00b0c547b9b0b1e878a170c001b6aaab015c5c16e85c2a9ea88ddc2c00b951f1c470486ccc2800b269eb28c4c2400511430303151b080002004543c1c00c0d494b00ec18000c4204d703002e53daf5156d3c0de610651038290b8f74d5a50440c34b04b62aa02305881b51845776ef81c30247ec52dc08002e31785c9fb05002e3b92e524ca73d455949b092d35514231041e030d2c0704b6303aa808be05d9fb03000852187863304002e5aa9ebc085584a1123070179dac0c00b8c5815f009f85cc0800b94db47e2a8a701002a1a7aca31300002e3bba440453e50029bf400b8ee4b96ef794561504459afdc0012912ef,
  0x9ab2c430f21c7a226a67761dc14856498d1f4bd002e3b60d0aca859faef1c298ac800c32b2a99d61d4796357c3486a1b62587ca7ac800b93051750115eb23a8758418d34ab2002e3c2ea6758771d60a190715b9851b70c0005717705404183aa103489b9c60c16b0b002e3a167ec28701c60ac145ba8a9e376ef002e3b91b0b4e51c0c2e0a40e5280c02cd2c12efb627e340702f6882f400406a61d4796feef00057c15b540400b8e7e1c30a1c5946020a1b85916aa2b1ec9310bd002e3b94bdbbc02012fd5801304af610c467ad61c300879454c342b0b0263cb0e03c114052902d31c2f102247a21e1d815b816808002e3a167e1c4782161dc4000c2eaaac0731c0726d28515f0b002e4c3b0f51829b507a21ea67770515e715d4851f58dc3800b900c02f04a14891e8879d58c7748ec3c00b92aac170e535469c4310c058,
  0xb92e56c303b4f064bf043dc2e0f6aac15016d67ec087047ec52dcbd002b217487aa8ae0000c02cd2c3d3baa811c15488442915ed402000b8ee5020ae2909179456150445840704c15041a74cd2705c07000bd00c0201ef6c42fc4c14f3c818039a601c0005814049a6c4000b8c070481405a44b41a7bfd334f945078200342b4fd2e024194086e1ca6c01c00b92861c0719d502002e494930b55020600e01c5d1f887a99d61e70c634070000722c817030e81c7216cff82a942188d64807002e39f1da1e0685f16e1870e002e3b60cd01f0d586a675ae6828832370c64807002e317c5b866d03cb0d002e35a451c34bd04814918bd002e42f6d52f400ac85d1f887a99d61e70c6357c3486a1b61f894a7c34001de0a20c665d57602f0c002e3a167e1c07116e0aac800b9004bf4bd6a6d1c182540ab2c407a2f400b90bd0b025,
  0xc4c00b92b7af4881c57576c83c4c00b8c0c02cd2c4adcc4cd05e6d85c8733e8706d24ab4c1992800b8ee4adebd220718427c5b9db258931d46d87f13002e3b92d49fa851c6daaf43a342d8c4800b8c1004c154cd2769c17c440053c2c0acf2c080017487b72098eee6be000b8e7e1b872652c50005d21eaa3dc00b8ee47a808bd960c400d012d594a4857167be02b0b0480327c5a6e60267421f0e02000b8e729d0731ee7c3c800b8ee40200300967024bd048149124769c1e0b2ff4d408002e494a48b542cb6087c385baa2ac218bd002e32b8080481491808002e4b5404bf413020bdb5251b7026a58882257520c6f76c08002e40392e091aaa582e2f48221889644bd002aac15016d28518cbd002e40300b348bdb5251b702509939531aaa5b0f080082229524c838817620008002e4038bd094264a5aa04429520bd002e3,
  0x2d80a206a2ba950b83ac1a75094bd002d8bbcae0002e0eb07c193b0949b002e47aeaa2bb052f4576d00f038d252d469c5750c45aa547d2388384a1624c9b88093002e43480b844933ae20a54801f57634800b8ee49fa85b50701c70a039b4161932f52e63a71186950c7030dd47bbcbd002e40300b34b00c258242c6aa54bd002e3b92e5795ec15561c44bdc4012052f610e4691008008fa59e4702408002e4354030094f4c248b55670b018038099288722e92bd8432f4bd002e3b6302bd80d5824a002e3b924a562d559c0c4c00eb524617487b72f8ab0a5221755e08375848bda50580d57e6003c4d5002e30115858efd12843021ea92ab6ac88792800b92b62247a77ab6002e3b927ea14711e1dead80092ab2b705dab1d6aa08820f0c5ce4a002e3b90a592b13adad49f87103a964b82492800b7313342d85e0fa1e6d1,
  0xac8009fc932b887219e19fc00b8e0a17c5b1770e9fc099ce750367f002e31cae69f0d5001d676c5b2b800234831997524c00b8ee45a45121493b54120524621400ac85d21dd6aa10bbbe0a8ec88c309300004bf41224c8521eb221400b8ee42b8891ea7c774851c08e2017c6286a21400bbe0a5cf051a47d6d1705f00f02c859c485002e4a150b21b041e0858280c629ddc147d638ae000932bab2175d6aa10bbbe0a20c885cf0c24c00b90ae3540f0394b94424095ec51817a55a90b2d8342b742eefa62f882883221752b800b8f059c45a5bb0aa7aa2376f8000571920abbc00b900c02d48510170b295b60d0add0b3ea75199ec002e31c0779f10b002755d8833e8003570515db435400b8cbdaa20a1dc709f0d500064221b42f400b8ee4b52859f80e1c07182b056d05864cbd4b98e9c47da543dc0c372ba982b800b900c,
  0x9fa851b86264de8002e46c14ac0ca7000240994a28400b8ee50180c02d60562c50f8491287e17487759905f46d01800b8ee4b96d501002326bd1906618d96a16d46457e39815038821bd879f85a12eba020497d95d3900bbb9a34b82421400b91dd75ae614c0c5a008002e3b92e5bb15401c081045455de779449284c058413048857a0a77a8435800459e48030f54c1a503c196b007002e381e7d1fc7e1f2247a000b8e45910f530000b8ee4b5404009603004304dea7a085098256a82c3d64e03093519dd7880fb98631e1b621400b91b092cfd7a000b900702296104266c24b3f485002e3b92e502056111eac456121403009e857310058120504ab41a7912ff695464cc2b0b00d081474bc09071023567f02000b8ee453d30b56485702b0640f038d59fef612160ac9a66b5e835aa8828f121afc7e609295e80005f17692,
  0x6306a19e95a789b9fc9b002d8a88dd9fc00b92e52167f154497d8e490c0400aef90ac039864ae885002e4b960a12e7f59804bbec01921daea7f002e32287f1c985bbc00b8ee4bbd56010029fc64876ba2287261e7f0027fb000cbe27f002e4bbd679200c0046419863876ba7848abe04332eb9bbc00320e6b521d002e3b008a1fc72be2e6004cb875cf5ea21164f599e6304c010000400aef032f8b0064aead439aef002e322872b9983be0009fd681906618c43119e1bbc00b008a1fd909fc00b8ee4c45545860a59e48030d553d30060190ac2c03aa102558b527f1f85d1904373e971e4626360a001479281721e94c38931845b73c781a17ca8400b8ee4b94a759ed4919690987e1748719048a65d673e4a1947963a4e47ea5a90e29fc00a86a237e4e002e30100256163128437a07e17487191d673c061947963a0a002e3,
  0x8954c3ef1300318b5f171f85d21f169d1300640f9d61602569144ae1946b93b18002e303003561691231675b16002c5874034c01903a7502547928172048bbfa949b0fb18621c6000b951f486ccc5c005f6751a8269b1a80d716002e3b915cbbd6012b1400d300380f0654d51a160c715174877586a1ac6565714002941a86b19595c5400bf5e80182617487859d61a8651ad95c5000b8c020100656163bf5e8be0a72844a1f887094ae858651ad8ec4c00b8ee4b54020115858efd1289b19063a149b002e426d0b78a85238612305763b0926c00c4e1d26eba26c0015c60c24a72842585b0c6358e18b13002e419c6b7770c001b9858e485800031905f46d1b1d6c2400b8e859fad4c28620399326d2e284a7c006a859b83909b002e4776951e031759db5185c0de9e9ff00002e46427318411a55360c6a2002e40300bc1182,
  0x7f8f5c7800b8d5410714644c800d9235474892d09f0e519e1a84c9a84c00b8ee4b96d500804659915f86f2098716b1912f1ac784954df602ce468eee28413c6800b92e51071a125f6568e4031a3bb8282871e002e4a55d3758535a165030487d8e468eee0f0a1c6800b8d5458043119d3c6400b92e526f1855a4859c41c7719c6c4b154cbc716600c090371ac6000b9001b000cbbc8a598cbaf846c7400b8ee4b9557c51911250b599940371c0007e175d1c6c00b8d6255c4a7fdfeaf8c022c13c0b1a002e3b96efb004b58314bd962027131f85d21dd0c6400b8ee500804bbec012d60552f610714c4c7e1748774318002e31b87c9f7140019364462c4c00b92bdb54c926c00b8ee52145613311551611109bc4c641986378485002e3b9313922520b02bc50cb037183547f42c72228033297ca167c8845d21c6774dbf1a829,
  0x5182b0800d4b819408d51ba6c30000b8ee47f56702718104c055d62129607fccb30000b8da6bd84691f110d02c52b18002e3b92e5bb9403900455a451504c91a45002e3b92e559df5125660300d2421310645b484b18264c60631bd9191400b92c0af472c60000c83053213002e3b9646b504b15c64755cfb9890002e4b9485153181906618f1a84c4b241965f9911f06e2072201156c784121400b8ee4b96ef61c5f7532163467738497d8e4bb9a304ca1c88000300b5a15f12b21002e3b92e5320030096792260027201271f599921d090036d71fee65e9ce164900002f0ad4fc8000b8d861fe8ca1048a1000bbc9017c8b749d412090002e47da4339260002e3628678509039219980e524000b8c7c1b88161b1f002e46597e6446e2047ca06d210f1e010cb921fe7fcf5c7800b8d875a1651680c7418d120677dad1241ff,
  0xc840ba35765c06a1bc691f1857585fc7800b8d60552f6119895840b5d9701a86f1a5db62400b8ee4b54c974a100401338d27c7400b8c745b97119e45002e3b92e56ec561504cc45645500c02c445a4519163b94a48b542b0b189b14cb21c5d1f8797597d6fc6a1b42988625530fb6ec0032404906efb15825d8871746a75a45002e374b0c6096e1ce41001b4840e374800b92e526dbb12ec0bbc0455a4859f1d6ec00b8ee4b95546240492167c740c155666ec00b8eef00d60119610180b10576c5189002e3b92e5214140481639e4500cc8009563004b13167004091906618f1aae97f6ec41c7d921d1ba17c8b749d462448035f6b5ce40ca4100400b9197a017f19d7f002e34f13ebfc320c1bb7046f6ec00b92e6a0072229bac6800b0001b9ad100400b9001af401002e3b92e5b4244300561504459b1869f11026ff51533,
  0x981fd3267d002e358154bda7c002e3b944b155db58154bda0c002e3b92e5b54043248f9149b158541330c58f113a2fd5504329ca1096166ec00b8c73b9a7c3a000b92e5c74e823dbb158497d48f002e497b1d38c0f23d4d9c546830311b6956ec00b92e5329bb9171dc9f28228721feef32c0487d56920ccca8561504c11166c46520342b0b2556d40e33000b8ee4b944b155859f586b4041394139f964abc5d1900d10ef6949d6ac02b0b0836d5bf8940e330fb530cc002e4b97280124855b29ca856111669480b0aed7ca000b92e5981671240c59b2a002e3b92e512c555980c02d675d970150441a9585a4ae12329002e4b9589c944b131d4c9b247f660327280032320573c9c00b91d4c91f639099bb9a384824098e3525354b029c9800b8c5d16c5f61f250004812965c9000204871e191c8c00b8c5d16d88c8800b8c0c,
  0xb944b1565f584810357697c00b92e55dce705814048c012c4cb0167914095d71f5dc00b92e5923205de7d204875d6ba91454b0177002e4b967d132c059e45025789f400b8ee49f160a60430b2529f400b8ee4b944b1567c580439482c5dc8121c685d614914e48592806577001b6b60ae03c190249385a731b5770016f5dc6733000b8ee4b948539c1605012501f64d004040e459e3b7d4cc125660340c84ee65d9701f06799c85002e3b9454132467d800b92e559df603049599bb002e35bc6819d7732a1038db54a81e33000b92e5331bbc9c8532c048ed56922e6c825fb5c0d598561266021400b8ee512c555840d97d705d8e31a86ec52122bad0106f6395f97dca597c00b9725bbe7d91485751d59f04c21400b8ee52144b155bb58154bf67c10c13284ae29c6b0961621400b8ee4b95751f06e5e86a831d49f32413326,
  0xb5b2c1245092d5a14e4d7acd893400b929543abc790edcadea14deb8fcd0cb000250af7bdf1c932b002e3b9726ca864198635fb13658691bc0c61c58c644c5a321119d6c9800b92e5ca04ca59de098771edc3ca800b8ee442d6010c46585e20308e20190ca000b8ee4b96a91605764d879f46fa580713326002e3bb8115013e4f029be800098245240e4192cae8291053592c1110e4c9f400b8efd5801310c465840c02c0701c00b8ee4b944b156fd58560550130300b10cc001d0b7888e2019097c00b9177608256c2910f7060cf031894b5218c4186701c07000859d577002e419863788c0002e4098244bdb007085002e40a82b92dc36c04118c620f590520611810eaec07002e4b96fa01c0121403008c855a3b332e65dccb97ce705814048c012c4cb0167914095d71f00400b92e59232097ed703566158499825f002e3,
  0x4813b565f32407551551319fcb06419863c4d961bc8202f2161d531604975807002e367c6419863c4d961bc82c85877505867c00b8ee4b96d5a59de754240985815e4d52587c4c0e0e85c67dc30a4784d5bf044e41f6d6cae7d124507cd5a14e3fafcd867c00b9295af10e9f400b8ee501f2a1906618f13658821bc0c02d87163191315fc844975807002e3b94071906618f13658821bc0b61e88160547532101c00b92e501c4c7569615e7d01c00b8ee4b972655a80b541605012501f64d1670400c5994115449118209ed4919c68cb4776608e1a9c266000b8ee5aa45716292702641be97064384ad2a9382b4752fa70decb400b8ee5012fa0481397f26551551324daa72c1906618d916588202f2154dd612726002e477a961ec77099c3cb000b8ee4b945815d8764c6f171dea5824099c3524780383a67c294d5bf0447d,
  0xa3c00b92e501df3011569a464198636580c59c561504478407002e3b92e5a3f2d1fc8a1cb2e158541304459b16b400c02e529202509a559a4299a400b916703166118427832e002e4b9726158541304459b1602e52922d70af2d002e459dd503058c896618446109e0c9800b8ee4b944b155610300b59c54112c55a716c44571f887146529224d5f4ae0ac2c42c722288c1a9bfa3cf70a4e5328cb53225860fba3c003dea82bcf7002e30501291b16002e494a480ac2cc5a4d002e5bbf256606419863c4f196588212c4cc85d47cc00b8ee5661d5158541316101998002e3b944b1567c5870902c601f19466000b8ee4b959801c0455a80b541205814bb9f604167031415982015449118425267b1a06767c641986365807000df745d51d99f002e3b945815e9270a971a90e070384ae4e3611d4829bb34df37c00b8ee4b96fa,
  0x7a400b8ea9a6053596d61405a5ba791bc71645731d4de0015956c501055536c00b8ee4b97355844bcd0761de826fc1795ad920c8e2d2d614ed8889eb360d04751736caf2c4ab96ead89cde25ca08a5e48c4ba2622f260009fe9e88800324ca749d2003362bcab7aa222d0b4003367a8b425e11cd800250f6845e42d336002e42bcd0adeb7002e47757320f35000771d9bf05e56b644123a82a0443a0800a632469020b665620d73cce77ab86d25c9438ed67a853cd000b8c41bdad61b56e9e4711d591ccc00c0d4ecc800b92e50300b00a59520170aa5b12c5514a7ca55b020cfa2399322731cc0d27ece5348002bdeccc400349edcc000b8ee477a8fbbafa040110115659d6fb540c1a0670516650446108205272f6b1ab05c2c6d56f00038065b5cbc00b8ee4b941204f2ca582609149039b419d6e5c1d81700b125d55844b,
  0xbeaef04c12626ae12dd4aa682bd968cd0e36d7314b1aa09337002122acd883f1fcd0000782c4df31002e4039b50b83a6aaae002cfab8e3a0800b8ee4b94de011678ed56031661544911842c3e82c6c1404a64bb9411b8209aa6a002e490e480401107a82a080019c7b7670f001b503a5b0642ba5e9922a8200150c0d4996c00b96efc95897544b37800b8ee4b94981585413161c4558c59540300bb544401324bea7f96cde9149800304b4c2509b0f9fc00b8cde5532a60b0c96c00749b403c0ecc14b9442409731378005be2f914982187a2099126000b8ee42601404816bbafa04004559670314159820108465272f6b1ab05c1e6d498002e4b96d5012fa04dd26d00f0394b091aa34b320b02b26055124db691e93782014c761dd68596d66fd7c34c502385a9daa7360e984498002e35cd711be2f002d87acab361e956850,
  0x362b0002e3b92e507a6a035665045512446bfc20755d9514df9a80084d456fc2b1826f9a800b8ee4b96fa04813b54a16aa9624c63193136597e2086f8318716898c3067124f768cd90454d518317121c8220b2bc98000c9872283da1c002e570d8d0942c9c8981d9ce124f7364d882e1b394980015a14042554f7002e4aa6983972468c11535460c69536c535a0d93621b26000b8ee4b9407263279a8561504c5871162554c580c02c0411248b163b5a6520b02b1e47517451cbdb52b80e3ea461dc723dd7c328e538c6aac20e2ac07002ef62589002e3b92e59aa45cdc0459d56030d3598551244610957ce01404816bb941040205272f6b1ab05f316d66a002e3b924890e2f0401107aae6d65b5c8191d8726b18636220844e9ce000b8ee5cd09738c95aa45b1745fc8ab25ca6420e4e7022447517480f18c572002e4b9725,
  0x6445919cd91f081c7ed13621786e0b3973e0026acec0d6005919dcfcf0001e45e73e6a002e4b973d18c629a8771c0d51fddfb45cf12ef61184315d6685cd90341294b200b25a361ed32cf599000b8e6498c2985c003941385e1899cf53d400cec0d9a88121d949a800b92e55985511842755e0c8861cec00b8f3b05012059340426aac2d19a800b92e592320b5c4bcef3ccec006498d1f33d002e3b42ee1b81065130c6c0e10646cf000b9413287024c14f03c2c9391fa96a438b3b002e5be2fac9738ce5cf1986418c74659cec4c55124f7c7c82aa4d93621b3973a002e31e467c4d7b1bb39002e5cddd573c4b157239f0ae1846563b380006418f136347ccdc00b8ee4b949801156a01675fed5b98631e014048164d010ac07919d809ec0d1256626000b8ee59aa444a84b8add530c0d3645706613651ab99c7d11af6a32c1,
  0xbbf272ba0f24c6a1f57da0800b93459149397a9503c1751b45003402bcb180b40002e4d070cce97d775731f745002e49797503d4605e951a87d5f741002e4d05aac96efc9f43d164524d756d46f832a97528238ef6cd168a0800b96da7573412c5525e7ccf3450018e6547cd1000cc42ed0c00b8ee4a5a458bc935d5b4b98821bc0f5e16e832715185a05dd4aa695c90e33de1236341002e3b92e5260561504c58711c5954110a75a57b14741357420100d4c248b140e067200b0571908791a75cf0d926000b8de81818e614791b98ad0800b92e556ca7302d511c04bf426990d9d00af2c602d0400bc1fb39740002d8361fb824e5cf000b907919ed46e00e0452e518200a5a9ce8009cea203d2e9900019458189d35ec00b8ee42633a0115659e64cfa6acff3c1cee65edcf16498000581897e73c67cfc001986418c745f996,
  0x2717c1861a17074c65d512c05002e4014104e2430b324b60050013053c2c0640501400b92e504ca14c14f03c0e0b1465c8175985511a99b586622e765c8003640522c87656d662a24bd84619cab851b77b4e45c800b92e592a729614712c050a6994c0741906605dbc8921a704f101400b8ee4b9567b56805fc1404816332e61e13c4f8631882abfed6bd84311ad85b42c365af106835886112ec1a650d26000b92e501c98a08048eccc55b23b997215854130445b569034515d9702b86a01c00b8ee459f345caee040115e4148240d5994111842081494b81905dac5c80084d765c07c19e6782400b8ee44c248c800e3b0e35e40d599411184205dac5e400b8ee4b941204d30923202840e38c0fd0d79035661544910846a6557915725c8009bd79174d882579002e3b96fa0481328682158541327c58554113402b09736745,
  0x21a263d8004e14f04138002e4b9674035661544990c1051d3053c1706676a6493470000782c4e0f8000150393031800b8ee4b96d55fe8005012058771e0cc3e0631885512442119d55670f7829715c61ae8c64a8198acc330c00b8c98b5c0d318190e12b31800b8c16694985e030bfd4a50a6d4290d188c5afd1c479cda729b318c6002e5b2eca3151da74c50011c4791a73172002e4598d903516260f89d26c0d0f8002e3b96444a84b30e8c066f66ad16002e3b92e5262d79d04b0b01e0d31852a61900411a86758abc120e74224f7909a3e2cdb2acb314f80011c4591e7209a0002a0ada526000b8ee52631fbbc058ed75914671e6145ba241709c2ac9a7544b1567c7ec05002e301414048164f13e0a8309adc11886464a6a01400b8ee4b9648c81720156612643040110794d5082001400b94d90148b21d8ad122419c78,
  0x31a48c81300601930cc3002e3b916755a80332d55fc4430012058141898169e4419eff2627169533034209d52f064d6000d9339fa8089e2780030c0d9d49335887219e130c00b90042b95cbd848ac8d674cb125463848d6000d67ea02278d6000ac35a00358003b4e43b9e33d80001c029f1485114d0c43069cf8d00ac25cc3a6a9421cc3002e324e731b4655ba0f1b8c3002e3b9167024ce014c3c7cf604834058146ad921c87f618050008722dc06ac00b8c300d13f0d000b8d92b452a8ac0d45992002e3261790b2744fc0dbfd4264800b8da50c1c11f98f61a6a1d179002e3b92e54e2483182b0b0f61cae62287f3557a6184b4c887119df21893610d986a26278f6002e45980d96af677c8624d92738594c800b951c21c8b70624270ab400ac3d855a648624d92868743d800b92e55980d4cad70604b7edf8bd8f6a5c93,
  0x360f0b61e1002e46bdc001243734b17aebf874876bc00ba2ba3905daa5cd003257508722c8164dc0002e4576d502afa04d8167ad452e420901fcca9609489a61af002e40399ea59af2c4e67ad9e000bdae9af0002609106ae943ba0294d445391b4aa45e67800b915d5695e02afa04813605afbbdc010cc3ba19e52e42080ee95a01140ee002e40399e391eb2acf0805a08fc50341cc511480a99e0002450e7d0a48c238806f9cc002e3b5a5923884099c3658791cd847000001f257508722c8164daf002e403c1168e42090264b1350a5810000710cc3ae9810394b90824116da75c8901c00b92cf67845604002c4957c4c3002ba7d057392a911400952d69640e41aba2f5d57645a01c00b92e501c0200d56014451584c113115989e30ce842cd565c05002e3358c304816052d069e441baff2613e4cc0d0826c30c00b9138,
  0xa594624c310a5bd39800b90075d00d702fa04813604a167a96b52541908910dd701c00b915e011c0be81204d8101c07002e3b92e500ef356d585744c02cee34d74784e60581404afb502d450410010206bd527d0432c4957accb249e31c88a1feb221e6370a1f5e9d01a8fd10ac124800b91e19ee1019057181d110a8a2386a709e300073611e1002e3391eb360f04fd2b05daf002e3b90e6bbc722287f011845e95290c43040116f92da4ab221dd010a56758201a9c2398000a40e4b52d002e31ec8c61184002e4b5404be813604e668e42098244d5430a4e6002e43994bb50240801fa5a5619089221d27a4e6002e51380e6bdf42c4e67ace6002e3b90e4041eb360f0b612b8fc1210ed6238841b196760bd6bc00b8ee46bc12bec1605140b50045d27b1748775174001e12c6bf21c6822574754575d000ba0453923b7ac68,
  0x9fd9e6bc854ec115114807829b614cb52510c6953e88cca8c02f5d2cc1ec340ea28e2e840b373400cc1b0000fa9d4c03e800b90f3095b0433067e0f96bc00b8ee4651809f8691a86fa5577432bcaeec12c092002e3b916756004c92fa5819e14a7f0172a42cc0a46859172f094bd74b3003de57b0a40140024805014007cd896780001cc05d9701a86f830920016f26edc01c00b8ee4b1712a15946027e1a871a56c15dd0c01400b8ee4b94010144713c4e24af301c025715211043578093399eba01604afb391af0d0107ad4d3c1424fc0d0ca5a00400b8ee431a43b54117347f22872a498621d9e002e3b96f356d585744c01ee65d01404afbb52fa040040363b505e11802099d2e05c07002e439ad4908ee040113f6ef22804549304e043066975d000b92d5a5804286fa3f4008bc643b800b9015038c64b804beaef604a1,
  0x131f43440b7e21401e0f21c5d1908875053266fa02813ab8fb002e4010d4599567f842289ff26400c92fa9518102800b8ee4b9407b54893b888028cf1d5fd28ca289e201c4996157a7d46d16849c91d601c00b501503a0983e121986365a1400327916ae84800b91d5c945f010d4af95610e0f002e4b54cfaf6021986365a09001b491602002d403acf1986365a01002e55b15b125f8002e4b956ba22d7574487344903166011c0be80709c2522064226aecc9497d000b928d59c881908901278be96809c2510eae945cd002e3b92e55515812561c440b032d75ac4823967920440ae523ec00b8c047356010c8e002e3b92e512c55c45545900b0300511169145cd94a48b542bd0d9eb145d21c7e759e32308e1c90b6fd7a4b46a530caaa2aa276f52b491860a90140032cca87e253ecca0024dca46478c00b8ee401154562fa,
  0x826ef1fc8a010d487e43548a80401110df56fabe3912d65ab2c9eaa740f0109b59581701400b91e1b540433efaaf41365a098422f1ddc389cea82400b8ee4861c0010d490d520401110e2465a45c9dd416c5fc8ab25b86a039c26d41f16c0018c641999665800756be17e24002e3b92e57e158b543f010cfbeabd7d58104e0903a42952d439043226dc75e18002092f6090020f8080e9094b9582085000b8ee4b94053ee141584c5515842d64c444402c0c5a685b4c4823a86920871f8aed0c2b231bf9552d01400b91f402cd17e214bbc042655610e1400007b501503a0985000b92e5574497d16678404beaef04f2c83f3580877039c3954257d00019066a260f002e403167012efbe813cb1f402335916021ddc303825955f4002e3b906619063c4ddd5f8691bc7602185168080027f30335916ae1ddc3954257d000b94fb
]

private def stream0_1 : List Nat := [
  0x155545900d35efa9f1603c1ed10ef17a8a429000be4e57edfa294f0002e4b96d533c04af6fa208933c013284fbb98ee8bed4658e635c49af0e6002e4b94fb11ef3605f5861a353546390d707c203f2bc3ec00224822199120800a60253f1c479c63109d73f000b90fb6a9fd26343901a47d4ed3ec00b92e512724a61ddaf4821e07a64640002e56f9f75ad5d12047892efb9804b44c6262557dc00a205d21dd489000b8ee512c4f1571135558b160a21c5d1f9705d9f71a86e84a4575a0cb425e1204a8240f6b5fe288a6880a5801f93c5f7000b532eab82400b8e0a9aaae8265eab1705da4632ce33946a1ba0d2b84a7e5f7295f700338d127c759701b609002e4b96d5012fa04ca13f4933c15d12447775aab9898b5dbe002e3b92e512c4f1567c5516010eb6789db1c4f0002e3b92e50144713ef35615b5744c02cd116de1,
  0x504b13134bead40400416cd4034fc7e14111c4d081528625010c507fca87d4e4b723b1d4791ea79b49d01681770abe9706f01400b8e051f85d21dd67508c228727097a1aa18002e49ee8a1b46b1a9c281400b92e584d5d9544911d07599677f40c3e6d11d47999c5b002e3b92e50145b1584cc455859047550445a4488140d010c6b56d47d8d521c7e854ae2a4b524e068857b01400bf5af286152a4b535e05356c521c7e2b89381a215ee05002e4816d5814003c1ea790a385400b90e6a55a924dedb5139816062008c42d8d814005c1761aa06000651845763b0cce9f7324e48560500206814a27dc00038294a546045ed000a403c17518e60012f4a42029000b95f7290e63ec0d011f83f0471345bb997416c00b909955966118fc002e5be2fa700132840a11c4d56cfb002e4c91aa6055b518530a40a02800b8ee512c4f,
  0x5b214575d87d29614e7db586d5b000b92e5c91be2384c735665b0cf7d2ef70240002e47d0a13f5aa208932634377698b99f4002e4345f4901fc28e422088d19a2780a2fab87703e5475c437d000b916fa5b2c754650902615d49a1c0e0e8434b1a03e642000b52a4979008d19a1090000b8d6fcb1d51846587d8517240002e4a25dd9f6bc1e69625c64841f4002e435c0b3eca1b569633c93af1cd002e3551605844335e156f800b8ee512d605845235e1523800b95af16c4713d5d16c0016c8e16c00b94551255d6bc00b967cc904b5748e002e3b945bbbdc012d646795458ec52844321daf854ae364939d45b002e3b92e5b548e131645505b110a16be15398d9a574524d7b9905b002e56f85b12df4a22d7734250308e8199615dd523800b92d9777060cc751e47ad0dbf23800b8d645500c2385b002e3b92e501416c5812,
  0x33cf33ecf4461e1511968bee63461089c9402800b91e170e9609944002e31dc7021183460003d082659d78084603a543d000b92e51395b7629675424098f41685950d4bb5a6bd0c29068431a6d888a984d63e48117460f914230568972a4d87b9e6390f4002e435c0b2854d518fd68c1f0808224ed83ce985d2e63cc00094f30a9c4510713621b3cc003edcd3ec00bbdc05b000b9214b55d8a58cf9f4241a86d9acfb002e4b956c154561258156cf70296a34c0b10c53558cf3eeef7000a0016a92654140299316a000fb7e08265a2f916ae842542504389dd71dcfb002e4b955b7629677b2c7546816424a3c5850dc2b5b431a843b6298888d83e5207c097b36c8374fb002e42854d518fb029aaa59a307c290a882b52983bae602800b8ee4b964056d5812c4c73581598cf5b2efc94fb7cdc075645c9eae14e545b000b9001,
  0x124423dcfb3cc2e002e3b91af599745ad5d122241c87f98c290aa555d000b8ee512e44b1646b40291f85d21cc61c9bf78c749a8445d000b92e511c4f5495c57643134431100d35011578f4108fb20996914a02555b741d41fd5b0005f176b956c00c6ed44b6d26b07f419d5ae45f3ec00b925708218a267a1b46a1adc23d000b8ee4b9556920f80b85613044599585a40d122c58547e174872ccac25cb5365d616c88198838382e0017d1b46a1ae2516c00b92e559c5b15449108466bd81034f30b87f229e00b8002099684a456d4a0b52b23b0e31f9aca9ce93cc002acd3281785d4d81ba0d28000844ab3620ec7cab002e492166c6dd576446b505917ddf0b80ecec686d42e002e4b9566034d9030c6c82d49545d21c4b3560a3c85b3605b0017681a0b1b8e586c5b002e3b92e5be81204c5b0284713ef35615b5b04cb5581,
  0x1b5d64f400b92e51504c058143eda611d52570433ec00b8ee4a0244b9898b5cfb002e4b942e1e68a5989311e8b814090d0d6002e3b92e51255e54809108460d14a4b8196b0170c9424f5a407879002e3b92e51584c5996d11c445442e002e3b92e512c4f1557fa0154911661df183580902800b8ee501415028040b816c58120504b132eeb50791f8fb036135756b98c481ca2401400b8ee4b95417e07a082501416611c4d860fb002e3c6ed2221960c417971b31b87a002e4b947a0361357447a01671e475032671e400b8ee4b9541081491e8479ee0554842118f3209969172f6b0174a9b5cc47a000f3755d12007662cf30005a1645770a971a72f3cc00b8ee4b956659d56a0049108461e4751ea7bb48174ab316d59f6587a002e40bad50b800b8c1004c154d015002e4b955b0b956922ee3e1740440d351f85984311055,
  0x2e4b94101b128ba8f890c190ac4911d3a59b11558091331f136efc9293b608735800b8c0db5c7fb988a1c97a6193213400b8ee5058120500a1344b13c551b0d5b4161911a72106e262ff035339b02002800b8c4d041330c830689ae35848bbe93174877504d002e4210d6571521104357ab202434c7dab4b94a06489229d46484d13400b8ee4b944911d665580d3584c35644b5c9835800b916702434c7dab64a841c8d6001465343021000b8ee40293c4f8980c14d0406cbeda2a017fc92e6330787529315c0a002e3b92e5028101b2fb4ce800cae668ad71240d5980a002e512c55c446c002e4b940a3580d3ec6c11e805fd6755ae61e009b5d162600a002e49ed5f54d5c024430d12e528192246c1b4841093d136805fccc1886c002e3b91ac0c817b5c84b9997a0073bae626f01e21000a4a972208919178224001686c,
  0xbcd5c5484410d5eac8092248b229d414400b8ee4b95569202c5447f356e6228721317a59c0922586c7c464c8fb002f8a4c5d21dd4336f317400b90fb53e480b0cd002e3b92e512c4f1553855166920d50b0519f160519be148172069ac08930257714400034cd1444414400b9167026a1c7d7633400b9081c08099d53a59c932baf6146b26b60974c2018c71a52454f07e2cca9880cd801f93c451002b1aace54f000b908722c816ac025d95ca493b1280927a1551cb52a417a509318621204009d53b19820a513b002e4b94d64c0191b93c56c47bcd5c5484410d5eac8092248b229d41b800b92e5920f80ad513571ab984c174ee73d5b002e4b96d7a4c0d21d660b8493dd1c02551002e3be13c53cf80ae9321e983eef34f000b92e59f04c59e99024889c8fb002e3b944b13c55355a7b4161910171b82b51933034209b06e,
  0xb5d4c9d04b1542c07b185895752a61122f619c6a93d08a5de0268ce3650d42875b2acdaf11d380b2b101e002e4afabd2c908002e341d3ec7ef80c9c16af1b1f88863d07002e3b92e55fe801e11833062b5af611962a0ed85984b1868c35ebcb050841c00b8ee4b9415bb94001167558414ea8041d2a078300316650455124460827b5246819c2b6d54c6589967c30002e3262e64b830082d2504750366f0c00041cd603107002e63597f3300d1e0631890784da541c00b901935a97036f611a13b4861181d66026f16507ac2bd41c00b8cfb1e80d504d60812e4e80084ed21fc7c1f9943ec00b8ee4599411180a35800b8ee4b9410031665045511820029494b02c0ac6e1fc8a1c87a6e87a00051c9b276d86e00082659b614400070176b00a002e40140200c0ab54c64e0d61453003c05002e4b946e35930098251445d3ec47,
  0x188d71e60b820af2b4a324412000c83961a1e400b8ee4b953e9212bbfc190ca66b63249f1a312c1da66721d032002e3b948bd1265b585c1d2f6119d56a04b0c800b8c1e4fd2b05c195080d0c87f1cb1a6188707800b8ee59d2d721c8b12dba91ef6a5c861d33d0c800b8ee50981eb987f3548a1c84b5e9864c8460c2972b4b532c8624e08cf45907800ad2b3288300011c6ac8722c14b5e993500d3f08624ccecf6231d09c2b21a07800b8ee4b944b155575884a121dca5c7824f3d1d016050ad2d4cb7f226288ce79c14002afad4f1058002c89fabc14002e3b9016048140c00200d5659c410243441c10c7dab6487f1c98604000b8ee4b957fa00cc1e0771886307966154491e44655f0f04108a5d3349c3c0650a0c8e050ad7434d4b2ac9304bb311c8b1d1e2a0e779810002e54752045dcb38000b8ee4b9414035162626c,
  0x2c8aa2348843d10476ce495238d40d0008d8e6378e0c723400499248d88d002c2b0e9c2ea318d0bc22000b8ee424c822353892074222450942c83188ce713cfa9835c7cc9243246a7810a21d000b90e47d5f22a091002e4cdd785d47c74324bda4310872a9e0b2a0a2361fd23400b90e438ca07c9f52a072000b32a4b57fe2036042002e4b940f035563f1661544610a9902893658829db22914d82809738e0b03400b8ee61feef228728ed7a0c1df744431185922c872ccb52a61f0c00032cf522c00791ea28c87000691aa9a2180024c63cf681164430c0ad2d4cb82030000d6be80d07ae6c68eec6c32002e59bed7c6c4b19088c51750780003c114a013002e3b92e507aef0c8130981221c8bd118ab5878bd843119625b44b96a9935c8d1d079ae1e428c12002e5049474c6729d2d805e7cbd84bb5a993345f2347491676,
  0x739a36a81153420b64d77f2ab3b5ee38ecfce73807800b900924ca168c1153420b64d77f20328c09002e3b91f3b3e7791612c780f52c24cc9a36a820b646d20d931f9851c409390e37b809000b4aa1e528c09002e4b941355ad592167104f80240e3192d4a00c00ed25987f1f07e154461b9949302b265500825d9a59600c00b92e50240c00d6696c15154491182b90c7a099ac04882035968bc30915b534ca002894254e917e9807b25a9c7c1fb339c009000320781e0007f1de1e17c00b5cd487c7c1f9c1895913c47186432001e7794a20c000b8c5f22ad73f0a03a6a71f07e646701c46d5b81e00297a648a0480020996914726d40d000984e00d0271f04809002e3b92e5055300c8190c01e0372552d461d1d57443173f1b12c551f257c8e6ec4d9155d6092a7c35d7510d3d21db75b8e5392f938dfb298a3288a536203,
  0x829524c831b40b34593b594e01c533a89780c07002e446008cd64580ae670c76748265f1aad0dbf05e951b40d790a628ca287808000b32a4b587c0d001963000802000b8ee4b9725bbc090371b755d112c551f160551616504335ccf80dfc28c09002e42080d24ca16a832d0c1e915b5695460600d00032d0c29915b507a725d47c74324bd95a0b0421c83082cd807800b92e5ce339738493dda3cf83024432002e3b955412d6cc915a5642c14c1ece33e0c09107800b3e451c81e5e030364d882c1e002e57cd89bbe458be1212d6cc8724569590b0530441e52e4c9242007c2a1440d0c0a03a6a71f07ecce7003400b913768c260b000b9277b3c0f52c0a926d6093320b06d68e769c0721f830108d882c1e002e3b92e5105545544b141d55b0821215333c1e0240b7cc5384acf9dc0f52ed60906d68ed908009002e424ca1,
  0xb189700400b927da54cf3250e4bde43e40f002e426ebd794cf3e52f02000b8ee4208070200f6586419863c4c6f83187161d4c9321564a114daa262d735ccf8a09d2b4a386a1b7f8b101c00b8ee48be029140e03d4b091aa0cb4374830140d220e06cc8d133e103aa271c56e1b5936147503c00b90500915a68cd3030209da7036075b481e14000b92e512724a5622c0c2047514095c9a611f14000b8ee4b94985d4939c54d519781bc318316ea56d7168493dccf0c8e33948f834d80c8000c0d882cb325e100c800b8ee4b9518020493dc32658641980cc4d7eb98a11be9068d870445a5344208091710d987008002a60c0a336608108008be02916e61d9d2b483034c1e2be1e89ca80c800882113a41e002e3b92e5105555505012c0801d961906618d7ec31c3096d733cd7af007002e4916029e1d7ab80f33f2452ead9dc2c,
  0x168463b10a4018e654531f47559687468e00c91e8b153a751208800afed8360460011e14d65a751a3862d448b97bec93bc32001788461034024002e3b92e511c4f1395d562f3131d8a58110f0280e4104d141b51490741f02c244a99d0a9d5b00593b10a5d6101a4c97a41100118b99c45cc6a0a8001805703ae66c5182318d09000b8c04040090391870c7b23073611c49880bbfd4504400b8c190e12a6702b04000756c015ebab510603800b8c077545a165b40681c06534506d45241f02d9c6558e5147d1d42a6f409002e3460051ec735c407001b470c1901400284240980b52403069b470d18756c015d06ae80400059785d500c00b8ee4b96dbb74010144e1501000c0201015be80901f2c3f5dea596f098245240e0e92c0a4084d50697c117545716313b59879a07d1700f70c4936c461e05354da0888cf3e51d481f0,
  0x9c430f0280e534088006e13dc303c1683c002e4c31e218ddd460751a03cb52baafe984143c0003c1803c002e40841d6a41d0006a1b58a64c631d45a002e3b91b2a55e2774211e1b8168631d45fb51090b6441a43c1383c002e513ed19d4a4986ea1a05906cebb61430bc66a8ea031069000bf44e2c198001c071716cc46464001906380c18c00b951f486a51800005c1b4d93550cd93fc3c0f000b92bcb06bb2c05f003170f0c9b7c5fa80c22fd138ca2c3a83c000be3722917c00388dda805900104426bb16000b90440f01baf1e23ad09842c7188be370c4a8e2d44c3c002e4b94ff3c454af1fa7ecb014000b92e24b049326bc424ffb1cda310dc2f9c68cd1325a2c13800b7ee1b8049000ff3c4fe7ec2f002e30bc2791027002e3b92e5a59de0a0390f13450540074226a52a91055124db3dc197630f031491a2e6756c0,
  0x5617e2de12c48b8841125593249bc90574383580d2c40e4b52429120006659dd0c57002e3b905cb3e3d55461197431c4488f1d8c3c6a1a1936fc570a5d5461445014108c480019c674330f6681c4000701994c70002e4556957881c4623db010e9f4c97a9e42532b2bd037c4ed6844817000b8ee4b94541327c551641106e06295789dd081181e1db7585c6d17b094a79c52e0d837c019c180360000c02e739d43d0940006c17521460302000020060396d018002e3233051ac1f6c8a70942b910200000c02d8207c001686f0e5b85c00b29c185342007d9d06000460805f06f002e30f043b883a1259d324354b92c02c0cca0294bd820f42b4f70c1693e9a2d36327d9fc7576e22a230a1b800945f6098430001a066510f0001946118c390002802d394a41a0a000b8ca129d2706428002e3b9422158541301d591635527c,
  0x19c68168631d875b505f160b535ca4b5ceb06c6050ec914111455228b1ca46c2b00020c212c0df030a400b8ee50fc400f95809800b96763769fa792008c000e8385381a0001a0654e06400b9abfb010d1181c002e3b92e50d9dea582b02d6112c0c070354b3430cf2414f0f6d04108d270982c4d42902c00b8ee452ed6762960a46200d3e70c2610400b8c6d186d66fc230a5340b03d002e3b906a672bd0cc3d9f59a4f94b195cc418417540eae9b417833002e46759ca38330f4611966819400324497aee23423f1a800b8ee4b659915f43c930f760681a86d64c756fc29539410980c002e31cc1c0d52e02c0c291680cc3d1493ea372c02c001cc74002e3b9472120730d52e4b00b033432902b0ced392d181e28d6084b19d549f1bf16ae2104751245f26d0e0ac00b929515f247606b168730001c0659b1c800b8ee4b9470,
  0xb8ee4b9696158541316458d581284755057110175a4170001805c1b0d817002e40843b671b84f70c16863774751d86817ed4424020b41b003430a6d10843b6e13d1a067168631d47617ed442402aeabf41417002e4b944b13c55148601502500ad16e58e05c5a1d6e24b0a4789da124313fcc94dac7364dcbb42b44c9671ec945402000eb05c1b4d943364ff0ad22a8d1346e2c05c00b311346e2d0ac00b90180ac270759c6e13d0d70c18ddd1d8751a06017ed82ccb535ec99d522166a4060001ac5a0d400b9020062e2124c9af10c35ca406000b8ee4d0c29a424409c1d6e13d
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (569, 0x8284020400000000000000000000, 0x200000000000000000000000),
  (570, 0x12000000000252, 0x0),
  (741, 0x4a0, 0x1010000000000000),
  (742, 0x41080000000000000000, 0x800000000000),
  (743, 0x11040000000400000000, 0x1000000000),
  (730, 0x8000000000000000000000000000000000000, 0x100000000),
  (731, 0x80010000800100000000, 0x102000000000000),
  (744, 0x10c00040004, 0x10001),
  (745, 0x2140214, 0x0),
  (746, 0x11040000, 0x1000000000),
  (747, 0x90010000000100000000, 0x800000000),
  (748, 0x900090000000000000000000, 0x88000000000000),
  (749, 0xc0106, 0x10000),
  (183, 0x200030020000000000000000, 0x88000000000000000000000),
  (557, 0x42100000000000000000, 0x400000000),
  (751, 0x70010000200100000000, 0x0),
  (752, 0xc0110000001100000000, 0x0),
  (753, 0xc0110000001100000000, 0x0),
  (754, 0x84, 0x201000000001),
  (755, 0x90801000000, 0x2010000),
  (756, 0x9002000290, 0x900000000000000000),
  (757, 0xa4, 0x280200000001),
  (553, 0x1001b0010000000000000000, 0x4000000000000000000000),
  (758, 0x11000000000800000004, 0x10000001000010001),
  (182, 0x100090010000000000000000, 0x50000000000000000000000),
  (181, 0x100090010000000000000000, 0x40800000000000000000000),
  (554, 0x801008184210, 0x200020000),
  (760, 0x40100000401800000000, 0x10000000000000000),
  (762, 0x40024, 0x1002010000),
  (765, 0x9400000000000000000, 0x2200000000000000),
  (420, 0xa004a4, 0x10000),
  (518, 0x10410000000000000000, 0x208000000000000),
  (763, 0x180000081800000010, 0x40000000000000004000),
  (766, 0x80446, 0x40300000),
  (764, 0x1800080936, 0x10000),
  (768, 0xb0410000000000000000, 0x40000000000100000000401),
  (771, 0x8810, 0x2080000000000000),
  (772, 0x10800000100, 0x401000000000000),
  (770, 0x8000a4, 0x40400000),
  (774, 0x100850, 0x40050000),
  (777, 0x90000000000000000000, 0x40000000088900000000000),
  (256, 0x2000010824020100, 0x101000000000000),
  (778, 0x2002000010824000900, 0x40800101000000804000),
  (780, 0x9000100000800000000, 0x800201000000800000),
  (781, 0x1084118000000b6, 0x2000000000000000),
  (257, 0x200008090009280, 0x8000000000000),
  (783, 0x90800000000, 0x2010000),
  (241, 0x2000001834003410, 0x0),
  (708, 0x100010800001140, 0x200000000000000),
  (769, 0x2000001806003690, 0x100000),
  (784, 0x410800000026, 0x4010000),
  (785, 0x80002300a18800008180, 0x20000000000000000200),
  (585, 0x20000018260026b4, 0x200104001),
  (188, 0x200000006020000, 0x8100000000000000),
  (266, 0x1800000010, 0x1080000000000000),
  (491, 0x80220060989a000872, 0x20000000000000824600),
  (146, 0x442, 0xc000000000000000),
  (173, 0x6000600900000000, 0x200000000000000),
  (212, 0x18000004b0, 0x1200000000000000),
  (689, 0x90009000000, 0x201000000000000),
  (5, 0x8000011800000970, 0x200000000004400),
  (160, 0x40004c0, 0x80080000),
  (166, 0x4080068004e4, 0x0),
  (487, 0x1000188000009c0, 0x202000000000000),
  (589, 0x40000002c0000002c000000, 0x2800),
  (759, 0xcb0, 0x1200000000000000),
  (540, 0x100010000000000, 0x1010000000000010001),
  (750, 0x820, 0x1200000000000000),
  (673, 0x8a00400082008824, 0x2000000410000),
  (776, 0x8021600100000824, 0x4400),
  (533, 0x90009004000090000000, 0x10000000000010000),
  (779, 0x200401000000000, 0x404000000000000),
  (788, 0x100410041000c40, 0x6000000000000),
  (790, 0x90009000000000000000, 0x40000000000900000000000),
  (154, 0x80008200800002000000, 0x10000000000000001),
  (786, 0x1400000000009c0, 0x2000000000000),
  (787, 0x2800000020, 0x240000000000000),
  (794, 0x8000802100000000, 0x300000000000000),
  (795, 0x1000038000003f4, 0x200000000000800),
  (792, 0x4081001900000812, 0x0),
  (798, 0x2020, 0x240000000000000),
  (607, 0x90000000900402000204, 0x10000000000010000),
  (643, 0x2048100000003060, 0x200000400000000),
  (799, 0x2000680, 0x10100000),
  (800, 0x901000000814, 0x200000004400),
  (143, 0x8111010805a0, 0x2000000000000),
  (530, 0x1001140, 0x2200000),
  (382, 0x280001000000694, 0x0),
  (576, 0x6008202401006009006, 0x10000000000010000),
  (580, 0x2000000000016, 0x8400000000000000),
  (796, 0x4000602000002000006, 0x10000000000010001),
  (801, 0x4000000000004100, 0x201000000000000),
  (802, 0x1c0, 0x2210000000000000),
  (803, 0x1000000850, 0x200400000000),
  (804, 0x900, 0x201000000000000),
  (806, 0x20000000001d2, 0x2200000000000000),
  (231, 0x18000004b0, 0x1400000000000000),
  (523, 0x60080010000008b6, 0x100000000001),
  (635, 0x18000008b6, 0x200000000001),
  (442, 0x90040000901000000210, 0x400),
  (501, 0x1080100, 0x800000000000),
  (203, 0x202000000000606, 0x10000000000000),
  (132, 0x408012001042, 0x80080000),
  (191, 0x200408000000000, 0x8002000000000000),
  (374, 0x9000408012009042, 0x80000),
  (761, 0x80936, 0x10000),
  (807, 0x8200001800000830, 0x1000000200000400),
  (809, 0x8200001006000830, 0x1000000200080400),
  (811, 0x8200801006000000, 0x1000000000080000),
  (636, 0x2004200400002000000, 0x80000000000080000000),
  (222, 0xa40088000d480002, 0x80000007400040808800),
  (414, 0xa40098210d480002, 0x80000016400040808800),
  (407, 0x90010011000009f6, 0x202000000000401),
  (498, 0x11000009f6, 0x202000000000401),
  (789, 0x10800000100, 0x2010000),
  (812, 0x9000101100000390, 0x202000200010400),
  (813, 0x8820801000000210, 0x200000400),
  (814, 0x2402000004000000, 0x80800000),
  (817, 0x18041a4, 0x400000),
  (694, 0x280008000000000, 0xa0000000000000002200),
  (821, 0x20012402409100000000, 0x80000000000000900000),
  (179, 0x124c2409100000000, 0x80000000000000900000),
  (465, 0x602000006000000, 0x10000000000010601),
  (545, 0x40000002600200026000000, 0x200),
  (218, 0x94000001f6, 0x400000000000),
  (488, 0x10012000b00520000024, 0x80000000400000000000),
  (558, 0x12000000000052, 0x8000000000000000),
  (638, 0x419000008990, 0x2000000000084400),
  (221, 0x80028011000009f6, 0x200000000000401),
  (782, 0x8000900400000000, 0x410000000000000),
  (685, 0x2402801006000000, 0x1010000),
  (816, 0x1000184, 0x20100000),
  (246, 0x801400008076, 0x400000000000),
  (539, 0x40004290000000000000, 0x10000000000900201),
  (828, 0x4800000000004e0, 0x200000000000000),
  (826, 0x9800801100004310, 0x202000200000000),
  (244, 0x8000c38000000000420, 0x10000000000190000),
  (534, 0x128000000080120, 0x100000),
  (617, 0x8000801100000000, 0x500000000000000),
  (830, 0x8100801100000184, 0xc02000000000000),
  (378, 0x408100000000, 0x802000000000000),
  (825, 0x8200411086000d62, 0x410000000010000),
  (827, 0x50003001600820000000, 0x80000000000000098000),
  (833, 0x800018800000df0, 0x202000000000000),
  (834, 0x184, 0x20100000),
  (835, 0xc00000000000c60, 0x200000000000000),
  (832, 0x8602400006008c66, 0x10000),
  (836, 0x202411086008d76, 0x10000),
  (151, 0x4a4, 0x10110000),
  (153, 0x1840000, 0x200000000000218400000000),
  (369, 0x1c00000, 0x20000000000021c000000000),
  (196, 0x200034007500000041000000, 0x10000000000),
  (197, 0x2000602, 0x1010000),
  (247, 0x2000284, 0x20100000),
  (311, 0x2800684, 0x10000),
  (305, 0x850d011300026f6, 0x2004000200000801),
  (376, 0x30408011118024a4, 0x200000002010000),
  (51, 0x82020, 0x2400000),
  (426, 0x40000009400000, 0x2200000000000000),
  (245, 0x5100000000, 0x40000000000550000),
  (157, 0x418800000000, 0x8000000000000000c100),
  (68, 0x11001000110500000000, 0x2000000050000),
  (194, 0x10000000300200000000, 0x81000000000000000000),
  (447, 0x1000300100000940, 0x200000000000000),
  (387, 0x8000000004010, 0x1400000000000000),
  (300, 0x2000212, 0x1210000),
  (480, 0x4010, 0x1400000000000000),
  (237, 0x10000000000052, 0x8100000000000000),
  (413, 0x19000009f6, 0x200000000000401),
  (145, 0x1300618802009146, 0x10000000000000080000),
  (249, 0x1200408090009042, 0x4000000000000000),
  (431, 0x20012602600102000042, 0x24400),
  (201, 0xc60000000000000, 0x10000000000600c01),
  (503, 0x18000004184, 0x0),
  (512, 0x100010200004182, 0x8000000000010000),
  (513, 0x202000006020016, 0x8000000000000000),
  (529, 0x28010060001d6, 0x8200000001010000),
  (526, 0x410000004100, 0x8002000000000000),
  (405, 0x4180, 0x8002000000000000),
  (547, 0x1000310100001100, 0x200000000000000),
  (129, 0x1c0, 0xa000000000000000),
  (239, 0x40000000611800000000, 0x10000000000090000),
  (251, 0x80000000801000004212, 0x10000000000000001801),
  (163, 0x10021046, 0x40000000),
  (229, 0x14001c66, 0x40010000),
  (492, 0x14001c26, 0x1110000),
  (502, 0x80018031000000000000, 0x10000000000000000000),
  (517, 0x1002000000001046, 0x4000000000000000),
  (532, 0x40000000619900000000, 0x10000000000000090000),
  (516, 0x20040040c404204, 0x0),
  (535, 0x70050c404224, 0x100000000000000),
  (430, 0x10000001104, 0x400000000000),
  (141, 0x611100000810, 0x10000000100000091000),
  (445, 0x611900000812, 0x10000000000000091000),
  (361, 0x91008000970, 0x400000000000),
  (363, 0x300100000960, 0x200000000000000),
  (279, 0x810, 0x1080000000000000),
  (323, 0x8280800006004010, 0x1000000000080000),
  (170, 0x4022402000000000020, 0x80000200000000008000),
  (159, 0x22402000000000062, 0x80000200000000008000),
  (90, 0xc408020000000008024, 0x4000000000000000),
  (243, 0x71050e004324, 0x40000),
  (20, 0x104, 0x4010000),
  (242, 0x820098210c404210, 0x104000000800000),
  (45, 0x4296, 0x800000000000),
  (316, 0x600100000000, 0x804000000000000),
  (136, 0x800890089002402, 0x0),
  (107, 0x10000000026, 0x100004010000),
  (131, 0xc000c60, 0x2000000),
  (76, 0x40d011300026f6, 0x200000200004801),
  (314, 0x1100410091009004, 0x2000000400000),
  (128, 0x10004199bd0014e6, 0x100022000000000b4101),
  (315, 0x40004009400900000000, 0x90000),
  (92, 0x110197000eb6, 0x200000000000101),
  (9, 0x882008000000, 0x40020000),
  (80, 0x10000000300241c0, 0x8000000000000000),
  (213, 0x803009084310, 0x200020000),
  (250, 0x2001001160, 0x200000002000000),
  (263, 0x80008a00880000000000, 0x10000000000000000000),
  (223, 0x41080000, 0x40000000000410800000000),
  (21, 0x8000848084800000000, 0x480000),
  (19, 0x9408031880024e6, 0x10002200100000488901),
  (120, 0x40004108000000000000, 0x10000000000090101),
  (18, 0x2000206, 0x8010000),
  (133, 0x600060000000, 0x44000000000000),
  (134, 0x40010000409100000000, 0x10000000000000000000),
  (138, 0xc38000000000420, 0x10000000000190801),
  (144, 0x80000000802400000000, 0x10010000000000050000),
  (17, 0x8000980098000000, 0x200000000000000),
  (47, 0x80010000803100000000, 0x10000000000000000000),
  (43, 0x800403040184, 0x80000),
  (12, 0xc20000000000000, 0x50000000000000000000),
  (29, 0x24002422000000000000, 0x220000),
  (65, 0x14091803100000000, 0x1000000000000000c000),
  (7, 0x80008200801102420042, 0x10000000000000100201),
  (14, 0x4200401102420042, 0x90000000000080100201),
  (0, 0x80000000000000000000000000000000000f6, 0x1),
  (2, 0x8000900100004010, 0x404000000000000),
  (3, 0x100082009101060009d0, 0x4000080081000),
  (4, 0x682000006000000, 0x80000000),
  (6, 0x202000006000812, 0x1000000080000000),
  (8, 0x8202b101060909f6, 0x4000080001000),
  (13, 0x10009000910100000100, 0x2000080000000),
  (15, 0x300100090012, 0x80800000),
  (41, 0x202000042800cf2, 0x1004000000000000),
  (16, 0x100082000001020109f6, 0x1000000201),
  (35, 0x4022602000000000402, 0x200),
  (49, 0x40014424d00101441000850, 0x200000000000618008045000),
  (69, 0x10003000300020000000, 0x80000000000000008000),
  (38, 0x1800000010, 0x14000000),
  (46, 0x600800000000, 0x400000000060480000),
  (72, 0x40000000000000000000010000000000000000, 0x10000000000000000000000000000000000000),
  (77, 0x40000004600400090130052, 0x10000000000000200000000000800244001201),
  (79, 0x4200600800000000, 0x400000800040480000),
  (87, 0x4100410000000000, 0x4000000000045000000),
  (88, 0x8200000082000000, 0x20000000000000000000a200),
  (94, 0x40006300610000000000, 0x0),
  (95, 0x9000000090000000, 0x40000000000900000000000),
  (98, 0x8c20000000000820, 0x4000),
  (99, 0x800190000000000080210000, 0x88102000000000),
  (101, 0x40004420000000000000000, 0xa00000000000800200000000),
  (104, 0x40004009a00600892141856, 0x200040000000900240080000),
  (89, 0x8400000000000970, 0x4004000000004000),
  (28, 0x401002000000, 0x4040000),
  (33, 0x100082000011020109f6, 0x10000000000000200000000000000004000201),
  (39, 0x4080160401e6, 0x80004000),
  (56, 0x8400000000000820, 0x4002000000004000),
  (59, 0x18000000180, 0x80020000),
  (66, 0x18001000180, 0x800080000000),
  (109, 0x100082006199060109f6, 0x10000000000000000000000000800280004201),
  (110, 0x40000000008b4, 0x5000000000000000),
  (30, 0x9004000000000004, 0x4400),
  (31, 0x84000820, 0x40024000),
  (36, 0x9800000080000800, 0x40004400),
  (91, 0x1000c200d09302000852, 0x80000201),
  (111, 0x408000004080, 0x80020000),
  (112, 0x820700120010820, 0x0),
  (86, 0x601140010184, 0x0),
  (71, 0x10008200c091060149f6, 0x10000080000201),
  (113, 0x408100010000, 0x80020000),
  (115, 0x8200c011420109f4, 0x4000),
  (11, 0x8200d011440149d4, 0x10000080000000),
  (100, 0x200700322030820, 0x4000000000000000),
  (50, 0x10008200f00126430972, 0x100000000000000000000000000000c0000201),
  (60, 0x2400880426000984, 0x4006000040100000),
  (64, 0x820098050e404970, 0x2000000100000),
  (10, 0x100082004011060109f6, 0x10000000000000000000000000000000000201),
  (27, 0x1000a000b000000004a0, 0x10000080008000),
  (24, 0x40004180, 0x80020000),
  (25, 0x40004180, 0xa0000000),
  (34, 0x6600000066004000, 0x200000000000400000000200),
  (37, 0x104, 0x100000000),
  (52, 0x8000000000000970, 0x4004000000004000),
  (1, 0x14009e00000090140876, 0x10000000000000000040000000984640004201),
  (22, 0x82000001820109f6, 0x10000000000000000000000000000000000201)
]

private def stream1_0 : List Nat := [
  0x1a600204afc5ea356068001924d53bc0900012820023289008003690b8dd9f181180412820023288f8c003678050c9c717481302cad1f82bef981fa1736a19c19b2a2800860100011422442adc8301aa018006ce11418b2a510552058248647e0f5be677e2150bc180d50080007a0f61f534a69000da1b499775b0082a85d0b9035bb2252e900df6c051c6128200233c0c4dd79420e2f22119970010bcdbc03000d9db43692f08ac2cc2709410011c28284f22013727486d60100024a449b92311b4dc800368858895dfc020f078201c250ea1c6154230c30080042c850001e2c252e45c201050806a083d02a561094003678501141895484e001b3b690c6168be3ad000da0cbbad0461282014428404808c1e7bd0b0891254629386d197000da42a85d2ed078003686d2eb575855864895d680084eeb4003676d0da43185a2f65bc2c0552d309029823094101a7c1e28904c0901175a368cbbde86449589197,
  0x2dc5bc28423000d9c22831048521420006ceda43185a2de154b4c240a6158c1197000da1b4b2b00f0cccb8650cc15d12be31590154242e5e90bcb58ac000da41184a080508f041c7900c8f78700e26ac392840b8eec7a2940bca10001725a4a502905e508a10003672bc5801702a291070002863620a830a945280003c0790f8679f18006ce114189545e8001b49e12460b0171422c60c8f787157f0c0902fc2745ac003676d2554aa1502400c89d1ef0e30c17e123000d9db4369864f8de0a2b776049b50770f03d2012170bc1a8b741810a2b06203f5764809d2fc5ea3d4560005e8be07a92000057ca2020188001b3b6808a0c4aa32a2908ad5a0127e809014940040578562ee85a310560002464818e8c420845e068c40005f4b58521e8001b431462615071968188001b43690c213cbeb4b1a70718b2fc2084888bc0926ac798ea7715831095a3d158001f990424445e06b1d18648d8e32d1e8bc97d0d3,
  0x45a1c04298a1f40003e86a3b29e4000780f21f1169890e03e8003680421141d9b164ed3c2dc13592d343b87810a218f0a170e21aa1bbf326c475a70fa2707fe17b1b234afc5ea7e1944d13c97d15b0d8650006d24e87d12b1f4001693101b8d380013869c5f46e436632afc7d0fa0004d61a9174fc2948d2772b436da700069cd35a68006d2bf17c13a86e0009c0f96330d80036926a4ac9d20686a001b3b686d265d6b1b7868dd9d20584565f8d716c026049423ab6d4e81c70c41101c81c95a0400d1a7b2d3af04c2c8671b8a315a995352c502811d0f43b188c34000da1b49672e6b0e118610b6e4c2ca2b2fc6b83c012508eadb51ac71c3110b87207219df99ef2b41c41a32d026b48bec288663ed7d42c2710d00042f5f84e21980062cfcdf980023a3b18dc2f0010a97d3f326c4d08e91a22e9fa1600062cc688ec2a0008357c1385e4bcc7dc28000da49b92f5e48346b20d0001182183f2bd09400367,
  0x35a1c8650006d0da4bf3e10aaf84003676d0da41d9a085ef842a97e5925b0090115ac659ef0630b414dc984b05e0d192b293047bcf09512a42003905f10a1c5c82d382c4ec9c92524edc6178006d0da4b996784614c2c9750245f9f085b08e6d5f08006ceda1b48650cc15d619752e659c0905269e14602c13528c9cd8a863c21c41507035a674400727e70bc8e92769cc6c9c1375f10bc003676d24ea1ab9036654817c2f000da1b48ce33e048c297e0aa1742dbe136a6dc259a0000658d007833e001b43690cc15d6b2252ce0483c0790f81442a19f3128b4388ce000da1b4c340ca1982bad644a5ccb38520a308c7d0ca65417115bbf0f09e5168867e6338fd2b6024628650000f41c4d49a83c204e171fa000d9c18922508fd0a0326040410af0397a445cd8b271d62153031e54a1c49b1383b2bcc3592b4ee338681353f4c70beb4c1442921b0ce000d9dc70c40726c4ad0202800d196c283140007d279,
  0x7e64687625147036a160006d01847a011016bad6bad27e60e406c288665687dc2c5f44e0058006ce0c5421ae28016e13438000da42aba484e001b41545e868217c0b85c6d512b767c70153ca2b3de7861388610a1c5ddbc165aad95fc3726c3d0308f5268b49963f32704746411717a5118d8e77d6c710311e192c76028004fc2948d15a1cf0d18e27741c3686434c3fe320003692743b8ffc34000da4333ad85e001b3839076578aa02e2a8001b48570aae921240b000da42041c8041281183b340f7808a820ca15cda9b36ec179dda94504001b43ad7606d4d9b767488ad128780ee784f787010c1c5f59d75a81aa05b2c054a0943050504001f0b78054a0a058001ec3b8ff2fa268fac002f75f04f5f08006ceda42c85d2f0ec00036708e0bca89a0000d9db436919412820023804508d042f8385781a02e2c2ea89f8115ac0a9f08650af02cd99675865cc2db780bcd3df5c0559304d57bb47603703d314,
  0xc6188c1064000da1b48572fe6bd6f0126d4eac340675da11d5a83206c6c8ad05003ed3e098dc69cc508d9101d8939410006d0190bf42f0a26d8d903c0c8001b40130c8188db1af5ac0f01a038024568320006d0da42a85b2e6614003682e6b442b087304cb4320500786c8320006d05f8c285b194001b436984a32803a8231502e07c3b6ed015d4c2c0b4eed15a250f03213c8c8000da42c85d7530ec0036936e6d432c0f0006801e18a000d9e190610b63d02f3c159ab28bcb2c73c21842bbf08efcd6932d19011418a84244fd0a4140040410af3d222e3ad8f0f581ec70718c80010dcc50c45764d09c0f526c0ec8e9171903200040b36edda1c42c858001b3b686d2ea4cb9ae73c8ad128c46d4e39f73bf0f09e6193d207251c239a32b4cb442c33016468b81728581421443923a3687191e47031a1d1376330a89e8fb5f90b00031d5f04f61d0006d0921289051509061c8006d0c59898e3866001b42d7,
  0x654584150113e08a9b54033ce7ec0043283e79cf80006cea2c159422ac088e40002ba52815195000d9def1280440a0a894c0560d8ab14c000f7a10928000da61dba936c1687e0006d0da4038641f90bc942de0aa175129672e66d43505208ebb4320006d0da4b617e0ca144da9b20784a0003680270156496c1f86d41783c3621409417f35e048998fc000d9db43690b414d45b255a24cc400125a6ab442928000da1b48590cb08cdba825a222043adc65c4a0bf9af0244cdd5bde0d019c0f02232aad4d886906c3e5c82f92723f17d0fc0000f01c0342b44cc003690c6dfc944177bcaf80f0220246c5d58f90d019d7b9f06541c60b4141d2c74940001de3e57d1fb2663e4003676d0da42984705e0f2088105b8b44a3a8b390c94f7827068214af9953521a83d39082c4ec7712d272494843713f82a09427625000030053504a08003690aa1742e17480a001b436930a5b164b780c816432bb084604d41056,
  0x5d418d568005e2be4798f3000bed790f33f6001b4939278c74f80006d1008640460860fc2415f2ac091b7ba02d8b25d58726581482a1b4190001b3b686d303cc2c277530edd02c92e6b0c2d08810eefdd58f44f25d4ebb2d3461c407867576afc228315d4f48a0820798be97e0fb190001b3b6968e1382784d70a598260ac000da618b496962b0640647901202203e2ac01c5206675aea80982f2c2190003686d2b78d785544a59cb986a0a4bb4520006d2190c50a40badd8da864000d9db48fc81e6d42c8657605dce41690c108d569d8504290d893f0a0290003686d20e41d81e3f6511a786305104d9822b3ce7c1064030d41a5f1b711a82909e31d242445bd8a4000bed7d2f21a8350003692724b49ba0c418001b43136243b1b88006d0f991843283eab4003672987600893f2a256c158362c04fc003670540889f9e7056f8ca21e206c19d9513f00108a1006a5040004336a55a048fe0006d00e41d960,
  0x7265e9b8bcb23e4518f12246ac506e2a2000d9db485d6de094a801365ada9520801066b20a0006d0da6079852d8e8164b7811021dd59d70e419e0a01357acb4078652fe18c29c2669f04c6c8dc620c40003686d2328330515ac8b40787157f050003686d2ab4220481490502a85d2e659cdb053148001b4369740b2443bab3b01c833b850caec009abe1e67ec9e2ed5d218e0a0006d26d97506370a001b43690780bc999a0148169f61960261542e9682e614c520006d0ab57d9b536c615f63a059204c43b2d55a001b43690ba195d83a059204c4408757aaf807afb000d9db43690780bc9995201ecc02d3ec51604c2a85d2d05cc29aad000d9e08a8b2b40d0cb0006ceda1b498a190ab57d9b581e1642e8652eee816488810eead971d70e403c33abc34acc0ca9960441c4318390761a4a24161a8490909f0190000c28fc5f6001b436907c110243ee2ac091b7ba059221dd59d80e419d962bc1e67ec9e1b6,
  0x2ae12d5100036a5a0d885136e12425aed3ea100fe80007a0cc1e1572d0000da9b709700976926000e49d28a41904996f2174230961dba35b8320003676d21982d16932e14e010e83b049800367315045c782d0820d0a78e8000da5c93a5762f69df05a190001b3b690aa1742e16f42e168520006ceda1b486400c015958ac692d2c640a48043a01e02f08e4cc931402a408407ad60cc18c2d1ca0c8001b3b686d24cc1f044086310a80132d05b164ba0516a40d736a756220390590b415c2a3c158885df997377e03c339262443bd74bcc7e8c78930006ceda1b48550ba614b417358614d6b00f1dea91540795b020c401ac2d0001b50785b03bc003676d0da58803e088120218c4063050b62c9740da9d58880e4a88d9adb65a19c09aea3d05f9f60500d815c2a3c12e05b9f9bf424c4898f3cc85a3a18e8ef1a47fcfe9351d0001b3b686d2164329b451ea2ce50520a604c128505acac4a3a8554403c3d20c,
  0x78616432c11734141c306d12e239e22de3df008199ae190001cd3997340004d36a458f30002170de1b4d4ad311814116bc3000da1b49682fc1942b85150cef9cc9b264e8990b88c0d21bdd11a6458f0c443cb05008cf0a860007e97a3cb000da1b4bc12fc04809ba30b2cb44d36a458f0400367718f2d62ba33ae1b5cd2c70a0e8c0006b0fc75cd4897796001b48650ae144db3be44c85d9686f0268b1e18783c50b811bc100023c4d22d77c001b4b1481e6d42c86576004809c02718f78ec01e0da6c5c3050762001b42d80a26c41983c522c50003682fc6dc0904907b008ad1af068b60003690cc18c2d3ad0a708c099820ace18368975b8a88003686d3095e429135e1101f06675aea80982f2c2584003676d0da42a85d0b8614b3c052de5c80985a0a4a884789a104f5d168513fb094db2ed2d0104149493fa00212ac40006d4db9fd2d0124489ef3fa000522267441bc3486d0f47f595046790110db2ed,
  0x784499971b5110144d8833078a901802d2c8498000e85d2bb423388000d9c47882134ef8cd85112e498742e95da119c30006d00a4242891d0001b43697247f5b68e82d8b601f8660c616829a863a27601f8006ceda1b497f01ee701f8590cb0ecbd1770a0148e8a865bc0fc001b65b60fc369f407e001b418a73aa45b68006d00dc222915b000023043804744e88006ce1ac3786d450669e48710f6619430006d0da42a85d2e659c29a1744c1bc34bc93fa001b43693fa5b07417f01ea19ce2170de679e4bbf0aee916c1b51d0001b3b690b21961d97a65c6dc28097804e116f06b50c001b3b690cc18c2d0537526dc744023b01ac3786d334f25140690e2618740006d0da42a85d30a5ccb38532ea89807be365c7f4003676d0da5a384e09e134563ce7f0f41b69662dc5cc0b04c0a214ca29c92ea0801680f5daff04d85d760a4412b88392001b4369862d24640073fa584b62a22feec5bc3c150c04809bcc,
  0x10e205f02290c8001b3b686d21906400500c725a492607e5b11717f01ee71163145da23c4109a6d4e31e619b31e1642a3d107e001b3b69762bb432aef65b0080995571c0c5768006ceda1b497e026fbd58abd3185182c89b7081ad76b25056bb4002115bc1e044402322b7438b84000d9dc22c564a1403c02c2f479dbc41b5da5900faed000d9d6c3880900f9e9acf11e208cdb14000754fa06d59e001b49960b2e698a37879885c3586f458a9c2b856194b3c09a2c000d9ddfa260f0aed5383054e0016c3880904cc17b266d485c3586d0de7a1cd0006ceda4330630b414df6013718659cd3b170cf3de2c0236903c173780bec951707e45c0015f1d801e1ad5eb8479e0020102005c514e5045782000368973aeec40036832ce7548996000e20e883e32caf95880f738e680003c05e658cb0006d0f3d48b88000f80c62280fce18003676d0da42a85d0b859cc29730a6148ba80f70c85d1306b0da1bc34b88,
  0x6d2191bb0550ba172029732ce04429bdc1905d5d0968284499f29b15b8cb82886f0da6dc4d32a09212dc81e13ea3b87c130042e00fc8340c8000743c8588498abb6e3640a028be924c0001792624c001b3b686905c961b2b6cc6282382f6ca0089314707e6c5ee0517426dd6abed05009c499f5284001b384407d095e41506546c8248517c4498001b636b094640006d0da4b606424c5fc0917e7b819428ba177a320a10820c8001b43692d0320bf29171015c1c034362a24b81e12ca0a830bf119000047887724c9cb096836c50849ba23b21280f1e1284001b41ad5220e4aa14203c50800032508ed1da9f235a001b485a7b458551126000da1b4ac9656190bf8122fcf7032851190208db08610ec9cd68392a824d500230c8001b3b686d2628b404705e5f993a8136415c428022e059c4d05234c2054fbf185c320003671261fcce89a0006da12bf285c08c410006d0da4330630b414cc142f5a2eb02f811,
  0x7900e01a033364bb575a2a32a049ee3a13de7dc4288133a750003690aeeec2f0f45da001b3a2e5400440939e2ecb7205849046f6dc486872e6703faa2000da1ee3a15030b97a2eb2d6a8000049046785408006d0e95f2b2273cec8ea3a139a8b8ec849046784ea0005888b8001d93a60f5160006cef201a0333b274dc008c11c750ce8813a8001b4926714509d41570cc169d4a293f2000d79b60700d01995a2ae000e4c0284a7a8a10000fe210409a724c001b3b686d21982d3a92ee8a4b48521028c07c0006d0da43238a1f055c2a85d0b9014c29671904999583c31450809864000320d68007ca320099687444996e126000da0b296c3ea55cd793373a55c0015735a6d8ab80039300a129f23ea000f51d90d67c80003171c724003690b2195c5c2374804cb0ba335a001b42c9740eac39965000da1b4bdd1f0f70bf3bd0cada841157000d9db43690cc18c2d16f0aa5b0299820be8a5c58815a23e000368,
  0x5406284e876126e28c4b14022215c22c4052718038005b86d4c32cc6cc750c50813eee10003670700c0a83660000f4249ef598001661ad45c6295001124c509500006ceda0d698a38c0a5662dc022498c30740d0671660006ceef4c306a33467042986000f71d0bbd3f265c4284907a7bd66000052f2013156052001b399d356204fc8006cecbc7c038060540cb80086f0c07c0006ceda4fc8230cc18c2d3ad32ef68b48120223e02989d0ecf81f33293a8bb5ef19503c08c003670820d01694f3a8000ea09d0ec24d663bd62808c429af36cf201c0333de08c0022e64e08c251e1046001b4aa273c048089b72ec15d938006ce6a0d307d1026418a0006ceda42c8658765a4bb978848148088127c0f9848329598141769af32a0d00f3de598001b382e768a3422aed000d9db43693a816432ba82eef6840860460750001d41906d9cf22e104f71ec2a2046128f09d40010b97a1e1544001b3b68314751511af,
  0xc8001b3b686d2119a484e09e1345616664a5ccb71c90a61454e22801ef644299b08c001b3b686d2d1c3208f6ec594b63885b0de02403e08c659500590b403cc41f10e6118003686d21182cb8c59ee71cc00f0a05fce785f08c000231b30ac118003676d0da47e1e808c5ccb38532ea03ccd9880e01ccf885c11e651959ac0ee0bc99aa411e00047bc24488583488f000da0b99946566b02906907811d0c1ce0a2738003885b055cb2bc207c10dce0983e27c4003690ae155c42d84308a4b28480b41bc369573d0724f40006ceda0b99670a65d4db00f08c726011883367a438046000da1b48641f8cb8da80f540154ba9672e614c320006d0da4cb17f0b4a80003690b2195148fc000da5bb1650461907e1960b2168ab864000da47e0660c61691438c7623f0003676d0da4db17f0b219407b8c2f0af4098fc0003f1b6864001008e49f2046001b3b686d30c5eeb490c801c118550ba17202b762def942d1ad,
  0x3c0dfc4790f5fac386d013000da187afe1b423c003686d2118450974568942a856000d9db436932064c4a8883501f915a250aa118003676d0da43185a85e5bc048556fc648c987011c2150e813000da562029790c91518570aa024d7bad00e001b3b688080fc0380500ce28930461322584908f266190d3b492cc04cda9b66ec7260117f3d203c1094100c001b3b686d223c2c85d0caec192a2774e594bf96c4507243c09b01e140d7ac13645e82b3a40b00c994013074fd4a31f61b83a40fb0d462fd88490e4d08d471013000da4b396632c164b30006d0da42a85c2ea1f0b996701e148b719473a0f4a181d3ecba40f967000d9cae1520606500036705e0f0a916e000d9d5015701e726011412a47a40e966000da4330630b48a0998006d0da44b08f34e1542e85c0f83a0b39730a4ba41b8445120995408b0f0890478006d01f04dac30f8000b2b885b026c2403e3e623c003676d21382784d450598b7051,
  0x29ce5cd31a843e250a70006ce1fc4d0113381a90b3565b8e45b5044790778a70006ceda4330630b50bc0497b2de1602a8e958e1fc409a61d20003a0981d309199b515c2871171660fe205c02ae1d2001b40e92eaecd959e00280559a3aa2c0cd81621c2b24983f881790044a70e9000d9db48630b40640da8d2ea001b43697d478597120772874fbc070280547713b10a7514c9593221809cbb87da9d1ffbfa29c001b3b680da239f2b927d4ecc031787161807494612620493329022bb4ea166562538f11ef04ecd0e61cb66ccdd9d0dc1ae36c6d2604bc904898b54ce3a4001e13c5044b3800790108ac966000d9ccd18f0fa518003686d2fa80317f710cad489e10cc1b4473e50280559a38b3de181d516052ccd99b893438ce8409261b836c6b8ff8009791f91316a99c74800676bf88510f47e370003676d0da5f1bdd0ac18c2d42f0265ecb78090a4cd9a88556fc649683297d4cd1d988e0e022995ae6,
  0x7d4670390943c2b84f987773cb142c89400014828172378000de3ea1f86fcbb18a32c658003690c2855948650bc751cf17637c6e8de3d44e835d7f26821e6f00036847c8f471a7400035c52a324d0001491bc392100f51bc0006a0d331472e2044a1f9352024089f37910954922c000da0ee9e2392061e51cd3e6001b3b5166689d163a46a6d54f99a834cc51cb8811287e4c81e80d47a0003676d0da44987f13402618990338600350580c2d58b89dd3e6f99c92da42ab80ea0650bc0acd99f3000d9d70adc72e1a03f99c458001e442535e89c003683ae629162e01187cc0007d3d06a4f88113b2774f103d0600b4ad1e8000da0223c837a7c4003676d01f552aaf2660b0159c604c09d3c9e8000da5f186a0fa15e13a1839e001b48550ba17202b31654b09bb14e7d40500d19634c6a04a06a42c538003676d024c3f89a012f94ce0112e21a9f685142c6e5b502902e6fcb13ca04e7accb0006a2ccda9b55,
  0x43aed9b53b7772698003690aa1742e40532cdd90fbe57cc699f51a73c063dbe18f000d9db401402afa8b02882a609c1482b65ccacfb9203d024cd3811772a69340e31cac113510234e001de23a4d0001b43695d64ea1baf51ea7a0003686663217018a34c001b485d6a2cd8b93ea66816cc7be56f8780cb000052058f098f000d9cc799a0d4538003674303f02f2164245c443009332424003676d0538f40947d40500ab342c0ad0a9b3666e0b0159cd32cc51cb9a63f2205f30093206a4bf86a39ece9ff22c212c153a0e320a9044a0006d216432b027e03fc848ea4ac424003676d0da44987f135084049902fe574351cf066ce1ff1966748b13439243abadb506573c6580036856a9a182a741c641520a68000da1b48590cac09f82eb1fe3a9ce2581c89051e9054d00019d8d7458001b40fc43e5d9c901143ada8cb0006ceda1160930fe268c819c0121a8e797f3005c4de09479109549094000d9db4996,
  0xe944733a3de8b019a7465aa9400368724f996721d126da87c39e548001b485784e644c88007d4785490006d0f22129cd472001f51a6000d9db436934cfa92f3c002acd0a996066e0b0e6bc865c36cc8a1f0b2180bb991000da1f33926567dd0ea6a10a35c811ef3228c8809cf4cecb05c060474644003686d28e50f8597608721080924c204e915d2fe2d5353b92043751c0db00025dd288e6748b06e0db1fe9811f8b521c99c5a8006d0e49f32e7460cac4809e4d435c8130f4703906ebff7608e51c8006ce0680c01c2a6a24003676d0da5f525e780054d31532c00b0e6bc865ca250f8590c05dcd30006d0da5c93e63ee875959d410cda9351207727bc540de14a2988092d4620791d9804ce2a8300b853c3d808a7a5344dd448006d0c11830e44d4001b41bd5c2f212f0006ceda1b481402afa8031532c00b0e6bc865c6990f859760872109260fe204e93b81ae36d8325e17869800368724f99959f7,
  0x6d269944a39524f000ab342a65819b337058644e69c604e399970b30ca87df2be643acacfb8856d49a81a1023deee480a684ce3945c29e1bc2cc003676d236d780b30b2180bb8b3000da1f2a1f43acac9009010eda9350ee3de7dddc9012042cd338b3000d9db48b81bc298540b32ec8ed188f634e394088aa1784dd3997846e9e8970cb4fa2cc0023a4642e05c0006ceda50f0e6724e944733a3de8b019a4a0c2600bb8090b23292e8e6000da1b49733a49742ca4a24c2045aa4a000d9db43023363fc852af4644148724a4a83912500076f0e4722af000da152b2d60a41471a414ba001b3b6800cbad0ea1a656004498850fa8e4f7946346cb040bb90c2b9ddc23221c43d33a38170399b81781cc001b486543c184be98065817804aa44361f4352a857ece91630555cf9c758b31ce9749321e000fedfeaae000ae07c2a8000e484f2b81f0a90003676d05c0b985e548f510f2a51261fd0e885336480f421e,
  0x6588fdbabe125e4749d1374fa090003681c69d12090543c001f3086357060f70006ceda1b4adc44acb9dd06a3d00a95d2b40647b84312e0b21949cbb02de3dc9b99672cc4d190e42209018d0b134e0009391d6366580036872cc4d390ba322000731bf2ec4b87498f25c001b41252248c5270da31e001b43692743996997626e3a489125482c6c6d11d6e84b80041062c3a40036804acb93a10548238c722421cc000048115b2394003676d0da4599a65123951cbc0524054b0153058bb19839274a0250b8657602cc003686d21542e85c34c658b905b43ef95f32ec80e394003686d2d45998b331437913ae13c278a138db7240901421d35e6b95136a0cae78598006d21542e85c35a5c82d8de000da17039274a2916f22737a785420b3000da4748941301d0c78b3666d45139e15c309c6598a1b67881202835ec98d72f46d4195cf094000da4dd0590caec0dc009062a286d8006d06e4de824196001b3b68,
  0xd9db48590cb0700316f8625ddd803b6a0cc8318600127bc4a24a5960a8432ba2a2f84171391dca557d1fe2689380036750ea141724a000da1b485784e6dc6432e0b2ec0ddc1d012cc0bfa4224ec4c7210b48032000368624c5c72242000d9db4369656671762c434e1542e85c80add86f2253725bd9527465c7503d0452407dcf412f260200201080960f6054162ac5448910c2749f0d38006d0da4dea2b50869c2bc27816cb9dd04025a908644296e47b91fb1634e001b4369272165d841c3770741902e47e52589a3a1c82c52024200049dd78e462e8fc003966b08c93b105474001b3b686d26e51287a3dc69c120590caec0bb96f5d61001541c574f847b937272659cb3134644148823c6342c4d38006d0da41231647d02882a411b45d0bb0400544220e32c23af849d137636090002a873caec901e82ec001b42315d649cba0006d0da50f0240025d97632d2e8024891974821001518f24b070588da,
  0x18c0015d2b48543d8608006d2b48be9806584dc049545e8cbd5b4372749c88e9341a4c6c5ea7e2350d0ad0a9000da018a4147a2a854b1e6383558e907568bdc22831000d9db4369182629a828408abd018b5164c6b8049483dc194bf9715b23682f2741c68dcd99060620017c0c60c24f5f097223c4e18eb191823040017d300cb1691340124e0aa32f56c9c88d8d218c4585ea06636324630004fc468ad0e749d024769ff18c001b3b686d21643296f7605dcd70090c2a10bfa4a368974172767a44581c8da1c8545ac34c23c2d88d236470319271f026e8017913d4e42d80036946441487a3c46c2c45b1396f29cc5b00049cbe05b13427a4e13f8b6000da18991a8729d80011b23cc65390006d0da52eb131b4d611934c20a43d1e0ae46c99c9caf840c4d12e8004007f89a267000da48d4390403691c3586982f46323649c4e503a00268974002775f04d127000080129271ba65a6f8152ba658f85f59be,
  0x484dc329397607487b98f32cc69cb232220090003686d22d864024192f8430865272ec09b9d25f43dc9e99672c8c88831a636c64638b6000d9db4369774cb9771e80b21949ca3f2de90989b964644dc84110478c68588c8000da46b8b665cbb832bb04843745b0006ceda1b48c97c2184193316a0cc8599705585454a9370621c40c05e5d6bb05b12714a8e05b00046444054c3365a2d800369272ec18d0dd7f42a4003686d2d4599b48696d4d9ab5566ed59abb390cee943422c72e69cc50de45689c642250f47b8189b6660195d8009062001b4369062cba079bf0810702c8657600ecdd80905c5fca4a422108f11e90b062001b49be1922d9969ba15a0c49b8c608a2a4188006d10cdf99730c22b4003676d0da45491d47a904829ae2750dd8d8bd15ac649e8d22fa6009a0094fc5408d1c98682a4002d22e4184648006d0da4548612e45cc9b8da1c6319a642a08a35860a014e44f4548005e6ad9790fb,
  0xda1b482e058725d72902924782bc27398cb9dd03d25abb9d813983a8111fb5872c478003686d308d719c40b21e8290e55a4fcc8b11d5dccb4683af2ed0d4cb13826ebe08f0001b438dac0f6412821030d01a0001b49371ecc687b00032e0f48b0006ce52ca402e20e0005b02e29252c190e7000d9ca41470642d8003686d2bb19839274a0250b8657602a4003676d0da4738f74220c8f795b2a21c43808605c0b1cba1711816432b2b3ee5dd0c07216c0906b8a9048001b39532c00b07b8006ceda1b48680cee955d22b44a6a1962b46561e8191ee2a20b0170b61ce35c54b2e7747a0770cd6268c87211262adcc32bb01ba39c0036924e8fc3293a778658890cd4e0334003686d2325f08613140cd98b506645ccb82ac52a525581371661c44605e1dabad1918f220415258a9152000540a54703b4003676d2091973ba3d04b82c8652725bcc7a3f26ec69cb23222039c0012e190001b4369192f84309d4,
  0x15c001b38d61eefa8108241ce53cab02c048001b3b686d247995a2b220091a93556acd5c3432c0a4151bc14765cee8191ef2a21c44302e0587a1212ee52aa4d1f9087604e4de31372c3757d12d6b08e9038ba1a24c93c024000da1b49bd0480c82bc273de56d973ba37e1c5211e80b2ec06e927626e587224015c2c5be824000da5c93a542ed582c865760d54a3c1d6a4e2c123a423c001b43693a8cad159f723c1c843b52658d54290546f0d58e914765cee83383d59863d498710a08fe053964644e48837a63444000368398e04a38006d0da4ea1bd4567dc1203310e15e139ef65cee83892d3d09091fb72210e59193162204e53d37a23c001b3b686d205c0abea20e39db71bd64cd49aab566ae19dd286872e4794594828e1641e8d67cc7b8c987a1ac001b3b682a0730048543005200036728ecb5774337483249737823ac90be9800f4024a803a32d0d5d78d01c6aed8d1201ac358003692704dd7c12e,
  0x2724945d9fe4f04c8438006ceda1b481702ca24a38ae1ee0c8109ef2b6544f081171a0b01741d0e0cacfba295d68aa0b12010e1c91f9081ba4ec96ad37041809c8c731e2ed4aa935f4c7d3c0f52649ed038e41624a92002c000da15e15d7da0c8c932a11c2143821d3c0d49aa0ae000d9db4369062a24d30ae58841c73b2e0426f5489cc516c98f08530800b8e4c1d78a5599481171a12c43b2d2409091f9392764b49231f4084a8188006d0534a52a37db0c95e1a134ae2d7584b10c0ea1115f084ee97741715c001b4351848ccda98316aa978deb561ce19ccab2a0640c400031512a8ca53ed5780ecd084865500c1880058841cdd83b05c524188006ceda1b48b3062a2454ac40481542e85c80add8b916f15ca20109b96a4149aab560ce1a169024000d9c0b8161ee2b8a79560582b8003676d0da4190212e4cb9f29ef2b654595a250e21c00882c241018f442b5a84bc980e30a44e9899bf21a49c8927c,
  0x6ceda43185a2de3b80036910c0a068a1b42e1ec3b866420358003676d216432bb02df08031877422344003696a469944b546aad58160550b829211972724272040830b416c291093060b00036905108c2c85a77e844160006ceda42bc27430b844e07b3c4858ea18a0b2ec0bbc11840149c7828000d4599b5366a01daab376ac0a21282905801c000c7050c89bb028000da1b48863c4628ea0cb5c06f41995a3a6230471a90230bd0b86576031c0036872422d0e886000d9c3486c0dc640188006d21561382879001d9307700e001b4369372c90c50770d26e8ec3380bae490e82c000d9d6e2e10dc1b03419c050001b3b690490bc330630b4024b797b0ab09c1882965c0b16e1b7666d45d28270500a970b83376558b11600d10760b011065060d0abc24e420d888605cb4c3029517421c9cb951dc4ec9698a1767f93c1320480017baf81a483d07132174000858e44802cc003686d2cad971202763b896b95,
  0x1da8b336b4cd463b3767001c003676d2a240385784ed050c33f1381ed0b0597605dc04860050724088d63966ec25b523b8d55ab007000da0f39d404874825828000da4038156a80519a0d66a4cdc54b380cc18e17886674ca804a2c112564122bc420c0c3e9e7602414038006d0da403b526aad58098a90b50bc29ba7012788ea02438805c038002b257419824000d9db4369392044ee817106788209c40a61490b9770b204c003671ee544a7832022001b436937a32cdc8172b60c8198f71521983185a85eca9d38091127895e2100ea01c003686d2019a833200200a1881312809018807512045f50a90cc18e178ee01215613a181390c8c92a38401c41481728e56c14032668ca99b08911c874010006ceda1b48d645c0b0688550ba172028a43725c841bd702e16c089bf392f28a7811000054108f71ac001b436934c6f4738171ee0c8ad88b1ac15e13a180ea1c5560d10003b908bbf11634445800
]

private def stream1_1 : List Nat := [
  0xb285dc936a3bc8441c36f156001b3b6951a171089676d4434003686d26e42ac274226edb505942e424003690cc18c6397585e860f0c1d210001a8b336b4cd5ae33e66ed799c35f5be344003676d22a6178660c6168638092f68620d0d167c05c0b162156098558003cce490b0280c03440008618e001b43696bacfc0b801576cc15d35b684574b100a0c616843343074090e5a180dc278f0a1657cd519a05d7c8d499ba1a432ce83f22c4bec19808ab156001b40750e4f097586e000d9db400774a1a43606e128894ce3416b41a144b3f3b62a46b007000d9db486c0dc18c2d2c7128001b436900e1542e85c12885dc909c106f5d12809686cc1a11c90228b8f50220960a8ee9ba680d59a935500e001b486610c8610b09c1280003105f304218003686d201d170865bcd4599b5a67c168dcba7314760038006ceda5448a90cc18c2d42f0585edd380910c1883021610c000141820f617d0c086000094a382c,
  0x6d076cf006a0946a97587a25a001b406883ab5cd0aeb6d41282004b5b257d774330c2ebc9391a1b48e07a8006ceda1b485d7605dd15b6a2cf0757584a096aec901395f43d478a0324a160dcb526aad5dac0da72cebc2c00047e6edcb3526b0d55ab925000da1b4b51666d699f1b93706282c9ba23c001b3b686d21983185a85e31dd51cb2f60242282105412dc19e13761a20eb51343059449ee24849d95aee7744ec9cb1f5f4330950d54060a8003692242a598289314025a8b336b4cf8dd065760448003686d21983185a85e2180490d6a2ccdad33567ccdcdc9b8216b7d7086a090af0890006d0ce60e8674590587023d47842c858006d05d544ab721a440f00150290855e160048bac3502613c79c868006d01a20eaba5d6108ad15f074440003ba65c4340ac21578090f409e82ebb886800706785972b90d1074f41a157812cf74175dc434003691a2a24559c90228b86b017210425a93556ac7840d90d,
  0x2ac0a8003686a2d699f0d123c86912ae30d00bce4c2f3ce025b51a105e001b4369512cc415002122cf4549e60cd0bcbab3f02e025a095d2c4af1bf03a446bac298754340a8003693920440b9db080d582d355212d48488000542a4f30942ea05cf02ba0d00a8001c902205c1502a00025c4889b350160003685c676e13b56376d55a9040000d9db436974a76d7186772e1a02b85584e670361a311a8a9758880966ad180090541642d1bf300148150006ce5dcdd852054001b3b686d201c55ba522472408c2523c0a94481502ecac2c0591ea15cdca250a2150352cd5ae6a84680924e7843399c5a46ac2e0802fafcc20007000bd025127000da47c2bb08049c900eb86a4bc9b99664282878840000d9db436925a1a07a86734667038aeb35612825880576bb99692084f0cc979b975ed486d3556aed6102a021e23d4003676d0da42c0573721442a1790b0001b3b690b04b47a9782f81702c0001ea0247a800,
  0x26ebf1048f00ec0003421878a184340006d0245c4b43126868f009d266bacfc8540a2024c0891000da03a0730ecf7111933012a74120610c0148df893000d9db402f3c2b81c489d128675758090a8a74488006ceda1b4909122e95c88ab0601983185a2ea31d63bd67162604705d126f24efaab0fa0e8ee1cc0660c0003686d27182ab5b39ad781ab5f3b8768198302b40c0003676d0da47a8ab3b6d7daf35b38c18c2d17558ee24848006ce0bced86a334670cc0851ea001b4369122e49d28ab3c4774168302b47841989813a4cce31cd0aa244003681222aced9dd6be065af1e0712d6c4e93338c244003686d21d03b13338c15e13a18156000179db3ba1a40c9e1122001b38740d0670178006ceda1b49c9023094eeb2502e1d83a0593d4670258686acd55a91b937f09c150006d0da403be30b00a817b34028a240a8d666c580f30a904ecfc3342f682bac04a1a0eaaf00380005ea241522e3cc0980b825,
  0xcd0bc432f00121d55e02a000d9db4b300125f032aef066750891ed574efc978000e41d5599120007b4d53bf126001b3b686d26e40a8141ac54ce30190cd0bc430098420915e15938a1d4390605e0ba01a876000da1b482a02e0581815b2c4bb01d06685ebac048750e269415000392044180006ceda1b4ae33720540a0d62a6ca8e30190e019a178098426957587d054001b3b686d201dee926060a24150156a8cd00a0d66a4cdca9876032274499c667ed087821a432e442ca1b00e001a186a0d2ae8780006d215449ba47ca8702c893000da43185a10c8704e8006d0da42aba443a871b505943e24c003676d0da59519c0b818c3521d39ada8199e51220019c02f0ec001b3b686a2d6868ba505e8683519a33866042830000d9d4482a060cfc0b017682d08b115b07409848b910ec788f08241302740499d054001b3b690e8f7017876662d409999c012d58ec95953a091aa8320d0d49952b50ca6fc63138,
  0x24c0a90d2ec0cd0bd75c32054001b3b690b2174b48b2000e483f18943662c3b82a000d9db492677ab01b504e0b2d090d8f003a001b3b686d2d419900100ed1c2704f09aa24bd84c0544bc933dd13ac9563a19438065c70980c2718c10172b65895d03a04c1f4352bb3c24c80eb9211ca596302d0bc5f00495953835c9d3020baa7982a7416437d30007000da06b9021ba9452d0e41ae0009bb021c82c53093a000da11ea4120a4dc003686567a090132000da1b492f02e0581815b2c40e813130724161d29320cd0bc63af043eb85974320c00509b9d265435c6e9022022392825514c4bc0030660237c9b8006ceda5980092f819577a26066750b181d3c21ec3baaa264001b43695d819a17876012af0980006ceda1b49b902a0506b15338c0643342f10c02610824578564e28760c0e482c1c30500d43eaf025e001b421a5d61f43b0006ce0a89307458e0a800369054161c907602e058181622b60981392f,
  0x12e1b5a294960e3fc852ff48e920600c0000da1b4aec660719c93a502c05d9fa262b6589a105d04cd15089cd2920c819b0b65478844be81fc3b4a500068c360a48006ceda1b493b7c61e0e4c258040446b3252805202e0502ee7002a03351e78a193925d61e0003676d0a34bd8450a4150f09d2106104f1148000da1b487838c18c3c00002c05d9f8f06844ec003672f6150be07803206d46878000d9db44320f0624c387e5d6bb2108c754286036078000d9db4926714ef5ee9426d4c940c8781ba198318c74524bc003676d0da4e30172b65881d026172170281cd2eeb18190330a82151497856a3189c2fc5f43ec6e8006ceda0bda200a4150e917c5d6239d2bf01c0c1c7f90a48e9205c8c04a82e4003686d21e03baa13160543d2ba1e01a9a133f38c198318c74301e0003676d21302797b054001b3b686d22c9918d602a050a996003256c1d02a09c168e333f03ad09760f072486c0e8006ceda1b4ac0,
  0xa8cbce90ea294c012d8fe132001b42241302655098e574050052980a41514b29a5d675037b2d68a525850ea294c012d8fe12a001b422544ce483c0006ceda41512f0f0254e4c258040446b32502e76dd33a50fc520c585c02604c003676d0da44a85c0c6140e697744a719980520a8e940b01767e5e0ad9626840c813b452a6748a4b0b1d852921a4c21c254000ff2148e0a50006ceda1b497b0a4150a814a3085d44315b2c40e8e914b3a8161959e65d688d9fb7e110f984ab4231261cf62ba11a1b1a2949612368a6a535fa3b42ea5c65a38c4a80021c43d2aa381d853400367296534e51cb29e0dca58006cec94a594b000da11294a74c5280036802e798e239208279ca80006d0588ad83a29a749959e64460b59f8267ccd097732e82e48036345292c24720da5fe534003686d2f943f05d31262ce6089064ca8a68006ceda0c3a206d4225508150285894b02d3cecfc133425dc3020bb2b77452c00368,
  0x6d28943c39274a1602c85d0ca2c960b252ee844e48190a4375e28713342a0003676d0da5c53dd0e8f70399262660bca11c667e0580b9622b609c131ea12a13827ac712a001b436968438da281d292e49b5095656c25119f85d67ac6d02d064ca82e2fd1e84388785e46a95c760a853c9d04a8006d21642eb9b1c6001b3b686d2075c936a656c25119f85d67ac6d0520a20c8c0a982f217200afd6e043c7625712a001b436942c8902e1cd0640cd5a8c6270bf17d0fb03a001b3b686d20740984e0b21684a93b7c6718e4c258040446b29f28049871b926d50320422b08206db78130007890b8380d2784718006ceda1b487824cf75deb8a310da8a11c602c05d9f9622b6d08138263d42542e05039a0c8199e25dccb4053a56564c975899130314700df18c4e190afa1f6254002a83f2260628006d0c25850e3132001b3b4501452497b0a7fa264c00eb4b43a8628a833a9804c00a0003fc7f25b25e001b4052,
  0x6ceda1b48700ce5203c1b95c618c0a015724a34e295b066295549a3112454000750e452d8510c22a8f131a6214a294000d81be3812d14b0001c00b9622b609c132f00ea68c4489c552bb819948000d9db42c70e06683aa290b0b8d7581704e588540006ceda1b480d0b0cad71a2567e0580b8660c6169d6b422c40c0ad97b04ebac38c1d0ea668d28836fed14a4b0904a3682e86078c51ce92fd29a03400099448cb445033552094003676d0da4540dd0cc18c2d0862ea5eca58600baf15e380d5c6ca80b94706456c068006ceda1b48670e81c0a41a5346165d83c41125dc3199e64c1803f32b5c60159f81602e095a115b65cd141900d292a59848da29abf4068006ceda0a5bad7ca5ec932245c620c0bc1d5741a0a58006d219ca40664308584f14b00019c3821634620ca40006ceda1b487844a1642e865164e943f177422149cb88978a6a86e8006ceda4540660c616863a204521c03a99a150001b3b68,
  0x280194dc8330a2150bc98109c27c41b6a2648ac0db6f03600196aee86685c7586a0d2b484f89f0000cc1a0382b40cc000950360e09120d56ac786313813e00099095000d9db43692847189d84e09eb1c498006ceda1b48740e019c4504e09e0a8bd8b212a0c8499c6372358450006ceda00b0172c40c0ad82704cbb1982ef0661f8ea14f126e5c890750e4689948890c25a87494b2188f1220a613ef7c498006ceda163ac664a668cd8250321d4392ec38ccc0d139202e225779623320b41314b652185148e90bc430b6a446183a85ba6612a001b3b686d24ed099c604a358191b942e144280590baec0bdbc48310683408a00020c401a2064001b39423341d4128006ceda1b489501adac2704f6940a8590780cceb4ba8c71505a8a687022a1604532b5c605cb10302b609cf62eb0640cc3ac1d5326944e41504a3606f8e06989d4790fd1f69b8068006ceda19522402820c402833725115902605a6fca6800,
  0x826d3c1c9c20a0ca81b15b2b407c3c8000760e4b015e03e0e4003686d204daf86a0d21b4d19aa10a235de81b4566282e9c76de11410aa1074001b41c6316b8ddec258041e5159eb31c0cc4ab6f06c06c003676d0da409b8a0f0895728590ba194593a5719096010302ee148eb9b408204c003686d206c0998a0b21741d42504650912926026001b3ae535eef49336a64a7701582706c578b001f074000af96203e09c0036838cb8e12823036001b407824c508e31c731404c003676d0da54481301af8c0d8660c6169d697518e5ec58b9758eca83d07e0fe051e72eb2890081383a372568ad852098108ea230430571f306921b055772f882e034000740e019c58c324302c8150b1000d9db4148864860151b92d45a40a0151acdbcad8241502c40036811452c4fa3d4788f8588a80004047f25513e000758ec62e228003674526683a883000d9db4369114e5c3d0930fe1f97632b393096010111acbac0b941,
  0x6d0da44005d4542159504436e59ce442106c038003685d60242483d09656c048006d0da404b6a3d88a82eb6f36a0dc048006ceda1b48800ba1820ba2a3882159500e06a108ac80982a5a53692c254be4048006ce040071672f84801081466608881836242d1d403322b30380900e000cb5771c51d4c552491c1000016240236e1e40001b3140e9c51e713c2404e1a3074001b42297164990d1e70a62011803a000da171ba5724f95c5860714710ec1d4036001b383a026d0da206a0d2e94a49a3354670c698e11a4983cc023928b95101b3142c6078210407d99508056a3189c2fa5f83ec098006d0a84f10456d4dbd158b1000d9db436903625575b6a08a19458b2a0667502e1403883d02f0da0a81850f81b000fccc08eb244411300da00006e07b6a16278996a74866410588006ceda1b48510a860569179012170c6a2b6d4fccf132d208086074282442c4003686d27199818a36c17432bb01646bdb88da,
  0x22e4d13927e1a4178003680a90ddf997d2684748d1174fc3489b272490104003676d0da41d2eb656ca83285c1208ac208336d4578e21405163d1fa05e13cee81c05418692dcb3fd070001b410424445d1ea3e81a30d8e8c3000da02f03808a60148aca45a3a4428d3070000309807e62788211757648869a3e162bcc9a92b4ee278001382529dd7e135162000900eb244c789c0f126c82c4f00012103c480006d0ca9690210a86e44e0006d0da42e03a456da99688d120000632b6270094468006ce084228952820e8002fc5f43ec128006ceda1b49c6660628db0590ba195d80b22ee6bdb88520241419503b06c46cad24748843c500b046404c001b222890d232451600480000e020e28388dd04a038003683ea50912926020001b41c65caa24c538a24c0bc399b61c6038003676d0da4098660c616a178860f25ec1d3430d2fb5a23a5316638c69a32922352122924c024c500e6d48a82eb6f36a11004800,
  0x7141c6190830647900d9e7078024003686d21a1c5a1845219c4a12682cca870030088628db9b50ba2c9151c86d40da0b9e71e108409b4f82628c50a44060001b3b686d21699e359690d2dae2e3656861758056bc0381800906e440f61216d42020b85d164181459c408411cab31e8240e0539033e0c746612a4080c00011c23291c23800832be57b0d5070001b433c65c6d4028b20c0b41f34177744841b0132b30557d31e3e03905f248060000920223e0c757d0cc2548100980009212c7800e000d9db436901cd0da20690d419dd29493466a8ce0710fe04c184258047241c04781e02d952d20421141d8612b4b40483e66261788d859164911a78a082602c0011d23491c480006d0068dd40a5a6d21a5b4f0a904d6a0ea622c485105e000da1b485c456da805859164140e003b73e234058006ceda19688d0421141d9442826e89715a08214197a8c04a02c2f13d4e49218991a016001f99802fadc48e91a,
  0x12c001f1bed716f243d87b000d9db436906e0f02c85d0caec1489770c0a5c1abc138c1082f8833cee2893228420c944b87410aec4c43f02961fc298e14a89605d883000f8cebbce38220d6407779262de28830001e83f39c11852df807f0a63852a25817620c0024448e4283f80057c3a92c2591c22fc5ea4f0bc0006c8ff48814c0006d0de1ac99a207921ec2100038ab91e72db0d21bde483c000d9db43690b818cbf96c38c03c281c9804e701b8590ca5e4301d2086080a0837000d9d723e306085d6db8a24cf38cd9e93101c01b8000d41a4d5030000d9db43693a80cca1b6d52e1742e00d0b6718ac05a0a603cb500d0008511786d036001b3b693930081082038253c059c30b40542da1742ce284b1d601a0003786d0d6f24f1869016001b3b686d2035a3b48696d719f35e680d0804be30b0f7571a253141983185a18e5ec3c9e77cc88c301c536a110048006ceda40480b0cc18c2d0c785e5ec3c830,
  0x18c0003f8d9826d3c1381f06c5586180038270ce48be3ceb883989831a2f8003440d21a8a498d0fe19c398d91a904c9e34f03eaf0798be0001101f0482ac70c1a83e000da40d03738a1645e80012ce484b0006d2d1c2704f06e29c003676d0da44905c0c65b0bf85001e28dce0960b2b90e38307c63110b84524c7d0cd88e12c001b38962f25e9678610766c0d928c05c2580002b7a428c0035f06028800367034061e91f464ae6493096000249721c5034b6c37869792248003676d21642e86506e5ddae0606bc20c4906d0d6880490006ce248e0a8b0761101b15c3aeec407b7e444248001c9056760eab8a24c249ce2dd45075c07874090574ee01e124001af86d0d60c11407a1060000d0183820dc003676d0da595b9201ad1c2704f79c7040c96405adbcbb96c0980340000d06e20c4b03c01a001b3b686d21642e8651641ecbb860388258318502fe5e807896000da1b485d78279ce338a084e2dcd896,
  0x6881e8a4b710240300036731a6204206c3b00ac003676d00600d01c2ac545f702238eb92013e30ee638d61a40e41cc388706581482a2d56e24508023346a3b05f9227f48ede6821044001b3b686d216432bb02f4a399286124cb4512888726638d241d0e41c1b882122840119a351603b05fa4c7f44459031e2720880013827abc4108006ceda1b48bd690d2da03420c0b6d96ae438a0c0350696881101d87a3466b0c694936a1c03981f0b471d6b1c901e5480f8006ceda1b48362d86e82d82136c1982f9b30565441101f36807c003676d2144ad04506c6d83305f0c46d14a82b2a250011036000d9db40a00340040128c2a2d1d9eb590a207d9f0925aad3e098d96229247505100072415aef186188500006ceda1b48590ba194590cc5925dc302d107c220eb8be0760d8633ee2b807c079e269e510bf8728260ac6c8d864a9112386c140284578b0230e098eaf8638354300003906b8660002b46d01b1c8,
  0xda25c0421668a1982d06229272829b0a0880ec003685dea704c07401003cc7008000da1e082d5363a8a530060ee283f2ef03617c220006ce5a4bb8542f00ac218006ceda1b48590ba195d80b23945dc290432fe03deab9c0761b435a20076001a29490a6c2c9338a440855b603b0760002134529214c3f843444f097f0896eebf42180003ee701d8720e6f24cf2bc1123ccfd93c086001b3989316630440890566213225c24c2993283b000fe87502b000951318c20440007080f6fc9617fbfa0be2ec7505e4a81cc4618c03e001b436901a6285389603eda9f32c95a21742e36f0b62f4221b501a001b3b686d2d640f85c0c65b16497f0a003c518226b8d01af34205671d96ae45b6310e484a7c61a45106a08a0d8c71ac0f4cb039867090fccda95504a3b071138636bc87d81f000d9c2a05284c6d0a084306c001b3b686d216432bb02ee14968888019008e4c263685042182b000da00602b758b7912830,
  0x58c10c1d88805a001b3b6864aa3145a9724cc2dcc8ec1c4991fd37b21c43d2284c000360828e046212800307610428218006ce621c38250e20ec0036868a5154b9490760b44d99e110bf90aa2121e4288107149890d2e0bb05a00016b8705a0007fa4360e4389337b6163b01d8000869612b0bc2268d4168006d0da41db6b09cd28222ea65a1b44b88e010bb83305f194188e505b0985b00082d436360830e00e8d302884a1843845ba53576224008006ce005e499a0ee1f8cf001000d9c0b177658004168d820c381a60510943845bb9c5769484485b00093d2690a0a20002f82d03006402ae461414c3fbce1d4d30251d0184384132bb130225ef82d0009698c2547144c49f0b44d69b1380cf094001b43690fa1743305f030064028015d6095e713e262dbd751d00903608314b08ae715d8aa4a4224008000a61fc22b4c16e309388480009612d0ea08a001b3b690ba2c8bb84c088001b4b422760ed7532d,
  0x3054407ac902eda8f29cf02ccb15340224caf0fd8f3278bbd7506301200044885344634d187202e001b3b686d21dce79ac31a6a8d1aa6103075fc88572818c2817f6e24008f91446805800369724034059e512e2390b218424165c50503ce72a0100f000da148bce656e48068093cb008368973ce861c5009000d9c511cf0fc230cd00d000da40480b6be7944b88e42c8482c850394024001c90325901a8093ca79c3689771486004800144fe4048006d00240280d67c0599f8177dc590a295b2c4cade71d404007813001724004003676d0da40085c09e18cb62916844ecbf85001ee701685965a899c51260980ec7a05265826c37a1657e620128080e64d89a1384de004003680761b437b2c0a8a6c2530a1d40adfb83b000d14a4b0a0760ec001ea3d225c260006ce0ec2a32c136aed5f9881303a839bf74ae969fe8bf076001b429b42a0ac3992f076001b39772f4150290ca0941301686d0de1accf021,
  0x3676d20099eb590060100380109a15c2ab41748d69adb3f6bc02402a8901a0600d4023ccf74931090280780a9532b606400800038d95b181c000d9db4b606c2d89b200267ad640180400e004268570aad05d235a6b6cfdaf00900aa2406818035008f33dd24c4240a01e02a54cad819038001b3b686d2badc51e6392b106b1cb3b61642d0750e28acd199a6d41b10b81a000d9db43e339ed7dc98a23461e975a2a804215b519c24cbb21797557508425aa1220ee977417030001b3b69724035d2bd60b08602c8b27145dc2901680479cea04907a568068006d0730e903506872cf382e02c001b3b686d25f8b636d012a240e01a
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1053, 0x800000009004, 0x1000000000),
  (940, 0x400000004100, 0x800000000000),
  (881, 0x401100000000, 0x10000000000450100201),
  (616, 0xc400000000000000000, 0x4004000000000000),
  (1025, 0x442, 0xc0000000),
  (1032, 0x40004420000000000000000, 0x480000000000404000000000),
  (1036, 0x40004426200000062000000, 0x80000000000404000000000),
  (243, 0x5000000852, 0x8000000000),
  (195, 0x44004c2, 0x80000000),
  (287, 0x40000002600000026000000, 0x2200),
  (290, 0x2600000066084110, 0x2400000000200),
  (362, 0x26000000660241d2, 0x400080000200),
  (755, 0x40004100, 0x84000000),
  (994, 0x850, 0x2004000000000000),
  (659, 0x2520210824, 0x8040000000),
  (643, 0x104, 0x84100000),
  (1058, 0xc00000124, 0x200000000),
  (1060, 0x1c0, 0xa0000000),
  (1065, 0x110010009100900000000000, 0x81000000),
  (1010, 0x80009a00980000000000, 0x0),
  (1076, 0x4420000, 0x400000000000404200000000),
  (1077, 0x9000900000000000000, 0x200000000000210000002800),
  (1078, 0x200000006400000064000000, 0x400000000000),
  (844, 0x40000000000000000000000000000000000000, 0x10000000000000000100010000000000000000),
  (845, 0x1000900090000000100, 0x10000000000000001),
  (632, 0x2000000060010000, 0x804000000000000),
  (249, 0x8200882060010252, 0x104000000000000),
  (505, 0x3d000000640001c0, 0x4024000080000000),
  (205, 0x8200000000000256, 0x2000400000000400),
  (414, 0x8200000000008214, 0x2000000000000000),
  (415, 0x200820, 0x12000000),
  (943, 0x400000004010, 0x100000000000),
  (992, 0x40000002c0000002c000000, 0x280000000000),
  (1002, 0x3000000030410000, 0x40000000000204000001401),
  (1034, 0x1400109d4, 0x400000000),
  (339, 0x400041c0, 0x82200000),
  (1070, 0x4100, 0x800000000000),
  (1075, 0x8000000000000040810000, 0x40000000000400000000401),
  (1062, 0x850, 0x200400000000),
  (1079, 0x400140010116, 0x200084000000),
  (1074, 0x80009200900000000000, 0x1200),
  (1080, 0x2800000409600000000, 0x80000000000000140000),
  (1081, 0x4000c002c00000024000000, 0x280000000000),
  (393, 0x820, 0x12000000),
  (1038, 0x200170010000, 0x0),
  (1082, 0x8b6, 0x300000000001),
  (201, 0x400000004290, 0x200000000000),
  (388, 0x284, 0x201000000000),
  (1028, 0x1104, 0x1000000000),
  (248, 0x3000000030210000, 0x80000000000102000002801),
  (295, 0x94001866, 0x40004000),
  (331, 0x90201976, 0x42004000),
  (404, 0x80208824, 0x40000000),
  (455, 0x1800100852, 0x42000000),
  (507, 0x80000000802000a0, 0x1010000000004000),
  (641, 0x9000000080000804, 0x1000040004400),
  (318, 0x90000100b0210976, 0x42104000),
  (880, 0x200c200c00000000000, 0xc000),
  (523, 0x11040000, 0x40000000000110400000000),
  (211, 0x10000000b1000000b1000000, 0x0),
  (171, 0x6, 0x102000000),
  (495, 0xc000c00000000000000, 0x100000000000180000000000),
  (506, 0x100000009100000091000000, 0x8100),
  (242, 0x80000008900000089000000, 0x8100),
  (762, 0x82000000b0000694, 0x100000000900),
  (684, 0x82000001a00106b6, 0x2000900),
  (900, 0x1100100191010000, 0x0),
  (783, 0x82000001700106b6, 0x10000000000000000000000000000080000901),
  (238, 0x3000000034a0, 0x14000000000000),
  (163, 0x9001000100000104, 0x1000000000),
  (359, 0x4210, 0x10200000),
  (707, 0x1c0, 0xa0000000),
  (352, 0x11000103d4, 0x20000800),
  (957, 0x8000882000000000, 0x1200000000000000),
  (970, 0x3d000000600041c0, 0x4024000080000000),
  (962, 0x9000980100001140, 0x200000200000000),
  (971, 0x80008810000004a0, 0x1200000000000000),
  (508, 0x9000000100000ee6, 0x200001000000000),
  (645, 0x410800000c66, 0x201000000000000),
  (464, 0x418000000442, 0xa0000000),
  (727, 0x1000000210, 0x21000000),
  (231, 0x400000204, 0x28000000),
  (901, 0x1102410800001046, 0x200000000000000),
  (903, 0x1002000294, 0x20000000),
  (960, 0x410802000642, 0x80800000),
  (678, 0x9008900420002400, 0x10000010000000),
  (718, 0x1040000011410000, 0x200000000000000),
  (62, 0x80000000000000f6, 0x8000000000000000000000000000000000001),
  (129, 0x10009001100141c0, 0x8000000000000000),
  (153, 0x100000000004100, 0x8040000000000000),
  (356, 0x200001000000696, 0x8000000000000000),
  (456, 0x4c0, 0x80080000),
  (497, 0x6000000060090000, 0x200000000000000),
  (428, 0xb001100101c0, 0x0),
  (293, 0x4c0, 0x8008000000000000),
  (321, 0x60080000000005c2, 0x80000000),
  (342, 0x9011800104a0, 0x0),
  (557, 0x1c0, 0xa0000000),
  (640, 0x2402000020000000, 0xd0000000),
  (673, 0x2402000060004180, 0x80000000),
  (748, 0x2402010800000100, 0x80800000),
  (787, 0x1400000000009c4, 0xc000000000000000),
  (806, 0x2402901160010994, 0x80000400),
  (467, 0x810, 0x10800000),
  (247, 0x6600000066004000, 0x400000000200),
  (406, 0x6600000062004010, 0x10000200),
  (504, 0x4100000000004180, 0x8000000000000000),
  (40, 0x9d4, 0x20040000),
  (389, 0xa000000000976, 0x8001000000000000),
  (715, 0x2420000020000000, 0x50000000),
  (869, 0x40004010, 0x14000000),
  (34, 0x60000000200104c2, 0x200000080000000),
  (251, 0x6008200000000000, 0x100000000000),
  (671, 0x10000086b0, 0x10000000),
  (461, 0x6280a00580000684, 0x210000000),
  (99, 0x4108000000000026, 0x100000000),
  (123, 0x400000204, 0x2800000000000000),
  (306, 0x4108000000000000, 0x800000000000),
  (365, 0x20002020, 0x12000000),
  (403, 0x20202420, 0x10000000),
  (5, 0xf6, 0x1),
  (69, 0x81048000000009c4, 0x2000000000000000),
  (85, 0x80048000000009c4, 0x2000000000000000),
  (142, 0x800281008100000000, 0x201),
  (219, 0x10081009b00000000, 0x80000000000000000000000980000),
  (325, 0x28000000000824, 0x4000000000000000),
  (357, 0x80008994, 0x20800000),
  (358, 0x3402001820020010, 0x0),
  (372, 0x100, 0x800004010000),
  (462, 0x100000850, 0x804000400000000),
  (496, 0x1200020184, 0x21000000),
  (550, 0x8011000101c4, 0x20000000),
  (498, 0x300a8010200204e4, 0x10000),
  (627, 0x60000100600000000, 0x1200),
  (443, 0x400000184, 0x82200000000),
  (555, 0x0, 0x80000000000020000000000000003),
  (333, 0x28000000000824, 0x1000000000000),
  (615, 0x10012000b00520000024, 0x400000000000),
  (617, 0x22202200200000000, 0x2200),
  (648, 0x900, 0x2010000),
  (180, 0x482009b00000900, 0x40000000000000300000000b90403),
  (421, 0x104, 0x4010000),
  (568, 0x8010020001c4, 0x20000000),
  (657, 0x2402000020020104, 0x10000),
  (676, 0x43402100624000900, 0x40000000000000300000000100203),
  (675, 0x2400000066004820, 0x1800400000000000),
  (679, 0x6600000066004000, 0x400000000000),
  (685, 0x80000000803500000000, 0x10000000000000050000),
  (183, 0x80010000901100000000, 0x4000000000000000000),
  (202, 0x1602020000, 0x4000000),
  (218, 0x800610060014, 0x4000002),
  (221, 0x8001100101c4, 0x1000000000),
  (228, 0x9000900000000000, 0x4402),
  (229, 0x22000301600000000, 0x141200),
  (232, 0x1000b000b00020000000, 0x8000),
  (398, 0x401100000000, 0x10000000000050100201),
  (400, 0x802180008200800002000000, 0x10000000000000000001),
  (405, 0x410000004100000000000000, 0x800000000000c1000000),
  (493, 0xcd000000000009b0, 0x1010000000000000),
  (541, 0x20000101600000000, 0x10000000000000141200),
  (371, 0x114200401102000000, 0x80000000000080000000),
  (373, 0x6600901066000814, 0x600000000200),
  (574, 0x6200600002000000, 0x800000000000c0002200),
  (577, 0x40006200600000000000, 0x2200),
  (585, 0x8c00040084, 0x80000000),
  (614, 0x100100000000000030410000, 0x204000000000),
  (625, 0x90000000900000000000000, 0x200000000000b000000),
  (192, 0x10010009d0090000c000900, 0x40000000000000080001000),
  (200, 0x900010400000984, 0x200000000000),
  (172, 0x80009a00900400000084, 0x200000001000),
  (199, 0x2f100b01720020104, 0x400000000000000c1140201),
  (236, 0x10000408100000000, 0x80020000000000000000),
  (204, 0x100016300a00522000024, 0x400800000000000d1102200),
  (246, 0x9000940, 0x80000000),
  (168, 0x8000800182000930, 0x2),
  (181, 0xc0124, 0x100000),
  (230, 0x401a4, 0x80100000),
  (262, 0x1040184, 0x80000000),
  (277, 0x6600000022004010, 0x10200200),
  (245, 0x11001100000000000000, 0x40000000000010000001400),
  (207, 0x1001100000026420000, 0x800000000000000000002000000010000001601),
  (301, 0x2400000024000000, 0x10000000000210000000000),
  (326, 0x401002100850, 0x50000),
  (173, 0x840061118e008924, 0x100000000000000000000000000000000110000),
  (134, 0x8004b600200026410000, 0x40000000906440000401),
  (178, 0x20000200a00000000, 0x2000000000002082200),
  (185, 0x40000002c0000002ce00000, 0x6000000000),
  (48, 0x104, 0x401000000000000),
  (237, 0x400000104, 0x800000000000),
  (138, 0x8001001500000114, 0x400000000000400),
  (213, 0x940, 0x80030000),
  (16, 0x8080970, 0x80000000),
  (35, 0x88008830, 0x10000000),
  (39, 0x9004408082048830, 0x0),
  (43, 0x401002000850, 0x20050000),
  (133, 0x100000001c0, 0xa00000000000),
  (147, 0x100, 0x401800000000000),
  (109, 0x4004000420004e0, 0x802000000000000),
  (198, 0x100000001c0, 0xa00000000000),
  (208, 0x1000100010000, 0x2100000000210000000000000000000000000000),
  (263, 0xa4010001200209e0, 0x800000010000),
  (271, 0x8600400006000ce0, 0x3000020004000),
  (266, 0xa600610e00000820, 0x40000000000000003000002084007),
  (285, 0x90820, 0x2100000000210000000000000000000000000000),
  (292, 0xe200e009220a0000, 0x1000000000000000002000000030000c0012201),
  (300, 0x602400002060c40, 0x1000080000000),
  (294, 0x4100, 0x84000000),
  (63, 0x2050009220e0850, 0x100000000000000000000000000000000010000),
  (87, 0x940, 0x2200000000000000),
  (46, 0x8000000000900, 0x8003000000000000),
  (170, 0x2009000182040850, 0x8002000000000000),
  (244, 0x208000002060930, 0x8001000000000000),
  (264, 0x2208000182060970, 0x2000000000000000000000008000000000010000),
  (103, 0x6000400100000000, 0x802080000000000),
  (144, 0x30a000283040da0, 0x1000000200000),
  (156, 0x200a0002000001c0, 0x800000000000),
  (239, 0xc000c00, 0x800000000000000004000000000000),
  (273, 0x40804080, 0x802000000000000),
  (117, 0x202400642000000, 0x800000000000000),
  (303, 0x82020006ca000900, 0x2),
  (305, 0x6600000066000000, 0x2000),
  (310, 0x2020000001600000000, 0x140000),
  (313, 0x2300a001e00000000, 0x142200),
  (214, 0x6001408000000000, 0x20000000000826203),
  (177, 0x200000012, 0x100000000000),
  (41, 0x800000900, 0x300000000),
  (184, 0x600c010d42000900, 0x200090004),
  (314, 0x500000c00, 0x200000000000000004000000050000),
  (328, 0x0, 0x1000000000000040000000000000005),
  (191, 0xc218d00000000, 0x800000000000000300000000890005),
  (335, 0x8004008482000820, 0x8010000),
  (329, 0x40000000408100000000, 0x80000000000890000),
  (119, 0x8004900400000820, 0x0),
  (302, 0x4000e000000000000, 0x100000000000b0000),
  (9, 0x700f903542000900, 0x8000000000000080000002000b3005),
  (152, 0x41204100400000000, 0x1200),
  (196, 0x6200000066004180, 0x8000400000000000),
  (28, 0x71059005e2000100, 0x204000),
  (226, 0x4081000100000812, 0x100000000000),
  (330, 0x6001000000000000, 0x40000000000006005),
  (164, 0xb025100e00000000, 0x802000010286005),
  (49, 0x200000000004a0, 0x1008000000000000),
  (146, 0x6108800402000dc2, 0x200000000000000004000000010000),
  (148, 0x6600000066000000, 0x2000),
  (50, 0x4a0, 0x10100000),
  (137, 0x6000600000000000, 0x8000000000000000e000),
  (158, 0x80008021000000000000, 0x20000000000230000),
  (167, 0xe021700e00000000, 0x23e005),
  (38, 0x4400cc0, 0x20000),
  (56, 0x9c0, 0x2220000),
  (120, 0x6001000105c2, 0x80000000),
  (127, 0x43000310410040000, 0x40000000000000004000),
  (15, 0x60048004000105c2, 0x80000000),
  (17, 0x4000080ad80010000, 0x2000000000002000000),
  (36, 0x200000007000000070000000, 0x5000),
  (57, 0x6600000062080002, 0x81000000),
  (140, 0x7100000071000100, 0x210000001000),
  (155, 0x900010402040900, 0x400080000000),
  (176, 0x40004426000000060000000, 0x10000000000614200000000),
  (157, 0x4000004ff00901463840c10, 0x61c088420204),
  (64, 0x1000004ff00901464000850, 0x60028bc00000),
  (143, 0x40000018400000000, 0x80000000000081800000),
  (13, 0xc00, 0x800000000000000004000050000000),
  (18, 0x40004003c00000030040000, 0x40000000180248000000),
  (55, 0x40004428a0000008a000000, 0x200000000000800200000000),
  (70, 0x40000018400000000, 0x20000000000021800000),
  (10, 0x10c0c60, 0x201000000000000),
  (26, 0x1040114100000000, 0x200000000000000),
  (47, 0x40000000000c40, 0x5000000000000),
  (59, 0x1000110512040e62, 0x200000000000000),
  (65, 0x10c00000c60, 0x201800000000000),
  (82, 0x40000010c00000000, 0x10000000000090101),
  (93, 0x1b00101c090008000, 0x40000000000000006100),
  (126, 0x1040000018c00000000, 0x880000),
  (122, 0x600900000c70, 0x204000000000000),
  (54, 0x10c00040000, 0x2010000),
  (130, 0x410800000c40, 0x8000000000000000000000000204000000000000),
  (161, 0x40000000000c40, 0x8000000000000000000000000004000000000000),
  (162, 0x2020, 0x2400000),
  (166, 0x400040000, 0x102000000),
  (188, 0x10410040000, 0x2010000),
  (61, 0x18400040850, 0x22000000),
  (189, 0x3200018c31040ec2, 0x10000000800000000000000081180200000105),
  (203, 0x401900110852, 0x2000000),
  (32, 0x900000009000000, 0x200000000000290000000000),
  (11, 0x3200c0ad90012e02, 0x80000000000000000000000200c005),
  (53, 0x140092002, 0x80280000000),
  (30, 0x11001419190000852, 0x1000280800000006100),
  (33, 0x25a025000000000000, 0x1000000000000000000),
  (42, 0x10000409100000000, 0x10000000000000005000),
  (7, 0x3000900092000600, 0x100000000000100),
  (67, 0x800000812, 0x100100000000),
  (68, 0x20017001000000000000, 0x5000),
  (71, 0x801000047001018c00000000, 0x10000000000000000000000000000000895101),
  (90, 0x302159cc78000c72, 0x10000000000000000000000300a00000cd5105),
  (66, 0x4008c008c00000000, 0x880000),
  (73, 0x401100000000, 0x40000000000144005),
  (75, 0x4008000061080000, 0x200000000000000),
  (14, 0x6001110c0c72, 0x8000000000000000000000000200000600000000),
  (22, 0x200000000000ea2, 0x110000000000000),
  (21, 0x9004609842040000, 0x0),
  (27, 0x4210800000000000000000000000000000000000000000, 0x0),
  (0, 0xf0, 0x1)
]

private def stream2_0 : List Nat := [
  0x7747b02f05c72f3ee7d4c386e7b0000710e6f9402bfd3fc7e41c0353013ec003b998738d0009e8da28cff47b03808cf416107f3e8003b998679dbb373986000228520a05de7180077538cf60640c73852189d0e82791b4c40cc7b0003b97741ac362453be27a368a39f338c003b8772ee8f64378d679db94cd6e6c21bb060986d44391ec000ee1dd3774608bde7a310c219a7a1860b530c003b8772ee8ef86a0c339271b766ee8c117bcf0cc800c34cd0b479cf64c30a0114bb9ec00138dba3729c6001dcb739c679de7a000a0148229779c6001dd06146023d833fd00af8e563d09c6001dd06f1021f67b4fa460dc42e0640c6dd5d0a346e73ee71c529d48d0003ba86f1ad0146d46e184331e43ca1367d800770ee5dd4e29ec77d183710c2199bab7430d0102d0053bb38dfe8353b338c003b97741ac3605e46e27a36cf93be782294fa000ee235c3740c1341495d9f2001fb3fa34c1e27c000106204e1cf7,
  0x8479d6083d6b2b9434cd6298c948610051d3c1c58de298001dd1ec71ad7400cfe7cb2b644a359c34042f4ff3d8001dd05c0c818d21ce146c250331bd48a27a70800770ee680d028e11adac96f0ba8bda9b77084dd8f3b73a02001dc3b97753d0f44cd6e6801bb46d6ee8bc2eaf046c18281000770ee8350619f93d0cb4f4000ee1dcd018e11ae543595a05bce8cfc8dae3d18b916eee49bb1f76e6114f3d01000ee1dcbba3be1a830cfc32d3d2808009693f8003b846cbc033c6d9e880271cf4000ee5dd4b47393ddcdb989ff3f91c0640c53f11ba353ba77e3687906c128141f146a0025a3e50cc8e280000770ee5dd06b0d88dcefc0b8db1c235ad09fe001dccb47ac8c11c07d6ef3f1fd1c06ec77c3c373951180f39f78e33f8003ba0d52a67e0007753e11a1ec9d114a7ecfc0b8191841ec000ee83585e6113f4003ba9f50ea1bc6b0988444f3f70d4184f24fc0008004f46d1467fa3d822392dca7d000,
  0x7183f0003b97741aa6fb8600a01dda12770a639d99d02e638133b442383e46d0d6456c8d0d8fc2723414c0fc000ea1c5a16430508e8000770ee5dd3d67bc7b1c3bbd0aa1582a3899d2530361df8d67641484d2ba74000cbe298001dc3b97745314700197d3f8cbbe53a202e5401c03a5e4efb063b209a5647f128bc0dec6d11e6f9004cd06a79cc0064476bf43c07b4e32106f0e61d09bca600046b3e002bfd60c7644f0218d66010003551c001dc3b977538a7b94c0c80e000cbe9fc65ce880b9500700e9793be778ecb559591fc1a8945e0bf51e98037b1b4479be0f09c6420de1cc3a13794c000376679134e22b5388007741911a8057fa778ec83806a6001c000770ee4a600197c65a7f1973a202c0e01d9505e4be1df0852b0f3b5999a0f4ef1dd0ce530004f80fa8d5230058daff4a61d913a0858816004c074bb94c000ee1dccbe30c7467e4a83be8d4003b900aff4ecc6b04277cc01609a20d40e977,
  0x722bf1c906e9a8001dc3b95a0d6583c6d9f817d263bb99ec44b907b016bf26780077338c28ae30e423dc91fe7220e9c79d699e001dc87f100a3988b86000ee1dcb853ff02e3689936cc452588b9c6eee3d9fe3d008c1d03f2f0e14003b8772ee83f880738f6188a4b0e06f4459b78dac48354ac89f1fdacc2f95e7d5c2800770c1a3846b95057583000770ee5831ff8171b44c9b634a92c3b4b58f6ddcf43766e6c18003b8772ee9ce07f7b01c0d486d36f1b58906a95913e3fb5995ec18003b960e1fc4031151d38d389ec71ad75c735e3a27b0003b87751c2358516b2b4171cfc8da2243907d46e8c43228e000ee1dcbba3be1a830cac89f1fd783594710be368723eb2bd38800770ee5dd4373be1a830cac89e658c324982e8e1ac8598da1c8de1dd338944d48760920f4434af84ed5505c7f84a3a270388714e866a3a3850e95a3ba71f85b813042718740afc481c0d106b1064367b0000fc9cc2948ac23,
  0x196df4610f5180df0a6b59328d39a79562a454154aac2a23540014f29c5355514d00054caa95455654c00136270c789b000716ea1bd25242ea48a0a9200136172a71000ee1dcbba36b329c6a7160e171cbb068e11ae5416f3def726786d0f424118b0b7cc0e8da800770ee4ffb068171b5ae35d36d3c04b077a047bc0e01d6be5c1b08214785dc45cb860c001dca4b622eec45ce33fcf700e1f09e0001dccf76b939e713119ece6dd04df7309c54702b08e1f8e8a3071ee89c8ba47247c93880072ee666f800772d71cc4f64e2e820587e496829d13a44e2001dc3b960ce14ffb078e11adcb95d951328003b99ef38988c376253f20ba383861f9ec20a742e89d2385000ee205c6d34a1e9ee30600139cf6000770ee5dd1ec0b8e5dcc39b70ac19c34709511adc69ef2df33e05cd40f61dcda9be9946f00587289e5c9c93f79c6e44ff38f074758da800772c4525ce3776240471fe3889441d00b3ac169c7859,
  0x6b3358a29b50004cc8b1304c2d19a20c3186001b91c72aa66c003b82a8c758f1721b813d8e1560003f87c21642e504aa80063ac7886154001312369f90f427c4f1a92a4001dc15073737c123571041c0419519e68c63687a34a5400021340c21c432372a2001dc3ba3d8e702b0800fe1c037b573507141204f0da1e629ad05ce21972c449ac3b87b145686c7486150000ee2304892df348e915d71ce34a7800772ee9ab00529ce1c2a85497cc1ce8ca83be1b21ac7f85ec44404f729c001dc3b97746d43586c0bc77d83c608d6538b7b8d6bb2c2541d10b6161c799b72202cb904251c1fe0587e10538926b927447c9d214e000ee1dcc372ba5ca54029050e21c53a16d4e8dccb723ba5e9b63a5736dd185b6d6dce9e73b760fa1f9dd870982201bc1bd352b8dacad0116f803446d5f9110981162503d8a72924b6380a7000770a482c19426d0706aa9a29c001dc3ba1c01642c0075363e46a8d61988790cb47,
  0x912e6d560059e6aa87c29b6201815a85f30c6542ba52000ee52624b79eab0003ba0d4184f22ab0013cddd9fe554001dcbba3d8e707c3d80fe1c125afa350715abcf311a1e42fb0f6b0d64352a962abec7b13367ca6c001509d29480038d6ba006584892a4001dc3b97750e8263be1fd226750050d4540301e26a2addb9c6d6ecbed2224c6eede07c458224de92a2531ec540003b9774549ec0f835071525b5a0f33cc4688e5f6d61549541ec6d4a22612665159f150000dc8e40fe000ee1dcbba0d61b02f4e93c11aca78050030de1d04c2a4ef8ef0f81873cd2646d13e1e8d28c3000ee1dc8c39f2748aec6d0b61297d950186000618281860027b8801f0001dcbba9f254509c6d10c1c8384e25f6d603f9502ac16cda99b2883f87c2a95364cc98261678360753441862e88914b4aca4c328bd4a430c002e736a6d4003b9674cf4890ea4a8aa4003b928a1a130aba674cf432912840a6c00133260d1d30800,
  0xfcbd0e09f20ec30c003b8772ee80636772a530a74e853714861a523b2081c438a6e4e5dd0ba339271dd286a0c219a5819871ad740080b71d2b5af1963a419c5504b086d6605cb85ac92d818771540003f3bb4012e0003553b81b455303154001dc3b96b86192585a4a2239ac84b3b82aa5800079e3e1000a4144258de35c000e99d39d01bd3986f8aa14a2a6553554f81b4550002a4d71b69d977c764003ba0a93a54d800770ee5dd1d9049224b700504d2c0350613c73a956b5173017c2cc6d736bd8432001f0a6e0ba4b5c93ce2ec5c292764002ac7773cd5507d3507143c0796aeb918ac5d8b852658000774dc9cb9c90d4184ec9d9000d70103876e4e84e4399000db5ae2ab77cdc956024912eec02aaa9e63e1ec2063507163687862ad6dabc5d8b8525ae00077012c2196f6da001dd4f6556ef8f1371558154303bb1fcc5644bcf8da015034f36b8001dc3ba8d654a1bc3a4a41302a05c72ee6155824,
  0x1a234152129238a954c0c916400192b232932b400142272a69ca8006b0c0c7a3380000982115e2bee3097c8a1e8e21c53038470a2240e06884190da1d284c18003386784ad81800770564b18265e8001dc8fe6223e1a81ff60c26529000773336719e73e4001dc1de8d70d0b24702c61301494c9fcf79eb2e36b2b40454fc782fdcecbdc3ee530000050025a0ad0283bc001dcce307679cec800770ee5dd35600b0d0b249e8e00a4a615d08ee34ec85c742d40e8b8f29ee19c89f29c4e48a6000770ee4eb30b71c53dc79ef594e4667c6d7253523e8728590d4ec8000fca38a7800772ee9889e71f0171a814c000ee5dd06b0d8179a80f81873a14dc523c0aca3594f6da01400bbe3bc63e1b94e3061642c14c7baf7a30a11186001dc94c498530003b88da8184f87a34a538003e77761f43f1c59e61e1ab95609e6d4a6000770ee5589df00b1ae384342c9278b184c052584e88580b663405972084a384107f,
  0x800344003b8772ee8a82ac554f9e7987e7763e1eca114265397d0785f6d5e2c05f2244920e92e4accf82b8f630c180c4aa91a2001dcbba298325ef3d61a201400ab19f01502e2343e4801ae46d13c7fa3dbfd3d0dc8648000de2043ea30252001dcbba9fcf961a0d10b877e538d1000ee4684f79e8d40f45026e4344003b94708c27e3773d0dd9b93731a0001dcbba6ac0161a0c90b877e538c9000ee1dc9f24a4325c6b5d1a07fe369ab3581e8459ef478e41af38f192001dc3b91f0f612587e37a34045c6d36f1ec381e86eedc9b9b761a0001dcb1289f3f005b5982f15dfcae404c108249d62f6e3a450d0000ee17a0c93ff1b4d09ac0f4324003b91f0f6125bbb0fc6f4458c96e4fe60b2e3192001dc3b97746a4f43dc8f61a830ca789f3f042c276aa658c34176b28e19c06795f0a0ce12f914c19c438a746595d284974f2b49c94216445457c5b68c87c9d8c9000e5459127170740703441f28590d8d2,
  0x7d44b2508ef928d086d8d1000ee1dcbba0d61b02f0d13bed4235c9f93c3e06484c05218dd0bc12b27460938d0b67b5c7950722324001f53e61f4f68007241b4372f72a00010487d0fd11e1994c000ee22948939f1ae4f963086344003b877322cefab18d727e4f04c052564e8b8d0b0e38c6b8f016e4464bd67c52d1c92379071b464800770ee5dd02902cc2de907d0fceecb19f69990ec22c0a72451d8a2b20dc1b64cca18a32506480018632674452536345e33a11860006894c7bcf58a80019f08d27d0d1000f96449ed2a0001dca5229801400b996b8bd1258209e6e8db93a539271dd347b0cc1ca369c5400540a6000772f607c41735092cde0790ec1f9ac84b09f179abae48bb170a4950000eea44b723921867e150298800a6000772eed258a4144258de252000ee205c6d5e0540003b97b03e244a4b70e1fa0bb5937a12c2788b5be530003b88d6db4b196400a0057a1591fcaac140241a2f79eb402,
  0x71458d7a01604ae3640b8e02c001dcc2f5c47582d3d3092c51f8c2815e0001092f7408291c388714e8c0b3a5670e9c33c2833805e40b8c71d08dc6c481c0c1a06b442ca4190e94227286c5921f8442bc9daa802e001dc3b904c454150177410d0b7179710e28f720a2cb2b5d1c26284e95a3ba71d63c12f93916405c003b8772ee83606a0c20580ba0062865e142198607587c38c71d25a11b8d9bc38206cad5c8d10869066480580002605472e56ae421ac91a393f1e0865a20f9432001dc3b97751824fc6b93c1301495971a6742e0640c6e85e098e3a2e3e090597227b4a819d000ee1dc9633ac7c8949e7084e396c97e2f6e3c3fbed722e48cebe533a001dc3b977411dec252496d58f6ad90fce4a1db930da1b8db8851de1a830ca7952520cb427274c524a93128cd210f93733a001dd0d11b64e8a321f728f6c703ea1de001ac3148a21742fbea33a3be50c4392836c6d800770ee957860564c5228c99,
  0x8171b5248b80003e094c177f42c859000770ee4949bc3869492587f11692613b5510a10c259632cc72d8a0330163da141c716457a0692f1e82e19234a21a2c8001008b652498a2b4585085c0007724561782a25f2b48694268ec907593f8b65245f8c445697c693955482e0590007711ae4f8432c605c003b8774059a805c3e405c591067ac802369ac3562500b000770ee5dd3503fe1783e46d79e7c9291f03586adc6b5d72022daf38f478418000b27cb2d0680b2000ee1dc9ff4971b4d61ab1162c8003b87731824fc9e8d60a4262ca3ce758ac9638dad85c6b5d6c0e3dc88af02e7bc3d8777246f039017000f59f29f07242bc003b8774b29659ef4a5351c90727261b836c3b1de4ea7e31a6285180b800772ee87c19d02c172539df02c000f9016968f9468016000ee1dcbba7b0949ab3114961f8684e20e06f0459b710ac48350619f929e27af76ab09c0b3f907cc51f8c2802c001dc0af82c4bc0bb88,
  0x9e2dd8f809d142b91abc5d8b85266230f0d47c0003ba5cad64f806a0c33903337745e7c0003ba62afddadb2e0c03d8771ee5043a8f80004a6f14f70007741a8da9547ee2789f800770ee4618c927f02e36ae336c28c6931112af94494e1192001dd13f0c818dbacc46e73f1acc1233a8289f800120eed2199d000ee5dd1e7074dcdbb1060d53f21ab556b33c44e89021acb1ab3791c0de99313f000ee43a06d5c48e84d85a484434003b9624f95bba3120c001dcb117cb2d0680d2000ee1dd06b0d82ca05c6d5c6d645189e5ce6dc648630c490d7a89a192001dc3b93d0dcc1d4cd6ecd54623d6776269ab2420d0b0c059a596adbdbccc16583819337a19200138b59188001dc3b97751ae4e03a1542c8f38649881867e2b6186001dd06b0d93105900077102e36ad0154001dc3ba15430c08c3419205a44c5202edc9d09c83922fc350619f90d4cb0b240102e368b8356d703bb8d972e380b0007ac9485f800,
  0x48c97c753c84ea2f0ca000664ccc7b25f000ee27e4be32c1a05b88a13cbbc5b800770ee92f86416ec55ad80b2c2070b82bc06a2dc003b9951270b080b5fc2dcc04dc4d29a8750b44e098d2d0a516e0006f1181cc9b8730009083906ea764de3a85ba6816e001dcb564120141d49c6aa8d04f89e5c6a900007d0fcb8d46000770ee4f82347bcf59f2cb46b2b9d718689f81f5ad9e899a0e9402e5578ad12fa5f0003788c1174dca00003b99cc29d348a91833bd2f8007723d8610ae4ec96d2d0a714e001dcbba622c4836234000ee65449c3ac0e8f8000772ee9b5b6c980324008057fa585ab180050f7a7c3d63e028ca746d13d1ec1aac201219031b0f192001dc3b97748d0049e80c01ad78cf143a1e44e1a501200187b5836a2844e21d1bc3988c2541dca2d4628d17c8d0002191dc37c74a5443a0013f280238864001b55ce550da800772ee8592c13e019031cc44861867209d9c27c0003b9774764f3b73,
  0xe2190f39d9074b94f23550680162cac12184012fb2b9ca3a5c5a931e8a11398bd1d20006f0e822ea4dc5a5f000cb9958ee4b8001dc3b96ac0165f0c34741ec3e2e4164910cbcfc016618618004b8675eb09d4cc674003b9774c455206b33a674003b9774b9d71b594a0f79eb2660e8278478e6164971972450c879c1d1e4068d6d2fcbe57c29c33ce63d6970003b99f81a40080557a581fec674b8970003b977490c3206b3cec401d266000ee5dd3115481ac4888f486940003b8774a307c2a47bcf5a710e616f2d04e8a1002015ab960300ff429b1030c1ac3425a4a0450898654c82dc003ba6b2b8d738b7002014b01807fa0a12e08a13c539240350d6c3c5b800774970362ab0d3396730351d2b95384ef184970003b9774b092f9940c81892d11421c998538e94e0970003b94b69692e0b44b4001dcbba3d00ed72b150d67912325f9ca3aa77bc84ea2f12f800770ee8299e33293941a85883eb94324ef,
  0x18085d0b1c7282300004bc192001dd1301861306494428ec7861800688d1c838c9000ee45e0111d63d62018d0ca1612f1d622c30c003b82e4d657184c4e32702417a163104e99826bcd745880074cc005b800770ee5ab30b00a1f43f28c6eede1d38aa37b128260c01170724e3db1c02dc98128232d11a30f91b4879a394b162bf13680b8705748b0b1000de949254250300003b91c1101ed930250d105b98d0ae7592d91616e001dc3b91ec02cae9164b615c9b18c5343306b22a53832c610c029ad39a793516e001dd367018da1b481f03d064bb97e0840b864bbd0aa1582a38916e67461bd67bc2a44e8a196890d1fb570020143206b8da584c03fd3b20a17245c8ba52454800770b8dac8a31643a43a09411e398549b6002014c03fd3c93941aae54cc46c91a639da2a4000884dc9cc75266000ee1dcbba95265a5f32e98819c321eb3ce0e8f24e61842b92d8b91529c854800772ee9ef01e03e8fd2197e,
  0x7ed0111b8791ad1b6461e86e6dd9bbb791b8de9930ab000440872794f43ac6e00077418c3118e1ac000648ca0011ac5587d0de2c5eb2371142790320207430c003b96ac8240283a9382c4002e21041c103ae38db2f11bbd6156001dcbba742dc9ba387710e28e43a36ec1ac3605e74b1bc5bc6b9c41bc3807f7f46f058c5218714d03c6d498eedd388b6f0d606049a14d265878116da298003b877232c08cd80861301492c2dd286239762024a8638e931e1a0a18ca14c5024c0ab38e499368ea8863710bb438902c1c626014c001531284425790b0f7194000650d6688a7c530a6000ee5dd0e00d633083976688bf0240c514cd14749282bc73472c454b63a4003ba28e85d138c718e001dca67286a7d530ca1d2001dc94a0d0d0533919198001b69b5196001dcc7009e00402b5730663c2c8c3000ee1dcce2412d59ddb7874e22c028c09046dc700857b62c5aac99098d665e0b10002c461cbc162001c5ba8,
  0x7427242603940c808458c30000c81802f2fc2ac003b8772ee85301e03e5dcbf41905c2ac2a8560a90d0c5011002015461826ac63dfe9800a6161eb4667bc169881e306b19d61b5a9f02744a09e5ca650db10f23099853000772ee8558c36221bc948640c6f051c41213a00402b107fa2ac003c11d4001dcb70622b883acab10505cfb2e3782044684a8186001dcbba0d61b02f0c31561f4378ea104465abcb40b601400983156001dcb5646801605919000ee1dc8ea022465eb40446ef044f46d3d06e1fd83a1eed5475000770ee5ab3124133184f46d7f6e91b983a36ee89bb3556f23dc8209a21e38109a697ea3d8582c34b616c8c8006f4c98820006b0c526c1b52a9358820f7000ee573b591d4f05eb2313d02781d83a61eb949f8ea000ee1dcbba548d59892090c60144509e076dcc1d1b76ec311bc89a4263a5bd3261d4001dc90f1c0cc1faa6923e3d933ac30d03a4003b9156b88410705c604464bd6,
  0x328000faae20f652c003b9774072543126aa1a8a0000770ee83585e1641f2368a379f1f97638d6ba0044b05526a8edb0b8e6be07a449f5186001dc3b977429861b870aa1582a43403c07d7600100a0460c97e8daff4b018329a63cc02ed7bc0b8591e36200a02d3d60e33e16083513a23dadae532843c8c26614c001dc3b977430c8cb5a24c07e0c977622f58a000100a045fe960300f78144f82971b4a709e34263a3db100f2b08319e733a8748b8c300094d2a0f633a0008810f1be9f8c700077263cc185929a001dcc653e479db9b762941d03a8718f6d5d723158b9174a494b000ddd1814a000ee49abe58db17c691e79380e8a00007706b0d589426a0007f3a124c0000f02c390e848c800770ee5dd06b0d81785946d35630c8c81f8325f81712602201400b567fe63dfe9837ac2502ccf25dc90dab8358f46d4618007706b20589e128b8c64926000ee1b93a13931ad0108b35804400cf92320001601e,
  0xa044bb97e8331b5fe98229affd76ac131ef78f23d16ae0d41b0889f01688007b142b0e0fc0f0c879c7a09411e998919182373b53181600043e729000011712e10c20043c8c117790e2d498f41e8001dc3b924c0780f9772fd0641719400201408bfd79effd60b562c0f79eb0288ca7c8f3b736ec73438c873421dcca000770ee9bbb794628bc8206a0c2aac3310f1bf030c33590b4275410f4834734003b8772ee8ca47e26a6b03b896116d58d0b8d39af39c838f4748f02e194000ee4e6ca68be79db9b766f2410878e01ba9dce6800770ee5dd46d328f5838c5f3e479c1d3732e1271bb1066ee1a830c4f9f8de5aa90412843e061ad1ec9fdeb8bb328001dcbba328d58e6ca614423e2fa4c3ce1a830c4f9f8dccf2b766f2410878e0818a0c580f64ee6b43b194000ee5dd14b5c52a05231294f3f02e1f237826cdd9c0126734003147e30a0de000772ee8a01ae29621a5345f3cedcc1d3766ab27035106,
  0x714e8db91c774a2dc7a3cf2184997a43706e7243086633006e0682a04c48c400835b682ddd8f40007ed6609624600040083102840d306d236001dcbba0d817832a4449853441be749c1dc86000772ee87a2fa39092c0daf486ee9dddbe706e724e82db5981b836c0d2d6d60350668f637c7107f10a0a99bb5995a12c82b1d8ba5247a000772ee83586c0bc195b89c95da5355846b86e1c037843088538cda4e350ac9268767765587a000772ee80bc16780081e91802c0d5958bfd06a1782e16903713d609e804cdcdbb0a979e30e532d40ee248d30170008c5bb8c3000529f10a9000ee1dcbba6e4e21c53a174605dd28fe16ebd21bca63921a830c4f9f806c531c56ac6a01b8330dc1e436c0d2d271d7782605412c431cb41e82ce707774f2e2141d06b309c713d58ac4bda30170001cde68a6000ee5dd06b0d817a3781756205c003b8772ee80b0ab1522987c0c3328e1dde8550ac151c4c3403e07976001,
  0x772f7c1a9e75e86ec003b8772ee8398750e281410835328f3ccdc5d0be6edff1e84161865c2f03280008285f2f006c132c6376001dd3d16261a8cd80027617d6214944a89882905000ee1dc9808f67a01e97804cd680d994336254db1ab1381bcdd9940007f8d386f0f2700cd800774c4c2fb595892e030246328001dc3b9774e8db91e73d0e957a06a0c22dc1a8730e21d52424779e17d05af097048c003b96ad3a07a3a178c3d0003b87743d011024040bd0b1844246f3cbb933556ab061bbb6ec8ddb98603c43d0003b8236b28d11af10c1b4ff177000ee8a7123266529182ab6eceedb9a373c4180918007741ac36237462eec9980077048d651af344218369fe246001dcbba0e01bcd41c50da815080860fe48d55afa558bec0dc586b04483019d3c4de9b9b786ec48c003b8772ee83586c0bcabe7535862a60e0e05719655954c3a4c24c0999451e448c0033c1e4d186d3441744492b0f2000ee1dd388,
  0x2d405c0c1057bc5a8003b9774171d0ab178c650001059d0d4c919942b06ec100225e8734e7c02266251559bd7ee41400210422280e780079e538e6800746dc85bba5376001dd0730ea1c50804b6da08821c6b2b0dc8bc1c99ec0090406c8f6199d012679ed64184b82b0001dc3ba048e8db93a516e1cc389948d6724360610cc498cc02a03657cca000770ee5dd384246e80080056dae0d7a2ca422d450338224c20c4b0600c2f3c2f06539e60d274ec328001dc04406e58c91800770ee5dd1de2b45a15896a04e178919bb7fa650e682120af3e3694a460dd9ddb733d01863daf10f406cd3905000ee5dd1053d079c3506104c74d099fe41e2508280010629100213000ee107b0e1261dc4b05f34e6600d9fe0008c1ddcb84008e03e8660d217cd49bd7f01d9279d3000ee5dd3737fcdd8bc377186de41322f0d4184822c10cc37c71110036d653610513a2862e905000ee57a2ab3cedcdbb0c3294f3ce6800,
  0x772dc8dd8730ea1c47a3cf8f73e4f40f4000ee1dd0f412a414d586c0de722152d905e3d0003b97747a23243729a4982f105000ee1dd0f40d81a8309c885491da882f3005342f8355b66600d8f4000ee1dcbba0e672635c379f2d44930600bc914c194d102160d324e0ee3d0003b97746f41885c0c818dd0c551ac60e53bfd03e0780db5582af742c0310000c5fe81f03cffcb00281e80d4ca1052d40c4003b88db02cd287a0f26fcde8007741b0354ac86ad540d89d2fad6417194000ee4f40c36e6dd8b5000770ee8398750e3298e79bf358d54d302f05ca303186a0f2934a685f0bcb180dac40c0618ca85720a001dc3b92c8f980f9e8916dcc553761861cc3a87140a3d0003b8772ee8ddb720e61d438ca637e6983c8311e91acf406a0c2bbc18800770ee900b517c6185684821e8001dc3ba0640c49a9c80d8178e494d8d69356807e062000ca16a53605c088f420af780b800772ee8ad1686acac414054,
  0x8daf3c82c7b3d0b081e83c6e65e1bb02640c2f8508a0372b940d8690004605f377208de45f000772ee8d5ac1036675bd37848c1805f2c429a17c5f0007741ac2f0be29a6ac001101c437d42918000ee04e89436c414003b80e6c39080be12a6acdb06f138fd85f0006b06d44e1c00de6390e91822e9507728b78ea345f0be000ee5dd1050d81a8309d33fc28050a110d2681fc01b34e1a4003b882e8e0cc07b03668d08800772ffcff37307a0f1bb1786ee099bca2f3c8b048206603637c711106b2b113609d328cbc441fe000ee4f3a0b05eb650808f3fc001dc3b90e61d43899b8f6534b02106147f82f82605c0d4cc1863ce06c2d2c4328eec4a8a23570785b0f337a2f462c363a60014428a23c6f4002574b27b85b0b6000b9a2e45d292650003b8772ee9ef16a5847a0398750e266e2e82d0788150814d0be5e01785e58206d620600ce524ca9868b815ddd89549100c5133383c4788fa575143cc82800,
  0x772ee8f448b078dcdbb11e1401d4683776f21ac2f1046b060ca681b0b102a0d8dc40e884003b97747f8683776f21788218329a3882c3318367a88f20766a370490940f26fc8f0007741ce533e26aaf540d9442fac701790b63c7f8001d31422803ac5f3764cdff81e2c00a06816a0f70d60781b3a6001dcbba3a6170320637431522a98329b29c0f81e7fa06d873dd82a160e9800772ee87a3ff03e079fe96005074cb51330d4185f34ac86ad541a81b13a250bebd041e0bcf3b736ecdddbc9041c5030de8c51ec2f60a1d3000ee1dcbba0e61c5ffca6358fd8cdb5559c534350350bc17dadc8b3d06ace782f58206ce108d12a83e0f19d1d6964798f637a74c0041d124834131ab000ee1dd3723761cc388693921a830aef1e8001dc46b59c130149600d2001dcbba7bc0c43485c0c818dd0c54306534c7bff03e079febd10b4580144181422811b0310008dd058a017c001dc3b91e807dfebff03c58014069,
  0x3291761392d2924ec9b91a22aa64220005fac540d8445fe83c3b844000ee1dd47c56cc5430141000c4cf487805a6bd4610c000ee1dcbba376e21c53726e8e8ce39d36ece9635c37874db4e69264981ac2f155218eedf3ba76f0bb4a6bf30dc1b46007e888c78710df28e505a090b1f65c90b04a4c234d170df000ee0b01d303e0781102044b1b6059b659c6943b160000ee4bda4c7ceeed129e96260f43c28c35e894003ba29a1782fa210c08dd8a86d94c1b8222d838a83c4988e5febf40da25000ee15a19530c15d108006e4724e98007711ae384016da574bd0282c0001dc3b9774d5818b870aa1582a4347fe07c0f3fd31460ca698f0225802c1e30b474c1403583ec4c320a11407a41e9785ca0980dac1062001e7c6d8f2414e9800772ee8188113a6f3e36c0b1711b87a05c0c818dd0c548aa60ca681f03cff40db557a30544a0584640c4000f47fe07c0f3fd4425807a0007741b0350619582e05c000,
  0xfa858003b8772ee9f031329a17c2f19505e5781320f0ec1dd672fa4701c80dc5899cf54be91225a5112a4916383aca310a6926d8003b82e25800d90b7c26540046b86f1c0a0bcf8db02d03941000ee1dcbba5f6930aabe777631e450220490e8b88410365042f1600dc42ca08007748c5bba376ec181b99e22c0001dd4a60daf5506b550ee5118e31e21642c003b9774eed769830fb104e2ad40c01e03b88b5f0f54a231e63842ca0800772ee9d19bb24cdca53388714e943706d0d6179ba3a729a60dbb4440b1105bc0f549c3003b8e2218504274477aa404638c700013098355838d19a390a28200229b58036b861e92c88f1262310c000ee1dcbba9d05806f81f03c0881043a2f6578863cf8da735a88260c05bc1e9e929a1782fafa55806caabbb5fa37c003b9774931ad955776f9c8614d0bc17ca082d0881ee5b90c0001f8471af2aa001dc3b97741103006732a660c31e203615c1340341ece83b077,
  0x77437c08bec89f3f218cd3376dc80d82f0640c2551c72bc6a01306e0dab5105b550ee230aa84b5f109dea9cb2910a0a33232643ec853da430869a48bd1a84f8612a71a8001dc3b91bf3a0db0370403f9b903206071caf06604c660c31780361682597d5ec5243c41734437c003b95ec82d0788d116b99ac30e8bb170a4949000ee1dcb6d7ccd44f203206078cbd95e29a0982f97830c6601e85a036bd84312d28226d089b600082d079557ce1dd1c1410001c8d42d47f01b43ba0b1b25557ec273284c88a91a1e64b400323638c846c8d90004eca49375323cc003ba0d418635c376da7906f80077037c089413a60824502204802a36ace13c1e8d400a000ee1dcbba6b6930aaa16776f9c3c1b6626fe42314d2bc1782f80a04c83c3b07759cbe91c45899c1c80d91225cb812c92d1e6cf512b48642c706c80a0004287d94952c894003b8774090f11712c01800d80a0dad60d811b8b133896b3d014000d79c5,
  0xe010ddc6b86e2f839a069f212c08a07816350003ba1a8170320636eae85d114d6e607810022048f45d28df74d0e85f0be000ee1dcbba1a90dc1902f06074c100221f630d189336eceedb9a373d218033b513402100dad934efddfc2101a8000398710ea8147d8001a83ecbb0200446d8398710ea8146a0004624cddd96036c001dc0730e2b38bc000832dc0ddb723a70e8020750e31ae00841402044bb2037c71ba533ed0ee5d80002c03c724ddc6b0981d43887340a3ec003b8772ee9cd04e09e07dc40fe9be6ece986b0bce583a8710e71aca69838d11912685802c915ac07d0fc9380dad08d8046310d4000ee5dd00a0b81922a375742534c1aed31edcdd10200440900f05a74a37caf0d479f1b47da0240cf9c3d00a000ee01341b59a1620ba0540222c7d8007700be008112e31540d8df00057a1d3131061c20ba3774c1604d41b38a808448d4000ee5dd00a0d81a8308d479f1b525c7b7ce1e805000,
  0x76114f386b0bc8dcc881a81503e4647513c044003b97741b21a81a048498f3bc093c05cb303a0620017a01b2cc5ac228240000ac1b40d2ca1140d8000a0144b5816000ee5dd48b022f020b01703856c1a965074114f38160d6178c8b500347b60501100059cb483502e001dcbba624931f4c9e95079ceb06b0bc2c82c05b5fc8ddf98703da1f92701a0db12ca6016000ee1dcbba6e47a0ddb5693f298260293ea56cac86e0da0d9ee1b72ca8504284510c79cd806b100bf8a601a022001dc3ba02c0080380402e0c62d00a0361b03506117c07810022048f31f63511f6aaca68111102101785f56d0096c82d4228210808f014001dc372742498dd83205e1cc389c75ded44088377bc5605f000770ee85f3cf8da3500f020044091a881b1f61821b82f2bc09966892128255a9c0239e8d9fdc540ba7a4a681b000ee1dd370740dc4a72d16a28180380402e0440d8550c22504f0d482cf856a01b000dc1d09d3
]

private def stream2_1 : List Nat := [
  0x1c4001dc3b97740ac0d2fb32102c2ea0e3ec1b83b876424f5525885210231a8c78278be1489441c4001dc3b97741ac3605e82260cc84823925342c01a96431c1902f836798ae9582bee3222845846ae5a91cb1c437e30c6318e001dca444981c04595567684a508f5268201a5c94214c706f8007710c8ae9582e237c63c618c631c003b95da535ab24c0e031d270c700102a059f62b00004588c0fd18a3ac7218e31c003b8772f95ab452086d61a90965a2718430df000ee003be51a83f81916e04c116068d4000ee83586c0bc610e4c8232216c2c01a3192c80dc3f08e0ac2295f1a8001dcc3203714a273586a42312640b8151c80d8003ea1ba0524e1641dca601b0000441281717c06c1001c2b4044003721fc0900d81a39313c0d800772ee83585e564ac41b8be000ee0ac9642c60941280077401c08c898a4dc8ad9699a40a4b31c90341b21a811000ee5dd03102322e7f3d67ca6ede001703856c1a965,
  0x18e0c81802f38e34c6a06a0c313e7e4a714c06815c0d06e0d4229f53acd590a30b0dc1b5c605a00e1e44708d5f108ce5430858382304277d528c8d02b000ee41302b85e56403b5606e388bec0b096c89ac90a2028ad160d7056000d8ad65cd05c4620b1c4001dc9c99040ac1b40d06e114eb38c846351ab075424834490d4000ee4038e07ca7d585a140f2239eda0e7d41dc6a000772ee83286b0d8178c618d6e4726411840b2068159582be0dc22c3f6a401dab0958c634c003ba1fc1ac3605e393208c89840680d81c81a38f0ca22b8c8471210ba1e43834c63800770ee5dd0d418e3f81783206071c710660d4185f344f3c2299a881a6ac10c25b6d2dc56815c0d55a1657b08710c6c60ba120fe201eabcb84ebe0991347b4198001592b502c43bd535f05cad00036305deaa0b0fc568003ba1fe3e8a42182b2001dc4826e47241595d81a114b70e20e21d566a12124388003b91c45617d24c2aa838fb077,
  0x2b6320113560e61d50689212a70864000770ee4b881a190640640007725681103a3ce56c003b91f6f85ab15a000ee1dcc892dc5c0f383a278001dc3b9774070129702e201c0d1901901060590a91611816c603c47a43005f4708d84c8a4424104000e22028384a09212a70885000772f84f383b6e65f5bb3776f25288207c13303c50095812404003b96acf85070d84961dc4b40f1c4001dc08b118b38e10851b0001dc3b93345c1741606b6bec61a317400123049f050f8c4ab76122464bd20e6e6104f3841000ee1dc8fb1aed5812afb7c302d068c808c0b509085402b38458c8000ee1dd0e22def547f93c2108a5150d8288429aaa281161e864290190001dc3513ca2144385f0ba6fd2508b1c40003806e34435c003b87741ac3605e822610c88570b6068b881c04522c330d381502cac1f1114350002334628dc460d3000ee653158060911ab07000ed5c330008c718418000772ee8ddb88714dca53066,
  0x226001dcb11294f948a00001d0b00cc0f14806400021858b88df00e03225a0780e00044c6194a6ee1f1bcc0f208f59f8113000ee5f2b112df02c4c87c81e7d9f83f412c2923f20e6ae21cc12140bed6489859306fbd602548103ac898007732211e113228de144b7a4a894c6291300015c2caf3306001dc3ba2ec608c2060304002428593185d8003b97d2c4a07c9c0dc1dc1d20d2de001dd06b0d817a089849166442b85b034ae5ab96494c34c5189e8ea590003b92c834e0540b91b1c9ac1e807659000070988bba05c8d2c8001dc3b91a84f0640070824a65310a6ecdccf38227c25c40d16f114278d604100030ca50a3214001dd0619f8788f282d190001dc8c8082428111e75820e9b981a6ec5bca540b0f8fd020800770ee4b216704a5c40d16f32102c8504605b180f485f4701f04c9f4214001dc3b92c0bec4409559a5bc003b991679db9b7618702c85167000ee5f09e76acdcc80b76186590003b9,
  0x240881159d626e274003b97741ac3605e822610c89820ae06a0d8301a70352224c94c1c03f3136ae93a2108c8e219a22022040facbd083000ee420820226d58b211e58279c0d3f96e6dd841c0b13b2985194a082001dd09d0d41867e3d079a2983e0943ec8380e10113a001dcac20680d8bd03a7e88383c8925ae2740008394c4a4a51b214420c003ba3061a830bcd14c2504e94a6ee6b5070806f220c8221281220c003b958430c1a0360ea5e90903a12e24907183000ee1dd06b0d817a08c8b308534c885706006a059818140d81a9e93d4d61b983a140254443762fa6948f0a213c6e08f000770ee5dd02f582560d085e23c5bc4048f8129608f0001ea3c61096f000ee5eb1643ceb05b981a6ec4520787b0ee1f0df164000ee4039643cedcc16b7622844e530a210228c8542e89e44c003b877444c3506189f3f0cb01a03302c3e35981e7d9eb0960390edf847e41c3fc7d14881021c1d8eb57ea5033bee,
  0xee1dcbba0401b0350617d8d580397c2dc4240e0353ea8503c820000ee8d6c0b35e640114890406080385e1c4080003b8772d580397c2dcfd01a8794286bc003ba3206102f02291208071007320001dca4c106424039555f68380d08c116be8e11b01006b4003b813c228d61ac00064089983320002383f93d268400190308640003b9045224bd007078640f481a05118208158106640003b8772d5803b572f85b80e0353ea8503c18400057cbe81c2be00022a0d8ec284c1800128254491c2226001dc4892f8072068452dc0d489c4f916425f2964212001dcbba7d27d5ab3124289303c08e6ae8496a98212617df8b5992c3fc7d13a92a4689933d7b6274a310952e4240001a2f213489cb47cb2b8b21130012d00e1f6462838458927b8590003b8772ee80c9f56ac8512587811c235abc2930422c2f9b77e2d664b0ff1f44ea4a91a264274353ca5f044c003b9774f6d7f33a4a8518783c4786a5950107,
  0x94c20d1889e1468c23a86b0bc068c88a1000ee40d8522d21041d1d63d01d5c7b91142f967f39291806c003b8772ee8fab56616e49c986d0dc6dce08851146c1ac07e100b961d93a28c87dca3db1c0fa85080011a230d742910071045000774aca208600ea001dd06b0bcac820800772ee80d96907479c3585e56406c003b97740ec241d62d079cf405b0b01ac2f18d034560180d303606c003b96e4d79c71d605600021be1040001dd01105607c0f04105e57c2282094c20c3a86c89e8c0948a31450b8088000ea8c4949ac0ea0004888f0fa6c041800770ee83585e1066444509e146068dc075000ee81011341a60c50875140680d086c9f88e03dc0f040001dd1820bc17d1c4170f668cd0000772ee8104703401a830c4f7d8069ab45700e080003b9774fe4d095f9166081bc4c0441782f807212641751a20b305d7b20d10e361009a0000ee03d07959c6fc42990000ee57d81a5f46802caea0ee1ed07909,
  0x770ee5dd1d30720d84c1686ae8356d05d12675d258600ce23045a5136e238439f75cad92431695f6be80d039000ee6524966744d0b48000e01b8fa1f68fa2604c000770ee5dd166868ed1094a76ae835d98939ec92db888c11674dac1b7360180338850fe628c7ae53ed295b20fa28d21a4bca492cce89a168000ee43806e474598003ba0d6178329ce318ae434032000ee1dd01b0d81a830c4f9f929ccb01a0651fdf601f03a02cb1966036001dc9652d727a301d63cee3c2d39101620c94b0b15e02c0000b8167d9f407a7a802c003ba0c202c534b495cc0805800772eea1580b6167d5ab3f8858e48df2510da230472f884efc498934274518a434843e4dc058007721481d9e72ca0007f02b0641481016b2c60c8003b91425960b48903a07e4581b2c6598f401a6e6561bb106036001dcbba904d78e99bb056f94270202c60c89306b0bc645ac01a9645612224c1181f907165000ee0b296306c58c003ba,
  0x1a07d83e032000ee64e1f09501341d38f3cee4423b923ec7d4fa09718a001dcbe5740045ab06617a7d4f406d0dc0e96f8bd000ee1dcbba9392a0f81f5074e3c3686e3cec2dc89b77b8d5c22b9310af08451b06b01f8403597e3254a30ff7b6c91ca1074402f40049d07405c5e00082c258003b96be0980e416938d85b11e71a4dcc1db7620c1f04cc0b072dddb2b79479218821137acca070ae51d708433000772f951e3566f0fc1bd2534a82f4580c54f60e4003b97741ac2f416322068191e83bedcc1d83a6ecd60be1067ac0be05958814d5a633907e02584cb8f478dddbc37a4a83c472c214f62f019000938132541583e01602d8661a60c8003b87746edc702b6e4d79b04520405ba533e56c40ccea97c9020c8e40390d418627cfc94e6580d1d739715c3385106c58daa1687d0018030007728f0fb08e2d0001dc3b97741e0368068586dd2588611d296138fa274518a413423486ded13e176a7803000,
  0x12e001dc81c950e418938f8145991e2df5aa22c19000770ee5dd0320d81a830c4f9f929ccb01a0171c1fc9e7084098eb05971e199c8b9212420c949ac4610b85100b000ee0fa1963167d42f88412425de847e124002533e58687d5f43f85c8198000660162bc419293588c2170a2016000578bd9187d65a0af000ee5c90c5722e3ceb03a944d543d0bd000ee40e35f04d2a27b17c6aad85b11e705cd8db2ca26e72184fb766b2ca5bb8eb6502bc003b8772eea533e56ac198fa86d0dc6ddee35510a0ea164295c879d859d6118116173580fcd65f8c2792a518a43da1fec90631076908809b866000ee40e39004d2a1aab8f3ce0ee512bf0f427c33bf06b22da440e40cc001dcbba0c22f0f384504c5aceb00b0b2199c78c572220c94b923e62bc058003e87d4fb097114001dcbba94cf95ab1f5616fa03686e858f717a88a11cd6172bf184f2549d146290f690f8c626ed2033000916284190bd0cc314b540b,
  0x6ec52a1607c12e001dc8a1114e49c8b8f3acdcdbb0c32941f03c8007741ac3605e1426440d1582c88ddf4836000ee1dcbba7cb299ab0320d81a830c4f9f929ccb01a2f20d81a4a82c6850fa8780da1e4dbc2c10c92d88af811c19df8b5984eae15d14828c4ea4a8e4234a885d8c6264a79a432427c369112a126e3c05a25d064001dc83212ec48f4179816dcc0d20e6ed028ac39071e8f01c88b8d40c8003b906c0d25417a2c68504c2121141e5aba0d0da931f489311cc444baf919a759b9b766f02bdf51341c0de92989700015c2cab819a001dcbba03524033ab85752947f8fa28c4204b9d66e6dd9bc0af9284b09a14467225c003db6f495057800772eea42b8f0aef089d39184ed65c99341c84684eb3a7b64c85a3945308886693e92625c003b97741ac2f1910340c8ac1f5625311f4a4c0dc1b64e1630680d9ac07e6ae835ee0970b624c341d691d245f89222643e8a3c9b1fea4c6e8320006315d065,
  0xc33f05c1e732caccc29cb9ba164ed2513381267308d5c483dac08b850d5613c25256d1c7e006000ee1dd4428d6accb61cb0c018403807000ee5c6b5d71cd78eb00a000ee1dcb668dd0de7b15c8da79e6bb7c04edf4ed17a42a1a21c88d49c22e6ccda83801c003b8774dc40380c6e8dd9bc0063921b03506189f3f0cb1d801072cd49860da16613b553943b67026b4c847003000770ee5dd07088401e35b8629ea30551d82e41b06004c0102bc70170352574981164b609c3685b3b45ea6cafc2504da0e0f6534354030007713d9d03710140400181286915408b8d6ba0080d80612d2240596e0651c24597989e068010009ea0d1dbbb5068001dc3aa766eda7b3710140400181286915408b8d6ba0080d80612d2240596e0651c24597989e0681a0007720c81a17903513cb51e8143028ac40b6e6e410737671e44dbba3c0640001a4a89380d83cc4f12e20c94a303590b851034000ee445392722e3ceb373,
  0x86f0f903885498231270683b49441385b3a4068003ba6e0dc40780c6e401ce48619f8760e583706612cbe807000ee1dcbba8d71c0551d80c01852224c0dea303f04c9645c00404e2c46a5ac0270da2356e007000ee5dd0126acc1c0a36e1f13883806f9821fc030640c6e85d00073981b27e0b862272e6eb5877d04c1fa51414168461d141e0a80300087d10a1bc6b39735c0886277caf024007000ee1dcbba00ce8dd00073981b03506189f3f05c24b622658c29d83973742c9da4a26701e8499cc234b9cba41ed621208b95b0a1aac2727250a1292b1daa692b0a500c001dcbba1f0f961bc426221ac3600700e001dcb8d6bae39af1d102400003c3700e001dc1709745b01f011000ec180810000ee5f2b5660f0f8380f86dd1b988cc18da930058076b0101718ca00e001dcbba11a23035b1242a938144730b674805800770ee5dd3a474a0285bbe56acc1d8586f9c42003f8706dce9e6080600e7243606a,
  0x3881dd2705f330b1030027000ee58386f1f13883807f00e0300881a0110de6bbe677c02c088007752c8fa86d38904dac06b89a068003b97751ae2143762281c35c6d6b09300580b000ee01dca02b8020088007705757180896401c003b9774e5dbeb6870ee21c53ab6d4eb5b63af020f940301a3b71c0039cb0c818c313a185a769d0473022ef8e9015028e30cfaf684616e098de6111a66e07088801800473036001dcbbe6b013209a426a8bd437c3e7da1b40880002201c038007741867e4a76f6760e580406613c2597c034001dc3ba8d71c0e59d89f818008b8d6ba021c735e964598e904e59eb8839011000ee1dc8110350dc270150292ca191992e45c4c3af22bc16dc64238903780da449fa56048811000ee47c0700df0fa2381a6cc6a1791c62b03f40106d11abdca2cdb3b450d1221c2064e10f81b000ee408a44816f3e36c6e022001dcc8909cd620981a48902de7cd5034001dc8f89c41c235c70,
  0x3f2a8a583e000ee1dcbba2b8c450a86b0d817a09b0748a0b44e08740e0dc003b82ba0225917208e148bf032000ee8378f80e10f8038370340c80406b0d817a1bcd755d301df05801602c000370112ca3a2e20a40dc003b886e5726604006e001dc3b9774dc4060aa2ba02227cb22e42ac2381360e7bcbf17b0bc1703706d090930db8270e41800399756c2382f9c40661dd270573acdcdbb3786f42bcf71340260015dac40ba09c0006f51cb643f813000ee1d73ac02207c559700745b00615d2e402008800770ee80885e0b809c1500c064f90f786e0da6de3687202602227cb2035134c98776b075d274130b28501b033255081df811000ee1dcbba0260521b95c3de7958883a0c01843bae03ae93a098593f80d81992a840efc09800772cd19b0ec06c001ed8e01bc4a940833000ee4378f8034c4404437064001dc84507679c15000770ee5dd0541545740444f9645c92604529e7bc3706d36e1c97188e,
  0x498171ba9d16e6e3cf6b91724044003b8772ee9f2b560280440980b08a0b0558470a30dd839ef2f6e340405e0b8f903706d81513e269934986dcebb5810ce3c460337221d02b95033e1640580012e4aa103bf0e8001dc3b9774ea8088b4058e34044b22da1d03f2440bc171b5be489a931b49d76b07bdc7c13118291c89fa06621c4b8572a067c2c82c000ee00d2d10e41d0003b82b8214528740db2c56402c058001dd06c0c33f0f28b4000ee5dd3aa02221588bcf488171b5be46d2794f78600dc1dcebb588267e81988712e15d7baf50b22940024e06c1644b80023e4a92a087000ee5dd05e8c11ae1ba448171b5e7a0710a00022c7301113e5917b10a11c22800770ee5dd05f0361f81f05c6d6931b49fd3de2383706d0ee6dd0707210a000519580fc001dc3b9774b4588c6d0bc9102f800770ee5dd15c86e06c2003779e0f82f05c6d6f90f2b690c27f4f7a4c0dc1b43b88e36e83839045000ee583a44,
  0x77802c0027067e3d49eb4008a000878dd4b40c80000b0580c80580089e2d00443706e001dcbba0640dc558470a30dd839ef2fce340405e8a0e482944d72275dc7832000ee41b84571a0202405f7341f9cc24406e001dc3b97752ccb896d0bec1cf78600741fa283920ee8ddc8c1371e7e8eb81b090001dc83710a12188b9a79ee6122037000ee5dd3073de17a28398622795cdbcf0ee181cf23346edfdd64136fcebc19bb173eec98b848000ee5dd03779e9102f36b8a0da4f29fd0c104d1b837000ee1dcbba0992c80f0967527bcc800860e00cae0858a0101889e50ee18119abf55c15c228007723e1ce43e0642ac2385186ee6cbf17b71ae60241d171ee45c91f71147c444832000ee5dd31140e1ac2f46d46f300e888910c16003a151a72f00dbbe0980c8003b86e203c060322c42a9c680889f2c8b90ab02204d682e51100b0004b4026001dcbba0227bd83b920b8e4461b8f6ec759b9811000ee5dd28c,
  0x8a113636a3d6b3016098743802644b800770ee5dd3cf34a030d207413c244dc2e06aa18cf403b0ee1ad7585b0ae7a840800772c4455c9260f1424b0e822a9e03b800772eea1d84804c2ad073071164e9aab182881d0000c90900003806f5c40b0003b8772eea35ca88e00dc05be59681200405f9640b02a8560a92f9a899632e750e88881081a03581f1561d0ce2452fc5c84087d0ca03169a804b438d32a6415a02c001f638070c3c074000ee82882c0d7134160008151b4f885f0008dc440954088cdd73ac0a2001dd06b89a130003b8774114ae80c08e1565f2ad09000023ba96f88dc440954088cdbf37f08e001dc3ba0c019035cbd89a649a885902a220421a7384fe1fb9c308e00236bcf8dc1140035046ed980208812af58fc2336f8df9bf804000ee1dcbba6ac05005bbd0aa1582a38997cad1a89d43a2ab58204c8da2ac042442e4adc7c00c0d65321f43c0650183907d716bf9ac24c08a45c91120,
  0x772ee83a09032c8284b9ba12683dbf03b57e192770676ff3c4f5b2c6553985c897000ee1dcb71018d59b998697cdd678b76658de47010412e001dc89b0f68e92105a0e8001dcbba6251b6058741f025c1309e010d56658630bcf6013000772ee9712e3090030559df0a92004b800770204dcc75978030131b441c22c130007741d00440a12e1542a4be4721d0003b813c28cdc081000ee1dd3cf102b8c0607419501cd20ab6ab2d82b074000ee1dcbba13c08668adf370d54318563d03183c09a1026957002e0181dd8385e102001dcbba5b80d5700915581ac2f2c53c0da5b636f982865960b9182381392767603d932b7f758df9d78c6000ee8160a50d81aa27cfc954d54042e20da3185c3cf14a001dc3b97741a8309ff32c2adb4b1116e2925d90d0b26f0f583518c001dd0546d62dc003b9774c4a05c6d96a25c2a85497c8e452800770ee5dd081720e340438f4741711e097018b8cdc8a312e001dd05e,
  0x97a4552d00d000ee5dd07f87c241d000c496e142e0630700e00046d8160f6278b8010f3c1e800772ee8bf1df0a81782e3903d00f44ba4b6221086d00814a0f4003b87746e4dc08101822d714800ec4e98bb19204368003b8772291259b75b82343c1aa5c00303bc8014a0003d09e352b890a00c900269f20778f0d6052000772ee83e0f8146265e797e5c4e34040a471e5fce123c08422c3b13a62ec6481097000c6d8f9020ec000263e447a0bc003776ecdcdb884c7c88d8130007742941306c0d41867e44f6aa02006bcf170034003b977400cbf0f857cc442102f01a23dec20a0b8191df03c3b8164c480c87d3224b25a22a034002e282e20a5f35941d2583b115910034003b97745f0ff82f6d2c445b8976b203001ae27e21eca41a664024c810f951e00c003b8772ee85108f01a00d5a1964142ac6aa360c819e789eb659398608e064e00c004be9dcd617583b0f61d9078d5000ee0d21b30f626c003b8,
  0x4617d63b513de77cb8970092154300f80bc1702835837292d5f88d1180302bb0d9011402cc962624bd9a8ec1c69f01f800770ee5dd3120d81a830cac8ff0d4cb0082bc241888421561fcff838470924160729c4148fa8820da171cc4276aa92dcd8ed2623a093b9d07e6f10708c070001dcbba1001b83604907e92d0a1d611a1699c2e63390a07b31f0ec3e48122d14a25c5c8a8220d191193b07e001cfa95272508a9b4d69855c5c80019c33d928a5000a8d4e93b12e001dc9d10b4944ee8860926f041000772ee82a4be3a21fc000820fe0e0e0838000ee47c1ff03e2adb482e2962d05b961144f241e80c12024c47a0a12e3543da3659219c1e1eb120001dcbba6cebe0e13556d0192770933cf3c595b2c2222e460a721260003a09712023921a410ce240002d23740e849a0f12e001aa80307a001dc3b97740700e97c2e00840682e07a500ffb120583e0360619f913d888080708e02a4be46a03264496,
  0x9dc658060675ca7ac1e038000ee1d72312d4839b888f30af342b852000ee1dd06c0d41865647f79a6582401f156da41197e16e0b85a3590a00325f4ee1aabac3dae25a423c24000772db11b03f0cedf8f5a0f984fe0421a70a0001dc3ba3f6df81f85497c1fd1a81c03a030b802397a355002eb992b896908f090001bfa3207e001dc3ba89e0840f81e6d208c5ba450c019035c4d32edc42b16a070000500a25c408c003ba6127ec2a37e466dfc10800770ee5ab01401a0e236c0b07e021e78b809008411ac7320034003b8772ee8af3ce0920b8db81f156da5039616222dc2400c0d732c284c86583c0700585f08fc4889a0aa825213270c414824000772ee83185664e7a029078826c12638570b67a82c0007723192103a0d10e4f50650a4001dcbba0df2d4b30580b6fc8f5091486d603183b3d0140003b977477c2a05e0b8109259f53de1f42480096b2d868371084001dc3b977513e050816087d41081e,
  0x100ec2403a06a180320523ce15a5f4ee32c03033ae50780e8002330a4eb029000770ee5dd31546e1542b4be32c1a0f58353c8ab40e035000ee1dcbba11028103b575c46dd0786811e7ad0586a06a0e95f8600c89181d00077418c2b2310d4001dc3ba0d61a8440a06aeb88dba0f0b623cc420b0ca0e81dbdd57e1581d800770ee5dd1df62a8dc0f8550ad2f8cf1960cac301d9e80d4ab4b801c0d40001a8679901a9de26a14e1a80012523a98835000770584c301c0d0af033800774b9dad00c0d614dd606533c1591bbae14083c2980061814d8a888141015710530000ec0d97f5a6b780e3f33ecb883c053000ee1dd06c0d4186564358fe65824249470f34040530fe2104405430c69c0e81c990030b84bd4b4d60870350b083c3c20c11e168580ad4e80740040e4ea1680003b9a05d42c00003e2acbf31605c120003b8772ee87c0380101201081f156079b48232fc2dc172454801803206b75879c29056,
  0x1f091122a4012a020003b977401a4480b01b2d1f281d8da03c7c0a379e1f04c9c36ba0205044f02877c0f2d905c7d971b5f0181311db610ab2f803000770ee5dd0540bc170f402645e1751b06089a66006014000ee5dd03817077db48ab03c07c1d17e1400b90383c02a03c0a40a102d6a3a84c5ce5d0c0bdf3ec2518a01c41c149bf36c980dfd1d85b98aaf83180f000ee1dd0550ad2f8cb2e90d00c8ce0650a439e10a76166148004e64b42b8562650a4001dc3ba2260f02a85697cf344f07a5c6ba4fb00c0100702617f57f1cc1e000770ee9b64c06df3041d8600c81ad78a3e1a0021b8cbd0af2fc1e000772cb5ac11d4fa2e85d9254d2a1d070c213ca181d8007706dd7109e074001dd0540bc1711c0d07c8dc41c000772ee80e81501e0522784c04277c2f05c3320740001e03e60239b1511028202ae2042001dcbba2260e00eb5b07477c10854730e71cd81d000ee1dcbba6d20780f8ab2fc2dc17053,
  0x2e25ba6983c018000ee40ac134887147c43e11203d0382d01e001dc0a0110b3c0a800772910e28f81222257920777c118250402f603c003b87723ed2206f0e00307c02c38ab3dab81e10cef9ac18702a16dad00d000ee1dcbba0c019035c4d97b3b8f22b56a26680a8570b2060058fb0e4bc9222f63502343800c1f13021f02c0db160ec2e52244b89225533a958908b59d6ff0058004628cc4608b702e01bf1d803d3027882d2c2cb8140f61dcd50f728211c4897280b000ee8362ab00a001dcbba756e5dbeb6870eeb4ec3af0c01840800b87c0052024548825400800770ee5dd09c13f1b605a9b60ad40fc8616cc0882184b052004010052baea80c3ab33472c318624820040000d8daf3d0380b09a8184f06d35002c003b9752df0043876fa02d7da440301bc3800c38b04dac0155ce1342504f77c729ab9870b2034003b80de1c02716c5c4100060000e21ce3ba0609a02c003b9
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (1270, 0x40000000000c40, 0x4004000000000000),
  (1272, 0x41080000000024c2, 0x80000000),
  (1250, 0xc20, 0x50000000),
  (1218, 0x1045401142042442, 0x80000000000000000000000000010000),
  (1274, 0x1004000002040c82, 0x201000000010001),
  (1276, 0x1004000010040000, 0x400000000000),
  (1275, 0x1c0, 0xa00000000000),
  (1279, 0x4000400100000940, 0x200804000000000),
  (1277, 0x940, 0x2200000000000000),
  (463, 0x10000000080510000, 0x4000010000000000000000000000000804000000000),
  (491, 0x40000000000c40, 0x8000000000000000000000000004000000000000),
  (900, 0x8240400102000dc2, 0x800000000000000000000000000004000000000000),
  (1246, 0x4000000000000000000000000000000000010000, 0x2000000000000000000000000000000000000000),
  (309, 0x4100000041000000, 0x200000000410200000000),
  (336, 0x4101900141880000, 0x0),
  (339, 0x10000005100000051000000, 0x5000),
  (341, 0x10000005900000051082000, 0x2001000),
  (608, 0x240000002400000000000000, 0x800000000000a4000000),
  (680, 0x80009200901100000000, 0x2011010),
  (247, 0xc40, 0x4004000000000000),
  (253, 0x401140010000, 0x80000000000000000000000000000000),
  (337, 0x80820, 0x2000000000200000000000000000000002000003),
  (681, 0x204000011040ea2, 0x10000000000000),
  (682, 0x400041080000, 0x800000000000),
  (683, 0x210c01000000442, 0x0),
  (876, 0x82020, 0x3000000),
  (666, 0x40000, 0x102000000),
  (859, 0x90040c62, 0x4000000000000000),
  (333, 0x40000000410824c2, 0x8000000000000000),
  (472, 0x401002000c20, 0x10200000),
  (477, 0x2040084, 0x80000101),
  (497, 0x401002000ca0, 0x10000000),
  (755, 0xc0026, 0x40000000),
  (770, 0x10003100310000000000, 0x21000000),
  (823, 0x3100310010000000, 0x40000000000021004000),
  (916, 0x40004420000000000000000, 0x800000000000804200000000),
  (1196, 0x800000009800000098000000, 0x180000000000),
  (207, 0x60014011820001c0, 0x80000000000000000000000000000000),
  (296, 0x401100000000, 0x404000000000000),
  (593, 0x200401000000ca0, 0x1000000000000000),
  (331, 0x4200000066104000, 0x4400000000200),
  (335, 0x90000000900, 0x400000000000000000000000002000000000000),
  (492, 0x202000006120000, 0x4000000000000),
  (208, 0xff00c004360c0984, 0x400000000000000c1000200),
  (218, 0xf700d00036000940, 0x400000000000004c1000200),
  (238, 0xff00c000360e09c4, 0x8000000000000000400000000000000c1000201),
  (190, 0x401000000ca0, 0x1000000000000000),
  (169, 0x200825c0, 0x8000000000000000),
  (177, 0x8004000400000820, 0x400000000000),
  (195, 0x7100000071002100, 0x10000000000),
  (209, 0x40004011c20009c0, 0x80000000000000000000000000000000),
  (268, 0x20400040c000c00, 0x2101800000000000),
  (318, 0x7000001171002000, 0x400010000005000),
  (493, 0x40100000401900000000, 0x0),
  (436, 0x7100000071002000, 0x10000001000),
  (536, 0x104018c000000000000, 0x880000),
  (540, 0x4018c801100000000, 0x888111),
  (8, 0x514c8011f3002000, 0x8200000000cc8115),
  (495, 0x120a000940, 0x80210000),
  (563, 0xc2000000c2000000, 0x0),
  (639, 0x51000000000000, 0x40000000000540005),
  (651, 0x24002400, 0x14000000000000),
  (675, 0x421001006e002c40, 0x200001),
  (229, 0x51000000000000, 0x40000000000440015),
  (601, 0x60000100e00000000, 0x0),
  (591, 0x420401046e002c40, 0x400000000200001),
  (606, 0x401000000000000000000000, 0x10000000000000000000040000000000144005),
  (613, 0x410051000000000000, 0x208000000001010),
  (200, 0x6600000066000000, 0x2000),
  (191, 0x10000801140110000, 0x4000010000400000000000000000000400080000000),
  (202, 0x7100000070082020, 0x10002001000),
  (203, 0x10003800900000400000000, 0x200000000000280008040000),
  (176, 0x421000004a000840, 0x80200001),
  (201, 0x6600000066000000, 0x2000),
  (213, 0x400000184, 0x201000000000),
  (219, 0x201a000000000000, 0x100000000000b2010),
  (232, 0x4290801488000800, 0x10000200000954201),
  (246, 0x7100100071000000, 0x10000004000),
  (259, 0x10011001100000000, 0x400000000000000000000000000000000),
  (233, 0x84, 0x201000000001),
  (170, 0xc40, 0x40040000),
  (280, 0x400140000000, 0x800000000000000000000000000000000004040000),
  (293, 0x400140010000, 0x800000000080000000000000000000000000000000),
  (308, 0xc000000000124, 0x200000000000000),
  (329, 0x4001401100000000, 0x200000000000000000000000000000000),
  (332, 0x400000286, 0x80000000000),
  (397, 0x10c000000000000, 0x100000000000d0101),
  (412, 0x110000c01100000000, 0xc000),
  (319, 0x8300000002000940, 0x30000),
  (330, 0x60000000e020c00, 0x4000000000000000),
  (443, 0xb6002000b6000000, 0x800000000200),
  (255, 0x10c00000000, 0x100000000000d0101),
  (165, 0x10800001140, 0x201000000000000),
  (168, 0x4000401100004100, 0x200000000000000000200000000000000),
  (194, 0x8001801100000000, 0x200000000000000000000000000000000),
  (282, 0x9400442, 0x4005000000000000),
  (241, 0x40024003e00302100000000, 0x200000000000000002011800),
  (306, 0x80010011000004a0, 0x400000000000),
  (374, 0x2000000194c06c6, 0x4001000000000000),
  (410, 0x8800080089000000, 0x201000000000000),
  (530, 0x8000000090040000, 0x4800000000000000),
  (290, 0x40024, 0x12000000),
  (442, 0x1001100010000, 0x800000000080000000000000000000000000000000),
  (460, 0x410824c2, 0x8000000000000000),
  (462, 0x140000019400000, 0x200000000000000),
  (361, 0x8001801182000000, 0x80000000000000000000000000010000),
  (403, 0x9900000099001000, 0x180000000100),
  (181, 0x40010000609900000000, 0x0),
  (444, 0x88008830000000000000, 0x300000),
  (528, 0x3001600900002006, 0x800000000000800),
  (260, 0x8000000002020, 0x300000000000000),
  (279, 0x908000000000000, 0x10000000000090901),
  (104, 0x1080000020007c2, 0x80000000),
  (426, 0xc0060002c000000, 0x244000000020000),
  (509, 0x680000003d000144, 0x201000000042800),
  (183, 0x40000000000005c0, 0x8000800000000000),
  (243, 0x60088011820007c6, 0x800000000080000000000000008200000000042811),
  (466, 0x801180010000, 0x80000000000000000000000000000000),
  (544, 0x200801082122, 0x0),
  (67, 0xba00e01089182022, 0x2080402068900),
  (340, 0x200000000000284, 0x2010000000000000),
  (267, 0x8007d00180170010100, 0x80010000400080002801),
  (266, 0x280000006d200104, 0x3000000006800),
  (351, 0x9001c01140080000, 0x80000000000000000000000000010000),
  (404, 0xb800c0116d080144, 0x80000000000000000002000002012800),
  (533, 0x280000000000684, 0x10000000000000),
  (548, 0x30010000000000000000, 0x80000000000180000002801),
  (242, 0x10060000000000000000, 0x80000000000180600000000),
  (216, 0x80000008d0000008d000000, 0x0),
  (300, 0x920061818d3036a6, 0x9080640060100),
  (320, 0x8a01600188300686, 0x0),
  (328, 0x8a00018099301280, 0x100),
  (375, 0x1080100, 0x201000000000000),
  (437, 0x80018011400804a0, 0x80000000000000000000000000010000),
  (250, 0x9080000, 0x201000000000000),
  (22, 0x1041184, 0x80000),
  (21, 0x49004, 0x44000000),
  (35, 0x490e6, 0x40000000),
  (48, 0x11020411e6, 0x800000000080000000000000000000800000000400),
  (36, 0xc0126, 0x0),
  (189, 0x41204, 0x400000080000),
  (343, 0x4000000240241c0, 0x8000000000000000),
  (222, 0x40000800860088142c400284, 0x212100c000a800),
  (344, 0x80110000, 0x40000000000800000000411),
  (198, 0x11401111c6, 0x10000080000000000000000000000000080400),
  (47, 0x8000982100001140, 0x200000200000000),
  (210, 0x8001903100000000, 0x0),
  (211, 0x114c0811c6, 0x400000010401),
  (214, 0x200000000000206, 0x801000000000000),
  (215, 0x1081140, 0x8030000000000000),
  (225, 0x2600401025081346, 0x8000000000000000),
  (256, 0x401401141001146, 0x80000000000000008200000000210c01),
  (315, 0x401048080920, 0x10000),
  (345, 0x9081340, 0x1000000200000),
  (346, 0x401048081340, 0x1000000210000),
  (358, 0x401c011470813c6, 0x80000000000000000000000000010c01),
  (199, 0x4010400801c0, 0x800000040000),
  (265, 0x1c01100000000, 0x200000000000000000400000000000000),
  (373, 0x4000001a4, 0x80200000000),
  (385, 0x4000011a6, 0x80000000000),
  (13, 0x8c00000008008862, 0x4000000000094000),
  (24, 0x8400000008008866, 0x4000000000094400),
  (275, 0x4000401142000900, 0x200000000000000000000000000000000),
  (366, 0x2422000000000000, 0x8000000000000022a400),
  (285, 0x114e0013c6, 0x800000000000000002004000000d0c11),
  (156, 0x159004920080110a429000, 0x40000000000080001002201),
  (274, 0x1140, 0x220000000000000),
  (386, 0x42000002c000000, 0x200000050000000),
  (350, 0x10401142, 0x10000),
  (387, 0x60008000e600160, 0x10010001),
  (416, 0x8810080001c4, 0x20000000),
  (427, 0x4000000000104, 0x8400000000000000),
  (264, 0x8200c00088200282, 0x80000000400),
  (399, 0x10801c0, 0x8002000000000000),
  (415, 0x30010001000011a6, 0x800080000000000),
  (130, 0x1104, 0x410000000000000),
  (31, 0x1140, 0x2200000),
  (42, 0x1002010000, 0x100000080010000000000000000000000000000),
  (64, 0x10041004, 0x400000000000),
  (116, 0x410041124, 0x200000000),
  (160, 0x801100001184, 0x400000000000400),
  (354, 0x2400a4, 0x80000000),
  (356, 0x401002000000, 0x18200000),
  (357, 0x200000600000000, 0x801000000000000),
  (151, 0x4008000244209c4, 0x801000000000000),
  (359, 0x602001224020000, 0x80000000000000),
  (56, 0x442c01306000900, 0x200000000000000000001000000010401),
  (149, 0x104, 0x4010000),
  (187, 0x411a4, 0x300000),
  (196, 0x40140110e000940, 0x100000000000000000000000000000080210000),
  (137, 0x402000026420000, 0x0),
  (188, 0x40161110e028964, 0x100000000000000000000000002000000210000),
  (101, 0x40808e028904, 0x1000000000000),
  (145, 0x402410906420924, 0x0),
  (174, 0x80008200801102000000, 0x400000000000000000000000000000001),
  (204, 0xa000a0, 0x90200000000),
  (120, 0x1c01126421184, 0x100000080000000000000000000000000010400),
  (51, 0x4210000000000000000000000000000000000000000000, 0x0),
  (1, 0xe0, 0x1),
  (9, 0x1002110000, 0x3),
  (15, 0x1002100210000, 0x40000000000000000000000000000000000000000000),
  (17, 0x402050000, 0x3),
  (26, 0x810, 0x10800000),
  (6, 0x24000000200a2500, 0x80000020),
  (25, 0x4600000012025990, 0x1000080000000),
  (41, 0x401002000000, 0x10200000),
  (50, 0x8284800002000000, 0x10000000080800205),
  (53, 0x8002a000a000000000, 0x220),
  (38, 0x100030403040, 0x400000000),
  (61, 0x8204000406020d00, 0x4001000000010000),
  (125, 0x240241c0, 0xc000000000000000),
  (132, 0x2048000000005c2, 0x400080000000),
  (134, 0x10000801100000000, 0x800000000080900000),
  (179, 0x600801c0, 0x800000000000),
  (16, 0x8201800126062400, 0x100000080000000000000000000000000010000),
  (18, 0x940, 0x2200000000000000),
  (54, 0x200805c0, 0x800080000020),
  (49, 0x100e00000000, 0x10000000000050003),
  (3, 0x80059005000c0000, 0x200000000010000),
  (68, 0x20000000000005c2, 0x8000000080000000),
  (70, 0xa001800120080d52, 0x200000000010020),
  (75, 0x4010, 0x100000000000),
  (80, 0xa001900120080000, 0x10000000000000000000000000000200000000010000),
  (94, 0x20000000200a45c0, 0x8000000000000000),
  (43, 0xc000c00, 0x5000000000000),
  (118, 0x7206401102000c50, 0x10126205),
  (182, 0x0, 0x400000000000000000000400000000),
  (128, 0x8000000004100, 0x8400000000000000),
  (115, 0x204000400000000, 0x6800800000000000),
  (154, 0x18000000000812, 0x4000000000000000),
  (2, 0x82056108af001d42, 0x1000200000000000000100800000094225),
  (37, 0x3001001100004840, 0x10000400110001),
  (46, 0x3002001200004850, 0x400000000),
  (117, 0x40000000620000006200000, 0x220),
  (163, 0x620840110e801c42, 0x8100000400124205),
  (217, 0x620800010e244d40, 0x8010000400000224),
  (60, 0x82056108af001d42, 0x1000200000000000000000800000094225),
  (146, 0x3305410c42001952, 0x4000000000044005),
  (126, 0x802060900, 0x100000000),
  (150, 0x28082c0000000000000000, 0x80400000000),
  (65, 0x60084011820409c0, 0x8002000000000001),
  (72, 0x62088000860609c0, 0x8000000000000001),
  (34, 0xc000c00, 0x5200000000000000),
  (62, 0x2021200100000000, 0x2000000000000000000000000000000000),
  (79, 0xb025610dca001042, 0x1000400000000000000300080000090005),
  (71, 0x6000600004000c40, 0x50000),
  (87, 0xe021700e88000810, 0x10236005),
  (89, 0x80019031000000000000, 0x0),
  (105, 0x8011800000000000, 0x10000000000),
  (52, 0x9001d000c2000902, 0x200000010000),
  (32, 0x8000900082004e90, 0x200000000050000),
  (55, 0x60010000820009c0, 0x400000001),
  (57, 0x80800000c000d00, 0x8000000000000000),
  (58, 0x4702c900424001000, 0x8000000000080000),
  (19, 0x3041800082004840, 0x400010005),
  (5, 0xdc0, 0x10002000001000200000000000000000000000000025),
  (7, 0x8000902400000c40, 0x4000000000000000),
  (11, 0x80c10, 0x5000012000000),
  (0, 0x40090ed2, 0x10002000001000200000000000000000000082000120),
  (4, 0x41080000, 0x800000000000),
  (10, 0x8000800449080ed2, 0x1000200000000000000000100082110125),
  (12, 0x8000900449080ed2, 0x1000002010020),
  (20, 0x8080800, 0x1200000000000000),
  (14, 0x8000800449080ed0, 0x1000000082100000),
  (23, 0x44000000c800cc2, 0x0)
]

private def stream3_0 : List Nat := [
  0x5a978005aeb536b8003ad2a858c115af000eb5d73af76a5f8c881ba325dd578150be62033349b5a238112c32ac132d70001471444e8a73e26b8475ac3e961ed48006fae5dccb5a6d8e6ec28770f27ecf8cfdb34000170522aed74003ad75cebed4827b540a4b1a5e0b41903135d8cc640bf1916b60540dd19a709aad5c51b596697222a0ee9780009412c7ced6000769392d580075a0b428153a32001d724745354672000128259043b4000eb9a504b89a115daa6a4675463924821c4ad978e51e494c2eb01768254cf26a0013f5345ad151080dca6a000ebccf9f46921f03986645a76c2ea68000eb5d73af4bd221e85386867ed6101b0b6198520a5100644fe19d0d20ca7307b14c1a118a5e000eb5d73afb576bad623f4653f42d85c9c8d0d521db0620c82c9745320b68caee037468b48154ce5fe8d86b2164513425e4d42d52f0001c03648aa674ce000455af1066ba8cbb10fd46d0410b2281f2d1519,
  0x8052fe03ceea773b6444bf000b480aad4b28f41833db000eb5d785b0b93b183349601221e801514a6b57b80075aeb9d78720e019c11d2f80eac80ab490d533e764bf31018268cee9c2bdde60a314f4ed1dc884760000dad3910f424bced0f33a97b80075a238531a859e25cd400075aeb9d7ce676a5f9540429ce1c8380670c0640c40150b2f300d81a8ccf45e85a07d8068004e004a06c0d4f05ee55c0a8799eefb2443d0994f6e6bcd49d53840d000b41081edcf70013f685d9759f35ded8a09c1386754e0000eb9599d4037199a54e700028e2889d14e7d0d71b712f398003af6fae5dcccf76d8e2dad38e380e6c390700cf616710770f28ee7100075aebc12838078df5bf38072ee65b635a716d727b9c0736d79c70720e019ecd5853a6ed6679880c139a73ce20f2bddae00075cba57209312939e7380075e144df86c8d87080a86a2ac6ee6d043b34001d744b90e979a3b5db356aad7bdeb5c0c4ab976,
  0xeb9d78640c4e32331902fce380ab8f220d291981b7a0645689f20c10084c99c23e0004e8a7b586b88800075cebc703b52fc43c3238c320e380aaf71c0001d6baf9ca7542e8660e3180e8b4302a118452c921e001d6baf0e019c13ce5052d0dc6551910e39c79f61c0001d6bae75f01ed7bde68eed4bf0ac0e019ce83430b4e304508e910e3a719f6158001d6bae75eace731d403739c2d0648cce302119071cabcbb0150bebdcc40665e10804d88e14cb944b8d91b444087a7b1ca2b0f81f36da1e6d08ac000eb5d73af9fae3d7132f0f216c8fa794ca940560ac0014b08fa564b10c46c8001c03652832f1602c0003ad75f6b5a4d510cce3da19f6910bdc003af6fae5db638b6b4700e7867476001d735c68f3880d407034001d73af9c4098bb157b0e0b26d01a3500d019b5bb308ed5981b5eef6e688a313a29cd73481292fc0ad945648f4308692fc068003af076092c23493686703306a0e21b6ca013,
  0x23c6b8003ad75e16e762a55488fda186e0b3468453455b26b83f1ae001221e81fb3f8294f800075aebc2d8e0687080479b91c0002d68e09a247de84889de47c003ad75e8fda60660d41c63001b548055e50a314e7cc8f80075aebc2dcec686c1a440e0000eb5d70ac05258e810271c047dda97e5c87c0f8cfd8a220cce9b90fc1fd68b480361842f99602ab49a48420967cd5587c0e680d19b6d0d8db9168ac0011da3b9483e6000fa1f6100290ce9f10010804b9b93e0000fa1f633e200e880075cebe4704908a5c42591f0c4f98bf2e43a26440db4aa356b08f80075aeb9d78670c0d0cecaa55d3221cc01b5a2e6e5007e3e4675ce0783a20008f9d03e765cf82f89107c60809123e001d78700ce740e800075aebe102cb11e25da1ac276219c3a1d1730e6dce1f03f31448f80075f546d68e091c1242297109647cf98700ce7407000075e745cc39b7387c2289f940522041a324541a8f98003e0be2441f0,
  0x4a2b2038ac000ebea2d370e019e980b5000ebea90aca6f5143c87068c2b0003af04c094121762ae0e8b98340662b0390700cf315a353014742ad0bd06da80c530818362b0003ad75cebd599df6c6d985653a1c01ee600790ef4a901d4d342b3432065274db6162b26dc6d4498b523f4b0868dd4ea2b0000e11c494c868dd4ee47c003ad75ead43306d2905f49b0b5a594f0708f24a82d40010d216431473206422d45a80075f221e80ac82f5128d2d05a5302858a66d219291d2a21a375922771c22b000304a741ec70000910f420bd6da88b405600075aeb9acb8a006012d30050020352f01a4762b292823048d6cb1974b300c8703477bd01c8fdaa034001d6bae75e09c231f0b54d300d9582d2054d723eb2f46a7ecd18a2b91d8da34ceecc2db7f9d8381a506877476e473450b21fa8da032161f1c0c77292529428e0000ebc8fdadaa3238d74d16bc8c9af8660d41c667cd23b6c7c2e8f21d2f6a8b272,
  0x1169f12f000981308485992a8001d73af0c41a51dd204a14a8bd2a04ac086071543c300c2f5555650bc1a56a26c4d8003d268c28c4d231b42299b6a014ac0001c83b8f65dcb803081c4dabea004021f9280009808ec4859947600207c794760004d89a130ae8da07f0fa8c9f2136000eb5d73976d8e65cdd850f61de6007923e6840f1ac8c8218e04c89140ec1c9bf2e06fa3682e0dc5f95d58c8faff48f80075d5a63717e8f86fe7a3f238105c1f20223e001d73906c203a370ac23ed1eb903c070094ab17372e144171bfa8b3d056000ad247e1082535d0aca45759544d81d8392e15ac10d6aafb59ec52004021f88f800aa4540109ae000ebc390700cf312323cba6028d19da1274db5008a610306ca40001522a043c42274001d7575954acc0f936ad40d2b5936000ebab3ab226c001bf3806c54ddb60b5ab01ee6003e0608060d05823e001d7487158d1eb903c070094b9d4572e1467a1bf1580005ad69,
  0x45af95b72026da998003af82f221cb3d0404b41cd36d730dbed0b7151c37486a6669219838d9464309872a66000ebc533d44ee46d3a8934561b920a6627a3c59a33520e99800397380db1648009807981059481e9ecf300075d1bab8a2a2fcd120856d82f00e859e60c217812c07856f78f0acd6da299b7b7151c3759232523679800372630a380036c3cc79800098ad226c105944f666e0b07d464f90cd8009808c8485994f6001d6baf0e41c033cc48c93040a862a615a5e597c146182d0a2c7a2e5de836d04b0ad01c0214d06d2b80075cebc8f82604b0ad3dd698dc522ba9ae2fd20cc881fb28640320610bc9ca56bdd4ae47c003ad75cebc0f423b284d932caa322aa0bf1900c81842f1544e49404d89a130784da0406da0fe17b6f68d05a0b88d6e0c14cc87b97cf51871034f60013cc174e4809390004948b43da7900105a0bd554bc9c8003ae75e6420c8647ba95d3280075a3b6b34323322fc5d88d,
  0x79e6f96982c036b4a40042a9c9dc003ae2f461030275000eb5d73af6fa16c2e05a8e85e4c240880e09a953478561801d1573cc6180da0e84a1a8534eb60095c00483794b41a50208d903c2f3db84e838000a314ebfcf300075b20c568905c0b6c4191f000c123e8a77b62b4003ae75f120560ad68e0f01c0256fce01cbb6c732e6ec2cc023e798384c49826fc3147c158001d74ae8f8b90e017e3226fea383e07607d0117037d6504902e384d25c1462870c4a2d13f284838f300075f21ce019d0e1310399bf68c1448f80075aeb9d791f90e95d6499b952094f31572ed01e15ab30742b43d8770f2805a31a17340ac34b9855120cbf26602a6b966ad98fb4a8308650bf0b13b9b5a5824c6e90d4ea2b4003bb2369486e90d4ee9dc004177a1509682d9000eb83dbe4564f4030a4a4cc001d72660416509b1904ca5fa550610bd0bcf0c17911059b6ad06de3c5b8c3251c2b485a6c15a001d746e954aa13322a,
  0x60120a9d8829109108b00075e1ec530a70c500a4119833906c4d50b8482290106584cdb4728ef6dc9898c10d1de001d73af56606d6caa82fd20d7052a3a83a58242f14e199070e9000eb5d7bd09103a5681ad332838520200fe199a4af714c17a9f8b43c23a4003af14629c4ec0a1447981a53f36a1748f9e10cc2d1b6b496de081328e31d21d68b9164faef4770e9000dc1b8a8e1c60004bc0d1c6950748f24fc9e85a0b40003947191b4ec9f88c0e3000dc5472f8000eb9d7864320055702f860829853ad25c0002443d05ee28c538a23cd4fc2ed2c3c24708da541d23c93f2f8000eb4ccad21001fc5309ba7ebfe9605d238bec8da541d23c93f2f7000ebc2f86556ad28330a314e2756dd3b145221e853f49b4f29605d1caeed292e0000eb5e788e36ab804badb000ebc3106a0d2ee6953d23cd095188a65b2001d73af68e0f01c02572edb1ccac97361c033c234eb6140a862ab655a432e42fcf8aa3860,
  0xeb9d7d7523e09e1082936a19120a485dd51c0fa025da24a0d87d23e0020bd5d482002121a532e1f90700075aeb9d7d2a5ba5e8c301f2d00c026d552e1075240710bc212aca023dc1d8493f08ac6d4003ad75cebdcbd376c4d81bf38037f56c74d2a5ba5e8c301f99046d00afa3ac244490840cc6d8c289990b2f976c5623e0b8943822a70e1ea0dd28d16258b1623e001d68612d0c349803009a54cee9071e315d9f91f000eb5d73af6c41507782e2a506aaab6072149d2424a0e2249a491b000eb65e16806e3bc003af0c6190de1bb09a3a4003ae75e2b00680690e95d3b8e972edb1ccac97361c033a75b0a1883c8770f65fa4ba430c0f40329be37e0ea4004f90680c1c099a722b0003ae75e0960382681055e1583a1d21c8380678469d4100622fcaa2418601de459e601b236195e8bd05a62a04e08e404909b6b6e1d20017fbd213446dcc39a4068045211b0008ad20bcf910b4c8d800146274f32db,
  0x5dad1aa6c7221c4ac9525865a3943354c4a65f42ea440011508fd694f4a39cbb6c4886fe7a11f0015f1dc0242915d53ec174049fab928eadf2ac18561ab4a38003ae75e0a81fbfb711555541cc1042003fb8703c07db01b470a61845b830c87f2c541a51c001d6baf0ee1eda1ac37a84f584b0820e9f8003ae4fa9d90155f6da1201536e5349e430d8aac10693e8007ca29d00a2aa9e1dc1f9f74fa0012bd904892a53d3e545553c13b5d4f40013b54f04ed753d0004548b6b8b98404e693b000b2505d2b8006d8d8a9bb970f61dcdf9f91d2f960bd2a492910003ad75cebda3d7248247e25a4404f084149f02d0922b8d477d552c49ad00fd52aa487146447c003ae75ee5dc9537a4ed89b24c033a6e5bf38037f56dc98710c907db307f0e6b7695248494211b43941261f68eb498ac3742a1d64884a0294595a116122000854b3905b3b6224b5220002103dd87b164163390580075e1c033cf47e2765cba41,
  0x5ee9217054740447c003aeadf05eaead80bc184f0af7000eb5d73af6989200f8911245a0d32cd36c0d0431705da104321e0a54b80003af0ab00c258517d2b26bad6c9534a83206541d5b903a01117570fba7a000ebc5ad697712a412148aea5cd008a714c1ed0156ca5419032a3310306cb980075aebab92b33be07c1f8402d05cc1a173000ebd2c0b5ad2b6e54bb80489ea5556c0a35ca9554f0c81954722a406f945342446666040a58000f420ba3351c0013d28e4f4001d78700cefa5f8c075b60014757204e80ea78a74eca3800407a7553d4700082f22289bd03f350eb95444f4001d6bae68f5c9222415935f0138294b09ea4456f58267452258000eb9d7b4c49152c4a3ea1235c44907d0fd53566ad06094a8320655db1ca6c90e254945970e2a989e8003ae3f280d2454b7d41f92c00082f220fc9f9000eb5d73af0aa14425be92e75b164d2aaf819032d0041d52eb88947d481c49a01ade26448b4c,
  0x2b6814c84930370aa79b3c10d4ce7d1441dc001d7b6c3b019a2b12f25a065a4af008a6f153c2a80acf00c80075cebc33815032e5801006322e5cc81779265f80d8618541557a1c233ccf17d87380a1f596cfa1dc3ec7a33b4183440c80075cebc321906031c80a85d256c258f86686c75cec0316d84853447321c20d2a2539f618e022ab242001a4af008a18d53b1f00019674b2f21c39529b09000bde952bf4941cc2f3085ee001d73af0c8641840150e6afe748235eebdc003af45a8c82e8663b6c20003af0e61402babf0be194f22f00ba19a1b5358e443895d3c4a63957b8005fe9282eabf000eb5d73af0c41a834add30d4a8b981b0474e272a7a092115700757f48c95f88f2e6000ce9b90fcbfcfc0731188c9700004b0674dc87c0fcbfd3d0000eafe843cf97621f12c000902e5db62c973214dcdd85ab61d57fafb33a1f0b980075ce41b080e01b1223711f4b05cda3d724f490564d757712a414827,
  0x90e55cbac937e19e11a750d81be923435420480a86531e6f974c861181063c34918e001d73af89606490ae42fcf8a433eaa8e24c3f0c70e41c033cff4ea7701382e090195bf38072ee65c139b8716146e8da0e6ca40c80075aeb9d7991037465a51535865a4170205a41242a0c70c818c328f40babecec07d0cd1c9194562541e16804563e6f09210e4aa31c003af3b6bfc330734643d0003ae75e612952dda3420c22c360cc8ca2b07325abfd5f92b0fac587a1081fc08d86a202864f19e21b1762fc63a9418e000a214261a89c8412b00082d868fb1e8511068f4000eb5d73af0c41a834c6d4eb4a96e986036d28a9d192d22104402e02aec69c2b50921517fa7a0e6b80fc23211e484003ad75cebc2884b0a015626daa2e6644bf3e290cb900d894126fa83f2f70f81f490a3e3094a841aff0ba06411a9d0cd1589792d1dcd2578045926a9c7940580ccf09542a654064003ad75cebc3384b040e5402191,
  0x75c31d648273235440d8fb3f7221e81fa9c88cc4b0c700032d150f44668c04a1fb001008538a633e3ec0009c0fb06c7a00045a80dcc39a196001d6baf0e019c3aaa16876aaa888a11d221e019c80480c3e07d7a29351489418e00013851090e5cec875000eb9d792168f1d00c8c71966e4d2be210e1d43106a0d31b53a97aa546196481b0530946d019000222120f446217847a2c3f61f06d00075aeb9d787e0fe5ccd78640c4194c82e42fc05449d47196b2577029036d297806654286c1907c0e653d01b0805632c003ad75e1c033daa542d0de020b4061f03ea1b8768ccecb4a0f0e5dcc01b736b4dce85625c105ea17127251c1a21c1f6e790d0da196cdc65800096108b8845a76d250d8000aa0a4dfb97416000cd3045920a4d780075aebc38067b547681783729e66800275a54c11648292e6000cd3ea242001d73af9326e6a59a57c421c440628da6bcbd42402b2542f41a84e3d0003ad75cebc13851,
  0x5e829a9c488692b0c2b0410965c561800464a757a00075cebd700625b26180dae0000eb8bf1913c006d53b9a6daf01cc5386de9e5b82e00007842f398438e6d8239c9107e15380075aeb9cac4b44f490bf1910374650405105c54d1380075d4e2a8a7a3200550447d53ae5d0400075ec21190981343d03319c6028202e87e3b0814232080002384d8a68fa7e1b736d53a001d73af43609ea8a270c41a8349863cc06d18d3811c26c5347d3f0e61cd227000eb8c897e0374e28ca7a44e64010227000ebc3885eab29e80021c44e2384dc7d3f0db9b6a27000c21150f47688cd1380075e29c5353d4621990e00072edb0dfb990a2e6ea8d85436001d6bae75e15414b956d8e5d05b99a48e6ec28790f61dda18673806462581b9e25a5e80154943d10d00075cebe950640c4194c817e02a17c63829416db06380075e31e25a1a0e019e3f9dc18e001d71910373a68c82768b5469c1e44541744a22c4663d10d000,
  0xbb1b9a327d8002b4001f054e7c0003ad08cf84aa8200565a19000075ea9cf085d0bcf24332f451c7e636d6c54e001d752a0c217c3299651c054658a6849008cc1f0000eb5d740763f022a882d15aacc0d99baf8c8153b9a056e60b427902a7c2374aa15a001d73afa541842f8620ca65a41a8e02a32d3b0a7640001d6baf63e785a985e0bad4551b4f0ccbd0fca8e9554915380075ca95caaa75b2e6815c83550e60f83de15a2b4003ad75cebe950610be1883299655f20d54015082a955a86654a000a8157046c7c002a7810e556c9e03c21042105e0bb1b0f342502a299692a7000eb9d797e2f41897b80072edb1ccac9736d76c2d515c0001d6bae75f0adcbb6c732e6ec287768619ce050406c6fe9219155006c18d192ec89c003af8e831d0d2080e019ccd3c9090e5cec208000eb913ac904f545705242fc644f001b586e68203c07314e1040ad084820003ad75cebcf085e0ba641e49e602a02033425,
  0x75aeb9d78740e7302549b9582d190197335e2303485d0fa19032a485db51c1047259a6992212a21d468ecbb69b2438003af0e019df4cc50ea1d4003ad75e70225c5437e85a922fb3b09243e86612551e2b2085fe5a10d9442872f98b12d1fc4219da0d1bae047f00061ac3c8421b000eb41705270454e1c3d41ba82104000a541950b00075e7619613d250ca62c4be4428599b0c6410001d73970a815505a418da7017254789624ced02e0a4561c14388b43746c52a0ca3600032c250ca62c4be42284d9b0d81b0001668ef02a768003af6fa16c2e0598e901e159da3360005699b8560a45680075aebdcbb6c3e01dc3d87968619d64a1b41082ccda574954a83299b00150113a1b000eb5d78ad0e019d3ac236861880a87711d221509f05b682203b1f810f78ed02d54ab4c0d8ad000e5db6399b0ae6cf800015ae5d702c94368212b99b4f34a8328ad000eb4568274115461099b6407c225a579145a116815,
  0x75ebb80f968068438b80640c21793d23e0d3089a3173000eb9d7c1d3201888700075e438568d82e67e17a232a5426c530627e42b4003ad0f61e43bd4f81c084fc2b9ad21f4101ac3f0001d74172e6886070fe4631b4c8c1503f058b980075cbdeb7be34423f918c6d32320c0fcab8d90a02f221000eb5d736dadedb9b7b704591b4c8c8303f2acb402b442001d687b0ef53e070213f0ae6b4c160405cc0046403c522b490e000eb83a8271b153c568fe4655be0bbe37f08c50b46dad864655a0203e246143460ba2b40008e136298fc0fe000eb9d786ab286440f8d8000eb42336d7c2db9b78206e05a11682badeae55d08b15a001d719b15ad1c0c9210ea439bf3806d87c1cbac998156c39a573723f86c019000eb5d73af04e0a654d6f640bb88744b8a85a01046e7c49203f571128805680910faf510db462864380010e2547858205e0fd009073e20d0438003afa5419430a0e0c540065d470fa8cc95000,
  0xaaa7b51f073a1af64431ac000eb5d703009ae0aaa94faf30e11f0371b6b21a432b10c1849832a358001d7446a4f55430a3e0ecd208d91b000ebe6405703f49cc38712e6001d6bae75e1c8380678c93143abe93aed0c0f9d95f214c56557b380d6a991f00024848c7136c22c5600075aeb9d78070042b08faf703201a240ad6fce01cb9f06d84166055b68e1d46c1f85933222a1bfa4885a361915c8192a3a02124244b99ac05ce0aaa94f2a70e1044567a83741a12828cca6ab019000eb9d7d249e801ec21906d6e583236c3e06d6a79ac000eb5d78641de15182b4905d2125c38229e7bca9c3806e1f46ed482e6001d6baf0ee1ec3cd4f68619cfc1c03593222a02eb186fd5cc6d0fafc88280075aeb9d7bb884209056b470ea09c6c1f82d00d0871700c81842f1865bb09ca9041085068a9a212e717a19c22ab67b960bd44941f5f81052066ea14bb715a002b7d557c6884003ae03c07e371913f0001d6bae,
  0x49c54c490949692d575c4e25cf152200012022df59eb1a2001d6baeaeb2a8f695301e1cc3a3d9584d204585f0c2c0d241d8834129008f41249384a44e4826540f8d101e001d785d28688658a081ae904003ae7b0cad2a0e4442000983ef25036d9bc2d410001d71de6040fc3ea013b0001d73af7b21360d58a4022644924e5e22503344e1f43d8689043b21965bcbe962cadec0e44a8344003af0bb2909c8658772d08b92ead0344003ad75e03c400820ff05a0bbd9a388262708b834104820fa1ecd0d42a8227a3450f00f000eb93d248a64d99b19de83562807b98736e72490969342100780075e03c0b55945a198488923b2761ec9a610b138a28f61f4a11418cc29287807800ad2522648217cf2aaba9ee4ec200413d91167f20d56a36a001d6bae75edb29bb627cedf9c039798047ea2ca237e3a4b99ac03e61c3307168673e9383009a0ddc15795908061c08b13236d9532b2606b0003ae35911a9391b,
  0x195516512578966fd241bc1d2da1ca07183f63430da7a3a2122e3481b692995891124d242a04e1ab370df12d246ce47a8fc418834a10ca000ebca314361e48c0051aa38354003ad75cebc390700cf315f48750c0a84de3433187666daf93286f9c8525910e502794f3eb3d84208684965d272030ac24c48b498730ee84c3c226506841239ea36d9c8f51f883c6a8ca43e328003ad75cebdb03906c26b0321bca4b12ca7d4505e1c033cc50ead0cbeaf99107d67b08410d092cbcb5406b442b11325824a1d349878cf0758e24b847c003af01e6b03217f3e0e5db6362980f9c8f9bd9443a4df80f000eb5d73af94f085dc0242ce084daca1532bd4e60660cea6cbfd7508218d0487e0feb08ec2481192c04a2f195e5fc003ad75e5e4bd866358001d6baf35929e10bb804859c109b501e1c8380678c958a6286068607e0d0341a21292250b11e69c0780075aeb9f49653dae55b5b9680406900ad11e81f029a47,
  0x870d2e5b8f62864106dbdf426cad951452924a19bb36184308003ae82e87d0102e1e957123a1f001554f701f7d66483721f000eb9d7a4847d1443b2021243d048b026972dc2a3df03f2f9668665de0b8e786e70470e1c0db1b8cac939284bf47855b148ea73c003ae75e1c4fcbdf88d5552423e8a21d90144f6902482a34941a001d7cc88cef7c3897f000eb5d74a7842ee2550242ce58c1083f3da54c8bd5a60476040917000eba0d0346d6e5820a098401f83fa01690921818f40f87e44a44e22e5fcd6117000ebc2f8410ad2c2bad7d482aae1a98328a18c9cc3b96845d9f3d81a89454891d22e001d78710c8184bd9f9000eb6b4be7b1e7c1dc4a7842092489672c66d41fd253f363ac98ca000eb5d73906c203c653b894f084125252ce5d0108332a76388f92c1d2922b880f000f9ec7d694ec4b0003d091105cfe11f0014b567d1c11105e4d8e9000eb9d7b926c4df9c01f072edb1c9b64980f9db311f,
  0xeb9a3d720eb29e512c972e7c0dfcc0ab6859a40540a42ada48c2194f7d72af72ff11aaa8927e41d4003ae75ee41b0d270c86b0b998623607c6500075c95d241b9126308003ad75e19838cfe310d845580075a0c01b94f0a4001d6baf0260523744801e328290720e019e324c57d21d4c617c686a842f83f086110ecd8e72eee010824a4a0d20d0d103e91047d0b34e03c003ad75cebc611176fce025136c72e7c0df9c09811992bc4b3588f9244519fa1d8558528a519d509520e307cfcc2a05a63d2517012224a7c4562284b49228f9ba50187852000eb5d73afb2e3550105412224966b4996e0b83307197c53dc11888701b86d9c3656ca89392818297e8f0ab6291d45580075aeba53c217712a8125252ce47c10a482b15c474917000eb6ba9176fce025136c72e7c0df9c08cc6b0610570601360d152af21042c34837c1b86100075aeb9d797f41a87ce7a4847c59e2887605c809a43821e824449461,
  0x22f08da3ac9416154293b92d26440d85500089d0d0c70f0001d6baf0ea01806af73363088b9630f16b46d11b04e31ea899a310649a406603629da4a3233e1042284010540cb8ac309a1d4003ad75f0218fbde05ad2433188686a964401b5a646c003af0c41aa36b495bcf7ad4451462368003ae75ed1c908270f01883546d5ba9d6951868a33f5a401b0ed0903f2f00bc6e51608f1b41f278878000eb5d73af90cf89720948401f9a42c20c217d0b07832c8cd1891b0fa19901a2c896174ed878000eb83c0730bee55cb19659e3081884569247e9ddaa32206d3507800154c2b9f323e001d7046780125cab6b72d6a8ba34918e6441881b4d47cc9507323600014c2b22e001d6b976d87c06111469058c650c2000eb86146d416d1d138c20001eead9140014a82f86537c6fc210ca000309138c7434308003ae7c4b91a38948401502aa0b5a4f980da7530c308003ad8dd1203abe73e129e10c2b2ce6d603875,
  0x708492cbcce5272d8948521ac325083380f030c60b40682428a694c268a59d81310a4001d794644633c6233717acd86b0c90f0d01a094d298a602900075aeb9d780f0ea05407594846bdc61052690a90b19140b61546380694f00cb3ca968e086d6af44f75540780018e4843f08137431c003adb5a29cb1af75e88c5e84888d8b102f3c08967846380075c1842f996184001cb9f06d8450653480aa001d6bae22f08dbeb7e700e5cf836c5924502a85200d11cb24632d0416234c08a1554df8ca5ba611a3b828d8ee52518f5ca2122e8548712343e8925d43722d4599712f89f9422503089229324e2bd0846551e4dc290008c515d1233824e2f1498c2000eb5d7055846f9e602c968e484db9b98a912d2b8ef88d141058738405a631aee2aae0a9046c42d2de5c23fb4e6121c18f2484a042c5a97d164a113f212a4c938af4208309b8fd66e2f59b0c91ac1e1a03412961540014e2664c94b878000eb5d7078,
  0x75c1483aca7842d1df3cc90f16b45e1674f68c5190218db55655052000eb5d73af0cc1c5521960da2f0003ae75ef9e6482222e091cab8354057c3206209e6415936101d60ab4d7508e8083c00075aeb9d79f072ed41a93846d8b26603e76a93223db47aaa6fd7746d49151d011ee1241f03eb560e8bb6528710c92dcc24be0dd159a40ed0a8769a49c82500381b96431f1666714227f2d82a9275262f0912958c485c63075001195122232483e147855000eb5d73af0a529e54c0868ef9e64855b5a59c108750cc1c5521960da148001574f68c51934d77355655075000ebc1604fb2d654355942580382a80075aeb9d7b846a0d49cb9f06d8b25aa4c07cf3223dd55372bb9a39bf8db5e9243560e81cc49d4794a6dd67d884043bc2a07d5da1c4323493912dd1f98401d2e01bcbe0dc620b21288b263e6714227e424294b624ea4c5e12252a518632170a4001d73af1301902d869028dadcb3830045c4f82ee,
  0x1b4cb9ec12e85a358004b141035c6d0006952be5a92e1ac001d70610be905810cf000eb5d78660e2044c4aa6548635b084d0db60a0107359030c63893192001d73af34c218420bd48250ca29cc410d8ec03666d031c004617ee2f4003ae00adb2513507087c1648c617b301f3cc8490304622cfb2e1d24d9ee00a001d7866b28725b0b6218c001d6d84692dadcb04e0b0151b639737c824b49ed37e1b83f09499a9283e8c400024c490c34042586080075aeb9d7ca78436125536b18203c1102417a56c963034915c4f68050e81ccdb8c3126250d32d010d3362705809ad26c4d742e2198a2b61a20bb288b1427250dc4a1470e3ce638f870a731b1b666d1601f79274103906d942516014001a43686e0430c3000eb9d7b67711611b33876d6e59c281a38e730323636c365233190464738028148401049620900a001d6bae2e859c108bd258c0d2404dae23a4b48c100105ecb0bd001301679ed0e81d4003ad,
  0x4a45da3c0880e6a2c380fb2830a11ab4690c180d8a7910f40d680f000eb5d73af02ad243306a0e33b0c42a89061b50b00f0e01755981b1f6f32730a38a27ce4452ba594f1dd8e54a403c0000f69206cb13eca4b221e8301928294078001f6459a500f000eb9d780f706d38008088c9120290148dc016ba8c36a0e10f82c972f2886336c7cf320dfd55490304778c46927b83a3488c21b8df041b0e7247d13d43c854a48f8440014003ad94f086550c39924b20b5557f6088b38c3000eb5d70c9044092aa9ed2b6c0d240ef1e61cc3a3d91866ac8288c186001d73af34c2187e858692b4ac4d740cd139b0d11712e1dc29cc6c6d99b4580260fbe8b0db6d4414002d499a3f4003ae7109d9c389270a730e3d9b1e6001d6bae2ce086aa9ed606920778c91d224c490c34ec1cc648009362107780075cebd192485e2d24398745d6698db34810c2105e9431ac33e561463992c5973d823c9447480075cc086b06e,
  0x18705c649ed0425caa903301a00168c2457c69c198a0ad68241d0c300003e0bb4a19230c109eea175b4078002e5549a3034148c1e0d8c318c30c000807b220845a45192001d6baeb08d18b955231ae58043ce1000d019bf6604d2a090f41d6805cd36db14e62d0ab14841b4462fe6514f1e38c60001fc401a4188001d74241402aa5aa4e348c1d198600e8f1a5311318600007cc39740e41d956b1414a2150b84804cf6bf7402d28ec07d0f92d65a2eb25cf5c0780008806cf6a090fc148004c0ae22a114844000eb5009ed4121f0462e10360004408559004c003ae5a3090d39f51542828c2473480d04909712d5ae4900f000eb5d73af048088c6181aa45442c04eaeec08ef1e52743d02205fb38800f6a022f83e8a393914425006a875143f00680075e21c4359c7b28087d1471ec25839a8101a001d6bae75e04c0300d5ef21c07b7d3e0e5db62c94ee1dc3d8720ce9d571062194aa274006000eb5d7026,
  0x56cad65325e2229505d80075aeb8f28ca11a24e10199198fd25c8e21769b45d8004a2950708cc00162dfa91c4a2328003ae75e95e443d0187494ef82418cc0ad2cc0ae2292cc8710c87e4bd85e3c2db41f8406deb35b80e3141685655221860028fad018c002cfd5204230c003ad75cebdf72481dec0eb8cc30760e5e9d7d4135acb807e1876290107d0f8c09ec9ab0b0d205e8f618c07d7886628a1b4598cf2f333c32b6146631c5980075aeb9d7d84328605760632730ee08b4a1ca4c1dbbd8656f34660d44a2f059b8b3162475485682d43e45980075aeb9d78e95d819a3006d19ed84bc9cc18f66c6300075cebc388643f307d192f12f68f9a405d0e607c2c24a1fb1f86180075aebc390700cf3163218c01b21c61bd0a86034003ae01e30c120223ea5467e85860430c002cf5a3302b8d0b4527d47a2036dadb9b7af81b64320c2731e430c004243eb4968c0aa10306c0780075c0340f80f8071ed7cd71,
  0x75d30c1cd5555a07c319861a8001d73af02a0380a39572c1e00297e321650611910c8178aa2a04a0785b6b6f6e038d3942e7ba1e0003af0d51b80a80e0284da158c3000eb9d7c87166188353b98dc7520600e0486a05980075cebcefcaa166050965697a1222d21ac3a9494125a514c30c388610bcd24f0840166001d73af72ae58ef2296975c501040734db5a4b986de1997c42621a43072a5d186001d6bae75ef7a15b1f5662ccd712ca4b221e85a5b4829a953490cc1c4c45156c22cc003ae75e054072f7550f78c81a8b281786127a0c89ecf0c169107556836d6de38c8690b4d83c6173dd166001d73af68e0523700d9542ce0b8c3aea330ef8d40e2190fc97b3a861c2f02403e785a45550800ada4cd6154034003ae176c086a3fb3db548110342e4350000800fef650488b07567ab58341a80026183b3da8243f8cc000eb84109f72c00dfb19c3dc3d0554c3044808efb48080e6815b981761b42f86e
]

private def stream3_1 : List Nat := [
  0x37e6300a862807228de02f1660e028972070001d6bae05ed1d7c8781670f82b553aa45440f8c33ea03e7ea0312224a1caeb8774261e06d226394df1942822fa1ba8fa10314bea948744999e0b30005a9c8392726e527a8db6723d47e20a41e3363aa9217c461318be00150de80c30002cc17d97a4a7d5e85431660001b85805e5441780003e2ce388c933906c45a45166000490934016724f5571660004a0961086903c00075cebc134a701af9ec78780e41c033cc5983191e886202a3d2d0b6d1664e8a4202044092019513bc160068009faa3a439f204880ed00813302cc003af16630e550782595d6b4a02734db5cc36fb42be06a0dc1b63ca61839aaa5580fd8a0e2190c3878000eb8ef84007f5aea9034048430708bf1e43c8002b469007c5334b82d06c7900075c1943726045697c3f8af17e9c45f80075e1c4fcb496902987080075cebd0b117690350532b33c007c20416aaad260d82b0e2d2c6a000,
  0x82efedc33510445caa93856a80d11c3571fb2944fb1e91836c72091630809cc39a166001d7015ae29202880075cebdf3cc93e129e1080d9540e028c16aaafee61b866a2088b91df70ad51abca51660380a594320644321843a80d05f20213426246490070001d736d6dcdbdb80e34584348606e6389652d34895a2e444ad41e35993c48817c001d74abb09192b4d5272c809cd36d080e61b7da11c6430868b31b90c85f0a66901945f86e1b66105980075eb49a4866b2896c710be000ebe442cf63a29833349166001cab6b25803aca232ab226db72026da144000152588a807097b288c81c000b322400a80075cebc3106a7731b91880e02903c5309b5416841236d40203400006890035bf38072edb0f83e79800e164c7b07c0e5e983b37e5c0df3b905c1babc8156900f02c57d4121cc3fbd9492bbd250990f007c7e8060005580a80e028b96265471831898914227e8900a80075aebc390700cf312254c1,
  0x99818c9cc0b50cccd990f8172cc42a80075cfb981a4890e0e41dcc31de5c2bcd7d0e6699ec8861fa1502a854000155a48e90b0154003ae75e19838d945d830db08db1c8154558240b0b4a270eb2865147b3142043002e8be38e3489ca1d0aa0012a2534112c4a10c843a300003ae730175cd9cc73ad8dcf366518da259b6a17c001a40c70da2ac003ae75e36c38b9ab140fdcb3985a47312a44e2344a0a294319ecdd310c00aa001d6bae75ee587ea02924e681fad2692e60e644e0cc1c52518d19e150003ae72edb251384592d40dfcc87a60e41db52aab5e4df3544901b860878690bbd251ee0fad5855ca501c0523359431ed1d76cb80a83b6311c86240dca113f0aa038003ae75e2fa641ee0a81d1693495de198388ab02ebb461d841c84a48cb964c4e5c5580075ccad95130186002645731fad842c58917c001d73af3e129e10b470291b828caa166c0df70397a730d19071b29609b08b3000eba0b555,
  0x75cebdd0b741742e40b81630c19031190376d85b10be000eb6018362c66edc8391174001d69692cc54c158b900005660054742dd1d1af374ce9c2a80075aeb8124a760659da3853042058a9854000f9dea8140a8e85ba3a35e6e99d3814000eb5d702494f2a5f69652ce0a81f85402c54dee0330a67acefc168f2150003ae05501c5e29a0208c86146e82cd21fd8a70a8001d6bae75e0553dc790cc1c6ca532454a99c83616cd5c41a837a6ed8c0816717929cef8210a6058ac014000eb1d500800160c00bac754004003ae740eaec236b03406402806706d38008088c91201c0b398003a3701468f29c1e4ae002001d73af01c09a53b479540502a41682e332aabfb3bee181155270a5c91c0341fa5d44f83a918154488c115424dcd1b7690e61fb0b956c1c4368ca01c001d70b963c3912a0ed4dc9c45d0b90003786fa54172001d78fd5a4d256689f89c19838d94122515b0b146c6409b357b9116966fa36,
  0x82c294f6b46042300003ad75cebdeabe70aa3000b81656661a1583b0c45dc1829a184d20c98a70baac0c63fb0cd05919055000f705f0c004830463ba4072e8862a2845f0583c59433e678080c0000eb5038a718e3160b1eb332fec46a040754e44d2023440ac44ad418e0001da040fc7ae4583018e001d78620d548117a3174429dd2207182001d73af180305d2039744314ea22845f058320788c0678cf810180001d73af182314ea4160c95f410822aa5028cf34a02018e3022f182001d7d3a464d8438c6018a001d7576976ee25e02a0767ace61584081fa0b27a40e8c8ef02fb280406080075cebc314798607520b02107214ebe8c0000eb9d7c0317c77c3106aa407511883606629d038be00111c2984c0760c25e2043d60d83f20717c001d73af02a8ca3c871b288aa99400a16d86b8b66a514e9b18101140ec1c9de8113c90303002c14cac055000eb6aa0be028092538230a8154b3c160427b40a000,
  0x5d460da305f0a6a706a00075aeb8f682104431d818c8192678cc9df7ec23445bfc412d28208d41a41d8cf9a234804048d94470ef0c92b00baaa45c2fd0c67526a915646944730ed4da9f0890b8000e91d10b62403a12a0b8000c9d278ea16c2e13f8b6000eb5d73af076dcd6634840e1b832d646ea336b29d42f2dddf38738161991bca347224c8932864c3986a00075c2a83b2d43440ac492474701842f2a91a4001d68c01a431c1d9ed4121f8461a93561f06000075aeb981c163da084110c8192664cf1df116fd9fe0cd19481db30aa6c63f5b082b404249732d70bc185548d2000dd5bbb79632dedbe0cd000d9db4d23194001d78620d3480c1ab05b417c6480075aeb9d78c019305a9923218ad9833071b2831cc698e6c2d8ce605d7786286000075aeb8f68c7042089819df190ff16819f332fd80808db288258d8ea1d89fd38112192000528a2348b30440c8001118180c7000ebc3106a0d34823ca31,
  0x742dd1bb379170f9e600118d270835594376d85b1011000eb9d7b4702c0460b0df8688241d1c50d5652a2b61022001d68a211a6646f80075e0f81e9c50d5652a2b611a8001d730318e0ee641c10220440037a5e62e0003ae9807b5048740e6350dda486c500c4a3616956522606e384045a40409760dd6348f0fa044003ad75cebc134a70aad1c0b0b802b301818df18e56201853180d0a879ea47c2544b86468c9ec2e86631c6283285500037df70514f6042ca0df0011e63701081e37c0008f97809200401598300003ad75cebc310698f28f9a308f0f86a4d508811e001d73af1802e03987482cc0c638390763706a053490fb8ac07869437d03b480dc2f432d6577860ca19033a48f8084cf399154434b89643a87ecb115f1a0a30b8000eb5d73af0492ece63bc5d41765f18a5ce1983ec561fb2c49812805e379950ea66f2f480b101be001d793728c85d0cb101a0378002cc9780906e00075e18834d20,
  0x1ca3acac01eaa4566ba83aafa5710207faee0fd3d1cc1d8001d740309e578ef8531d6001d73af0c51ba181d403c14cac0e5000eb9d7ba47448bc3306a0e28a1b38786cc0f8ef1df09a390004036c6d29b0be807c001d7ba16e8dd82ab7902c2e1f3cc00280f87206a0d3125c89c203ce401e03a9e4b2de12d03666783e8730ff461a3053028001d71bb6c500db08e23241e1e10ba49027852a043480b0442071c80016834a8d6f7c710002b007a371f9aca5643283c0756294e34ab0217dfc8ba0000faaa0ba07c001d73af30c188dd9916c4d842a80075aebcb31530540adf496707c0b0dd862892e469001e720d2965bc207c001b10406c31a8e146b07c001d6bae75e052aa0350622e8dd8620d41a624b91a40618c11c203ce40e30169305482f34a0555e03c3463602940a00075cebc1f03d1a8d30e28660d41c4ddd4506300db09622ba649f419103c1b635016a24fac15b4a3d82780a00075e0502a8d4,
  0xf8200479b23466cc440ec000eb4109580a6d315a08b13e27a521aa462734494f23fc3940003f08078c6000004808872bb80a8001d70ec2da071d90548073601fb6369478db08c80d68f8d8424038001d78693fa280551fe0573c8f51582041501d853596d18603ce0a8001a62b4948310e6c240d6408003ad75cebe01ca72ceee02985456877c62062849590359cd0a8001d73af0c51263ca3130c0703c0a5190b701f8883fa070003d57cef707c8e41d83bc7890280640c10c0a1c410416d395a4d304d0a403c6cc7100075e415b336307cd84330e246542eb68e200158e992040fe37c828002b0078acd750743f08180075c77cef03b0603f0e650b1f15b6210532b04080040a1f03e00020440e7ac3f0fc000ebc3886445e608358f9000eb5d78f2462198c585d318ab82f8f8000ef1581930ba3c8003ad75c59cb282107e54cef8531e2001d6baf182188355208f22405223135629c7780075c091dc022,
  0x2b15b415d343bc25c004036940f80f5751caad1a403b4121f85019f07c001d79585a00848536710625db356d07c8c83303e000eb5d73af4902a4480a44526643207f860b281dab4a441b98bb1a238428003ae4908a05486345260835909000eb9d20396eae88efab46f300dbd34a1c88a072bb203c390003ae0f03251422a5f2e88528a2806e90d210311008502903000eba601050f01d9242f9072320b783f20a0008281e33cb3c3a105000eb882c033bebe41d85341224ccf87e0e63708280075c1e064a074902843b0a53481d8003ad6943955a3480761d10499933e230828000cb5947280075c2783c248192001d75975a0b3c3c0a149069052854000ebc3106a0d3125b2854a406080f16d0393003ad9759e0a96f8741903240e000038e91ba847744de5bd0cd45e36c72bb23fc270540aa364070003ae07eff0c1ab053e5602f90c2169647280003860dd3ba6744300729e268c17c760c95aa2140e000,
  0xf71f3bd59bc8c9d101582ce90cf04e206001d70c794e5b4ac4470a6129a31d379d3451f0e2000eba640233a8070003ae742dd1ad391384e42794938d361cba9d42d80a829958028001d73af0220600a4a78420700b18656645da38640c4f9dea9916c23898fc0805a044003ae03e078fc5756c00f87103b072abc270e46c6d99b38caa654a44f8824083f046d211c4001d71de060a687e05f74e775d33a21c8001d740309814255053890d1cc895f87c778bb39f7ce040185751f8730270981143c919c9d12e0005389d40e138003ad75cebcb3965abc086c503f08ed255e1cc0cc759a185f1150090383e000eb9d78e268e0701f0240443addc15803c566ba84e4127b4ae07fb14fb978871038001d73af1e24148183e1c8be4ef83b12e07abaa0912667c3f87e87ebc5778711ca8cc1f0007645b04b8532148256799e0fc25c003ae1062555ed6da6868ec51de40c0ac1b8993988cc7910a000eba8d2d0,
  0x7ce3144f00075aeb9d784c0a711c2c105490ec84aacb3da2503f1b30f81f5a32cd1cc71ce905f0babbcc50668ac3a0979301ae340698f52023fd8721826a430003af674c40a30f5000c399e9441d40006d8ea4aa34c0045767f015968ea67434c808d044a340003ae654bc86d8ea4ab0159eb3f20235d880d7000ebc322f218618c6d8e61d495639b101ea4047fa8d1cc000418953e8254003d57b8818f607c80028cd99050010580aabb1c4001d6bae75e5b4788e220ad1cefb039b00fc0ac1659e37d5d99e3620ac4409e14ab39a309c3e881966b8d748e31d123447902c2e85f9aa6283309e0000ecb68c72b111c2984a206b3d049ed0fc414003ae02b001243ee1067d11f38d71840c0002a7cef71ea8c5a688a81d8c7073628ac0fc0a6255030e20000560b19e59e29c1500075cebc3106a0d20525381c054090111d42b111c298583a6050003ae206388b6b033a80560b4d157637d1a23c05417d5802a,
  0x3ac81eb807a000eb81682e061021df0250921183d5505dd5441700075aebc3d2cd692290332cb6862343d000764112720aa13e81c3d00018e55c71029742dd02a9bb02f00cac029000eb41482704a1e8a796813c05c1a3b20f05628cc032d854889849aa24181480075cebdf51130e8f80134c040eb34d98995da1c4324fca545e8979303ba75a2bb3f19cc358710620c001d78ce2864d50aa17276338003ae75f4d1191960cc1b4eb113000eb92422aa9e278003ae75e644c32ee6c2192a79964554c9d9366464d8c3306d3ac1e8003ae75e188350698dcee4c352a04005c639581c414c26403902d18f141e04c1add0ba24648b5d33b20f8e9cf48280001cc3d2bb04c00008b5971400c0580c02808dd0b74376d8a6c3613856501180075aeb9d7ca713d3201402603808cef967172191c64d804413e8938e222f9d81c1602a37ccf2ca14a08c0038f18a7a20b111000eb84f024044388ac15709e43181bd5,
  0x9b041800529452d983c3634667807287a00027c5488240e2a84499805c001d73af0043880ac160426748302556605ccf07a7b829c3c04e05ce90323a2a549180100075a5a0ad82b068b144c09a40f2416088911a6908300033cf72050787488a1d107a000eb83d8790ee7ea4282540e5d9592b33be11c210172dc0b8003ae052658c834c6c205c17114980c110b0c20041e0d9af25b41f4010008905e1679ff00500d5b96e2b00ac01000a648a9b33b26c68c8f006d05c001d73af0c85ea9527a60845014800051322be018742dd02a828000eb9d782805206010186322191b082e742dd02a82800045c1715704a09c3d11920d3908c571aa2aeea587f05c0008b118452460000a9104aec8c8006cf5c43c2bb6cc1fc413634608cc370633ba460003af748135baba26f2de91422f6ce199b31d76c6458003ad088aec4007f5826e447106000eb5d73af698279773b20f15c6a7af1aa14c83304d6ccd0db188a,
  0x74418dd323374e2050391800100db1d7d6cd05a99118000f707e03ba32418003ae0b0ac95984d1c4001d682704aee0b40340b0001d6bae072134b41de04e158003ae75ee85ba0556ec05c0c37917045260036376d8a01b61172642ca2f71a81902f1c28f40e81e1c053cd1cbb8c77b80dc7e036000eb9d78620d41a63697aa551b8e10108f40a02b05e53c6fce00360a67881b00007a162409c60ac000872077b80f4003ad07a15822964050001d6828005085d0b740aa0606a55406a0c4b21bd720e440100075e009d0b740aadd80b8186f22e08a0a091351438c606c2008003ae75e1883539138a5ea953908f47024c05e9024397e3dc140001d73af22e0083106a0d31b9dcd2a30c0800b8e26092588a231140298551ba0040007101582c6781099d3cc388003ae75e0080c02030c64559b4c0c8d8413825aa841a6054f3726743f802000ebc3d09f1522081719d7480d0233a21fcb151422f122199669d7,
  0x3c0d8e01b66172095a38e0a620b86480042c1b42f98023c001d73af2f54aa299e00cd00cc28b90ba094f0b47080f71a4a0714c474003ae75e042ca2f73203082f064052784f015482d1e81fc03172096beb474ca139ee25ea722686480075aeb9d78c723a4780857520cd1c12d01a322e4b40fc806324900710c87e60f97a308b74ee8868aee88d69ba74c234463a75e045202c5625e4c19f88c000eb9d79965da27c4c88649065cd288112680424b490cc1b4eb120000eb9d791b320094323472a84188f00075d1b80823b23641812b4723a001d695217300c8d80075cebcc30640c4388cb1906c2042ba91a566d30128272360b83d11a000eb88a55140ebb44f91b000eb46391a09c46c8a3e40ee1e503886342468003ad75e46012827236260452b9580b05a1c16092f683329b5621748d80075e81cf58a682d5c178d320ccd98eb363236001d72ed5dc27c411eb234001d71181c8a69a38500be138f71dd,
  0x1046602580075cebcc8b4c566d803d02504f612aa03d6e681c2337506812d00aaa6ee1747f5511348bd668661187710b03d000eb5d73af139122aa19156659cb40666c0e41b09d7686770edd27a4cd8c480e50bad9903a465b0d9c23409a8f5242e80075cad84621615e2084e2390be174f22e9498104468913ee270003ae60e91c3c0af000781230411227e96508d1180008a07a1042a8449980f4001d6baf13e22d60b439c8244332c056c1241e80075aeb9d7b7323405c1eb750b0121bbb477b8232371df8062e4d70345645dc389f90520ea0b0df69226c470a63446a92308402e001d73af0216517b8c20bc1a4c82650523a07681582c37d3e26e15e230004de11c29a9f24b0bc001d6839098134b4848000eb9d788c192188350698db1b8bd52a0208ec1e8c10bcd1cf084807a001d684804a46cb402b090001ee2070f6298608c10008ec1e90e83d0905323d07a001d73af1935d48e86432c6408f361,
  0xa8e289232e90be1ec003ae03a02457a4742d51c48aff4372f80e800a9e12c231161fc1e80004e09681c4552810c8cc2b865096000535700ae22440998096001d7347020dd41c84c09adddbc9de6c6d9825b7a13a9f80800075aeb9d785d0ee1e43dd4f0974a1a1bff0420fcfe066136a68424de69291820d81096001143670ba001d68770f2ffea787d042ae42580075e1382588a130f72940860ba806c507a02015c3c88c7fe0fe0183b7a4f516514320824d4424027a040001dd5f418c49a450b2f5028053594230003af1f44f48228920041d110590014a519b660c6d8cee857000eb5d71a042c8cc3c8107fe0fe0183907681557d410bea680800075aeb9a39de5506ac268300aed80aba9a008041de0590be110d0aaf40e1381d85010c9f919810000d264a0e50c6775b183f6ccb36948790f400212114a5239431b663bad8c2e80075c81c8a0a60975c1b33633ba778318304667ac4084b0014a444d32,
  0x1261c033ae17e279de301d000eb5d73af9760ec16d19883149a1b8202c0fc3bc385c845174aa20211686ed471271bc0bbc628af519d83715d1162da1602000107a1120005c003ad7d0568b29c606e040003ad75cebc0137d0b61702d4487e200c0200b0180726818c2fa6340b86e0e3450083033a8f541230603b362790833fe08c1096755c0e80580075ad094cccb07408c003ad80e5d8b383a03e001678a73666784d07e5d00740041602b050cf0a502e000639580a614157010000eb9d782300e0100103622f0840b8203f007e24d756c26183203d02009c1287a5dc0741704609a0080004945351c26800112204cb84c00015d19a16092001d6bae75e4523a02e0ec81e7208b3f4d0c488730cc804d52b97e612415b493f824e01ae90b2c4586108278c28230006ea11a0484c09adddbc81d228de88b228a8e2490101d000eb90081d10427d6c07b7e623048a460bf604f201d000eb560aca11a230003ae,
  0x12341a1e3102023fd8aa182700f4003ad75c5bec502507abe4ef078056b8ebf0d1466b445508910268cf609907a001d703fa8cd1a01b4a55c25852a475a22a8508881034d96982c8846881b3c304c2641ac3c616c407f83d00107078036000ebc2084205a0858330503a1c0339156014584b0b21629b53e11206a001d749c238c8d8b8db058001d78700cebf51443c786c41858ff04e001d73a408f578f29de744c082103f694d1852ad11542229b4025a710a0595803a3c20e0250009ad3a10b972074003ad6fce01d0b746ec6edbcb628062e1b0bc30465f0301c10827080801d8d6622228258e00b01b82f07e079a350c0e727cf62b810a040003ad8e00ac1f96768c1cc12835aa6ae00f424a18b44f78c804a0005d3c602c2962f825000eb9d780704058974ae42280c40e893128b4d694867a851ca28f6424074003ad0ee1e5708230000b01b81d88a1e43ba16486074003ad75cebd722e9322f21a3d47,
  0x22eabc208045a61104d8a611c68d63b435c34f851bd428ec4c7b90820ea144320719a37609bb27fc0100007b00e1dc3d2160d8010f71ef088010004640420240219a3c4dd5bcb7a19a8b8868dd21623530a644d82dc020001001fc4124d0f60002c88215227c171ee19ae9010ba268cfa51409a0f2808553b28261e80019884881c6690b83039e18a6f0f2001d6b9f6e6630328590ec2085489f0ef2ac1102168c26a4e88d3628b80f37705cdd43b00014a289740770001683213a2b0c7c0b0760010fcf757d0f0275d222874419000022042b45a342413468c2d00075aeb8ef046084f54c64430ca1642d0a91055fc210007ce16a38479a16128d18990fa7b02d00087e13d5dc440b400114a330f0164004248051095d84f0000d02395d08c0000382022e5acb0b6106812e85d6d08869c2100075aeb9a380702c6303297d0c00f41202229e576c516206c07a8615880613d7c9de7885783c2e31a27d8419b3,
  0x68c5805c01203c08039d123d07b0f788500e001d6baf0161c8380678940300c448302188084a97e20101e807096078278600de5f40b1578100b4020008811042983409e0002250b34e12c0035d2b00581a00075aeb81a34700e058c60652fa18220c400a67b5a543f0f091c0380075aeb81184b883100298630b21900391755e5401db433b82384503409e81c1a00075aeb83186598a0f4c601800e0808baaf076d0ceb08e1141041f9a74508b95e0840fc8092589a0c6001d6bae0c01bcbe17d6c20588ba9a0420b5f49760720782584b000eb40484207a08c3006f0b227c413425ac0841688d7d28101c83d0001ec3bc408827b829842000eb5d734700e058c60652fa181f58df8680f40056da16024003ad75c0f4118040c01bcbe17d0b2d840b117534085a33e91340245208013eb584688e3621e40f004000168d1ac704021a1250bb1412d58ad319a1b44710d1bac880480075aeb9d78428061d803820,
  0xeb8f72380f00c0003ae94e02dc3351020084113856a877aaf3467f8058093d513428d1b23a0db100f205a2de24046ca836202c003550e6058003ae470d1c3c01669404800443060040003ae0160403006d39900e5d9ca39c0901c83ba0a1000f0181f95fc1002d024164290735d602c0043f05a001d688b100b841000001212c0c00088214c084c001342c2c9a32742a03e899a0a060f7878020001143a27487b0f4cd8030001d7010024d1cf681687ed2927247128040000230c816409000084040003ae02002c3006d39900ce70410805bcae02401600260009a16164d1abe1501f49d099a0a7b1d20337447bd14078020001d700b02008ebf3473da0920143f0e6af8aebd687a91da358a1242101f962a5d0ece6507878c40808ff62a8609c00b000eb9d785987ed30f68700ce192bfc0308c7780800075c1dc3d9ee3db00de89de13e118f580b000ebc3944a952e85ba1bb6ecd401884508700dbcaac,
  0x600041884366b3c3e87c0fc6e02180075b468212d069421cd684111cbf41ea8050a4f82080014f028fe83f0840002004a3fab5044041000eb4238140665a58351a074102659ff066001d73030900e68d003a5a21c0180075aeb9d786207871ce71cd0d14801eb586b200d4035a9a24f82da85110214fe83f546ab81d803000ebca01462948981e800094100ff03c000eb6238530a13c9571cd0d01acc58390001200a000016d940a0396b5319ba3a13856181e00b00129ec200c6e606c1bbd57cef71194de02addcf5b75072000f68159a743e19b636c20dc003ae38ebd668bd546a078003ae82d34e689c770ae1e870610be6540d80075ce1863b51042751c2b5468d3440b23446af54060000143526300b0000725380a000eb5d78720e019e2518c01802a241810c41940380b6a0e1222ba16e872dbb4036f27285c3c30460c03987468c0fc18c700da0eebb1c42d80dc1e01e036bac038008e07041d831,
  0x47c92041833000eb863b86606751c2c169a28d01080075ef9deabdc0181700d8210e365282b610447b015c166c74c9b300c000eb8e61de70b3c9c39ec7100ac003ae748120efba26c6175b3022000eb8638223be314ea03202ab41678a7042001d723245e0560b3a27487ac63b863a8e1668a35036001d6bae75e02c0601b0b7676681cc3180926c0322dabd8e703f82c1b8b3b0655c0ec0600075c31c110213be750b6b4606410051ad060c0540d80001806d17a32744055d21eb018001d6baf0cc1c4c680b000eb5d73af0c41a83480b6faecc2db7f9a0fc40518c31a00c63822042750b6b465460ac199757aa28c4d03a366c180a803000eb981815100295679b3468b40448910647f81980075d676c88247025b401af5046f71eaa395ece88200333d67a40abfa006001d2b75750de1d4b7b660df01980075b05a69843b2e00deabdc06610820839064c19a61ff0942243f4cb35a6e03e5a21d0efd34925,
  0xeb9d781c0180cda382418e084efb033a816e684160648d11c51a018001d73af3db0591f2486062128d0430a66cc280240f8431a305c048001d7015
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (614, 0x4011000000000000, 0x40000000000144005),
  (615, 0xb004c001510c3002, 0x200000000),
  (947, 0x4000000041800000, 0x2010000000000000),
  (1251, 0x4010401109080000, 0x0),
  (1304, 0x82002, 0x80800000),
  (1450, 0x4000401149880000, 0x2000000000000000),
  (1451, 0x4000001840000, 0x2010000000000000),
  (860, 0x2000602, 0x81000000),
  (1448, 0x10c0850, 0x2200000000000000),
  (1454, 0x2180a12, 0x10000),
  (1253, 0x11040c50, 0x2200000000000000),
  (423, 0xc000c10, 0x1200000000000000),
  (986, 0x30008000f0002452, 0x20),
  (175, 0x6000601100000000, 0x40000000000004005),
  (216, 0x10c20f01100000000, 0x2010c000),
  (270, 0x10008004900c0050, 0x200000202010020),
  (271, 0x4000001840850, 0x2200000000000000),
  (463, 0x4010c0000, 0x800000000000),
  (464, 0x3004000091043002, 0x0),
  (496, 0x1204000091040602, 0x0),
  (498, 0x9900000099000000, 0x180000008100),
  (25, 0xc0, 0x10000000001000000000000000000000000000000025),
  (223, 0x800088118a000000, 0x80000000000000000200000000010000),
  (180, 0x1180011140, 0x800000000080000000000000000200000000000000),
  (313, 0x4, 0x4400000000004400),
  (429, 0x2041386, 0x90000),
  (570, 0x100004114, 0x400001000000000),
  (597, 0x40039010d000100, 0x1000000000000000000200000000010000),
  (339, 0x1500004114, 0x400000000000400),
  (605, 0x2422000000000002, 0x80008000000000228400),
  (632, 0x8020882100000000, 0x200000000000000),
  (634, 0x1000900100004104, 0x400000000000000),
  (712, 0x800180010000, 0x10000000001000000000000000000000000000000000),
  (613, 0x20802042004742, 0x201000200000000),
  (485, 0x90009000000, 0x2200000000000000),
  (628, 0x400000286, 0x800000000000),
  (728, 0x800189002686, 0x200001000000001),
  (759, 0x10021002100000000, 0x4000000000000000000000000000000000),
  (179, 0x14188802100000010, 0x1400000000b88120),
  (226, 0x10001002100000000, 0x4000000000000000000000000000000000),
  (525, 0x200600100000286, 0x800000000000000),
  (629, 0xa021801124001104, 0x10000000000000000000000000000000000000010000),
  (730, 0x80702, 0x800000010000),
  (599, 0x8000900541880252, 0x424000000000000),
  (702, 0x8920880009000000, 0x200000000),
  (775, 0x9021c00141080000, 0x200000000),
  (776, 0x20006000402140082002, 0x2000000080682004020),
  (237, 0x24003f001031490c0210, 0x10826011820),
  (298, 0x900000049800000, 0x200000000000218000004800),
  (288, 0x202000000000616, 0x0),
  (409, 0x80001080006, 0x800000000000),
  (430, 0x8800080181080006, 0x10000000001000000000000000000000000002000000),
  (202, 0x8821800188000000, 0x10000000000000000000000000000000000000010000),
  (243, 0x1046, 0x4020000000000000),
  (250, 0x408100003002, 0xa00000000000000),
  (506, 0x8801e09188001046, 0x10000000000000000000000000000000000000010000),
  (539, 0x1600100002006, 0xa00000000000800),
  (633, 0x8001801100000000, 0x400200000000),
  (668, 0x8000880108080000, 0x1000000000000000001200000000010000),
  (755, 0x8001980108080000, 0x1000000000000000000200000000010000),
  (758, 0x200000216, 0x0),
  (798, 0x2020606, 0x10000),
  (799, 0x5080542, 0x2200800),
  (410, 0x80606, 0x300000000),
  (533, 0x286, 0x280000000000),
  (538, 0x10000004900000049000000, 0x4800),
  (215, 0x800000000210, 0x100000000400),
  (253, 0x8280000, 0x1200000000000000),
  (269, 0x20040000c404214, 0x0),
  (503, 0x800000000314, 0x4400),
  (172, 0x1000803d6, 0x10000000001000000000000000000000000200010c00),
  (24, 0xc4, 0x10000000001000000000000000000000000000000821),
  (171, 0x80001944, 0x39000040004400),
  (370, 0x800500011104, 0x800000000080000000000000000000000084000400),
  (471, 0xe0040104e000000, 0x2000001000000),
  (519, 0x110000005300409102000000, 0x800000000000c1000201),
  (544, 0x80008200802102000000, 0x221),
  (576, 0xd300c09102000000, 0x400000000000102c1000221),
  (208, 0x200408004420000, 0x8008000000000000),
  (427, 0x600001006, 0x0),
  (212, 0x6600000066000400, 0x14000000000000),
  (290, 0x4100000041000000, 0x40000000000410000000000),
  (299, 0x8000801124001944, 0x10000000000000000000000000000200000000010000),
  (504, 0x1006, 0x480000000000),
  (382, 0x801140010916, 0x200084000400),
  (275, 0x206, 0x801000000000000),
  (278, 0x206, 0x8010000),
  (286, 0x9900000019041004, 0x180044000100),
  (193, 0x4280, 0x80200000000),
  (187, 0x8084a80, 0x100000000000),
  (116, 0x20000000e020d04, 0x1000000000000),
  (188, 0x40000002e0000002e000000, 0x80000000200),
  (206, 0xd300801102000000, 0x40000000000090281000221),
  (217, 0x10000005300409102000000, 0x400800000000000c1000201),
  (213, 0x1000000f300d01122000000, 0x40000000000080091008201),
  (232, 0x960090112e025944, 0x2000081000221),
  (242, 0xa001801126065944, 0x10000100000000000000000000000012000000010001),
  (252, 0x6600000066004000, 0x0),
  (4, 0x808c4, 0x10000000001000000000000000000000000000000021),
  (18, 0x8400840, 0x2004000000000000),
  (67, 0x401100001104, 0x1400000000000000),
  (195, 0x4000000000184, 0x8002000000000000),
  (14, 0x8200600182001c46, 0x800000000000000),
  (197, 0x6600000066000400, 0x0),
  (186, 0x2600c01126001942, 0xc000000000010621),
  (203, 0x600000006000940, 0x8000000080090000),
  (224, 0x18001806, 0x200400000000000),
  (190, 0x6042421802100000000, 0x8000280000000000),
  (119, 0x184, 0x2010000000000000),
  (46, 0x1006, 0x48000000),
  (5, 0x8c6, 0x10000000001000000000000000000000000000080021),
  (12, 0x2001000106004184, 0x1000000000000000000200001000010021),
  (20, 0x4100, 0x8400000000000000),
  (55, 0x8001000049c4, 0x10000100001000010000000000000200000000080023),
  (80, 0x200801000005104, 0x400000000000000),
  (178, 0x2018001000049c4, 0x10000100001000010000000000000000000000080023),
  (194, 0x200c200c00000000000, 0xc0000000),
  (170, 0x9f00c0112e021904, 0x800000000000000000511100c1010221),
  (13, 0x6008011000049c4, 0x10000100001000010000000000000001000000080023),
  (0, 0x4200000000000000000000000000000000000000000000, 0x0),
  (7, 0x4000000000000000000000000000000000000000000001, 0x0),
  (184, 0x20086022, 0x0),
  (189, 0x1441800106004184, 0x200000020080000),
  (196, 0x9001801182004000, 0x10001),
  (198, 0x4180, 0x80020000),
  (199, 0x9000984, 0xa000000000000000),
  (201, 0x10001001100000000, 0x200000000000000000000000000000000),
  (204, 0x10041000100000000, 0x20000000000000000000000000000410000),
  (209, 0x22820010280068a4, 0x1801000000020000),
  (181, 0x4116c0105100000000, 0x1200),
  (219, 0x900000001000984, 0x80010000),
  (221, 0x600000026420000, 0x400000000000400200000000),
  (142, 0x8201800101002924, 0x402001000000000),
  (183, 0x1004100410000, 0x80000000000000000000000000000000000),
  (211, 0x800100014000, 0x4080001),
  (222, 0x2000000002002, 0x8080000000000000),
  (84, 0x804100418204, 0x1),
  (234, 0x801002040184, 0x28000000),
  (238, 0x104100010c000984, 0x200000000000000000000000000000200001000010000),
  (240, 0x80100a082922, 0x10000),
  (241, 0x8000090089a4, 0x200200000001),
  (248, 0x1041800100008024, 0x400000000000),
  (251, 0x44000000cc20000, 0x0),
  (247, 0x1041800109c0a9a4, 0x200000200000001),
  (257, 0xb00598428984, 0x802002000000000),
  (191, 0x114000400000, 0x300000),
  (235, 0x20180010100ad24, 0x102001000000000),
  (83, 0x60080102c002d84, 0x1000000000000),
  (264, 0x251801100008024, 0x400200000000000),
  (265, 0x3001801103508da4, 0x410000000200001),
  (61, 0x140040110e081922, 0x200000000010000),
  (77, 0x40000000c400000, 0x2200000000000000),
  (150, 0xc0100a008ba4, 0xa0000000),
  (227, 0x40140110ed00202, 0x200000000000000000000000000000000008080010000),
  (16, 0x8001000009a6, 0x200000000020000000000000000000000000000000041),
  (27, 0x800402004100, 0x4010000),
  (41, 0xc006d82, 0x8200000000000000),
  (258, 0x200801117004100, 0x2000000000000000000000000400000000090000),
  (260, 0x8000801111422c20, 0x200000000000000),
  (148, 0x1000000011040000, 0x410000000000000),
  (229, 0xe600800117046000, 0x104c0001241),
  (214, 0x60407600500107c06000, 0x18000001201),
  (207, 0x60007200100015c20000, 0x41c200001200),
  (210, 0x400000104100000000, 0x2000000000000001201),
  (233, 0x100030003100000011000000, 0x210000000000),
  (244, 0x20042004600000006000000, 0x400000000000),
  (267, 0x8000801106866da0, 0xa8000241),
  (272, 0x1001801192064180, 0x8000000000000000000000000000000000010001),
  (37, 0x4020402, 0x101000000000000),
  (157, 0x8010801101080100, 0x0),
  (274, 0x90018011081846a0, 0x0),
  (205, 0x45a0000, 0x210000000000014a00000000),
  (277, 0x1001401100080000, 0x200000000020080000000000000000000000080410000),
  (280, 0x4020402, 0xc000000000000000),
  (40, 0x8000801188000286, 0x400000000000),
  (45, 0xc401006, 0xc000000000000000),
  (159, 0x8008041844166a6, 0x1000000001),
  (39, 0x4010, 0x14000000),
  (85, 0x401000104100, 0x80410000),
  (87, 0x4106, 0x2410000),
  (225, 0xc0000000c306, 0x410000),
  (261, 0x40000000c422022, 0x200000080000000),
  (279, 0x401c0110e424386, 0x200000000000080000000000000000000008480010000),
  (282, 0xa61b6, 0x0),
  (287, 0x600c0100c185286, 0x40000002000000),
  (285, 0x3286, 0x88000000000),
  (71, 0x6000, 0x80400000),
  (93, 0x40194100002020, 0x200000000000000),
  (86, 0x6001481108400000, 0x80000000000000000000000400010000),
  (92, 0x41005100000000, 0x200000000000000000000000000000000),
  (139, 0x100000001880180, 0x8000000000000000),
  (72, 0x6001401108400286, 0x80000000000000000000000400010000),
  (75, 0x200000000000206, 0x4800000000000000),
  (76, 0x4201401108400286, 0x80000000000000000000000400010000),
  (1, 0x8001000001a2, 0x200000000020000000000000000000000000000000041),
  (30, 0xe000f82, 0x10010000),
  (22, 0x100100000000000030410000, 0x2040),
  (34, 0x10800000100, 0x201000000000000),
  (28, 0x10049006408100000000, 0x30000),
  (36, 0x20061999e00a926, 0x200000000000000000000000000000000000000614000),
  (38, 0x9250005196400100, 0x800000000240),
  (43, 0x291009100000000, 0x900201),
  (52, 0x100094c6709100000000, 0x970000),
  (53, 0x619900000000, 0x10000000000000095000),
  (69, 0x80008024, 0x40400000),
  (88, 0x4001601100000184, 0x0),
  (89, 0x8000610180008924, 0x200000000030000),
  (120, 0x146361190c001006, 0x200000000000000000000000000000b4040),
  (122, 0x418000000000, 0x8002000000000000),
  (8, 0x401100000104, 0x8400000000000000),
  (51, 0x26020402, 0x81000040),
  (74, 0x8000401100009104, 0x400000000000000),
  (3, 0x1a2, 0x200000000020000000000000000000000000000000041),
  (23, 0x401100009104, 0x400000000000000),
  (31, 0x10800000100, 0x8042000000000000),
  (44, 0x8400000000000820, 0x4002000000004000),
  (15, 0x4000820, 0x40024000),
  (17, 0x202201222000184, 0x40),
  (21, 0x0, 0x40000000000000102000000000000),
  (47, 0x602001224020184, 0x0),
  (48, 0xc100618824, 0x40080000),
  (6, 0x9a0, 0x200000100020000010000000000000000800000000043),
  (9, 0x800400004900, 0x4010000),
  (29, 0x2100702020c20, 0x200000000000000000000000010000),
  (54, 0x100000000000000000202900506024920, 0x10001),
  (19, 0x6000, 0x80400000),
  (59, 0x4210000002000000, 0x10200000),
  (60, 0xc400000, 0x400000000000484000000000),
  (65, 0x50000008400000, 0x2200000000200000),
  (64, 0x10000004110002c406400, 0x204481000200000),
  (2, 0x800000006da0, 0x200002100020000210000000000000000001000000043),
  (10, 0x10000004100, 0x100000000000),
  (26, 0x1041900506004d80, 0x200000100000000200000000000000000000000010000),
  (33, 0x41801102006000, 0x200000000000080000000000000000000000000410000),
  (42, 0x1041401102520c20, 0x100000000000000000000000000000000010000),
  (50, 0x200801400004100, 0x400000000000000),
  (11, 0x801402006da0, 0x200000100000000210000000000000000000000010041)
]

private def stream4_0 : List Nat := [
  0xb2afbda451e6953be7558169629a72a0d128a48003a0742e8acc4898b4d559936c71ed5ceb3590da1c43c5873baf56523ef68ed14cb1970e80354919fb8e071f73da0f50ce809c792609eb82bf3ba001d0c4a074cb9493da0d88b973d70524001d0dc757af6ab823ca0200007b3b6e400c075cf39cd919936c6aae3ce8b47968d14efd2839c001d03a29137503086b67edd66e4d467cdde809ce7aaf39bc59e3381b514a28ae9010571f95780ace7000740e85d106a0d81ad135b10db14ee834a330d14323483bc7b6bfd9e000e866a32939d5fc1582a3dabd4b8574068af0bbb2d120129002bd158738003a1b650117aa3cbae1ec3d5d6578724421ce136af42b59e39c001d0ba26e13bd14b6f6941e229b6d68a779a45d7000e803d87f385758001fc3f01f1bc5b2000e81d0caa05e0c66a1692d40aecfd015eb5d2021f85ca1f4e4dd53f6e4427b902d015ad909847419a901a3a02001d0c7114c8ec4c5d5,
  0x8f2001d03a1afef399659e3c85dc1e83442082850cf58f210c482b8370250bb8007425dd50cae086ae87981661314cbb800742036e2292b30072c9bc87ab404f63eaba8a48003a1b9e0aa6e1ec7d575252593b260001502b5cf6fec02bdba8001d0ba20f01ae72dc5320ce03933990ec207459cb9e0028d4a4579714003a17eca881b598000e891486d5ceb9c003a17441aec799479c0728080074209e8bce5a087b14903b652bd00e581a02f99175c5b315c03a86c3e94691584311aafd0809a722f95c82447f047929a471d0a48002a36550983e8b18686ec4a09891166000089b87604003a1744ce2e2a2e7ccd2da534868af3cd006d0d8b9e568a642160a808007441e0359959ca001d0bc8a08f559c29279d63cf603b574120219723e810acaa1056ccb05087537668048345a1ad21a5292000afd5d0aa574001d03a165d3bc1b34a3e8d203a34532cb9c003a17440700319433ea8835b45028108221ec,
  0xe1391141911482b855226650b6dc78310cd630ed82d19e001d03a26640a815b6a2d2db817b336dacdc678690e21c22fbab842ca2e300d7902a9eaa2801a001d0a2b6520707400db8809ee7af495a2395e00d000e86bfaf5b0104aba32c0788428d33990f219851181d0001d0a92aff1e4f6bea2eebd594d80825012ba32c45caf5f3112a36d2d9cd8269521d08348610d14744534c8c1e478cf0d4c191589019e0024a51b694d21a2c5345e26ac1a126541d5f2b0948847a8d8007201a9c8d1a421250003a014c248e2412000e85d10780d75fc891e4824ce582c879292ba72b2b1d01209020a4882607b4714c8448003a0132ad8e0834125232c121082400272990b381c99c000740e85d15700f207252169a35085952b90741d44c18f3821c84a2126124788924d4863a089000742c3d238e8612001d0ba2790f55e7338afcce6ba58090eaf596177b3c1e2809e46128983948e1ed048bb8007420740e2a2,
  0x7445dd8344b3da1b421541a3c5dc003a103d405103ea3da11029d96038f3ac8ab80016fda9b8db6d654fd36a660008531dd454fa6c722d000581e7307722109c832e43f6feb81fd440001d03a13bcfbc8922008e5c0b3ab8614a4aba3e9a3c292b839145ae408900003c09cb9501a2e11021160b20f395c0007405a51030a03d404b03ce5862244388644f6f15c075088a8d100007aab0d10b2e0892702135371b6407409c7db6116180080975d8500060c07a80960440f3983b2e0848800051e3f736adfd25869205838005255d2c01fd60c00277a296954a1a4345524002dfd803fa880003a07441acb03ceb3c6719606db008a4bb8007420740e47933e110213452f14840b160000e81d0ba205a76e4fc9e0d71e48c3ce08e57caf01e0ab678ce1125cc1b489000940582824790aa461e71fb3fce46b839043e4600011203c09d9756c11338110118001012bf112000d55c7d876aed6474000742e8834871,
  0x6506402d16e6f4df5c03812316495e53112e460003a0742bd5148570b561994212106214499c02ee000f032cae04600b027a470129e212453044b00007441a43897094b7367688915e2391a918000e86521fc0f41ed942db596198ed82da5209e022f50b573196210118448003a07aaf20678e8a38449b6b6f6e0ae08c2c32c007910501a1659c2904f3f67f8520cf000e81169772c142cb38540a47ecff0a42c00023cd7e79d5d116c8b7235c1c821f45a000bb84245a5828f2215248a5e7513ba74a00b160000e842605a3dab0c0002db16b0d102b88f35f9e75743f522dc8d7072087d5c00093f4615c2b800007a80a20440001d03a12b9278f6ab803d4068c9ec3f21526d51e586000bbd2505b69cfcd1e9b4ae0003a20f1406a081da3d730bb800740e88bb82db16576109180d6460003a0742e88b4ab82eefa8f68440a68b514d500db7403219879af329020fa4a5dc005743f4f380ed0145a8b4003a1,
  0x4433beb834a658d21a29a00d8b3a7008a04f60672af4958ae0e5883570001d087b0f529116d815e88eeb82bd65809d5c56c10c88109049440001d0ba25eb0bd70584af127c4c8750d838016ae257f2662a49194651ab331948847d5c000742e8835ce53b609c16dc545a001d0bda4775c27032c04e1d55fb2a1320b50551d440001d0b6d6dedc1b8ca40f41ecfc01eb024611dd70440f68332db342190fc000742b817abadb08cb161a20000e81d0ba2808bd51e5afb095c161b2c57aeb56db2a0c928c16a3e3314604c8840dab062685225a49e4932bb0b289881f8000e81d0ba25ca7f252191ae8886a809e4521b6e819c0c8eb4cc191000e840f118b8536adf8273f0bd510cd49b80b6b81703fc1681d83cb28644003a20d6194c8118000e88348710e117da4ce43224488c36d0ccdbdb81fcb965800f0279b6685f78652e305423b2a51e0b489000965448b0000742b94ed82d2c00ec1e177808ef40f027,
  0x112218e804d000e899eb6471e3a1d3d293ad6803c2009b8070003a0743705b5330005724e743e3ba03467b29038449c78e86aacd1b64a466eb96e307b384480ef5157ded14269914795c1962bd3f11d8241d54141d4421a06540782fc7801a001d11d60f114ee1827926afcfc000742e88448868088480f0493407583a078484644003a0742e8a2504d920bd4ef86b0daf68cb07409a001d0ba20d21c4383ab596df0eb3286f4480c8892118bd59605a240001082400aa24d06991000e869185d0b31ed7ad8110c84c90000740e85d148a224644fc1de7de87d104045ea8f1ef84408527eb829205acb25207b0f4ae5950478a81d43620a53100442144ad0ae2b33cba3e911a634a690d14cbc537512689032b224001d11470f01c8efc92626f2c90244570001d049e2d00b423969440001d101e440ae2b6086112b383c06b9ca64013872969380efa1f6acd69aca1f0016f2752276941d5a41a068ab38003a1,
  0x5fa40c7d8fd4369bd370d8224001d09916531680e4bc038001d03a17441e4371a43381d86d000742e880e1125be369c79d60e34a0e8b4568e070003a07420c81702aac859ebe0cf0688f261ba424083d7c2f26568a44588a11a1f694ade65532aaf868317330961299963a88a0da97ec6d8910f24239522a4c0e4368004b2400dd5bb120000e81d0ba26c8e94310630c2d9a5e82a0560b8f4a34059590b3d7c648182949f20680ed639893d41d6e72da126215792bc1382391e2055f42309ea6f6d042c6f4e2224001d0912a44b7db24d26a60741601c038001d111271e75838d283a2d15a391200048017032061590891120000b01882f06433eb212024000026d8936874058191000e85d123c99f30dd220f4522343eade6541ac341dc240001d03a22b41602e01c05d5908906250ca52b181c000e80892aa5502584b87f452448003a074213467a3c7488a43dab25781fc89000742e8834ba74692c467800,
  0xc278c388785427e1759e40760b0ad17106838c0005e072564fc0003c6be0161592f00d8f1800744885148713ba001d0ba26ad7315112024218c309e407aa843c2f29802b090800740e85d13582421b4388788a6691a2874ba42083f2d1242001d0ba244d2e44107e1001c0f69212f05642502baf94a595200ac6fe0c5a2f9be21890800740e841602f98b40c15aa8512226b19c447422c90800740e85d12f80da1c43c1ed348a843a03d3c880830a920fa1f968920000e85aab3d6e91c0f2537206001d03a17452d2621792daa8421855a6cde83c06b2d67b4f22a20781c1be02c7e8565fbd032408a6590623d21a0909891bc2284707539c286970f11d4979310c11c6948718001bc42e710de0003f47d9034d83ec002edb9cbf57d0fd39c001d1078420728da8851102b450a40b9cbf4818fb1fa86d37a6e1b0484001129628cc438ab36a480003a0744188f4b240d025c4a189420728da87511020d1fdce,
  0xe85d12a23287e034cceaa9661200001c92f22d46720690072000742e8817032060484c8d644808a5d223c0d32ca75b2a12029ce8240000e81d0ba2a14ca9595639d61fd6386b3922116f240000f21e72021c6484003a1241489fa41c7ecca5e7554b82071e40361c95151f9ed2421247200074280a5a043a6c7b6a2a3f000e8913071a51749a2a1f000fde7a8ab14272901000742e880e81532867c34a00000d91c7b552072d2621d12dadf1bd120000e85fb554ac4fd01b01c1c9514f6cb41c800071dcc2403900020f7ee200509dd39427071800740e85d10620c26154818daa8194162a12e00d00e000676dc80700f1b4071e43ce1c716a5e1031c80c01920f7ee284559ca01e001d136471e758388788a6745a234568e40c003a07440c81802ea4483dfbd64a075f050cf95f0cad149ca0c41865e89c5280ec3016550c37a71d2e1c8452710e4000e85d10e3206fd090a0f100284551ca156272979dd,
  0x3ac07ab0b458b92bccb0673aa128ed2cea971c8de4510f472c3e2d16582102003585b355b492a08972214c2e0a037e5c46625052580b1820403c0052957c179688007402003f3b88fec9244044140211079fe0970d5670007415101803205cef0f49ea2cec903603409ea1ab186703c58eae547378af26d2620001f8489fb7ef3d51508814221ce5963000e81d0b299a858dc7b553a2480741d668efd40f5610fc201a2b245a32223fc5c7701d04245b3fc0d2e4120000e81d0d629a9551fb3f47780d8b8034a667b150bf503ca60b1d614c4056a9c197ac19e0abee3586b848c0d59c250dca25142d6107b562c6002dc9ba218286c120f59c001e72624bce41c8a62000af95e0ab16025e3fa980002bab0b2cb62f59a5345690988003f79ea285011ca3753692f000742e89000e403c6503086b0d3370cfb454812f22d25e71f62872000740e84170300644856fa4c41e298495b55654292f00015621cda24c,
  0x6e8b796f000e86a223859cca5fa178aa8bb41b2ebb488a8355563e28e0000a47eebb4002c03752cdd22ab46d55975800740ee417556648aacdc9ba128b38002629b48415580011823515262000e851c3297e82884f8a141e8e0003a0a88ee41802e0d8c929996f12e24908238000e84b7834072b02320a21468ecb7800742e8aa216f0d2254518994765bc002ab37a20c4220f454230b7800744cb1e3946290c098f109212001d1057a6cf1ca3148604c7884920000e89b23656cee3daa8e8ac20d4819023a21a5be5446f4802d346db4b204b785706a0025a102000e8838d283a2d15a38e4000e81d102903d6283c8770dd510349d168f2d1a29d6aa619cea84a06af083f080470c911c86c08876960164ae20fad2035000e85d10788a667d94ad48e4f40de0290cf1a44dba4114afe3543a0bd5c5b4bc785251a27db806a001d03a201e392a20790ee1b8308699b84822d2626cad9dc7b553a240c74347,
  0x740424671973380546700019c078670000e7558f8909000e81e1095144054e08f8000e80170f8758c9299d030ff55a6a9cf19c250670002de8e07c0007406f2a3aab0f8840e79b41182344987a656b02168740724b48c8f850c48084bb13e00ec9115302a6651b8ce794c009c14926a9f10c14119c002342252704d50c14127c9e91b800744c718f14844a000183f41c4001d03a1a6610817164652564f603c7f09cd128c2748f085123702a6dc47089b1272061000656309ad58221a3886fa5661b558508871576f461000740f0c400828301d2ab2f39f46b046cf71d23e187243888308610000fc2444a8949736091290d1c437c3a25644a001d02c074825456bc21448dd1b20b02a6e847556b5d3e4c4c1d5493fa7b9352924e2110f84e73e24da73000152ddafa000e851d8b01126d175800742b7d10d0359c001d09ea5be25c4a1cf3d400048a5e3d4001d03b90600baab3243d5056a396f15cf06d216f,
  0x2743613a8d3000e549c90f1ca34d8ea751642c800312b3a3f4002774e83585fb1d1ca001d03a17441e412a0f4087ac49091470b7d94d5f2cd32405824994c007ed362108610b21e2283613b3aa1ca02c001392808690c0004308589ca160004b41cc4e634c82d1238000f38910e34048dc003a17446456f32905c3e034bb08160b0f5000740e851e3a47b13f0421c13941fed0a921f0001d03a17443e036b2b244721d23291460b835d169ca07abe03b4071fada1c41460004b09339e720003a174428d9481e3228f034bb08160b0518007402884aaed382488003a188267da2a4005d4d5670af146226c49c8146001d03a17443e03598631a1947c000740e849101e33939eab16f05cca5fb2ed1f0f391f8e31f0001d057c52c79a6a83b2de001d03a188267cf534564890017122000e81d10790ee1b9de120a88424348ce05265cce01519c001d08ce652565fb2ed1f0f041b5a45803380001d03c36890000,
  0xa4a7b5fb4810ae394000459e43e28182caad53d02a0e4202707c000742e8a7599230c3e2aa3f606c10cf7503aaa1c437a2821e001d10458ce14681bb1a6c7b838c5e4503e0003a165319c170513d4ec41481ea6d1056f9ee5d76b9ec3da1ca001d099481607867000740e85d10790d6e30ca2009d66180f06514663594d547ec189e71220860daa2a3fa07684518000a3200f7bb10ae28c003a0742e88058620c61863398531ae9aa2329aa8fd83282c400651e712206c079012f85421c41a1ed2e20ec05800740e85d10ce40028d1b829652644f502e5be1e035d7c598648c34eb0ca634058707601f01d9c874880e3f5b438802c002295e41f03d1b40f8001d0cf1b4615c7c5613a08f11f07c13426c4c2f289a8387892c1d402c2f129abf3298ecf028a02c003a07441e4059180760926a95099557e6491460034c840fd1643dd2b8c363b3c0a280b000e41c939472a2c8878c363ac6c6b0b20009e10f0bf,
  0x2101917e0fd1643dd2b8c363b3c0a280d000e85d100d00a0040300f0080d6b10e2016d585c10203c1e6a21200d2bea681ec05c02c003a0742e8829a000d72f0ca2907ec0781e83c0865ac0f000742e885c0530ee1baa212077818434afa6b1341ac82e5420a4610b8000e85d120097835c6fbf60d2128299ed0a6001d08dfaa80becc17103c0d1508df001552be59803c37c003a15206501e81e54235c003a0742e883c0790d6389004eb32861a5e01e0caca5483f6b98635e741f0580f03157ca8ad60f6bf8146e9056a3a170001d03a143ea403f5611008ea701ac61821a474de1e228c003a074402c810a31ca1dc37544212481de0610d31f00a8da3120a4338b879d5390820541c27005800740e856d547652116404f20a2eb0f3b2476224c4a0574166f103d00130f263589b7b13fe7f0842704d4a4c2d2563a48ccfd1709f1e52171ae5058f9254b491c6f8b8000e85d12001caf397692221e184348f8,
  0xa96740428b8000e81d0ba201b69a368b28ba67aac99c0e0bb4313c35c753d140af14482406800742e88358653de650c90b2aa8fd81b0b2000e8022c673d14d82980f2cc54c1c8b2000bb681d528240d44308741814c003d236a0d40021041c2ac0f000740e843299159952e129cf10a8f90808310823178a0457a7201dc4d2a03a896114835326afb001a63f90e13a1b09d58e8bf01e001d03a17440362e99e3381a4383a70c47c81639019ce4976bc35c753dc9a284202bc06800742e883586532465006b29aa8fd9482ed8340d81616d83e0ee092bd9ea2ac0680074119c1700d2cc54e0d00d000e8006ba70580ecad16b834034003a074203dc634d70952de82cc8e4b527e085a982691f5366561f04200d2a8b041c80d000e801d9505180e406c1b01a00176d03aa104a7a8871566d407800742f40c8d4b5a90967e5090f41ec4d54941d1345012c1d44526480d2535280680004ae3009002008c02a98d3,
  0x1cf5468186d52479873800b60f4c748005c4cbaa884405c5e07380074273cda2df10c2c8000b202554e9456301a034003a18be2c9768e5b5d580d20b2000e85d10d31be6da02221452a4a8986d0f07b8f31a40880bacb8e5001292b08807a6840dd88d1be001d00ad12a288e21b015e22504d406a0d4469800740e85d1576652644da23c39e0bab80851345a95ea107d56b43c06bb47582062e13248d4c30570727ae26bf311b1389612d6402c8003a0742e880320002354e940e2ac6036d7b5616428e369ef0ca67a2ed453381885180074430e0f86b3ca0f41e0b815d50c318a36b028c003a174467a2e87074f50c1e32c186001d03a17441ac329e5a8a650f782c07a0f0f704e1705adfc3f61522b0520a34742884a88b9bcc2c738a30000d560889170001d0b293222e23382ea982c80000d6542e0412ed15a30ed346d8ec2c8bc45d8ce8a006800744309148630c319cf18c30000d6094f510e308005b4,
  0x825010174213f407ac4d7f104834f7d73086d4107b5214351a9fc1e218f5c7380079b5011489fac28387b8007402c8b541a1ce0022f8e51ca001d03a1744ca4185a805c5a82681d328b7c35d595bc04ad20c3000e85d104d9d758c35d5334804ad704d0001340b559aa62c832c1a09a001d01532a85401d8b2000e81d0c5faec134592deb688417b5adafefbcaa04d000e85d10780d70311a19230c190590b2000134d6d893a16d046a1009a001d03a18348f284da32a95c2b0d367d48f9081eb1322362744d5c24b096bf36402c8003a174438806da87221459497872010821c79a8a2ca75d630d662cd2012b5c03400545165552a9c6fa5030c32c1f8342e0575701488e859000a8ad14093f6a774e82183cae8ae95e8adae02911d0b2000e81d496a07a144003a17440340e9940d61a4d219e68a049205c205c2ca81aed1cf6cc33074b48144068005c4cb8568a2afe825451590a2144003a21d2902d202e,
  0x80828c003a174558851c3e914034618e503a650358693483f4cf34502d45eca8e9aad58c3a1080600b88100d000e8551289afe4200050345156051350a5a408005a91fa001d0841084a887c000b2a3a473b2eafe3f47c55106037ed58e9000e802202eb216ac468911006e07e80074540ea8a92aa4798368f800169073800742e8872b91b5ee4073cebac61ac3498b34804ad70e5000e81d08e7b500a8a8a8907a0f0bcaa12a810c3295b3de049fd8e7000e85d15a80a239c09528aa63e0cf0d70d239c003a20ca7be36c1f8083e05757014950d1d0701f0001d01b01a70483f21f1f0001d08428bf4ecf683d0785e424aba15a34eb80a447439c003a11ce0a818289ac6394728001ca544095282ac0ec7c5957f950472800658ab069c5e808f887c0008bf45eca8e51ca001d0aed1ce6907c563b5d54c090e7000e85d10e51a604a9445d33d5069e8701f0001d0ba20f01acca4eb30c3946986502d5047b8e7,
  0x19e62c87800742e883586933c28c0000d8ac00408c1401a001d0ba201ada80080287d47244b297aa28c1682b520584358690ac154cf012212cac840c301a001d00ad12a28ab59c215552245887212001851f93fc23c4588c4747edac356210001d00a3186394520ad12a288e10aaae74b5a82097d82ac518004508a4570a4ae889908390722290003a10d81d4c90e5000e85d10780e8690618006542b856d7314630c8490f1ca3e1c884203ae42bf21f82428c003a17443940ec7932867ebf8440d6d16c8108b60298728007d20a98510f00145ea0d57024424003a11cad14091081d304a022a1afa7e95d41a06943dc3b8b714394003a1a748a54957fba175cef0643f48904f908000e8195acd45210c4841241a7104a0fd000e81d10780d6b3595a2912010e091c441a25074800742e8a9446f33c8a435c12808898fd0726dd069b6ac1458240728007ec1123c9eeafc12aba2bd186001d05642d354aa0be9,
  0xb952a8b50610d228dba85f68adde7b378b3f0104a9f7256001d03a22d20bcbc10fb6f668222f80e3742bf063256001d0095a5870ce20aa21e001d081101028e940e221e0d81902d056790ac8460bd4d8bc836000e881b3a50c418db31252560b0179e106c0029c12b26b6681717808948d790ac9804ac003a03c25959203b12eaf55e0ae26a0011a92b05c5e0f1d23256001d01e12ca7a59203b0c02467016b2a8a54c403d1bc0e62e8757eeda17c2bda46238f85ce4de9ac9e92b0002003f5034600be949250001241782e2b34e0bc036a467957c1259624ad5e0ae824af6604f50780d800097156482760a57ef60895800742e88400825e4ca83819e3161a09280074140e9a16545212452bf744ce45c8049000482091b544c21843b9072283107849092001d00b012e71090000740e85d13293228d01902e2ca43c314bd5280ec165639c0b1ce308e110af087800743095949cf3680ba08885452caa99563,
  0x1e59807800740e85d100d676dc80180401c3681b489652f5495b6a0360ac16812b320c417caa0c21a451b752d4d15bb85d9ecde2cfc0412a7dc068007445e02a85616a048368711874ad851083fcd4e55812000e80568953842a95e9c415e2d40032b02428d749dc0af7451488c824048003a20c52c02b80074006c1882f2d206c003a221e5e00d871a5030eb201265410c220ae57e7b82501b000e81d0ba2272e94310630c2d9a5819b33406eba4045788b0570907c6af6091c43c80f02522f12949ee70d16d006c0023503610c222f8036001d01696485e015091a5749db40e60254c23b1650af731731e03be11e7016b0eb7383901b1422a90552e11c4b58a81b000e800d99a3477416c86810aaf0473152324b67125116a06c002e25b82846cb141cc3a9300e60003fc7f26d1b20013726f1a23646c21b1a20015e09c40e816e613a00029114d745782ba09226ba21a89c800740e887112b0560b4ac82f,
  0x744510078007444f0070007444ec068007444dc040007444cc02000742e8abdd7a72e00a9134d7094e6add69ae4da99800101315a1f575aef292bc8718beeac0d32905c1163a003000e81a980b69ae100c01701ad907435570cd3dc79031c80222b542aff2a802003b152900e8021042003f3d3370235080550be16cbc802000e81d0b290b61140736a004db0b48583a83962f32ab8e1ec010007405521e85809a038003a0036039ea8821001f9e980437023846a10008001d03a16a6e3405b2908a03db900401cdd294969468162ba52439eaf05400e000e825258a39e074078025785a45405857a03c003a2b40569f785a3a2ca03800f000e85d101101001ad30a306c06c0788210004a75d6300862e94d380e08cc0400074203d9484501e0006d54401c0d80054201e0390000f000e869b3293228d16f9d3a640127598601e03c000550b65e00d8005d8bb84f812000e81d0b290b6114671e81654d81bc1a,
  0x742974ef800742960ea000742950e800074294ce7800742934e400074292ce3000742908e20007428f0e18007428ecdf8007428d0df0007428c8de0007428b8dc0007428acdb8007427d0da0007427b4d68007427b0d2000742790d1800742788cf000742778cd80074276ccc000740710c8800740708c5800740704c4800740700c30007406fcbc8007406f8bc0007406e0b68007406dcb58007406c0b48007406bcb40007406b0b300074267cb2800742678b0800740670ae80074066cab000740668a9800740664a4800740660a300074065ca20007406589c8007426509b80074264899800740638958007406348400074262c818007406247f8007406207f00074261875000740614728007405ac720007405a86d0007405a4618007405a04100074059c3f0007405982e8007405942a800740574268007405701b0007405500e80074054c0d8007405400c0007445200b80074451c0900074451808800,
  0x6db5893784e0c61861f4670c1510ca19204609194a6d1c4fd9e1bce7386a5cf04e000e869136e6e6545bb375a88650c90284da138270002a206017151000e85c2b4e147050ca1924da9be1f44b09cd0da155a7b89bc003a074408c1204e0c46343299c8ba9bc0039b6dcec5fb04e05c55c0c02c09c001c635371a02c05800006e6937000006e6536800742ca535800740c9130000742c452e800742c4128800742c3d26800742c2121800742bd520000742bd11f800742bc11d000742ba919000742ba118000742b9517800742b7d17000742b7915800742b510f000740b4d0d800740b490d000740b410b800740b3d0b000742b3107800740b2107000742b1d06000740b1503800740acd02800740ac902000740ac501800740ac0fd800740aa0fd000742a88fc800742a84fb800742a5cf9000740a58f5800740a54f5000740a50f4000740a4cf3800742a40f3000740a30f1800742a24f0800740a18f0000,
  0x2fa001d11822b81e4399842b8000be17f0de1c8c215c00019c8c17c3081bca800032a61c33832000e81d103271c0a4130227b9471a1076686e45c817a0d21c0c702900055e5a876000e81b595070a1d81882c05e570594d5710db815cf4a66e1db697d2fd2bc3a86a0dec8eaed090521f595029000e14bd1800de9b4bf39b70eec5c4150000e81ac340706dada735606455db74b56da0a657983aba1a83b000740e89c73853054a136b9b762e21c383204c089ee51c6845d1a1b9131ae4034c46064001d03a17445f8378762f60c8c906b05a0acf21508e60c8001822fa60039182000e81d138e70adada3340762e21c397d2fc1d43797b2f41adc8108722d0cba3420620b2d30b20a735548b6e9e8095b6d02655468c90007440c01902e978e15b5b46af86485902cb4cdba6a8367608ddb685d9e8e228117b094e1c35d1651c5fa8d0250eaca81900082ede459025666604c1b350d461cc9000742e8aa9b6c,
  0x6a8db07b300001d03a1b8c5fcd89af1228eea6c0a9665fc0009d1386d4bf80082c7b81dbba2e22b81a24047ef00bf000762f18ba034a4a19c1e4167742b85424047e84858174000e85919e40cef18219520540acbd325094eeaa188c11ef24d29b25e21e8be800116229d21ca3542603eaf12f40005902a0567a4b98009d0ca9968b1120f011a95c000e88149502b809c1445f2fa1dc374a57c2cfe83b3e2a0001d0528304decbd26d6b0e6dab15c2e6098153dc2aad09bfb436fa4e4c40662b8001d117a3021a438025256f71a1b422f4001d0358678dedab1730556b0aab4208edfda195e6facf8c452a89657000023044540ae17f04e0c41602f2fb4ce82950000e89c2b7b2f4600348716fa1bd368326fe5f9cd82504ee1ca83881ca579a1bb6684174a8000744d60ae35670a09cbe86e0e660cbf0ff0e2e1c33b6d710db8ac15516410caf32705a0eddf32c1362a50b2c237a1fc465902fe0022097c,
  0x76ab088000740e8991a8c0ec53e8319e2bc0c833871349494881520561d800044086590a78007427902151808e120a933366c2b978af3120440003a1b8c2044e8ac5da8f05700036c5a5df12212d0984080074009413ba632c575cb06f33d2602195f74e0a823b692dd0a48691021c9583b0007440a4b98710ecf141682b3465683385678c0a4003a00ec5cc12bc51024cc1533315ccd9e3043656e9053af1b8c6c4d7bce1272cce254d0ec000538b115a710538000de19e0b14f15c23d2020e8ea2b8003a05a4cb0c04750762b5d220629e000ad1570784cc003a0742a3148bc5086790cf067102001d10630ec5c19538926683991c750792c833aca8222a119abd10269dc58760014a6249a77164cc001392e6095e297d05a0a4ab95a0780a40002a6665d19b0432fe5f978867052ee8478a84620a4003a00780ec1fb31674d01aa34eaba4ccc794f2b0c94328640520a999ba40c0cd8c017a2fe26d18829,
  0x2964c498132506a09400dd1ba0013fa8125c2cc0010d2187f12790b1662d1328a9000e84a91f1152bd4338730fe440539bf4846004d87f000e85c1af121c0ed9609d34c8d91d87fa9a840dd08d0fe001929a42aa2704c034412438003a0742cc5a2340678dadaa34e68cdec545a4652d04a81bf1531f4560983122a400092128cbcd487b0fa6ccdc8991520000f2f114a24843969150001d03a187c10822396680daca91f12882062384e0ce1ccf9af0072ef9b49558520ee0310d218cb07aa4f1522a0773d1356bc43d0810000a9b4c2921c4348624f15c001d088187c548cfaf1220bcc1cb698524348624f1dc741f00810002045703b66c55599881000bb4913c3354548000b1120220d7110000e861f19f15c0159b38c6665629288113a2b16a881000ad840883102001d002704a510ce4533d0ca83791014e5ba5397254611c39af253a13d96888120b2ac49ba130280d88250001082243864e554428a8,
  0x5208c3b02d04a03038c4106404006000740e84570103e25483999c04d6f83fa4210abc44187a350040000881086a17887a0fe001d08264856240cc345c26cc460260010288854d15e8405408d374098003a107a0f0f98432b6a9195b330e629d9b2f1b8c064082d7484f380800074024c4d1af0320016baca11a040003a074265c9c97315c2043f83d078690061105e82b5e1d43354030002f101819cf98432b6ccd9b5c6020f0ea18a134e030003a1a892957a0197ff535df1b911ab5cd8873116cb008000740e85971957fa2b055887130cb0685893fa6d8d820934e254492125e82a40836823a4548f2680183be5d80c00009808255764040003a14b0964790260000304001049e2dc660ee4ca030000bd2342fd34810000e840800c04c01c0ca54b12e58770f237293d2c91a17c46c8ec444b63d45980c00041c853001a0001391342865093827175eeb89f27b62e340820dd6422cc9794c29aa1059800,
  0x4a650100156540729c1769d13042103c36929d7baf26561cc5082904c24641cc21d83c12d4bb1740540000110a222df4ba98498c76029000e8cd909c04c001d100174a185b300c79c4ddb402502607cbb4c10384e67432a0840f253abd658bc84e0ab3622225b13d2949b0128003676f9ed8433e61481cab7106bbd7888504a0000086726e085e700c04604c0f9762720f037b2c04600001b980120b005810772440428225e60e41a1ad2e20ec1180000221c419ca1394b876a5f4c698462822000bc44388347a7284e010000e82a1895144704060003666c8b4896016001d03a20e21bd70ad212a024003a336a6d84f002000e85d1003016e0da6b840054e40655b6d4cc000809ad30fa2b575aef292bc8708bf0040d3986520b80080071a00801000ab75cab480c000e8005d2265ecc59d344680cf1b5b5469cd19bdb8509c031a3b5529c02c003a22a0e94310630c2d9a1f4671ca420110600cae1cb9bbc
]

private def stream4_1 : List Nat := [
  0x824b183b0000c4284403cd44421ec4862000e84009e4480e59adbfd15621ec48985cabc19335ca7e0b1f3246492444633080c4000c832e0e421e092c609c0000faa02ea0f414800742e8800a9e34454c3686e02c0a0108290d61a4352a08201001c4d50642b04ea3c02c001960560b80c9e40804500c8003a100600417021308d6daf398b10d7d783bd6c0fb03d1fc06400017bbd7be8a5f607a3f80b80000103ea3e0607207e100098245822b224cdd05200011883130280d8824000b5964890046001d1001342e583901f0d21a8d04106f4d140b5c2ae2a7e74aa00b60ae8e23f3f96040b0000060061f28f72cd6c168406b8e60eb81f000e81d0ba2002d90310630c30fa33b9674c0b41618d30a01802b292b2194305557e93b9e1d430460541202079c0301481f0265da744c10786d15e8435e4094558150006cedf0255e222042a41052000509caa5c270128000023c476bf94a4970fb919040001d0801,
  0x3b4be5cb5819160b5ee54d90702a534a7a182504aa9f424f98368748003b1df895000e844e01565825a84162086114f9d25ae3270b9028ba0b8e082e1a9b20d78093140000330743182700003c07e5d44b000740e8800ca551e6383699302609c148680ec138109907d61ca9e29c5f40f0b5041084cb843bfd644b184c09214d220e01f605a0b03fca7918c157b8eb1e61d4e7a4722c138003a100243085b964963803f8006c6c102d8000060043fb966b60b41f8406b8e62be32c582d7ac435f09d2f02d8813e07666e87284a234481903a6f35069c56c10444c07a8b1155730f622916611c86176138000ab10f6260920d102001d0ba21027883918a3aa1c2e603c07a6882704e000e84401903a7375e686284a234482f038ad82088980f5161728f622908d320c8102001fe8ab10f62509098444200400002eb2701e83c9781383f8001591266e87600013960b2c0ea1883907696490046bc897213800087,
  0x3e6d70a78430880b5602be14e2cc003a10022cdcb35b1387cc5bb5c909341aec8908810daf9ec2c412816b2c13a2aab6abc952d82dd0b30013a262162174001d08016507cdcb35b6b9224f604a440cb0220aa5ea2dc003a1744ca01915315e1b4374107d88f04e8983942cc0006a0d868857800740004560ab10e6c8da8920291e8d63d44c4138003a225664c36832000e85d101609c1ac3486c0582b04e8aa4768f22b027051534881cb0580000082c02609e215d0541040544d512a0c8108a05f500eba1750707f4fe05c0580016a89837472e0a8a0000b8d960321405d65e0320001581c2e3064be840ad513072cdd090064000bac9c35a13c5684a08a2ac500a0000901e43d54522b4003e8b12261040a000000417b96b102540008910822105845000e880180114005010dc2059420b114f08b494afc9c0be6d1cc0660e92987f41005c1b81600012c2a0ed02c912254160000800f4ba8a8000e8800aa0,
  0x9b5334e49bf1301dc0041391334ed00aa454184003a10060066217572cd6e6984fb76104b80211540bdcc35c6bc789afc570c28a9ea82f000e85d11e25e080430b609b41e8da861000e845d2a0826f72449ec0340b415da02ae1085522a9a70fe8ca013fe2840d000742e8a4e1752e01200d0779a62a8372f47820680044998e80455000742e8a4ecd315abd4368aa7821dc003a07440044b0bb16ee59ad86e81c620339b46bad7c0d021531215f71ba7e42840d0007440043b81a266cb0b8b9613a2aa24ce117b2903d2bc1636e4861167f02f97f2ff2900680000120ae59818fc2829c45f000002d81cb5ba17a00000a401402a810b2c176001d112b03f2954786d187270ba8961501045b8ad16e00001801730e59ad9d76b82e8003a0742004560ab10ef01f43966b66c97c89812515ce4c7a35807e2829e9121d4fa2276bad81af8b7000e81d100117517c1940c72cd6c5784e1660840a0a00dd340c4067,
  0x1660000180115621c309b272cd6dcc26e6b8249cec7a5c8e78588000540c55506100000c0082c964e59adc4984a18458b986b82cc280588b47642c8374147f44182c0002b4cf05906e168179fd1062cc000300540c45685a0a87f4aa88308e8285880065a2e84808d7b80c01503138a2b44c05a084828aa8470c2001d08030022b0558877d0260163966b60be6a8950b8e61ae1e20a12f90502c0000c0151a33fa1682e0000800f81e96c07611d0502f000e845d32d0600a85348b5520f02d1e4058001d10016500b0598130341e03c86b0eca3c4b0a805f374274cd8a07da5207a3926d44c02138e0680002d9132705684e000e80008ab10ef001abfd364084491902311e8d60726447d94e1a20ff04e44d5e790fe9828751d63cd239cf22c0bc003a174400c008b715ee59ad86909c06a744c49ab1166982f070185cc35c142d78e223b6bed820889d0ee1e8ff05c034001e43d53ea284003a15e0805b007d,
  0x1c02616e09b7c1595e5060000e81d0c840600a9d98740e2621f758178872def1c75e871041adcae30d84dc2d472ff82d12d76f594388003f8f21ea9b335c9883a000b7d009e43d53666b931071000e80018012f8681ad8606cae61ae0ba6ce2ed7d074ae3710aa8b7b2101c2404c7dd606df45294f244b39c20e30ec488600014141f0bb001710aa9580901322951e16e000500ac7fb5c4b609809812c23a0a0e80001802a062f71618b30c0cb822042a205568f5c30e2b72083df0c0001d106d95e1d01617c368b55ddbde48310ebc09b7ce3819601192c911d711f6321c4000030c0b7208bc8425009cddbe732180003a20da1c6578740c0eeedfbda3f81800002a140b0c438ac3fa2cc003a20024ac194a50da04c160b359609d6e89011a730160001622ea22cc43b22cc000300540c458bdc1620000095708468c169332e00842396e162000160271622cc5d4e8989114f282c0000c0150317b82b4ab842,
  0x3403a074000e85d1003002315cb35b0c03bc7635c7309b9af0bab7cfb9ceb5f9895c622ce8142af9954078c135669a3b4840841a04ba2626c4d39e6c3184b61d2658b843d06e8572be6cc2e85b0b09b10186444d8ecd84f04992d0ca6c6c70701386368646a060000e84008300540c4773dc2ae7b02140909811e409700420b4af8ef001312040ee00000c008d0364185cb35b6b8e605d4c488b3a203c60a0a0d0258218c2c94dabce47426c760009b55acd70d000000c00c422f74a06835b17e315ae3984dc2e86eb9d12a8e86639e8221e96e0c50001622d1d81ba000661fc1980004a83ea10254003c880a340000010700d01cc1015a5c91d589042330000300540c5ee07116e31400513ae9291108bf00100c48a295b81e85b800790f7c488007d27f263871000e880082872cd6ee10600dc4e47f0660e2d95ae0ba6ce2ed7d571b885545b9d52b0da42404c7dd606df4c68a529e48c2938e825ee9c4,
  0x2aeaa81ecda54e19c001a40c01842388e2e0a9c16867000e8800861058e5ac0860988be82783d042ad0b8171106158262c3336c943706713254e074284836f9f709b7e135a16c2e254bf8828fc6064d880a154384e06a0d54fc9c58c8b40ac001d09a45e8132932f90c0000018010c0e59adb7a68a0505bcf39d2d95ae3986fcd1daf3d59495c5b3b806be3c28a0588b43766884165901ee856a0730d4b903e050abd56cd31326fc20800742e8800d71474ba9cb36170426c4d2e136ccb036dd010c2143d2c30b43fca9c3386d0b55f4c49d0af0944d985d01e841362020d0898ec856746641411c08518d8fc1e0001d03a1744004370586c90c53ccd84f0e58931d500e0152d03c334329b19e26383809c31b432350760000540c4180f00e83b2215d016eb0ebe0b70003b0145bfb803b0003a11dc568f604c1e0001d03a1b02316b8c071dc148141678c4be821daa0b48491db2c1363b00050d348d29a40c5,
  0x4f0ce17c4547626632838000fb81c2dd885740422c38720e0003a20ee37436c538c609c25c455550d42580007110ae80951981dc002e46c01b8003a0742e88008279d13126ab9688a1de6984b068c94e90211141b8441491fe54df75be85efc055083132bc11532c5a50b6163611f23ea6bc4076e754279230710a9b4b1d85249a278e04b50c18d8ca26c41512a152700e00000107044e6c9362023b01c0002bf6ec1a1550680004f4a4b7e7d44500036a6c8550a5110001d03a1744006e24d32aee5827dbb2e074c10971098b0ccdb250dcda4441538510a6df44f1c028455077402bc128ad29b424c950fa9ae3e5dbc305fc4d88090542a8709c0d41aa9f98c8b40ee001552a7114220000010600a818bdc0ad10ae82c30cf0403882e806b75201c3108220221cb4240844db2c0ac002ba54112219c000270ce55c5b8429880f42b4d3b7f291150aa0ac000009a40c013023884110224b89cb0422dc00067,
  0x2f543d07b59662d6d9cc8921a0491db15aed81e82d088a22b2a120e57389e13b8226422c4270423b48e12d5169f437915180940450000021a6590ad892108aa84741421160c8d042f544f8a2b1e1a400001a78c88fe118a4c0842e48b79c0f154883000005f5d3e5860843887709e20d4d28b0ca1dc00001106fac2582110c221e73c89722283928d106000278472aa13c003a10021001ebb641ae59adc0f6ba1d43435f6c416c7010c95c951298b6114001d08030035bd093966b67b5cdb5d732d7e4136223c3b5b1a581c0220003a0742005ea87b0f4fac95adb384731658750d0234494493b6a1cc50ad1231601683db9c3b49391c25b24ab2a521a40348aa7d1060003484b964f543d87a8931dce608d0ee0000088910f1c565ad88921c9609900421a4002c30ac00048a29096001d0ba2006004163966b61a457841026159b2b5c6bce605d3676be1b9eaca40961e83ddbe0701402c45a1ba1b629c63,
  0x80f5c57d3ccab8a6caaa3b3895e24889b1c03d24b56548ced06201a000e841c050034f69f74337be281edab95e817c0d00098f43911850000e85ea81a7b41e83dc337bef6d5caf40be0e0003a10145f03a0fe057712530642e48fcf61f45ea442053c014cae608be6158f952324423a068003a20060040d3966b60e03c0790d703095813014d71cc35e6be1b9eaca40d21402c45a3a6764390650b20dceb51a6452f03d021596730c5c49124828e389984f16075927248968050004746782607a10c215658ad3991242c8370b423434d6ead009c3480009e0f4e99d50e41a40004c0621685684c0000c6590ad8921641b9fd0980023d0940620004947a060000180b17b80a8188270801dc41d3c0140280005a09868caa83c0800003484f11402856c6c088f2208a12014001d080110c21e38c8972cd6d65ad88921c8c828d0140841e8406588354c86f6ba1a1af9e16c416c7010c496951298b6014001d0ba2,
  0x7440042c5609ca674358210ee1caae879791439e754039a21c2c0000f220c56bdf0960a82132b0f65542432a51a0b43c8000f22b5ef84e08529995a8d2aa120418007435bc430689ca7904402d0f6ca83c8000d331de41b60ee000fe4a60562b5955891101f5091bc7369b4348000b0b0c150ef0e21a663bc8a1ccad055250b0001d08010e80b9cb0ad7be12c211bb656b88e687b2ab12446821050bd1965718af28e1e454ace1a4003a10b115e080690e82b4258919381e8e69bbae22357a058000219ed2124dae6c3a0007f4f2037800742004fe4a60562b4f68650436250904a086a903480094ea943280000261cca8640421601c4a81501384488710c8fd08bc857410c2c0002c4a36928580000e263bc836c0e0003a0742004c69fc72c0ae531a35ea2a11f910a9af015cb267cc2b29fc207500e0003a0742e880086d0f114e57b9632c1903344b8ae52410dc2034b0c150b31de1c6c0bee0c0730c584f,
  0x6af39e7a0db987901e0a805b28d96b2a1208b032024532bee929005f820c003a1006005ee1fc72c0ae5302a15a7b4babe8128e6441821b128e8441c4060f01f30281321e5f28a889227557079000e8400afa3405f0da4a76b6bd1ae8a6780d7df30271061e5ea09213cd8018883000e844cc9b7c8c21270f313c001222491823cd26899000e6dcea1273c0c44a0000cc190da08a094249dabe448a921250c7124001f2af782224800420492228003a00066424e0642e4396569b75731244c1c0128849cdb997ca91247ba81824753408300000ec4944424e6c2539954d15cde449120f955ca4491eea04c0c14d09a863079000e81d10010da1e229caf04e6583344b0c81b0cc8210b16fd9704488a6d02c000742161f7581578fc17a02b5f455c2c000742aa8d95c4798bd1f88a60b0001d03a20060040d05872c2fe89ca4442c95f43fdb7e25c430b0a241ae72c490420a0e08b11dd43908b9bb74e640d000,
  0x1b60b580062000e864e0a80be770f1446b37138960cd658c6a5189d000aeeb42c30f20003158910c188003eb0d200001bebade848441a37360b5cc9bc89218a9486200000413beb0c40844407a8241f4e6062000005ee3eb7c6084440698241f4341cc58c188390620000043c866820f5663c57096224432274da1d5cd9a0042f39068423460f01eabd65a09c330000021d025bdf3869022c3960f41ee53044084730aa95742409c4d8928ae6f846b2d8484b4332c324f28e50c4c5fc41433000087118330660000043808411a6e810b2c0b425957092000b8d96c9725a1c0003a20021c24e0a80be13425cb23b81f4332e00423d971bf31064b19031d63e37033000602c08830830000043cb966b7041eacc779115c25be910610daeb5f6c089c1dbc00f2001d09e23e82a0218007420042204372cd6cd19ed00ed741dbc86be7f9b105b2163807090c4cc951298cb076001d08014da1d42c39b73a681cf021,
  0x44c07a56ae5a179c90be01a21292348018001b336c6b84603c0000ac4387479cf20e682b001624154c77906d81580074200cfe4264240ac151ad736129cca42220ae5950ac0d8cb0150007455743244b3201b41c4da2c00e0003a10020f01c3960972c8568910f4f543d9cd65623046d255c2bd146d7109ca6561c5494759c1c00007021c3a3c879c7341e0000700a838838000e89ee01a0b00f25206709609edfbd21602ac35beb10c2c43aa1188a2a0d181a000e88008660d6fac108627ab31de43fa79c12d130720902184487541a108d183c07aaf560bcf078001d0803002111cdb966b668dccb5d6bed882d90c1c0950e78ed0ea001d08017d66cac4be9050275068423467b41e02d07b28d60875100bed5c900120bf1620480d07bc240000eaa64120485f620ca187500000dcd83b732274003a20c412e592401231622487d94c1102115705c09ce608d0f24b44eac365928e49147b0abf980a85,
  0x2b004c003a17440043c06b9cb032b039630e678108643a6069a2b475d42684d83c656b343d87a0a4ca8e603f11b3823b8280340020899d59acac1e0720fb1242908647cca97088407f2540d0007420045d396ae204da2b479f72701bbd93bd494321d3026001d08010295c409b654d6e597abd46cf2702105906ef656196c09f10e1d9d395e1900980010c0c40a000ae35742199e0c80f4e996c08e04c003a07440064548972c069a2814026120030780d7396b01870701905fca42c00a28488e1dc25c559c211e704b4d0e10a0b509806000e843b838123542590ad8dc1e83dca60848f0e6b2a2ae22c46d710501e41c00010c21c16a1279cf20e6838000e84220753c81ec16b2a05a0001c02b00c0180058da100b4240009496fe89a2105600015891078019ead0ea5ed2d124f669419253348336018003a1002bd4e1a6b72d298220420145610901aa4a26c42b4500c6ece608d18b5c688c9c0d8b0d96006,
  0x1d08130288d03d87a478902249cc11a1e41455e0b4258098007422511a4580987f11e2408922588a4e06583da4aa6611a32132013000e8400814368e591e2400a80e62289b0bc754fe15504e1ec3d4533991604906a46810c4684784874e1b86400e001d03a174400409b960f01ac0d4e5ac061cf10218960f81d2323a42684d8599391202303c5c225a0dd812a81ec3d08689b3248a1291da014ea9244f091c701cf63645c6b25763a2e402800742e88018010e40c43986a0f018c341f67308458b3961902f0920c93a61ec4300700a9e533b4f654b815d93f28a24da68ed9cc8762d0d873e7898e0e022e73c0280096ebf53c140062001d0013369356b88a807a59c19d25
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (1492, 0x200401000004100, 0x8060000000000000),
  (1457, 0x202000006060000, 0x8000000000000000000000000000000000000000),
  (1493, 0x100000000000900, 0x403000000000000),
  (1494, 0x9001801102024000, 0x100000000000000000000000002000000010001),
  (697, 0x1000000031003100, 0x200000000000000),
  (1252, 0x800000009004, 0x400000000000),
  (1408, 0x400000000000820, 0x4002000000004000),
  (1280, 0x1001800100008024, 0x200400000000040),
  (742, 0x9001c01142008800, 0x130001),
  (1476, 0x20000060c000d04, 0x1000000000000),
  (1144, 0x800082000000, 0x2040),
  (776, 0x81028000c100000000, 0x240),
  (823, 0x400000900500008024, 0x2000000400000000201),
  (1041, 0x2000000000006000, 0x8040000000000000),
  (1171, 0x64000030c000000, 0x200000000000000000000000000000001204000010000),
  (231, 0x1000100010000, 0x200000000020000000000000000000000000000000000),
  (657, 0x9001801100004000, 0x110001),
  (774, 0x1042401126422124, 0x4000),
  (706, 0x801002000000, 0x21000000),
  (374, 0x8201910106002924, 0x2001020000000),
  (351, 0x4900400000924, 0x400000000000000),
  (279, 0x800000008024, 0x400200000000),
  (556, 0x200800206028904, 0x1400000014000),
  (543, 0x20082924, 0x110000),
  (695, 0x1000000d300801302420000, 0x400000000004020c1100001),
  (206, 0x8200800111000c00, 0x200000000000000000001000010000),
  (273, 0x20410100cd582422, 0x8000400100008111),
  (461, 0x415001004d500000, 0x480000000110),
  (250, 0x8011000000000000, 0x10000000000000000008111),
  (221, 0x100e00000000, 0x10000000000030005),
  (476, 0x9011800100000000, 0x0),
  (503, 0x2000602, 0xc0000000),
  (27, 0xa004e26, 0x100010000),
  (226, 0x9040800119402420, 0x200000000000000),
  (511, 0x800000000204, 0x2140),
  (513, 0x40000019402420, 0x8200000000000000),
  (542, 0x1041804102006000, 0x200000000000000000000000000000000000000410001),
  (288, 0x800119402c20, 0x200000000000000),
  (587, 0x200000000000602, 0x8100000000000000),
  (605, 0x4040111940a424, 0x200000000000000),
  (663, 0x80000008c008c00, 0x800000000000),
  (354, 0x1000600119428820, 0x208000000000000),
  (720, 0x8800000008008c00, 0x5000040000000),
  (609, 0x1600100000000, 0x44000000000000),
  (748, 0x9400000, 0x2200000000000000),
  (746, 0x210401000000602, 0x8000000000000000),
  (761, 0x8024, 0x40400000),
  (225, 0x602, 0x1010000),
  (548, 0x8008c008c00000000000000, 0x800000000000),
  (366, 0x481808086026, 0x0),
  (289, 0x9402020, 0x1200000000000000),
  (566, 0x800119402420, 0x200000000000000),
  (567, 0x21006100000004580000, 0x80000000414ac0000000),
  (535, 0x1000000000000040180000, 0x4000000000404800000000),
  (123, 0x9200910111000602, 0x4000000000000),
  (205, 0x200c0040c400204, 0x40),
  (214, 0xc00402000204, 0x400040),
  (29, 0x84000000d400000, 0x8000000000000000),
  (52, 0x2002000000002416, 0x8000000000000000),
  (82, 0x980109c86416, 0x1000000000000000000200000000010000),
  (193, 0x2000000019406416, 0x8200000000000000),
  (183, 0x2000000060006416, 0x8000000000000000),
  (210, 0x200088010c006002, 0x1000000000000000001200000000010000),
  (222, 0x100000000c405306, 0x201000000000000),
  (80, 0x1084106, 0x410000),
  (177, 0xa2016, 0x0),
  (246, 0x9000982109400206, 0x200000000000000),
  (230, 0xc401006, 0xc000000000000000),
  (247, 0x800000008200, 0x480000),
  (257, 0x2000300109080000, 0x1000000000000000000200000000010000),
  (232, 0x3401800104407004, 0x800400000080000),
  (252, 0x3401900504407004, 0x800000000080000),
  (163, 0x1001b0010c004100, 0x200000000000000000000000000000200000000010000),
  (264, 0x1c01124021904, 0x10000000000000000000000000001200000000010000),
  (162, 0x4210, 0x400000000),
  (287, 0x2000000000006000, 0x8400000000000000),
  (72, 0x900109086c12, 0x200000000000000000000000000000200000000010000),
  (292, 0x10c09000c00, 0x201000000010000),
  (308, 0x10c0d082c10, 0x8200000000000000),
  (270, 0xc006d00, 0x1200000000000000),
  (313, 0x884000000c106c00, 0x100000000000000),
  (208, 0x400100006081000088100000, 0x0),
  (216, 0x100008021000000000000, 0x4000000000000000008060),
  (229, 0x100019041910000001100, 0x200000000000060),
  (86, 0x900, 0x300000000),
  (180, 0x24006d00, 0x1200000000000000),
  (2, 0x4000000000000000000000000000000000000000000000, 0x0),
  (3, 0x0, 0x40100000000000100000000),
  (7, 0x0, 0x40400000000000400000000),
  (12, 0x0, 0x40800000000000800000000),
  (13, 0x0, 0x41000000000001000000000),
  (14, 0x0, 0x50000000000010000000000),
  (16, 0x0, 0x140000000000100000000000),
  (17, 0x0, 0x440000000000400000000000),
  (22, 0x0, 0x840000000000800000000000),
  (23, 0xe0006, 0x0),
  (26, 0x1a0012, 0x0),
  (28, 0x200a2002, 0x0),
  (53, 0x2c0024, 0x0),
  (76, 0x10c0104, 0x0),
  (84, 0x8180810, 0x0),
  (92, 0x40184010, 0x0),
  (125, 0x8280820, 0x0),
  (129, 0x20282020, 0x0),
  (194, 0x9080900, 0x0),
  (217, 0x41084100, 0x0),
  (227, 0x60086000, 0x0),
  (228, 0xe00000006, 0x0),
  (233, 0x600000206, 0x0),
  (253, 0x1a00000012, 0x0),
  (254, 0x200a00002002, 0x0),
  (258, 0x1200000212, 0x0),
  (263, 0x2c00000024, 0x0),
  (298, 0x10c00000104, 0x0),
  (310, 0x800400008204, 0x0),
  (312, 0x81800000810, 0x0),
  (323, 0x401800004010, 0x0),
  (325, 0x82800000820, 0x0),
  (328, 0x202800002020, 0x0),
  (338, 0x90800000900, 0x0),
  (341, 0x410800004100, 0x0),
  (348, 0x600800006000, 0x0),
  (352, 0x401000004210, 0x0),
  (356, 0x801000008210, 0x0),
  (357, 0xe000000000006, 0x0),
  (359, 0x1a000000000012, 0x0),
  (360, 0x200a000000002002, 0x0),
  (362, 0x2c000000000024, 0x0),
  (364, 0x10c000000000104, 0x0),
  (375, 0x818000000000810, 0x0),
  (376, 0x4018000000004010, 0x0),
  (389, 0x828000000000820, 0x0),
  (392, 0x2028000000002020, 0x0),
  (394, 0x908000000000900, 0x0),
  (400, 0x6008000000006000, 0x0),
  (407, 0x602060000, 0x0),
  (410, 0x1202120000, 0x0),
  (413, 0x8402840000, 0x0),
  (418, 0x800482040000, 0x0),
  (419, 0x401042100000, 0x0),
  (428, 0x801082100000, 0x0),
  (435, 0x408042800000, 0x0),
  (438, 0x206000600000000, 0x0),
  (439, 0x212001200000000, 0x0),
  (443, 0x284008400000000, 0x0),
  (445, 0x8204800400000000, 0x0),
  (446, 0x4210401000000000, 0x0),
  (450, 0x8210801000000000, 0x0),
  (451, 0x4280408000000000, 0x0),
  (453, 0x2060000000600000000, 0x0),
  (455, 0x2120000001200000000, 0x0),
  (462, 0x2840000008400000000, 0x0),
  (463, 0x82040000800400000000, 0x0),
  (467, 0x82100000801000000000, 0x0),
  (478, 0x42800000408000000000, 0x0),
  (479, 0xa000a0002, 0x0),
  (480, 0x202020202, 0x0),
  (482, 0xc000c0004, 0x0),
  (485, 0x402040204, 0x0),
  (486, 0x1800180010, 0x0),
  (487, 0x80808080800, 0x0),
  (489, 0x200820082000, 0x0),
  (490, 0x400840084000, 0x0),
  (497, 0x1002100210, 0x0),
  (502, 0x400042004200, 0x0),
  (504, 0x800082008200, 0x0),
  (505, 0xa0000000a0002, 0x0),
  (506, 0x28000000280020, 0x0),
  (514, 0x108000001080100, 0x0),
  (515, 0x808000008080800, 0x0),
  (516, 0x2008000020082000, 0x0),
  (518, 0xa000a00000002, 0x0),
  (523, 0x202000200000202, 0x0),
  (526, 0x204000400000204, 0x0),
  (534, 0x108010800000100, 0x0),
  (537, 0x2008200800002000, 0x0),
  (538, 0x4008400800004000, 0x0),
  (541, 0x210001000000210, 0x0),
  (554, 0x4200400000004200, 0x0),
  (557, 0x8200800000008200, 0x0),
  (558, 0x202000202020000, 0x0),
  (559, 0x204000402040000, 0x0),
  (569, 0x280008002800000, 0x0),
  (574, 0x4200400042000000, 0x0),
  (575, 0x8200800082000000, 0x0),
  (578, 0x2020202000200000000, 0x0),
  (588, 0x2800280008000000000, 0x0),
  (592, 0x42004200400000000000, 0x0),
  (604, 0x82008200800000000000, 0x0),
  (607, 0x8000800080000, 0x0),
  (618, 0x200000002000200, 0x0),
  (620, 0x8000000000000000000000000000000000000000000000, 0x8000010000),
  (621, 0x8000000000000000000000000000000000008000010000, 0x0),
  (336, 0x60206, 0x10000),
  (347, 0xd80408004c42, 0x40000),
  (370, 0x90800082016, 0x10000),
  (383, 0x3000000000003003, 0x800000000000000),
  (306, 0x4022442, 0x40000),
  (166, 0x408000000000, 0x1800000000000000),
  (334, 0x49004, 0x880000),
  (271, 0x1006, 0x4800000000000000),
  (173, 0x10c00000000, 0x100000000000000000000000000002010d0000),
  (168, 0x602010c06000000, 0x100000000000d0000),
  (24, 0x2000000000012, 0x1080000000000000),
  (0, 0x80, 0x0),
  (1, 0x2002000000003652, 0x0),
  (8, 0x2000000800003000, 0x200009000000000),
  (10, 0x2042000000003442, 0x0),
  (11, 0x90009002020, 0x1200000000000000),
  (15, 0x2800891009002420, 0x2000000000000),
  (33, 0x170c1000000002420, 0x102000000008000),
  (37, 0x42000000000652, 0x100000000000000),
  (31, 0x418c02000200, 0x80000000000000048100),
  (36, 0x8001b001000000002420, 0x300000000000000),
  (20, 0x66, 0x100000000),
  (30, 0x410401000104, 0x8000000),
  (34, 0x20082400000824, 0x4000000000000000),
  (35, 0x82400000876, 0x4100000000000000),
  (45, 0x200901102020000, 0x100000000090000),
  (21, 0x90101000966, 0x100000000000400),
  (40, 0x410401004944, 0x40000),
  (117, 0x400000870, 0x2100400000000000),
  (128, 0x2000000004c06002, 0x8100000000000000),
  (90, 0x10081008100000000, 0x2000000000000000000000000000000000000),
  (126, 0x600000000, 0x10000000000070200),
  (149, 0x1000940, 0x20040000),
  (155, 0x200000003002, 0x88000000000),
  (167, 0x1000940, 0x40040000),
  (68, 0x88200000, 0x4002000000000000),
  (172, 0x8000900182000920, 0x0),
  (159, 0x8000e01100008834, 0x100000000000000),
  (49, 0x10400001104, 0x0),
  (174, 0x10000000940, 0x200400000000),
  (185, 0x400140010000, 0x0),
  (188, 0x211009100000000, 0x1000000000000000000000000000000900200),
  (189, 0x10419000000090000000, 0x20000000000804000001200),
  (169, 0x8000000082040950, 0x2000000000000000),
  (46, 0x2420000000000850, 0x41040000),
  (91, 0x2402800404040000, 0x1010000),
  (96, 0x402000000000402, 0x1010000),
  (43, 0x410500000966, 0x1000000),
  (186, 0x9004, 0x44000000),
  (112, 0x402801006020940, 0x1010000),
  (144, 0x8000801006000820, 0x1000000000080000),
  (190, 0x801100005104, 0x400000000000000),
  (148, 0x800100004126, 0x44000000),
  (220, 0x300100010820, 0x3000000),
  (207, 0x2401100001106, 0x400000000000000),
  (237, 0x4001c66, 0x40010000),
  (196, 0x4000401142000900, 0x80000000000000000000000000010000),
  (64, 0x611100001966, 0x401000200),
  (95, 0x4000601042000940, 0x1000000),
  (102, 0x901106004924, 0x400000000080000),
  (51, 0x80148076, 0x40000000),
  (109, 0x1008100810000, 0x1000000000000000000000000000000000000),
  (74, 0x8001901106000820, 0x80000),
  (85, 0x801002000000, 0x21000000),
  (135, 0x681801106000940, 0x8000000000098200),
  (78, 0x20052, 0x41200000),
  (63, 0x800402020052, 0x21000000),
  (47, 0x2000000000976, 0x8041000000000000),
  (9, 0x10100000966, 0x200),
  (79, 0x1202100001940, 0x200000000000000),
  (100, 0x900088009830, 0x0),
  (110, 0x300100000960, 0x200000000000000),
  (115, 0x600400106000000, 0x8002000000010000),
  (137, 0x80010000903100000000, 0x0),
  (152, 0x80010280909100000000, 0x1200),
  (157, 0x10282f09300000000, 0x3200),
  (58, 0x2483809502000020, 0x200000000890600),
  (66, 0x408403800940, 0x0),
  (130, 0x200000003400000034000000, 0x1400),
  (111, 0x6200600000004000, 0x80000000000080000200),
  (104, 0x801400008076, 0x400000000000),
  (120, 0x6700801046004100, 0x0),
  (116, 0x81800502000000, 0x898200),
  (41, 0x682c01106003906, 0x8000000400010000),
  (59, 0x1002000000003046, 0x0),
  (42, 0xc01100001104, 0x400000000000000),
  (71, 0x801002082926, 0x10000),
  (44, 0x80880502000800, 0x2000000898200),
  (5, 0x801100000966, 0x10000010200),
  (19, 0x976, 0x8081000000000000),
  (48, 0x40204426100000061000000, 0x614200000000),
  (4, 0x600809102811966, 0x20000000000000000000000000000000081010000000200),
  (6, 0x1600c09102810976, 0x81010000001200),
  (18, 0x1600901546002976, 0x8000000000000000000000000000000081400000049200)
]

private def stream5_0 : List Nat := [
  0xf61f6109d51149ec0056d51aa319c07b3072640c28a0fa744453c9b46ad09a27b0006883586a528a4c448748c5020d100068a68a102000f61b4c1a02030220cba841206880059cb5a600e8c99344001a3068733138b199b0a86780056db0c5d40519e796688d0d90340fe026175000d11a356d0baf2201bcd030151df4272e30680b5425e56b4d100068b5b5c1b38342ee1df04409cee8cf59a091640cd8545cc68a2886a6f00b8cba0080a9ec3e0897f6f24cf000adafe2c0b3809896d73b1e0daf09d91bd1a41a9bc4a932e1f5dd00068c17601bc3706002b6b9589cce01419b8746842a2f48065d4005812a04640034468ad1ab6aa9670cfed780a73b6b6d8200ab81a02d96570622de61faa721880b0e30db6c8b4db1240125e0835afefe1d3819774ed4a32f03061cc8390a16c4657013427079465b415be34850d43214000b29750b0594003bf5be429f6dae8264280058105c0b0ac19d06c188cddb2,
  0xb502d5e85d1a235080a1a67600160abd230af4000730eee10cabbf000d199d9d50d01dcf933b0011dab93ba00027ab5b853e6ab0330730eee10cab3b000aa9578775cc001a2b6488126838175551260e91b9a140c01603e352a31eb4d0960a340056d25c3d8f09df3c0325460000cb600ba800a275b64533c670c3412b3a61e5958931362b5f868a7b1a87c2421756c520c119cf2ca001a2b460d016e4c262ae240177a1742a4693d80068b212c31b13e12281c0396c520c12cf95e473cba99551027cba800ada2684a2ce47438c8aa372ea001a2345ada1c03906e915101b23383a40961c81f93142a9e0392b808d5626f6c520e15d3530a4443da0f1d63a61b965000d1a89d6d670c3402803b3a18033dac634ce587310638ced8933db2cdd5fe10a79a5d43405b33c68405165b481880b19b81a0fdfc04c3409eed902877c96d8f3b278c34869bf71f63f56e10a000d14d10584f71443553632e20900420,
  0x5e8430003453a4f06172f77926e5df02c07d3d5579a97aca31e480068b5b6b1175914ce19eaaf67c0a0d89d55eb20d7a47b2ccf2400345adad883b1d56710a4f83be07cbdcbad3c5ea6d17a0542ccf0400345a275b59e48a670c359d02561ec49899f06c520e1a1eb5e8150b336f000d15a356d0e01c83733b914720e933806007e1cd0aa78431dd0230586a5b7a8c7acadc3b137382ae83610c000d1ab6d823690c19c0540ed490e0af45eabddb787b3f67f82e85a2d0dbc00346a6edbe1585d5f67ed7cb6f0014f4bac306c41d8eabba00144c1cb3c2b8ce81f54f85644088a0a41e15074d241ae8e91910c218002981800d8cec0048a2caa359dbc9782eea9e81c03f070b2800134efdfb80013d5c1df875550f2400345782f18dccd077408ddf2f22b873cd9073054f5aa528c774000c098011c27cf4bc60012623b3baae0f0400346adb588bac76ae2ce19ed7067cefddd1d0ad6cec1641c38352a20ba0,
  0x4780010420f2228200056d1d2055b698786e1f85f0b74784300034468ad1ab690c776ce02c8610c15280e0b82cafed089f210b3e04909d058614e42ac4de0c21c87e87cb087b0ef1fc3ac71a4d170001b1211422001a2b460d33724c1626db5280baaa8ed5c42a81cad15c03c2ef3e4e903a9d506272443a864fe0adfd8005580b27a4ff3e72102fa110010e1e49f210a59400344ada1c22006e0e4a359db643a4ce018439063260ba82c056bbe6854f2b8249eb18d30a3d8778fe0f672c5c0eb1c69345c00086e8445f8b841e2e00034568c5964510c0d016e6e4982c49882a3a478310db13c97f61d8eac0804b0ce9e1b406e430005130587559e0256754f0f5838124bbe04000ada600c0b3810edc44709d390bd151c395eb2b17bbfb00026c3b89a306f240056d0dc1c03933b880ce21c9d2061681578e51c6d883b23847a2dde0800ada431b7c8a78cce1fbbc913d5ae010753aae90e83be0a8f061a524,
  0xaa66c111d2554720300303346841b9480015b41b4670446159c148646c8811000b0cef8b319c7cf20ec1421082e54ce000339541579d27ac0b01f28ca946700034568d5b4c2aedaa0a802c8610114e81682cad09fe1086c1247e8ce0009c66681b03a2b86140034568d5b5b10769a0ce1f38608746697a1660a86701b03e3a059800346adae1e4549b670c345c0690ce178b248430a8f0bc9d25551469e9af8820c58785969ac4a1631362b5f85c00005008e7a82c843071eb54a124a3018c6c5571440056d8c0e2e9eb3861a21587c39624c4d8ad7e8820001402339f0840053ba7a0e012aef86ae2c003629a07c25823c000d10330572c859000346870245e489a10a654461790c27bd4e0632f20020f3c63d05e4f49870c75ae96af0a4615dee38bb0472e2ec371a85e40034468b5b4390700dd1019db643a47f59c0308725d5b15829060fa9a9857749bc3d9cb47883e020e02228c0c28001d24321bb8b,
  0x9313703157e3684082055d89e38c80544290000bdd700fe61400346ada1c677b382901a034c980c47ca219ed5ecd5c44c830e6072b4180ae8e90432f438abd4a400030a521c2d69302520001480e66714094a3b50860b948000d16b69da670c344608613e72a2f55140cd65899b8624c3ced00032a9fc4681ca82d34ed00068a5d64029a30b31eabbd3204b09608eb30a001a31480e6670c2d60a6a17446a01394d5c2f82a4e261400033081465f401c054734e508c338001a2d6d2bea059c00310a219769954fe6644681c004805ab9850015b4c018178d1fdbbb3810cbd97a1c45ea520000710d46083880068ad1a89d6d5dace186b6d170c699cd6361cc719eb10625658390700dcceca44a633e1a03485b930f78b1855336088a1bda4047e977a959061b1f09d58208058a33f0681813f9851a8345680b8000d058b20a63a454ed24b26a614003620ec754a180005c09ca182e000d18ce0680d216e4c496,
  0x49a6b000346adaaa957b388c8efa3148da2a3b11705b4850ad7aa435e90ca8cd245104402a11441882c7593849f0547f2ba2280001482a50c90c003463606ac2d05d5389080034468ad18098192c46542a4832d2176d02ef5383adf413882a48d5d2e41fc8b80034568c6543e2900b306045a2e2ce905eb2b777d190dc466a2a0715d1670015b4970f6482909218c9482001a356d81b1ece42af67149037bbe8c8c897a4668508b8e6a71080175359680b48b800346adb588bac7b55ece19e52477d1997a22e4e2174b39680b459c004f73587697aaf95ee9c400345ada408802d445c38d170005f70aced00068c1c677873478714ed05e70a590e280068ad183485b3da5882aa3c000d15a31c55db0343385e8c0d82109493b4001a234638aefcca98d0c2218f91c5000d183e08d8315502c9c5000d10c117bb502183e17e30a001a3513adabad9c30d290748c2cc79341d4e833c8c8c3d9d3123e0c543485b,
  0x49c4790b11b1726d571b5b26c7985c800688d15a356d27a1783183309e0a13340c670c36b01b588000c0202a0021bc4208361e6098938562872d8b08b41e48885ae242c478d6000688d15a311498f2683ab85ac45d59e1d58380b5df568046554151b30b217d484f3228001a2b46ada7204129a22859e4187d520166172f73585d42e20b204b5071d46aba3ac41d2d3e41748a00068d5b5610e341eaf875883a5a7c82ea0b000d1ab6c7b6714917a2f53566c02e85a2d06b0005577a6409612c11d659c0034568c1bcb3c83aaef4c811140b218430357554ab0babbe40c20d5891d5ace3072914000d11a2b46856768ff8895f2bdc8a17540c22cd605c538bc02e971a46151563a27b9070a4a438784500034468d258d64324c0bbc2e9ac0015b52181c35882c718d615f52da71ac000d190790b1d635da705d244bbd05800688992928d70a88546b80068d5b6469ac558ce28a8ec0ba1515d5a01ec3f8758e3,
  0x62b5f8812cf5a838c6200068d5b42947b392749552af0f81824bc6490e80437889486ae9779b01ec100f31e49f64bc9a8c53c43080041c748072b40b9000d11a31140ce17a404602c8a8668360838ef9c2949047084aad8205555ea11cb1162286b8b10b948dd99f3538488859060df0f61f0b3000d15a356d92d5519c30d0f50f8958ef1fc3d8938b90c2a709e86336ac3d8931415440868ad36a84885880068c1b43084d08213cd631639a33907a0d24442c830b342f50d240ba154319288c2188499700b124a504a0258154000f9a4027a49c002898d8bbc6b80068b5b45c80767040868900308b4d0a5432442885638c278d6d6d34f5b833464ae23c846c5c800ada2e59c30d5386b0318ce36ac3d8931462c83d06922216418598d74903186112624a504a0258172000949274ae498002e54b4498928002504949fa59184001a234568d5b42e8612780cc15266670990d600986cf349110b20c3bd280c2,
  0x68c2304889b9d08f03385e2f23140056d712f367c1d200e050c219c0e601c00346a275b459b3861ace58719d620c4acb4440e233a0c8c594c13025c6079c67c2d06893018aaa2ef0d8608a1a020e8724ea883166001a31d239020837925294314348678c0ee01191418a002b684067066c3119f77c1361f0ef1ec764ec13324a000a50c518a001a3033294338348670c6ee2c30270464502415c5e00e8169250f82553a27639622467000394a044488b0f66fc928003a4aa1551850ec35ec10837ce4500034618c314ceca6098f38cf85a0d1550d086c06aa193f87c19c001a304807e098ae1a1074184cd0c6000d18e919d30a3143405b93018977d54748aa83e9433aa1804520118a001a33b833ede0d0aaf8421861ad411123140034468c0800f021290614e28b30d01a42dc989b925aaa0550fa5a45c9c9104311012aa0c080444aef864070610b3000d15a3513adb2683a86803cce186c14678c3d9d312,
  0x3e04980052f77649c0034574607ac601c8c0d5cbb9260002e00f388746f368e14a03913c11b5782f3e4a441830a714934c770a1d6b11d56782e00034618abbd7705d7455242e523a5415093000112238ca0c5000d15a3513914bb5b6b661666045c09ead61c83a8c58227559e03104a0e19d4609094f03405b7f61805c00068d59e19aef949018f82880ba1857a1752c810e149b35eebd462800688d18ccaee2eb2605c411a7a0c41c4404f11829d8873e41845c000688d1a19aef0ba1860f1c20580aca6b8b9a021d4705ca474a82a0b8000d15a30917922683823c32a232740670bc591b0484b24580d79b90600c4e5a880722cc00513ada0545c40d670c3459b6d5d63159cb0e620c4acb0720dc1c19d91494c13025bce33e53540863930188633da28612c001d20900fe0c95c7d05341a8c6b04f9c8a00068d44c10cf603d3e140c403030c8200070395ac3aa7f18a7419e4646747c034c980c46d062800,
  0x9928b47093f000d11a35620accf19eb3e3aad88f905d0c25b89a8001230e0ca8871193a09780068ad1ab6b86320bb94033861a2303d4b70ac1601640d0386e64554f2b6c3c12b1225219e78aac556d8a36129000d15381296267c1b146c3e44a40034568d5b437440670cedf742a0e8ab0300543630ac881114144a40034468ad1a3faed03d035d1d072a807011b578c14beab1260eb31e4d12880c16e439aa0ee50e32126000e14b3d620ee50d9e128000d12b68c596ebb93c2803281582c08238a1d2972ac7a61508111641882871926000d1a89d6d096ce18692661cce588312b2d2686701601649c3499f77d29ac64f119c001a2b4619cd99c306c250f36089b90d016d488ce000d193b2ef84e1a2c3128000d1438aed79b034ce8ce8324a20e42719c001a35860d016d77d5482c754e4883250001a2b46adb26e7b0b8670c340b00b24c49e44aed0d219c2f0577b6d82c91608c06e01830f9e2c4ab5b13,
  0xbb8b01580b00e814d86384efa793d78d85e40034524c5e42603f3365703104940c67e0d427092001a2b4681a74154060524314bc8680b6f5d483be0fa754bc80068ade2c320677d09e0b1c32f2001a29582c0a017703a052160e0a060fa4980034568d5b67b49b670c34a00b802c498a0aed9141a43385e8c015db31b87b6d801930f9e254589385626c54f857e82cd888042c992165ba39b170001a3527a5e164a080003ce8de6c600394bda6926000d18933666da2e1f23cd27ebb84f07226b4f4340693e4596801431700002b93525e4d4003450b0158dc93f000f909480068ad18948b813c1c89f8680d216cf91659f2d8955c0d846988158b8000d157692679a498004278395900f8232b6500001409f24fe0693f000d11a356d0ce17a30164670c34dc01e70ac3cc057468ec4955cb70f4c4c30c003ee5b97805c280001a2d6d25e4d46748a372ce186b8561e601b8b476252dc3d31362b5f8800d1,
  0x9122e176a696db1248f8ce7bae393e1cd5d42682a9989422e00009d0e5226d41980ee8f29748492215c8f80068c2e0670690ce178b2376794bb00cc3813534c4298439b3401bb7919c001a23451715de48c8e6fd63a879769fe735310550580dd47aef10b0e29aa840f61e4be8ce0000800f370a3541dbb51d9220a9ab0b8000d15a3513adace18680419c05005489170ce58731062565a4d02e02c504348670bd619edbbe82309ecabd19eabb41183633a525a68630934a01700068ad182f41c05f5de44c1aaad1fc38a066c0315bc2ab5d8d6a5b979768ecc2611f81412400344092d98383866da1b83633b3181d1f382e81af35f104807e318ae1470740b8003463320ba9e8680b6154fd19b286088170005dc4fc2c3be82309cb31c3332001a2b460e31fd76c0d79a67424b9d0ec5e426027b0c1a03485b0ab080cdc5f7840fe11cfc092001a33be84e09ce1947292f081d2f069af5dba05d34f4942a027,
  0xa32dda1fc8f2ab12dc4a7e5d76a0150070ee18ab59f2804174d5938000d14cd09d0e55aed41980ea1dd1e19970b0a6b12f7678bd4e61d13620f8cd00068ad1ab698c6701a03485b9313724b0190ab63952c423a8e4a61da03643a0718375de2169a8994688e48a99a000d14cc9d439b15c1f18c3620d8c6000b533460f4a1778edccc80068ad1a259500560b26da6f10a0661c2ecaa419e8518c000d11a356181a0800f44ea34dd8aa82a19754e9105b23f31c3ac442fa4e00034619711263938b501d4be85b90f371f3077032662700cb000d15035a95327a6b1019678a68e64452fa001a309727016e43c989b8f98d98198c963a701d1270002509f03d358844b3c3984e00034623e1a02db999313702ad543606cd5181954b190440890f71168fc83538f1014124246f15721342707955b8cb196001a2893b536a0e68ce0e8662a9299104066ac11f0001cc3bb8439a33800345942734448933fe24c00345,
  0x3c9e9bb4452cea68aa800892278ca97f000d10bfb7081a078aa94e896dd8155a934e9fdb6955000d11a2c18b5224cc11484f433848445310bb14ca9a0f6f4c8111d34e5d4d634e4cb0ec2a05ca4469c0056d1d638d079ac000525211b30512368aa2e34e001a2b46914bb5b6c492ff6a668c1e94219c2f4792c9084c41b8362268188395105fc0034468ad1ab69954f4750cd1b18ae6019c09aa9e540cc2ec05621433986aa5091d4d0a34e5fcdca082fe002b1175678804a19a70003ac74bad69d0dcfdb622fe001a2b46a275b49c33861ace58731062565a4d3fc3381a03485b931370cf496032bb42ab6d892dcc3744251f4d43c87b1325fd912f48dd24e6b1d1270000cf99cb18066c7bca3380025319a81b138ea19d6da670ce00068ad18e68939076a2a0557a841cdbc019116a68338635d8bc02419c000d16532ed6db124ea1cd07c6680034468d5b5cfc9b170ce09c2f46db124cd02003d139d2b88,
  0x4c1898919cb0d6586315c305298388670c60eac13783968157808b04c001a2b46adb26dcfbef5db04a24b666ea2cc0b00b24ede834867778ff669d853e6e5c3cd6b8902cc0036d3086603ba3c1713d8598b30006645c18c9685e97a56b70a1d4f9d620cccf21a1d10602e00034568d44eb6815028f3d9c30d270450340690b6e664c4dc92c151e18b9672c38cf310336bb5890226db10acb3c97f89f8c003e286088004f68a526c92c0d89ce940f2615d46d2aa14817320e3218538b050359431842e40034468b5b6452ed4c4ce1d236d89310947b627926613f28492e2144e82baa463612099547021fe3a95756807f0ef1ec3ac71a4d24a00289d6d2ab6199c30d672c3a533be620c4acb49a7f859a06c4e33a495b68700dc6008a114000d14389826f1608929cf3fe81824089116fa544125000494af925000d16532ed334db6248700dc134c03952cd084b300068b3da2949b2ab5ae4d1e989a5feb0b70,
  0xac2f34138162821a43385e778ff6c352b030166c2cf584e2cddf3d20920e81100068ad1a0699d1701a03485b0aa160d0a90336a51773c207e130d00270c0a5838d7b04e001a2346a275b4345246725794988911074cc72ab1046881384eb46fe89a1e55703dc1380068c67c5c0590c162da6d81170001a297652406062b771661c5bc0b809809c5c0002bc5601d0b8001354a48b3000d15a356d7df26dbd39f5db049b3375090058a08690ce179de3fd031614b048a6c60c1b14cf090001a336d0901a03485b0aa161ce1ef3e55293538eaff605363f80c06cc1b8b325ed8a81c25090002b68188e2a2ad1bfa0f35e49a4b048c9147b8b3000d15a30480b2184302627fb62ebe4912cabb02400068a9a4bb0182813d89ad3d072a197841e6e8ff5c1ce509000289d6d79ece1868b3672c3988312b2d269babfcac3139e699b04c05805c8924e155de5867a0e5414026000d1ab6c0d89c508a530d2be67588048,
  0x13025cc2098000d16530b9126bb8e681ab505d641b780e67fd0319831022c244f3a701705c3fd9c6120004a650424ce6da80e62e40034568d5b59255b362c36b582789b6a42f164a7ac3ec3b1204e0001f8390705341201a04e09c0053d3accfab133d07e00013a8504e001fe03a0920fc3686ba605f041d693ad5899e03a000d141f81a94c24ce69bc93abba41873b3e5d5035403314d845848a702e27184a7792481f80068ac917849e0b8ff6c22ae93e2e0003950980001f0230825282480068a0d81db2401a24ce69889061f24f2f00b8ff64b58455d27c2400094c465414570d424ed403f000d16ad9b1ad60fc1d28582c0740da759780e800344076068a69bc0701a8eb19731c1f44198807e0001381d0366f0351974ea1f41d00068d20ce695e504fe01b95005609833bbc7fa066c2a875e02701380068ac915709c94409800346a275b6bb90a670c341702204c02a44848672c3988312b2d269babfc,
  0x5c56107e0f8b0a4b5fb3f53c242d04b554a844873800906450000f78ac0b225848000d14d8d5bad6098eb03f73ae5c3b06a3146603e82600144e418390703dd9e01d67473413048650e75939eb04c002b53501ee001a356d64812241b9d39aa141b3287f0a0993c5450e1dc4e0268b0e0033bbc7fa389c8d8504c001a2c8339a6c5c80367f01200051367358d932fd67866c1d00068d148138680d216e6e4987332582a03a090125770b9368260eb3be950064138000926d232032172001a356d0d337253008090001a2345074e6626bfc8bca88438a089826e9b07f1305f8ebdab0729e41d0000900ea21898171664eb464a3c6d0d98360740000e81ba7545cde0320ec7585c00068a0e84c06d3ac7e19e562090001a2b460d0ee4112ed5dc0400e81b73298e4b51735215022d7a06128d011d62928064188b0336941d00007409e53049091136c89993d2efac1027000d1424098ad67590333cac412000075,
  0x94a1140034604e1a03485b9b9261cc9630a91082289813a7aed45620eecf0cc4e00323f0a1ca6092ef8da0270016600d14c1f8001a2aee036074d4b500640c0a4819afaf8ccb845000d1813c4db5364668c1e3327a43385e7fa592c2c5c5e0bf9ee5823800741380068a13022b2404e6c47e56b9087cec9af10ccbd00cb74486a18b01a908609c0001b03a51022c50a7a732b133e67a114003245f8bb9429cd2ea0641b2fe794a09fc2ff9047ac3bcb01f80025304939a262421ccac4cf02600068b5b4241b167009eb5c84b267ccbaaf40cc5e013800036074a20f78af4f4e656267ccf4240005dc734ba836650a09fc32750e7ac3bcb004e001a356d04e058058260d3370130009a609a53049090759ad39d0981d4be1bc7d8ff80d3fda756041300094c39c0034568cc91771cd9067fc44282a6c0684204c50e128223c028e39df98677faa5ec2b6a7ea13000346ada0e254b2453a34873bf38061909cc95,
  0x658d0559917000d15a334a0a414c28b1b772f51920092c5585d931d00952a4605063d3d80e3648ec11430d6f24a1a66e0557484d6b589d130bbc189d5792245523d9090b2d1291708a001553c91228089a80068a4b6b7125ad62744c205538bbc39831372098249413995d4891250004955509124a002804d025a0000d421370094189cf5debf8429fc600c0d823055aec189280068ad1a4526905490d7835e06249434cdc0aa115d256b13a261451d50904484884500009a971418ec1140cd6b13a262b71190901cc891250007f4ea8810587408c80011826dcb225224002b68eb1c688c240005542304da0108a000318663706d416026000d1ab6b2401e014083b979e0e9f7b9f04cdd624c5904e058058450d337008000adb34d9c30d090116b59f3796ff4b69780c901a01313704c4ad130f08a00253048090001a2d6d044bb8e6a8567009a2b849650bf8d8b276031701b4780b8a08a80d220034dfeb6b,
  0x1641bcba9ac4196806d9160bb0daa585c48669459000a26c9157c6477d234ead151d83c85933f67ace8d63a669c830d6916164001a0b426869206d916164934f224b038304ef8b2000208423626f074ab117507acf0da1d577c52000489558aa82b3be0933406b94009a4e03787a3e75502e1470015b61f1381ec4e0003460bd561e99ac23ad38a000068952d218384c04b8ef9e01e44e000346a0e4942c860aa84e02f1402eade2109b88c92083514224a001a23be84273ca2b5928a000dc2ac8c90bce783d284001d0aaa8c8ef9a586a37017d602f0246500003446ba586061af0ac072b44216f04e000344a5d5588b8566f0494a09ac584d2ce406f272d389c54b0a890d062601b61721b125000eb5d413900152cd7bbe6b273c9c00068c17a3054b77cd64e7925000d1683c802ee45c2a3a454a8081e8770f2724e908222e001a335d026e855505d8c8ef8354ef8866e0f92ff64f588452fe652cf595b40,
  0x86c35400117902452323be8ca45c0034568c340ba8d50e6450e429940aab04588377c7fc6b859281552a487c0587486a80068d5b40a47f28b180d79b80bb190e7c82650100353275de720a13d61067d9208d5001201552af0d41ce323be3da6e17fb27ac4bf994b3d656cf9a032c682acc680006f01dc2b057390aa8a4054164001a2d6d154dda8d37079efc08f8938316a4c1a8648673467445228bb141a9a5330ade991d23c2c8680d61aa5d4a020a0a948a9185c154001a31ab55e175a746477c840d60eb91b1fa8aae25c8ae8680d0000d11a316791341d321c80de1502e94069c842b11751d6cf1d248d8fd455722e25743405900068ad1ab6b2401322683b0d0091fc928730e87214c8b20b218430554558aa9df17540d340418d753850026947a9218c1602661e0e1891cb626c521207a87c3bc7b0fe2564f4550aa000d11a28335d0818a0883358f4d6b11d28e001a355611251c33854282521e9967,
  0x842f58479d2058a30d4149000d16b6825062f59920d71de3d84289284273d37b283583f993a0c1b636526c041c08c8a48001221c210c8227e094a400068ad188bbc90ec07d922fc64a52e6813d0c0151349768566b1063ac1b6441a720886ca909f85c11f528e902c27a001a356d27ace1868670aed923b2aa25a24610d3d064c3ce7b12650c4d939eb28e000a093d55f3a412830a7b5899e9420a8dae399d211e4f40036426aaa99f2ff64e245a02fe652d0595ab365850800184a62214a000068ad1a89bc922eaa8300544d25d88ec2b2864459e0326746d10511027a001d211d001401b889430045c003455da078100aaad71104c299a84b06b11751b6cf19ec80680d046ab7079efc0beda983073222a9a2ce2a8003240120123f9271d6d2d5b0f21f43b1250d50002a86ab766e0f3df811f83024c4687b3102a80034568cc90048049131fc593c71aa180338548305d83d917a7e5d42e1ac4196806d85d,
  0x8af4ed939508e690db10993aa2640048928e51c0034533213137d3b032560e6c84131588e633c2b0001a3036650bfa2b95f64ec063c43f0e1429760672b0001a2d6d648024024f6914c36448e01b3100a49582bcc49879b977c12647da82c3608aa94558235c479223a48888c0d9000d883b1f02c200189b15afc57800345900560dcbbe748e842a1580015b63233861aabd87b626247c1899580015b6b10560aece19e33d284cf9a034156cd08763435b0524003c96d65082a142000d16b5c9a13027a4332400921160d6e0bf5882b976678cf4a08db680121a0b4b56c3c87d0ec4943800034568c51cba9490ce178a51551b26e5df04984223ce902ca72545463d61b2001a2d6d0640c40fb245f835c428923fb084e789f4deca17f43e64ec04778f61fc4363c24d808381ae2c91b2364000db1d28291890d21a002b6870122ce186c2127ec3d8931362b5f8aa80022f340a500068a5049e9482926e5df049,
  0x82803cd301c50c3082100f0015b42fd620660219200f0054919ed0767e41da08c82400726048d8fc3ac950f21d8b80efa4d16c3052900f001090f20421e4798f38c819000289d6d154ce186b3c8c8c3d9d1b46240f4af071934749011c81042a8000aa8887b67794377c124da0aa0015b57720254b3bc0a1430922a8000aa0cc078104401b3126273cf6ed6a6290e00cc000e6c84131588e633c1c0002b6b2401201244b0d1c05244c95e624c3c6c91412424447ac13a4434221189028886b9221b20020baf124eb087590d000514dc4170a87b46c80022e5844c8001b2e7e24bcf2b052e7b099ad72124d09890c7a6b106689acf0261cc3aaca1e4b6b64e19800345ada264a132461a9be9d9b94100e01cb0f9b6c4842ca12bca14e6c3f6504359389900013210cd1284002b6d622eace19e33d13250a565245eebd17aaa3a77134260990002642bda967c508261d58f6d88a100068cff1b207039a13033b28,
  0xd1ab6bfc9341c03405b02873465963092d8a3ac971d6ae8608c10003a00c8cb196000da0330643b00049a0e0dcdf1aa50f274a582344724546580001205e7b0cb03d10283c888f04748bbc960250d7f46436805c0054a91432c8ec78602bf8da0251d80c247c88b50f24a18cb0015b4110d99e8ce17e3250215ac4e898281420ea8771d80015289111e7486c80068ad1ab6c406c81ba4d07003812eb44896701817e32523af053494711e2512185b54b1ee9886c14050c3b2918ee32c0034468b5b5482ed04007807b7029f148b5bcf3686b6d046416c38c19bbe228e9e8f8eb18232e4d09844603c00345adaae99c44d7f90997d2a3524bdd7aaf4196002b68fe1ecce1268ef182001a28195db47e60828a3032c150b6000a96b5c9a130120e658e06600004817a0f1fc8e8aa2281cc07c4460505180c645fc6d00780068ad1ab6b24004aaa8386023b681494971c61ec3d089538bbc201b435a094a19d5,
  0x8a4f3e27376b5232cc14181d87348a445533561e984d0015ac4c49a70b5899e1cc88b560b38ec00047eb58989345f465800688d19ea3241a201004c898fe084bab856f01983385e82eba1df04928b60839d42abc20c6b8c109a186ab08b27107837d543e61702680068b5b4a0d5f1c75185b8be1d743eaba9077a19800507900504108667482c059079250084001ed2ce1d05800068ad183506b0662c83047b2ec1d1e9866000d15a33270a8d4819b2865217595066ad6e143a928abca64b3d6277c36c75cef67830576021012166ab54511c7308181c47c6fc5807f46c084002ef5a24886080068aa4176d5ea88e801090b0ca17cd99aa83c0f0e6021000d16b6ae638c2c96a4643e438c430833988f89006600126838aaa066001a30520a6141ae817000d1ab68450cc1a03485b9b9260b185501e05e24c5279ee66215a01c60ce272fe6031e060bfc9341c27b0360334f1f1cd63a803c001b40663b232033,
  0x632626e0550331ce538b90606ccda03609a00259cb59c02e4004573323805b00068c1345b05b930e664b4730a8134001991c01322bb28a9f12d93819a147b61f8b6000d15a304d0b72626e3994c52580c85494e2d83b0790eea11f182c17274426800adb6a0a033813a251c4aa57242d8003459a2c902626f3623800cc9106ebd225c46a1511c26800688d15a32ed7a80788102009a1a03485b931371481630aa008a7c5279f138da1ad16d191df0fe90f50438c44848ddc210cb184008003629de50ceacb01fc001920040131fe838cb0044744c49a7cc3c86223c0e6008000770f23c9813015fc6d1df4643aa3c8001ec3d617eb133c286ef8d99b46b23c8003466483b16a802404abe83bd49121cddf46420e7215547a3aa1824bc131075597787b08032081cc04a6b7e468cc1fd0555e0020015b4642ba1ec3200056d9debb99c1c800420a839d223a0f4a19b48c83b00007498e1e5010cb000d1426bd4,
  0x70a7c1c59d21160b1b1d4a0b80b80034620322886b026547a49032923ec9cf90d90ba5d5c29f07167484582c6c75282e10d0006d08e8250607546c8981b20017f2ff602480000999135882b33c286e9024b2765247c0034568c0ba4526976c07c1e44011c7b57f8545fd23ed447c4ecbbddf1450fe176c1402acc0b80034679245db1099ac41599e1437481242a48f5a46b86085d11c001a348a05c23880c403dabfc2a2fe91e7ca3e05d84359a4217505c001a312023e7a97f8545fc380475a83e41750d21b2ea36c75b8546e2380007021a480001ed6d64348f8006c445de4d4e0ec0ba201f0ac41599e143098125d208783c6fc2a02a8ec71c17000ada4041733821a024021f022f5899e14309812443c1e37f0a8170000dc1c91910d000d1ab68520a6144283386986ba16103000c90023b9892f3dcf84d03c0822743f91e2d91e5a89b81dc0c9987c6134001991c02d80034468a136cc01a4ba534a30b6,
  0x2063641750720447c344980aa4e2443a46042448b943241190da02e00050a83ba4270001a2346ada2389c11f670c348a32a604248479209d07cad43290ba18593a6435a5d5c29f03a4c4c458426247cd4430f0b80f0d3424200b22a18e323e001a356da0e088f6b3864a1508fc8f8f87cad43be842176c109e804d748f80068d5b44d09128141c1136b670c942a11f91f1f0f93be842176c14026ba4e00008ea0e23800346a0e0b8344980aae924414279245ca1b028c8480da02e000d184702e0c27ca4408513a520e402e0000788081f9144e24c0557485088a091604364900d9000d18349ed79245c3b1433d6cf2b1142000d18170590c2182a510042e4e04909111e7c90893800047c701387027c84289d4608c4571380015b44cbc910e17d9c43990c4e000023650c9cf6bc96c4ab08f800ada1b838072880ce21c90d000d15a31769140b88a09212223ed410d88023a31b026547c8903290bac9cd6975
]

private def stream5_1 : List Nat := [
  0x1aad04170006320e80780068cc924d80f1a8008170690ce178b204c09b3d86cc496faee6168ad9080080032421a02468c892072105b0ad03c514d78d90002b6450ad000450478913a48e9692ac2302d8000ad842068dc0ad0015b5f033861a73d87b28624c9d899eb15a001a2b2400834e24bcf6faee5cfbbc3332105b04c46a6c46d9108441300056d284089afcd06700100491709a00026cf605d125e7bb973e3645681e91723c9c3c97088f07002e001548cc081270001a23469144e07f8680b72611e3992c6509b105423aa124bc1315a9dc428813302b40010129e27442947463236998a31482b529a301923322687b4882b4005a85de50c1894f00027442a3228e0004d07728050800138b52380f6afe5fe4e0003627933457636f098754a1cb0270001a23450dc1c0394407f86180f10139b22919231046ca07f8a315ac9d09a30a8b1d61207b17636da8a334c50bc158d9000d1886b24012506448d1,
  0x130b0c06583588a4b3c13a7555faef24413000072880bb80f17527a13000375825125e7b9f7de09c17000688d15a33245da078103ef012012839529131fc2682e09849c148680b72602aaee23a2aa2f8c40e60a400029ad7268b3829000d11a2b465dc9e0ba84e2281ceabd422cef4cd639d0de2f05ead650ad383083c0528023649c4c022e3e9af0a80a40034568cbb892bc2a7e1668785c4006b105ad40de2f142b4e0535363303909c001a23460d219c2f16482f20283cd070aef811c2184f60839c6ba841642e39d4ce35c213b12c01340034605d41c9384c0d016e4c0555dc4745545f1881cc2600009941c581670a81d2638d028b208ba9b804a130003469341c683aee3905d43786650a0f014b4da5d0aeab11309845044d421aebbce108b09c175b4a88a921508f47d09800092a350f645a331c004a130003466c41d81705b930156aa0ec0ff2687902e000d145920653326ab12c1678cf46db40,
  0x2c11a4a189e060a721385f6e94e8228000dc1ca2010103e8ca2d8a14580b80044979eee5cfbef6eb00413827000d16b6b245daf51f781e204080048041a341e44c7f09a08493ad41c60ba4c0555dc32c8ec9a1887b4398210000b8baaeead7268b382e000d14335461423ad0b50f05c001a2b460421d82dc980aaa417707f9343c810800042de0ba821000d19920450520b8048049133d85901e8c3100265a80d2178b24179005864214584e45235c680b8d8c1480068d5b683927098b08f90e30ba1a2a60aa2ea130003469142c8348670bc590a548409cbb85695522823d02aac3a46415e88b0c6d8c5900068c49c260b20d016e4c055948bb88eb6b8be4a44c1d5164002b684e58438c55149ad62744c4063e42c8002be358e75e41f2154001a23450dc1ca20070316bb80f9758d316cb05a806035c94bba09309ec1466350171f2a9c09c001a3117792d883b04c0d12602aca45dc47494c9a13b050a784c,
  0x8fea64c88690b01557749a0ea3c8f69f21120840034468d5b40132402c02c0a9419121a43385e0ae08413cf609a0a41abdf3025f0170701033cd743cb7fad3216002001341c298a326a1c3d3be50b1801a8350015b5ef9812f8ce1868709e6579e5b12698c3c1302e000d1ab68570a30399c34c5df09c949b8052002b6b38009125e7bb973e665bac017fb6162e1f35fd5ace6827000d16b6aed670f51f781e0400123047f77cde1c2a87042001a3002052c90108271a20100484d9ed2241710308a138348670bc5924206615a078a29af0040008a08f1222d9562d23a44605fa3b0cc0001707005c001a312709c1a24c1f25dc1c82700009c0788111f8801380034609d228f905d0c34a032484290e2ddf42790b4e9ba04e000d18229176c41d83b8690bc590171f008a00234c6103e1340034622ed883b07705c1142dc980ab2917704c7cc078790450004a64511d286130001f011d01ab117503c07d9e2ee,
  0x1c637c74239052000a102700167cc217c0fe2714102100167e58011000d1689d6d73acbec69d6b3ecf1c033ab407e1030e31be3a03ea39020001a234568d5b4113385f8c94078109360080a01101543e2d489042058a08690ce179e534c008072139604d09bc17802000d11a2b46042c901384d9ec0a4348670bcd300e4272c09a13782f042001a2829648bf01a0580aabb9f349a3e445de4876a21380790353a60780fa6250c0ac148000ed15a6004c50d380e884206a001a2b462ec180171f26c4f244c9f90bef08f98340001c2202ab3f20d22d82e000d18290530a12319234c8ec07eb2c272c01541802b3691a9ec829000d15920048a4ff5dcc126eafbca0a6204e069c759ba309cd780290b0154da5049860ca3a1f217209c0054fa5c0b41605f8e0e16c49d411e0a400345b035fdfc26f5141602a9b45dd410903d90f11d0f93028f06fa3936e75409c0034568d5b576d54670f51f781e040f0802416,
  0x98001a3045b301303405b9b92624b53a5ce04c2acc3b28986299d61700dc4c41f4041d02280068aab62b9993787583c874a829f04584c000d1822daa0d016e6e498af525809855b28a10de074af01140034568c074ccc9bb546f0dcd5b07f4ec14d9f0d61a8ba8749bb504cb2ec310a503e8544b61142e9687881686facd59848422800688cbcb7d2d5e81697aaf75f31546facc208bed03845000d182105b9b926009aee9b42601a042000d14210fcb5208542aae1300c8eb042000d1650b7b50b67eb59bc55a08c2100068c0d43485b9b926009aee9b42601a035000d11a2b463326f2cf8350ce179e51647fa5c809cd470a170ffa0650e22c252f006a001a2b46adb38d57200b1ace0a683206115ceb4b313022d770ce9287357817593c2402e4a9b09258691370a8f0e5005db400d4005133ad6999e06d6754f81a00068ad1a89d6d6f64299c011b3e75ad3b8067925ac23c36741502e9f840d680b507d,
  0xbb8ea058612c29c51ee7da2b4508a514c29c3c86a47a29800219a883985680065ee00de4df20a2840006665e284470aaab9505e60323ac22c592ee15a06acc11c7055ea4f2f09281703292480a1f5694a07f42380056d0d61b40a32f37901483828ab6240c38df1d08ad15123974399f905a164001a2aee5041a8de02827e6e4fa86515a0004ace01540004701a3781aecfc943a95702208e0015b40c59767167dc00119c02545080068a2399786b700044de55c7988001902875c41c4c88b3725e02b0653ea238000e81be8a44c800a26045d71d6a78cf19d208b422f8538b74520440056d5dc751413386120c03530aab94f2583803e8270eb0566ff68447000a275b5bdb9d67167ceb3ae700cf29e33a41150ad08be14e2585ba290cc0014187025e268270000340d41a80068c1147e04e0d016e6e498af525809855b28a10de5780e8114003457725120daadb526f13d07409c001a2b460d2178b21b9,
  0xd185f32f5732ec9d515974b6e5c8ba1740007d8f3570778950be0015b62837c670348734ba6822f59933466ccdcf324b1803b4f08bd00074d1d91c17a001a30767262f22636894e1a42d8134b73985e00068d67ceb0690b60ca9d0bc000a617886a0506f05c0000302a85b8340da5a8f706216e001a2aee3a816184b0a3dc80c350a1588b0c6e0b7001342a11bc1002580d2853a80601626e164001a23460bae0e949710b82bc0059f72660c4e0954ea044800a6022002b68ff44ece0690a6000d180c3ca8b56504705b16429acb87615475a595a611c001a2b46ada298051d60ed572a0bcc84130c4590f0dabb8ea0580fa2da9086a5056940d5982384912da5c4bf2783293a260fd0639374aae30579081cc8585300068b56483ac458a3985b0000ed2c03b00068b44d9e0326755729e1a915429a5807614c0005353e0da29800345adadedceb2f61a2a8eb30f064c469e1a9a7c298368343dc5a8310b2,
  0x17804000346a26239978fc2b610808cd194f1305009b0d016c0987a9ae5aa732e90c47a18630b612690119d56793319d011000d15a3513adacbceb30d678c3c1933a6254f157587073091431f811a16c57811022001a35137f8a162d9d60d6cf28033a1394f85785b022108000d53acf901953c0725340d842020040004d194f370098d500144eb690a3acce186b3c7c8c3c1933a6254f1f515e0724446914da8a06871cdc2ba08414842084001a35137f87599e3e46740402dda76f004000345b09259c19f80a8bbcb686d8b604177498020001a35133747443cb3c064cea9d1f00b6340003460d0f20578181344bc4d000b2ee10578c00009d57607d77a74c824502428397523b0b4151c68bf000d166a32f03004ca62ad6f8a6c919241a4171090be000d18344037902bc0c0541f8bb057800adb4e5c1a5baf4f30f95620accf54da9667e04c718df0a88093087417b6942792417447271cae560b6dfd0bd,
  0x568ad47e8420000a46a9420427441d80068cc241832f6154f2631ef3dcbdc2e8645eb4a17a0290000c818a83a780ec0d14d042001a2d6d020cbd7a00a043506c6aae89a0c8eb08b1306101481b03a39ca2045020001a2b2f5dc0d64c1750d433839d3d3e47b5da8239c5360d1854052001a35130ec354eb33c0640c59d53c072bd4a6af703406c14aef0421a010800ada10ad53389981ad772859300a4148005f01ac21042000d1ab486d0b74f83580018a428095aa5dc0a64c042000d15a301055d506c6832060108359d61162380d81d3781d4088bd15e16de60c017d6617627517e2f0ca84f0e956c08000adacbd432f00b41714b17801038c6f8e89748f9be0760e89f1014500a8690600005d89d45e04fab61d0cb0df1d02fc5f80065e74c3ecb85e22f00008e306a143a88e000ff06006b001134eb0981166100883503607653045288108002855040d41a8000e61a9da9f28b4044000760200440d81d,
  0x6db02dec30a0ecc24211d18e026e2607e10e04cc74de0fe7c0f985f08400289832062cf2d34b2a74ce8f801d1405682102a084001a2d13ada19597b0d0ec1881933c61f4e99d31203a7e04d15eb4cfa88015d2b43841b3495d82904d8776e418800346adb60e02b380640c057bcc3e443c3686c16516cea2ee0301f43e0b80b02d808bb05d9024708e6094471f8af093c49032931a283b89d2dd42a9552b1001502b8660c949219400345036074de25b3500442b296164001a339d0c2181d79d673cff00c4af9c85300d0af000d11a2b46a26181549d667217e3809b89828043813030bb0eb98e2d406a7ac11741398311a40c40022d86c1642dc4d00068d5b6d50106ccdd5b683b3e4114f50680640c03580a13404000345a27134e8b3e130cf4ea33a94c6e43580065ebca5581308a001a2d6d08a1d81d829014268e8be454e0c8211b20720ec004a79a204e6f04500010a5a81b03a3402100050cbc2d1934,
  0x772fc1f78420d219c2f3fd794592958590b804e918106ccdd5b682406a0280c37a08c1327acd58226edc29960e8d8cf835a006000194cf2981181c95a08c0026909a0993d66aca69660d4000769a1344f71f0614c24dd1d1034091c4d0930606012000ada1884704cab53d66a81001406283b5a6c3044a64ce044ff20f1f330e1d0481bb020000de1950e6bb02541d768ae47d8f357677496022000d15a356d1ce08a69098378bb59c30766065943873020bb01a85e09553408000ada26997b0d01406187be46f426d8903299c239fe41e626fa9b615e7fe61c800d26ce1d1138a511c0004e35a11cbc02308e000d1597b30a8537539183b1406d7615b50a56846cca862200c3cc9120420804cb99ab29da0dc5736204e000ad2314c989b0003dc0e865a391922ba875135a44d0000640c543a89ad2194003450ed34268aa937806a6aaeca762701caf00c4001a2346ada0402c8610c0f3e9300a6f4189b3375,
  0xb055cc8cc330620480007600a0140034468ad180e01f65e98a0e14e8801442d8598ae6c6a7cf9026c24a0b0a5e93197aaf701a001a234568c50997805024180068680b73724c1624c404c230553a04743630905655e56b0a1a2350809ef28e0140056d9341c03744065f0e6d00e31be3951c06c000094d98385df3e44e885124c269ad326141ecff04600050806b2f08c74009cfea5d53d7a0230593643100d00050a4d06e3827402586c6121ed851fe518ae95bd150c40029bd310f212c00345ada108013c92829c0e8338660bd0184be10a274e4046001268384403a542821000a275b40932f61acf006b0f675261893642bc3453d812000d1ab684b51a0419c4ad6123446a30a3dc5d50ed718ed3127712f2801a06f2040f0b48090009e87427c12f020001a3513792cf012b3aaa1210099d2a9e0fa7f15c0b20e69e00d000d11a2b46792148289622d32302acfe9da74018805000d1ab6b2f01a01401812,
  0xa9007eb214629a04c188b90c41a24c05508c10c000769a207ce881305953c3100068ad18138d50861a02dcdc9305880985508ce24ea4339f1414e8d0d071190d9843000c26619b46146cc1bbab5de274428923fc12e9907b08c001a29421aa0480fd640269bc164b39850ce9e038086001a255098410c1814603e001a281265e50809aec2ec9bd7a0230503829e0925060e0e8cd90593f831012000d16b69410849c19c2f40160a0129423627417ab095eec2a63012000d15a332f009229c380d00a07c29051025494b116c1301402a81355e9bc14005000d15a301f0d016e6e4982c404c2abdaa107e8f94c30db0c00f80068ad180f8134de08c140462b8239314fe0553e29e1f20c207c00346ada16687c34670bd0470009341c2204307ac73ce90920593f86ba8c0621180048a5e4504213bb85ca2c142f45ef4ed7a81f000d15a30520a6146455252c4988b61039181402a813ae31d9b24fea9e61011828,
  0xfa1b4000280470d24d06e6e6736988740d8001a283e058cbd981761c15917a08f03411022000ada1d85532f61a04ab202c96675187c84622048000120340480034565e0240248a28343e2d48970e9880f81c0a61564c3a42b20aa900627b5420f94d69350c03100068c2a83b3c965f40e3b3897cc1819986c6652b67743910a1880034568d53cbb4fe9d208c304f428010ec1046a6e1b8298003e42744948208c00096d090bea782180068cd282905363640e460508ecc75b214003e155d21352b21e01528a03e001a2345ada5bcba26f9fc5002fce99a15d5d5ad90623d47c8fa3ca07c0034568cdb402bcf7e0ee42181f0d016dcccdc9305882a0137b521c2350500a001a281f65f6a409d4f2ecbd03101a9c75925514d0580c65981f0001127c50508b308140620014181603e0893667f1508db268380315190f82200068b5b6a84d203e49d9c01a050bd0211b15eb0b97b81f000d11a30761aa10c0d4e3,
  0x68ad81b681279ef29dccc8026092424d23a8cce7ab32362130f71e80700e44588a5100480032f008e1e45021908110091d43a53d27c091119084e504c0700e544012000d11a2b33664048ba54f059085310910b8aa80900068d5b42f32f0273d5869af0980c187d6a6240481589210a570c3c38848ab101c3939643189a0f628c58090000ed3fd84b0a4067b838044000d11a2b460a2589311030a1231b2476ae2502680210275d4ba54faec18c162a6042001a305e2c8048db063538bc03082aa773a411d824fa245552050ea0840034568c1a42f1640580c1449b90620480034568ccbc02afc64a038313cf7e0ee6c70120d016dccc982c49882a02190f26836aaf9ac01400076154508224b53a341010aef8c80e0d98210000ad84cd6368c28d983706d36c4e885a087f84687ba661100034565e9be970125e81103686e868276424e2ac52d99e012000750479ed39ac9d9406e000d124d0706e61b8ea186,
  0x260d41080068c179c38120886bea784c02619415800772cbc0238791408410800688d15a356d01acbd8680a28322409c5aa1e9880e02b0aa160b4aee4d4148393e671cf64f91ef0ed441853093a30cd878916227ac0680068d5b597d4f9fd4b9868120c0011dcc706eb438f91d40be1d9ca1f03a26e84030f6245787f900450b187082b001228ad823024001a234568d5b406b2f61a1a02dca4931370b1262522bb809855038200393e61309a8b85370820dc2928a3e40aca10873a343187c64622c48d995e0c0d9568ace2340340001201acbc023cf7e12c5dcb750773a02286b0640340034568ce1e4500d2b608ea78132d8eec28c579e003400346612cbe7f0510b2c28090047e0665bacb49dd42809812000d1597b8701a56c1f26f0274bc2150a4e0bd25f012000d11a2b46adacbc0a81400a1a43385e2c8048073ca2e953c020090c6e1e4550f8b522411a62058098db1b70a00c647d6081620402800,
  0x3e001a2b46adacbc0fb0d0145da44d0f282f20302629fc0701082b008dd63802496af62870aa7281d82f9ba3a2c3d8915e1fe40069899453511158b503e001c384d9e80b8f91f125a17c15800688d1ab6b4a0a4c6ddc85065e5d0022eea9817dc3d129d2f9a1657525ac756cbab1ea3e47d1293ca0840034503ecbc10bf079f639ba824a5cbd01588f129380f906c3db3612e85403e002b6cd9670c34ea09890874588b0f0560004e89239a0f8371d41540900034565e0240245aa1ee1e452620a60701080068ad1828bb965e0262d1272c49880238791407c0f80068d5b597b666da034348670bc591b00210152241202b008061e500d0015b597c8a024c36a784c026095879512b53c58902a0e427989af03dc18c15800688d15a334a0a2c6ddc85081ccbeb3262008bb8b756c859228174ea024f998e8130984b412be42b4aad218391222317818710101c9f13247e0900002165f2101580479ef29ba824,
  0x2440d40021f4423600c00068ad1ab6b2f6c0d99868357734b1e1b756f54ac2c85c4d20ec4f3a070a7c4be39a03052c0953d04ac3ca8b122bc3fc802280240001b88f122a0a7b036030664ae9d40600ec0053432c204420873dc7518530906e001a2d6d65e010a5cf62b6048dc1af4dec341292961f3c4ad1519342781503570ac48af3131fe404689003e086c4056b1d48a01a8000a0d298d90381cbbd55b1d5600b81a8910c6facdb08106e0d40003106a201f59871080dc0056d05d03e038dd1f03d12583500087d10915062002b68e11c48901700058c8848482b000c596c3176300840032c65ab5d9701f000d15a356d01acbd86afc64a0380f8680d216cb12620b01540e2ee7cc1c84e8217731d0f90aa0ec7bd993333a2c3d889eb604480da46406403400345648024020025db22983b3023a014acaee05540d451fa1000840034468ad1997d4f03e19c2f3bc2e80100486370f43de426204c0b0949b7,
  0x506d4092ba5c24ec090002564f0ef2b826c3c56f1db1860480034468ad1997a900fa1f2aba06558654098838396314d24350c17806969076d946a100428b490a8a21582ac60bd56b6d3d6d0cd5c046cda81226c03400346ada10597b0d1ec3bc1db16628c49878265381841683e0760021f2ba56f190639b53c6cc99bb3466c10400346ada3d89e05d65e3bc1d8d684437891207498cc99bb3466c0f80034541e42c6f21542c835258b42669201d80068c17430c358c80a0131b586ccc8920e9668cd99b812a2c4ecef2e12560b40056d5747987b01200141cc90230502c46b80d000d11a2b46adacbd7680501a05805c8928215c348670bc04807173a9f43e2d0049d2d3026c8a9ec5681682c05408e894f19e80ecf88260c64a4db8050001400b90365e012401b69d218d5803bb04202b59f9a602441f44a1b443891112440d205d83b000b1dac2241520f80056d06b5546e8e21c8d610f12207600113224,
  0x390749550820c110c168000e73bd1e028000d164d0713901bcc100d50abb80e0560b0049bc1948381d20bd5753404c0680001203a6052e69a04800346ada0540a00d0c019c2a01281a74841558a8204e55028aae1d06587d32aa3c45a417acade321378ccae80e00d000d11a2b460d016c2c169404abd480cb1121ed77bc48643949181c486308d84fa050001a280e012a4a87d072ed169483569301ed2191d19698e4b838078f64640120000ce4c1756f003407009aaf41c3a421a366e29003901a001a234568d034e900d0b2170094aa2e8a642f0740fb5054d195116905543d608e0340034568ccbc098043135603e07d0bd180caaf040d501d9b60838224150e91bc42d4e54b0241041692b2783bc971224a093053b535c64d8daa0d236048001025e6049b29220764ac9e02887a6d50e0a720c46d71b6a3bab88650120010f95d1246b60ec0012b2784ba1ea5414e41878ae33b84d81400068c35e32124,
  0xa5a1440007d0fc7502800068ad194d4ec2cf034210470b2d5e7e81c084001a2bbf7ee80046847000d11a2b463901127640d3a42099aa9a66804cb3b320842403e8b0aa81502e1b52e91902e9cf36e1002200068d5b433c60670c360e02c3a42099ab346646d587b122bcc4db29022007c16707d3128bc718440012027640d07731c210740f31ec20841000608bd87e084001a3074196151a91b60bacc8f933413ecd4ca9d411a07100b57082001a332faae04eac5272821da778595e87c262d6212acf0e803b000d11a2b460d01a42d8580ab3b0b529081a04e550331001fc1f18f0760a2779823e4218198000ec25cf903e0000f0e80824787c81d886076001a2d13adb1919e039670c34d9b3a61ed5d8915e204402aea181c60f00034568d5b42db2f2c52a8c14433e40b430357112310db01c054645d233278b39d9a24766a3e4784b356411c1d80005a0a277b7730510cf935710c0a8e2033000d1834055,
  0x4a001a30690aa16280d07910096811b40800580000105e004003469e8004340690b0156764f86da5967c81c0801d8da1d08c800400346046005b68070ce17a300576c13420e3853a47503988c842728a602a0020027c4f49f24bc03b850eb588e833c00e001a2346adacbd83b3002c056760018813843385e0aed81743851027481b873002002b68393074c67c36d28021c19814a38f3411ceb82e08c0034468d5b40acec2a91842f460046ba019881072002b682f376e25e6815028610198006895b41783d7105500a82f000d18340693e40700034468ad180682c01203a87c5a8fea400e0690501602acec19741c8e95782854c1c80d000d14092999201e03a07e07a7340e00003804809000ada0cc2085605931dc2d428fe02805898058001a356d0893bc210670bd181b041c0581480b00b02a624c92850f40b00034468b5b59785161a14103313624c3c132673e73cc1508b394148003455206242e013,
  0xaa161cca9023a8095787d0f651844888054f10021b0356490918e31ec3bde2cfa49ab90518cf5ba0100034579eee5cc299ac32f44807d39a5ec2006a506bb23d88a008904140006880a1c402c9341c5fe1d2aa460841558026034ab00d0000b016da902660aac3780f21581d82c000d16c72993041d03c8473dabb02a02d000d182d85890ecbd9802c9cc1da77813954f8c1e1d0058001a332f64a03a8351f95060806816aae16c2c02890e0b43b0aa7cc74121c643660a0000780e81e4e69ed650c9c0b00068d5b64d071aa4bb0ea3381040102a0efab15047b00d0d016c2c55455e32d0111d0f709044a437886c0d592424638de2cfa49ab90518cf5ba03400345104f3c014fd5335043c0500e832cc4241114034002ba56f4540200065e01006c40002bf19280901d1680b03d666c2647b326167bd86001000d1ab6cf4a1609676016a234b8090140c017e420430dc7c9c7816000d182f063ac0214409ef,
  0x5a05840d37008001b694005a0640034568d5b697299aa7584054c797e1d2109cda8e1002ea5e02a0000980eb520b1b6cb505a50007000688d15a349a880ff2a99d40d5548415580265594c890842736a38400ba9780a00081b41807004000d12b68017dee7d97b506ec0540a3cf0091000cb2501d63a8315696a090a002802c0369b881002000ea3850eb588e8b3c05a001a30680380b5778761540e0e8828000d1a06b6d7133e0a000d0d121e592ef1aa04df402d054064005a93a8e143ad623a2cf00680068a010068287100b00cd8e9540a816a9998f2fc281d42f6240581cd0a81026c26d0080002c4871541d8d99d18c80b40056da4f37093d580ed4259c5a93e0bd2b1175679314e8895058001a232f64a03ac7506a3e0a2ab8550b121c8e876154518e882a8c86cc1400098e0582817b050001a249a7f80100980eab0e227f8951045f8e406a008001a234568d5b597d06a3e7505555897a0a03405b,
  0x29c5c819064a7a13cdf3850e9340cb003000d1ab6d857960083380a01134e24b8239cc841b320a70c7c02000688d1ab6d1a0600c80180ba1f4bde58060ce178f9d9e6cc5c9760641226e1f584f1026edc287732c00c0034468c00de5d0fa5e0183385e6db679b31725d8190489b809e6edc287732c00c00345adabcd7a00a9a654027d934de01a6eb6d37400c00513ada0099c30d60ecc000b19672c398433133a0080034568d5b401c9b00a081ea01e00258a4485b0b20280580401c0240640d02801ea981502c0eeab975026de14d00100131c3c8423a40580034602ccbd9848985ccd6ac2f45eecd0099675eacc83e9b002a1702e96802a0004b3780765d40b0009e8db41180700e001a2b4693510038d533907484106fab080009caaaae1f43a0153286542e88b2d00502e05a8c86c23302a02800028cf702a00157bd6482050003460bd2029185c01c001a200473ecbdbb5a9028038ab0159e8064a0325,
  0x1a22647f20180034568cdd4a08690ce179febcab0ad8c2c8064d2f741b29f2b606a379bd9ba0140034468ad1ab681b03a5453105b0b200c250045e07cc05d4ea1f4bc1b0060ce17acf366
]

private def stream5 : List Nat :=
  List.flatten [stream5_0, stream5_1]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (372, 0x3002, 0x88000000000),
  (965, 0x43401100001442, 0x0),
  (968, 0x2402, 0x8300000000000000),
  (519, 0x40010000409100000000, 0x900000),
  (355, 0x800002002, 0x808000000000),
  (1056, 0x8820000008000000, 0x40020000),
  (322, 0x100000041800442, 0x8002000000000000),
  (112, 0x200000000000602, 0x101000000000000),
  (473, 0x10000c01100000000, 0x40000000000000000000000000000c000),
  (578, 0x2400000000002400, 0x140000),
  (358, 0xc201c00100000200, 0x2018000),
  (214, 0x9900000099001000, 0x80000000100),
  (197, 0x800110012420, 0x3020000),
  (196, 0x800000000000c20, 0x1010000000000000),
  (295, 0x4201c00141000642, 0x802000002018000),
  (302, 0x3001800100002420, 0x300000000000000),
  (296, 0x810, 0x10800000),
  (318, 0x42800000, 0x80200000000),
  (320, 0x800000008214, 0x0),
  (293, 0xb80008008c00c50, 0x200000000),
  (376, 0x9900000118410c52, 0x1000200000100),
  (146, 0xa0040110c201104, 0x1000000000000000),
  (205, 0x80080110c200000, 0x102000000000000),
  (408, 0x401100001104, 0x400000000000400),
  (427, 0x10000408100000000, 0x8000000000000000c000),
  (178, 0x4400c62, 0x40004000),
  (72, 0x1042, 0x40200000),
  (62, 0x601400146800000, 0x10000),
  (151, 0x3002, 0x880000000000000),
  (57, 0x100010000, 0x10000000001000000000000000000000000000000000),
  (251, 0x801006002402, 0x1010000),
  (37, 0x410001800000, 0xa00000040000),
  (71, 0x14081000000000000, 0x8000000000000000c000),
  (273, 0x80011021000000000000, 0x500000000000000),
  (312, 0x10c20409100000000, 0x10000000000000000000),
  (319, 0x2002000000003002, 0x200000000000000),
  (349, 0x10001008100000000, 0x1000000000000000000000000000000000000),
  (352, 0x1408100000442, 0x8002000000000000),
  (22, 0x0, 0x302010000),
  (175, 0x8201c02100000200, 0x2000002018000),
  (253, 0x200000041802642, 0x8000000000000000),
  (184, 0x40000000cc26000, 0x8200000000000000),
  (287, 0x4000000000000000000000000100000000, 0x1000000000000000000000000000210000),
  (326, 0x9080100000000000000, 0x1200000000000000),
  (14, 0x10000, 0x10000000001000000000000000000000000000000000),
  (76, 0x8000c10, 0x1200000000010000),
  (38, 0x3002, 0x8300000000000000),
  (51, 0x680800506000000, 0x800000000098200),
  (75, 0x42802002, 0x800000000000),
  (77, 0x1000800111003520, 0x200000000000000),
  (101, 0x600d01106000810, 0x1000000000091600),
  (169, 0x6000, 0x8040000000000000),
  (160, 0x68200c106000000, 0x20000000000810640),
  (172, 0x80040000900400000000, 0x1200),
  (117, 0x2002, 0x8080000000000000),
  (181, 0x1202100202000000, 0x80000000000080001200),
  (165, 0x40206000000000000, 0x10000000000030200),
  (183, 0x4600410006004100, 0x1000080000000),
  (185, 0x40407700100117c20000, 0x418200001240),
  (16, 0x9c00800100000830, 0x102000000000000),
  (187, 0xb700c00117446000, 0x4010480001240),
  (40, 0x10c1801102000800, 0x20000000000000000000000000000490040),
  (68, 0x9001801182000000, 0x10040),
  (100, 0x8000408008009800, 0x880000),
  (154, 0x8000408000008c30, 0x1000000000000000),
  (33, 0x1000b600210016422520, 0x800220001240),
  (15, 0xc1800109c02420, 0x200000000000000),
  (74, 0x2008000000006002, 0x8000000000000000),
  (141, 0x8001800182004200, 0x400010000),
  (69, 0x8001900188000000, 0x10000000000000000000000000000200000000010000),
  (30, 0x100010021000000000000, 0x80000000000000000000000000000000000000000000),
  (32, 0x100010081000000000000, 0x2000000000000000000000000000000000000),
  (42, 0x8100c5008400000000, 0x440000),
  (45, 0x13001000000000000, 0x800000000000003000),
  (48, 0x8100e1000000000000, 0x600000),
  (54, 0x82100810c008820, 0x20000000000000000000200000000010000),
  (23, 0x8100e1000000000000, 0x60),
  (52, 0x20017001000000000000, 0x50000000),
  (61, 0x1900100002002, 0x880000000000000),
  (70, 0x8000801100002420, 0x102000000000000),
  (79, 0x80000000c400000, 0x4004000000000000),
  (17, 0x400001000200, 0x4010160),
  (27, 0x9001000100000000, 0x400000000000),
  (46, 0x8000020, 0x2400000),
  (36, 0x1100100080000, 0x200a00000000000),
  (12, 0x40c0110c401104, 0x2000000010000),
  (44, 0x44040010c400000, 0x2000000010000),
  (0, 0x6, 0x200000000020000000000000000000000000000010040),
  (1, 0x6, 0x0),
  (3, 0x2001401126020944, 0x100000000000000000000000200200401010000),
  (2, 0x2001000106008b44, 0x100000000000000000000000200000008010002),
  (4, 0x200000010e008b54, 0x200000001000002),
  (5, 0x18000c0134, 0x0)
]

private def stream6_0 : List Nat := [
  0xd1cdb1b80d0df8f82090b7774003476c8d64f73200b66e0d0842bb8001a3b48ab7370b75d7bb0f50db57b97e19833aa3408a8aed988097271c98858844a60e859269754ecab20643b87b9e1bb0001a3d5b6a0e519e30a4126f58730cbb6001a3b4832c586213950a03902cb86884002ec1b036cd72ec00068f7659054e63e12d8ed26332161e719bbb0182ec0008aed91acdd7bb2c80f831f0b0c76935d7000d1ddf9b897612c211ef35c182eb80068cd20328630b4e45ead6a2d00182add5baf15dab3596fb764305da71ed5e039b1812d5c00347976248da1b79de10cd75da0001d43a070311764005d7bb3762aa33f680d04e99bd83575c003666e1760c41f00e1760001b036ce503d1f0bb2002adbd436d5ec3386697f761c5185ae82167784bbaf5614828008ee4e835025643d07b9e1bae001a8394ada6f4195d8000f20745d607211e0ba62a4ee25560f65664c0941dbbae001c9c34548d75e3dd6,
  0xba47c0b1000af73deecd315c62243b97c2f6216eb80068e162b52932de19c28436332bf57dcf7000d1eb49962c2141ab80068ed2122b5732c58694add72ac74280470b2c7cb14f7bb975cb71620010760e38406805caa4f700156d905d1aa6f50038104fb7640bdb483a001a40557395dd71b57000f7eedb94bb26c12280069015e68d260213792180069156c063573ba15e68d26021378ee8005cd0759781000ce86c1c5ba2c5bab7cdc2c616076b646ef3dcee800ab6cb8b757b614a314ab676fc214e9b0c084c38cdd336e0c758fb200cc6243c8ed5583c47ba453ba49c7680069156c9492b3b03b876a431da002ec399bbae12ecc1dbb67c19039c63f4998ec1d000d1eecbd40cc19d5157bbb662025aa39386142388572710a0ec1d0006d8d8384936e10004576c8d65bb9ef90ae72b75262c2de4285dd000d1da45d87421542e85c02f49a94add822c7423b9463f7715104bbbb06c29366b7710a4e5d8,
  0xab698abd1f04e002c064bd290d84da44306051d310008b65b8305daad0e3d37a7000156dce00b0192f4a436136910c181474c4001a33480ca18c2d3917aa5a2b52df00c154b11db8aed9046b7d6ac182ed35a2f7044ee8002c46d8d841a3b60003986f2f6621bf962000d1da41dd2c41943185a722f56b551800c15498457a76df5ab047072182ecdda28e6a13803c83512c980002606d8d841a260001a3347ab7764b45744073bc25c967445281a00b02f49eeaa454c414a5bae34027c25d5bb0d619a0bb895583d95993025076c9800068c11d302e306421c3b9bd92c001a455b486b998516265e040033a197b372b7b57a775ed72d32989258438773a65f586558084c3a29d570b2a4e9e8582c4002adae36781624b2930cf258004576c974971d3b000d1da455bba265a8a5295ba58dabb1d0b20340331fa7716d900320181a5b21a1a3526830a936ae002ad962678be805ba197ad5ebbd6fbaf7662bb64,
  0x2744f07ea5219a0009e92048cb596c0c319a3392b8cd000480912542400009e13d27a0016bad42409440013a27a9449e8002f65f442c17000d1aad94c8920d033bd14fc03023a60298000db4576ad0fcdbbb40541f4da38f00156c058177a254c1a1dd000d1da401c0344c0eed0c486988cb5295ba96c280300b85860d01000cd5ca41b40961e572130000d202aa625ccd69c781000d2f6ac148af674c25b6799e5f438ae40cc6243ca62000d1eadc1771f764edb3cad07c1512dfaf619e7784b6ceb9549957938348721141cab1dd22ac1d63d87ba4a71e001a334769156d71b3cba4164303a487259d5611f0a03ac7b20b332aa88a0c94944500039d58e47ae90007a89c0f856800156d22dd90174c6ac0870ee6f60b800ab6e719e2fa0173de5ed7b71e000db1b0834d68004576c8988084bd2910feac04b8874b0e4d54682d013100068f56d3133c4e0c82179f063ebf5ce31d5f46657da6200176538000,
  0x7a0bbc494110f87d8c4b9a1d83e09a93d27c3f1282db2723e0002d55b44e49e8006b2f7db2229244002bd19b5d2bb0902ee5da48000347ab7744f92ef678005ca4d57747dc720e66fc8f09000068e06693996aee0d0aa953a1c0c818483947120cd11d240240459cb23a001a33484e056921d602b074e4d5326c421c3888673b60a4991a21e47e7093526430cb037625644d271200009c012ae69475eab03ab6cf4c29939d0ef60971bc46d633c763cb23a000ed9b16b23b8000ce03205ecb8cd1f211c771b677f15c668009a458aba353af63b87700069156cb157304b4c60bc960eedfc063c878ee4dc55d525221419290268d748e9d95643b87b9e11dc000a51558a03e4001532b00d01e52a19c000eecbd71e58aecb53ae95ee1694c19a3340034669156d731625114c60b8776fee21c527e23e3508588506411d481d36d6b8c9a129a103e47635123a2cd5924d1e83dd678d215439506a1824c33456251,
  0xfa25c7c2df7994a5ec5647f028c0013927a710180f8000d1da455b77d744b0d4e2c671a62b3c0bc1440b834856560d22a305425d6f85c858dd5bf3b7b602886a0a347628c00348ab63e17311d0b85c28992c27cf30ab2df4b6548154b8ac4efeb1ae9298bb0708e66b35e9e006121483c7300092f4b6088791cc7d9bf0e600084d0810a76ed245194c00156c708e61c88f073000272064db9b67be4f8000fc2724f412bd70640c251950948668963df11672c9600068ed22ec8547ad268181d32587f64c0716fd25dcd39d70c47e8213525643c89a4e258000a91550684f4003476909c2bd19b7b1649ebc9a06074cfe950930dfa4bb6b73ae188f9352564b08791349c4b0000470725489c80090ade08e800798b7d728731f80017316b23af3287956a534adec2e5aeadd67782976f6c1dc0a4146288679200c287e9b20f1c82d0910f80e49c039a3b1f0001a3b48ab6170db1f22b8cf1eb2e9728f9976497,
  0x2c75a4fe8590c01e6a4370a9c8243fccf0cd2749e0000e75edd59893142649d00039274e1f8fd000d22ad871028a56920590c04d22da3b1a829c5321863ac7d90b2249644c561de3b23d12893a2783f5290a700156d07b3c158d3d1d800b67006c3a2e1a884c003d4b077465d9e779a229eb8303de561cc817420001e61564b63f2b0a645beb965c02a02e2613e1b72e0c798ea0d00022def9cb3ba000ae3e5af65c0003df6c853030860af45700055b6e16019e30a36ec32b1b10b48530003481cc1742e4829ba05c3d1532b00f09013d5caa844b8f80012ee0d2871cc001a455b0c81442f2e69a202c730172a65601e1201474a49e9524d29f07c5640b83f16fd6277f632b1ae9258531763596fa385e006121483c5180068efd0f907c258001eb830240001a3ae62d708d3e52ba52f609eb75ac8eded80a219eee09006144083c720b42451115a2b56fc3e0004dd7a9344b08767281e82f0a36b2df4f64e4,
  0x19a559b2adf7992e0b1155a540d51d80b02f3a9bfa3c7a4261232a26a827574aeb3ef4b83008430eeec6a0cf1a68446680068ed22adb646fad65732e76141643037c35d6481bb0c370c4174da45d6348808cfa6a861170a548c002adbd411025d9e30a3cc5eeec88da5c14ec9b0cad8c411e00068f56cb12e697a55932948614f481506071e26171aa635cba5862eb5d8c40fa080432eec6a0cf1a68451d80068ed90468295cc7d14bda477a1f4691001ff0210c9112208c10c80068eb81accb56faf7ee98603e17651db5397b0fdda1697acf30239b72d2001a3347ab61f440ae61f2554b4b8f5d33025caeb5d94a8d743e100ef577d8c810ee1d9abd2004047122e42e8c055969000d19a3d5b01605d7353eba8df5853fd2b054ca73cc6f92e01a94935c0a5861b8621690800ff45c8ec003480ca15e68d140204c051961146001a3348a004f02c16a5c616443c5352a74e2859567f55d9f13c000d1da432e,
  0x2e9f0ae1b6a9cc783e09213ac76968583ba1829620d427540720d245f61c530f800156c698d45cc84467a0d001402e89f7a5cd40449d34decfd9f1dd426400ee8008035f55e3ca3ba001a3b48ab6f7db20992b8b9a87b0a0b0ed8acb770b2180d7037618efd8831eb48c746910119f4d50c11114b4e1170e82b8001a396141a68c285642b857000073af61d53c3df7c65a40055b732565722667b0c283a8922d2f7db237d0b0184b09a4b00142b215c6189f18857f622564005002d2f60db31e63b4b8ee9890f8f968f9be0b0202b226b3a6cfd9f57eb66400b48001302100d019ba2ed0acbd88c87dc00880348186c05636d55f4ee80013b43d3e5ad2d2001eb3cc08ef5c1912019d5be5195002e9c01a3995c8776d6d6093474dcea91938d4038d817a0391e4b9a27c001a40550ba1707c20d27a4f89c920bb2560a8017068de548bef0dee50e58f8000d19a3b48ab618c2d3917aab9ab516800c154b4930,
  0x7acf302380ca7639c0034769156c53ae0a289a2ca3df6c974c2abd679811c0653b156001a3b48ab6b989830a1f0e865e8a71f255572a693520a41a0352d359a87a6a0b2180d730c6202acdb54e63c2498e9f51ce224c518913a29c0034668eb98560583e4f96b1c08313692c3884773118402fd6d4bed05afa220444b2a361ce39c00346ab6b8c063bb2ca8345600068ef7db235903cb993c9b7b48c458f2e9200348679ed63abb10aa190b02ac003d679811c6756f14ef7db243f88e72c5380068ed22addd95cd5ed01aa227d05e4e4ef7ae540b73941a55c0190347c6a54e9d96926164303991d941884a0d5c70e4f80e578e82c8915915644c560aa704ac90c0f472a91c9492614e770970a7000d35661590001617351672a835abd697a123105909224851660aa212001a3d5b4e0be57d00c54575e4e161ad2348281995f6bf57f2ff898c01e313e00156c05ae61f05b90813e2a44f572956a1e5a65c159,
  0xba10684b13a0026c4be4410974aa0386056a44c744211ce0008289a120ded9a0df6b08e49d00052e6e2c984b260001b0cdb252002245d93e07984808739c39c003473b6d696fae0bb204901c96156001730a319a2ac73b2f02001898390b064a5e60477ad5bc9d491a645409f48739619c1a29327828c000840e0215972915c862a4accf8b619d7d49d2a0002adb2e964542e72fa0184f09e000ab621c4487765cc28e997c618c3aab989b2aa4e458340825417d00c2784f8003474d2b94d493a252f7db243f6dd43c9f1634d4160188356ee3f4e5093252001a334769156c2c8608b60757331b1cebe8062fb2d4bf42c49fb0068c690cf06ef9cdbb1d63c4f80034669156cdb33c63c0658e8f8a5c4a42cc5b5f40317ddae2d4bf42c2fe9ab118948002c69a82c03506c7dc7e886252002aa0600c2cfcfb9d310c4240055b12a2444c33c61474d3c18a61955d870f8000d1da455b5c1451345947bed92e9855,
  0x97a14d6f8122f69f805888aae548f323c0522325c4db19a001a3b1e0333015131d5bf4a9381f511022484ae3a580dc6f8006c8d64578df1342404b27e5bf2ec1a1d1a552e0578003e07b9380601bc6e16f88db8ced03e4eb1dc0a86f80068ed22ad83427b4a8d480b97018c2d4bd8963780055b63c06574cb9980cd0aab1da1eb7e5dd2a5d8258b108d5de7c0f71f47702483008057a6b5debb330e404710de42e8e1178af15e002ad81a0382aca3949886048a500b02f7546fcb56b2d849e096274b7e500349942ac003473dc7c1718604e010cda9ae0832e09e00068f460edb5aa8cb7eec83454480ccccb80a523a99cb7b76f644387684d6f06f800156d65b20df6f52f4300e74e112c2083008069855800ab7465c75d136ecf00300208112c980003dad58f30871ce002ad80bbaa0c0190df08eb7c4b16211ad5a2589c8345ec6f8001cf764b11f04004e95b0e81bed386f80003c0719a30401203873930,
  0xc14b0f5b0c622c406f000ab66d8da33c6c8d6673b3866e33400347ab60680e5d128e524d1b3c79cc6e280344c45298200b2dc160579b66c8d65b093c368d42dc0af001766bd8736c89bcf31f00ee2bc00348ab61542e3904b802c0e15227a55414adf12e26039d8c36e05c11266156001a3b480c6169c8bd501d4602a8581562bc710cd6c8d64098de08e3baec9626ac798738770a45f0cc81706854c0980068f56c94c4801804a5ea6302e0d0a98ee0013bc1843e1c40016f89611a588f81301381e8bd8de000d1c0c82404ef596f9aeb26024098962c4180fb813000d19a3ae002437c66dd92c480d6f8474c0b8c1908753e74c3005297b49ccd817068ec46680068f56ea59b60a72f65d80b02f6eca9c1619a11d71d3d6a00c94f8cd000d716fd0f2f62201853136a2306680068e556280af5c00486f8cd2c4b7c1a1990a6c762531f6402bc0034668f56d7331b5ce6daa59552d0d686f2e019af520d441,
  0x5f402c065721241f04e9ce2f82004ad2385c212970e700156dea4bb6795c26a0af000d22ad8550ba171d085b7aa9996f80b02f30455a7c12edb4c28ab000dfdf29f31322ac003479ac9a17280d1572ecd48af2aa9a6280341ce37a87b1e044c747cae4b5c4a47752e14e9ac9802906e1de3d0a7000d1ead8610b17459e1ae4b91126ad63636b9d3c4f388d61c53884670bf5c1b35768cdd7d880b5edd57d21673229c000eeb369ac1b8ee000d19a43596c83b8b54f60b24a4003471f34b9510922743b8948f900156c982e6614224438774f074d3789d6185f0e830e426ce1bab37274001a39095c66b81b93000136430dd141aaeaa80dd252001a435903cb998dae76c8d84518ab1dc3e59c5b866e2004a9eca8e1647c800ab73c6e8cf26e8cf1d500100405d71bbc7433447c8291f2001a3d5b0c21619e30a35c9718656362169077000af61d439a78134f8c73800ab66d99e30a6c2d91ac9b49dece19b9ec,
  0x66e4699cbcf674abd5633b1963ad2413e000d19a3b48ab61643053367821e49ae3268160b0395a0a6664a20b224564898e44fe4f80055b97af525dc1a1cc79c0597b1145b8f78587321800b9302a69c04641636a4f0001ed3e021c9800069156c2a85d0b8e868a00b0243b9ea11d9ba05c3b07a2a64c09d41ca960d16fa6412e149d3185aae3b8003596c2e99fd09760eb7d830343644e80032063ec74983593df2e841c740b6dfc980002533141a0474e866db805b26000252adf252001a3b480aa2bd380eea9c3e6bd9fd9dee9ae7b7e9da7b42d8ee00019a4927052205c7c8006b2d85b25cf3d8ce19b8ee00143d6f83206019839ca33ded85bf1d31ce001a41b61bd461acb616c8164da1ec670cdc5780068eba40d01904e09175aeca1e6b855830a542bc73dd95db539b20ab00156c73b3cae1351b252e1dd5397096e0f802e0b8e700039c770610c0d66771f71ce001c2d2e10e42477000ab6b84b733c,
  0x6c8be80585504f2f457b2063ec7693afb5fb0da1a875026001a31b48916b84587d120110f39ea304c0c3cb022fa724430af000d22ad8ab1bc1542e85c1dce86af81c01611d6ed2663ac7c710af4e106d900526c819db341da66614438ab0002bc578007a81da4132002e5509d0348383880055b1bd2f5ea4bb834399b780b3ce5b8450583dee64300172609c09f0e22783780055b039745379b167800a6e4167624f8003471bccd2a99b6af69c0a4a04a9c1983393e93812d4998803834842c420b0450439d3412cfeaa0de000b8c23adf4f245072114000524a48002925240055b6b2d85b233c1bd7659042f3ccc7d7eb1da4ebed7d16e294070715cf1bc001e75260640c02c1ce3e021ca5000ab6378da33c2dc0c17d4b01bc002ad80c0256500900068f766bdb3454554e4e0d256cadc8f949000d1eecb640cc19e490e2af6cd19a988ba274551553a64b853c085938048238d227c375e1a95958a447239d,
  0x69156c53a43bb207073bd488937c330e25c349262278156744cd0470b81fa270e62c0a18c2d513a61e04311a21eb8e49bad70c18683d0425647c70d3659a93a568a5192b4c5580069039eec91d9ba05c3b15398a6681582a60c718cdb08068c265305c25239c000e21ce2acb70e7000d202e0e708e398191d36fc1c9d30e7001436700e6000d2172a6927a1cc55adf0b8388003649a6d646f00003406574d0f5d8379ea3648893553c0171c40c0578af000d1c61ae53469a4a92bb1316b814ae33ec185bf5af53e388002ef668ee2a83599a6378000dd66935c618006c91126ab853a205dbf5aeb64e745780014e90e9381c05338055ae57b04f4398723366693c06160c19d841eb6122ac003480600caec95a946584cd36106aec4e98176a01c9bf07175ce76cb49321e47d3c5079c24c861b86a2644e81a4e1560000d0195d2bb176cc10ce9e05380068ed22ad813668048538ab602034032e0b294529fcc4,
  0xcc19c39342624b9455d6b93810469190686c518ca113ac47c5691541c91c970ab000634ea92e15a001a455b0af3460f2432c202c2f1856a06401582a156119e0adf0b82ac0048f75a05c5580068cd1da40650c6169c8ae67ab5acb420d0aa16277990146cd95dd2ea96cd45591908a6614b90e11221d0ba185842b4518005be5584484852e2ac003476917665d0660ce16904a03400b7c4308771028c230387446641e8a3000d1eec8be5cd13570039068dad7198d74540a843c714664d4804b1f228c003486a24d173244178f145d0a31560b8518006915c5d003d08ae88c72e323e2be81508268d75220bc17428c5582e17c002adab01e8788f212e15e002ad85f5ccb8e783a55643d05f1df3b24b8751d7156001a455b9d9764333b05ccf4d7187f2683b1591d71e84b8ea8a3000cb980b2fb3a04c0034769156dde3be5cc28d82335026190328579a204a8a00b02030cb08de9bc178558af52c04800346,
  0x690190329a4058001a455b0241b435bda0d0cf002524a994be670938886c4df40a536e341e85931e7e428017000d19a4500ab77459e30a636b9c0080200ee380931667b5557430b026c358e2ea630d01882ecaecf51b20a3156e80160640af344ca1978885868a00b0bc66ae603f0613bd8299b60811a88017316618460ad108614bf07e024000e92df6a0df9fc0ad00156c232e605c19aecaeea48625dc07e76e62149c1e30a429ca0859ae869cbb9d1c246911c2a2661180052d36ee501700068eb98c94ef320cd99a8be07a115d102c6cd766a5209938d08693436327585682c000d1da40de05c0b2519b70f0244bd9fd11815504c45058001a3b4828f42c199b436e1e04897b3fa6c44605510a80c6f000ab7598ab14869612005d942dc2fa970c352e6dc2c3c217c0023d077186001a3d5b0cc9dd37b666781e572a09938d09890d2686c518ca113ac47c5691541c91c970be000d1eadd53a96a7d9e5d9,
  0x69156c09533380cf0022f77dc27ccb8590ba6550182f10e6419b33508cb9c03aea5cabb031b9b0bef6c4f80068cd1da455b024c702831a5226bd9e003008c6dc38097f6a3c233980f173017c0002a03172a8027e1681c09f146b1a9b1932383a1a2ac46884485089e3aae7c9350856631c6224c13e0008c89f43827c0055b024e25580f41de788979263b228c0055b02450d9e003016508a083808c001a404605c1902899705c001a455b0255ad9e2f064601051af30b4e457a80905c2ad8da0d824c72a852d21cbdd0a3ee05c001a3d5b024b719e003008c68bc97782ae1e998d01a4afc3c26e370032ad0ab00156c0904a67800c0226c2a8c6c0631c05c0b800347691402ad812146cf4ca33c0060102c85d0c90e8c62fa071458db954012e500a9fb6a028c00347094104da1b70f0244fe8a3000d1da455b0240957402c67800c022e7324098aadcc02a642c797a66c17d9a9939310542ed2f40621c23000,
  0x4094c0428705ee9e5f700b14265c2cbea8b665506a14a684384f80069156c09050638cf17800331ac6d7883c320cd99ab92348b942cc5b7ece8c50800ab60484fb3c00601297444187640c31b81081213c09f00156c0905063804d9e2f0006010c6b1b5e2e801e03d2f29b0c8005094cd99a8ab2ac1204f80069156d7433c5ce114c938d0446921d19f0b2be82851108a001a455b0241901633c006010228270cc19e9227830c1203827a3a40243907f31307a1607808a002ad812070cf001804a5d11296d45b20bdd42beeb60edc84045000d22ad8120c815c2a05167800c0219e2dee801d8153225e99b0c366b4c8bb891070002ad81207a114c6b3c006010170660cf490c307013e094161926cd4cc131532ab7301c015320722c78870beb8c1700069027c3205132e27c00348ab6049b3192a66cf0018040fed084f84a082550c8015018021a804615ec6d8e197268ac87a0ef3be764970ea3ae27c00347,
  0x947483c80008a2bc4faeb0a42844f80068ed22ad81299a6c19e00300807a063dd5461faa0d5200e165350af000d1ead812034ba450b3c006010ab3cc5ce0f151b55a9c2840055b0241b43586837ccf00252437a24c5680068e049974500060101983808a27c290a16b4f741d1a9156002ad812034cf0023cc4c86a8280a1000d19a3d5b02552e9733c008069eb0c329ca8c0f1d32129a403815b6227c0034669156c090630b4ed429b3c0085a16fd2e2122242280068f56c0906d0d6f683432e006012921b037a24c4a3d68646a63009c00d6c40645e070000090660cecb8022785be6266704ba555381d0700f3196815055500cc003416506f417000691402ad81262ac599ed55026cf1852f064600c0231867ed0186af15e6c91882f5a515d9d036402e0b9a59a00c61144f86405865c2831c0a86358d96f0760e00a9900cc19d9b27866a120a150a06605c0034769156c0919267800c0209f0cc19db3186,
  0x15e001a355b0242ad9e00476a0782494e15e09856800ab6048db33c0060100d27c15600194038070002ad812082cf0021562ae12c50800ab6049971bf6cc00c0209513e200d801a63d43c0f4741260e0c53ab124018f851e7380301c00069004831b9b65c00c0256a00c7c1aa89f000d1c0903865c6a40231b00cc7631d2e070002ad8120e7478bc33c0080304939c3e00e00001265c27c02450096f30508330700cc0034668f56c0932e0270697000437e040400950e425e3009c7606c0c00063e006ace0584d20545080068cd1ead81215a55d4fb3c008ca0209bf10025cc027912627c0055b02555197003008d003cb64682ca0de09611a6e9814506071b42c0560c52104b87313e03806808b5d4fcbd02207801cda5400941e400348ab604826b2e006010b5afa016030ab97a07801a955ae5f72d17e89f000d19a3b480240b9972e0006010068ab0202b44f8660ce6016fa793161fc3f06337a74ea7879,
  0x24cb83c9ae0080cdb23280703880700d010e6c76540b7e01c40095b7c0cc00348ab60482084a04f3e19e0031d4510059e763601c434cf52b368d88590974682c05634e3b00007212b26e6c1b41d4001a355b024cb8024571c40421f8de1426ec3908013f4ac75097936270c00063e1671ce00c1c4002ad81265c3980180400c39dbf09301862ed70ea00156c0933c00918e3b1e612439c0055b024cf0018042f4d54061f073839800347ab62f8508de87e6ec4009f0e49a003815a3c3880003e07855c6f000ab602c08d1b17c000de08d3747a181303070001a33476900499754d5c000c0201001a0cc5083815e2b44a0691266c0df81a63c200a701e17c18c2d39bad401900b55066002ad8125e80880c8c4a56cf17800300947a0a35517cbc8a980c8ce9e62f0be000d22adae663600803a6963a160fb9f40b23100055b02408a8f17867800c0200c02c24a3342d2a7476338be000d1da40666ccb7d51863,
  0xd180907965d4a80181006f0fcf43036046edaa89c00c72ca781e0f20000932e6022fa1fd3f0067a0033036aac08dd879000d19a3d00ab60499a00e0100359f803008e6d338be67c0e2dfd2b4d00d81b8079a161a448813000e000346ab604819044094cf00180429d3fc25cd0070001a3347ab6049972e00060100800d0701e4711bf15e6c01194e03c0c4770f81bc8250189510021a554675c4019d797a7380301180068cd1ead812138249970030082acbb94e1f155c030315c4e6e2d9a90180dd3f8f8000d1ead81265d4a95135a0060101b89c6aac793e0f86360198ed574ff190060ee000d19a3b48ab60485084406409197004a54a88a7c773600d8030746cc1c0334ce28c600df00c0fee72289a6b44d302cb6942438800347ab60483486867800c024115442b4508af0f2001a3d5b02569188b2867800d04bb21a03481c1bf6aa1d467a2d070002ad83223009050b3c8ee6c1af366070001a3d5b,
  0xb9e42000348ab67f99e05d93c3e4003476900c813b2e1c4b04ff10f23e1642ec5b9928866d0d833286c280f800126ed30e2000d1da401265cb81780030080340856485af32a74110663b83cd300c418c2d0e273601a340330001d41c52d5d63b80055b024f6829b3c0060113e4441c4001a3d5b024a68fdb3c61400c02564b00c318831115f4b5758388a94c2dd4327b40560fa7d0f2002ad8121241d44e33c0066d8bbae95ce0e00034669156c0934a09c13d8bb2e5e000c023eb2d0b7e8cd66a5a0183a0700ea1993e27ea6026c440158c4722d59450be0dab19718e2c660c8e31d23d47da49066001a4500ab6048268570aabd19730a5e0c8c022f264ac9c19b3f618cf9880236c80e188b288167b43c832088d94710a10202f81180068d56c0902465d4400180400c501aa80c8b4388000120f2cb8018041c40421f8de376d544909c13e018c5c76aae1e40055b024cb85f00387e378ddb5513e01ea00e2,
  0x220184b566ac8f308903135c42ac206102aa9972b55066001a455b0240700da6567800c0205d8054a80658c9a0222360813fe44800347ab6049da84cb566b99e003008054060620c13aad42a650a1d08500069156c092f565cc04018045ecbe1f7108acd591e6156816428870630b4e6d322df0220184690fb5767c0646e8f842000500ab60499f831678c280180467cc32dd31002ac46681ed8d843c00348ab6049975c05ca00c020590ba01c0ac38a5679d3eafa114faa3ed15b260d8870006900488532e0060103185a736b7c030970e65ddaa87e3e2fb08500069156c0932e21400c0810e87e01c032669361713e9cba560301ac5b4d442800500ab60499e30a006011aac6f21ccfd8633e6207b58890e000d1ead81235ccf0025540c2d0134b4102a74ad490e000d1ead8129e8cb97000300e056c3355b62748f6b3faa842800347ab60499a00e01a0200180473699e7d02b9dc3e1340f900f6ba4d97a,
  0x6010418978c02716f81109f0fdf6af58eabe1f7129000d1ead81265c00c0227d02a031341520210fd351cb06a4640034668ed22ad812668c100700801a00c024fa1b6d282704f62f3f8b42df11a258854f9b5c1cec327c4fa7cc0387c0549a292bac1007388500068d56c091086687f88e90a54ab940395ba7418671b192320ac1f1ab53a17885000ab60483e07a67800c0227c23a002ada81a4a0a43e9519fa02c8c800ab604a6233400644e9287d214a0414951016a54039449c6c667e90a000d1c13a592e928e2c5a16324288f8615946ae6310a0001f2e511300156c0933c0069f61307a8e2b288f912000d1aad8125c6a259e0030080a43ecfb9461f2d091f23c8ac850000640c552908001402ad812b9726d9e2f0006012d73ed5e47b17ab070bcbe1833ee210b0018b3f9d0b899f0db1c28746d800ab63898f1ce6781ca511f3636c748400068ed22ad812066cb8018046c84202704fa314656f809,
  0xab60481903067800c021d428424c03a9325e001a3b48ab60488532e53400c022a3143538325cb52afec340070f1264a104025c001a3b48ab604832863736ed429b2e61400d6f8064126825730c622c408500068ed22ad812036071972f0008bca878330c8194852e0020035e6566ac953c94ae22560c496278314249d587e3a801838d1e50a056c9a69066001a3d5b02425c39ae067800c0227c00b2653e87c0104b0774fe258000488983144ac0034769156c0912967800c0210e4f81ec4c0953f6b7ce9d5409ecfc9480068ed228055b02420c4b89b036cf1780030091d16fbbc12613cea3ed67e7ed9f12900156c0933c0060124ca7c13a43800348ab604997003008d908556479915eb312921c46572b6d8e413a7f00702ab7d322e3aac23430ce3257684ff0e323aa0474a244562b852a1f214001a355b02426440b3c0085f8e61c80160d53292b00004894b2e006010408998e84a400348024cb88caf0,
  0x24cb9aa54c5c000c022df0200360886325e68c9d13a00004850b2e6a800c9d27a060018a113a000d180932e6a89c401883101264ea044274002ad8120d01a59e00300862c5587e7c04d00055b0242443d898678010c492f00156c0932e214011b212f8164d2e593a736d942981100d60019031086a00a3015214001a3b483467bc2e93a1422f80813a000d1c0932e35000e6d01100d0fca14880604e800348ab60484088e268cb9850030081943185a736d942981100d60018843618688a3310018c46d23f21a104602134000d1c0932e3467a80185060614581134284019334c90966889a0000800c0e0934000d22ad8126680380400d006e6ca200725d72cf7d3f0bb324258be0a09e5af92f000d1ead812132b959e0030093fd498440a46849700068e0499754c5c000c0201001b0449710a25e42800347ab604997017546bc0018041433faa705425f440031420814280a80c6fc5ba849d49c40d897800,
  0xab60483004ca66cf001bea0e25e80613a000d19a455b0244bc398970c6cf0018042f45dcb40150181f8a936c506210291cbb000dc8500068e0480d32ea4c00c024fe2144e9b20cf01c02006b9b9376b8a21a36373118e9b463ec80678006900499700300915c678650c6e6c29adf9740184ba6c19e001a39a319e4f8490751386d0db84019e001a401228ccb80b8030090fc508215c80189f1420b217418552ae42017d36027c001a3d5b0160440816c5c8d2c25946000d1da455b0241902885465c4f0018040215e21f8a119f0449f00700d26e8827a0640c0399a136816e6c16e01833c00346ab60499e0032841001814580c0304088327eb88e583527c0000932e53169c9f486636018680cf63b26e8831f060405901b44581f86780068d56c0933c00650a588400605020300c1034260503527c001a3d5b024cb801804288c6c0380663b26d8fb206d06dcd08400a46d26c08b0187a4b705b278001a3b48,
  0xb82291999bb665669981f810270018835b5605406152148002ad81223a2919e004a504f818dbab120544cd9c4ff6801bacb9f83ec52000ab604830062acacf0018043448040a80c7e71c01887d1033aa139780e23f6d08a21488a05200068f56c091ae67800c02031b74d2c0a9a806f09a681ff1024f80055b0244e99730a00601029d28062c31883113da475aac6c3804e80034669156c0909620e18ddab2ea4c010b410a2746ece611d132f8d42da37d40309d00066369d98486274002ad8121fe4059e2141a04280055b02425c39b3c0065dea207e20e001a334769156c0932e53554d850030084740800d799174d18650c6169cdaa25be5a0030de21441c9d1f00c34a299b0c622c406f000ab60483c07b0eecf0021c83074c596b2b6584e800347ab604826196678010838780f75b4e600c0df4494205f20e001a455b02441d9e003008175ae13a4f841c00346ab6048af33c0be56de43f320f09c83800
]

private def stream6_1 : List Nat := [
  0x32d3f86f35527ed91ef946274150295a53db5044002300156c09479b62cf0019d212e1ccbd1460015382a13ab631e4ea13f000d1aad8150180509f96e074d2c9d00068ed20090de65ccbc018046c90fdef9ea0a0144ce8598b3170d14117520e8f81a80b637800348ab604997530aa600c02411a9c1902a05191a33c8d8680d2fed4987802a5ea27c790cc47a941d45bf50a4807f5a2a5099931556780780de001228f55cb6962141d1c619e001a3347690049970cf1bc00c02364a1e2900700801ae6e7d529065312944eeaa84e8cb0274ce190a30fd1001c8c11f323a2900034669156c093343de7f80204e09e47671adf2d068a9288d0c21f4fb95b52801c0593e74e1c4e4dc7b423845b2c728c002ad8123a2cf00236d30a4f80055b0241499e0044c93f8283406823f5afc8439a22c9d000b5d26ce70fd000d19a3b48ab60499700479902cd18650c6169cdadf2d00180888d274d298b84c8d441c85319,
  0x24cd182008006012d70b8360ca0349861bc1482c16a0b2458478854062e000346ab6049711b56780100583c7c253440043a9a458003471bc80901b0711ec18da8de00156c090840eecf0018045be5e8280072de37800346690048393660ea1cc293346f2012aa05067ed00b316f37a734170591701a6be0de170001a3d5b02549d9e0030080e88200922d2bc9d54b5461295107471764255104000d22ad81267800c023646b302d941ef9546f8d8859b232fdab00c7384e80055b0242919e00300952db30720e7552a133f0fc6f606116000d1ead8127bc0ce4dd1067800c020a45c0a583a8720e6d9901babaa8cfda01bd39a0b9ffb380d2cd59b8deb209e405c5b9424586eac6208002ad8e01c68dd1c0b8170001a3d5b20a4111d33c22c349630de00156c0933c008d91acb2837c6c4398a400156c0954fa56cf0023646b33681980068e0499730165e08c19803008291da81e9854a6878060220242501a,
  0x934b02d8de00156c090510a8cf00216f19e002ad81200e0559e0036aa5186480068f56c0929a67800c02411a9c4fc2a05100e5bc5c00068cd1da455b0242e14d33c00601170411a9c1902a0512de33cb300702a1a034bfb2811e5468780807529417a0deb7cc03810fee588dc101920e8a080b5284cc98aab3c03c01d00028703c6493359d748720c9000d22ad81287805d9e003008f5a87b59816292721efb961642e8499106765543f116235b927737cdfc204117f02e00034769156c0904d0ae15424b3c64600c0232564e4105c0091492bc9d2a3094a8a089b00e8e2ec84aa148000568a41480001d049a541240055b0243799e323006010d841125f069943ffa9c1a456bdd0fc02df10ad000d1aad8126cc1c839b3c006012aa27167e1f8dec0c1bc001a3347ab6049ef03329ecf001804937024522e0170378d83287fe1a666186170002ad8126cc1c839b3c006012aa3ab7fecfcde8de000d19a3b48,
  0xab217dc9b1442283dc48a67e01e40034668f56c0934a62ecf0024feac67c98c874bb21c1c58662fe20ad08e91c62b958aae48232c6f000ab63ec7aa4915c001a334769156c0901b546b959e30a006011efb646b201c0aae34fb1cc2c85d82c6a13f80b2c8595f54020c1016c9c1a618b05880e3622af80d80068ed22ad8120c81959e2f00060117941e7c91757a91d09c13e7f5185bf38c5c5647aca8d72c0b6b201c0ad5e50344a130e31d218515a2415c2950f8a500156c09334010024018041493e84b361210a06af04a0533ed3a80b52a01c718e0b3889c5c00068f56c093344f6a8c018049880ca2e84a3a9314e31ac4ca0a66300b502ab5bf0781d63c87b23f148002ad8128f0db44233c00661c25000ab60480d81e76acf001804a1e068525269854a67f0090940e85c359816324678de69641208c1aae4dc97d16eb26f8c219b8074001a455b02437824b3c008176bd0de0006c4df07320800025842,
  0xb402214200b0e260c5900069156c092802e601005c037ee9f8a91375663e8798f23e27cc2e8b214c2d8530006e01c5a5317480c647900023a3786f000ab60495333c0060103159f0be0c45c80702a9f668361abc22005a84b4060c388c200156c09280806fdd9e0040164dca92b35968f87d0b916c30a14a1f172002ad8121bccf00180400e0553edaba24d84440310be9fd4200b0e860c6f00068ed22ad812046cf0018044e07c4f985d0c1058d428014c2c85b0e12443780034814cb95cf05a1682a8590e84448945c8b2000d39148b4168000720e54522bc003f544c8a9f38b214c001a455b024169cd853b2613011b3c614bc0018040120c58610f7dabd605b105f0c46d23ee808af8f68ff0fa385171eb6b77642f8e96e21300034668f56c092e0a9ccf00211d1bc1e6b19f20e97643838b0cc5fc03815105686c45980f2002ad8120a764c3cb3c61400c0252f062c3005b106fcc45893da15f07e1a27d,
  0x12a750fdb3faa8294000982582bc003485be9e82791d1dc29800347ab60499e00300915db235914b26d3e81501950067a69af2f62b1dc415ea9030a201ac2993d11d0ea7cc528000e623512a293e62cc8ea2b14c001a455b0242959e2f00060116f84f7dafc43ab553e601c678a5000d1ead8120e625d9e0030089f40a80ca8033d34d793ef58cf9dc40c22bc8ea207e6294003476900499a3040100257800300926d3e07914ab8027bed14c9e84ec330eac78f9b1d19ec6ed55b10f2002ad8120e626296b3c0065e86780714c002ad8125becf0018040e626096187b189901508438c15089d2d14a001a455b0241b84d0991b6cf00184f30eb7c46879000d1da455b0242959e004098025c8ae44cc4742e04f3fa6a2b83649b41300034669156c0933c5e000c023ccac806c3185a7365a16f87912c234363590984286f2a60be186cf831164299f6b4a62ec646104c00156c0900702a0619e004abc9f5b0a7f,
  0x164001a455b0242484e02a0560c01401c046cf0018042ee62c5311d2a6b9c4d0af5d218c5b2df2147c4f988d100174305c5a58434888d342e0a00034769156c090af67800c0249b4cc99d7227c4fa13daa81563cc6d34b1d2e02bc00348ab6048578b267800c022df4f017027c5063c9e46db55138c6c03b1da809a4b80af000fe1530db000d22ad8120e625c1582367800c0227c4fa054065402a49a459355124b9d748b6ac65c0f984e0ba180f8d2c10170c888d321a85c59000ab604975b3c0093f85b000ab60480a023678c2801cc08defcc30d2c164c327f3103dac445900069156c0a2b83e6cf0a63e90b30085900068ed22ad81223a08d9e2f0006011f69569811bc2704f9fcb7d3210a0e641c4b86100e9f4d6d40018fa5f995284e8510a85d2182a9f434e15e001a3d5b024a899e0040ea4747752d9fc2980034769156c090640ca1e59e2f0006011eb56414a4a457adf14c170279a97da3b81ac2c,
  0x1d528e73073618b7c27bed61c7ec3c80068ed228055b0242d19e2f000601067d66ac834daa2965be1d43904f3a8cfdf6b3e3f634c0034769156c09196678bc0018042a6d65efb6479834c260fc0e613d3d3ed7e234c00348ab6048dbb3c5e000c02097986b7c278d300156c0900702acf001d56168002ad812154cf001804010026d749b15e9f04d27d05438a73031154001a41b66f35ec278af000d22ad81267800c0242dac8299acb64816130529b737025e0b2df0b82a800348ab61c8399d2678c296fb0c09ec38590a50002703a9b7098001a3b48ab60481104c67800c020a505002004c9b4ccb913e05c09e1f0d458c134250e99fb67f5501400068ed22ad81214ccf185003008d64ac4576c8f32b20af0c6169cdadfa301cc4ba7d02a030a90287e71bc30d9f7f8c30594fe21441c69a1442a36c550b4050002ad8d31a88ae9c0b71a6001a3d5b024ae50ab3c0082a85bb596c902d148db000c40f6b11,
  0x5bc1403e9664bad7c304503129ddb80403700a400348ab6048320cf3decf001807192e481400068cd22ad812038cf178003008539791538be0a03c829ac90b45a3cc4fcb94328630b4e45322df1482343735913406da53177d62e04f0c263206c003480e81f0f99b80bb1405c00069156c090b80382d011b3c0081303a3cc37006c18bd88a016852580016032ae01b00156c093e354ccf0021b80c20c6c00b8000d2032c2413a1f03a4617ca6e2c9831148001a401266802004af0006011cd8d30c90788ebed8bad282704f62efad6fd1813c0a58c8b86b225a0482babca94d611f98cb281480068e4288081d32c4010e21413c2780034668f56c090a4668a8d4b003009024158320de994d600b0bc59d4706100ea7ca28710529f13a36d052001a455b0242a99e2f0006011f6befa601762db5982c02ed60d3000d202704fa322a80034769156c090aa678c2978003008190328d30100243cdae937024159b4,
  0x25200d1b3c0060128781aa4d3f814008013312884096962903cb5a5c1532658afb934c96f87784c61c220850e06853cc9c0163906eb995904788fcab050002ad812878d859e0030092a5ac87936a1e40034769156c0906419e1519a1a200601003c79288686aa340149532659b63a63a838dc9a65640c32790ee741cb08c23e382da8a400156c0933c006011b24a96823f45200068f56c0902867800c022e0a99044148cf00e054a11450800a000348ab604aa733c61400c02409724285e634b63601c05d316b8d698eb942dd5ed8f8527c7271905bbb014cedb0d261810d6fb1084c141893936284c908aaa23f41abe02900156c0943c678c28018048aed64140290f22e0f80a5618292c03921421482d8070165b814000138248261b40802e0000a4192290000b261c2940055b0254b2c9b3c00816eb916e5f42900055b0241cc3a8a567800c025428121043e9d00f2001a3348ab6048f7b3c0081642ea5e,
  0x148001a334769156c091a367800c023d60640c0a119634201e7f0522de140b42df0b3645be80c0b65b83c80068e0499a00801200c0239b3460c8181a1aa8111a00796c2d65b234139a25ac8844000d1c093345c0a68018040f20681391d8ba751a0879000d1da455b024cd0cb0030a42903205119e1e4038ab4f4752573410f2002ad8120f41f19e0034d92c438205156000093340f2c8c01804096d2e541a2ac074cdb0720e34cab818672c1dd7107023e382da879000d1aad812148cd191803009025a5ca86b474c57871b934cab81865be9e43bc260e014005c9c2cce64720d21bad308f11f9562900055b024b913333c0081f03d05051a2ac380a4000d22ad81267800c0245d4c8d042e1d39961e40034669156c0904e09f3105533c006011f59685bf3263506134406813d17a2454c2f00706a111b0b599dc234fb29430f764058884ea11000347ab60481aa9a67800c8e9c61081d83b987088001a3d5b,
  0x67800c023d6034e318f153a9d1420ac11636b9c039bf1bec7453898138eec22a0d088002ad81299ad519e00300819837b2837e0c01914237a01c38988052001a334769156c09028088cf0018040f2b814d4110521943185a736292a71685bf025c635469668a352036b8181ad084714dc01400068f56c091a367800c020307ac508cb0079fc33c14829000d19a3b48ab60499e30a006011b23597be1e4328630b4e44521685be2345b9968d4148d0b0c062296089c02081e40055b0240699e30a006010a9958718308d6b0c062d2e950371a6056750b716d3f9748a55cf0545b80068f56c090d413ccf06dbf344087c588b744a2dc004370e81f0491f1b8a2006d80021a41888a171a8002ad8126c29fd71b3c00602c2f9875152a8698000c414c301a23ee0c4558350e630861000ab604ad5a9467800c0380b30e9d8440c200156c1a815018050a90ab000d19a3b48ab60483185a064cf002168342f5829196,
  0x37c702c888d0e625c730e702a0318dae71889a5ce31d5d2202bd2ec0b2181779ae41a351d99011a085d18110158001a3d5b024b819e0030082b014ccd5be2cea7875af74c55108a9550241480068f56c09032060cf00180428401c50a7014e6b9b337053f4c4abc9cae0a4c43caa1a43902c1141cab1dd22ac1d63dc7b24a166001a3d5b0255519e003008d013802e40753a6706718702450d7bb20a4e4e0580a41807219bba42840034769156c0901a67800c023cc2ac54cd4d4f079142a709c0ea4744941507062c038b613a9a6971be0b0224849f735c1641b8ac158001a334769156c090630b4e6db2b3c61400c021685bf5a82237d6b21b04b3fe11ad58300a716ef59c631e381056951ae1381cd8da0d61861d8eb1057a352d23111acded17230166110000450f22dc0055b0240c59e0030094b2048a700070082079000d1ead8120600c99e003008508d70078129c0d8845000d1da455b0240a431ae0,
  0x1866f99e30a0060118659061d55c3c800af620c2200068cd1ead8120880a59e30a006010a701a0f2b81ad0ad40953c44adf1421dc61b0c084c38df370b200a400347ab6048508ac67800c02370b209e6551be017045ce2a2938e48690e400ea4c8a0e558ee91560eb1ee3d9250a1000d1c2104b35c2b00055b0255519e003008cfda00a105c01c0acce2849f4200a100156c090881122119e003008618c387402a031f196e112001a3d5b0250f19e003008ca1acbdf1581e4214508126baaa3406826f0dd08d0f2001a3d5b0241140bb3c006010df0428126f0d7341aa8d005600069156c0933c006012c8815018e70b73773e0164305d93622e204c0708a002ad812052cf0023596c902d940ac08a1e4188a78a1551a03413786e84682900156c09032060cf00194200e114de1be68229da055408a002ad81267800c02591018e70b73773e018022845000d1da455b0240698f33c006011e61562a66a41e450,
  0x500a6a70a68662204d9850e8f9536d93b2403800348ab604a5ac3f12c0a59e30a006012d402e0ba181e8d2c068c32271cb1649b4440970e8614148003dc5c42f82e000d1aad812054cf00180428b3fa0125a2bcb712c05f0611bc55d670520000932e6a629801804a9c47619c541371a5483500c07e81400069156c0902307406d9e3230060101432509a15c2ab2705202004b9b05cd65b20336506fa283b12a610c561bcaa8d05a001b00004846896b225c801833000d1c09334aa6c8c0180405d3340d31e2a743c11450950a893e11d13a6f83c894130e141982e00156c0933c00661cbd0846374b98e879000d18090ad668b7c0202e29c53c5084b05c0000902e668c8e5457b066d9e994b30f22241700068f56c0903114ecf001804aa9025a02a205c1d0384ce30c0b80055b0241cee4b3c0062b40034668e0499a2df4e200c22204a9e1e65988910a228c38a1000d202ba799546fadb88900156c09077,
  0x13529d9e004a4820d4a93e0161e40034669156c092e6004b8c01a7d9f2db54ace43fd1c805b4a09cc5df587a519518b44580fac6503cc647a90896828000d1aad81265c2d0018042b10b60582a0502341d00cb501e40f9cb2320d01814b03e001a3348ab60484409703807c0a1fe67800e392e552b3903d030240040273eb4eb4852f9986e71603e861b437121291a43e07c000120220199700352a25c39a6c0f20000932e0075593e80612f3117283a000d19a3b48ab60481432e006011a504e09ec5df5b5351002c088101021f5b9951a395027a1fc40e6262c4b33310442f319b8816c1d07684a87d1021d1620a00055b36ee5c388f45920e80055b10020d64b971e80a40034769156c092f565c00c023e45f00a1f700c8f87f8fe04c0b85b4b70100a90fcc52e2a4e1f41ac753820a00001265c00c025564fa01a7ccfa1f33101400069156c090650c6169cdb2e00c044070030082d2ab14285b4600602a,
  0x4fa20cf7d305821642ec5b9921f48fa5f9b5084301999943646c05043a2500055b0242599e0034fa25c444e41120000932eaa600c0200d85a29aa753023a0a0003480241919700300807ea980d0210b4ac0b40540a042093112a549581f000d1da455b0246d99e0030090cd3e07b0e27ecea55467e13827beba30184cc19b06224c0034668ed22ad81211426c4132e614010e352430224c3d8063a87ed8603661c968273eb112002ad812100cf00210e11426c411c6a48710498303a89a81b084000d22ad81252062971295678bc00180409e2483f3eda48710188303a89a438d933e620000347050201aa2a321c26c180823880a00035452a2000034668f56c090983fb53d9e003008a543c07b06062d39082050001a3348ab604997003008d900f8080120367d37300f50023cb30f29f4144f911a2214a9ef3fd1c805b4a09cc5df587a5194622c281304c648907d26a4da641e33ca3140f800ab60484b090,
  0x1e27887aab349e3200c00068f56c0932e32ca69850030093fa08d4e03e68dc931b00e0198e82863e2959030c36cd6a9449b0a416d49b7f03e001a38120d01a49a49c65d6d0022931b43482805241c830d0918050001a3d5b024e6c29b2e34282585003008019863921641a5fd93495d1769207808410c3fa7f5000540f800024071972f00060117945f01c07c143640f30b4ac0b48160a81d0a11022669200e000d1da455b0242519730a006010262a65c80440318a28a1f8061c40609a4309ae6180c4592e209d0085080068cd2044ae50b20c16f2610fa044c5094000a54f781115422400346ab604846b2e07400c0200cb50224db9cb0e60d17294b0600e8003480242204bb2e5ca0127203009cfac5553900c22400348ab60499a008012035780030093e855373a7efb57a807056be2a03ee1f011c4a0890f329c2c85d8b726cf3ac110e47c8d2318423643c80068cd1da455b0241068527367800c0231b,
  0xcc764db1f36cc800c0006900480fb2e6461342ab256b4c9c0c4dc07400abdb660e4d72aa1bd67e0080034769156c0932e5ca81185003008008a159e7240c00652a544d8c1a4110e06982ca9511421a329d3a07409865928a3154ec2a761c66e29126004001a401265cc6c0100600608c209580961e667a950ce165498420b00080055b024214450865e8cf1852f0006010e9af200af598644061cc6db853352764208858047144215a269847c8c2110f2001a355b2ca5a806042000d19a3d5b65c00811ae44081d1498584d60322d96552a22876c8b046002ad81200e0559e00328a0e80034802418c2d39b65c00c02006ad45080c028074d51aa8447600600001200ccb80b82337e00c02019822dfe0641a4fc50aa75310f012c1e28010a218e59c90860e800041060100d3028000d1ead81202a06197142b10010a2cba7520e4df9a838f0459441a0781dd00a0995d1743fb8809610d480e9238371c4aac,
  0x10024019459896ba4db1b368c759031f128000f7ba810a002ad812278cb82b30a0080400657887e5b82dd283d0c3188b100200000932e0069f4a2c9b00c15800346690048268570aacb811b2300601192b276500603185a7365a0048060b102e1f9428da27c1430237606000348024cbabb8030080e80c008012036cf4ffa7f5018d8411d81e667cda1126c42c84b0841582c1a7030002adc9bb5c3f59e30a368c303ab0e1641e40001287ecb8018048ae061729ea3cec0c0fb0200c72ca13921102284a01800156c0904c030cb8018043e0019b1945018060000be02008c0034787ea08f530360472c454da52a6666485003e002ad812936130f833c0060113eb630180600034769004997553006010068100041903285732ca6a94cfe0a90442383a030a554987b0d32297e01f284e48184993882080100065cc6c0331d63ec820e3845f6be80f8000244d09781865c00ca1392061264e20830300019731b,
  0xc001a3348ab6049a504e09ec5d9a0aa99200c021683fd3fa3501c23a54c1a52701aa9572c0900e0e96e5390540c44f4a30ed31d3a9c50161c54855d01a00009047966cd0019459911618c80d000d22ad81209a15c2ab3c0060126d49eb3d3118dcca00c001a3b48ab60480732e602cbc01804004d900c1969fc04003008012035cdd3f6e668c20b1b00e11c4a31d25cc7cf7ce46401642eb99993098d88508a012cce0f81aa3410520b23e0080034769156c0932e006011ef8510ac68c2383a1121740f8062856781800c8b40180001265c2262e0041320c949d280a4224000233ce07c0f80068ed22ad8120c616829b3c61400c021a16182c9884116236906810257cff10e5521502a440a340ac001a3d5b024145971a36140102383a0ac130061f014ac32940610b65b8288006900483185a73614d974ba0060440326c6a625c2880068ed20090640ca1442a32e346010428471280ea2b81002000009334,
  0x67800c020590ba33abb81c01c68c061640c0060d080e00156c0933c61400c0230c164c4208b11b4834160abe23006000347ab6049b0b3c006012cf1546360d2651a80780380034669156c0904d0ae1557a33c5e0c8c018045e4c94673276500383185aad45a1bb86001a2b1719c008e0340055b02a0300680d000d22adcdc3de0e82cae501a1140580c314d840700068d56c0933c006010b23630c101cf84094e06c406800024cd182335010025b080473601a4d80d01c0cc668720201e59c4e766e0180034769156c090643d8cf18500360ec18da1ce640c318fb0e62169081010b3d3718d95463a0d0cc810000d22ad85c520b09620e1020001a3348ab6049a504e09ec5c5533c006012649688d53f80e27c2a62681a27d30e0a82388d1d46d1482070ea02e6314b9f82798c80e000d1da455b0241342b85567800e6e27d2a82541a0793533100680069004803334006010069efb96176dccdab3d2ce6531b,
  0x80e0229a308e0e8260a53e0c329405b0c25b81700069156c090556780126e39c0987c02280069015c168380000705a01f03e002ad80b0180cdb098a05c0029352919e11c1d02d000d22ad8120ca18c2d00e67800c0246a0382d0ac01f05402c063534fa25c0c00068f56c0900e030cf18500300865975853974685860b2620272088386226c4fd59211a030c380e000d22ad8120382d19e0030083380f85d0160b80c00069156c090555e8cf178323006010672f264b5a9939ee3e0ca02c8753634605606001c001a455b0240359e003008038328630b40623501c1683380f85d016030b8a940be03400348ab60481681867800c0201c0ba3380c00068e158cb02d00156c0933c006010ac13d24007c00346ab6048171ee678bc00180401617ee68627f429c4587d6c25fc0ab709866e02b13905a06000348ab60480733c0060102746a9fc0705a1532b0b94904230161754a80e000d19a3b48ab604ae59ef,
  0x20001a3348ab6049aa5ae936cf00180415e9f2199b60c81c40834a09c13d8bbeb40e7f28c2900f602d3e94b08e0a84f4c66333f008000ab604806b3c0060102281c16807e169582a602c1a12b05c0340055b0700619e30a08a4bc4a9b037a1d5860a508a001a3d5b02539151b3c6141dc439bd619145875a462011400348ab604806b3c5e000c0201c16807e16af22b054c0580c8be0a81a27d05c25c530800c8034003485caa54180590ba190d282e000d1da455b0240e00c33c008035519ef9c811c2c85d0740b9ad2703e0e727bafa01a001a3d5b024a699e30a00601213077822030529f0a2ac30309a105c001a455b02413a3533c00806000347ab604806d29a4d5319e00300811e08aa27250258d9b863ac818f80d000d22ad8120aa1159e0030093700580c19c5513fc4301a001a455b024cf0018046b2d900340b01a0601704e09f1a80e01f2b002c0602a6a69f44b806000d1ead81205c07d9e30a,
  0x56cadc8f844000d1da40100aad683ad7b4062280800068f56c091a332ca699e30a00601097c11544294f8392618c6e9431d0b6c7dad320020001a3d5b0240705a01f678bc0018042b002c062f22a70b41545f06803951d3084d0461580e000d1da455b0244a5aa01f14ccf00180401819067953108a5a9389325e9c02e42801c001a3348ab604806b3c646010328630b4e6cb4009020060070450aa16192b5a64eca0df847074111381f001a001a3d5b0246594d33c61400c020538226845930c08a001a455b0241542c33c008d6922dd90194c64b044000d19aa00e5104bc221b001c001a3b48ab60480e01f168cf0018042a602c6742d068175512904e10ccd9888020001a3d5b0240359e003608020048100300e0172a33de11e5e399636bea2b00d00126c5782e000d1da4012038cd178003008bc8a9c5f068041519fd08f2f2623ed23b099a504e09ec5c553eb98a71a8c4c98b06697131998ce756511f,
  0x7c001a455b0240b59e0030081542ebef52b0983480b30a0b800347ab604a93b5a538cf001804bb3726670674faa4c438524120b400348ab604a4d8af67800c021b60ae0b43381c4f80400034769156c0900d678c280180409804032b9b5440261681808a2942ab0ca62218451d301a001a3348ab60482233c614bc0018046a80400400905c605d5c9b0c815c1687f3a60718627c2a60d01f3ed61d4bc0800068cd22ad81269413827b17678010b43eba4e15828d2f40c0f83d82a98d3f2808eb5580f800346ab6c3c2d95b678c4e2c319b841580055b0240e99e0030089f4aa13d12602c1f26a07c002ad81208e0ca9eb3c00616d3ed2f0f61440000e0300e008010000d1da455b02553d9e2f000601022047038bc8071538be02004cbc0687f6134b37db1ca629c66941398b8aa7d73262c51863266a6305e5944548591f43c1100001807011022000ab60484d88f13acf00180430c1300055ba9d2719e0d2,
  0xab604893b22678414682d27f20b4000123b47607781f000d1da455b024a699e0040ab5a90181f020002ad812020cf17800300803aa78470740b40e2f28bb17e9800e000d1ead8120700619e30a00601016d30a4c1a22e8697f61e208d6e5269f551052018e4dc904b938686ddd336363498631d620c7d89321628c890882e23f419ceae205a000091de3b23bc1700068ed22ad8120aa0f9ad204678c8c018040cc19eeccce64a33949aa264e12c2c39293807d8d8d26530983bb2a726a92830595647647a0f77b87841902d000d1c0f8873a68259fd5403e001b5aa4a054195481f00156c0935401c4d19e0040300e0d84ceaf603800348ab6049aa01c16807c0733c5e000c0200b5e50b4ac12b8be0a8530800c803800347024cd0040095e000c02010a9e11c1d1540680b40e2f28bb17cfe810000d22ad8120300e19e00405a0b82a85d0b8131f7db40d00b400348ab6048260570aacf001804a62d6ac8067,
  0x156c095cc67800c021902b0cd99a807000d1ead812004cf001804002015360674f8120a283a0185b40300068cd1da455b02405d9e003008ef00d8200320080355301a038328630b4e6ded5180126d8330679a46254427ca9d2f80e04b03001c1f07fa4c8242900200156c0901037ecf00187800e9f41d39350142159aae1ec01c003470860e403d263421480380069156c090550b149d9e3237111f99291c830c9dc4b2955801c0f8eb00e0000fab325007c0055b18e3d865ba55002ec03ad2b343d4f1007000d22ad8120ca1342c1c05667659e0030090620892a6543c0c5baf3e0b40810ba140b30650c605a07e35ad922a2c09d9383c494c7a9235009592a8fe03e0009212124a9581680017e300f11e407807c00348ab604823841020cf00180408c1e18da7d018e4e8401f0aad8e815d6548f21e38bca0cb495902e17a330939e13300c80800068ed202d0a432ac7429b1f342c841681f05c3040f800,
  0x185b63db4b06a03c00348ab60082d0100a61899e0010194480800068ed22ad812004cb98080f01400c081a30800c13e8152da1742dcf501e002ad8020a61899e0017d47b80800068ed22ad8120046859e3230060042bb2535cdc193827044398bbb2837622c0380068ed228055b0240098ab1667b55409b3c614bc1918030080058c33f61abc59200d342c41d0007aec1200303d2a86780a80c0201a03586d532df94d8597d47e428006000d22ad8120040500b00701ccf0018016e4618bcd8b0e0040328630b4ec104549ad6d983fb50b32e481302f5014e451b1a70e345622c51d00400034769156c010136780168e2920bad98d20cf04a65c0800068ed22ad812004d2cd033c008004318060d01b4de1be114d65bf2040181ca51006000d1e8055b02400807006042cf0018040020141331567adcac597932562a0f5325250980a80600156c090020dc19d9e003002014bc80e000cd18233560acd8c800d,
  0xa596241588b11a73c0d80069156c0909a12d3b99333c5e0c8c018045c20ae06b25b274b1f6864b967cc4e0723a403c00500ab60480133c61400c020014f81b84c89a00ecfd8602467cc4188da41a003c0c9ed6e01f0bd00c011649aa9c000e001a40650af4a40c80068ed22ad812004c999e2f064600c0200564a345f6abe01e5621682a4fa055340650c616a09bfc01e001a33480240099a00901000c00a7d2f40a83a370304192e587e5801cce811701e001a455b02400807b3c0060100080500e5621682a4fa05406018a5819032dcb9e8d56071c40e61f4bb807000d1da455b0040419e0052da1742d9ee030001a3012004cd19a80901000c0097a0e81c4c107d39cce19bce73d60400780068ed22ad81200401d9e32300601002d54020561a000f68215592b276506f0469c902e0cc0a80c2da01c003480240082ab2e602028023026c71b40b80068f56c0900201e68d9e0030080040284006054d3e815,
  0x8610b4e182000156c0109ab96cf000b7096c45c70a80b460541000068ed22ad81200406d9333c5e0c8c018040020140fb25b96fb4d742d9ca024040f90c616acfd1a036001a355b0240084e08312e0719e003008005d842db1470cba81403e0000909c10602404525038001a455b02400a9433c006010008050ae1569637083409c1115317c02ad18087385e0f808c1246ec0d800ab60480133c6140117080f61809188311b483446801c0322c84e07a3800d8e40880368c40780069156c09326678bc191803008c95f6abe0362204b88d9c96243185a8eeff00e000ab6009190b51503848ba35b1c20c0d80069156c0900201ecf001804002016940570aa1629641a04e088a98be01546c04c7f3e0272b39bbb0a22c07800ab6048010811322380333c006012915a801405800346ab60480100f036cf0018040022704b883384ec00a182b62024e942d01e002ad8120040540a00802ccf001cf42b0050005cb,
  0x40c4191be678c8c02001042c9a1809c64aec00a5b13f4170d48370406093f811719080088009dc2401002b040001a455b0240099e0044fd205501080c60840034769156c0900212a270fd33c002015d805c4d005295c220405742a020000d1ead81200561d9e0054ce35e18abe2220800034769156c0900287a1b030052016cf0018040020140f15d8ba1542e1fc03c001a3b48ab60480100f61ccf185004002016aa30c680d041009a12d3b8482e16701802900b3d85759b8550b8cd4fe39401e002ad8020c014830af90160300095f016001a3348ab604801010040cf00180403e7bc2c85d0c097e8a8145f402a1c361b7a0c01000068ed22ad81200406d9e0030033904e097038748de39203268e0d0550400003b08837806c0055b0240080789a036cf1850040020918631062369068020032dc0f689c86f6480580cb4603c0055b0240099333c614bc191803008c95863ed57cc40105a413825c0e083
]

private def stream6_2 : List Nat := [
  0x826c4616b100120218616ab3e0780034669156c090760f4cf178003008075390839c972c3185aa62154cebed03a001a334769156c090020f60759e0030080140f01c106e016f00a0b2a2cf705b03a001a334769156c0900203acf0018040020140e4e9106e00e180a85a5d94594b6961c42e03653c07800348ab61ec0edcb14b3919e30aa627c1860630b4156cf99d03a001a3348ab604801011678bc0018040021ac3406da86b78dc8670b4bcaa0c5fa60270e182285a0aca9809010029bc5aeb6252ce81cd06c0680055b0240399e0030089f00880068f56c09002678c8c01804002014a22e00340580380f87a1b43706a0d0b840f011048c99928261380800f9d29dc0ac0780068e094d758905622ce7826000d20320653fc0940034769156c090023426f0df33c006010008050ae1542c02014e510d700a17c09e9027e1860554a5470b20900055b0042704a872678005d851e0280800034668ed22ad812,
  0x1202192daeb90734fdb3faa803000348ab600ae5b3c0020140f554044cfda03410373902d58802a030c200c000d22ad812004cf1780030080057945fa6016ac44130110b411000ab6dc00f022678c298830c0492029801e000d22ad8120041541233c006010008050c616a09b520b010804b80724560050230765d8bc1bb2602301200069156c091ef048cf0020590b14f01200068f56c09311b48cf06810345ab0d198a2044001a3b48ab60480133c00601000805a86b8441dcb03e1483000b3de5743185a8276202a99d0110b40f80003e07811480a6007c0034669156c090020aa1601202267800c020010b410804b922b09f81f8154c008800348ab6048015323decf00180400a30c2cd4a08405404ae32b00fc1200069156c0941367800c0243b3debe82cc5b34c0241f958044001a3d5b024cf185004618c4188da41a040d61a3323038d3f01f000d19a455b024c999e30a64600c02325a614bc3185a,
  0x55b02400808011678c2801804002014bca7c0e21d2ab8a5a92089860093785603783b392004003480ca15e98011000d19a408a104b782d1e7a6015408000ab60480100c67800c0200100a9f0bc8710e80400dd54022cfee5822a926f00486f2b07241d80c00005408898022001a3b480e94ccfd857036002aa01567e244de1d239c0ac0880068ed22ad8120f604039b3c6140100ad330ca15c0530c62169068103a6eb0c8c0a21c685534854020001a3b48ab604801011010a799e00300800402b557005602e04f3a40281d95d3da0ac208500ae67c05000ab60480155467800c0233f010e00ac00a07e0613e81502a0000933401202001cd84fa7381f808000d1ead8020f772d9e0056e00414958d020001a334769156c0900203a07d9e32300601000805018272748835bc70dd81b90b30b415b26
]

private def stream6 : List Nat :=
  List.flatten [stream6_0, stream6_1, stream6_2]

private def exports6 : List (Nat × (Nat × Nat)) := [
  (303, 0x4001608100000000, 0x10000000000000),
  (18, 0x100010000, 0x20),
  (194, 0x1840000, 0x2010000000000000),
  (17, 0x4, 0x0),
  (43, 0x490040000, 0x400000000000),
  (69, 0x10420042, 0x1000000),
  (189, 0x401000000200, 0x1020),
  (229, 0x2403400100000042, 0x8000000400000000),
  (263, 0x9000900000000000, 0x880000),
  (284, 0xc000000, 0x4004000000000000),
  (262, 0xa00000042, 0x8100000000000000),
  (325, 0x6000000041082002, 0x8000000080000000),
  (72, 0x401002000000, 0x14000000),
  (200, 0x2000000041080040, 0x8000000080008000),
  (73, 0xc000900441802020, 0x110000000000000),
  (173, 0x140810000000000000000, 0x80000000000000000000c000),
  (184, 0x10001f0210184f8008000, 0x10000000000000000000000000a00000044000),
  (157, 0x10e00000000, 0x10000000000090000),
  (164, 0x4001400100000000, 0x800000000000000000000000000000000000),
  (170, 0x88000000, 0x10202000),
  (172, 0x801100002020, 0x102000000000000),
  (50, 0x1001800100002020, 0x300000000000000),
  (40, 0x100816001000064000000, 0x8008400000002000),
  (39, 0x600800000000, 0x80400000),
  (65, 0x601800004000, 0x0),
  (34, 0x401000000000, 0x1020),
  (132, 0x8001982100000000, 0x200000000000000),
  (75, 0x20, 0x5000000000000000),
  (1, 0x100, 0x0),
  (12, 0x8100810000, 0x40),
  (13, 0x400000000000000, 0x801000000000000),
  (5, 0x4010000, 0x0),
  (22, 0x2021000100000040, 0x400210020),
  (23, 0x3001000100008010, 0x8000000000),
  (24, 0x82040000, 0x400000000000),
  (6, 0x40000010f000000, 0x200000000030000),
  (19, 0x80000c000000, 0x82000),
  (21, 0xc000000, 0x1200000000000000),
  (27, 0x2000000000000000, 0x8400000000000040),
  (10, 0x0, 0x88000000010),
  (32, 0x9900000099000000, 0x80000880000),
  (31, 0x10800000c000000, 0x8480000000080000),
  (36, 0x9004000400000000, 0x400000000000),
  (37, 0x990400840b800000, 0x200000000060000),
  (14, 0x107000000, 0x10000),
  (25, 0x20000000d080000, 0x1000000010000),
  (7, 0x2480000004800000, 0x8000000002000040),
  (20, 0x348100010c000000, 0x8000008002010000),
  (9, 0x258080800d800000, 0x8000000002000000),
  (26, 0x284008000000000, 0x802000000000000),
  (11, 0x120100010d080000, 0x2010000),
  (16, 0x8204000000000000, 0x400000000000),
  (0, 0x820500010d080000, 0x1000000002010000)
]

private def stream7_0 : List Nat := [
  0xc8b81d40066e51a1ea06540200c010113c318771913d0c8b8020a80d02b378b26f4091dc006719da1ea0358522a0c15980200c01011db83a98814092e8a800251a1d6a655666156861d893c40067651a1ea05b16b6556600803011687fe4b03e634f4520c8b83e591021942a1936828864a05070d63580094687a80310dcf56540200c042d86d334092a00094687a81950080300404854801ae443c9c2192aa6ccb87a1b7630090c82f710f03658f6358e200006719d88a51a1d955d80200d3c1dc643c5985e1975f2969c053114872723b560a8200904593310c8000251a1ea03f2b26540200c016ccb87a1b74f18c0242f3b5c43d5ff63cd96398d3c40094687a82b86540200c01012153c4c64f05c17eb5939983f0ed081e83e6b21d4750019c946871f06b3c8f13ad956140200c77081887a1870200742a78938f8660f1,
  0xc5baa6c08a2a57314800019d94687a80487769c6540200c01021b72e2160c80f8fcc10019b67651a1ea020195598042a16841a135ac4712c4e1bd6d3e9c8a042055c094c230242698e89c2000066d9d94687a80487d4206540200c0157c213e8b81b06f1cc073ce5e078af2a00067651a1ea07fd0d84d9500c010104712e07360316e8d70243f8a48000251a1ea05b18aa34f165566008030056b5a1ff1dc6184c6c1e4f291064aa9b32e1b7630320bcd93c18d63d8e1dc0067251a1ea06540200c010113c19077201b32e0090c82f3d93d1c87303cc4a94bf172b4681f01dc00a1ea06400801c020067831d3d9e65c0cab2acd04a0cfb0d04c0c4d92000066d9d94687a8065a01066540200c0111e3e57dc5198c7310071dc006719d94687a82b1ad9955980200c041d58aa34803c5c77fd4703e63148771ae441923291408,
  0xa819500803005396cde897c320bc094f4f68929a1b5e3281e62000066e51a1ea06540200c0492c0f4f6620c8b2024b6341bd0646d168e68460c5547700251a1ea00601265402004042c47500251a1eb06540200c1406075aa5ee1dc804f07b358f0410c10590502c076f0f50580094687a80161d4c165402004f031e7e6b6b30580067651a1ea0148453d5950080300591020078740a025626f5040019d94687a819500803011b32e0090c82f4f4f603c738c10b128f50019d14cc1416823c000a00c141506a08d600251a1c806540200c6c1e47c3ca443ac7b7a2aa20000a00801ecc141506a08800019b67651a1ea01644712d95008030055f4b866139ad3065b6ce9d304006719d94687a807b6b44b6400801c01010be9bc0a3040066d9d94687a8195598030040458537198801116a118c15a10684dac11c4e81e843ea9c,
  0x33a243908e07895258aa3f92a4948435800a815356c9a2395e238001ce219b95b238ce0019d94687304a865403380526aca0338cc8900f0201e898a8000200641c3dcfa1ccc100251a1ea05b80a02403589bd2800094687a8195008034f07b1dce07a01901cb698809890770019d94687a80521dd9500803aba8d2800798a2402809589bd1dc0066d9d94687a82a2116a36540200c01058144e5e83119f0f5819c4320bc5c4b1b94f4f6848971cd834a127448ab2800094687a80776540200c0102c073128e7a14e97df01dc0094687a8195008030061f97009539bd1dc0067651a1ea01aea91a1955d80200c010113c3187d2005214e121dd831927b8dab55fa1519d7b5e0f93f0201ac0067251a1ea03819500803011e8518082000067651a1ea0148776540200404854678498320007ac93d989f90ca2052e0c1dc0094687,
  0x19b946a074671051a257d950063c192b1158640019d94687a806b1dd95008030040491ca81906c2924b8d80fa34618a08014a1228183890cd078087ddb87a0b8798ac0bc9a169f33dca119000a81bf550a12695e268002b0ad558ac0019d14ddd20019072572a00067651a1ea017c5c6540200c042005214e12281ab92e24334089b5b347522034a4588a40019b67651a1ea057d9500803004044f05f1708014853282241921519d4e7c0f83f0201900067251a1ea0add95008041926251c0f1900067651a1c661dd9500c6c2a0d67d4e014aae848a06ae8d8901e3000801e261dc0094687a807b3000200c01010b8679e3171e63c151595f003cfc5045a9b5f330000068a13f1f31ccf00019b67651a1ea0080190719500803004b82d80801c098a1f12c84f84983358539b04d0a94c35800a1d90a8c16545656ac03745f0,
  0x7d38394091322c2480094687a80a831595008030105c2e0fc8681f1cd419ba6d33400946a065401314c3028c500020395b4130ac00251a1ea0654020053d31c1f170f92a00066e51a1ea02485a6540200c01080197a0e52d80801c092f5bb31c4da305c3e49200251a1ea067d81381836540200c0101241020a42e1f23114f0901f1693d3d80faa297142941680066d9c94687a80856540200c0408019071e8394b602007024bd8bc4d125323388e958965789200251a1ea06540200c0490408290b853c2407c6f1cc9a7ce1a24092a4d5d4992a2148500251a1ea017c6565403004c54200a74ca4002a05494f1426c1bc73095f3a51b02680067651a1ea01b0691dd950080114853aa13d9701f538f80948000251a1ea01ad9500803004197a0b6020070262b8b8c7126091dc0067251a1ea065402004044c408a39a453c6b,
  0xa1ea06bc7865404868246fc9aa346153cf4148ad78d12575e61307f205191fc00abeac0949a0019b67651a1ea06540200c01918804f09b4249aa3461438c91480a0254e525d884555550ad2000066e51a1ea01bc7365403324ca0249b0010970a8d2680066e51a1ea01ec5f171950080301080aa0cb020b886a6d5789826d282000066d9d9468714dc26540200d4343c730204f9b0b87a0260941f26a944f40f2000066d9d946a0201950054217860175c243aa814a285384f0954d17400946871b0666540200d3c2007b2000066d9d94687a82036540200c01584925085c17cd6178733c05343e481366c1400839426095e807e942680f4f49200251a1ea0aa19500803005ec8c8090200d74cb85894907dc19b5f33c000675c2438522b14e3f0253580067651a1ea01999500c802485214cacaba8caa28d2a061334085041e,
  0x2485d6540200c01010801987f14c81216414f0082e0244f80f9767795825ab26e1cc5d0007b168850019d94687a80530819500803004b8020078ba5d1348120400168851680094687a80200659500803004e42d825024e674c810019b67651a1ea0aa19500803004b913c7f1ec5f26c8118486149d321409064b61fc0094687a3195008032b4200641c7a0e42d9653388e254962a8ff4a92b2188600251a1ea0214cd6540200404021410781f2d40a026105266f9ae542b40094687a808143595008030041974cb60248100251a1ea017c6565403004c84340a74c5f0019c67651a1ca865402a30269884b38c9b00251a1ea030595008034f07f2068d1849b0901f3d141020cc028094fcb60a47f00251a1cf3654030793a5040826c003dcf454429268006719d94687a810dab99500c0112dd38d4e2028250ad3f2040067651,
  0x14c42590e87242573962245d40340067651a1ea0654020065c9e45a1bc142a02209452538140006c1f0793586f0019c94687a8195008010125c4c54f021a40880067251a1ea008022a8d9500803004042e014582aa970a83ec250500094687a80671d8d6654020065c1680067651a1ea01bc816540200c0414c421fe359045a094086a0b80341f4fc0d00251a1ea08d45a6540200c01010250ee41020b807d3f58c0a0344d74d121cdd51680094687a800f02c0e01c1065402005d32e1e807e35904259e9505380d134737547f0019b946a0aa1950045f1bc72198c2170f03586f0019b67251a1ea026d95008030106f08019071e82b0b64cc082f409338be1248e958965786f0019b67651a1ea01bc4065403148bca31ab024cd021385041e1bc0094687a816453d9500803010081bc732e0c59ba1a1726d1bc0067651a1ea0,
  0x25409be6b6a25444c5000251a1ea01257f67d816540302d838a9a0108255709325c993f44900287a808a244421080066d9c94687a8195008030065d36c25099a07a8bb028095026f9ada8951131240066d9c67651a1ea0aa0dd17d95008030040409824850db2e008904cb14866370408a04913cbb39409130bc1000066e87a80411019000ce58b0092ec5094c8956d202aca22315d4708210000a804222d17464a3140006744b46d182884200251a1ea065487734220019d94687a80146540200c014f07b088531680b01dd32e1a437025368501090fa546ba38661a67d2448f4915929c1400251a1ea0654020065d31e091680094687a82a88d1950080300679098242e0f90220d0880094687a806c1f0796540200404ab50e2c6a60681c3f0140019c67651a1ea06540200c017a5831743b586030341402c07aa1d37a1a4,
  0x7e41f0254e909d883c2200251a1ea003c0b038070424265402005e82901a74e1208869a38fc0680094687a8149654020067c088fc170c3311ab0880094687a807365402004049545c4851e47c830880067651a1d95008034f06c304e0149ab0502502962090220500066e51a1d9500cb23301e020b40940094687a816e0280602403011bd2da4d0a6a93cde5821e60209f285454644c0900066e51a1ea03d09a6540200c290787270cb4024083302200251a1c0b038073301400251a1ea0034226540200c0105183101614f03b108259740f01e162e0240340067251a1ea0a8cdb6540200c0101016094260eda081e163d2ac8a40f0ac780293f0940066d9c946a0376a865401098b93684f1080067651a1ea01ec406540114c490ec5002e27680420955c24c97264fd1000067251a1ea06540200404974db09426681ea8a40a,
  0xd6399802343a89350681a41b134ef2de0603d630500066e51a1ea077d9500c0102cb32b81b068006740d1444805c1504cd80580088a51a1d7f65a4f6557600803a15985e6a15f1cc964140019b67651a1ea0a8c756540200c01012180599f0f43e0f1811924d2c6a98780d930d88f8660ec1414df5081e80640801cb68b8099b04d718b20a94c0340066e51a1ea005195008030047b068228a05f13c24718b2436129881e60c61071515942a0a4b6094207a0e43388e254aa258fe4a525210140019da1ea01ec7a1658b5cd8c930e08990600c019d4661140888c1217cd884a2404cc00940066e871ec1d071f557d413a475198083001c0019d94687a804f5b80a0180900c013226b2d8193805278a125256260e540a511535f9880ab8312707c98251e4494240019d94687a806c1aaa76540200c0101077988a84f61f97052,
  0x3cde7e43aa181e7be73a3eaa180c60780094687a800d07005a1995008030106d1c46e980d031aa23f161181f410e7f0780067251a1ea00156281d9500803010c6a896110c416a8bea760a6f89c96a69070006719d88a51a1ea00359693e85655765980200c01011985e567a857c5a6339656b6f41b11c5293258158570e9de31aa2781ed6a8d19924a5bd653bc622e80f0fdd206c0067251a1ea0034d56540200c01011b70d9cb9801b2fcba5100f0fe869cdd07d1ab3f2a21ba685883879c1b00251a1ea05b80b018a000404a7e733f2381b81b00251a1d950080372c1a0019c6762294687a800d0a027055ed354d26557600404601965bc471481d5de298c182962330fcd3065846d48772a3b46890058006762294687a800d14c5112016051955d96600803004045fd96935775e567962856f6a15f0da0e9e0964300b01a,
  0x801e060471492e930df4c04e0b80808c661a825028094ee810800067251a1ea006c186540200c01011fc2e8bfa443f35da70bdeb0940067251a1ea06540200c010127377a4b431dc6fa63272619a5725c5705bcba0fd1535ca608c0067251a1ea08cd9500c010124e5819908009aada8698247b8230483f4b42000251a1e9966995008033b4f83f20b75c08090006719d94687a819500803004042ea660fc238a99a11e9e97020690763e0088202000251a81ee1585816595004123ca4316c60440230019c946a003c0b040bf0880067251a1ea0034186540200c010101e7b9f6418a02fe2403c2e970de529f90e9db19463690fa022080780094687a80fc654020065c0800094687a800d07995008030040402c09281bda7cde7e43a08260856924001e000fc3c8680800067251a1ea0035950080300404890ba510bf0b83f,
  0x8c41216e4304c0066e51a1ea00c43765403890b30241b0019c67622946870357f65a4fa1595598036616736cda6f4360b0de3484b0640066d9c67651a1ea00344a0f8166557600803004040881b05c13081787e57a3757c0601e11c520995f4b819900df0202e08dde5f46e1a66015e4b80aa20580067251a1e394299500803770230019b67251a1ea0034390a59500c01010ba2c83f0acd988c19064006719d94687a800d0819500803004043741807847148268fa4c138230e4292e8bf511bb0fc083666aa29e0451b11a60798e60a8a020800067251a1ea05b80a0180900c0101225a04199a80851a9f8053618e983ec2900287900df08c0808c0067251a800d93195004041a8260e4250267f7f8ba0980066d9c94687a800d37d30654010102e02025025fe2e82600251a1e8165402864250019b67651a1ea00343a65403,
  0x118685417538100019d94687a800d04c076558500c040f0451118608817054257da8a5880e0019b6719d94687a800d04c5314448655666140200c010103c1116a6196805c157d55f0e83901e4d68c1811a9c02010039448f65d8fc2b0ca86050711b6509905a97a8a2c0070019d94687a800d04c53085956140200c010103c618f105e0181c147118a16a608094e0500094687a800d04d6e0280961403005869a815894100019d94687a800d04c531202103c0b038106558500801111868a81489e4905c4180471940d14f8670380067651a1c0d04c3a65585008030f1863c5c47693e19c140019d94687a800d04c6a1585365566614020043c5a9863c56805d8a3bcee1b0789705e01e8b01c006719d94687a800d05016654030040406417054133603d11cdc0e42e06dfb3764d02c097e5a8698da9399909056160597b8f2,
  0x6180a024174d69f8dd461c664020c6a8a650640066d9c67651a1ea00341301c4a0f9955d985008030040411586089b12ea1c510150fc081b4b26f0165e02b5e9349429d990190019c67651a1ea00341301c71655666140200c010103c1116a61822319605a01706273a190358c55150324e8fc3b4630580066d9d94687a800d04c071283e655666140200c01010455a9860896805c154b93037c4602228385de1043f0c82b8b673a1809a2965948109c9ad6c66099c140019d94687a800d04c0701551655666140200c040f16a618f15a0173bdc462a02980100019b6719d94687a800d04c076558500803004040f0451118608817054e011c0e040140268a9fd446f2292c8bf4d0710acc639c416c87da8a650380067651a1c0d04c07a7d956140211444618228dc171c46d53cd01c01400251a1ea00341301d516558500801,
  0xa41e8723080408711cf5864404067038000500e0380066d9c67651a1ea0034136556661403004040f0451116a619b18a5442f96805c151b471020b26a41e5d4209407da8a4e41d98a181e0019b94687034136558500803618cf344155cd375d0673dc200019c67651a1ea00341301c1e0742c0819500803004041144408847982a2584cf34441a29144d0630aced0780067651a1c0d04d95599850f16a619014096805e4ea19980800066d9d94687a800d04c076558500803004040f04511186088bb0552f104320ad01942679801e0019d94687a800d04c07655666140200c010103c114445a9863c4225a017054257b9f60268a9fd8a7f200064006719d94687a800d04c071283e051955998500801010455a9863c4475a017065512820185cba8c18a0fc1c050006719d94687a800d04c071283e065956140200c0101045,
  0x580153acea162a40400067651a1ea00341301c10655666140200c010103c114445a9863c4225a017054180383a7e4147d8257b809a2a7f629fc8a6307e291038006719d94687a800d04c070a036065955998500803004040f0451116a6182292629870bf5a286022916a41458e07318160fdc03804111d61416a20500067651a1ea00341301c330d4280d0190140f045955998500c040f0451116a61a495a27207260a88473e8ee5862d18dbe810a90580067651a1c0d04c141b86d059955998500c3c1156a619735d43f5a0175d0e73b041711610500066d9d94687a800d04d6e02c0961403004456181405c15280473812e118b98b43f0640067651a1c0d04c07a7d95599850083c114445a98608a375a0171c6861b4d0050000342e09c1b0400067651a1ea00341301c19039956140200c010103c11444618f10882105c15,
  0x6140200c010103c11444618f1089aea41b60e8287e6292f960998087f0bb6a56311dd60cd73a28b086c12004006719d94687a800d04c0e0156e5bc0b0180961403004040f045111863c5ae6d83a0a1604c5a86980873c1a764060019b6719d94687a800d04c07039956140200c010103c11444618f1089aea41b638d60908150140a025a65884757c5662a993b8050019c67651a1ea0034130381d0b00503d956140200c040f045111863c5602f8ba054087f1a975a8a032767ba00628050019b6719d94687a800d04c0e0742c0140f0458b0318500c3c1158658015049fc2c0af04200521dc11da5030006719d94687a800d04c070381f0b4050458b0318500c3c11444618f158015049fa1a8741ea4c90c1011de1629dc7f4542209e2767448c7e235a1568a5040006719da1ea0034130398b03185008010f045111866b9b6,
  0x19b6719d94687a800d04c070380501995
]

private def stream7 : List Nat :=
  List.flatten [stream7_0]

private def exports7 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 60) (baseMask := 0x19670000000000000000000000000000fbba000000000002000edf010000080000f37b410dc0050fb7ff000000000000f3720004800100063738344b9a4100fc78d580fa16a00737b1f6cb9b8d00000000a000000000a008040010003200444098068000000000000000fefaebc2f92fa6ac8ee7e8846ff7a08fc180800fb621004150004420dc62e1c0e80402ac8ee9e0842b12fffbfffffff000ad0f77ff06f000fff9fffffff00000001000040000000000000001800007864a410439e00000000000000080f36edecff9b79bf00000000000000078e000000000030ffec0200000007800000020000000b2ec00222848a0edff5bef1bf45cffffffffffffff62685630357ea4e6f77ff77ffdffec0408001081c8) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 61) (baseMask := 0xf0002000200020000037a177a14fd000000000000000000001f7b1f7bfbff000000000000000bcf000000000020f3520005875d769fff000000000000f33a000407891f87373896e3b90200fffcdd9aee02a00537309677df0b030000000000000000000000000000050044d8084ca6010001004004205810054cd95fb5a10245ff85fffe8c8ec5f6957fb602104052797bfcffeee1caed7fd0ac86f1fb977fbeffff7fff7f9000a58f7fff17f000ffffffdfaf90000000000000000000000000000000004f86464d0489e80000000000000000f7ddd96bfbd7995000000000000000fbe800000060861f7ec0000006187b00000000000000354e44002c4400ffdb9e7ee7f1f1ffffffffffffff66e85630355ea6fffffffffffffff592000002a1cf) (importMask := 0x5ff7f3e5d7cffffffbfcd33ed9ec9481d9eff3b4d77fe7b4b7fad9ff8b773353f81977cfe4)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 60) (baseMask := 0x7000a1b7b177a00001f7e175a1075000a0062035b1f7b00000f7b0f7bfbec000000000002106fdf000000000021f272017c27a84217ef0008003a0000f37204042791423f3730145a315280fc7dfd99f316200f3738941eb342000000000001100021000000000000195009e9685627000040000400220d98e1fb29ed9f000131ff977d1f8c8fe5fb847fb70119cd451c4db7fcffffffef6484808fe7ff87f6bffff1fffbf9f000ad86ffbf95f000fffbfffff9f010000000080004007000240000400b005f864e4c0419e00000000000008000f36ccd6be9d799f0000000000000007b6c00678022079f66800a680638fb00000000000000b30c278f8e0220ddfbcb081af3f5ffffffffffffff62e85630355ea6fff7ffffffffffe5079c8016e5cf) (importMask := 0x3d9ca8f17dfdefffdabf8af3f5fc2fd3d3b61e8776ff923cd347edc83f527d09ccac65fffbdd0d00238e87ec00013508496718acb418d9779314664ea470b078692fc9eb214320b9641634)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 68) (baseMask := 0x71bfb177b052a0000035a075a107500001bfa1b5a1f7b0000097b0f7ffb9a000010000000800edf00000c320004f312890c5c0131ffcf42001c000000f372c10c0485014f373011cef9d700fc75c681fc86b00f3335d07f9bd2000200008000000010000000000000231000410840a80004c008002f066a207fc07b4446000a3aa904eebfac8ffbe2976fff3a119a2e59cfdb7efbfbdbfe4210ac8fffeb97effffb7bfb7ffd6000a18ffffa95f800fff5fffffdf0000000000000041000002000000002001f864e040599e00000109000010000e378ed2ef3479f70000000000010005fe003f120000f9f6e80db420410fa00000000000000bbc60938385402c8fd19849a10b8ffffffffffffff62e85630355ea6fffffffffffffffd3ff2c00cc5cf) (importMask := 0x7fe663d0ab7eeb2fdfd3fdff7e3fdf7a7e5ddffbf5dfbff7ac4e297bffb5e7de99a1c667d94c0242984d8d9b02ac243c3595a6d6467e7777dab775a787c3f0fb49fd7bdbffddc98b00239c87ce04a1db8d507c10f8f55af8e5e11f8ecf3473b47afbae192b6be77ae03c1e67)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 70) (baseMask := 0x13fb175f03df077f0000035e075e10751f3a037e015e075f005c005f0bfffbbe000000000000002bcf00100000204463021000222d8586ee100100000000f3735124030d008f3731925eff1b81fc710780f2aeb00f3705745cffdf0000004000048000000000080000a0100005484fc18000000000400926421080006801e9a50d24be862e75a98f67f2166fff0318040418c040fffd23c8f87c00ad8f6fe2966fddecfbffcffbf675a48fffff87fbfff7fbfffffff08180000000000000800000040000000047866e0d0599520000000082000086f30c4ca2f1f79df0000000000000001dbca8088000018b77fed1a000607a0000000000001031ccae0001000066db75ad26b4e0ffffffffffffff62e85630355ea6fffbffeffffffffffffbc04cf7cf) (importMask := 0xbe7bfddd92ffbffe6ee0fd4fffeffeff97f35b5e06edfb549ceff30044c128563100148a00b17173de2f1804503fde04836f8d29d6b0258605117e3b7c8e5040e09618442208900859210a00aac1df58f741f54d1947d2bc03724043d1cbefea9f14ed8cfba289f843f7c04a9fc8865745fabaeaee9c74f1c1c4eac3fec6b9136897fe5d19d532c36a6)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 57) (baseMask := 0xdf79175bdb5b000a0000000003101075df7a035adbda1f53000000000000fb7e000000000000001ffe00000000008a5373c40416458fcc4b1a06000000007373914c20000a0f370810c0330580fc70f780e2aa00023708105bb3d500000200000000020000000400400000004440294bf8294000340008047ff0aab2686fd8250061f2040fffa58f4d74900fff231140341a8148fff97f5cf80000ad8f6fb51447ec1cefbbcbfbe090000fffc99770001cebdec3ffe0800000000060020000000000000000004f860e0d0499600200000000040812e7686c6df9d797700000000000000010e8fb10c000078b26cffd8e000078000000000000009d48c4d0a80004ddbce7c686b0e87fffffffffffff62e85630355ea6ffffffffdfff7f62f7e740001dc9) (importMask := 0x7ffecf3ff3fbafbedf7ff3fffddf31bbff9f3f79dfefdfee9a403dfffffedddfd03da8f054300d5a7f09e154996c160344c650a97881e7d539f7dffbe637ae90cfe1240620000482029015231627040ad8414603837ce3634d8000818c050cae29841010c00240441a00020c0801080032e1050161602149114788040013be132591c8ca9504c992d98008080870a0580be0e41e43bac829c67e1021416061433b06e47a3cc0b45c91295c85efa)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 63) (baseMask := 0xb759155b08d300520000175a175a10751ffa035a0052175300000f7a0f7bfb0e0060000044401189ee0000000000c861630000074dbd87fe0000002a0000e3630404036900072700526a484a80fd701038e48e000d3700007f48520020000000000b00040000000181000080040804438c00200104000da2771021d4107f720100443f15f7fea987c5f3957ffe12300034d950c8fffff1fefe6400a98785ff9577fc1cedeb487d08300c8fff4a9700061ceb7bc8fb800020000000418010c0000000000000005186484d0419480180400000040042f209a486f3c797f200060000000000a1e0e12000601b1a1e0efe0606291b0000000000a0001d21d495200800e7a7db8e8ab0b1ffffffffffffff62e85630355ea6f7feffe7fffdff61d7e3400c144f) (importMask := 0xffeeffffffff31ffff3df7f80457fc15e4c57df34a45ce1f3fddb7b3dffffff6fde635f7ffb8f30020d5f78e3f777ff65f62f3ac3012021995704b204164188145d603ae00012011106a099d2a021cff3ff7ddb4fb21f9b20250004000140208028419f64861cf8e45958a6ab54949cd003b0c10b024748ff69dba09ee747c4685b0dfd19c50818801204130130887a8c064910998008104070804a0a008012019002a004ac10254064aa010906011a6ec1321411881000630)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 218) (fuel := 54) (baseMask := 0x3590313031300000000035a000010750bfa00000052051300000b7a0000fa080000000000000000000000000000e4804200000400000805010000000000e06190000200000630080050000200fc00e010400400073000001c00120000000000000000000000000000000000000000000000000000000f64012000000005cc0000086b002020a980c1e2004e7c00c000100000002fd97157000800ad06c5fb100464106b8a00fb080100068a0005000010a28a003180000000000000000000000000000000001800060000000000000000000000000040842618011f0000000000000000800cc80840200008004c8d0002400a000000000000008002100000000000004000409410db39bdbfedff7362e85630315ea67b8dbfb7dfd5f641c283400d104d) (importMask := 0x1fffffffffffff02f314040249cedca8d33fb0000040040000210001c7041e00f1e77899e26480e78e452004674300008a140fe002000005004080000200000040000000000000040000000001002002000f6389924028000008000100000000000001001000081044020040106c00401002e21103422c107162001000400c8010000000000000000000010050000000104000410004206020100800000000800800000000414010000000014100140200000080200120080300400000084222)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb7 (0, 0) (by decide +kernel)
  simpa using hv
