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
  0xc616e00caf2ac772ac00c5f21789e710c485bcd782e14270af00316c5c781d59579d9293c073596f85d1b296191a97c914662ac00c5f18bb9f8c984c1344545d64536ff1e0758624d93c9e2bc9816e0c82d78360ab0d167984d926000c5f18c86158609e28c988320b360ab0d2ffabde31b6ff00317c61585b83a0ec035367a5a84e0cd64361fc8309e3ea18c1c78c9800c5f181de15c861828c9ac99585b83a535f80e5647e4d87e000c5f1813445535f87e6e95903436072abf2600054158589124400317c60d13d2883d00013445783250000e0401274324000a52b26bc8c004591779f220006b20e43c8400c7f20003180e0347c9f3432a71985386aa7000a52b26cc7c002a49c99f1e0031721c83bdf1d003183d0d1c2f1200311c4b11000651f97fc7000c587519d87c6c002e4bb9c67100175c671a003165d97319f19,
  0x316c5eee2ac4d11517131649e94d3f0751dc7893e4d8605b06178c6a0c09300bacd32383b87c605c2a81a8337a1531001800316250a6868665c06a7a040572083642400317c609a26e559a0e12ca880901803dcb06000c5b17c6215c8618268a386a0b0d1e3219f2a9c665ee3c1a8fc00317c616e5628384c030e83b0f56a5367a588330dc23088fb831f723496408a6868abab9e31a85c870ab00079168761de186cb08654d902ce69a5aa3f8ab00317c60f4260ab7e16e5628300c3a0f43b5a94d9e83313823089643620c7f2f0270fc3eaecc1da81707802db226000c5d172bc4d1160c2709d2465c8190c7e000c8ca92bc00c5b17c60ab2bc751dc7893de71104b101169e94d5724d0d85b591780255d1215357c3c37708badfc7e5003f8fc6a4ab00317c6321789e710c489e94d58c3659008a20fc8320b2c0af00317,
  0x9ac9423800c5f1817c5d1724d1a31bb540603e9e65a8801cf200317c61585ba13a0c3a0ec3d00e7a535625a8fb088230ccd20de0c83e0a2350225a5f984c03c8a0785e31a85c870a0000781d477a6a4f934fe16daa6c80b28000c5b17c62f93f099c85e2091e71214d1004b7a5630d95c190860257d5ede05c8671c85b93c9900316c5f181d4771e24f79c444584012d4d9355c16cd25e0095743446e0f54c3cc22123f8a09dcf198a082649900317c62835616e84c033f27a53423089cb1d4771e24f6559279c5b01db25bc160280b3d84f0d03c0e6d96aa20840fe29e123f000c5f21788345bde9020071908660dcb00316c5f18090751dc7893d95649e716c0744843c696f8406013c3c5f3081a8f8268fb881243bcfc000f8234968825f29cf800316c60d397e12254f13fa214a8f83e00029c88884d300321789e710c24,
  0x21640da13a0dcb406ce06000c5f181d4776499593c073987e16c98061e72661c9e94d58c397e613270a9831f9001167e5d57e400c5f1810c4456213a0d6f0f83c2a101c221283da93fa1c002ee26499003211e08d00317c608e9e88d534781dc756499593c5b01ce658c390e03487213a0cfb830a9060a006000c63223c9f87543b06308588d284a693fa1c003172be0c270fa9a1f9001d57580b0b82f6c9d500316c5f189d5530344076da87a01b0806aa7d7c198f20008dc848d003171143a5608e00317c627a5348e56213a0c3b3ed6a0dc33831e3ab88d258a91a85c8708d0031745df813564238080d163238003c88e23800c58110300f479d002d7700316c630778c20084fa3caf4c686d181703c800c5e0c2383458e0b3788e001e3c1c20084f2c688e1a8671b631925773848e003165c243180668a21f2308e23625,
  0x317c61ae135f00e84655c4d003171b45cad2457d84646f06c342213400134491396a1240017472166338951c92800aff0e8bd81174721658372eb1894088f0488a0375b64900316c5f18190607a44846d5f8bc40449aec18238bc0015c526064300317c60991cc8226101189835c8598cd7d895f916d1c022286ba318f0370e56d40400c595252c430fd4c8f000c5b17c61555f70757eb0ac4710fc3e5a83767016051bd6d28f06631003161043652e28001e07a1e310e2500317c61cbc951c5aded0edf900317c615163c367a1f0111cb003160440c03d2b64400c6284a303008dbd63c0062e2e5e05b30234404006059518899000505e1721889800244234241e8806548d0031b5e9951dc5d8ccca8c45b62d911ca4a63ce809000c5f185de88c288d00e447e4181e8842024f06000c5f18c8498061e7265e20904853563,
  0x1227a535630200759036a0c23b38861918392800c5b17c625019c755ec63471891248e59008a201003a95608007a5e77884847000c5b17c630ac90120400e2cdd94ad358d4270ac1b54936a54091a1818e063b80ee636bc1811cb38ee003171371aab059239e279c43548001b8727004d00316c5c8d0070a0381004b244ad35764b306c1a09d364d00926482260738e18d3b40100317c604d00403c2aba0401215c52b797114401000842007a93c8d00316c5f0a0381004b24764b309c2b8d5341ec620198213400c5b17c60c52f177c9018394e0390040088db284d1d06c21584615731f649145871657f548498bef56bab411b06bccfb06000c5f181144c589ef59447021678bc00c630e7a62f548380d0395a5680215200065c717d1664900316c61015ea439264a12595604631804d11725131df1b5625958a11c0859c4d,
  0x1c881783250e84655ec900317c604c0f5ae55557138460cd9c02816b7da60884e00072206adc943a11957ab400c5b17c60013b8035baa754036ac0120400e764270ad34019642384479cee00316c5f18a230a0300f5dd1e4bcb305a35a2b1b01ab000316c5f18a9d505b8120400e0d5d909d2a0301b6a30b0d03315457b269494076a9c00c5f18a230a0440c158584bedfb782ea9c00c5b18644ee9a4120400e766774ac2bc2c1bb3936874083b800c585515e959dc00c5b17c6288c2856152505f07518c526240801e1db39f39a27a064230952e9a40010843ae268003171248e5921d003163b9821de1d0481003b24764b309e35a50673b800c5f18a224a1248e5927a5340858c3478f07174810842098af4768fe0a14508db1954f5c6e1d87400c5cd8345fc830fa98800c5f18bd0fa3d60c87cdd95400c5f18789e747043,
  0x18e5f9831f87601eb68d91dad8000b0236f5bd00317c622826407c880a670370e56dbe000c581607d227b400c5b17c62cab31e8be02c408727c0446b81f0592240800c5f18c717f1c58e7c0d8112136b90240800bfc4e13800c5f18c6ecac004ec39e70b1ed1c8816f41908c254b8310002c0c0315002c00328ca400c5b177b72802329c8e405f0bb1a322b30317b400c5b17c6043111e26b8760c189b3068ca400c5b17c63276b84012c44573280003008c2f4ef2700316c5f188a1ae0c0230bd3b4c80807adf0299c0dc395b5ed00326126c9139657b408138000e84611557c9800c5b17c8d625f03b1a1ed7b400c5b1718c60625f01a32300316b7f224ad2e07b2200316035d94d41b07945c8800c62ff5a1e7c3951120337a4641f1cb1cb0902831495b406b0000316c5f18126c91396ca2c3b02c0d4951e67c1dbfc00,
  0x18c79cb000c5f180d19c5200b0facdcb000c5f1858d4d0d0387c9f200317c6079cac2ca21314bd1f020230bd396fc141e4000681c7172b001c24bc1a70800c58851d1850240871a1dca800c5b1893c63624090221d71affb382c4c53a06722001e9788471203453dc600316c5f183940201191ad902b28851b074615845cc7d9258716432c3b2612706bce2f6baf53ed3c0002c0cb007193c504280c80008c2f4f5446f028c0000c5f180200764727ca1ae71a9c028256713b0d832a3832003161ac831e18640800c5f183b804008e039591ad902bfeca23456c6e503b800c585515c525f2ff00316c5f181e862b285515d7cbe00040a3540800c58120400e4d6b600317c60312347b18aca8e04e3290272c731c57f40800c5f18b29028a2f86b8726f6b67b4083a1b4035db06e8f0e51d1296a530425543ec307e5f6361d902,
  0x2266198400c5b17c60035b9500dab00480ec9010764bc2cc27a9e3519c75a52b000317c62885dcbcac2a7ac0003971b008043833215a35314e40902400250654e4cc800c58ee4f012038107642b09d344cce5cb7304f000c5b17c630a008d0010e5646ca2146c1d2ff615845cc7d9258716432c3b261262fb12e96baec3ed3c001020132dcc0ee00317060ee4f330cb502adb0a06000c5b17c60035b9500db30c2aba0480e040851b0747657609e944a85906dbacc000c5b17c606b1e0832372e61e880180ca292f47c16cc0000480e041b776427cb800c5b17c6191cb4100480e7652b0681b09f2e4db31aeb30022ce8772d003161b074a5573a5059cc400c632fc2c6f02176634591ec7f64b3000316a51bf1a4655f72f0006b1e1b82372e00316c5f18a230a2346b1e0835ef2215b2acb326875f20232d0031878acecb1e9,
  0x3cdd92cc2b09cff4aa56030a240dc0856df15c4e002b0644bc380f3cd2152f000c5f189b68838000160549a72e2f000c5cbc98244c930a13800c5c8d13801c28bcc900100317c6002380d039404646b6b2aff138c5404e413800ccafb8d4d41ec62138998e1831cdf9022258a23c0cc345b44e003170c48da9c01c28bcc903100317c60e5008e034004646b6b2affa9cc5404e4a9c00bee35350625c981166a700317c62a7008243940438191adacabfe608d4310c400c5b17c6337ce30a0480ec9010764bc0ac27a9d2a00c0c06e774dace0221da9c001dc751624fce000c5e60cdb0a040f3862ee40c8eb7eac1bb37000751de50cd800314bc98618cd0ad25e60980002a8a42ba6ccd4002889f286189b0aecd000c5e6992b268754d021630d038cceea2889f2866d9b400c608b228d183e6c27f33002eabeca2cc80022c8a,
  0x23d9c8001513c4a1211d9fdadc30281fae1785e41d8e40031823cb08148f00317c604e0e6ed01e00598a63784385c625f8767d9df1c4a600316c5f18264736f4e007c164799c4981b0dc396916a0fce000316c62a1b88ed4a68c0204e8f14b7eda90fca227cf586603360e00030dbb4d432c00c582e078224c82e00036104bc7f8a225cd47ee0253c99a9447166098588f25c00c5b17c62cc7a0bc6b81607d1e4840d4d533080c6003161004412d5c2f0002087b1fd922cc000dc395b44e00138764200c400c5b17c630a038f304324049d90ac274cd2a4d00c06c24018035427e5b8340cc3668ebc43c821ec7f9342400316c60244da7e6a4088742400316c5d36024991ceac1088e10e867f903090002b66e9909e06000c5f18334c632c18cd53c0c401138023402401191adacabfe15cd00100316c5c4e2f30a0480ec9010,
  0x126c931995604861b723181848bd73ba45b26eec38000c5f18390e039591a20ff22a1d238490214d58c340e333863342b5fc83cd822800c5f1879eee22c8a3466cbe49f8404810de958c86190070218322800c5b3816056151885f3223fc00c5b17c6003542885b8110300f0d6754bd2a47814054164c406c6c265a30e0cc3408da2a253210009afce500317c603b23a7aaceab09872181b309800c5b17c600e040f3049d909c2b4a9340301b3900600d505ba7e0d96410c8e7fad040ce400316c5f184d8a68748e124085367ec2c33bfec9c24e400316c5f18c280e040123cdd909c2b4d12a0301b25ca64d88e876ac534081367ec243338000c62cebbaff29800c5f1801803ae9505ba7e0d834af164568860ead225c00c5f1823424010d0008b3ad991b2aff3184925dae0b8e032cd4864e429ae26701609000c5f18299ae,
  0x7766f3ee0c8209428000c5f182828384d103ee088309428000c5cbc589580edd50005f78c771d50193da30021f3bdb147c19658001785b6590100317c62ee863261261d5367a021630e034404ab68c771d7364f19293ce6358d916e3ac06da87e0f420fe2309a994bf301d52ac00c5b18a8aaf7ca1578c0328c5f868665c17d1a9a300317c62c96093c398d63666e83c9a28e0c8689421a087a11b102652acbf2ac00c59956046718d894f000c5b17c61620ee755540d065172f1a87a2620c4200845f06d45c371a6c90187c601b570404003d4f68566fcd8e6404001745c17d9617c00c5f35090ee22b30c2b2dad82400316c5f18010d000991adaca1b085bfc74611855cc7d926eec98498bec4ba5aebb0fb228000908a010d000991ad8e039218cd0d4854771d59509000c5b3816054618e400316c5f18b2aff862ee35326,
  0x274340e0c1329a380e132a31e25800c5caf8309c2749181a5c4309d00317c61f8989ae6a0230880b6ca03003177ee4a4f1e76087539a0293dfe79101112a45bc4a80800c5cfc40116110af9be0c2720200317c62135616f2a0a92703e1220d78a1c1d50000317110945349400317c60f42acd6929585bc750f04885f08295007f1a93f8fc00317c6116111dd5367a5916308c346a6622ac0001c08875fb784a000317c60ab3d0a079e4a7eef97d875cd9e193c07399017f894561ae84d6f0f03e8083446e10232652fd123f1628311034896820960008c28e202300026cfb881243be02003170d516110bc1027a9bddd348fb9ba0c82094250000d84e7f8001de4a7ec00c5f18816723bdf600317535630e5e4001956047518dc678400c5b172394d874499e80858c380d1a3c6996b2460609815c0e61b5e8754d29b8a045c40,
  0xc61990299c7f9a610de2cd91274dd2720b72dc00b7a9fa486666400094234b9300031625d2c4b42e08c2f329e7430bc1dc75cd992650e616dd62fcc5451d35567f3b43e5d1e91a8666d4c500299a451c1990c0031712726698ca0001a070194e01c0012c0b9204c00a25c00c5b172588dc281003812c91d90ac274d1334a80c06c974d8b3024991cc98634ff0209600317c600600eba5b9509f8350d833af1a21ec7f2050f934970031625810038127642b09d344cd2a0301b25d36024ca43338151b825800c60ff0221db39e12047760dc61910c00317c616e5430b9f8350d83368b09100817a0ff000ca13552c685032800c5b17c6181c269565468274085427e0ccca003188758db386027400c5f1825c030196e5427ea20360d164568430e9e76673816054cb89700317c630a39591a20ff258a08088e125f88767a53563,
  0xc62166b84368de26cb361d40a44a4f6669f19886c40ed869d4298f0344ef86e13840a73ecfe9919900317c60dd99af0270d184e1a00317c61a60829fc26deb7c86404e6c41b28203380cdd832f0270d184e1600317c62628161084cf53fa209b8a782000c5f18376628321327205000a6bc8ef80c00c5b176e12c4a82e07e02127267599f6e000c61a979ece121e9190866d60200316c5db81ddc8127267599f8080b4781d07d23500206e000c58310752b4780a808000f43b589d600316c61e7b39e21c881120438955d7f83f531c800316c5f186e0497200b4799c7592e080ca48c1d6e000c5f260b81f6c9a668c200cf0975800c58310a19902820478ca075c800316c5f1879cbc6b82e2dc0b6c9016518819db8003160c4286640a081212dc1f2dc00c5f18071300b0c5329e72f1ae0bc310a0b71dde212043694c500317,
  0x589a8c31e811d0175c1b7640a671b10cc86ae5d700316c3c8619a5c5f1d700317c6157554336714c0284750a1f06f0f66400c5f186a70e79ece2f0486b9e90b81f2193f3b5d7b9d143a000c583106d9912726758e87a05f946c91de5c6c6605ed8661c4c199625967bc3c4798a550c40055d559583353260000671a9e59591793a343865c001575543311e3ac3e5600317c624f131ae55d550b833b080aa7e1f94400c5b0c9ec20a7c7c199925f06a93c00c5f182f157555ae12033c3d9c0281687ec98e85f17b10b8ee53a0e8002a318c665e251384e68d63a002de19901a8e1f00316c5f1885acec39e72f1ae0b99907d354c820664001ddc885800c5b17c61e1665fe6700ab7a9f199012197c80ea319ea40fc3c574437e8d13be0466400c5f1868ca93da19810d67e800c5f187f5fa84cb028e1968c00270fa7e89c00317,
  0x1d8c67f99cbc6a43bcf60f1a339000c5b1839031c2e1b1272675ac9665472f04c7a16259c861b44777d7c1803100316c5f18a116b599570b83367147028150583fa7542a7adf67c1b3b2e01905ea8d4700316664bc7a06d2198966400c5f1855557a1033670150599967d9900316c61e72f2845ad660b84710de91908686c771c97b19d8b5d45e86c00c597c19d94179d702c0d6c21b00316c5f184f544c2c28bfda508c20a31b2a4b090583380db85283fc40ddbc20c3c0ef27a1b75c00c5b17c602e5b55d0cc3f6715178015059b802872699b5c429d08d0180cddbc20c3c0ef27a1b54400c5f180c407020c5127267596556d561304f6b9570b833670166e00ac40d73469e2045dbbe3a0c400c5f1884e043d9b800318785e71df28472ce1908160cc500316315b8034314cce812726759d7b24777003100317c6199130bc,
  0xc71945fc761c57e72ced9324844651000070218360c00c5f180b9fe6723a02815059d96d6e206ce410a875a84a39000c594a5303f8e800c72de88400c58435294c0fda400155392ae5f87e3b63139000c5b17c6031b2aff27849c9ac9319d62186d5f1891822f51ddf5540801c4856c3100317c61e72f1ae0b99969072204c6241e90e44f1219c59c1602007a849e00317c606487c43122f3c18fb84e142409e2c22124000c61e25985a1d8075e21f00316c612610c487a46421981318075ac3f52837c240a495b01697e6901c0c1b469000c38edb881f0b5a4690006c1b2071b0003185980702181a7b2719060029a9498200a1bc49800c621f78999554591c881391bd319e96c9a905814b8ae1475990031610c487a56d574860ccc65303f87c00c5b17c61e2554e4625e91b44f319fe6700a0569f9fc1466400c5f182185a,
  0x67d56525bc3b4dc3d8f93ee0480623248dc0022dc08de370c199a073dcdc0000801e8ea344f72c00c5f18128396714c5380a02d1d01c08a714f4ec446e2f535cfb8994f001b512726781b5003187a5b50d0471214e53c076d400c5f18788590c9a92e6cc4759c0e1675a4086d4000580aa711d00316c5f180e59c0280b051424d6e10751db88b9003165f17b1649600317c609601002646b60c5b42cc8db2aff318492e4e4670397f836b2d836b9250b82d06db50c400188651858b6d000c5f183919c7f83660d665f400c5b170280b50935075b4b881bb86cb474e400316c5f18190b90da286700a02dd94d62107473b8a5c3b57e2e400c5f186b8e460d6672e3a0de511ce5c63d7d5f8ed1fa41920b92e400c5b17adb09c71945fd7c1d8671c6c4082914f40d9440094473971cb5f57e3b47e93248445cb0005a1d97597000,
  0xb942d05dd1501db67525088e6419c972400c5b182ccee5d9711830b6c6ce87518023094d84d051d900317c630ab2804bfcde31a47b88491c8600b17f2787137800c58812cc861b5885f1891817316c32278494622fad0de0030e278d5340e027800c5b17c60310130a04810038de4af0b3f4f791c701bd801849db3808c99f2660660c4000ac19744fd00317c60ee2cdea5d9711c06f7d435b34531999802007875c63dc00c585d17192a54683b800c586c1d176a5647174de00316c5f18372b6c2aca3408a1b085bfc74290ae3558561173b5f1e9907d926ec3f70e1262f0c40009031378ee37004cb42400002cc0de00316c5f18646b6b286c216ff1d185611731f6496d4810c8dc127268bf06bcdaebd4fb37000c61e9c394f370380d16959c0837000c5b17c62ca6700a02d1d50935a72cc0b86d72e8b4f54e13c3e0a047,
  0x1e88465223003162c4601c97c5fd8119d9416e07c991875aa881c00c5f18c39e72f1ae0b9b20280b059b371309b9c1b75cd4a2688120e67e818bb8d122e6e8409f81c002a8a48ac180600034207399fa35033690d4000d40dea46e203128d17e9fa0031086a2380d0635000340d4356183400086aee344ef96e2300318ad9665aece11c3310eff546033560700317c60075ae885984710c3375e03355d7001f58c2482d0b116c5e72a0402849462c9c24b1001d94707781000c59755cc677d4005fd9218c75471d9003162cc811b45c5f060170000702c4c1d372400c5b17c60862046dbfd73171921d51cc991877f06c240a0819cc1c3417000c5b17c60313780e04012ad92b010fd766477a9c9c2ece127268751853408c25634d84d1b8340a4147c9e36c8510c4001c461601ea00316c60c21c860c25815fd714600916d36,
  0x1ac7420d73a564817418000b10608106000c5f1881e881ac78caa070005c81e070023b0b1d474c12944004c0198ec002007a21192920718b400c581812726462c97a1e01817c604670256181c00c59e70600e0412b2c4771c91c921f5178180031678695024674da9a06cb100317c60b11c9e1a206001e4a1d5610602c74c194c01800018c381800316c5eb2aa03c5856f1016100317c601892959168447a67a121a9084207129f0a01800317c61585bc3c123086a5e20a05a4e69f0815900316c5f18564401114a575e49e834419a98ec21399166c9dd060ab96e6f3d81800318060a63448b9ba1027c1800317c62835bd581203c6a6a4c2028419398ec21399b2059fa062ee3448b9ba1027d5900316c62b67250288e07c2ece12726461d6551571004c5662d01de817db10280ba15540005815ab78b40017207bfe0700080,
  0x156a07a0092f13700316c60c2c6d1767968af433688400c690148608b99e00118115546882909c40679ac0ed9e003174be7a08d5400316c3a96461171506b68a341006a7a11700316c5f18c2e880381004954a2e8c4f9284608e2d429051a24dc400270d1b0851d1baab0802d4000add15042355000c5d18239a2100b5ab072182c75c58016cb5003160c71b5d29661c2b3f478165d14a9c4084b5000541ac6d7a031001919443155004060b38b41800316c5f180621d46326125575344c49f091dc56b25c0c2c0858df20d08378c5f2d1b15d01402d365141f752157c4b5892eabd0d10600027cf53ea5a8900095662854007c4893d4a2881f1002158908922400368dd9aa673e9f100317028109e92781c080d16349c005a9570ed57003181a8677c51793a342d0b4003180282047da80360700316c62cebfe07038104ac18,
  0x382bad92ba5e9a3887215b2b8d08316e355e8e989000c5b171248e87518c24081dc56b256361c482d1e3890008ec2c74dfa00316c5f183a902ad8b57250602a72490204cc057c51ab39e7bfd0600317c60206a30c0d05879ca0239637c400c5f182f1ae07d3f014087f96f13c486a80500316c5f184d542075cf74c1b4191ab3aff79ca013e8941800c5b17c60244d685c30bc46058561aeb39fb928a00785c78475a2559b9c480f1b2399a9a91fa0e5065a624744dd2ba1141800c60a6840d17440002c0d47cb50030ca1458461e709000c5b17c6024330c2060e3008df00d6e540350d99e2d4110300f4a91e0500b149acae9ea91c811b4866e81800080212c76b000c61180cd6867800c5b17c619ec2aba0a5ac5a0340cda2101d11b085a41e914852001e7b205774400c5d18116ac688721d040b21ac003164de961b46c,
  0x14c515c66400316c5f1896dad0f0471295a6a0080513698000c5c380f94896c00c600d0670871697a69a11b9f311de914c515c65a0005e1997168400c5b17504f3891a19e67612c4f0fd6f9f408504001646e5da5800318891a16b5a70fda100043ac4591b97689000c5c4a0f1a75604440c00c5b17c6309a5468904638911912c4fad56f1a408b9f100dcf3bdaf7c0cb03cc003cd0440efa9608f3cc00c5f18b35ad14de91283c69d581122400316c5f18a6a97c206e7cc4311e7658c3f0216450400c59061b481a5517002479046041800c5f182d150c2e885b8120400e0d436a2ce23ab1b45d9e0ada25044008c30a5da71c87423ac779c582d000c5c0341b1b2d00a042727eb0e23a1d469272d000c5b178925a1248e8751853408c25631dc560d187b25e32d0b400316c39fa0ae9a1dc5661de71ae5a003168930e8edfa,
  0x2d0110300f6452a478e337c030500b5416e678350d8526b2ba7a9764185d1b4866e85200317c60b436ce337c035430ba216e6780e048100d5ac419ea2086d1ec7f8b9b9600532d000c60b35070b36e477a8db00316c5f181e88420223648e23a8718c05436c0a0427247dfa2d524489c5b34200741b96c35706896bc780200908aa136c00c5b17c6192c269aa54714600e075fa2d5cfb62cd06e5ba2408024ebc4195778378a078292742a9b835cdb002659c0fb2a8002917436c8f35e298b09f290002b8aa2922a29000801f634574002ff41a231e880389928c07150400c5b17c60b4c280e0481050550c2d6e45d060d4e337c811b486a2db95d18a16c513ae362d000c5b1700d354ad173a8e25048e874084d96306e60501214882350400c5b0e0ac2c0665a50521982461f06390541002c03ac0791a54afc7091800685e9,
  0x4810ad8ea38b1b8d1af1c98ac6b0e16c2b8edbb30c00c5a955046b6bc002d4c3628777ec6c40b2a30c00126c962800488c33ab1b5046cca87830c00656503a54100316c5d02c30a06090130df5774600b9706c0671b40a059c4a481ba2517b45e5128c300317448bc589580f1170031741b0a0381045d0600106ad8e23ab1b8d22e1c0728d5953a506003162d5fa418811b4866240801ca08747871906001061c8778c0e2409fb8944941800c5d224180a9c924082070d14123a1d49d0600316c39e93a8854cdf101541000bb96d1a7a4642164079d19488004184923a1d780081d13c7a1823a5d541800c5b17c630e3aa9d409424d5d9929e7608a00745b1d4bc33dd35616f6b8480f2a40e56937cd83d2f041800c60db2a9002321037c002b4b436c00360f4bf0ae000ad2b88b860ad0031883e1227cb400316c5f18330c2,
  0x5359f0cc1b6aa4f30c00c61ebb39e70ce3b46539491a8050c300049c991a7a1d52f400c5b17c62ff30cb32f40e042b60492b3a92d1c98a2025863408631362141b896287f96f9804a6684a001f11e9af4b400c5b17c630a202231ea4d3a941388711b0851e22e6140801ceb41a1d9140a9c9248ec204a5a908834775df2f5118ccbd00316a6a95b801d06c284b50600316c5d0630f0a03810ad8ea7c47262a58ab1878906c79cc300316a546c1b5b3180646358c021f100181900e96cc00505220012230cc30012203810ad8ea38b1b6be2e1c922000b54898a1ddfb1b102ca922001226ccea38b1b8d1418b87048800c5b17c3102608a04053c7d4e6181dd5c17f0b8671a9b002816711b30681ba25e5c42d13b4bcc3958c99d66cc0012839a91e500316c5d0630f0a6ec0e040811b69541800904601918d630086ec0030c0e,
  0xb00d7bde004102a00317c62f6be50430c00c5f182ef268751a6cd4d022cd19833a7d016a02a5eadf3a42a0031879ece7a42b8ec2c13d036b4bd000671ad4128400c5b17c60b5b28c3200561dc9f3a9871ad227eca0127267a1e358c4827c00c5b17c61022824a127268751a2f5d558d4d9e92217c348ed879fdb1854212b70d66af427ca13d4a23ea6b8820d2a49f000d135aed6680019c6a93a343852200317c60c3c707a2ce23b35c5489923a8e296d1a1c06b1e1bf04c286e709a241d020073adbec41dc084238a0374a4a46e31235e575d0fb2a0a989cc30002004d2404c00c59b9c241d07a98c40238a0374a63c52ca46e03fc4aeabacfe608006e12d0031630ceac6d221ac7861cc300316408c316054620c300317c60cd608a030d3c028e69c92472a3b41db1b350130c00c5b174d542a77090750130c49c99d6468bd,
  0xc628bc2cea27dd8495adb64162853e110455a04710ac714e647a07b5e800c5f18ab1a718023aa68c0ed3e0031b1e8a10002b09d3e27c00c5f18c28b5a20116440c03d2f47c16128e520c6b6e40f0007a2124db3c7f12800c58036444a27c12042b6038ea0a8e2284cd9617a1a47d61d7b39c620a8005e98018d98950eb5e8008d0e714d7a003161e06b2018733400285719617a7a8b3188cd60d8c28400c5b1861c68335af14c50b357a96d1a01ec05e800c5b17c60bb335a118d35c2acd6fd839065b09c295bd36330c77683512c143a67333400c5d1c238498754d78c080d1636bc001eb1b5c4002865839c538d1aa1f8a10005114d7114c008d23516ce95e9aa001c56fc2739c00200561de358d0e95e85b715bf09ca100316a57092842a1a57f94e4d18e52660e70a800c5b17c612b6cd4118c620aace0acc3064d148660
]

private def stream0_1 : List Nat := [
  0x82c520021a748aa7448c14800c58cc308de88dfa0a82302c0d73dcd4781f14400c611ab3aff171e713d197a6421902a00317c630c160230299c0a8362f1e77a118172b86c4074042300317c61ae0b9b216eb4765180a800c5b17c628509135509182f01db39e1c39d96b85c01c5b07ae76c9f5180d45f06708c00c5b17c60520a9505b8350d80f144120400e5e80c7312a4782909c16738cf08da03a8cdae872204855dacf9505b03c0040b0c6847d951a000317c60233a4eac369b11171ab2ba1c82300316c616c2f132682d10ec2320ad008c00c5b18c2e8b1c88115cea7832527c44a31d87a0231b2935e800c5f18c2a8820191394cd408ea14400c580f038100497a1440c4a91eb4c270a414b65ce18ccfb800f00316c630ba2c6c1d085389b95cd851f4513ae3614400c597a0312a47ad3050270a6d97386333ee05e800,
  0x6cb0e4045f3b6be5d800c5f181151a4aacabfcd42cc99c70c601e9d7f80a670450031688cd4150586212a001e713d197a6509006335000c5f18c331c116cabfccf125e7278bc0702cca5cf020ed4044ea9845003163186d2198902007595699a0cf00317c605833c0a670d42f0367a1e70e8459ed658ec200227f17c337d5b1aa06011400c5f18421ae3502e3500055c3a0cd5542000c61e77645b6c9b00941c199239edc77a51c10d08cd9a844828748d400316c5d424d6850745c2f1e71243a7a28d67c0806e9f218664897c33c00c5b17c61356b81ea7adf01ccf4045c1243779da47895e1d43fa905c00317c628d170420cd62670aaa983b67ea306c66b805c00317340ed4b4d1358d88620c978912a800c5b18555a80e82879de2b8076199925f2921a81cc38ed148d0170000e9d60e800c5c5244a7b58a050f1d1230fa,
  0x8fed41f80dc30cc0001c6f5cd35000c5b1888c77158ccc2d675b18a2047279e2510c3f570cc00316c5c301243ac9ac959562020cc02c0d7351e67c1f33000c62cd9ee3b7002108285509180a0cc78c470cf0f17866a8ccc003161752261db25ec66c3c47554bcc34d0955f8344d6860cc001e37a2e711d14c3e3d1984500316c5f1879de210cbc5895c6b83f59408720308eda60c000c5b181170bbfccc215021b074371886248ac707d0c8d5b770e4a11a0568b0540041d1a424cc351b42cf1c8fa411c5f9638ed33000330c2378cc002234a8cc3082a7e90900316c5f185b167a2c0b0359c495cd478330742e0bd60add204a03fc70d067c3a86c9e41c00c5b17c604540aca370851d06c22988624d5c707d02032c384946b265944500316c5f181444502c0d671c7479cd41c2e0bc1f481cf01d0967c3a5d9b488ed411400,
  0xc60b5a230a044e56b0110005cad9912ec516d0b388e4114400c5f18b3aff1470a278510011ac99155885c00317c6015b3b0e785e7340bc86dae01c510b88b1711913e407a4641440041c5117007330000b01c73cbb0031602c0d479cf07c8b00316c31017d4605f1b019c1602a857105c17000c5f18a20b50541500316160546201800316c5f182824a765e71d4bc6516f6b9584044f794480f1a85a70804c28a7d3919a3b5f30e7446a376427f21146c5222c1500316c5f18060bb3240f01002ad991054cc408dc22aca354811caff6286c351736130e1f64903c00c5b17c60cc46909b28811caff350c6279b49063f1f98e62ced7e62860dae7fa748e94b3903f1d96a8c44233000c5f1888c77159e7471e21204312d196b8deb3b0e204649097e3b50900317071300bd386950c0a0de00317c60ccb2aff62872204d4279b4,
  0x6c8600580a5f1cfa15355086a19c1b3a2423f8f526e1e0ccd64b49b00316c5f18b05a85555e028fe3d45144135878923e49b28ca782e5f4489b0002e2889300316054d024e1b13c07249e95b486192425f0a919ca6745943443316f044b4150005c2a4a900317c625d852132489200316c61d9a2f0c16df56c8600580a5f2851a867b9c930cc42690aa594930017278975744e61b85c2b0a92962b9bcd624c00bf89124e679a8bf1700046de51496914400c5f18786885624a054071d56f5644f0f048435b279562744165a50a375d37f0df344150005c3242a1442a001b42ce23904cc00317c62cebfde72f1ae0b88b0ab0a2782a000a2784cc0a91913e407a4640a800c5f1878688560079296f1d44f0f048567086a1b23f8f5bae1e344a284e1229ca200316c5f1800c025b9502f03559c33044120400eb21330a4d400317,
  0x3186449bad8bbb3aff08c8179d1c7886490a3d450230006e16477c689e08c00c5b17c60d4646b626ccc2ec2ac3ace056ff305e72f1ae0b88b2209e765e13421b08c0713de95b486192425f0676505b6c80a17135508953a09a05400c605c80c337456617000c5a1bc302316db27d40a05860a15424d6df751703a06a19caa268ac25423000fe3d61e26800c5ca3850952689500318121e546da85a4fa86a65230ac000aa171d180c332a800c5f18170a984e142c05c000487956929caa00316c5f18c28a2a224a764a01d56f5644f121e57d5697446037570845fc1a888bf888001d1170dd29c00c9915531620d50826c00c5f18b3b0ebfde72f1ae0b88b0570a2781500316765e1054a23409b13c927a486192425f0676505b6c80a3d935508e83e4fe26a1e05400c5ca3268a782d1297f1e4420926800c5b18a2f0c16df5,
  0x1a8bf2c26283cd2366eb86618294c10009a3e8fe3660a2fc0036cad362112c000c5b181b82c8ecaabfcb0c2c120400e0ad21a5660a686815264b9641388ea18cf3b02bf0246e00316c5f18a230a73d3a160540232b6257c18cb000316c61e7278120400e0ae954ae9a2c468904632f5e96ec4f40e812a800c5f18a230a2d67a490a010c2a4e5a80509e00316c5f18c3ace3aaff79c5c0400e4ae952c46d6ee415b860112ac1b800c5b17c60b5c2a88784a07642a08c861a9891700008e4a18075c6959111e4780230024a908753982308c00c5c4f12d6f0a800c5b17c602358440111165295d7927a591dd0cc2281ca76a153710fa3f83cbae0a3482300316c5f185670aa0d6f560487943c6a30804c284e5360881f28b1029c230001508db4200829041500317c602300c025416e2f03559d6c0cc344541179c1215b0c99023,
  0xc61e77884341d4d30403048100396e0d8353b509001913cc10038f541c00960773e800c5b17c60431214d58c339e0405b96a0203f590f500317c60b5a230a1dc567eca0c984987515629635367a0d038b15ad3ccfa3fa0a7dcd23cc00c62f42c2623cc00c5f181b8033056e540120400e0d835154ed4548e590060ae81c21ab030a167ad3aeaac1806e0031609c2b4d02b000df79ced00317c60e86e454156ba15400160533a000c5b1711040591a20183357cdf003173970a304006446e1261dc9915530df3042c8ecca9e42b1b800c5b17c62ffc2c0858c38361270480e4d9ad4ac1b37c00c5f18c28b5b345836000c5b18304120400ec252ba54333506819de8781e3904761830b0229f0a81b6b4c1003166569a0241b4d8d400316c5f189ea88c28b50213c58c340e1276a1adc24210a118a7edf3a6de199015f17f6c867,
  0x90415000503a07300c0c04810038551cc00bfd912cc821cc001cc50c685000316264091fc100392ba54d4150629048200317360b5c2a5b1ea89714f31fc00c5f1841c035416e030360d4120400e37de82087f1ed931b5b9210656001600317c62880312f47dcf0580c00317c60b3645073e87320225c2a4104862194e76ed505b83641c00c5899c700941c120400e6e52b3506219e4141c00c5b17c60b5c287a64871305fe6700aa68f34d9450781fb9ee53a5070002d06dcf3cc00c5b17c61e87802a10c446a2cf6b81307d2b350c1003171b8fa41c8e4554d304e814057159f25e40800e1d1b800c5b17c60f3304030396b0d9640182b61d90c20671a0727c0c100316c5f188758a6454d3cf0b04810038084ad634d83806dad3cc00c5f18424e814057159eb7cd79c28330d0030481064507b35bf0d4295be860250700317,
  0xa55c3074f373dc1b941a324e23aa338c0c4309deb8085b365b46a8f020096086f00316c5f181beff3a06ec2c120400eb347b4ae5b3de411c09db3808239631b800c5f2b0b23bc2863b95beadabb324eb1c2541c0001586b6e47b00316c5f18b28b51ac78159876fcea04c6e1b800c5f181ec120400e2088e8744953509ab06f1d2ba3dc0878d630d06f00316c606b1e083a558a7cb0b0210900317c608221d093e90c39ebab34f796e417a463208001c8857198c0250c00316c62951a46c60192b346396de942400c587d21d98025c61be58c6a953b86c6359702087003161ac7820db7c15e261c2909cf53a943b580943936a00140cd9b20800c5b17c60b50330a1ac7820f2a5eecdcb04c0f5581ec00c6309b78c2461fab386e0031740ab6c281600317c60150106e1cd0705803239155416e03036039640182bc20621eca1,
  0xb5eaaeb1aab06c6e4fa15c5d91df444633930e2008001947e600650006b20c806e46f001b440b0c6007e0b400c5b17c606f1feba1d0851b185ab293c140923844019b93e8574300600317c60e81f66471834961686e80638d5ab543c43edc08a82a382d01800c5b171ac7820c7bb0e9461c27018e33a9647408e439e26ac331fc00c5f184095059d6cc3034456641bc006446e01102ad8bb26ccc3730e228d51b800c5b17c60161b8b31886f2d70aa22ff3a0d81587fbe06b1e1bf7165b5f008024133cc6187470c241d73dbeb968acac21324ea3ac378a129778a46e09235cf93ed74888a81b80004810038707aa41194621a4fa39c851b331631b6084270254318800c5992a54691a400c586b202951c000c5b17c60b5c2a881e86b1e0832017b1846f02813671c16df076fc1d0d033217087b90e44f218cce21bc00c5b18,
  0x8800c5f18b1d3c08d4d23842089a808800c5b17c61fe0cda80888e9ea3b086e6398e976cf34da9f07486b3c23001e727a3b0870eb985c3a4220031750b0ca74f396c56a24a003c00c5ce82800303e5b0a96f79c4c00c00c5c0f5214d23a4a7ede71d501112a45bc3c03c00c5dfe03cfa7eec923a7a58e3b0d1c0b91e3084e117ee6398ce5c9788e46303c00c5b18407090cda803d706246603c00c5b17c606764978a686a0a1e84e69f515360863b1981fb99b2a28e63a6e403c8e054f24583b2fcb0988949be0f2a4d98600f00317c61580ecbf2c26283a0f2a4d2366180540008f0e03c00c5b172ed423cd395168908a5bb9806a7d011997c19de500ea45203c00c003e83023849b25d5b930d39806003160d29f4f15e198e65f2e40c44042088c380300317c600103cc72e8151b80200d500316e04012038350d8061bc65,
  0xc5f18a2f0c0300a6705401c08315080e8492f15b03000c60467f9080eb262f27b7a02017da86c5f50cd8a181ec15000c5f1879e162f1016b9b20b84600316a1535508f3075cf03007020c5a3449030005141eb980c118490e9620c077b2445b905d384e633a395c86603000c5858a7d0119aa35c17f4206a2f1e80c000c5b1885a9fb430eb39e1404662f086341706c8671440c0c0339fc0c002036e0d634617864a514400c58330dd6957910094ddbfaf03c030000a67448c3bcf126afd98c952d82500048795699fd55144c0321d329cac03000c5f182d40cc280302813671240882596c230d6ff562ce0f403003186a03403eff36022003172816f58c44239e703c00c5b1800c0f08a5b08eff150565f2950c0090229e8741eb392f5001a00c00c5b17a25893cc63a6830003172816f0a84c79c2300318b36ff280227ed8a,
  0x299c1658a124cf16400c5f1879cbc6b82e6c85b179e647039164cf16400c59355081db886d20486624070229e4ed3f084450000c114181580c00317c60451b80a670380d5086b9e7b39e90b886191b2b985a78a3d4504500316c613550a9d07477a658619d8b1cb0bb3ae43283a130e1085558ca3739914c346e00317c60450299c0e035421ae7a42e178666c04500316c5f18509353cc1d1145c0e849131556b90807ae61770bb269e3b2e817866a8c450004901f0da79141dec992e323845d00316c5f184d5e7c3ace2f04f6bad20785e198866c9727d47275f0917000c614507ae61704c0e849c990855430530471dec9c3c45c2ee41787c3997811400c5b188581e11a9fc269e79f0eb390119886340bc13d1986d701706717000c60517fb100cca76a4952685c0000cc305803000c5f1802c0d22d9c71dae7350515c00,
  0x864fb980606400c5f18929fb03de71d69d765e113c9e120bc16da86b9587942124c3c5a6e62c1d1399003f01900003330041cd0700c00c5b1800eb604012038044ac7f066ff3a30bb365b06ace30f2b1a0631f24100c00c5ebb35efabdd041a000c5c8e8740858c1a003171a0190b01a2088e1254d9e5a70ec3556019000aa79cfa3d5e220800c58685482909d43b98e9025db4d8e6051251a000c5b17c629535068904822746323849ab1e81830bb9008385638e23946c6800317c61e7b39bb1816eab04420800c5b17c607e3e8561c88e8758a1254dc2c084d96306e5b0d26048de36a0218ec5f6c87f00316a54d419c7e000b179cfa3d5e21c800c5f1800c57010bb032cabfc591c80a670380d5087a4861924100c00c5b174d542114f30753db886d204865f189b86cb180380f84f6f149084ecb987200317c630ca2c45,
  0x858d07843300317c60250299c0cc350e1086bace7a42e218646c9832585e85867650250030c15007020c5c984959433003164d542074251b83301c084ecc54fc3d13021556e617425003170cc3d133261255567d0806d4c11f0f17866a8c3300316c5f18b3846859e7c3b097850113cbc341f57a5ae180860ba925f2e706c67464510dc33c41a9149d1869129f2050cc002689514800a170c094070228d3144909400c5c251243a67c1b0c1451dd8a0bae4b98b239a32c35142f15509400c5b17c62ce11a1679f0e765e1404bc341f56b8600ba925f2e606c6a19c510dc335a67f57955440520961a44a05694250011b148c074e1a2b1d114800c5f18a20b5c285b88c232830c065fa071549d50a18c00c5f180640a1519c0640008e5b08c00c59355081d06419000560605b003172800f0665b238497543a3294d7a19f0881b,
  0x2ce23b8acabfcc60d82002c0d4780d00317c60490b01f075ae500360299d0d800c5b17c6025b2aff1140b0351e1a877b89e72046d218bc625e96b8480b92609400c5f180802f1668b8edfa0b01c1167b4ec0a428086719f7f84500316c5c2f1243ac984c628c6555081b4865317c11c607bc2f00317c61e72f04f6b9e907c86b882f003164c9354cc2008000c5b17c605b0940b0351e1a87779c542f02f6b825003171243a67c77000541cc0007c1d4b12e48c201a800c5f181491fc3ace79ec12f1ae0b81f4820201f1559a1bc50d0c4c540031611a166219419c52003170963b7e82c4e0ca4ede72f04369a3a13839021a54f4280940010d0a5544300317c60255130b4f68b0a03302820670350e108599a579c4309400c59351b81d0cc5c3283a1244cb24214229eb98ecba06417aa30cc000cc3a12430b24330031886e8c,
  0xc2817162ff3625b1201a42ee32e1fab38b38b41700317521580d44800316c5f1805c452cc801e8842659201c71305fe6700a4ac7e05c00c58230952b1fc4500317028139c82209400c58724ac21000172cc801e8842659201c7130436b94e23a63805c00c5f18280230841f075465001704d9c0881700317c600f094ca1261dc9a3b5343408927086e611045b92cd2c8ce39a39178665c82100316c62c906a9e3a4e676c28a7c642197f5f2cfb44673c85e4583c6c8bf2c2622520f9bcd92a21811400c5f186b9580f10d6b428ba044b92cd398661797211000c60861918a78d811d85a6c8bf2c26283a0f3d8d92a22011000c5b17c600f7ed3c929e71207527a076a23ba6821c3828b981ea7ce611040169e4591536c83c2fcb0744ab36a0f09400c5f1803e4a6b8481d41e564a2795d1a28dd36a1107800c5b17c62b618c25,
  0x15aff361bf96c1306b09b39f38ec429e81000316c632a5eecdcb25b0681000316c5f1840816adaca1d0851b2ff61573610961f5b46d40e204320480705c0b67034011670200b00317c603e13c385259c01d1d5399f11d5555a2fc3810374d5818913c2267fdfc28c0700317c628b02004a359c474170004953f0e228d504800c5ca6228ef3c2010400077de9c980e000390d1690100000c0d0100e048b500c00c5b1805c0e0412b132773a30bb365b1201a42ee32e0fdb38b312e487a80e00317c603c100b312dea19647636ac0210a63048aa6cd1904c000801f84b0003b1fc40003163fc2909d4349409051360f0000ee5b069e979cf512c2a87c3b00316c5f180f0498772606808535360d01b6a2606b42948c3b8ed5854db2100ee7a03b00317c61e73d5e26a2580a4273529e6b476024bd7a58c0f060aa43c00317c6288,
  0xc5b181e0831ac7b6dc270a54302536051254872a8edf2b3b2602400c5b17c60b5c2802a207820c6b0417b200b31e86102aff361bf7144896c130a03dc25b9a241d0228a4eae50dceb3899c534a410aaa105ae4b71235dfd964a83e4fb8880800316c5f1806c4896c3d028856fdc504c28c25b9a241d0228a0dd9c534a410aaa1043f6b9b8c4aebba8fe02800c5b17c618977c0807d9c02a9a6e41db94eb389068c2332f80a00316c5f180d4386b842c24137069407c1f0030778c130df090e000c5b17c617cb34646240806ddf0e1f4b1aaa104136b9b907ee53ace241a308ccbe06c00c5842b1c1370694076db38a308cd110e000c5f181ac345419c0200aa69b907531b941b3ace2b82308ccbe06c000e43478c3400317c6010
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (792, 0x12000000000212, 0x40000000000000),
  (793, 0x12000000000252, 0x0),
  (624, 0x850004000000000000000000000, 0x200400000000000000000000),
  (794, 0x2000000000002020, 0x240000000000000),
  (795, 0x100000000000184, 0x2800000000000000),
  (784, 0x8000000000000000000000000000000000000, 0x100000000),
  (785, 0x400000000000000, 0x4010000000000010001),
  (796, 0x42000000400000000000, 0x1800000000000000),
  (798, 0x94008000000000000000000, 0xa0000000000000000000),
  (799, 0x94008000000000000000000, 0xa0000000000000000000),
  (800, 0x82800000020000000000000, 0x1200000000000000),
  (803, 0x90800000000000000000000, 0x2010000),
  (804, 0x8011000100000000, 0x208000000000),
  (243, 0x2000200, 0x4010000000000010001),
  (579, 0x90800000000000000000000, 0x201000000000000),
  (174, 0x1c000000000000000000000, 0xa0000000000000000000),
  (210, 0x80009004000000000000, 0x8810000000000000000),
  (247, 0x8182410b006084000000024, 0xa10000000000410000),
  (374, 0x90800000000000000000006, 0x4010000),
  (141, 0x284, 0x201000000000),
  (241, 0xc4000001101882506004324, 0x880008000110000),
  (539, 0x60000402000060042c4, 0x20000000101000000000),
  (151, 0x1000000000001046, 0x2101000000000000),
  (152, 0x1100000000001144, 0x2000000000000000),
  (398, 0x8210208006002480, 0x0),
  (400, 0x104, 0x4010000),
  (548, 0x9031800100000000, 0x0),
  (551, 0x200000002002, 0x808000000000),
  (571, 0x200200003052, 0x802000000000),
  (578, 0x1000000000001104, 0x401000000000000),
  (72, 0x1c0, 0xa00000000000),
  (584, 0x800000000001a4, 0x2802000000000000),
  (558, 0x4210800000000870, 0x208000004000),
  (140, 0x94000000000000000000000, 0x2200000000000000),
  (76, 0x2000000024200000, 0x110000000000000),
  (283, 0x7021200100000000, 0x0),
  (585, 0x3021200106000296, 0x400),
  (596, 0x6002422803000000000, 0x32a000),
  (609, 0x2000000803100000000, 0x4000000000000308401),
  (540, 0x83d4, 0x200000000000),
  (615, 0x1100000000001100, 0x3000000000),
  (630, 0x1080100, 0x401000000000000),
  (684, 0x1800100008194, 0x500200000000000),
  (712, 0x1800100000184, 0x500200000000000),
  (805, 0x184, 0x201000000000),
  (806, 0x8810, 0x20800000),
  (807, 0x6008810, 0x100020000000),
  (808, 0x6008810, 0x100020000000),
  (43, 0x1c0, 0xa0000000),
  (492, 0x20002002, 0x80800000),
  (444, 0x82100000020001c0, 0x20800000),
  (693, 0x900, 0x2010000),
  (766, 0x104, 0x401000000000000),
  (257, 0x820, 0x1200000000000000),
  (767, 0x4210000006000c60, 0x20800000),
  (49, 0x43900000060009f4, 0x20014000),
  (453, 0x6021200100001042, 0x0),
  (449, 0x4c0000006800284, 0x20000000),
  (810, 0xc40000004000000, 0x20040000),
  (120, 0xc400000060003d6, 0x5000000020000000),
  (497, 0xc20001000004212, 0x0),
  (814, 0x42000000c2800a4, 0x3000000000000000),
  (816, 0x1280132, 0x1400000000000000),
  (815, 0x940000000000000000002b6, 0x1000000000010101),
  (608, 0x90800000000000000000000, 0x2010000000000000000),
  (818, 0x94000000000082000000000, 0x2010000000000000401),
  (823, 0x94000000000000000000000, 0x221000000000000),
  (0, 0x1000000f6, 0x220000000000000000010001),
  (77, 0x8000004180, 0x800200000000),
  (178, 0x1c0, 0xa000000000000000),
  (187, 0x810, 0x108000000000),
  (197, 0x9201800106000936, 0x10000),
  (45, 0x810, 0x10800000),
  (202, 0x11001100110000000, 0x2000000000000000200),
  (142, 0x20000000200200000000, 0xc0000000000000000000),
  (165, 0x20012000200124000104, 0x0),
  (37, 0x10400000030406d4, 0x200404000000),
  (228, 0x30000000020002f6, 0x200000000010101),
  (223, 0x200132000001060009f6, 0x2000000000000010200),
  (94, 0x4180, 0x8002000000000000),
  (315, 0x1100000000005144, 0x200000000000000),
  (256, 0x100000000004180, 0x802000000000000),
  (405, 0x24002402000006000206, 0x10000000000110000),
  (468, 0x81000000ad4, 0x300000000000),
  (480, 0x3101200100001146, 0x200000000000000),
  (483, 0x1000004212, 0x800000000000),
  (501, 0x24000000200202000202, 0x10000000000010000),
  (506, 0x3001200106000296, 0x300000000000400),
  (509, 0x4180, 0x800200000000),
  (139, 0x20003002000000000000, 0x40200000000000000000),
  (159, 0x30010001060003d6, 0x200000000004400),
  (156, 0xa2000000240083d4, 0x4000000000000),
  (254, 0x100100010d2807a2, 0x0),
  (150, 0x2419b6, 0x10000),
  (27, 0x850, 0x20040000),
  (201, 0x821001c4, 0x200000000000),
  (303, 0x40184, 0x20100000),
  (182, 0xb400000310120010e0449d6, 0x200100000a10000),
  (455, 0x30212001240041d2, 0x100000000000000),
  (469, 0x1000000850, 0x200400000000),
  (514, 0x20002002200324000104, 0x30000),
  (516, 0x200000080b100000000, 0x2000000000000030a401),
  (519, 0xc4002003002a0b100000000, 0x72a401),
  (155, 0x1000000a100000000, 0x20100000000000300000),
  (418, 0x281900140a100000000, 0x0),
  (533, 0x30012001240041d2, 0x300000000000000),
  (597, 0x840000014030084400041e6, 0x4000000401),
  (196, 0x3001200106009956, 0x200000000000000),
  (439, 0x6000000008200000000, 0x820000),
  (336, 0x200b005609106004d96, 0x400006000810000),
  (326, 0x10000001100008406000df6, 0x400000000014000),
  (408, 0x200020032012081160049f6, 0x400100000810000),
  (431, 0x3006000010020850, 0x0),
  (143, 0x200b2112081000000f2, 0x4400100000804000),
  (419, 0x200000052, 0x902000000000),
  (544, 0x90000000100000009000184, 0x2000000000000000),
  (569, 0x1200000052, 0x800000000000),
  (386, 0x9004000000000004, 0x4400),
  (603, 0x10000000000052, 0x4020000000000000),
  (227, 0x2000000c204000002000940, 0x800000030000),
  (380, 0x2000000d2040020060009e4, 0x800000010000),
  (435, 0x850, 0x2004000000000000),
  (149, 0xc000000000124, 0x2000000000000),
  (184, 0x2000000c200000006000940, 0xc00000210000),
  (284, 0x180000000000180, 0x80030000),
  (458, 0x800098000800, 0x400000004400),
  (237, 0x10801c0, 0x8002000000000000),
  (246, 0x60000010d0803d6, 0x9000000000000400),
  (252, 0x85000000000000008000000, 0x22040000),
  (489, 0x200000000000284, 0x2010000000000000),
  (456, 0x8210000000000000020009d4, 0x20000000),
  (472, 0x31812001000001c4, 0x200000000000000),
  (500, 0x12000000000052, 0x200000000000000),
  (515, 0x70812001000001c4, 0x200000000000000),
  (207, 0x3001000000000000, 0x2000000000000003201),
  (546, 0x940, 0x2200000000000000),
  (344, 0x21412081260043d4, 0x2100000000000),
  (556, 0x8810000080000000000001c0, 0x2200000000000000),
  (570, 0x184, 0x20100000),
  (592, 0x8a10000000000000000001c4, 0x20010000),
  (518, 0x82006000206, 0x1110000),
  (342, 0x180000001c4, 0x200000000000),
  (294, 0x81004000216, 0x201018000),
  (136, 0x20202029000000000000, 0x2000000000000000000),
  (532, 0x2002422803100000000, 0x32a401),
  (48, 0x900100000000, 0x608000000000000),
  (339, 0x1002040294, 0x20000000),
  (310, 0x2000800170082010, 0x400008000000000),
  (427, 0x90009000000, 0x2200000000000000),
  (35, 0x3000180109000900, 0x210000000200000000000000),
  (180, 0x2000206, 0x8010000),
  (464, 0x20202000202124000104, 0x401),
  (4, 0xe200ab0, 0x100200080400),
  (505, 0x8210000000000000020001c4, 0x20000000),
  (258, 0x80088100284, 0x504000000000),
  (599, 0x200000000000212, 0x120000000000000),
  (416, 0x200000000000206, 0x4800000000000000),
  (601, 0x2640200105400356, 0x20050000),
  (602, 0x206, 0x480000000000),
  (607, 0xd480306, 0x400000020400),
  (611, 0x2200600100000206, 0x800000000000000),
  (371, 0x60000000600302000202, 0x10401),
  (163, 0x8d60600302000202, 0x2000000000000014c01),
  (179, 0xc000000086000000000, 0x2000000000000000000),
  (172, 0x3001000000000000, 0xa000000000000000000),
  (173, 0x800100008001000002000200, 0x4000000000000018401),
  (218, 0x4003001086000000000, 0x2000000000000000000),
  (278, 0x80000000ad4, 0x101000000000500000000000),
  (320, 0x14000001140000000000140, 0x80000000000000000000800),
  (393, 0x10001000001c4, 0x500200000000000),
  (484, 0x42000000000042, 0xc00000000000),
  (434, 0x10400001104000000000104, 0x80000000000000000000800),
  (261, 0x410000004148000001008164, 0x0),
  (300, 0x6000000008200000000, 0x820000),
  (18, 0x2000212, 0x1200000),
  (289, 0xc000000401000000000000, 0x8208000000000401),
  (409, 0x1001100100000000, 0x4000000000000001401),
  (194, 0x4002600200000000000, 0x22000000),
  (230, 0xc6000000c000000, 0x2000000),
  (425, 0xc100003041000000002002, 0x80000000800000000000800),
  (82, 0x200000000000206, 0x801000000000000),
  (368, 0x2020, 0x240000000000000),
  (204, 0x2020, 0x1300000000000000),
  (73, 0x1c000000100880088000000, 0x2200000000000000),
  (158, 0x4002420, 0x2400000),
  (160, 0x2020, 0x240000000000000),
  (317, 0x20088108c002614, 0x400004000800000),
  (57, 0x850, 0x200400000000),
  (263, 0x80000009f4, 0x200200000000),
  (221, 0x30216011020009f4, 0x20800000),
  (23, 0x100000000000900, 0x201000000000000),
  (186, 0x8204000000000000020009d0, 0x20000000),
  (16, 0x10000900020006f6, 0x10101),
  (154, 0x9f6, 0x204000000000200000000000),
  (153, 0x10001042000000000000, 0x200000000000620000),
  (41, 0x4280, 0x180000000000),
  (157, 0x30010001061003d6, 0x100000010000),
  (190, 0x1042085000000000, 0x200000000000721800),
  (211, 0x1140000001080140, 0x40800),
  (215, 0x400080006000206, 0x1000000010000),
  (222, 0xa80009080230, 0x108200000100),
  (231, 0x206, 0x801000000000000),
  (84, 0x100000009080606, 0x1000000000000),
  (236, 0x3001a80109080230, 0x8200000100),
  (42, 0x82020, 0x2400000),
  (244, 0x10803d2, 0x102000000000),
  (249, 0x212, 0x120000000000000),
  (192, 0x995180010e0043d6, 0x800),
  (242, 0x820400000000000002000000, 0x40400000),
  (79, 0x252, 0x2101000000000000),
  (21, 0xb20, 0x1000000000010000),
  (134, 0x22012001010803d2, 0x1800000000000800),
  (267, 0x2221200100000252, 0x1500000000000800),
  (122, 0x800000009080000, 0x1201000000000000),
  (111, 0x1080100, 0x3200000000000000),
  (104, 0x1400000010801c0, 0x1000000000000000),
  (97, 0x8204000080000000040003f6, 0x3000000002010800),
  (44, 0x80008000af4, 0x3000000000000000),
  (110, 0x9080000, 0x3200000000000000),
  (100, 0x200000000000284, 0x2800000000000000),
  (1, 0x1000000f6, 0x200000000000000000010001),
  (5, 0x200000003001080136000bd6, 0x100000000100000000000400),
  (20, 0x88040000b04788b100000284, 0x100000000000200000729c01),
  (14, 0x30014001060003d6, 0x200000000000400),
  (33, 0x300008010e2003d6, 0x200000200010400),
  (80, 0x200b043208324000104, 0x831401),
  (47, 0x11008005410049f6, 0xa00200000000000),
  (69, 0x30012001260249d2, 0xa00000000000000),
  (86, 0x820400000000000006000006, 0x8010000),
  (91, 0x300120016f0009f6, 0xa00080000014000),
  (92, 0x2000000030010001110001c4, 0x100000000200202000004401),
  (109, 0x20000000380100002f0009f4, 0x200080000000001),
  (11, 0xa2040000300000012e0009f6, 0x200000000010201),
  (88, 0x82000000320108012e0009f6, 0x400000000010000),
  (125, 0x1100000001080140, 0x200000000040800),
  (126, 0x300000010d0803d6, 0x200000000040800),
  (25, 0x4000000003d4, 0x200000000400),
  (103, 0x6200600000000200, 0x4000000000022000400),
  (90, 0x900, 0x201000000000000),
  (34, 0x30010001060003d6, 0x200080000000400),
  (24, 0x22000000300108012e004bf6, 0xa00000000010401),
  (50, 0x20000000300100016f000df6, 0x600080000610201),
  (66, 0x80000000a4, 0x1400000000101000000000),
  (81, 0x30012001260249d2, 0x200000000000000),
  (83, 0x30012001260609f6, 0x200000000080000),
  (105, 0x601f6, 0x80080000),
  (114, 0x30012001260609f6, 0x200000000080000),
  (118, 0x820409d0, 0x200000000000),
  (31, 0x8080930, 0x0),
  (46, 0x8200000032010001060009f6, 0x400080000090000),
  (53, 0x60001c0, 0x800080090000),
  (12, 0xa200000010000001040009f6, 0x400000000000000010001),
  (29, 0x31012881ae0043d6, 0x200100000082c01),
  (67, 0x20000000300188b13e0003c6, 0x100400000000600000308c01),
  (32, 0x30012001010803d6, 0x200000000000800),
  (36, 0x300008010e0003d6, 0x200000001010400),
  (68, 0x300100010e0803d6, 0x200000000010c00),
  (71, 0x400000286, 0x80000000000),
  (58, 0x320100010d0803f6, 0x2040c00),
  (59, 0x100100010d0807e2, 0x2000800),
  (63, 0x300100010d0803f6, 0x2040c00),
  (74, 0x1000000001080140, 0x2200000000040800),
  (2, 0xa240000010000001040001f6, 0x10001),
  (3, 0x80000008820, 0x400200000000),
  (13, 0x6011400100000184, 0x0),
  (17, 0x63900001260009f6, 0x1000c00000014201),
  (22, 0x18088000e0009a0, 0x400000014000),
  (6, 0x63908001260009f6, 0x1000480000014201),
  (10, 0x200000000000001040009f6, 0x1000000000010001),
  (15, 0x282800010e0003f6, 0x1200000000010c00),
  (51, 0x8021000100000000, 0x400200000000),
  (30, 0x892900010e000332, 0x81200000000),
  (7, 0x8040000000000001060003f6, 0x1000000000010801),
  (8, 0x200000010d0803d6, 0x1200000002000800)
]

private def stream1_0 : List Nat := [
  0x1d238da43d7000ef2300c51e29f0690f64ee234479ba7a0001cbb988231a15f4617bcdd237969056315d23a876b0ce33be22eaf84134538aa0ca2834018a001cc22b6410ea043a4000e586289910a278d88c5000316293a150c314003a876a8b1ebba1000e6115bdb5c218c1c9d450c001cb3977901f43bc52336e64cc88a0feb3a123e104cb011616d2c018de58332f8d002bc3318a36e1098850c39dcf8e94c431400397730af8b74204b0e920910f7a0e854300072ce5dcc4758f601a3f01703206ca841879512a2744b7ff205431b45ea0485f01124adccbc1968e2f10968516420e01da1f03e5385f0007311fe0c3b287cdcd8fc81022ffa0cbb0354c8215bc18be1f20c00073120a23b7363f20408bfe832ec0d522d6401f01ec18830001cb0845a310e24423904001cb397731200aeb1f04d064fe3060f8238d41a3103204003961082304e9ad900001cbb9812b05e239bc350ec1da8115eadcc3cc47,
  0x746001cb15c2d20ad0ea9a0722644f2e03520c83c9f4746001cb397730570b4b1e7508ade59da058b8caaae0022098432c17ec1a58ea9a000e59cbb98532f31ee3a8390fd115813028f2c9795c3b49d41608a5c0a60003967a00189b01703206ca845d26c001cb3977310455f1360de1b5dec3d8331c42c320810ee4b0ab22980440996036265e1cb7103a1402eb6f4621cc9b0008c2f7a3846f534a649b298056cfc798db4f84d8003977bce91da97556514e0403267cd00790f81a4f553bc43534001cb09910a278d8a99000e5e292980564d9e43b57c45d6044538facf81908f682f547c13600059c1682c6825a87c0db444a60003978a40ade43a8760ed5da3e2458f5d131757acf56040630f314e3e9a7064234f43411f036e108d27464d82bc3b534a654c0b226c00236c51842001cb398791149d73db456235eb3d587418e124083acde1bb0327af1b0f43410be16c7c0d22f415e1da9a4a83ade4000,
  0x4ea0ae351da2d08d47c92d43e36c00397730c78faba80a8192041768f0040393c01b6001cb3977304d9e52ca00c36c0b8190365423a3ff89cbd4da399744330353b274adc58f8120bb064ae9b332e1cc2836f03a724a4c08198001cb472534044ae8ba89c09943a204443306600072ce5e08b72138260493a5370048448db33a1b5dec3d35a7f20c87357e7dc1c8db000e585d4077571119fb361983201fc6a436580ae8311b60005d0db4fa2e800397730fe602bbc6e4c7078bbd4fa3d8693a53369e0392ca000e59cbb9826ca600337202e0640d950534eca1f37363f06638858641021e0c2b29317c3e09411cfd4fb95903a4d8004728e6a680039672ee61de3726383c5dea7c1b63d8692984eee8c099c8534059f014828c0c4164657c476915bcb530001cb4685342644289e3521e63b99c0a814c3ac79534001cbb98798ea2353dc0a21519fa9a3b48b40982c0eeb294d00072ce8c0a01629054ca802c,
  0x4b03b8560b23b4435a4140204510a093e4d4a7c5793e000da1b314028000034bab528001d44558669400039672ee607b0f858c8ae023cb8a8f2427378308f5dd08ff2569608490d5209405e8ac52a4ac003974a04bd4a28f17a9400039773109116378278f2c31bd72f90cc2bb76311081d092f4b0a590b90f756001cbb987ae36d2c0ee164d212b10215e9a9d08007bb0486d80072ee615f372822f7a30b748c4331f0bb974919c66000533045d0c624570221d0cc0002f8660db746f28033ab7882f80039673005c0c81b894541ffc4e369204088126e6f101c03b2d4f100047e756001cb3f950e211fd199746001cb0db77aa1c0347e02e0640dc182a036c00397730ef1df31c50e001cb0db00d1f80b819037060a80db000e5dcc2be822dc84809b1071f09b00072ce5dcc3bc77d1198e0f11092004e88c4fc670d647712a36c0a1c80a613cc6c7602236c004681b6265dfc788f51e46d80072ee606d82d,
  0x1e43e86f27c5de9f87c3d41286814f80072ee6234320456f85dcbb77963e8ed02c4d41fa01bad45a1d0478630d2a00ea0bd1789f9f20b9172001cb1ed7a8a00cc8bb8529a8003962565e4d91ac0fe4ac003961146c0dc87f2f2001cc12b5825acb21410560e4a24020e81de01be28100c63192b000e583c88a34869c41074288160332e5868510003977308adfabcb0d2590c605e3a302018c572880014c9408042283cbd52830cc334345ca50400397730dcd15bcb0d2630ed19132a179f684e8085e4a0800256044083eb750ecddac3335262cc10790fa1a63b92b000e5dcc1405330083c92b3b4f2d1622b7504ac003961140b4161997e01fc099fb2564ac000747ac1de11c03280001cb3977302283cbd6336665673710fef84132502d88adbb456058f2e023408a8a507c12b7921389d378450755eb9404b0acc8492f52085c5e92b000e5dcc3e87ae9609790921e4f94829617a5000039773036c0bbd7,
  0x6cc001cb3977303305c81402c51a32c67456f2ced3cd08252232320256040c606345a2783e9ec172001cbb988d02e58e12b5d21f43cc772dcb04b216b0a61641c976676188321002fa2e4000110205b9d44337545f0c10632dc001cbb98456f2c34bb70c71d8ea45b31e5b8e401d27b13da116e000e59cc26a2d6b04b20395d2ea1da3cc3482157480072ee6115bcb0d2768c631d0bc278e8bcc8100c5fa2c20a4dc4453f11c4399e9ae9000fd4080993529a800397730a65e63a87b88ace43cb7e404c0a1da4500b1f78e27a6399748727acb7c9580072ee6095b736902e53531f53eea219866868768e402d02672e2cbe1172001cbb98456c81e58693b48b43e1b911e8e21a85e53e001353a8866a7d3500072ee6115b20796f85dc3b93b43e9353cd4d4001cbb98020045f5ba8866ed4c597d304199dc1da868f34e4340027161a4000172ea219a9f0fcbbd9f3e177319c5c8001bc3c93f2ef000db1f0b3e,
  0x4a8a7089a68000e59cbbbc6cc2e602bca7f2dc9e63687502be3401402c5185c80072ee623531c3d87d40b3e115e9a96096b2c8b08130323b6dd5e722434cfd9fdb1d15e001cc1004ba1442e1372ec8903224e68c3b521a9e1dc43d37a24000e5dcc18c3227683105a49cd1876a434803b887a6f4ba000819024d23b877a4e49c001cbb987961a4c631d3b6179fb1a64d03887334348643877a5d3b6001cbb4b21c43c852594d03bd3400072ee61ee3f4390fdc09bf62d2698d282612c5b16bb74058f74bb2c20c81695e85d742631e5bce48ad11a310e15e96d218ee15e0008190248a9a477245000e59cbb987a6f2c2e37579c5be15059490af5d085d7ba001e9bc879cf4c000e279cf38003987e41a41901f790795630e61c4e8521a4916e2e1313d300109c748e34de974873c8000eae138e91c639d313b3000394730e24c490de7bab00040484344742001cdadf6d80004588934eda000397730ef63031c,
  0x795114da2f56e2e961e0111f41743d9b32bacf5fb02624e3ed8b4250760745e20a24e001cb39864102215bc129317c470940f87ddfa81d2b2f08004748bad2c0039672ee621ec116e50643786d8bc69006347640ee60414c2c204c088fa6e26c59e9390f9088ce80072ce5dd287a1240300919d35a7f1e52bf0e60e41f9f9018001cb397730c80d23b9810b00a60112c10e4d899703a1f0281f77848c439b47000e594301903605e39150534f2a3a44e7fe6d0089b32bafd8133a77b8d0c1101d3f2a1800396548a882d343000e5dcc37257d0454309c7942484c1b8374224094447b8a9409b71272fce11286000e62383de8c31be29343750191d71d911aa1a1207350c001cbb478df149d13b05645d47d4088a613d9f032532ed114a2c5c0235a18ea1c89892fa61162d0c003988a4e91eda2b0c6a65eac3a3a9021a1b76538d1c00397064d007d8f84440e415abf6f018deba68686000720eb68ea7000398,
  0x72afc9380072ce5dcc22944c6902eb718507e4f79f70560b43ec8066c768798fd4e84b50f8c71b2a0c5c80072ce5dcc1277782e5b320a6e4c70789827f2f29b43cc7502b00a0163d851a350b7000e5dcc4686391a8f61f57c22dd352c12d65916128604c0c98e9db7ecf39ba9a62009742e13749cd1876a4351c3b85626f158001cc0540c85d94300072ce5dcc3dc390fd0099696d80993f96c34a698160965aedd1eeac22ec1683213530e174c63a17964dde724848ad11a311321c2dd46a5b4862cc5b8000e4fd97299b6ee1647b13d6e89d04b1254f69fc5da7f000e59cbb984f83d8692773040500b1487c0518160328ca769f13cb456608002865d21e43ea7e8ee4009e13d3048ae19982000e5dcc2998d0f31d43dc456721e58133b45a4161555c00941308a7ec8b5a113d50c001e840541400078a7c1ec3493b88d11e6e8ce80072ce5dcc00650cef61f37333a0640d81763e5420cc71697179e13ff,
  0x810960e90b416017929a2915c23447a7217c001cbb985328b1e59da0580b5bc0b974f008469403642e4003967301e4451797acf55f81ed3322f809be10fedc56db4004ca51282c6767010272293aa2e45c800730b04a08be000e5dcc0f80140422a3d709c9605c90d25eacdf3a951b62e40039727c85d4b25921e2e40039617c2dc5cbbc03206c0b8062a1061e23ca16e001cb3977302e58e372900231de89d108018ce1ac7471ec4ac771e29f90513d1bc2f5df9ef4180505c8000e508d3ba282648280047977f1e8f780072ce5dcc08312026cd19ae00cafa089361722603d87a794ef61e9273f87de0c81185117a25371056b55bc0523905d60e85d5e2170ed3ec73a3a12024321e4345926b172001cb3977304d9e50980f61e85c9273b6ea2143715b6148049c82ea2742eb1f742bc60c85a83a921ceb4568844c5c8003de7e6351db00027214039013045b8939670ce87e809000e5dcc4803f8c7cfbc19,
  0x22c4ac0818c0c68b44f07d3d8100003977311a05cb1c22c4ad7487d0f31dcb72c12c85ae348391aacec5c8001e26094c1160006748b0b9172000bc94443e0006611622c001cbb98750ed61a17c3b45d172b6b0c407c3f0136ee72cb482642e001cbb98640ee6043e186d050e91cb24a7bc002884ee3c8d900072ee6115b20470ee60405e3a45040046b86d1688b00011e229d6c022881dc5f0007303106a8b922cd205f13e5825acb2039283008a20770e8a10dc07f172001cb1ac3641fca20002f2510a080011e264453a727c001cc3486e64580039826aea115bcb322044083eb17c001cbb981724d5d43dc7e88ace405e0268a04688f5ceb7deb0b9000e59cc0b96e62f9ea11611e4f84a0db35cb716bb1f1040acd2a9f8cef89f08318b22e40007e1b6694410db000e5dd6aef866cf9dcbe13964f80039621a36cd8116000208401b821a001cb2843321f86d80072ee61163cb3b40b5bc3d71f4d919f116,
  0x642f5d163d687418e041d44525b81908d0ae7a0fd935876950750e447ed15308b11d4001cb3972fe5e82d96e00017ddac706ec0ae36135000e5d739700ae4ac0002d05659c8b00072ef79d23d576aac8bac088a6cf8190f86803540039672ee61dec3e0da1be1ec198bcd1d903b98105855914c02204cb03dc3630e5b881d4621cc2eb1619e001cb3977302604e092794e94dc00c024226223d97b8a94b80136e2b6c2e8ac3a8074ae96d0591a8579397e6ce47d8ac000cfda08fb15e001cbc19872afd1502607e0e49313542283c678ac000e59cc06d77a6918f80c83203000396730d98203a377d11943c7b13b200460841e31dcd619c4fc2549a20a77f1e23d1923106502e81131e10000397081015fcb68794dc9e63a81731a2350c515e3c456040000e61609912ec14066000678b286280072c0500b1ec28d1a85c80072e1006637218a1000039672ee605c81402c51a32c67456f2ced041080c8233148,
  0x72ce5dd30b7080ef00c817036018a80ac696161e53ff89c6d0cf2f576a2ca390113665743982674e59dee34303e074fc840000e59cbb980d41add92f587edc58f85d0230658315d32e1cc2831603a724a4c08164001cc29a77b0b5b9b1f8331c42c3c20b00020c3c47942b00039672ee602000657cdca088ac1064d84809b346260493ca0f433c93bbd0230f4fbbb08330a168b7122c7d9bc0527e87220e85d5e2170ed3ec73a3a20e259166fa459270080001cb3978f8260493ca0f433c93a264520480885e0bab0179371326ee614130252ccd0e1f71fa3cc3ea785063646780072ce5dcc1db850b6d68b710a4fd0e405d742bc42d0c6206391cfa6c48e44c6780068ad10898c60002b067c707bd1863791618cdc46a8d05323a9bc0ac000e5dcc3a80a4f655f452456eb82f86487423573c0880c3400039711ef6e293b57c508cbabc38107e0d947d67c0c8683d41e4d013f0c61b6318003987ab1486aa99,
  0x1d5139ffaf50be8b04c8853e236c003981382484c4103f41381c1d41d4001cbb98880180c500e882764a696803f0c8e9c2e27c0ccfd8db000e59cbb9832cdc95f3d286e1440a81a030248272ab28c551e881f31cb00070d5000e5dcc0d0822dc95f3be0340605644d1a0001cb3977300640b81b1a0dcd608d99002104e88c024b3c6ac4d89cbd4f8ba2135058da2d001c0e16116806834000397730354cb2f50a0e89e022d82c13cf91d403a0f01c94e1aa0003843f1b2001cb397136242249af780039d118a1aa001cb397730054a79460760e00e8d0898ef8c69946e8c14314179002320dbaa1a0001cb3977302de26c4e7fec14cf2f59002104e85f0247c9b6acc5701a84c8720f66d11cb2103e33c94b2f65a3f46800066c3cd3992d2588793c0f519e001cbb98158c144608413a6797a9f27441aa21c4816e001cb39773020c4d89089268cd780e314e894e22809e8b43e07d6ac67c3c35864247456000,
  0x58a7b80003903a5348900072ce5c0a94f28c0e00e83b3ae7282b05719f10c830841142744cacf35e7cc0718a60ebeddf09b1bc3f07a32d4404a4830000c43406f3a245a3cc7812173c3780003d06c0dd3ba7e2444b069a0f4ea8846f0d1220d69af1121bc000809055204400039672ee61829b5612ef84d8831108fcf719c20c4403b25b64247483000730d5dab0eb47e000831106b483c000f31fa9d10500066c3cd39a772587c400130252a0868000636c644f8cf000e59cbb98899135ffb0589c6797a8841b32004eb190ece88f70128866d11c9a35a00383d832070b118b94e0680746792965ecb47e87b000e59cbb98738e0627840008014cb1780a2140680d503206c0b8db02a53c1d8383227ae1f8d90dec142000072f1003018a01c6b2219b71324f8452353d6001cbb983d67edcd2f560a1e4d600026ce649a98287e1a8c88004588982f98200022c3d1eb26c0004989a3f64d400397730dcc6c8db,
  0x1ba001cbb9889c5e0cb3070a003990ac2882108b423a000e59cc23a4bb10d8cb1a07653d5a16309e0cc6e9490c007ce98dd000e58d1ad00fa0ec893755a40492e80072ee6042a3a32c1fd8380e882764b414d03ec8e193210761820bab441e13d1d00072ce5dcc25d32c9411d31a07653d5a1630665240f9d36f01800730b6ec3ed0a23a000e59cc4430e022929ba70710c1bf94f5680380d82609ec30d315a0241f5bba5d0005a0a6ad303e0cd91a530009f53e27a1a8940002164368510e8c74280009812c07a0910b216000484780f342a854001302580f41227a42c35a16243000e59cbb986fe05402978568b416784e0f26643987463683cd402611aadd2032c1e03d13e27e1ba34c6fa1b1ba000909292549e52000061ac2c0920f000e5dcc0d987ec14379a10001ed0790687f0fa248d90d46843d80072ce6160b731082324009d59e048f71f307a0d0b420f000e588914f2c60981203329a56c0f80e,
  0xbe16cc52ad6da038adab08825280e81e2d008d540566e01fd7ab057ff03cda80072ce5dcc1c438a180c500e2b6eea2094a03a0e8b41c22bc158dab116eb0f80918d6101383831a2bc001cb8dd6dcbd411bbe558048da800118220439b51ba001cb397730e0825817036064d09cf0b61ec6eb056e70400a94629e0ec0e8386ea7298d1d824110c2b85636abe0dbb2201c9b110a0e1e89f13b9304e0b30d30820f60003e07e5b8cd87da70000e59db034024565360006ee04937bb61e88391080072c3740a94629e0ec1c1ca6eac68ec1208862284ca6c64607d070cd4f89dc640d34ea9d07a87d34c374000cd1b49d46680001c3d13b9a64f83206987d0f29d11000043c49894a0e41c0011021e4423590f0004fc9f07f26f0004847812041c48000397821139ba239368bd535a6c0008551d25d1ea9d53c12c4d600110a201f6974001302524993c20e1ea8e800397730b050a8dd820ffe272f5632e884ca3a,
  0xf01d4f186e000e5c071813141544d03d04c700e304f134001cb3980dc700279c6090dccec96829a0cc0fb7810a26567b6d5a01e4cc8753502344d22b13824c563264048046a09a000e5dcc0710b8014bc0930a0268562024023607a0d485e2680012c2607f8560001343d100b2e1904a4ff09a0002687e32e2524a94489a000f1dd0129134001c28f01e6384723621260002182434310116093134770fd3ff1381b80039672e17c2d98a55a0381215b08a001cb83e08a17c3718a8820381f000622714af1a108a1140039672ee602f85b39adb43737360a08c1a86d3227ac3700010a1b8f11823ca1fdff9e408a090f586e000e59cb83e1ba03a208ac0be16d7ab6d1060f800397730714af04208a5a0d084916ec15df44d1582b00039613a210463133e4670278540ed10d148b7000e5dcc0dd3026283005f3887142103e08a5a0e11a109215d89bf613e2757c37460a1385bc1007c001cb3977301182395e,
  0x4007c0d0342ce0a0d0c404582484b9e1068000e34760ae049b830c1241fc4a1f3068001cb0dd106b3c0d00072ce5dcc1475565500f81e2ac03a18b700ac638270188500d4a79d305e17ce2818000e5dcc41057cc25bb40e06817d69c0d38a2283c82f3d2060003960300540d1471ab044aa01f1062422695635e0380a80072e1edbfb8407c0b81504538a17c2d98a37e3d0070db0860904d1ac8866dc450705ea4f81f00073056c6d82356e5a1b986e8643aa189e43f61c06d8000740d4b295b000e58780dd106bc07a00072ee617ab051183c000396106240d78e1000e5dcc09a3587903787060a36c0039672e4d89aaf55e08983689a0005a0a681e0dc0001802d2d01140039672ee60da83e076568a789a08a1b8640dd046b3c4188460a0f8003967305a1b9833118211678c8000e5c1ec4104c038c098a0aa700e304f134001cb09a2b7104218240dc6846d86045809ce9b0e37a56421056024bb83d1a2,
  0x730dcdde897134db5568838107901d8332c6354003960540b8229bf629020429e45e02304d000794899b407a12e001cbb9857cdc9d337f068550a3aab03e0781f07005e055e585f0b674e070f406a790aa81231225c2b834000e59cc3bd0da1bcd8afd3481f04b80079427190870000e58a814f0380f80039704e08ca62b27445802f8150340611622b7940d0003968c01b4378125a2ec41001c3820600002f0607140a80072ce5dcc0052f06582805107caf9b90156fee100c03428eaacaa01f03c558074310e071417837090f340d14f564582140600246398584e8200380039672e17c2dab281c3d01abd16ec6160804e0e0001cbb9804c0941196056417c301c438c0bc2781a31c63407012302c302bafe1241fc4a1f3068001cbb9803009c11960296ac82f86006803a1898e6e0b4c3104e1ba718143e102468185c101162704482085024d908ac0f08087a9005147fc96818000e5dcc196580604a6045,
  0x2424b109803000cd59892c3020007e0f31fa9f86a80072c141bf89a1aa56dd11493020840e8223acc5027bca13c8b44d000302c491584316e604003ca7fe7751609d302001870f02bc8b0428d5000e582f85b12e2695689a000e59cc018778e080c817036e9825b71820540e7b7313222a2185b804354b294d2d007c19b2164626c0c00072c0e01315d2c604819abc2ca001cb3977306580d36e292b3c2885f7441fd2983804c094b1ab403e13cfcb240ee35400396730dfc6a95b030dcddec0d2bcb3cce0f57f4181da07d44ab442783a568060003961141e4d215e0000b81504538a56c004083880cc1d9631ea001cb0150303d4118352a0060003967305240d1bf07c0801101f37c59c2783831adbe2e08f1ea001cb3a21b65240d03e04e5640c22b458f280c0008100dce20db000e582f85b796e55c68d572836dc62ad0465181f0d5000e581702a0606fc1a96a02460c2796e0aedc04687f5e236c00396,
  0x77b0f99031f7941180f02160e7100885e2d87001d14d000e59cb81403205dfe83e60e044ae82204cc860d41760c5a00039672edfc30312044081e51162bac1c08965000e620c84d7047181102103a180eabbd87c175901f788af29ffbf66086d00894d000c51893ca0c0001cb9976000443ab07068001cb3977305e0cb0500a20d00c30577a00e0406079617c2d8f05ea2283cbff352bb47a81230613c2bab456e0e00180074c0dcf20f5000e58303a60460d5bf9502b618000397730268cb3821ea180782f545857842860000e59bf84b03205dde3712a0264b296729a0cc0f96a64604a4009a000e59cb89a7040640b81b778e9825b712a0abca489911510c2db0746ab3dcc86010800cc2b2103e58cb40380060004b3a930a001cb398006dfc009590320495e1936160ed5a16303e604fb0ff20105da10d542800c00397730dfc2584c044074130010067e40cab43af05cc084f41ec186a8ff2008513f334,
  0x4364c0e6800710e28de80072ce5dbf9ac37a08c1b8352aa540080300c0c51d13ca5ea790438887866f20b9ac000e5dcc1bd6feed5903ca89cc1debb5663ed4c8d1bd000e5dbfb6a71a6297ab8c022ffcc484f36e790438887866f20b9bd000e601d8463a86dc0039736ac49d12f53582307a9ac000e5de53ff60ee64089b39001cdd39b5000e5dcc0975eac484645e3c813c1d8463a86b000397730ef61f178142dfdc238570ee29c59a263e078109a976a7199004f794ffd1bb077ec044d99a2000e5cc50113125b027820038704d480072c08c1b8352aa54c1f01003e0780a82a642f51e5196732f0c43c433f64344a1b1344001cb39773017dda85e4708f2218825b66c44a196000e5dcc0e36a6d58508a1000e15c4b863220009412427881c9200073006dd331f2f0001cb3972e0ba0ba85529ae981183706adfcaa95038854c0802a06017e1cbd40c065e1f057642a900f165000e5dcc1c929a5a1bf965,
  0xf252a1582e07638ca81d670a2b1c9bfe0b0e482c00038a5a8cb0102940018a32187c2d8003962360b81d8483825742f05d09e3a120a4256cdc60d8b61662b221b334ae3f5471ff25a2b00039720a17d800750e8c848280072ee620cc718bc4fc281976000d008011732669838887fe1e4d0094286c919004804e124ab94500117e15943000e5d7417506817c829c63885342413f000ee4219c505c0edfe9c16281743537120a001cbb9881059461c190a1178cb834020e64cd3ff0f2c801183706a5546180072c688d6019036ef1d3017704541c184b39edc6218bc2f113a0b8bd186001cc1f86400e1d845e023068de1e70e82f40039672ee604c88a33c8d583968744044a538b9006ccae99137a1f43b82670e68cd4321472764b38e32044142f0334d2dd5910ee22e4a53e8fa1fe8305d8bd1785094ea5d2865149f8c35402f0003696ce508a10001f03ec0ba222524c1cf27819a2f1041290003e07da22,
  0x225b0560007300a8171c40bc7541d01d2ce7180f0643b230c00396032e980d8177045405e84b0a2abcc805a17a001cb397730ba0b83f47fa1345603d810d0cec85a39e174db9ce2d40740815917a001cb3980b07240895d03a098ea1d90ba169578ac0006a8da07a7be160000c329a2f5bfb8428a1602a8ac2946fc2a80003206c0bb8274c6582584c6e25a20b3997fe228bc41717aee41e9d3834e88a18bd000e5cb82e809a5a0cb00072c524a582a29a0000f822352528003960920c0ac93f000e5dcc3a21584fe273ff794679838113661cd1c85e3885942331f158001cc3206250f850b8570ee29c593f380178279c438c1209f8000760e01d16703e078a50b627e001cbb982e05d57405527e5345605720ac1c089650be179801c00e80e01d23b472a922188e03ab842a80072c7100a8482b2594003977a81d4083002ee17c8280077a6d5890ac000e59cbbb908611c1e9bf16c5a5da905794e64cd2e8,
  0x72e0b81dbfd20a045830730ee7e4828003546d16c87a0f21cca1905000414a68ac3446a0e003b0700e8b381f03c048b48ac000e582e85e3880b82415938c04032193350001cb3b908611c1e9672be04816048076565fe8115b2b54d54430e6ffc3cb7185650c7199e70aca50043e25ccfd9d0fd3440009c93d674678003286524f4cd00072ce5dcc16a024f506199a0b4190c3b060ba1cc3ba37024001cbb983ae7082e85f6001d11b9f688621c57939672ce07d99a000e5dcc0ac77210c2383d3b21683219605c5a8083d4186c198f877158001cb2af0ba738db81d2d4ac408196000e59cbb988102b01b8351b608c2f05f2aa540e03000200a8180750e830ccba370c910c39aa45c207482800900ef4f28c3000e59cc1c91860f85601c0407002ebf228a710829773201180805c2d0db5de8846248a8f03ff11c6cc56000730c818f9852d0001cb3980b4190c3b6d022161e5085640514003fd1581600f021,
  0x9a0e0ec9b3000e61bf9c0070dc04908d6248e1de9ac000e58acaae03a6a80037f3800e01d16a352001cc320624ef4d400072c0640baaf0b0001cb39805c0ec2c14f020f641b959090098ea85d344abdb69870321b43f8646fec401b80072ce601b8333aa1782e9a22aedb4c38190da1fc418646fe8a81b8000b4170c81a2000e5957ab90b855c0039672e160ba8bd6fe7002f05d326169b686d0fe20d891ba13016000396730065d31d50bc174c9aaf0b42f4003960a4144c805a55edb40c86d0fe20dbfb123742602c00072edc82aba817adfdc20ac7b815028852020045801900b44142c1c604e120249570aa001cc0587941d4413207325782c0000460d4aa945000e582183d55e5a817105000e5dfa2e82e02b02c90538c514e24390bc040e00380745a85600072c0b81e0483801742f14532064c2e01030e5140039672ee61dc84308e0f6041052d4041ea19760c30c2e0730ee61cfb05d7fe8e082800,
  0x758b4cec00072ce601c02a3bedbcf815074c1784182664057442810022c30e700072c10c2383d773020a5ab66e26f0af9b513023c379c23ac178312bd03a738b502e090541682140fe20c79ad3340c2c453d41f8f05280771be9f86f80039c35c170486ff1fe371ce000e60d9a385a6228eb0000c41795e81d1aedfce29ce000e580bba65a0540e687f10685079a7c4a09e86b8822609d86b80072c0400896a6f00b81d8765a01fc419a0384001cb9d3315064089893780022f3b53a7064da80072ee61d40370860f6041ac29a148ba85d366b4d6d8861162291c037000e59cc09211a1fdb7a383460ec0e95e0f85a96a010366001cb2b6344190829870206b0003963660dcd60586fe6d17910d0fe20c36afc3ca7883203f38c0dc000980dec48da00072e148b81750ba6d1bf9ac352710320100be65cd600072c0640d81774ce09572a209a0e20d196368001cbb980b4170d117f0a45d42e9ac036e99c11d5,
  0x11e05cba98a09613808b826de760f203b02e001cb398744174e736f3688a01d81774c12cb51c9020074ae817000e59cb9b32ea6282584e022e08b288d5b60e0151c12ba0fcb280072ce61d105d2ca24046adb3740e0150103aa540ae827366001cb36f0760e0b52db0201fcd89a30f85940004308e0f6043b92966d4de05d366b6c4c08f3ac37c0039672e37cb2975314044c485309e06c1d0196dedfc4844311a700e0afc0ac1101016e5d86dcf09b10e6fd8f407a036001b886f13023db79d80760e0f22b62d406dde01774ce082bc1a7065b9c59e8644645ea2390ee4d12e9e24f89f46d01b0003e07da223c4000999344fc4d000480136f0cec00072ce88ec03a032dfcda1c00bc710171dc606784082d03486c5fb07a35036cb29650001b51610d3c2001cb083120b40ee00072ee61b886f13023cda1ce02ee995b167640760b5010900c8a2105f2dc65c2b9d8000dfcda1b40000b81d8333be7c1d307f,
  0x8481920c9b80e81d51d8c3366001cb398366dfcf4890886234dd2db020064eb039832574b0116065020e28602dcef61f057476064003986de78dde81b471065e51d65f6044f48004528a1e51e3000e5d5f9970780742f94c389020eb00072ea94b801d57e5b02c81e2564ac00397731045d3382096a94b804d3a80746f92b022b017d916772f29feb20732214af1b3000e59cbb9857e580ae9168101c11c032900a65913210bebdc3a12b7321fcaf12b000e5c4844311a6e8082bf5c24ac398df000e5d591758101382904b314e08089890a637c3788f61e0dc19037000e59cc0190640dc4808d370b6c1c95d5c20adfb1c51125b8f205777b0f91d8df0007600d8973c80dc0039877b0f91b81b000e58e0b6f22c234aeadb07e0640039706e06c6f817074065bfb842ca5d4c504e022dbce09891201101005336ee2cc89bd70e38c388973c805c003980e3181deb561c81c4003a20ba700b280072e59437898,
  0x7d827000396730008008058506b570b42822e983f8d463ea14f809925e94001000130f29b609213849cdd0af272fcd9c8fb04a001cbb98022040048642ee7642faba5ee07cab16104a0c87e898470dd84cae31371184e8d567e4e49eb421a87c0f935f1d83a20f427012001cbb9873e405e32483e4001c28f21c6391341f0000e59cc3a65c020c4dc46110690ce31f0fa1d4cf33f1fa8299d12e1fa001cbb98012148e411677207ce81da0b802400397730148ab1610460ca041c857c5a8d5c05124271e5098002c7d719d6106274460093d6cfc048001fa82a1312e3d6001cc3244701f44e89e3566ac0037f3ac040089eb38cee6041613ac001cbc190c8a18bb81b0be8a187aba80a249b80c61c639213c1e3d6001cb3f43ac574b041922c0ca0401b3688a0d98923ac001cb39812110c468df5b66e81101d0420980814f2a20b036ba6704750269e9000e59cb9b36fe65c2f85c6221b579ae60e61b400398,
  0x1d8001cb3976fe131d300b0220417d9a60a86882887d55e8cd5d46a1060b17180b000e59cbc807b8dc91cafa5f61dc3a3d6016bdc4505f35a1b43fad35a80e4058008100c99106d000e5dcc0190050a1b7890886234dc1ba0200943089c54a04c1037f2ca7041b06d2c0120251d48330e4cb85c3540b0a88265a622515bbd87c7f0128000a412dc1165382ee44e00072ee60baab27b26242984b06b022049d4708704101477160a4c89bd2dae1c198e30e27904b825000e5c2705d2ea06400428012001cbb9806eed42e8190a45c1529e96de074eb382028e99c184d0360255f96c2c015c0f83281076412b206ed2014cb220bebdc0108a2bcf543fc240e8be457939672ce07d802000e643a2f9004270620f31f8b8daf0ee1d69c52da621540080039f1c909e0f0c4000cfc9e939004008000af27a4e4010fb1e63f13e09c000e580107d34c68c7f87f6804bd428c4138e15ad35e21c3ac77271004001cfbc5
]

private def stream1_1 : List Nat := [
  0x886235b8afc374040760fd54a530a3c0806a756053b076a1583340b2dc751bf829382784b682d362b203980b00008009b7f3823f4003960c8168c38ec000e5c04b710de2622180b5645d4194081d8044083b03145a82a03935602c003977b8624c51d88323b07a9e4814e0a08b83576641c59e8322f511c8773544587e80d1d8001cb3980cc5741c9d92d44d12e9e24f89f46d1aa000e59cc01d2da07c7ea3701a4adea1391d66815e07f0b6bc4c8000730ebda60ae83e438842524cc3b89c80072cb90d787e104694958001d239c71a611d69592910e1d6001cb39773003493b233ca438b705b74c159789d90fe44da724f1d307d2880d000e61a6b4c1d249c0039672e264453233128da0116e0ee15cd6af40fe3f4003967301b51c16e5322282ba39804bd03b87f35a3b00039672ee61d1228470dfc4509974d00805aa503a3b0088105f668957af18d420d71ad506402c00397900afcb012b0c81b4c805f,
  0x3243ec1002222c5747d8002648adbf81382275ce78fb1f6001cb083136b983b1f93c1044990000208c515bd46fee0d6cba68227e43a0775ac0b1911ba70a3ed3e27d1fe3ec000fb1f086c990d22589ed3f4141b03ec0039873e405ed2472286e8003965e4bf03f8c7000e59cbb98022041d8024314b002f3b932618863b036e220c4d89077c110104285a0a95c582b05a538ed050356dfce31a80942498f99077a09000382706644deb871c8411a81ab000dfdc219164cc9498190000e5dcc06f13110dbb1b4705045d3383640264451a66181f44189b88cc906a82207ea94a638b29c644193332444b0982094eaa04638c7000e59cc1a20ac26221990012abc8b1562c2090118326405a95e09907218cd33240fa09000396320abc8b2d92c25584cc080467e0c8000320530b0820320001cbb988100d5901b413204d6caa528f1a8278513a0ae81303329c640003965e41fc419ba0ac001cb39773002db7890,
  0x3200015b01f136770b802b2da7e40f1750000fcb696006607d9181f000e581f826072c8ca894f0580fc00398532f5118083000e5dcc00910613c31aa503a58036c089006d1903a603a001cb397730af4c399703a16ca61470db02013c8064020c0039672e2497e37137018a1400c608afcc399754a16c10021026241bf9c50905ccd20833c20300007d0fc7dcb9800120fd839889462240003960fe690d887c124001cb39709ec115f98732e16c281737aa030468737ec6e04489228eb241300c000e6010021026dfce2a2b090ef61f31f124001cc00c040084098706fe7151584877b0f98f80c000e61c59472980a413826810764bab9b80a248061ab32003000396730c804f3bd0fb148ef9a434ee0c3f9915929403a1cd43e5d40039610626c484803481f0dc0887321d4b814705209de09682e6000110213f25c000397745178ba84f264001cb397344ea1ee0ec2e0a95ec98718e5cdf90590de26221977,
  0x14001cb3977305315294771702028026322eb16c3223f0764deb99066265c3ad60e8c84a20e46b0478790ee618698e687d4a06b43f8e4000e58fbb590fa698d187f1e43fd3aa782583c8003343e24c0790000420a4a38d7000e59cb82104469d6022b576dfdc1ba62ea028fcb2307e59c1982c01eb403fa5039ac2cd00420ee9dd3f0d3014000908f31e486d0992c01e001cb2997a87e0fb91f8100295e00f04c7353e04235ec344107e34a028000ff1f88750c92c0840002f2cd3ee1f9079b44f83fc7e21943a4b007800014098a983e058028003965321682db7f10659cfc1f70980cc160423a6b403f882340660d280a1ae7340787e4f89e8b0a0f1fe3f09821d014001cb975326ad9ea29904c47cfc1f72a60f8e5acd8100b03f20f3689f07f8fc42486492975000e147911f73e405b011f0003e1dcc08664488690c95008607f9b40007704dc803eee99bf81534e001cb86309e189528832ea080099e0,
  0x11c472c90de001cb0630bc7181495022c0f5bb1a8624ef412047592b1c3e03d0001dc351b959c1f02380072efe5e53683dab1d1a3f67f46944083d000e59cc1c001c118e23cb0c6178e302904253e3294829a0a81e81032a139fa2a7392dac3001706a1adde86a3720916707c01c001cb86e0940f4e01c406afc82738b6e2644deb871c410d893f979422cf52347ec0f40006a77a02ccfac70f810c000170c0dd9de82404ab34db06c07a0004707333e09400398016399abb59238090003977f2f29b423502e001cb3972b40a81715f2d27101abcb0c6178b21a8794fe5b4235468fc9fb3c934c0440700008e10c1e969018001cbb986a8d4c8e00b000ea219aa138b0d1e580a0000380185502e09405824264028d10ec1f631c4c01d006001cb3970181bc4c44303a640c3997312afc2d8d734e8adbfb8374c3900982258002a3884d014000052bb46220c0fb232e059c3b83305883c078424fc9dd3e0d3,
  0x464c503e06a5b63f0004680540b8b495f0740d4b58fb3c877c438fb000e5dcc3bd3f022c43b8570ee287d8fc040598e2811796dde1a07345e3ec0039712221d1a087000e5dcc0fc76a088b31c51e6f2e1c43447880cba22f0e84c58fa021f63fd710fb000e61c59e829c71c35b1f1f6cf9a00f81f80009993b4068887c0fb000805a01311e60009c13b266d8d110f81dc000278622e8390003967305f4bd17c0b6198c683d022118e286f0400e8222a96de0a44c1e677a79dea06b18e469ac3561d20f400397730d55a98e918e000488733d02600039622c574a80290de002342b50540e8b483d000e59cc00e0700ec1d1c42d45a4b3bcb03c5341e98c2f804037bf9794260e30292a0b1d674657f41a8391ed44e2040700072ee602c85700c64952052716644deb871c438c45b554b030c8b898000e60e03126ec6a0193bd04651445a38020e15c386f714e2d8aaa40e415d708240de001cbb981c438da988b,
  0x104fd8f51e536c1b07d800112dd81202536cb343f089000e5dcc3e17c6745b70806022258482404a6d96687e118000af08c77a79442880000e5dcc3a876b0cc1d31c05427842a992bcea91a17c1c819c000307c519c1183a000e5d1aa320f20a800397750ed6043b93a40380039672ee60063bc6fee10073a8866ed40b83d1c83ec2303a238244df3bd0140a8458350cee15c39f83ce261c50870e41adbbb8b3726c008810100c28b88661e70289d9381f8d4daa0e80140008d1186c43f00002003c714e1bcb0ce001cb067046514a79530200a80f0fc054001cc3203f021c8b81e3865b03386602262c3380013079dbb872020b808b8003be790f3091122001cb11724208ca795305a0780500a000e60b1b7303cef55342309cdc49080072c0841494f0145441691c000e60df0356e6ef5899e413a45c003960700e8b396a03c52c7e0100dc08ca800a8ca0e80039672eed4379830147142d829868dddb5878,
  0x390b1809abd2d81741616b64417cbe04d6e81dccdc042c65d4b50006d05acb580072e5f21384d6e81dda499b21239d2ca621485d4003f634aba84b04d5f25ac00397730485ee480532720099692d4098a99ec79afe43cbbb6447542f16a000e60b637757af343e85d3da755f096a000e59cc0cc5821682684c2de59c003977301f44e89e3d8409a504d582dd1fa8777b8d25b59012c6000159162be0c4a700072ce5dcc2860a8190e40e37e85312405c210280b78594a86482e8a0000e5dcc4273b45300011604051c0002f0604687d933000095669b60fc4c0003bd100779e509e8ee4b0003977305900896605a458ed0200a27209080053230c8d0003887002f118000e59fa0520a2151ee17e34461826b8211845ce31be7c2f8c460000725a4af83122e0000801128a5887d80072ee60461da2c80b4089661180001802f2cc044461c604e3edde880624895fcbca7ec7a84600072ce5dcc23c112bc11a081,
  0x136174d118724245ca71c61d00200009b1d0700e3117136001cbbe181057cbab1d0fa278f60e8000ee4a71c0136001cbb980c815042286702e11b51c80ba00ca38a00b2751ba1170385f88d0100220204dbeb80a0200039672ee61c146a70659cb50640a8210e405d02602050169900a64269753a8dd0c216c2fc1704abf90fa1e5fdbbb1e2dd9910f76849f09e0950007b5f08957f0b847888a3ea3a036b761eed093e13c12a0004b2ca5ee9fc7400072c5f0bd05c140001cc16b0c85d1911d56ec17c34b740ee66e1240411c282139a61ce3a531095000e5832192344164bd884000e59cbb987e8040089772c417c2f06976e769ba0054d4210ccbfa010001cbb987f21f43c80800a755bb0a314109dc28e84b4d7c878ad278d3dae89500a001cc0e61c498c7441e49228c51800064f34b116c0225f80039822e09890951900a64161ec7f21e5ddb223aa178ba80072ee60b511763a1f44f09d7ea7b1ee3e1,
  0x72ec79e509e10aa644c9b02bc6703a03322e598b201114c001cbb983fa7d019c087f8dd8f3164582331c10590a61a4313833985f1531711182b9c28a5212d71300ed148934852516b44b41980072ee612424414a299370a5000e60728e64c6929e790849a954530ae000e5c711012049104600072ee60183a605ec79bf933100f284f0158eef2c3198c0ca001cc08c0100c1d302f6fee103293350c4b06d85f0bc6300400072ce5c3285d0bc210d11871b67107d89b7c22b98e82536c1dc3f19f3d82503280022e254980ae000fe5e53683ea26c003986120904a800730254204681e22308b827230ad44dc080161e8710fb31c6307306547c90457065000e5dcc0277b88bdea1f53d81e9868240f4001cbb9838cc75f08e81f6f7117bd40e67b11c3f91e2001cc0255f03a0003977304c1b78fb0e6f711789b000e5dcc05450c3ec5008b45e165c2bd46e8ad43587722e6684a80072ce5dcc31c6cc255bf808,
  0x2003f9090c21804949329753643db08f71a28704f80072cee44b3b586619c0b82a8d02884f09910adfcf32d12bcb3c2511c0622580039672ee604b09f8d0289bfb127f2f280ba320b215cc91940ba63cea8110de0801894912c001cc11628e0ace494b09e0c4ea89f000e5dcc16a6fe288a382b8ca4582282d39252c0b0313b4e2c281d46e8478710a40fc27c4f09612c001cb8f9202c745200072d1a00b01428c2880039773051c15c6505a058e49da6e8e2c3b99123c66d648e2204239aaa6434a288520966ec5e8b5b2a246258000f71ec9f0bd000522a79118c02d6001cc382624719fcbca6d0088e4b8b23c3888089d7ece9cb5000242e11c1121000dfdc1921000645c3b8a23c001cbb546aa4788080072ce5c42a992bcf2916a34338dd9bfb830ea64478b374f63dc7ca0c4344887c80025a48d3a0f941882c7b8f1000e5d8f09e532c748b9662c80445700072ee60533b929c51cea9c809e29800396,
  0x42768e305c0a2210b916f0ba164c20a4000e58144082920f84b00072ce5dcc3821440200a1c809812cd11860ca001cb3977302784c885532f28af1b03380d83a0a277e0200a1c90a21511e836000e59bf9a835a8b5430540c8044083b72ee0d80039672e0d9d337f06a25842bca2bc67189075810b3c32815082f2d8c035000e59cbb98628ee422049060c48ae95038cfe5b40234647d02c85713a65135096000e59dac3307508c150852bcb456783506a001cb39712cc784f09910aa65e515e3381d41b00e0cf19cf9c680520d80039672e290ce31e8d0ff56789f06c0d80039714827e0404177e7d1b73186fe1282f9c5148001cbb9814cdd80a016704724e584b09ae2db8aff324478c88572083884fb5413e001bf9a814c000530ae148001cb90702c72c2bb1d468128a40100dc4488a9522a23bc5209f4f64007f212184300928bf536cc07b8d143827c0012d2469d0800fe424834600f74162900027b,
  0x1041d42f19c3328e0431b00fc6c5168350a6001cb3981a31a04b01e0420f85f9c6046300ac9bf06a14c0e1c00c4174278633005d808053000e5dcc3fd0ca8bc2884f0a663cc68110a6001cb14629208c6880072c09c10946184001cc3ca08812437bfd38c8c02984f8ec634088c0000e59cbb9863c110248a40de540e30e20460d4a4a3203cfe432b76796398e235748246c5f80072ee61aab5323a290000e21ca3992089d000ae4be05d1c8194003980b215cc41923281740898f06a001cb3977300c00ab1e7968f041075338664361b035c2181480072cef41aba8052e99bf8288d0259893f9794da01b0440921bca81c6046a18fa3f513a0a00000805e0c01b11a624104144082a65449601c50c52008028000fe5e509b3d808c1b0000ca0d9bf8bf0100a4144087727d4f6079052001cbb98148d99891c97f21442a1da38c0b4149ec052001cb3988d0258521c928c1482a0293447405f80072ce5dcc01e,
  0xcf1028f60c8001cbb9863a70c3e0513728bc3505c000085e50881047181080072ce5dcc02138c1503208450cfd11785d1161ac351c0140e14dc9b00b26111b85c11c8f0408b57f20d9fa8440de084003761801249413d0603441f01c046431708102eeb809e11b17ea4d000b525ca485a80072ee61abb531cc3000011d236d945f8000600bda09c42780c0002066763dc2480040a80097827000e6010827090124f61483880d8360bf6ec0903e0983768e0083f27b8084000630a8191521c00722fc000088d0020003977301503228646020c080752ee8f1e5888000e59cbb98090084e23cb4781d4411e83382204100072c21868c681840f84b02338cc48aca867f2f29b40113bafd8d3086000e5c1802f0100d9893e1810104a995103852ca40390c0794fa8dd11022d8c38564eca49b8860001802a28610604030000730c4ce18780a28c03000072ce5dcc0530600a40ab1e06c181e5be18108f0e59bf,
  0x796769e69e50502004cc028021d41400001ced5d403a074001cb397730791e69da0ccf2cc5a2c074dcc08bd43cf008113e2064eb0491b921a690d887e074001cb147040088ae822000e614c89e0227996084a074001de00a05e001cb39874c029bf82e1eac48f23a876b0cc1d3e279a120ac0440de6f8720652fa1980898d05c0020402e01cee51582f796794140be43e202008748040b8003968105604b02e000e59cbb980507482f18c3c623447bd821a6e4081a40fc6c41400072ee6010be176c030b11522a67684b01c05e520a58600720a0003980428b43c09446067c28bc9022084002860a804441821000e58061e40761181715a014001cb3977300281431c74cdfc043a876b0cc1d4681a23081f0233a25647217d2f80443318d010001cbb980a602043021772f860404112c0d8a895305e070a414b0721a84431d3861e028a30010000f606c0b8151432a354222dc286427a7fd021251942ed0386a,
  0xba045182387ac23c3600072ee60328443901ac00398028119ba04b0ee8c03280073020dea04b08cf70a5844324e2c2b9916eec358203911ec58a93e03685e93e1ef1fe0e400013028aec23000730121c5b7363e478719076ac1100039708887c231d26f072c268650781f8241ed026f34a983c000e5dcc06a6fe544ed1530be04d919c807812dbb9920ae0f00004179a57d919ed0bc1e55aad40721a8003977300d408ac131a1040a05d0bc768a9848390e2c8f1912081503008a80414c3a065000ec5a93511da1800005d0bc4013e8fe1a6c0d3c08f0a80013da7425a14c0007e0eeb1c2400072ee6202c600500701d04179af70f69c87e81e43e813804b51eb11711edbc2ebf2394aec26846000e5dcc29910a2644f03a3960ec2684176cb0408844000e5dcc1533b404de59c871612c8f303206411a8a6d1da0ec0001c082ed8b3811074001cbb982a6768a88510387200e00072ee61bf83a6248ae043b9,
  0x967e0b8b238081d89c8e949894485080000149de8753cced5d40a23160454c96c6ee0b0363230f80019206c2e2c88083cd2d81d4003cb0c65f0360000fa1dd7285200012c26046094001cb3977300ea33b7664087c1e1c809013025b8b30c648c89a239615d9204a22eb04a8be00200b0cab220b60f00004a6447a0a43cb0e8bfcca89911e2280826f6f04487fb356829d46484a000e59cc21f0260501f153058c88aa83c79701026ac157604025a9984e7b4718e70f21f53126135b008598b10fe1d12f03c000e5d551cb140149f903c00051e3283a000e5dcc00e810f85dc83c6e60e40e03a7b8105181c87e804c3584d140aa82e839000e615db740baf591c08f0d6001cbb983967482686c0d6720a584b7166488f1910aee741cb570220408a162770ed981b0b20e54c479190ea9f93ba7c1a60e4000f777217d08c0024a1d4000da1b03510829b18217c000396ee6541f85f072001cc01408cb0dba04b,
  0x1fe14d3e8fe046001cbb9876af883340a2f8ea0ba1da1c80b030b730f0ddc080116eab81712e32cc23c3b0803410e03f8236ba984988e66b6420872460460004103810a08d468cb5162a856a5c2983981180072e44c85a4b1cd0304280072e424540ab4ca918730820009dd3e1311000003c82f3c81e191b780e685c404590f0001cb0770e6204d70fa0fecf52813a0e6001cbb980f02021a02f390c70f20138b285c3c0002770e1f508000004008ae31281e0d00790001a10f8610ee1d1bbaeb0f81e44008f132c8d7b0812009f93d8d80c20013ea78262204003ee5c04e137880001009728790d0001cb39808cb05ba068866dd9900590fa1dc4f26a3366651896c8081fde5bec1c639d2fa624c22c42c8006481642b9880baad4bf07c644b85e588f114bde010740b2000088105c6b804c87c000e603e2bb8d0c80340617c4b0c0896c0582003b87e5ca1a00039705c10170ae46eeaecf218870423c36062,
  0x8bc61915b80706478c89041c040c1718a0202644f2990c0040003966180401008f1146983e9ad0fe940118f8020001cb3970226254c82011e2281407f3466b43e82e000940118ce1f49d41400001035891a1b41634811800606249a8a502223e00412d2464a947820000869118d2010001cb02028e050ae006000e5dcc38d6f4de5bfb8f390005c800672203a043b97c28c0b095400ef34418c3002001cb8f5624ac9d1006000e5dcc04024200c0300401118202bbe05c0bc140a27040e41e01604651c1594e05a7202c84c6e81d0f3c025925783f804000b596d08d0b2001cb39773008ce438b096130c89926e8b04c305a586044163cd070769659e780416d4c95e1141fd81a502f43e105a2324608c003d60ee1d16f07222eb581c0003d0f51eb0746461c9e59955ee18c1600072ee60250132d20982c84d118e1411b766401a10f8520e8c903a86950c5d8b217164418836bcd3185f4e916c5ba9bc45099,
  0x57eb8c3185705a62018b8070638c73b856ba9853112f2782a45c0b16bea312f87e21c4284687f4ce078004202980c4003e645023447c548402d0580e74e40b400397574551e58264625b5d8007056001cbb98390e39c582b02d19cab154022f3420bdc3d0c81c8a1f7200b0258160000ae3402d79a7a1f840876c038af8112c00b9ee1176e904d5a87e6ea8ac1f84f09ce01c1a99608c34c888f3689f1958ff2447bd0e8dc056000264394560b80039672eae8aa0510a0f2df0ac33ce7a008a992da8b08b83f700e0c25ab52be5a48f19130c13c701032080b81680072ce61c8b79718e41c684b098e98c91866e8b04d12c3022f501583879a0ac00397058c8e043cb82a65c1580072ce5dcc006772721c581071ce45c804b098648c30203440595595486615c16bcd29e54191031796ac8ca85e02263c080008d0dd01594e05a1d02c820000e59cb9e73d0f355d1540a2141e58168d0458a702b56a57c2784e,
  0xf583a0776041c831af700e001cbb98002e995f01002cdec0a0132d201c0f011094df00080072ee6008b7e7a8df40f82b04cf2e1c9da072f340880072ef85d32ab05a13415800644f34aa16d04c098003a28bcf95d406c03e07c00397730558b13b0580599f0826064c89903dc57ef2c31a1f0221d1eb2f711e0780039800e558b13b02ccf84193200f801c00397056f340f0110790e518ba27ca198bf811000e60168396e88c5baba28cef95d445e7c46201322e03e1883f2993a8b917088f27238c748e749a984850a74a40f000397730f2cbf99786615c31b201060c4718e94c439c56ae04b62281c80072ee62040465645802e9173a80b400397730078ab162760599db32204c8c1e587c53287cbfc39
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1151, 0x4010, 0x1400000000000000),
  (1152, 0xa0000000d0843b6, 0x1000000000040000),
  (982, 0x8001800100000000, 0x4000000000000008401),
  (664, 0x4100, 0x8400000000000000),
  (185, 0x800000009001000000000000, 0xa0000000000000000000000),
  (646, 0x400000004000920, 0x1000000000010000),
  (319, 0x30010001000041c4, 0xe02000000000000),
  (376, 0x800000000000940, 0x610000000000000),
  (750, 0x200000006001000000000000, 0x840000000000000000000401),
  (617, 0x1004000000000104, 0x400000000004400),
  (869, 0x6000904, 0x1000000000000),
  (871, 0x4000000000184, 0x2010000000000000),
  (875, 0x100000009000984, 0x2000000000000000),
  (928, 0x21002100000000, 0x20000000000230000),
  (938, 0x9001600300000000, 0x2000000000000003201),
  (967, 0x2008231008200000000, 0xb28401),
  (973, 0x1001100110000000, 0x2000000000000000201),
  (978, 0x9231208370004052, 0x880000b28601),
  (580, 0x2028204200a00000000, 0x100000000000da000),
  (589, 0x2008204600800000000, 0x100000000000de000),
  (547, 0x200020092153001460004e2, 0x8000000000008000001df000),
  (615, 0xc400c000000082000000000, 0x600000),
  (667, 0x2001200100000000, 0x8000000000000002801),
  (834, 0x2004a0042, 0x800000000000),
  (842, 0x100000010d0803d6, 0x200000000040800),
  (961, 0x3e0060000c080396, 0x2040400),
  (412, 0x200000003001000000000140, 0x20000000200000000000201),
  (645, 0x442, 0xc00000000000),
  (474, 0x882800000e2001c0, 0x800000010000),
  (268, 0x1000000000001c0, 0x8008000000000000),
  (317, 0x1001800100000000, 0x700000000000000),
  (323, 0x810000000000850, 0x200000000000000),
  (189, 0x3001200100000852, 0x700000000000000),
  (320, 0x3421a001060001c4, 0x0),
  (433, 0x202000002421000000000000, 0x401),
  (494, 0x820000002400a000060009d4, 0x0),
  (534, 0x200840e0049f6, 0x800200000010000),
  (542, 0x800000000000950, 0x600000000000000),
  (184, 0x82040000060001c6, 0x800008010000),
  (196, 0x800000009200000086000956, 0x2000000000010001),
  (203, 0x400c000cc2, 0x0),
  (174, 0x800000009800000098000000, 0x1800),
  (277, 0x10001c0, 0x80080000),
  (365, 0x24000002a4, 0x100000000000),
  (197, 0x10061006100000000, 0x600000),
  (177, 0x21020000d080396, 0x3000000008000),
  (216, 0x9080606, 0x401000000000000),
  (233, 0x8000d000000, 0x2200000202000000),
  (308, 0x1000000011400000, 0xa000000000000000),
  (309, 0x1000000011040000, 0x2010000000000000),
  (385, 0x9011800100000000, 0x8000000000),
  (63, 0x80000000000000000000000000000000000f6, 0x1),
  (206, 0x100490049000000, 0x1000000000000000),
  (207, 0x200000002028000000000000, 0x4000000000006800000000),
  (521, 0x1000004011000000000000, 0x80000000000000000004801),
  (574, 0x4002c00280000000000, 0x2800),
  (271, 0x60204000000000000000000, 0x10000000002030000),
  (221, 0x20000000e039000000000284, 0x7a26130901),
  (261, 0x20019900090806b6, 0x1000000a06010101),
  (273, 0x4000442, 0x40200000),
  (493, 0x9000040814e6, 0x40100100),
  (416, 0x9080606, 0x1000000000000),
  (526, 0x7000700000002000, 0x800),
  (575, 0xc1000000000000, 0x80000000000c900000000),
  (578, 0x100003041000008002002, 0x2000000800007022040800),
  (532, 0x9080000, 0x100000000000900000901),
  (533, 0x80000000000000008000000, 0x2000000000007022040000),
  (531, 0x8000000000000008c280000, 0x7022040000),
  (591, 0x10010000b041000000000000, 0x0),
  (569, 0x1000080210000010c0000, 0x4000000000006c00008100),
  (604, 0x14000000000000019400000, 0x1800),
  (618, 0x80310000194c0000, 0x7d00009901),
  (287, 0x10c0000, 0x100000000000d00000101),
  (622, 0x200100007001000000000000, 0x5000),
  (541, 0x14000000000000019c00000, 0x0),
  (525, 0x10000000000000019cc0000, 0x4c00000000),
  (543, 0x10000b021000000000024, 0x10000000400000000002100),
  (204, 0x100008011000000000000, 0x210000000000000000000000),
  (544, 0x1000070014000594c8010, 0x4c20003100),
  (619, 0x40088010, 0x20801000),
  (122, 0x8800000006f6, 0x8000000000000000000000000008202010101),
  (220, 0x4a0, 0x1010000000000000),
  (182, 0x1000141090212, 0x1400000200000000),
  (146, 0x900000000000000, 0x10000000000000000100000000000000000901),
  (199, 0x44804d0, 0x1000000010000000),
  (68, 0x4004c0, 0x80080000),
  (109, 0x44004c2, 0x8000000),
  (224, 0x2000000000002020, 0x1200000000000000),
  (239, 0x200001000000610, 0x1000000000000000),
  (243, 0x18000006b0, 0x1000000000000000),
  (25, 0x1804b0, 0x1200000000000000),
  (20, 0x900100010000, 0x4080000),
  (61, 0xc0124, 0x20000),
  (111, 0x8800880001c0, 0x2200000000000000),
  (150, 0x18011000001c4, 0x2000000000000000),
  (218, 0x300100010184, 0x4100000),
  (346, 0x9001000104c0, 0x2080000),
  (349, 0x8000000000104, 0x410000000000000),
  (23, 0x8800000007f6, 0x8000000000000000000000200008202000000),
  (212, 0x6001000000000000, 0x80000000000000000006801),
  (384, 0x800000008030000080300000, 0x3000000000),
  (388, 0x1a4, 0x2802000000000000),
  (153, 0x9000040005f6, 0x400000302100000),
  (244, 0x3001000020000104, 0x4100000),
  (51, 0x200c08000000280, 0x2000000000400),
  (375, 0xc00080000000104, 0x2010000),
  (291, 0x10060000, 0x400000000000500600000000),
  (400, 0x40000000000000000000000000000000000000, 0x10000000000000000100000000000000000000),
  (160, 0xe00080000000000, 0x10000000000000401),
  (438, 0x82004000000, 0x12000000),
  (444, 0x40000000000000000100000000000000000000, 0x20000000000000000000000000000000000000),
  (460, 0xc600000, 0x100000000000006000001c00),
  (296, 0x10000803100002c420000, 0x100000000000006802011c00),
  (321, 0x400248024800000000000000000, 0x2080000000000000),
  (187, 0x22188002d0803f6, 0x10000000000000000000000500000a02150c01),
  (322, 0x6600600000000200, 0x22000400),
  (181, 0x8000880188010206, 0x0),
  (318, 0x104010, 0x84000000),
  (329, 0x801100010390, 0x280020400),
  (332, 0x120052, 0x2000000),
  (359, 0x40028002c0001a4, 0x2000000000000),
  (405, 0x48080d480140, 0x1002020400),
  (17, 0x2000801995103d6, 0x2801000000800),
  (413, 0x4100000041000000, 0x800000000000c10000000000),
  (171, 0x2002003000103f6, 0x10000000000000000000000000800002000401),
  (260, 0x10800001140, 0x22000000),
  (324, 0x10001104, 0x4100000),
  (84, 0x2000000000003f6, 0x8000000000000000000000000000000000401),
  (188, 0x200020281144, 0x801002010000),
  (342, 0x10001880180, 0x800000000000),
  (417, 0x100000001c0, 0x800800000000),
  (87, 0x10800000100, 0x2010000),
  (423, 0x2000200124010104, 0x0),
  (424, 0x202030011140, 0x2000000),
  (427, 0x100014001c0, 0x800022000400),
  (436, 0x8000881003d6, 0x200000000400),
  (443, 0x801088100216, 0x400),
  (449, 0x20800081400162, 0x300000002004400),
  (461, 0x2021a00021000124, 0x200001002400400),
  (475, 0x280020, 0x1200000000000000),
  (471, 0x20001000004212, 0x1200000000000000),
  (307, 0x100006001000000000000, 0x4000000000604000000000),
  (356, 0x120210284, 0x11000000000),
  (112, 0x4000000080000000104, 0x10201000000000001),
  (26, 0x20082000000306, 0x1000000000000),
  (54, 0x10030003f6, 0x8000000000000000000000200010000000400),
  (222, 0x243000356, 0x220000000000400),
  (482, 0x21a021000001c0, 0x0),
  (434, 0x1400000900143d6, 0xc00000000000),
  (490, 0x4159000001008164, 0x80000000000011000004801),
  (195, 0x8e202000200, 0x10000000000830801),
  (1, 0x30003f6, 0x8000000000000000000000200010000000401),
  (8, 0x2000212, 0x1200000),
  (24, 0x212, 0x12000000000),
  (155, 0x20002003c4, 0x8000000000000000000000000011200000000),
  (108, 0x3000300000000184, 0x300000),
  (294, 0x208420802000000000, 0x8400),
  (12, 0xb4218830980002a4, 0x200208000308400),
  (234, 0x3001883000000000, 0x400000000000030bc01),
  (298, 0x20200000600060a4, 0x8800000000000000),
  (312, 0x4003423883000000000, 0x32a000),
  (425, 0x10000f00100001d084140, 0x608000200c00),
  (235, 0x10000004100, 0x804000000000),
  (252, 0x802000200000, 0x1020000),
  (85, 0x100010800001140, 0x200000000000000),
  (426, 0x40000000000000000000000900090000000000, 0x8000000000000000000000000000001010801),
  (305, 0x3d6, 0x202000000400),
  (367, 0x8820000000200000, 0x40020000),
  (145, 0x100000000004104, 0x240000000000000),
  (143, 0x300200000052, 0x42a0000000000000),
  (370, 0x2000000c200000, 0x4004000000000000),
  (28, 0x2000210002004396, 0x300002000200000),
  (130, 0x2000200200004180, 0x8000000000000000),
  (435, 0x24220000062001c4, 0x10000000000000222000b400),
  (286, 0x402000002000200, 0x10000000000000000100000000000300030401),
  (65, 0x88300000, 0x20000000000000300000a800),
  (14, 0xc380000, 0x100000000003900000c01),
  (214, 0x2000206, 0x48000000),
  (241, 0x16000a83160002c600024, 0x200007000002801),
  (2, 0x2f6, 0x8000000000000000000000000000000000001),
  (10, 0x2004600400000000000, 0x44000000),
  (11, 0x940, 0x22000000),
  (22, 0x2008010000009d4, 0x2000000000000000),
  (35, 0x6600600000000000, 0x44002200),
  (36, 0x400000000000442, 0x4020000000000000),
  (66, 0x2000200400000060546, 0x101000044000000),
  (70, 0x1040944, 0x4003000000000000),
  (138, 0x600000000000000, 0x10000000000000601),
  (110, 0x10041c4, 0x88000000),
  (151, 0x2000000030020000, 0x4020000000000000),
  (198, 0x2008600800000000000, 0x8400),
  (60, 0x22008025200109f4, 0x200002000000),
  (227, 0x1000000052, 0x402000000000),
  (237, 0x1100110000000c400000, 0x200000000000294000001400),
  (242, 0x200100003000000030210000, 0x102000000000),
  (134, 0x200401000000000, 0x1020000000000000),
  (144, 0x2001000070210000, 0x0),
  (251, 0x90000000900000000000000, 0x200000000000b000000),
  (13, 0x20001c4, 0x200020000000),
  (41, 0x8200801400000000, 0x400000000000000),
  (102, 0x2000000020009f6, 0x200000080000),
  (136, 0x600600020240c66, 0x90000044000200),
  (250, 0x98000914, 0x4004400),
  (278, 0x8000950, 0x40200000),
  (279, 0x200130210000, 0x1000000000),
  (281, 0x90014114, 0x400000000000000),
  (303, 0x400000000240c66, 0x4000000000000000),
  (306, 0x8010914, 0x400000004080400),
  (326, 0x1c0, 0x800a0000),
  (331, 0x6000000008206000000, 0x20000),
  (333, 0x80009d0, 0x80280000),
  (354, 0x200020000008e000986, 0x14400800100010000),
  (358, 0xc000cc6, 0x800100000000),
  (372, 0x20020008e0009f4, 0x400801040480000),
  (381, 0xc9000990, 0x10200400),
  (162, 0x6001286200000000, 0x2000000000000006601),
  (4, 0x20128e226000852, 0x10000000000000000000000c04d00000924601),
  (131, 0x100000009c4, 0xc00000000000),
  (159, 0x24000000a4, 0x800000000000),
  (231, 0x400002000000462, 0x4000000000000000),
  (121, 0x4600600082104180, 0x800044000200),
  (148, 0x6600600000000400, 0x44000200),
  (154, 0x2000000821009d4, 0x2000000000000000),
  (139, 0x600000000, 0x10000000000070201),
  (164, 0x2024210000600000000, 0x0),
  (50, 0x6291a000ce0009e6, 0x8000000000000000000000000400000004201),
  (173, 0x200c0008e000970, 0x400000000000000),
  (240, 0x100004011000026020000, 0x8000000000009200006600),
  (248, 0x40000000000000000000004201600026a201d6, 0x800000000000000000000840000a200000600),
  (256, 0x200c200c00000000000, 0xc0000000),
  (285, 0x40000000000000000000010000000000000000, 0x10000000000000000000000000000000000000),
  (288, 0x10000000000000000000000000000000000000, 0x8000000000000000000000000000000000000),
  (377, 0x100003001000000000000, 0x20000000000000000003200),
  (161, 0x80936, 0x10000),
  (165, 0x2000200024010104, 0x0),
  (158, 0x6391a000a60009e6, 0x18000000000000000000000000000008004201),
  (53, 0x2000000820009d4, 0x2000000004000000),
  (40, 0x600800102010936, 0x1000004080000),
  (52, 0x800000000970, 0x400400004000),
  (156, 0x300100000000, 0x2000000000000003201),
  (163, 0x2008600800000000000, 0x84000000),
  (193, 0x80006, 0x4c000000),
  (208, 0xa0016, 0x4000000),
  (38, 0x800100000000000090110000, 0x101000000000),
  (72, 0x400100004200000062010000, 0x2200),
  (47, 0x800000009000200120010000, 0x400000000000400004080000),
  (190, 0x900000009000000000000000, 0x4000000000094000000),
  (191, 0x4002600200000000000, 0x2200),
  (91, 0xe00400142810940, 0x5800000000000),
  (99, 0x800100008200000092010000, 0x1200),
  (9, 0x3001000000010960, 0x2000000),
  (32, 0x24012001000001c2, 0x8000800000008000),
  (46, 0x3001000000000960, 0x2000000),
  (33, 0x41c0, 0x80020000),
  (27, 0x68401a4, 0x800000000000),
  (58, 0x5108000006840994, 0x10000000000000000000000000000100094000),
  (71, 0x60006, 0x4800000000000000),
  (82, 0x400100004091000000000000, 0x9000000000),
  (83, 0x100009001000000000100, 0x40000000020000300000c000),
  (95, 0x1005100510000000100, 0x3000004000),
  (105, 0xd000880080144870, 0x400001020800000),
  (67, 0x400080004060006, 0x10000000000000000000004000000200010001),
  (69, 0x90000000900, 0x30000),
  (100, 0x2400280000000900, 0x4000000100030000),
  (94, 0x20009400000000002840000, 0xa00000000000000000000000),
  (106, 0x2400280009004980, 0x202001000000000),
  (57, 0x401f6, 0x80080000),
  (73, 0x900, 0x300030000),
  (81, 0x600000006, 0x4c00000000000000),
  (107, 0x4000008b4, 0x500000000000),
  (123, 0x1000000091000100, 0x400000000004400),
  (103, 0x2000600000056, 0x600000000000000),
  (128, 0x800100009021000000000000, 0x102000000000),
  (120, 0x1000000090000042, 0x4000000000004400),
  (114, 0x10000b40100000c000820, 0x4202182000008400),
  (127, 0x200100003021000000000000, 0x102000000000),
  (43, 0x30008100b00249b0, 0x800000000000000),
  (55, 0x88049f0, 0x802000000000000),
  (3, 0xf6, 0x1),
  (5, 0x9c0, 0x80030000),
  (7, 0x48000000000000006a00000, 0x100000000000000000000000),
  (34, 0x4000000000000000ea20000, 0x100000000000008200000000),
  (39, 0x10000b05100000ea20000, 0x8200008400),
  (31, 0x800080009f0, 0x202000080000000),
  (45, 0x3001200000004280, 0x80200000000),
  (48, 0x400300108e206000000, 0x20000),
  (37, 0x3000300022004a94, 0x400000),
  (0, 0x3001000002000bf4, 0x100000000010000000000000200000000000003),
  (6, 0x80000041a0, 0x802100000000000)
]

private def stream2_0 : List Nat := [
  0x9c73a187ce4000f68622985322fc62a9017e001ed3db40704271ce861f3a8003d97b6d0dc748d8ab3a2734a730cbd0d51af04a1c4328c468e68844061538e414ca981fd3a4003da1882dd458c4000f6853118538a045ba9c0010694a4081333a0000b362106a538f01f4a594c29917b3980002d0793990bce49c8001ecc8d12e2244a1be38e216468009cf0204a09952929c780fc52aa494c8b3166000778f9528a605d294000f69edce283480e084e70000b5fa1799c738a53ce6000d1933bea9ca00203b976ecdd8003959a3354003da7b6e59d83b29aad19c6bea9c6d1416c1c7e885e724e294ea108c0f3240ed1bb1122acb44874b78bf0bdbb0007b6619c582510c20981ce40003be0d0f885ea614b0bc9c6000780fa1f8a6671000957380003db9c100df9c0e7d50ee6f99a9a4e41a202e95f155c7bb47173566a80031c5dc174e1000f69edc037f337dc630b8aa1503887b686888cd41c04a194fd4e0,
  0xa8148d99b00bcc44003d97b6d0da2a118aaeee6fbba01014c291a48f86b4d486553800077ce37cd3625acb67bcd707cb0f85efd0ec00813302a29c5052c001edb930393640dcd53162f4041883080960e03a9d6a5a01b8d90c060372f417a001ed3db94e80d4b0a6230f7c7827d8aa6a8d7af40bc1502fb474ba21840065538a58003db52ca61a1cd33541a832b4717e2914b0007b4fce184d25163c85727d530001ed2905164a5458007b721a0eb8d0e0fcc0c3467166a8d78a411e28434c6f188961d83b2769191b9957228d494b0009d6548003da7b7386023769c923a21ca17e7039f543b81ae2e7582e95e2f60186e4c2e30d49a7110c35c7b111321a511bef1f8a254612117a001ed19a82054a690c471ea604ea962442f5448bd000f69c68fa6c0d6c903b0764a21da12115c4894629052c3f04b89d310dd48f9526e4548004e3618c3c4ca949d600271ce900139601ce49d53a5f9c0e87734a578bf,
  0xec8288443045d4174ce00113487bef000dd8740dc496ec80025647650dbb0006b66a5ad8007b617834a6b3fe2184103a088c0db00005ccc115617530a07a6d4db220fb4e235b000f681d0443f4c10003db0bc1a4ffa6b074209c32e60010243e880132c2983304082b740006781c69cd4ca1010ae6022dd42101d7343b03d35da22b9000f69edc434069ac2b882558e182b03a3fcb740f2dd00101e6e25e4d607828c99760148bacb633c0ea3a4b55cc478a22e6000f6d08b8d80ed192f26b9b8ec00f49996d1d25a91e288ab1c5bdf69e3215c80010c2098eaac000f6daa36b2a6556048800fa26558b8f446ab02384419037d1d0c8000f6c2b1ab5bb389a7842072091c30826a8daca99551001f55cab185e51087a3b28800089110566d3c0045f69e4414e0007b2f69edc314070114b29c818fd81e3f4011028fa1fb622ee92ebbb0cb046429aa12e266041d711072d2fc4f0b538a6728f6d84c54b000,
  0x566e422f9157ba044000e514910c478a18df3290c8e5000f6dc5bdf19adb0560e50011355810f65a3400001876a97596baf760fbe5b3b26ed1d1591114ae92c6d8cd00101dc789d41ca80970ac000d19c6b3b560dd8bbb482366b4c211e022292218a199a044003d97b6f7c2c3f68380466c454716dadb63481d23940c11030901d594111c63866808885495df0a42158c99589c71a0334ae8b42d458cb13815b24fc0880019a578b215f2bab58ae8002c85a4b32d52c8001c0ad42c8590001632c45796a15e000df9bf96a2d4001ed8cc010e2e21b480011348710f1c10bd582b0000dd889244498330660007b2f6dfa04934860a3e008718bd203c43822221c7b2f64c1044cb3b91eac9a4115285151288e7676001edb45686e3a023ef6ecd6c520a1886e240411b87e6a4d6ccd6b6001edb5b0110fd970185e86142883a68f3384345f38225dad8007b72362fcce6b60e8ba9853fe078883f165c2526db5b,
  0x9a6c41864df128990af8649ba68c308fa0003c07e2925322dcaf8007b2f69ed81c834050090189b0e3101ca772337c7d0f0726d7d4c9207342c8628c1732a41cb06a76068e5b3b496edcda995b294561670fa001031fc2161044fc003db25c02269988308bd2433ea0dd2c8d51af0d24b8003da887385a0bea68b031fc2161044b8003d97b4f6cf73b817b00c728087ea845ddbba0a6148d81a40c26b4d486517a001ed401886d05fb211776ee829311338394003d971a39618a5d17a14c2947c3482f4000570b02f433c0e353288044431ca001a2bf6838d1a2188f14806237a1f7f8614c504117a001ecbda7b70ea0dbfb98f37808baf724edc5e9ee06e13c1f97d3d6fcd2ec030ca968d5097132060ec011000f69eda0566303250bf683900d031eb91c194041aa2f60605e8007b4f6df30bd3dced5dc2960ae16201ab94baec0294b63611d25a8d01de3b1adbf6839030fd9f40bc046024ce2eaac8220e5,
  0x7b4f6d01b5f820e6878296000f69ed81b718bd0b233f13f1c6698614d07013231f130c8e0990241c439c694f2b6aa907000566571552b128a3255aa0e000f6431c032c8e34b347172ec39cb0543332ae578642d26887c0696c4a64909221e6a00b50007b4d85b19212d2001ed3914c0cd1c905472d12dccb5f230e68b30007b333cd19a10c8590003da7b67b9dabb88152513534127e80d888357750f1dd81e4144fc003d90af00e2cb8d76014a5b1b096b1d0760ef1f51c5c632465807a4c87b5f80e49710e566d2c829464740cc2397d27e001a534d28a4b8002095364647d0007b4f6c5eb930360726ccd53164ba01a031f4022699887ea6a97a0250d4d02590a47d4589c70bd000f6a2193f682fa9c70fa0e2588b1ce72f2c301709468057c434291de3e54a35c0f8151300fa000f65ed9aa35e194309a22c6001ed18861cc4103025834d00400866be9808c39a0a8e65cb162000f65ed3db5dce317a0fa,
  0x724b8be90f0671a07820e55cacc6f0bd000414892c641c0000e01b9b262e708083086201d16a000f69ed9ee76a15c2c13f4bcd05d80527ed2d8d84b58e83b0779664dcfccb4b8e10c3e93587c100705c600803d264ba83925c43d56ab21bc4fc003da2d20221fcb46805a400360968e3cb4800128208e13241f41f4b3000886284478a40111bdf61ad3530fd2e855761335c4cb62372d49f8007b4f6c5ec0282911c9f8088247404fc712d2e4c0e4d55e8990b34030ca6a85e8007b4f6d04a0d6660797a0530ae80cd50a88963bc32b5a6b24a4b48007b4d9094aa853e2a0540007b44fc0e01b990e4e2418b95c85da0cd52d40b4173ea41ca59304ab95e6703db978e2190ea3964485a5d829b96ce35da0719a8be4b19152244147c95f58c47c79a9527e001ed8f85323cd4d8715f258c7f4e250aa6c0027e50c484910f9500be43629b000f6c2a06072cbe5cbb992cc58d4b0ef1f3125cd31050a57d4b000,
  0x8fe5a8003d98dc7917f036536001ecbda7b70ddfcbe63dccfdda8a38842384b00838c8dc4f3404da9d8338582d5009a0a961df2d65b3de6bad789d96a000f6c2bc407612da3a4b59963bc82296142ff4b538e8081457a4b3222d411e10f2d4001ed341968a580005a87e8dc003db0ae1621fc03352ff5f61ad4bed1dc7055760e265b4742d332c239042d407a1e2f406b2cc88b5047843cb50007b28381ca1f5fc5a8224685be060b50007b25d4b983541c001ec93f5fd32c87c682088f08896a000f6d7b2f89960788a0182088d570176364514a30390828dcb4800996d34821454684fc003da7b62f5c939475eeddcb3974cacce49cc782911e012604c90c0f793f06c1361e0bd000f65eda066621401c04c806194c09aa88a4fc003d97b4f6dfcbe667ee285ec044065aa0193f3dd052010570b0ed623a6a4bd251a0c30760149fb4b63612d63a05e1d83bc7d36a2d31c43e38c6581440f0085e0be4ba8fe,
  0x8f44a8ba4c424c52cac2c46a253c6180097c30cac15c22ade91e8b529eae8618005d6b9c20a9b000c40bb0c3988104ac15c3c2fd1c74c2270de89a0b56a2ae8a78c3000f65ed4033c4c35c783d0987ada0863954190d1cab0c0788003d97b41402782f3d27961d8632d51b8304aa3d668c321e2000cbe4a96a0012b0bb05e082788618007b2f69ed8bd2d4e49fcb93038f9a6c81b86f3559f88e12d108519c6010278c41849480ea0e228680a7c61a9b4c8fa8363eb35ee39538f91dea5d500fb50a2f4003db82e6a8d7869536001eda9b7e61b2551af0c8a9ccd0ef0c0a5d500fb50b098618c3000a454b92952e00254b8e550001ed4296c83ec94aa754e001ecbda53f00d323187d618e5dbec5f0b81c74af5412c07c8f850ca7c001201e4a5d5000053618e551640c818255a9f0012edc819b142191c4a9b000f65ed3db2d4ebdca3b772ce5d32b338842384b49338c9904f3f33dea6e018657106aa02018,
  0x3372ec5f000974e425506c7d42bc1e82b07f1e4bcb536ae438578007b4f6cc21eb0c9380301ab031261883b477ae6824037588ae49b8fb15e5de3cb5281848da994771c43d61a361aa2bc00134460de87515c28e56dbc22b4f42bc5f0da5922bc0015829c8ad620007b4f6db63685042f15c8002684ddbca30000f69ed85009e0bcbdcba8767a00c32a95a180950001864a95aa2007a0ae4bb0d18600028232974214619e2186001ed3db2541f042c47464a7d5aa3068285a553ea0569c4f5864254001ec8380986055a800460799f5230001031fb21653e0002804f05e85d190007b4d05353f60a10c0f3230000f65ed3db3b424cf10c361ae3c1e84c3d65f5a0c0d06f2a83606435e66a4c060768ef5c614f2b84a824b8e97e4a80012a5d64a8004c497ce34a78004608a86d9451b48c91a82d254001ecbda7b60bc278508767a1a096a0bc182551af34ee303247553668dda3bd734124f238e9844e06183d,
  0x930ed1de8dc1b8001ed19b652cb034c980dd2d1da3bd73507488018618e34211331b9279071532b455c18a2f472de21e0d61d04956727c1602c0003d934437185c99220001ec93308483a62a110621cc8843c3047291338d61e4941ac9e21e54caba2f4728b8a894a1b83a071ace2684edbeabc2c02e1c00dc0004f49e13e5ae4d0000f893ad51ab110220001ed3903cb3480440371e6cd9419a930ed1de8c3186001ec84306c134bf12a000f6c321e53bc30c1c841246c30f61104788e4a98c3000d4518957246001ed8ea3d927861953186001ec82e0645cc7500045e8e4a891245a30c003d97b4f6e2338a7ccebdd8bb3724eddca333772e5839073774e60e51d777913c5788b4ea708428843c4020e81d41222bc003d97b4f6c618083a07503e12a6802bc1c04c7ed0f0ba3890567ac323f33c02f8f506c9571e4319af4ea0624c093618ed1cd38e0912fd5caeb28e4de6093924637cadac84f24ac57800,
  0x718ca86e49b26c4d0000712d50cc998000a0ad4968003a8741c832c0f824c2807168e3a0003d97b4f6e183f31d12524e26a654c9c4286e83a6bc349103bce40f283d05602185974344e3e490ef26c495da1232a2564a52cc1724b0abc9e056001ec850070130ee974056440003d97b4f6c61bb64d49b8ef3903caedc4183d0560664dc039a49956f30b2e91c8cd1a226c4964c0dc76848ca8959294b305c92c2af278740007b6dadb68fc1b8001662cd1722e40004c0a0ad586018186001ed3db3dee2e183ea7e69a93749410a2c0458913b4750040b000030c580dc618c340c0b0000f682149c41c3a00438f1b81a4ce9a70dc37000498938e686e0dc000f65ed3db336ca5964980dced1cd41d1b8061c686a93c78cee95a2ae0d4bf4a0508a60740007b2f69c786a0d2e34f68321b85f53ea812423700012d1f0a0c6e0007b611cf60b001126c6e30b9322c0003d97b41ac213af41d270188697186a0d1326,
  0xf64284927203bc0439a77ae8de39a246a52960a3324a044003d97b4f6e6c391002009db01117afe857bf925524dd7bb1766eddc9265772e5039073774e58eb9ca778e62278b005622d3a9c2806214f81da0cefa837008352008003da7b60adf51e48069d45b00825a2d43e0854647983886a63c0ac000b571ec34350423c02d4003d905e8ca0a38e2664e5c63240d41b0f047f5361085a97416a001ed9d43a01f049b8e16cd1c3886a0d86c8f047f030109868b6000f65ed3db05e1418717b2ec100213893125d05a818654c9c38c9516c001ed9392661a83613c36469e3abb4734ae49c126180dec9e8b62602d518b7c1cc356140b45962d4000e41ced45bc0d58502d5658b50012095f13e462df06d2ba16d03dbd2c416c000720db6f4ae85a93e00043c8723127a000962784ee3005a37a574538600002b93009e0007b46d64a939000f69ed82b3c900d3a8e826802038c333cc8ca0a0852d40ac003db,
  0x75ee71e03c266c7d1e23c50ea141951d23b21b84c1aa35ed00348b6000f65ed3db254fe6183af762ecdce3c273cf11cf81178a9aa012058ce240e89d64ea260453ec38e044003d912422c4f1c6120001ed0110ea1cd35260804edc483b68066ee359e513a2290e850022001edb223542785c8554140f57602687862c190900001301e9de07a001ecbda7b6ca8e91d90dc261911aa35e2e434a6d02224c481ca1189a85abc61de2d9da011000190329f33ca1305c8007b527d3689016c775c783d712c30919146b0d48ab8b6000140581de0aa0f5c48b6000f69edb6a6d0da4628b50004949b0ef76848ca51512b20ac158007b217c284921de7d5da3c70ca648ef03d712c2c9182926c528a89590564951f16f47e4b07c9575762c0002cc1724b0aba2c056001ed3db722ed9dbb927287a532bb972c1943907e774e613726a778249e33a1022775c783d010c31c803897a79c778f8734ef5d1bc75868cca5011,
  0x860e2896005260cd89e08210c19df64a2886044003da7b70c0fa3363e46a8d7827828208434040d27a13b3400aa2409c85008e6cd089710fc020e813c0001f44f211272001ed81e03b0f0c6af40661ba591aa35e1a4980007b4ebdce3c0784cd9e20c02580009292624a001ed86b0de6bc358007b2f69ed92a7f208c1081f00a5f8da0400ce6358dc6a03a2504121524c001ed12a860ebdce3c2788301350a11484945c92680619c02b378d4494003d911e4a8e58b97d900e33b3724c001ed3db4d06a8480b942a0f45c8007b4f6c9292a00a6d20186766f1a8928007b30084792a39648e01bec66f19c928007b4f6d76a681201f90aa11048098c3123000f143a0c0000f65ed3db64f0c1c58057d40445b022040074c01f40381415a8c08080fcf916e0ce1b8041a9022001ed3db4086a8d78691b4001ed3db1810c0f44030dc7ccd5855180001ed3db8607a0fa336354158284146802224d1d2180001ed3db,
  0x40074029807f20709193d27c8260c2160a07e43186135e48c0013c8292b5a393e000f6c3605b35e7a83193d000f6891b364130610b12d0a12eda007c100748918007b64f20a32b26f3088e9230bc180d9123000220429d9278001ed4ad6804dc003da7b67a1c53363e8cadda8500252d491cb60aef78d91ab6541a4440754be48c003da7b69d4d51f20ad011a013993474891800780f09ce3af7884dc6012c2542e4918b9000f69ed9e48066a8d7a680d4194308903cc48c5223242e0a8239ef2e2edddb123000f69d7a6d126cc936077246001ed3db2549a8f20a117300c029b41720020112a3c900c5c923172001ed3db004e2d93b9b00ae789e39f3c90102792a07e368f3336828e81c7075984ca8ec9370ae215329e843e8a03f3928cee45b744e1f27d25e937000f6e019aa6441a8481e62604f11913c000f149293c000f69ed87e8052b53289d76e6eddb1300010503acad3b2214928007b404435925,
  0x3ca001ecbda3c6e29a080514223d801e3000f69ed8237f2058008055ec6d0cb0573c6001ed3db27cbc4029603a016e271c60d87ba018633640703018629487c1d345121109140f51de3b2580f5000f69502971ea9f53e27e1623d4004af540a5e580f54f89f8589e2000f65ed3db4bed1ca501c3dc16429c7c348740003da7b6580d41ee38c0700dcd98066197a14a6821810f8a18867d01d4af68a24184a971ea71cca0691742aa0327d1f2580003da50ea29448ba174000040f29609f97c0f838e001ed9af3541a4e30007b61582d1ab350001ed3db68097d36947294ec00e05196c7b9da8520a72d63a1ab1de3b432a9668a286218906425688396033b16cd3a4546a32cb00001be451202f822c69c00104010be11a91433a000239578d23b0822335848d46a96000132cad00022932cac80008f1a0ab8007b47d14493b29c000c69860825280001e05c634a3800046618c684027c001ecbda7b6e2d93822,
  0x47a8f11b0d646000234033466001ecbda7b6bb4d50350aa6cc0416e462ec25b4b51deda87f9325208c4003da4bcf9c3289464224d4a28b6d43fd188007b2f6a1815708e144c546976c021dc3ba760c442a05296d00cd23248e92d5a2b8d12a3bc76a30638da9bb9452644ec832ab45e41474a3c2ae0008790e5668f482a30000b49a51432924191b22f0010f0c683345c001edbc303c1517a22d000f69ed960680718d44033dd3640d81c682bd050c020c0c2d3007d0e68a07ac0412cd14b00007b4f6ca394a038145049ef458eecd43b52c1009a0a9608e3be34cb576d2d9dc3de774580003da3da5812f89412c14c2932468b0443ec034ec580003d90e41cc3b9ca458001ecc140e82184138e1ea0881001d3da718d4403458140279e33e07940e1803da001eca1d11cd141f97c43e08d160007b297da38503c6795fc9800387b02c8538f8690f68007b4f6cf51e80c2150d91ec000f69ed8050026d0cb058,
  0x1ae580992d25a035497a3d4a6328060004aa95c6510e47a580002ae556530ab8007b4f6c6d28f264318003d97b4f6c11bf92fc4a802801080304da1962deb91c71ac8061542b9a804a804f9b8c5f227c6a3f75ec294508a411e8705280042f1a852c5a12c2383c945692d30a4916570ac4630a50004008395a28a001ed4654264061b0a11281e59490d55caac6c0d4000f680b1e3652140508a411e870608007b2f69ed93e5eae280a160146291353417828cd174d945a7b904bb53508b03e080776751189570af00cfc9b23569782abb06492d84a47496ac7077a306d45ba3492f4810109938d01843c8723d696acca18ca19651967a4a18235d6800c000f69edbbe01800dc5b8a412d280a10028c418a2a2c556350678cb4780300022f4943146b8d45a0350003d947c6148783a072e34c090e47ad2d5994320e3292aa40000dd9a50cf20c95d2514947c001ec8082fa6041c985808e351834a20c51555905,
  0xc67885188061cc2c4a302074e348e9152ac4387a3b496cf79cfc4b744d85d18f4000f68b00e21f0d84910f457a4909027f1e80007c0f950cd889012257a3e0003da2c0d847a121580a4a03160000f68c71164ae408871606e6d847e8f4580438003d97b4601a041689c408879e20111098698e1281ec1a38d344438ae3736ea5805dcb052a2a8f1000308c381d07d450788d115c2acac4f1000884258f11e2000e35ab90e344001ed3db77c368e31aa35e9a2020611201f48eb0e616454978940c8195812ef3660208b19276840a5b3de89912cc90007b458253b611e82b9601920003e47c2c0532a1855160000f64c91a20104bc003536aad5c7311d000f65ed0770f28b1300596351f0630007828b4528007b2f69ed80c0440800e8a566ce28029807e407104c186821415acbb3f2d005187c1007500416f2dc0fd0a8947ce9b9d805496cc78d90653e0e35dacb58e83bc8e9576d44548b0c61fe928a4948,
  0x3e8d05e08a1886f125d8546809b4d5864712089fe1853141045c8007b2f69ed9269261381084527c4a8100050025f8da0c1636739ee19680615cd6055350e31719f34be1f6319459963d03fb3e04a140b92f62b2459228f500073c8b15786ccf8128502e49148a0f4000f69edb8b278c9c1002200b0f249bf6876071a09378306a1998b9000f69edbaf738f01e13c4180c9c02c937ec7d0088007b2f68088b92467b4061243cafe5c50f4878e140f01c11c23c3b93d412858fcbbb1ea8c8060007b618c309af248001ecbdb3de1663e1a43f214c23bba8d2ee1db0f5000f6c102335ea3d0524438044387a9d012c6a2271c63de0220181c308621a283a1e8001ed3db45831852a09038bd0a5060680438003da7b6858a38a573a078631865e86347a40a0b616029b404d080cd539f1460d1d10f86c23bc7cc056b89ec3289313ee19ac9cd61c4a04c0ff52a3d0003a31da3e0003da7b60b4f7a6095e090c9403,
  0x3244a9fc93e0420140ea1536828201b4566f0c0b00007b4f6c9519200af01ce1b466f00cc90008370ea62992000f69ed92327cfe4950210020160a01d32c6d20185768a6ae180553e6580003af780e71e13c4180f143d1d23b225c918007b4f6c060b981848dc512666c0154f95627acfd7a14a148181a00b90001240e2144121f8ab0007b2088101808300710493d000f69e039c66c498003d97b4f6e4984b08a4a82740c00a004f2982368c9ccb03c80615dc61ab364154f9bc003eb8c6a0900facf4dd094246001ecbda7b70505c9e5249031f54937ece289192610c2086013d04008a1e2e2038164f3bc1788150d59a10c82e4003da7b6ff10198531500c2c0413dc87da02280360701d44e120639338080fc4f49e80061c2783ece527a001ed3db7164f09b8200d86a21e1b2038180f4126000f69edb9c7804b1c593c26e6a2271e8722e48918009263d4003da7b6046060b91801d0430821eae2802bf6,
  0x1102910b80c000f69edb9d03a51c5281e5e2e2d7a18600a8ba0dc3a8aa7885a40407480cc24030dc15d339ee9ae2000d80868e78e2726b1680003f87e14889cf18007b4f6e2a9cf4066a8e30b40a6155ca9e37d4d14e80651007ea08839726e25c8c52168000f1c50036e24f18003c601608c5510078c003da8a09a59f0650727e8f18007b4f6cf701b95f3ae148b47d4d14e80651482fc5a00039c2905a347168001358bf0ca738003da3747394d2901284805a3895021a05a0007b4f6e2a88210ce81cfbb00a72d8f701b95e739da40407463901b8630900c372670fb32d849161321fd55aae566364f100039e548e720738cfa8e81ce00100c3734539e001ed1c694e6e94d2905222d0e70007b431457289374001ed3db246ebde039c324794008053e8658da2f135100c281e666e19c1f9fa324001ed3db8370e9992050d70ee022333e50f20186e0ce1452f1b235681c348a43bae2c1f992000f69ed960,
  0x3e814102a078080fcf91fa80619da38861489ad0280042280503a1d80707cf985240e001ed3db3e06d1038007b4f6d02c0407e7c8fd4030ae19d951ab68e1549e0807129ad06099118745028007b6816019cf3e66ac2aa05000f6dfda11354c882a87d7127484ca05000f69edaf17160161d41b2ab010f91858060e8222057d4160f72679b206c0e20131c610e800889c554003da3e9364f41a860819da38861489ad028007b4f6c064553dc845da939350805dd9e62aa7d19b9ed80655400455100804004553da4e4f800076c021dc1a977414cf10007b4f6e2a8861047983e9f43da8b919c0339e789c6b45356875c7ce90ce1560fb3a3e6ec01ccb630a61e5ac747de3b6322892aa418992ca2aa001ed25c3e4ec25b4b51de3b544a882647b4003ea3a0798003da10c208fa0478d2629db3b8774ec029cb696a3bc76a89264a2201b450cec74d48083c4001edcd903800a1d94a5e8e6ddfb450181c62ab47,
  0x7b4f6c0638e8084e2018140440802783f2f85f40e16e0020221d25d7601525b1b2356178fcb473f4184323891327990088614882133b2e112ed63a45f2285346aa4a492390060007b64f011001654744c488041099c4608976acb9c847408d17c8a14d1aa929248e43cc00125a5729a534003da7b6e2d789850280e82243a7de975d805496c6c97a05e038d1cf70a476aeca3a2b256641871a42028001ed8da5da13c9c0007b2f69edb4571d00cd79aa36871832814874030110209d66000e2113cd0622aa0127337d2fb477101511905034220830b86720a2c9c0ff51ea309480c000f6d911393a47644b9e6000f6dc59e6018030003db860844f7a0176a799039e60001720722d000f6e1845535497dc7345272155d80540ca9d25b1a98e8815038001422666a4d622a814003d97b4f6caa8200448140080536865a01857356154f983f2e05f00e155000f6a1d41b878070f43b5350814920593e2814003da,
  0xf69edc03354bb4e3065078124fd14a40c001ed3db3cc975a33b00a829050c4396c6ad7a4bb038124f73b530a628294b5082cf81f11b3f7334f30007b4f6e019aa5da1941e1fb3cc001ed3db8ab0ecfa155248162019ee4cee352eb370360703e8809d2ec0411f32945825b3b4305138f31e3324648003f4078c0c041e6000f64c73091b626444b19630190c90004d8e3c478891b6608003da2303b53e9600011922f914554ac46d8db000f69ed9aa38c7c81e0495e8618a51fa0c8194f9a5d04814cf7155000f69d7bc0738819989f414900c35a5f38c390003d97b4f6c25c0c09d24c2298231a0040283c32c6d02bc033646adc60550f4cf4f9c367808b41025d5c7196318b43a2cac3e90c376ab55908918ead95b8d61b00005089486d199ee2ad5642006f8d85542d0003d97b4f6c008053a2c9c3ea0f5f42240a0007b4f6cb01921685551680c8370504e0a0144014e6af11260890aa13808030003d9,
  0x2c6e352e8e375e088101a9300d180e0498f6490291e90a86acd08641c6001ec8a111ec00d48007b26a60643b4ba38dd79240b0081c29e6112758718007b2f69ed9f2818efcfab464bacade0054760088101b26552da0c1800bc99c0e0490a4ed5051897131d0440993a22317d2ff082e3c044645e643c8343248438c718007b419e0740c3e87c8003d97b70321d9c6354975911a975e79892022040149711a9000f6a0643b3e86a52ebc00c8150111f25dc124d48007b2f69edc038190ece31aa0ca6a4b192434281c72020044e14c02e211e0702aa173d0208430544b058c003db818fd8d53223cc14c2aa5f3e44f2023f442e02263207000f686d2ec05e088f93c03e4001ed40c8767d0fdbc07820f81e2ec408e202a9e645e30103bc4352150d480046485450a2f000ab0410088a2c483ea07000f6d3307d3a47644b9e6000f65ed3db40d031c5af100b0e9fb43b1c8974c90543ccbd09201c3487b82c992,
  0x5ca5c03381c4baebc3d0007b2f6dfb43b4ba361d79240b0070112e25c279c32054356360003d97b4f6cf91f43f6975e0054038088d596e0c8021c498372028595bef29a41c822341b0001ed3db8741e0028015ca658b80570386ade01230c89a4638007b2f69ed92a271031c5af140c628c280508c1101d43a8771543d25d248161d79ee4ce06c0e2010fb35d13984128021c319328afbd2214d22c1e8003da7b70ecfa1fb4baf002a3b05e92d80e1ee76b1d06837629a33c74c320f4001ed3db1b064871805002794da1968066a02bb8d3646ac2a87a02831da30e41420899e814000f6a060380981402304a3e6cf5791f88a025231bdc8a21f4400b460d192179064828fca48c7000f69edb2a0287c979b2b02c050003db8180e02605008c128011f367a7e1dfbc045a2652eb2b3a20523187d0386ee32889218ab5590c71bc37d5b257292050003db0f41e19533d0e808934bc00f4001ecbdb874fda0643b,
  0x3609d860a10f6c414a15f8524180025914910d2c0190d41c4d68e4000f69d7ba6794ce1d63a875637c003d97b4f6c718f57f2ebdd8bca798e984acc58fd2d9e7bfa7d41c0ef06d0c4690d186a0aa775328470e6631c6042062838380007b4f6df20956601c83cbe34caed9db8950012e20e8701be7783800025438c003d97b4f6e63be94ea37c138354224e43907e618108b997e0627743886a35a4d06f8001be38c6f8007b4f6d08265050154c49fd08038c003da0fc1c9861de4dc109e8ae70d477639047930785da3d393c8a4a98df000f59ea0d8000f69edbd57aef60013bf73600c020b97f60320607a8370504e0a0144014009cd36865849c030aee30d584e09215578a134d2089e0003000f69edbc97aaf5dec00277ee6c01804172fec0640c0f506e0a09c1402880280139a6d0cb09380615dc61ab09c1242aaf14269a4113c018e001ecbda818050954042701e81b84f8060fcbe97c18e36002801,
  0x20c001ecbda7b6f381dc1c74ef48ffbaa072eb586179142079771800a40d4f73102bf0a477bae768f4db88d1000f69edbcd1a23099c25d092fe02506614910ccd21f4be0643043f3107b8128c2000f6cff8c2184001edbe4804881fc0273de8363887b7ce752050191a2001eca5a1840d02204830087c1207c41a308003da7b62c64d20d3dc87ddd8417745c9dc3b61840001381b44134e218b1000f65ed3db671071d38a90da188d21a30d415536a643dc2000e38c152001ed3db4060eca990620ef92013b04dd2d9f54b57682a5dacd1152001ecbda7b6ce1321ee8e21ec0e01b04e8908e9d4718630bccd3083128af8540e2be5780f950b3808a95824047d4ab721523ce03151320b015f86129630858a8e59a48868ac7152001d590775a41c003da7b63bc7836351e4a4a980075cd64838007b4c3c831070a4670d73110bd1153688620c0004a082388430001061c90282dc45880218838007b4f6d321ee,
  0x76a834290570b11d25ab25362678d20f01de2843d85e6d4881973f60325453938c39055c28c9903c4490faf926a2188a8fe3808f0a194220a32865aad2d646819a52290b38b08aa704594b41175b0b65698eb194000b39616fa5840001b9b2880c49771480b90f958000f65ed3db0770701d1ff2eafc43201e1426c4cf17e0bc1509138c3487b9da86196ad05970ef032da8a89581f421843cb468e488003da1543b1b49b810c560000800fac2a5a151000f65ed3db6700ec1d17503c5f8911ee0a416192a6e14252c0001b94c624c44e1032488003da00ece1f9a5d804979100630b0fda1ecd93d401c0003b074e9c0397575241c0f0ef1e03082b8585d29782a8a164a01c003da7b67b942118184001ecbda7b680c1d848068418bf1ee08887c5208662f11588c0a4bc2a4003d97b4f6c3844667ee286f90c152f2c328667e6669018c27601525b1a31a2418f70526231f00c9ad0e0001ec81c0362c4c0034,
  0x244fe88b917000f4198122000f69ed8377629965b117033028ef4c876a8425ac94804e913749883245c0023793e77475c023827503a917000841118251d6001ecbda7b61c839baf39475c4508b3849d4428843b51f80cbea0dccb01b8007b401df33af762e99e53cc96c25475bcf71437d9c3d17f5261da3d306e3285484f0327e91b807000f65ed3db3d6995c90720e6e44e51c43b02284291709e0dcfd22a8d84cc3886a346e303103004c77c1230d032cb09115c4560dc0019132a178998002b61c5963ea2b8e3a60cc224400061b0c620e35159de81a0900c91704ce30389333ba45c0017505f30d1515c22e001ecbda7b731c718f5194e35fd2650e41cce21d86187286188507a108453ea3c0c40350193baca0b50eb0002a40ca37220774bd82f19400096c0a3bc2a4003d97b4f6c3838d254cfdc544621837c5480776052e5b3f32443282403420c5f8f720d08815d0fb8c10001c003d97b4f6cac1ee
]

private def stream2_1 : List Nat := [
  0x380a8c4170000f65edc43396881fb4c83de836053b50f6722389630b5104291b02ce5b80025f968ec077cb696a58c003d97b4e9e0e0a7752f2df9bb0754f3a5b3ad7a4560779480a614a68bb53486c23a0612ce58da00a1887008e5389032e384f0394ed32e599112d05d97b01e14e001ec84741c078bf03503e939292561ba5a00005e33c6703316700056cb28007b256c2f069332668cf0622c6001ed29668056c003d3768eb9b8958000f69368a70b68dd3701988629c003d97b4f6ca41ee4c80726c81b82a62c538878907203d8a7000f69ed8a7032620a58250741f45c41752e1b1f50fb04c6555028250aa105e0a7000f64e530e14252c001e3450c384f0b8000f65ed3db80e72e70a6e3981ec363ea3901f54b8b86c64a47b29350829c538007b63e60f40614e2e1492821ec2e0000ef1e0308a40007b4a81ba0f71f2a049a8007b21c43503b04c09d541a382ea9c318260003d5fcbaf74cf29e63cf,
  0x7167b80e01b9906197a1806820e8923ea5ea249d80549512da70199722191c9a641be329da07b1c02c8ea3100fafac404b72c5058798007b63f879a7f50a2c85900052aa48940e0000f68779181849f5b18ab1be00204b0b194001ed3a920e3bc8c11a6c69fc7b892000f69ed882128eb03a88b0a414e053895e8d041c81e41c22c003da7b67b80e01b5e8c2c2a4094c022c003a97561d4003d97b4f6c0480e02001c53be675ee99e53cc79e489fd06f670244491c00ea7206501915222d328850e4754378007b4f6cea08c89e9d43fa650b08dcef110194001ed3db15276932872116001ecbda7b63d4950ca4ca1c8399d739422845a75384214ed0193a82464fa6e0de7923f86a0de001ed3db22f1199fb8a1be28c4b08e14ece10fbf32dc064b820d3dc5f11bbb50fb1c62026c4ecec0298630cd2da3a15a2223817c2f60a229c000477ece3a599680885c8822394768f0700e0000f64e51c80f65f000025,
  0x2226a094cd10a61497a32403c1f504911000f65ed3db716f3de5b383f4258a51470a20a50b20a466eecb5bba76cee0948007b4f6cf70f379e0700dbcb5e8529859fa13c1f4388604c2444003af794ea03ab307583f8003d97b4f6dd33a7838fe47f38a116444d411776014c294d196c6acd92f4348ed40f06196a489a08a1148e253691b99a194458007b28cd07174072488003da7b6ea483a581de218523634b216176929516a3c628ab54445c003d97b4f6cf701c0373657a14a30c60049054223008523400e271a4306e222001ecbda7b6ebdd803a88cbc5c59ee6832d8923ea9572a0ccaf50c8e44042641bee4d873107691c4404b72c5058888007b4f6dd4a6420ee5c6fb960c017dc9b405eae444089232896430892000f6c410947587083a8f30a7344292f46480783ea091fc001ed3db3dc0700daf46161503ea601e6001ecbda7b710c458f38149b9a0ba946614d7a01e9325cc1c88b000f65ed3db,
  0x46a8f4670ad000f65ed3db74f070491a822e9b5a03b09a214c293f329451e5b3b5364690914b50c23bd4b0a180510dc4b24072278bb4b9010248003d97b4f6de49ee03806e6caf4294618c00920a8d001d3b038c1c65b06e5ea40850c02886e258589e44e2dde5baa0c8f39d6cab7a47d4ac4af124001ed8df768a5c90c4e1e44d65810b1f2dc54328516e2dc004b126a71cfa90b242dc4908007b2f69e4ba50ded060b4aa9564908110f0c8c51310df2f821dba0f71f2d8c8100074c3f8888007b2f69ed88b1fcfe488b8a6704a5f99ee41a6a1dabbb2c4078b43b00a614a5b1ab3646923a4b50ca1847797d14310c5238999a46c458007b2f69ed96e6821f0402337ec55d9616b5ea4148aa3c46c35cbe8002b65b8003d97b4f99dd338770fcddb16b2e20cd1040214897cb40007b4f6d7a14a67015c29a1f5da6a85207c7f0191103e74671f0fc9620000726c94a44087c52129000f6c410947a11bce108f,
  0x3cbd18586e1001f482121000f69ed88210c9b4e31a80dc7b97a01c21c001eca2c0e81e43b9ca21e2b633a0d2522b4003db2582b4d60640cae253481b14a8245680015a4845210e15a001ed0ad0d70085212119c19c2e1f438c51da012c000f68569fb804338908007b63e5fc89e8ce28c811040cebd41e02c42843c003da38c9d8820007b49b5321a8204001ed3db1ac61d7a839074e250a81e14abd13006e0aa6a87c8000780b01f18542a0e86b0007b28cdfb30119c001ed8ad18c1ac52af542cfd8568007b4d05352339b2295040ad000f68961117810b91607431b1a5303b676e248003da7b6fe84591186f19c5188e7f224894b3843e834f73f329451c28bbb2f9055da9a82d027843a6c76014c292768f92d8d59b20cd1d25a95a1deda4be87f8862b4fa8b78b72e4c2849116000041042ecbe0ce8412b25191d0b7000f6dfb0475eb1a0b88f22082b49f90f46c8f51e0d615a000a72df15a5647eac5,
  0x7ec7ec2c1ee038bd0a518d3f40b43033621e001ed3db406718249fa294484003da7b643c372f43640782eb3621e001ed3db35e7182e9fa66c51c878007b4f6dd390e21e25050921752f2dd83aa79d2d9d6bd22b03bc769355eaf95fb3410b0fa1af8ec21c001ed3db0b819c35a886d480da093226a001ed2644dc16035be5242001ed90f2584841e03e5dae243386435843c003d921e3e4e508e21e000410862044b0003da7b643a338a311c5f04f10426a1fc963414dcfd833af521c001ed3db26a7b8d40574da6ac9085507ce249a8007b60700db095e8ff0372f526a001ed3db21c1ec3f894258f9da0a6e760fda6ccb65ea7b9da85c3512d5350ef10c5b8870007b4f6c35be55ea161f403c0580f9fb1ee30a8580e02510c8a0c707d010c38960007b64389083c07cbb5c48670c86b0870007b6bd4c3868072e24908007b4f6c9083c07c35984b8921c1f4d630b0aa070f710e000f6d7a98721c0e41d215,
  0x924e365e0ad000f65ed3db3507ad32b920e41cdc89d765472a270600e2228fd9919792f4878007b4f6e339c64ea7e849930464cae4a93c21c001ed89281a6acd91100d23bc003da7b63d4950ad4ca6a1db9103baed8ef02f0d61602cb2221c10812b8976b25a5a8ef15a001ed4a394a9b4870007b4f6c399d93a4ca84c0923c81c436a763ba9b449c9515a0003586e3bc71888092000f69edb8b116efdcd80a124fe5788ad21c43cb405c1284a50688b000f6c2e1ac0c8195c481b41a2084b2094d22942e0007b619c3405c7126a80d86541a2084b2690b8001ecbda7b6eecb410f12828494a203dc8cdfb1a82debd5db3ea0b81a033bb84d46cddd08601014d3b32c0fa5a0003da7b643cb11ac5ea191fb3892d006cf70575e8c90248800fa614c52280825a0003da7b6c850187e092fe0c688205a858b40007b2f69edbea0ce1a0d53896421940d87e0fa7b9921ca0a62392f162000f69edb3810443d7a921,
  0xa0fd896b402de020432091001f0ea10f0004441c3fa0e8319dfbc0070001ed0b60d60e1fc81d3e8cd8284d910c7a1a01a821c001d7bca2220f5d33f23bc0e01c0007b2f69edb27124fe5f301d04408005180038438d632b80443cd40693d06c830092000f65ed10f0c8e257147c682141a013c4122003d9d221e001ed0ef3a275a4f8981088c9a010f000f685b06b3d02b4d410e000f6c2e85f3642d8003da66c7d09e0506802b4003da7b6445d33af762f2a5b0ad124efdcdbc07382d8d632b804438d40690d465d90391108e499b1e9254248000ef3ba744eb02f09e1424f88442e438003db0d67785b2330a10d4ee9dc38c1a4371ab16c001ed3db1246b195c0221c6a0349973b8e45c91eb0650d4490001de440ee9d13ac0bc27c9f10885c870007b427c499d93a49b44c0ef000f6c358923bc6acd91100d2248003da7b602856b381df19c8710f3ba4401784f3bc160f5a657240a412873722e325286d,
  0x3b021c003d97b4f6c3783800203c029e532ce28da32735015c9508b3566c84905503e0841181d86a7ddc617e0c47cc8785d25221c51886148201a3215652828138798ca4341c0007b460d943bf7821cc5088f438cf5090250a0278600742e4515e24632b256922a3519621c003da65221c3982567c1e4b410d13e5151fa432923555c073000f64398610cc5bd9f07921b1942503c68c864470730004049810d000f642800845e2384f2fa0e6515a634921a52521ab81aa1cc000c00e821c2f00e0085a1e218d0a009631b462e44c04f15928a90c438007b2f68b5c348700959f0a16525a0c180068e97e319308ca1281e346432238b400021043555930000f693726d1484a40009412ccf4878007b42084326d21c001d7ba6794778ee850124001edc2e5e91a4458007b2f69ed88b1244381c3f97cc07411020014600d49ac03843cd40693d06c830038000f65ed10f42cd04410862489b57106421e001ecbda,
  0xf6df9ca131703511841074e367592b0dabd9a1019110e3c988007b2700df08c118001ed3db40729d458f618aa30958007b2f6c9892813e1582d1b03489c42f41d33c188940007b2f69ed9ee0360726c980316e400cce10685e5c682d0e21a9a1a2334721e06bf30c44a08f92b334a002e928000f65ed3db262644f709f76a5a02b9a43601899738d4bc6780cbb00babca5b3434e2cb4288448e9070bf0de0684488acda5644c4002ae566364a10de470378003d97b406c0e4d9316601798199c2bc81a02e2f2644003d97b64c66c81b038e40c018b0333841a17971a0b816af02a4d0d8789f7e7034a418474e1b831190346ec25b3b49a93588a931000ead2cbac320002538bf308001ecbda7b67b84fbb52d015cd21b00c4978cf32e7601765b34365b2d54a3ef1e060db623b6ec50c98ad12620008910984460c003db3670740cb43720fd8b40007b4f6d019b306a065c81490001542925b13e0004c897,
  0x9ba1747e0007b26440c948166ed03686240a68c598007b2f69ed8307d49c5a1c1c7ec220f70550ac1620547c406064d20490a66212fa5d0cac10fd3100822044ea0f060001ec81b038600c582d2ee5e41a088000f6c9408c1f80c11b85a0ac065c3a704e301e50bf31d6842444d99a3035d3c890eaf7dd6107060001ed3db26314da1a7176014e68bf68392d9da9fb8e819596b8d32880cc98e67debccbc019060bc9a104411039c8ac44565368180004a2934a60e700039c732b21cc001ec848068e317b17e1100642238f328001ed3db4067edbb1093069317b0e90a2534c9800942fcc98a230493666acd1609035c9b0c74ee443f875378eb04ea5826200250992000f65ed3ea42088ddd87f608c31c68393f67e82397276cee1dd0530a46920e862262001ed3db3dc06e6c81c324fce50c0d26288c1d38d82ec3c3886a80ebda448f61f8a3146c271f800098991262001ed3db4cc9c5a187f838fc4fd992,
  0x31e0b80f0444a893c6e8dd00044884aab1f8001ec8fb37c219c78aa6e0a947b8aa0004e85536f1540014f29d1ee3ec003f37d43d87dc1d46e27c0cc431ec0007b41d0a427d2c0a41f6001ec86e1e4064d68553486c03105d33c3d8003d988627cd21b00c4174cf0f2000f65ed3db3dc06c444d9038600c58fc7d4e38318346184a050863000f69edcc974af241c0874073841706388a219a39790d84ccca0ec1783d9f00fb52218c000f21d8644760007b4f6d42a825082f05e0007b4f6d4a1483223c87da843280014d2911ee644003d90da1a8d1979000f65ed30c71ac40bccd302657c171285e53a8a406d0c4198d19fa40ae9dda10796cec09400010e3f1c71888862900cbee5ec5c02a347336680350fc00021dc83e703257dd84e18112d81a3462502ccc40007b21a8389a30c466a6e85e2500007e40d886066699880743f0003d910e070c03907ce57c0cbb09c30225b03468cc3c598710d468c3119a,
  0x7b621c0e10c31a2202d86b5eaa505f8710d84cc304aa71ac5e5583410c192708ec178a053e8ab0b6001a38861487140bb174ba1505f8007b4f6c3681f03804d78ca7354bb40b8652943105f9fa14ca2d518c502e001ed85b038bd4c5a941ec1c49986071a680040349c216c003da218d1c520867ce151359f462a19436caf3083d8003da7b6fcc2f86e3f67d0e32ed0772bca930c3082842d8007b20240701087506c4391198ef981810c0c63d82d84481416622c7c10c69220053060001ec85a0b6158d1c850a46c02f19e3341882d8007b21122281910d101d84d10a614a5b3b535a6923a10965cc9450844000f65ed3db0ca3643108f14280ce432120a1f89ca0c0684240041c7ec124fe105001359c84d41c2fd9c734721611d550e91968e46c8007b2f6a21be713eec029cd134a6ce5b3b50c51d1c6b2e65a3f06e8340905f9c604471ebc8430807de6f8dc23b1124162faab55c364220006ec399f7978,
  0x4b0c10cf3b04232da5ac74236ac05f87f1ec460853568be42e178170008e1550cb23000155ab32143d8003266ccd9c7e8bf0001f83ea6f1560004d09742216c003db83a6a82a817000f65ed3db3dc06e6c81c316600a51865e816c0bce97d44905f8710c01b25544e4ce9764319814c1904bbb096c04816977708208628c41789f5408ab0240003f07d442314000970f6754eb87d12e001ed0c22302993e8a600047c90293188001edb455ea0d0091e33153866480895ec39da07d100c2632094216aad5515c024001ecbda15c976430543f4664cc06417e001ed3db0da80cd50340ca7ea0e15268f29d45886148310570c55462b8003da7b62fc0b87138c18133a5d90c7d1d81fb05b2be5b3455eaed01a4b73c7384a6b9022845959817000f680ba5d0a87d016b4710c29135817000f69ed86d4086a81a0653f7070a92f568e2185201772005c003da7b6fccc905f0dd034e320307654a0828b3742fc003da,
  0x7b6f9978b8b0246a00b87f1760780e3b51fa4252e98a406615d804190d2d8fd4741a0dd8a68cf468908a181200012424345212001ecbdb0a23f4368623566902a8fd000f65ed9aa5da15432849366e390885b1fa2310b9c1466020b58fd000f644108612efb8e83b00a72d8d20ab8e842590a051fa001ed051090810c2866608144003d97b4f6e7494a30cbd0298574be975021aa10c290328556087e8d983974ea2cc03893203f61e89413285c839c12323fd518bb000f69ed8872181fc0e01e76a2ed2eb8d65aec029053090145f7cb664a6ad019756ed1d050b0490c55ca68e90fe001ed3db1762197eafc090c1101866176001ecbdb716fb9d80520a72d8d59a48e849031109366bb4040482da2ec003da7b6528c32f40a615d2fa5d4b4810430a40ca154e29fa6086ce0e03974ebf4a9107232a2c7faa15462ec3f8007b2f69edbf30d72845b0170aebd0d581c03c155dab845bc7d0d208210c83891062,
  0x73707c413a0416339cf8343eae74168007b4f6c5d9ac32ee39fb02d03c070249ee3d0080111a90101802f1b2010001ed07109e0fcc71fa010191c847b0100010b88210c97d97808720c423d86d2824011fa4348234c388008c83da2f8e1214aa4368007b2f69ed8fd31a528f72f15e80b40d9800da1c43032d4ba99cfa4e376025c534b6392ed047ab08be4284003c496930ae02d0006380411461c1f440309554250400007b2f68859860dacb52ea679d2ec02a09714d2d8fa1c976849047c5f1a06988a10a01092d8703a0fa2010b8db1041b4003db5da0d01e15524215032a5d216001ed06b16c2ec0f01c3d02ec003db1fabd05d86e38c2ec003d9040088c00fd000f65ed3db2946197a18d5e27b81206e9b2600d50da3e80d016ceb94e1fc32065712d18508bb000f68dd1fa5161fc003d97b4f6dfdb8b656c80e981d0440803585d12e265839803e86f5c481c25a118040683d0844bfa3760805c003da,
  0x71d17c2510a8caaa63315055a05c003da7b622d78812000f65ed3db87506e6391102402a178170106a00db8e358fd82a81e1fa0801101c092b89c4c7b352bb1da8628a0d19c832d76013c1fcb65e07ee3a4cc8be534850d548e020003d97b4f6c16af103c07024bb530a80cc50570b0104d2062074974fdbb096d1d06814d6ec3a467a4403c0001d039712d185083a000f6d7a0530ae97576865078484168007b2f69ed86b16c06c0f01c3e8ed4672337ec23cb797f76c181dc02d044140fd0670d0bb0d50480ca7cc0d8007b4f6d7882d05a001ed83a072f21d2b0f71c16c3589f068e24f9bb00a62525b1ab8e93526b45f1c242954860000f69ed82d03c1218785b4233a5ddbba76014e5b1ab8e92d62f8de5603b485238512324659325a492ca702d000f69ed98a40611c339fa05a001ed8fd30cbd0a50530dd141769aa0aae241a01b05a06c003a7072ea5c49901420d0003da1767ea280557e6194b1269,
  0x3ba1b818b4200a001ecbda7b60e1fd830010014f280f0026d0cb42d35015c091b23562482a82203a0800b81b03c054168048402805101c842cb1da96f09202c1f8654bcec25b4b523c3b9b2801000f69379fb8b00fc1f80008c141832fb3f0cf8498860f8f9c86b350c0d3a3000b000f69c700b5e67d002004000f64508a411ecf9c284f0c4cf40a8007b4f6c0201565a975a304f3f0bca3181a0e26c8020007b2f69ed8650c4054029fb3e8698fb9f874e0f00e421464641da804104219d81b221b2da3a06d8be6f0aa0ab482abca3004000f642304a0a0004bc18f3f002c3130665a974300710fc23cdc80b00117c8a10a0d00fc87b3d556aa44c8e12a0ab43880049691c6a868000404a010047e1800022521e7cc4cc658c6422332a955a540240000ec1e03a21205a001edb2b3b22880f0007b419c5b1f13e8188281f33f40fc0d8007b24aa1a82344ac22102e30f0264311c93a67cc47c1f1282da31b46,
  0x9188925b189318fd9fb83b3dece5dac742ae3f08aa3c4a0508280007b49b5940640ca0600cc7d362ca430818000f65ed9744ba97c328864dece6229c4371028161810f67be460500010fa120544be9744343388a12800022870119f22220f6124003db044d0cff47308b0ae11a028721a41100087d0902a02204400021840318100001bc36e210230007b7095a18458eefd9ff98c13027421a24044001ed3e2016fa8101a92189b8100007b6d0a1c4230380480c820000f65ed3db65076cc087d05c994c60568ec070003da7b6ca4cfc180ba6f10108a08a0b90e81200017e1f00b000445fd3af74cf2a1a095016014ec1bc0e40140047e08a13825bf6856630ee2263bc10c36222872260058007b2f69edbea3bcfd805c562e8016123429320c426819318c31948407da2284ea1900a000029dd4200a8028007b4f6c210288f083911a1001c2603d805848d08268312e40c90ec4f6523724d936016001edc72,
  0x4207c201740386a45188e12c081802ff0f6c4c114240ac7f8028007b4f6d940180327fd94845900164110007b4fa9f9a6e040001ed81c0450020cc3880426c104737970921f0180a87fde6bf6442070003da7b6f89f500b3fc0821c4230380659499f83017589a020ac1164fa23038001ecbdb222ebdd8ba6794fea164b60be1001004e09a630190ea3027740cc240d27fcf206a09a001ed3db7d4e29f819f8e6ca5e43a50bae9a01273446274450914321a4003db0961081004d0be7fcf206a3ba0a4751720be001ecbda7b6faa6c00b3bce95e4c7505083888cb52e40c5da8333bae0d6d2dc0d418a422751222ac2f8007b6889a149f848080003d900a08c1081f0805d010049352fc886050870119f207b70e891fb17f0be2180c06a0ac4cc028007b4f6e229c59907be053b57ce9b9d84b68e855c7e1154a08f0a105f000f6c251fe0a01a82b1330a0001ecbdb03021a11c45388714dc0503021edd802e,
  0x43813c0017131409cfe03c74e61cc802511e29050a1c09c001ec91175ee99e51de8681dc3a079466848df1b64361f018a1c0620002104b04261dd7bca07a12c003d97b4f6dfd1110460840fbe60806a4ba2e830aca4268557131f44a0620409b97783b08a28c473284308657fc3884a3a83d97137209e4801608a001ed40b7612d80722187108d96b2892005822800870088000650c80740b0130351c0d8c5e1ce4595a140490918a6016000f65ed3f67ee09dfc97176a11e3a4b53024700d36a1feda4430a33701ecab91522c9286ba50478508070007b2f69ed81001c015f33af74cf2888c347f40882004c2e80bcc09dd03213612045336ba9c3b290bcfda012731142610e805000fa8361e03b81142280006c0c8c604c000f65ed03d09812c213ea3c0134ee82f09e5d8b996d03208854b2893ec4e460810440002b06a266134003da0640d8ee3080d87741797b5fa06442b28044001ecbda7b601426823,
  0x90221d7f81f0000d81917203a001ed3db714014da19664e15c2c02104a0c40d02303f15c160660ce074521a965003c2b1ac034001ecbda7b60a99480f3590d42b05534cca10008684628c139b762ccf12f0430f82523145d2ae4340ec618b63487124903a001ecbda7b6f98c09748b60b9741710ac0a9943448460a8003d90780b05088f14803d0d9cc8700b0003da4dc2584a3ac1046dce187d6781483aa5e74e188fb03c000f65ed3db7cc6a4c0a6e8b6251743890aa0b00002109644407bfa042001ed3db08a03c2583104607e2bc3509c198339ac09a154fba0004e10cb92f721ee34128a311c13d0cb290780b0869f38ca094003d92e65fc0e97131409e2f1030bed119e0a104e0021c4238b8cbc4f0962265682f8000441780005d1422919e25f870174003448710942e8007b41500e971314138138523f87dc1e03b0c461c878254dc13c270007b2f68b996b08609427a6e12c2097e8540002845208f,
  0x76014de84b69171d25a8a11403c5121576dac14051be4342189383368ea909d8f7922028003da7b62340780a01af21d2b2e71ae98098192240ec6ea030140001208d11e430c826f0a6090003d98de6f84325876014e45a6f142090003da7b6d091142401615c2983901280cdabcb032f3d79bd07ec0d5a1a18140f9046821000f65ed3db0f10d03b3fa37ed091142401615c1ca0336a0400caf30b31f18d010000f6dfb035430d0c41810000f69821fa2e4104048007b4f6c88baf762e99e50788681da5b00900c6d0cb2f10b00f4030007b4040030237f40840f8245b65b1dacb51e120e121dd6080b8b9006000f6410bea04a1663e31a042001ed2db049299c384d3ba0a646222805238178192f4094003da7b67ec1e82806a80d6dbb50af2d478483042001ed3db084024da1960b00841eb8b01200004bc80200180f823064075c39dc94c134ef1dd7d41864648a804165362631020240009a10e08c003d9,
  0x3d904202807bf30266fa37a1810c064121c97fcec0294b69172d4508f12348853936d548fd8268f768ea989d80a00027236a1e066090003da7b61682b8534066d52f835033009c8019000f684688911e4310f2217ce11c29a720ca135972f203204c003d901a6fa3788667309029a5801e0004688f2189653785301a001ec83e072e9dc384d0aa09032bf3796ea4d8bce
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (1248, 0x1804184, 0x400000),
  (1247, 0x24000000a4, 0x800000000000),
  (1249, 0x9001000000000000, 0x4000000000000009401),
  (1250, 0x3001000000000020, 0x2000200000000001201),
  (1236, 0x900, 0x20000000000000000000200030000),
  (1252, 0xb0021002900001c0, 0x0),
  (659, 0x3021000000000000, 0x2000000000000002201),
  (1164, 0x4134, 0x640000000000000),
  (1253, 0xb041008296004144, 0x600000000022601),
  (1255, 0x3001000000004144, 0x2000200000000002201),
  (1256, 0x3001000000000020, 0x2000200000000001201),
  (1258, 0x3001000031000120, 0x2000200000000000201),
  (337, 0x3001000031000120, 0x2000200000000000201),
  (650, 0x42000000409000000000, 0x900000),
  (784, 0x80000049c0, 0x700000000),
  (667, 0x410000b441000004400000, 0x1400),
  (846, 0x100009001000000000000, 0x40000000000000000009400),
  (323, 0x10800b001081424040834, 0x20660c201009201),
  (199, 0x4010c002401480024024180, 0x20220c080000000),
  (683, 0x401000004010, 0x404000000000000),
  (732, 0x400000008041e0, 0xa02000000000000),
  (741, 0x9000b01024000010, 0x400404010000000),
  (771, 0x401002000000, 0x10200000),
  (863, 0x9000b00024004010, 0x400404010000000),
  (885, 0x60000000000000006820000, 0x8200000000),
  (945, 0x20000000000000046920000, 0x100000000000008200000000),
  (1006, 0x3001000000000140, 0x20000000200000000002201),
  (826, 0x1000030016900961209d4, 0x8200000220801002),
  (203, 0x20000000000000086960000, 0x8200008400),
  (687, 0x100003001000000000160, 0x20000000200000000001201),
  (349, 0x1840000000000000000, 0x10000000000194000000000000),
  (348, 0x9408b840000000000000000, 0x200400008b94004400000000),
  (171, 0x4020400400044024180, 0x20008000000020000000),
  (204, 0x3001300046920140, 0x200008200004601),
  (207, 0x100003001300000000160, 0x20000000200000000000201),
  (228, 0x32010080120249c4, 0x200000000000000000000000400000200000000),
  (350, 0x9011000000000000, 0x4000000000000008401),
  (249, 0x2020206000002020000, 0x10000000000010000),
  (301, 0x20000000214000002140000, 0x1400000000),
  (355, 0x80800000930, 0x30000),
  (167, 0x2008292008000000000, 0x900000),
  (357, 0x2020200090002020984, 0x10410000000010000),
  (318, 0x20100004291000002160000, 0x9400004002),
  (360, 0x100004091980090028864, 0x9041014002),
  (525, 0x2400a4, 0x80000000),
  (566, 0x8820, 0x400200000000),
  (661, 0x200c200c00002000000, 0x40000000),
  (671, 0x14081000000000000, 0x20000000000824002),
  (678, 0x2004290008200000000, 0x924400),
  (679, 0x6001286220000000, 0x2000000000000004601),
  (662, 0x40014091000000000000, 0x900000),
  (188, 0x2010000000009f4, 0x100000000010000000000000000000000000003),
  (361, 0x6600600000004000, 0x44000200),
  (334, 0x800100009200000092110000, 0x1000000200),
  (561, 0x9004000000000000, 0x44000000),
  (670, 0x82040000020009d0, 0x20000000),
  (692, 0x40004100, 0x84000000),
  (189, 0x802000008974, 0x400000004000),
  (174, 0x6000000020009f4, 0x100000000010000000000000001000000000003),
  (233, 0x200024, 0x42400000),
  (297, 0x820, 0x12000000),
  (194, 0x1100000010000100, 0x84000400),
  (219, 0x8008c00880000000000, 0x8400),
  (271, 0x401100010104, 0x84000000),
  (231, 0x8800a00020008830, 0x82100004000000),
  (300, 0x4100, 0x84000000),
  (307, 0x8e00880000000800, 0x2008000),
  (1, 0xf4, 0x1),
  (175, 0x5f00c00330050912, 0x10010000000000000000000000000282046000201),
  (42, 0x1100000031010000, 0x1000000000000000000200000039280a080201),
  (180, 0x200c600c00000000000, 0x0),
  (60, 0x801100010000, 0x5000000),
  (143, 0x810, 0x1080000000000000),
  (217, 0x80428004e0, 0x0),
  (191, 0x0, 0x8000000000000000000000000404000000000000),
  (106, 0x4c0, 0xa00000000000),
  (312, 0x2000000030020000, 0x880000000000000),
  (292, 0x600600000000c50, 0x5000044000200),
  (310, 0x6600600002000400, 0x4000200),
  (315, 0x400000000000c40, 0x4004000000000000),
  (317, 0x4000c60, 0x2010000),
  (326, 0x4000c40, 0x40050000),
  (329, 0xc000c60, 0x40000000),
  (344, 0x100004091000000000000, 0x100000000000009000005000),
  (345, 0x400100004091000000000000, 0x9000000000),
  (412, 0x400000000900090060000, 0x400000000000000000004002),
  (422, 0x400000000900090240000, 0x500000000000000000004000),
  (423, 0xc20, 0x400200000000),
  (453, 0x80000004e0, 0x400000000000),
  (454, 0x44210900690000000, 0x40000000000000004202),
  (185, 0x80040000902400000000, 0x0),
  (484, 0x480, 0x800000000101),
  (491, 0x2002220e0c40, 0x800100000000),
  (555, 0x900, 0x403000000000000),
  (557, 0xc000d70, 0x80000000),
  (562, 0x4c0, 0x80080000),
  (573, 0x200000002040000668e0000, 0x8a00002004),
  (192, 0x200800001080e80, 0x400000004012101),
  (211, 0x284800019cc0212, 0x400004c00000101),
  (324, 0x4091000000000000, 0x400000000009000004005),
  (342, 0x800100008031000000000000, 0x3000000000),
  (164, 0x4000c00, 0x2000000000000000000000000000000400050000),
  (197, 0x2040004000009c0, 0x401800000000000),
  (284, 0x800000009a0000009a000000, 0x0),
  (302, 0x401a00000010, 0x8000),
  (417, 0x800000009000100090000000, 0x20000000000000000000200),
  (247, 0x0, 0x1000000000000040000000000000005),
  (291, 0x4c0, 0x800800000000),
  (16, 0x200800000010cc0, 0x2000000000200000000000000004000020000001),
  (243, 0x50000c211410011440252, 0x400000000000003004204000),
  (244, 0x940, 0x22000000),
  (293, 0x204000002010000, 0x2000000000200000000000000000000000000000),
  (316, 0x2040000020409c0, 0x8000000004010000),
  (341, 0x204000002040000, 0x8000000028010000),
  (184, 0x200000000000cf0, 0x2000000000200000000000000000000000000005),
  (290, 0x10c60, 0x2000000000200000000000000204000000000000),
  (441, 0x2000000800400000000, 0x44000000000000000000),
  (462, 0x3000000030000810, 0x88000000000),
  (461, 0x201b005c08400000000, 0x4000000002000000000),
  (482, 0x41800000, 0x8402000000000000),
  (492, 0x40000000000000000000004081c08402040000, 0x80010205),
  (481, 0x400000000000000000000000000801000020810, 0x200014003),
  (495, 0x40000000000000000000006001c08432060950, 0x600000080010205),
  (512, 0x950, 0x4602000000000000),
  (516, 0x100003001000000000000, 0x70010200000a000),
  (556, 0x850, 0x200400000000),
  (311, 0x80028004e0, 0x10000000),
  (332, 0x420000000000000042900000, 0x9000000000),
  (11, 0x1000000020000cf0, 0x2000000000200000000000000200000000000005),
  (179, 0x100003001000000000252, 0x10000000d00000000000000),
  (218, 0x10000f0d1000000000000, 0x5000),
  (351, 0x2000000000600000000, 0x10000000000030005),
  (385, 0x100007091600840000000, 0x600000000001000),
  (517, 0x6000cf0, 0x100020000000),
  (558, 0x1004000011040000, 0x400000044000000),
  (497, 0x800082000850, 0x208020000000),
  (424, 0x1080100, 0x8400000000000000),
  (19, 0x3000000010000cf0, 0x2000000000200000000000000200000020000005),
  (121, 0x3000000000000cf0, 0x2000000000200000000000000200000020000005),
  (198, 0x4210800000000000000000000000000000000000000000, 0x1),
  (2, 0x4210000000000000000000000000000000000000000010, 0x1),
  (215, 0x10000000000000000000000000000000000000000001, 0x0),
  (226, 0x820, 0x12000000),
  (148, 0x1200001100111144, 0x2000000000000001),
  (227, 0x11801100000920, 0x400100000000400),
  (267, 0x1000000000001104, 0x410000000000000),
  (338, 0x210009000000000, 0x10000000000900601),
  (262, 0x10011001100000000, 0x100000000000000000000000000000000),
  (176, 0x1210000012100100, 0x400000000830400),
  (208, 0x101128a006001984, 0x1000010000080000000000000000400001100910601),
  (261, 0x1210000002100900, 0x400000000830400),
  (111, 0x12000000040019e4, 0x800000000080000000000000000000100000000401),
  (193, 0x6000000000206000000, 0x10000000000010000),
  (336, 0x2008200c00000804080, 0x802000080000000),
  (352, 0x10801080000000000000000, 0x400000000000508000000000000),
  (306, 0x100200001046, 0x400000000000),
  (6, 0x12000000000019e4, 0x800000000080000000000000000000000000000401),
  (54, 0x6000000240109c4, 0x1003000000000400),
  (234, 0x2422000024000000, 0x40000000),
  (37, 0x6291204220000820, 0x500000924601),
  (327, 0x206000000, 0x10000000000010601),
  (183, 0x42000000cb808800, 0x1402000000000000),
  (330, 0x808000088008900, 0x400000000000000),
  (343, 0x10011000000000000, 0x4000010000400000000000000000000000000000000),
  (346, 0x200c200c00002000000, 0x0),
  (356, 0x200c200c00002000000, 0x0),
  (358, 0x10000001184, 0x405000000000),
  (354, 0x4000000000000000000000e201e00000000000, 0xc0010201),
  (367, 0x8820, 0x40030000),
  (379, 0x808000000000920, 0x2000000000000),
  (166, 0x2000000040019e4, 0x800000000080000000000000001000000000000411),
  (110, 0x2000000000008e0, 0x800000000080000000000000000000000000000411),
  (116, 0x200000000000000000000000100000000, 0x100000000000000000000000000000000),
  (201, 0x100000009004980, 0x2000000000000),
  (222, 0x210001606000000, 0x10000000000030201),
  (223, 0x80018031000000000000, 0x300000),
  (177, 0x200a00000000, 0x8000000000000000a002),
  (242, 0x304000206000d00, 0x80000100010000),
  (278, 0x211400104000480, 0x100000000000000000400000200100201),
  (253, 0x1000000110000, 0x800000000080000000000000000000000000000000),
  (365, 0x200c200c00002000000, 0x0),
  (380, 0x102008211e80006060dc4, 0x2003000000000),
  (272, 0x1000000010000, 0x800000000080000000000000000000000000000000),
  (182, 0x100004091900090060024, 0x40000000000000d440004002),
  (205, 0x20080000000025c0, 0x80000000),
  (213, 0x11040000040004a0, 0x20100000),
  (248, 0x1306000004002da0, 0x2000000000000000000000000000000000110000),
  (257, 0x4212001000000c20, 0x0),
  (259, 0x42800080000004e0, 0x0),
  (299, 0x202001000000c20, 0x404000000000000),
  (308, 0x20482000000060004c0, 0x201000000000),
  (91, 0x302000006102da0, 0x2000000000000000000000000400001000010000),
  (238, 0x600401000000c60, 0x2080000000000000),
  (172, 0x600c00402040c40, 0x4000000),
  (181, 0xc40, 0x200400000000),
  (145, 0xc00000010000, 0x800000000080000000000000000000000004000000),
  (269, 0x200401000000000, 0x404000000000000),
  (270, 0x110011000000, 0x410000000000000),
  (296, 0x210c01000000000, 0x400000000000000),
  (303, 0x100008011000000000000, 0x10000000000000000008110),
  (268, 0x8011000000000000, 0x10000000000000000008111),
  (114, 0xc210f100194c2242, 0x4000000000000000000000000c0000dc04204115),
  (55, 0x2000000000008e0, 0x800000000080000000000000000000000000000011),
  (134, 0x1000000000001140, 0x220000000000000),
  (158, 0x8021800000000000, 0x10200000000),
  (328, 0x8000c18006000180, 0x80400),
  (359, 0xa400c180040001c4, 0x400),
  (386, 0x200000000000000020001c4, 0x40000000000000020008410),
  (387, 0x201b001409206000000, 0x20000),
  (399, 0x8001801100000000, 0x100000000000000000000000000000000),
  (221, 0x800100009021000002120000, 0x2200000000),
  (298, 0x2000000c09206000000, 0x120410),
  (139, 0x240000000000a4, 0x8000000000000000),
  (401, 0x20001c4, 0x200020000000),
  (304, 0x34214000060019c4, 0x80000000000000008000200200010001),
  (402, 0x200000000008800869209c4, 0x230000410),
  (229, 0x100003001000000000000, 0xa0000000000000000000000),
  (230, 0x880000000000000088300000, 0x3000000000),
  (135, 0x19c4, 0x20030000),
  (178, 0xb001c002060019e4, 0x1000000000000000000000070010000003a401),
  (391, 0xb0118002870019e4, 0x6000000004b2401),
  (376, 0x800000820, 0x508000000000),
  (400, 0x40016011000000000000, 0x2010),
  (187, 0x4020000204200000000, 0x0),
  (235, 0x6011000000000000, 0x20000000000006013),
  (98, 0x30110002060019e4, 0x80000000000000000600000000010411),
  (241, 0x21880000005944, 0x400208200000000),
  (250, 0xa201a000000000000, 0x2010),
  (169, 0x8b03af00000004024, 0x400000010002010),
  (251, 0x100008011000000000000, 0x40000000000000000008410),
  (220, 0x401000030010000068241c4, 0x200008210012001),
  (216, 0x10000f031e000040281c0, 0x102000000010),
  (260, 0x8810000001c4, 0x20800000),
  (67, 0x3031e000060019e4, 0x600000200010411),
  (47, 0x10000000000008e0, 0x800000000080000000000000000200000000000411),
  (173, 0x30016002470005a4, 0x6001800000a0201),
  (195, 0x100a1000000000000, 0x20000000000a20000),
  (165, 0x2000000000606000000, 0x10000000000030000),
  (150, 0x9c0, 0x222000000000000),
  (196, 0x10000088100000, 0x82000000000000),
  (90, 0x20000000300209c0, 0x220000000000000),
  (170, 0x10881000000000, 0x82000000000000),
  (190, 0x1005100510000000100, 0x1000),
  (245, 0x800100009011000000000000, 0x1010),
  (80, 0x4000060004a0, 0x100018000000),
  (264, 0x3000300000000000, 0x8800000),
  (126, 0x2000000c09442000000, 0x4000000000000800000),
  (252, 0x8000900, 0x4010000),
  (186, 0x3001000202000de0, 0x600200000010001),
  (51, 0x1810100000100, 0x80000000000000000400000000310000),
  (57, 0x1000910080000100, 0x400000000300000),
  (7, 0x1000000000000de0, 0x800000000080000000000000000200000000000011),
  (22, 0x10408900010c2c60, 0x20000e002010111),
  (26, 0xc100030c0c40, 0x208004000000),
  (29, 0x440200000002c40, 0x200000000000000),
  (44, 0x10c0000, 0x601000000000000),
  (71, 0xb041110019cc0000, 0x600006900000111),
  (95, 0x10c0000, 0x100000000000900000105),
  (103, 0x401000000000000042180000, 0x100000000000000000000000),
  (20, 0x1000410001080000, 0x8400008004000000),
  (3, 0xb041e900030c22c2, 0x8000000000000000060000e204010111),
  (62, 0x9800881083040000, 0x2000000004000000),
  (0, 0x8e0, 0x800000000080000000000000000000000000000011),
  (10, 0x286, 0x280000000000),
  (17, 0x720088000d0893c6, 0x200002040000),
  (69, 0x1202000000001246, 0x2000000000000000),
  (63, 0x1001140, 0x2200000),
  (72, 0x160020000d2013c6, 0x2050400),
  (73, 0x3001200000000386, 0x400080000000400),
  (23, 0xc210400000000340, 0x2002010400),
  (79, 0xb21120000d2813c6, 0x400000002050410),
  (27, 0x60000000d2813e6, 0x800000000000000000000000001000000002050400),
  (31, 0x82100000000001c4, 0x200000000000),
  (76, 0x1046, 0x402000000000),
  (75, 0x1001140, 0x2080000),
  (4, 0x2000000000002e6, 0x800000000080000000000000000000000002000411),
  (13, 0x8211c000052805c6, 0x10000000000000000000000500003282818000),
  (21, 0x200000006001000088380000, 0x390205e801),
  (33, 0x200000000000284, 0x2800000000000000),
  (48, 0x8000010106e6, 0x800000000080000000000000000400000000000000),
  (78, 0x41080000, 0x8400000000000000),
  (83, 0x2008010010c1026, 0x400000002000000),
  (92, 0x201e90189000286, 0x400000000000000),
  (93, 0x200000000000284, 0x2800000000000000),
  (94, 0x100000201700000002286, 0x80000000c00009000000800),
  (59, 0x8201881009080286, 0x80000000000000000400008200010000),
  (41, 0x8200880009084766, 0x200010000),
  (25, 0x2000000000002e6, 0x800000000080000000000000000000000000000811),
  (28, 0x21042, 0x2080000),
  (30, 0x8000000281160, 0x200000000000000),
  (34, 0x1140, 0x220000000000000),
  (5, 0x102e6, 0x800000000080000000000000000200000001000011),
  (8, 0x401002121042, 0x200000),
  (15, 0x2000000e0003c6, 0x201000201000400),
  (12, 0x801801000001104, 0x608000200000000),
  (18, 0x82180000a101346, 0x608001200000400),
  (9, 0x4000000000000000000000082180000e0213e6, 0x800000000080000000000000000200000201010c11)
]

private def stream3_0 : List Nat := [
  0xae8c42bad605e80966e8413aa1bcc11950d55d0003c97b35b4ed9dd5a80e8209da3aa1a837982aea00022c0e5a811db1947292a32ba000792f2a26d157f06edfb1ab7c556e5609404a24119abe3061acf285307e811fc000790f25e5572ae75d1c985f97320199c2712869aba8937c4949905600e4f91b1abe04aaf4284a28a0a4d488de666001e43c9794771f220b6415b607d605d21bcc11950d75d4003ca3446ec455757c494990072a760e57bb0360446c8c45066651999800792f28ee3e4416c82b6c0fac0bd012cdd082754379825ee1aaba800790f2a27be27f72b1059f7ada22045d608808d4453f58980957497f0de1a9b19e50a00fd025740010eead86189f5cc0040d08a82eb90000ce1929bd71000f25e55717b219832bf90d1228f318004b26c54beb154270d48917d492dc98601292e65c0ed1d8485308b14d42e14212c410815f20536482e0003c87949499031fac0fac3089447a698483eb,
  0xad6c81290392b21015335a0c4252441a211022d1d3930c12e4c4cb800ef49a4b4e26a8e8003c8792f2999d157f0e4c3005f9732e2400ed242b5cd31b012351ebbd7a0c6d72bc9ffaf6094c1abe0d60fcf29ff000f24ba840082b21b19dc9a01cebd80079292e9b35caf2d95920257c8afabd00009a140acd79000f25e5536154bedf006fada770f33e40828069b0007935e03906fada7729b3e44034d8003c932ac0ebb54804a5189e2bd42e0eabc000790f8aba2e948f582bb800790f25e504a81c1155e2ceac048130d74aea2227e0473cc1bd7d8aa60751c12d4700103c3798232a1aaba000128264d146411022eba5755af5817a2f3aec3786ca8a5ae0016baf46b8bc179d76adb3006f2d7000b5e9d8728c0c0ebb11b1bca4d6b800792c429dd6d7c8b5d6a0413aa504cc86f6075d88d8de526b5c0028e51a46ebb0008f609581947282884a0800792f282540e08a73831ad464811c1d159aea001f140f,
  0x7d4c90f4b960c13c416c803c7190a09990dec0ebb54828c4f10b94100025eb7a0c0e4f91b1c8d2e081423b330015c67bd374168280b06f070f9045b0332ac0999ad7000f24bb1ff5ae22045ad4066b60129996cb3c4b9b5d08e1a9823ea0c2cce8ab593ba754381ff000d263e57623040914359000508a332c69200105b333ba7543833300128a31c50204a4d488de6660024ea0c414f9019cbea2ab5221891648f65f155ba9eb5c003c87947fd53088116ccd6a06e0d4b5e051cfa2a1202b03962123251c635f319073cc03fe000bd2f50deccc00007994d6505a0a6e8e980b0480ac0e42b888ad26ed6c35d89523035304814184eeca394518e322931ceb5c003c97945d90620a7c9454e7bd97c41b1279ff000f25e556c05a09ca92a70520a9cb2bc02805ab5d6e1702b4561ff7b21a1fc8660cb22a4d9933cc8ea8a8aa88757848a4b87e251c99a2972222402f0aeb4ee32148512a3c6d0b8000f21e5006,
  0x6cac82b03e27f6ba437cd03ef264788fc4c699210264000f21e52ce62282c2054b6c61c95d8009a25c153000792f298fa0a834af418d79518001e43ca8a4f92b52cf152c82adb1f12681018d793fe001e43c910621615acf41506a292be04aaf418d7928e001e43ca10225c4a1a237622854d7363e7fc4408b2bc07db30259ba5a41d1736ba11c283fb3bad71ee071a46ab5824a39455da322931bc07c003c8794f919020b7c407d7a02597c5a6bc81f000f21e4d602d1378f62e06c65cc0f8e285e0e880b7457a76d9c0256ec60e9d06a5ea1bca51d866c17c19aa603e002634c88c8388a3a8c1c4001e4c5257c0966e8406c6584b9cd00e60e81c9dc57b21905d609307fc003c8724dd5d3d2c38020c40c5259e7a4003c8793575ae5612bd5816748e86c2044a43da586881482a80c7fc3148b9155d16bd5e89b455c9b3397222045ad4282b6012999576c1037cf132ad8c23b593ba504003c90c4f9019be5,
  0x8a6d70351a684230e94d441282d2bba5e0be978003ca15a134d3048009329711a2a53510440c34e29c9348c4186001e50ed4cc9a4969a6000f25e52a7a3697aa6147000f21e501f7b251deb1a685a2b0ff8ad7d494990286576a22068402bc0e4f286e55a7543881f0012fcb8039576000b0973072a200043b0c2a180008b126670ff800790f294631f4140960d43b0c2698af1ff4042a441beb34c001e443a2c47fcd328615220df59a6000f25e535f0cca9c18a647dc23847a0883c839bb2836eef60f34b39b43ed430001fa2f87927d5064a54180083afcc7da865102f85f0001fc3f60e8fd0010059c94c298001e4bca64094a068713b69900008112e251f59bb1527fc003c8792f2a963926eae9c41885102b3daf9470cc5d95383137e1b6b025128e001ae20aac010cdf9732c20e8a3800790f24f4bd603e51cd31ff57c0955328c12424c561b0ae6aed320400a0b440f800790f25e51732c2d8c1d039,
  0x180001e43c9794a01f51ce72c17e402ad5a20957a303a94a00003c87925a582199af21bdae5785a2001e4a5e04aaf9f2036648a00003c87932f9531693b811c1d1734bc001e4c5257cc4012ce681aa99b20402c25cd9103a64958229b5c0d669861d29a882507fa804e630060000790b4527b214a6e4c388727c914ab04b9574d90af22312f238ff046462001e4bca6060965f1ceaf0e5a40223000f26864428a40955f13b000f65f14ac194fb856a4f202001e43c979497a8633649e8d0af05f1587fd539760d45e8f283a4085a44a0255caaf97a0880675817a8e25a876c80902276119118ca462524a533a194001e457455acd8003c8834a1aadad15aefb8548ad146d7deaa0e12e2ba1883f3648cca6025928ccc0023d1222ba21a3b854b5c002cf9242a63cb5f0e2b440056b4e2fa8570af7aeb3c0009ea2a9c4003c97952b2294ca3b8af9bb02554d1082053a642584b98ac3fe0ea8ab635c0af673560,
  0x61f03494b6419225c572467d41c03748a3cc17c2397a54e5841d3240ecd724ad442774a6210fe1f707dff8c90003205a54527600064c4304a2449db2407414cb10c9000f25ec8780d14743b491498a9dae2368fc2501884672481262c3a27600064c42192000b817308e4a4004c541937865000790f25ecc0d7f2a995397608f2f8b0973644b841d4e657b58035cce4981bc4a2e9192001e413b59e8c5c98ac3ff2e5688c0192095b32f48a5580af280180001e42a6a96d906495e2d297940579ac0d7064800792f2890041080f59ba3a67ec772a239557c584b9b63ab53981503a253420010ca648d7229d290d63fd34a73192324003c85a2b94af0255a85a6b003a6b906ebcad1000c0d7a0725ca001e43c9794a98b4b043320e8399733cac0c238506b8b3838a23128d656a0007935ae292be04b399530402c25cd443220741c839b248a6bc035cfc32733a9aad1000f206015e501581ae2f404a978b4d79,
  0x6b82cc598001f63b078a6c24a001e51a6a8b510928b34cc2cc001da2e05cc370403aa49c003c8792f2a2137474d569533f923c72c3c56006679579b5c0625a4202e19cd514d3125a889c09d91e000f24ed9990e0754201732c20e88f000793034948c304a8c5920780d158153b5c08cb76628aa23c3c4760fb4d830c00421a8b46c93d2923c001e43c981b109533f908ea9cb0b220660e970b249cc1e2b04ce6b81bc61ae912830c000c97505e84b8ae8e8fa9c9cb923c7fa1d208155109afc7b65acdca20c9000f2606bab4bcdd9d78256f1109fcb7a896a9e910311d8479925450f0478003c97945ea21825122fa9c9cb94bca0168b246c81e03451dac0a9c399e699d2547dd442f40015da887c81010450c5a200118a052e05cc4a0403fca00003ca756dd894c0d82cebdbc2316f4c9291078ac03b0d31df4bc0002983a2c48c4003c9884fe553cbe4188201884692eaf5708730e41e2734ce2f4001e4bca,
  0xad6f5859abc166001e41e9aba0bc03d616b8f596a96d8ab152472cea1818ab043ca2a250ebb360deae8cab0360411c598bf2044e9e822144036059800aec518a128917e000eed4b49e0ce759ff2b00e9920b3000f280b006ad65040fc16948e49baba7a546fdf4085ac10692881f000f200fbe84e2cce963d62022cdf70a915a28e0abd512e2ba191b28a40959094c9289192606e03e001e48c01922b0ff8c31664787002524aa9c5f878a3b58039cce1660003306504a091afc8a56e2a8ebc52080b8470000792494bb2a717e1c03748a99c1c45f800790f28929784962644a17a34477c440315e0c9039abb510f90a38402c508156a6625e2fc5eb5026a4a0791446aecb9978e017e000a194427ca70a20007901c4392ad5752c8202d85760c59217a000f26212a67f2a9c8f078a3b58039af399d25478d444da4ec8f000790f24ccabd0e00c4c535c0e2478003c91864789282524e8c4ed8780d1580e5af3,
  0x3a46443511e000f20b8958066774241672d40c481000790f29c937518758ce005b6c21125e16a202001e43ca2027a55302b05ef586495e8be5a62ab617a81cc1d45da18794ac1df91c0ce1b3666462844e04759c251a491e6c918c811198c8324000bf9444099946323c001e4bca3d2af1eb101000324f482f192001e43ca3d2f5815b612bc5a68603a8ba560efc8e066188ee9d708e1bd918c9000f25e50b302b09464abc202e9c3987482c644314158e8c085980020305a523926eb4b0e0563a5c20441844ac080e5b101000f246182905858155152066770258482031d219101000f21703638ae2b60a86f49818835188202001e43ca180325d387405e0ac149912bb0b83104f5b50563a0c90003241785b0b4e49bad2cac74b8ae1c010220eb003508880e5b0c9000f20618290590b8ae84f5b51d2190c9000e49bad2c38117e800c300109a399712b115419c745b5208239dd0e4f51810c0000f25e51e9,
  0x766708c4000792f28a217a04ef58e731c7f29c62124e288001e4bca732da0e59ce0925e8003c9795294273e7724ecddab68732dfce13b8704f66144a63873e4a23ef0f3208efb633951041ea4195747ca2000794779f89446b69c588ca8772e11c32594b64d8a2000792f28a24fa882958a20003d8fa2b94a8708e192ca5b26c510004f774cdd2ad13a000f21e4bcaa22ec9ded10a1ef15ba55a00800803d6917007cbd9980c819459826192056138c37a81cdd39910e218cc5901578af41482c2a257418802000f281782b04d0558036425f17e1730447678c57c622031902405623242912a2044e34c80800790f25e550602a0040297150c5eccc02923c57427901000f21e4bca20230d5e02c053058b01512ba0cc189dd2d412061800724dd461ca43805d5f2856186001e410105e0ac97c5f85c409ae8292a25741884f2d44782b0483ba404004748644bc003c879483c508a93606e04cc4da6a75c37d56,
  0x7e2d89b18ac5aa0029db022313826fad400113ddb4fa158825050555a2001e53f94bc7a5292ce000f21400647de63cc2aadae94faa35353eefd55d80000ea72214414e28f1b1b02726fc6704b99bf2008c29251637156800792f2ab93203b8f914e000792f28f4a5e3cc9492831c7e303e9f4fa7ec7e29a88a500002211e946f4d66d9804bc0003106332e7a4003926faecddab05770ee4e5000792f28a236094a13816988724e65ecbe2850f7e7caec94cb9cc0bdb11a1e520bf57ef3d8a2000792f280d1447c4620e50277acc72221ce8829c6213f9734e598f0593d219039c58606d8dc985f972656404b8a463ac74d2b12339c4388b4a6d8a8185e23041162219236510003c8792f28f30417e2d8e7287280878166045054590f4800792f29ccb686d4e49ca37d76673984b6b972dfce13b59eadb1c13b897670df4252950e11dd39570cef12d21537e52d09a9826a728001c14b24d4df80094a13816b92,
  0x7e2458004cf6c8c89f89752c01782811f60af6d96c094eae5c4a5498c84588b000790804d79201229d53a80079022045ad935e2519680093d1908b4cc60a001e5572640949fd3e40e218dda1605a2155f8b936c52e45648064738568800a9a27c5123b7272e65c4801d83a53cc428c845974bfa7c858191bf15d2001f439699e7e25d364478b1df8b9372f2e6a4c805d2001e51f44f6c813c9314f2001e4bca7f2664f49e6302b3833bf19b6e0ea73820ac155bf1e15b0001e537bad6b3839864576c81b24428829c51e3036c6e4df8cb92c05d64002a0a1524ef918a06b54002d57f45815d800792f28c6ab10ce18c2298c3be1ac152aa5540000d56b576a0039be20c8b62214414e28f181b026c6e4e703f197337e40118524a2c6e0dc000f2ab93204a4f916a863768b45c9cb9971200760e969cb6271ada158d89a69385b0001fd3026c73802f4e22d8b68003ca00ec81b334e5a82b1b14f4270b6000055,
  0x6c0739fcb9a72cc7927059750cc9998640e6e4c2fae9972608ca4b89001ac748eba56244574e735ad8c45d484a6d8a818540bc4126fac4432454c0800754e6cf9b9c666001e51e93c0114f9b9c73736c2f980664001e4bca639295f3b92394e9dccb7548344e8fb2f000f25e51817d09c6211caabef9c13b6039ce59fcb9a63c9382cad16c819039ae9a6a608ca06b614e4e5cc809703ae9589115c6b6a45762064350c1810008ed1e8ae614001dcad508a7cdce086736fdc2fafa5d2001e51e076818ddc3939732e0748eba5624443ce75aa001e51e959c781c1b7e70536c2f9805a2001e4bca6392942702d31082dc9394766729daba76d0e65bfb757b32e5dc1c0614e09dd07e10ee110a4a8902bf4368793026040038672aef12da145a24d94c259294850003ca426778a52d1000f25e51448190dce53d605a09ce73967f2371553e25aab60323ef5d2b4620c428a28edc9cb9971200749167f4f90b0323,
  0x42aef10a8000f270c2c213000f5816c4437e001dd384778e192d1bf29684d4c135296001e54440ae138c43e77b2e49ca3b376adfce1cb9622ee1c13847741e50a4819510903c8007ea1fa7b3013bc001e555b0f32a0ef3864b69649b0790013dc9d3a66e801eb48b86b800138a5341018c2a82a9be58086ad4aec2b9822d400040db233a000c05818ac64a002bb54820641d0ca8b23640c000670c865d4e0007955c99bcac0b2b392929c0c818dda072750c95c9cb9971201e7b576743a5a70ac7eb38d813630a017960b26a835020bd3828442d4ba970004608232664c001e536269a491ab800674d98563386054ec8d904230a599d000794c85a69246740005608ba76c088dd76526a446f338000f29db3ac73713db0bad75ee705639d4144e1a68ec73cec192b250004e092340270001e43ca3eed85903f5a6b5d2b898966e000248587ace49d397a380621ecb2f000f25e51817dccbd38be8abe728c4027,
  0x6b02d0a795023aa9152aa31d02d0001176fc116bcb803e68191b88722e001e4bca3c01cab023c15cc76958eb684d049c917000f20550998842bdf739e7aa094d8b6472617d644b9328ba97c4800de61035b24a62e76bccfd21e45d14a2822a3390c0ce000f291ebeaac0e0cf03826fcf54003c8792f298f0aa13310857bee36269c12bd57c52b1fdd2f0ce18cc7ac16e8495ce82a6ec810e99630d6100ca2110be29a8b421248d15330f0422001cf2c8582e741520642258c23bd5000fb8578670c08f5cf0000bc0f4a9b9d000f25e508914c739641f308c128f00637c14c564000790f25e53f90d019832bd93cc096451890c0e5dbdbe6082545ad1d90542601d4432b224423a5747a7cc4408f40adec000af7dc8f5cb80079281c23ae12c65645703a63adec0057908a7cd03a06118a60003c97946fdf4392728df5bfbb30f32e5c13b54261242c3b87b2620e1360950e550aa527dc81c474450f2000a5bba,
  0x91433c3580f82c549b10ac3fe3399257901e00007d796482b8ff8e84a603c003ca6b8780ca37c1d0c91ce8536c42b007b2504b5d96894627885c8c548a06ab40780015c244ffce035b13abb54827886074000300608378cf000f25e52a73c018c07a23648c8981bcb0a6fc412b2d19c001e4bca0de1c8e724f3d203c120253ff03ea52ef01e001e43c97942a84c8af7d46c42f8ac936bec37af83cc2227e04058a334003c97941e4e502705c0b4e731c6c0e580d2716f6845f20b4abef88550998842bd8753119809422d600ce17cc79df6e8495bb5161d6491a2a661e02d0003c8ae8ba866000792f286724e22ee4c2f86097265291c809703ac76121a56d30570913fe2d2019ab3386b5b11e010ce7681ac42364610ca292782d0003c8792116bcbb16f87cd031171162b8438910bed8980a537c100d2252305449281ac45993a0a891b2303fc2a10d2560fd46a19544b28ab0cd19833c7822c4fa34e8e2a0,
  0x4a6c4c565793fec910b8000c0e79f529c15c24601a1100017c312363b4001e43c9328624370cf59e77035b939732025c0ec24253db30259b61bcab3144a75e4561ff6ca60800062a066548c2d46702b1b1b02a922fc200943e0558003ca15510857b4b5f40947a0ac582f809226629e002563e27b2475fd8aa133108578451980942f86287e19cc792b24a484a791d000f25e501a02c06dd8952882fea11c42554fe4673d457cd90f04385a21c9c9b23972fc6405499b85400005919cf89ec9500340580daaa19c001e4bcaad69c48e8aa133108578cc04a17c3143f0ce63c9592524253c22d794084802083f5047987a3444cc1bc921843b41a8a8000794804ef920248a09330f429e0019e33d1e04ac003c8a6a8d2ba0603124740036401e0680b01b82d104abc518470e2212aa5b1336073930e52e667b22900fc582bdb796cb467000ad63353880f59efa9fc8ae12300c07800790e4c2f860972624ca480,
  0x3281b8ee072212424003c9794190301e676cfa82a9154144340010964a094869156c53d015138982e4e5c9090007fc58115000f29823ea6cae4dcecb963f2019c0acaed4ec9e11b230a58868007904245288c2a0b1cd12c607225ca99522a26782053f22a43628109000f21e4bca7d4e4e5cc809703b1ab8ac7c0c09b188a344251628403cc609ceac104a426a4ce05b54e08480079218c12abb332e969fd49a8046084a27212001e4b659c80955f182000f205288c58e6881c89a98254ca8cb9080f3904bb62a0002563e27b27dea691d4160680b42323a001e43caa9a82eb956d6fd5e6b00674a222c74189ae8474003ca0be8ddc108a898fd5c2a0419c48076121504d187a0e8000e199e8ce000f20671504e35ac8e9da422624ca48a19eb3c35b939732006684a304334000cd1d0d9066800274d990bd7604a7a49e06f4303a145d0320ebb8740002364610ca180002b87423c3fe549c90606c40a874000,
  0x620afa9182516e2c4003c8792664c53650df5e4ab31416e001e4bca0ca1a2453f93cc984200b13aa9a85b9356a2d407a0724cc2c4003c8792264554425d4094372be26e001e531f4a44545606321a4dc86800792f2832c8a3cc8e89b800792e58ee2be7d41c812b92726c095ecb9af320251450522a4c6f10d000f2aad8670c0b5d1b32076843430000790f25e53ee1462b4548073726ed5e09b12e474d384594080225a0c3641041fd3504a799ae9830c81ae4e15079cd05a10fe26ed287f0001da485a5150000814ff20807e474003ca02c090ab8e4846fe41c1e019a7a4313ee1462b45486463f270dcc4179c26e2c118000f8aadbdf820390003c9794781b23203d218e214410c90d15e98d7260e839cb93cac8a404b890611c76a91525190b80e41be4684f8942428bd008d7240a7c66800792f285a437818729eb3e704e739cb0cd23ac80250592120680b157094001e43c97955ad291da0c6ed086989,
  0x1584555f48098d3212383f1be250aaa892160fc003fb3aa0fc58800792f28ed0b108a0e2075726c9581388b77f2196451e608e5641d3243b22ba63c3a0ca00167b939732025c0b71da5405524f0e540c5cb03aec8609e0b7000f204b8ae4004801627f4fa2e47828135e2aa3dd03418d581f8d31ae8bc5c800790f25e50ac22ac901d15908e7985b8730de91cc509904abbea50b7000bec5557860702412b2d16e001e43ca16255d903644e22dd678da7264deb04b92fa7825c06b7a4794d30b100033c3599332a1bc9b800133109020f42409f886800794b3dc9cb99012e0768da22a2b1925793c0436bc53b9915288d8da0002bc55099a6c9288680061f5c0ff1204fa9fc780da000f25e50650d122a4d9e63262a85b915158f719224b7260eabc894972780d1480a762223213d290a3d0b0da16e001040413fc7644a03a40a2dc003c9794f901c90d3ca56538937410454563dc7272e6404b81da485e90b1,
  0xbc168ba8b9000f0d830df000f25e502d05caf06d000790f25e52fc6c00b5c9370740e89d1cfb488264579bd3662a05c800788f145b800792f19de8036b8df02500707efa2168606c0138168576fee49ca3b3384e0a5cbb57b356df13b838720648cf9774e110a070000f28408830c0e49ca37d7672e4380b193470dcb3e4970708760edab6d343000079019a452ea162001e4bca0e05d82b9c20d81aa48a5513e1c0003c9794a9e4d0347b270a06867ad6949f720c0aa0f0b0070000f21e4816049278b5ab13646e41a8670b924ccc8700e6b8e4fbf541819c003ca41477e4fc2a0ce001e4bca05a09c1741663e73833864adc666b58240c0001e4bca3940b41382e6c1058e73962a4462b58fe0c0195ec8e4a7cf881f85f0c54d4efb7eaf2e09c28ce7a43b5330f0162c7cfb9151d00fc000af4e243458800790f25e557404eaf0bec9b39c548350e432a7941d0b108b03ab93db0ecf84552bd72693c12cb9,
  0x632bf8d008a17200247455476480000566155960a918000f21e490b2ce0740a98e21a0002b0483ba42c003c909813e981e477ef09e18e815c8cdea30a82abf6b301e41cbf8550e8000f21e5482566130f2bbf784f0c5c86a8a65fc7401e0442785709825e6f5e89b31502e40020f4782a874000792f28c881d02a60e1606b0b2c285545641d0ca198b9000f257a2fe4782882c800792f286d3921720c0013bd766d71da81176d268e18580b256cf00227a863818000790f25df3c07823a085bb221a1242c4f974e1cc3a3a63911e02e1542ca0c00f49a57c18c2b9c9060001e4bca5787942b84e0b45b9599c503a0543918e21a001e4bca766f1dc397b76a2dc323b6173268e18580b256cf002202af50c710b000f29ae2b5764df02c3b36fa70c74000794e7db7804740dc05c99677c009d9bb5320ed808c9a3a21602c95b3c00883a18f172001e400d01ce21de8b9712ef9e03c21be20442b625d61bce2854,
  0xc675c37a3c2e02bd7e97d000df82784c700e09c1a3746d158bb000792f281482c97a0a22f93d76cdf818bb4704e0d1b237ac8bf1288ad27a001e4bca27a0743996e5f85c0560971448009e8004788ec520ab15a8e5073bf7825c0003c97944f43796e5f8c00548ad146955073bf7824f4003c88828ed1e56415e2642e1af8ae5b8003c83ac62c3193d000f21e4bca1720b0149512ba0c41445f1d01d00e92009e1303d2fc25f095078a11526e074000ac81e83a23413c2344e1fb0f4001e481d02a6380e800790580858332c40780e96a2400008c04f098480310633b01bc7413d2903a0003c9794c017e415290001e438777a054a895d2304f47413d000f21e4bca97ae1e1615d3aebf018c152308ee2e13d000f25e53870026440e815858166b22fc5e228a1809f41e480003c97945801996203c0755e9910c6460003c8792f295e3610560be2a0b90c418ceb86f1d05b486bd423048185167acd0200e815,
  0x51a528ec80070c9c13726f18c6ec003c8794628e906a5ec7904a04c5a1050ca800790f249015e31c69c111b9634d8c5501b6466549000079012c2e1656b67740d88d1380ccce3193f4220dc8008ea260560a240069c003c906262ab2530240bb1278ac240001e484609eac4c50003a54c191b63a12f2ea7a4f06609845adb240001e43bd03a6282f9d70de69cdc95d0624802784c3a47903501d000f240881831b104ca8633c27741884bac8c8cdc800790f25e52fc82a690cc95d3711d0188a1240c68279a70000440c19332a77425b1a646228cc8007901764296a096148e91e40d4654003c8792f287437c022060c6863314bf0c9994062df8b51202cae082405109ee0d1ba518ac69045088118840c5000790758f086f0ba0ce42a3c2d412c294563482284488c420650000a291e64c003c8882608189650f412cc50003c27582e86fac88f0c100082c0bcbf800792f289eabc6c20ac17c418a85d8ef862,
  0x57e560f29543aaef4350110de60c7416d03c17e3104fa60c3ccac1525f09db1b1a3e422844464a671848cbd032a001e43c95cf06656892366264ca8007920541118e240001e40292a20749013a994dd1d3015ad22ce13826186074003c9794ec9be01131c088ca9205f8844d3a16412188eb1e10de0cc2ea3c112230452102400005120b42c000d09a4146844003c93af054379a44121742e1e17692a9dc18d77206d05b63412001e420906642cee96a5a012c0d8975c0824002094168f04488c1148410480012e2b10020b000f29bf031700e09c1a5146e2b4d208c112228dd20312869c0020a34e608311d72401bc900000626283d20a000f21e4bca0be75c379205f9054ca9a41a8748352f63c8251684140a2654003c8096170b2ab23bb18819a09294c650008a12e3506a00094e219083191108240014a3ee8008790c128891184641a83500033151a38468a1d3ee000458883b243d4829329452800330,
  0x77a044378b93225b42f86309f4c298b0f82af323a4603e422c60000792f29ea01d57e6555e36121a30068d3149c18eb21df062074003c97942344e2e73366a8350883cac64260623be344000d102309a138c020409860000790f25e54559ee8290b1df955258c69d70361bcd2b634325c428ad013225209af78c4344352e81222358da4f1425286880006611ceea19000f201b1dd08e5c41d0515a02644a3215ef1904408b8c2b28468d944286d110d11a20006c90f514364003c8792f282603109eec55f971ac801c1990b2f6c84b545515806d7020a000f21e4bca77a7588698e03c634319df904130189e52d459435038414aa42f86f3a4434003c9794046130e825e7942f86a3ae60c37c62412434b690d0000c427d646c74c2a85322251990480034edd008d68ac80c48696d3ac001e4bca31cbb00f08d31ab9c3186b3be794261a7000f25e502c056af015800790f25e545f2a25540e83907042d5e361,
  0x30430c001d782a1bdb23636354c0858510362aa04a4f65a6e4001b90961702f9d5ac81bd1e0c3000f21e4bca31c578b0414562084050476c85ec548ad86515c3220249e264050006e8045d313a84e30c59826166001e49d86c11d5764f73ac2344e0293f66a8fc84b372258ea85f0de8f1050006e8045d313aad2760003ca580144859713ac001e4bca5f8c01088a337426ea7995000f25e53bd27abf0a43000be28c568a94aa839dfbc127a001e43ca2040a486b740225747419106217c31d64230762b404f85c1be12c158e8c8cf1833aac4f4003c97946380f18d88218cc8bb26f84f42f9b93ae1bce931aa601ac5524f5d8791918ad0a4c8886800790f25e52bc57eb002890b3ca408c701e31b1043186b3bf208c88316f8594bb0380beaa4e906f204001e51d60230962ac74172644b685f0c613c189d741f59037c6213828527a098c06a449902000f21e4bca2a2554148392160e15e36157e560aa1d5,
  0x1bc42860170578afd604550be145811d73cb188118c327a08c003c81b013e410638c024457ac91291908c90e4428a06b13d000f204c0ae8651d0d9818214001e43ca0711548c3022e00982f9d78c404cb283106c77c31c638c046457c646422504599e046001e4bca0460440999184e6603186f8c02be3210a2328811293f0260004c09e1587f88c0001800a4600007945218005f8645c06f0007903006f1600665880f4412dc17e0ab640905942e3236342a86000079030dd937c0305f62085f3af055b20513c63602585c2ca37800530634748550a18d01a991b220ad1a88646c51a360003c87950b87415d3224be1385f06213cebc153c759191d30634748198a18d11aa81c648d8451469a91b037848a8a186001e43ca0223a21392f3225742f8630635608c04f098c8cf183323c300000c027a754ca8294146e45980a99430dbe00a000f25e52bc3ac7540009813c2b10124f1546e4000c337217c31176,
  0x32abf4bed621222bcb2b213588241996d180001e43c93ac0a57f01e1870b8288112d46d2778913ee001e49e3186044603629fd0657e8c3000f2061b63096170b28c3000f25e53026c8144f19953ac0a57f01e186044c88c00c6d898241932a001e41f718612c2e165186001e43622c9064259b4a607dc000aaac81718d1d6000f21e4bca57e386310260705f6b21655fc045049912da18c19b04643064ca8007940c41b0573bf18c38863acec65908aa2fa000b123b810588003c91c3022b31620be75d8cc621802a808afe6430c0198364a740c8a11245a8aca02244383487080079057427b6304c300600004783a0578180226d0b1000790c091d8260be75e310c00223844c8af366384003c95fc30c27c820c6bf448c1948a66d8cb2110c27019d038ca7dc8a10e45a8ad488e11c2002981d2634680da41811719d298c3000f21e4bca3225743183109ebf6b25303a4244572fe3f666e33886180001e4bca,
  0x36085b184b0a6002b30d500007810a086327a1e583310c0ad89503228471122301aa0840008711683189033a064508e224460354a1800792f286181b33078d81363acd022ae04b0b813d90b6263281419c6210c23d89245a071948a11c456890a00c30008ed1e5661322a901102000f204f09815d1040d9a059ad6874029096b0955851090ad835c6a2004308130a0be34880000ac4681010861154d460102000f29600510905c4740000960a4e92c28d0144241e30d71a8860c0ac822418836980b0c8e22a43c348690003406d48a28b51c50c9f08643b164188c0000f21e4bca77a08db02fc180260570e16b43a0c8c2e0be18cf1afd03cbfab2031a48574b3c620525f4118007902605709e030044d78e1000f25e51620be75ccac08ac47dd8cb625802aa310515fc7940f0e11800e060000790f25e50c070eef4cc2c03ca045df1022ca384be8c0000f21e4bca70eef4c89983aeb00f2bbe20418c740c0,
  0xac448b6c6909e028003c9ac4078ff2fe132420003c98c0c0857c195fcc858c8561385b69955009f1a48910100115581013026001e489e1302b8851feacebf4534c02228b6039080a6000118531863548005f3af055b23022384508081127a58814b230a4360f1823000f202585c2ca588003c8792f295fabc8c41447417156a5941993d8bac84ef8638c71808c88b8c86784a13d000f25e51917984ea650632031815e2bd1233bc8080004c06c9d11c000f21e509915e6cceb02657e4500041389a8ed010ad200001e40a24162b21909e25e2605711800d3fc233626c8769d937c6b4808d98380906e4e91ca15406ca89604a6fa8288e88d0ada3545b8d8354003ca290c002f8a38648f0dd0a8186001e4bca3b0bf1b04f72004082f9d70a6b00742bf0a230cb8833642c8c6ac1990518031853000f21e509915f59166c5d81077e30063186001e43c90527597f0c3098145b2566810c85b13cb0a7188b5143
]

private def stream3_1 : List Nat := [
  0x471d408908000075de80e1bc2c0530ac37a074003c8792f28841701bc2b42fd576c87588a1663213fa13b0412222e77a4557a13c2631aa60c8cf18a10ad1a88f46c31aa34a113c28ca546f0007620451e1626c6c8c098523c8450003c9794d817e101022588b705fa606d0d008b210001e4bca9e46427f42e0c4bf4f19d2ab14c20c891116c8e2c2fe3de682abd320671a880800790f25e519603a2c0530ac6c008d7e1bd0222780dc752c868025ac2090144acad90a6348e906ba048f60201d00017c3105314823d1b9fa83014c001da47b06035a103a80d82980003a14c0e800790f25e50235f8044b204b6c606cb705fa606d1e588b0a600283b7474d5681180079430c569006c8c082f9140266427f50e84f54dba55903a0000881b2c436191852026001e43c979517c0e80a0e608ca89550700e4149542b0d855f9e52b4045de9911721c4319d78c414c09901ac50208431940abf4550a05fc82281d33,
  0x1582b458101a1ad8cba81b160001ba01174d5688f0007921742e02f0f474dd0901000f21e51a460022c4406a3744f44a01136655c0d84b6c62c0003ca77a038ba85d0b87500eba15fe1e9f48e110800285b23748759d185f0f4000560ad6464788405f348c684501d000f21e500a73edbc022bf6c4ab81486f03a2003f085346210411f90140000e8740f4ef407019160298561bd03a001e4bca032d817e18d2027580897d2c40640005f0c46091e04c09e4222b18d000f21e50ad032640b34fe0c45baac17d9bd3c80c8007907499186a0ba78cb50522fa000dc1a414222d8d31b0b85b8000190225888f05f3a456434d2d3486640c8007904208a3232d4174ac8007908f0841a4118228d989441e8e5e0bbf23c001e40af1326cc840007904229693d23c04456ab2096d8cea1d261806c2e85f1266cc3d23c128258dd07a000f2a7f1900c5550e94f227a001e4bca046bf008cad5d82645508d3f2478000ac,
  0xf222a9511082e469a3b0be75d8cc621541782f0001310c90b11815d1750204c0905c4698008aaef4070b047617cebc620bc2e4003c88642884ba1613c384574414a6d68260b98f7189955031a635d178b0000f20568ac0408edc93930be75e3105eac82bc5500e1320c41b46f3f2235e59af1111ee7e90f4428a1150d7108001e43666060cc1b0260bc13e4115d0c6d9448ac91291908c90e4508846b05e000f299131a0a2284f2c6a1b11ac2f00079159057899062b24ae88d0306bc07000790f25e500a2fe0a81402f73edbc023962aad80ad05501c216aaaff014001e43c9794211f78730de0448f54384e61df480e0c4ac0c59d00bc175d086a57c2c17fa4ca162340700015a0781650b2102362c5337272e64046429287c831055122c0003c97940b00297b3705b8d20a11162218ab173f419037ba43aee8dc9cb9970490918ea4d2d2c9902c000f284211e32c55c258b05ff1384689c13c7ec42000,
  0x656a84b694025811d4eac31ba4e54d29e1742c0001300a0869618cb272a6c5c8008820d818ac308f1c4b6818160001e43ca1542640315157eb35010360620381345eac4786b030a8c53f487a214508a86b884000f202f4551082c11d85f3aec66310a1154c0db3026172550b28360bc0001c32208c11cb6a001291908c90e6622e4000981a6809de8aa1602c0003c815a2b11d85f3af188828842a80e19104608e5b46c0b912826581c6423243910a281ac210002013e227c5088841a2e400084172210003c87944182fd6415e2a84c83a0620d8f19df2da060d788d33422442463234a4d488e7108001e43036cc0981b165070c88234822da18d920911166684a46423243910a281ac418004f71b0560b88b920a001e43ca074132b21df60618c1336512222ccd0948c8464872214503586c0007900cdb356415e2a84c83a062c68f19e108eb344699a1122123191a526a44738b90008044fc61652cac89884,
  0x644250b11a103032c003ca16078c358cb09e0c5b1b226351ba368a18d424d29113a7a341468b0000f21e50062ba0202e04b2c40980c1158f6c6c450a13429484a0cb28c509128cb000f29c93b1010041b1b1a00c285b0a521a032d4689412c44c8d4617a60200010e28c431170d0000a35941132344fd168cb000f21e504c0a25759105c2c40980c115648810358945ec2c0003ca478d998185f0ba0cc134153ae58a34322634148509e34a41ae35365226a454691921c518d4893120cd042000790f25e509714485856432040480081988b4945e7b5a3b41ce2e3b26f8ed1bf3b6703189dbb85776e19de353040001e43c9794af1b0abf009150c185e5fc2e457d64154264469b4404d696699d04d588580888f6d8c4204608e0e8b6971030178001aa3362245c800790f284f441ac429a3d82659a2101d038160794ac3960d6061853930bf18a5ccfd9704447691f1d4489f622f69644c6d8e61c63407b0b9,
  0x3f6020005516445d68681b0bc001e43ca12e2b0d72ff13c080003c8792178148086c0af82e81073edbc0200d2c8d88258ad158c89b1856a1c5d40d8080012f4b0033020001e4008020aba809646c4b06aa84b15a2b02eb22476d8eb20560a217cf19d26351a809c6814342a3580d010001e43c90212f62a1830402b84f441130099ad2cd09658c2e833ac880d7f0a115282c56535408131299e38d516c89810000f24101025fc17ceb0200004002fc153ae75a313666060cc13162644c682891414278e35c6a040001e43c9794bf0042ae5fe591608ad10a2b02585d476d8d9105f8dc144e931a3c71a050c6a0d694889c6d522a344988b2184f0dba961aca504a0963426a406808000f21e481030717ca88201080202fa3b2e0290543bd374020003ca3af0551dc62160c64450a1196948f186301013c18b636451ba36c6a14a44d48a8d2325199a008000f20aea00010250b11a1030020003c80981450015d,
  0x1522a1f89fa044001e4bca578afc17822000f25e50222401cc3a01573edbc0200d740dc0cb3be004ecdda99276cdf0e11d1394f8e800520bc5c57f2fc0bb59006800794216aaaff0bc001e43c979460c0aafe5f8d805c8991540bc4207f11a80966d62838c203585138a794258150000542f02f10917c278a242d0c8ed23609878dd9bbe004054003ca8f00fa3d1e577aef842000476c1e0a8a315a2a427a0e92014427800792f295e2be0881765e8100665d41b8260bc0f01cc5f10885a3bb7d6f81780023c476290540ab41a210003ca39218c359c276cdf5dab7c0051dde0303782f0ab20df5e22144fa550bc0001001505ed88568854760540005a0b671c17800790f25e52bc57c1102e81006e5acb203c3921ae1f19603005400374022e980ab7574e02aad004ad22cc08800710ef5c4bbe37c028003c87920ac050150444803a0730100a81402f2fe550ad36057ce7db780401a12c1005d6c617a020a9,
  0xe61bdad2ac12e2504082609e12cf542e764df0e502200013c2d1ea84cec9be1ca09e001e51d70c477e4104c3d413c003c8792f295e037096aa60a1ea55ee25fa38804c001e50100452f41307402ac0017c328be13c110007926381345f0a44bd0b37c6fa0980023c60e17025a19ac80290888c1127ac29000790f2a5e05b0b45a80f0269eed8dd90ac144ecd29a51ac8098003c8794d86098150e80882d85a2b6b401a8a92d480c130ae6c6088003c879304de380d8bf154dc98e5a08f0858512105c40f0220000be2f9001aa4280a800792f295e4bd044ac43a0150200ecb581e9eeec9be3b3394df62f9c2078040000102c0720191620b917e4201eac830c080000960dc081c8044001e4bca73edbc02001740e89b83ef746dc5b90225f8d827da441322a8fcb0b8f11ea4b0521c264002000790f24100220a41d23c05e60e12cb22b10b4088003c9794af1b0abf9f61698605200008a3c05e4788ed83b73,
  0x792f297e36004c098003c97941497e3600840f83987f31cbb23a86f8102344e0b93367ecd508803c110279c003c001e501e908796393be77a078003c88e616c1e81e3d8b88c308210e18d2401e0011e8e2bbd77c1fc000730e821017873000f25e5052578d842103e0fe25c5644113c230398741080bc290007926392301e0df1e846000790f28288811062143fa0f3f666a1289f764df1d9b7d4a670cef88c1121041ea100fe000224780861cc379c006e2502909715828a3b248764ecc290007120f9c41522c1328193b26f8ecdbe9e1128001e505110220c4284f41e9243f89f0c4944290003d5095d937c394144003c8792f28112fc6c00983986f5d91d5ad2ac1382360408209e1442d0d13aa69c110003d87ec1c0510000dc259fb09e0002787404c0be5ec5f2051c01b05c390098003c8792bb23a88d8102e51e45f10416d6804f000f21e50745800bc28c5f3ca409df09e130ef5668e804c001e4022,
  0xe4b112d0f903c0000239202206c1138877ae25df1c4780fc5e10df86f1102c04937cf880f01b000d71d937c094088003c9794e21de81c712ef8e21c57801f0393c21befa120a5611281c4da526c821df1b0404a078003c9794d9dcc36801a5e8e713a7c416024b8877a071c4bbe388f01f8bc239a37c3907c7d10dd20a5611281c4da526c821df1b0404a06c003ca0ae13808011710ef40bb89716efa891c471af000abc237c37c24be886ec5a5438f7229712c12c022001f14af02a001ecb5c310ec808800794d9dcc36801b44a7bb8877ae25df1cc0926f9f14af020001d937c02e0248b00d000f25e502705c0b4e7004000f21e4bca0020180297b9fe66032030010e480880401a078113ef04c080080150e8149b0abf82616c2d2d02aa721b18a31520d90796a85c06c008007940557fb0015a054003c9794148bccbd390c1c1b0811062161485e406bfc0a83715e24405245a5a1480004b0b4ac829000,
  0x6ce190bc06e0922ba20cfa04895cbe07c05a00262c42a5027103c0d6c8124961264db514640fc4d86d845849000f240e4ca2e406938a882c20e83244696f011f70860de2ba7d31d4861b43200079500970cc56c7124391e00de001a00f996614a62add7f82183200015d1067d2061f73b82900079002c1681c9ee5c80d1614e20e8ce99f131315b199c0f8241b282d000f20bc2e60dd1184e8ab33ab910389881a7b424bd625849816a7805a001e4bca67e970539b69cc9a8608bd1eb12133c00092001b380b6d2db9b5b6d0160003d86c3000c0003ca4809083b82e0002a62301e000f25e531c68602d1f89c13c9c446c46596d7c7c40b4f81ed3b36425002c003e26ce079b438803805c7a82605a121f180b883465f909c0f81c907c46608bcc5000b000f21e4bca05a5a03e3ef0e4798f0041062b118ecc515c0b4002c28900922082d000e29c633e71ae38130007d13dcb901a0123ccb0a888820e9f907c,
  0x40e1201e06f0f81d1620313c08303888b49a0f0003c979411c0e40427490c0d0885c28327352988e3fc79a5f4ce3be0007400001db201c9ac4ea5981a9ccb8437800794c89b19ed03409c9d47d03c0716fa0c9cc0c694c475883dc7c0784ba9a09303c000f25e502d7d111120a567ac1f43f0491120f16e2dd0340909d38877a071c4bbe41e710e28550f8b11b24ef11e0b40005c7e210cb11c60481b43e0782ee711b3b98012e2678388078001e43c97940b520b1c4acf5824889110191f88432c457cb40258060f0db30811c0b4003c83dac1c2e8440f8578b41c9078190004fa092001e4bca05a124e71e6066fc6584c504a2ba7d3e34ae71c3e02d0001bc248642be0f41e1c638e1f0248007920c8323096d6db0320007912c4b406f0000c82ab6a610d9e5eaa80820725d864000f21e485c7e210cb1318ac8578b402404b3e8d683ca2a6d849308092001e43c9794f5a901ce3cc0cc193f105adb1b5b69,
  0x15c260049b288481dbb01247ede1d437a757489d78470002183e0470241dc9db546c73b8a714d14cce4090004e09b478077000f25e50742e64e81d3b263a2bc488ae5c290d1f4439cc22043ac47ff411060f91e646d33a99768ef1dbbbb0e8001e48170392d5b207188c93697a3f10c2b845c435acb1018874000f26a140d61c05c38cd20c8001e4ba7a58dd5c94440140ed441db38e1f01e800792f280d82d7ce109c903c07c0bc2d83d0f89052b1c90922241a86439e0b4003c82d00f8b938877ae2ddf38d60ce381f0007940bc2d87c3920d41e9cf2c2174124b007a001e405a0845a021000792f29f42414ac1f83e8495b816c2d02f5ba1f00d1c92740f5c401c3f6e25b220f11e0f0003c97940b5c90617ad480c031c888738f3033050fc41e23e11a2451f8719a405c0d4042e4a20b083a6481f28eb63013104168007920f27d0ae88295c128240f8f8d611770380249d03c000f25e54c5a50fd44309c,
  0x5bad8c390a10f876e9203104ab58c5b041161b92030d4e2204003ca2755acb9a889960e9903644e22083e32415e2b8378820005ddb180915cd96215440f01dc9d882000f29a002dad6a211b3206c89c47933c0e41c55d081000f200e0176c8fa49aadd476cfc5087c5e66c039096a72b84608254b862c3702d0000edc902d0361467b88103406c0038803805dc4be90a214400288818c204080074cdd29603b000f25e501b7e257daf1e60773e8f387c0f08ed1c8a305a001e482d6e8e980b03d05211dc9375a58e9c051cb888da02e3673b61f28e829000f21e4bca7ac010f31ce064100b4047000f9dc937574e02a5293a764df1d9b7d3840f4003c9052011c93a76ea028e58226d0d9c14800792f28b083d0520aa9031c3cc73a2227106611c3fd1940e1d0570aa884df00b80988ca21ea829000dda8b3770fe0028ca0715d10903025a481d0003c8792e4c30bd63012e4323950e81f03c2c26c65dc0e525,
  0x5b9484550777e63fc4280098b35a214b35c33984200079220c37817038fa5b23025bb034509dc5e61c841000790f25e531e638266210af155016629b14ae298408007920b5c90290c2dd01dba66eb112973a70f8770051c77c81b4003c9794145f44444829583e8899f53cd8f0610000fa7bbb26f872828800710ef5c4bbe78037de103e000f2014b74076059d3444a5ce9c2e0430da1f27c9693080941480086e0ec14851274ec9be1ca05a001e4bca7e27982e0433ce5883687c048094c20290000c014c37036f9dc903b0221081f0510b70318401b000f25e501b7ac01023d203cc7381983203c204418820de185a002d036001e556b510c8228a711581bd6e8aa0de0001201a942fa67bcd40392cdb24d37c620c003ca2c220ab5a88641145388ac0deb7455082000f21e53f103805db24257d25f81c8387c6d8c3935b04a1f13898b62c1b841000790f25e50162c22043088203805db24257d25f81c838,
  0x7293cd20b236cd2e43687c04b416549c09f265e44c0d06f4a01e01a2bc1b27c17e078000393e23860f02706d0007012c12c0c2001ba3a66eae9ce04f99e610816800792f2836be20d8289c902d052185ba016076dd5f444461c95920cf91341f56e829000f21e4bca7ad110e700408e79a900282d00cce99dc1020e00f0a214a069f4cf79b207259c251f49c9398c216c9805100014a05c0e3e95c0294001299ef5acb0bb26f80e851b635c01f26b552966294003ca1593ea274515b8f6d2837e700e4c464b972a28c0037402ce984f8a202efa66c8a2000f21bb55aad63cd378f918ed91703e212e2b13f92a4dc26a8b393972e55a99076a43c542d2115c094d98a2000f269e4b30f83c4c22631f827c000f91e70444f000702ed1c2bb770ceeda9bbc118001e4bca0daf5802047a4079a221ce0660c84081e10405842817038fa5b23025bb034509dc5e61c8368007955089d56b640d91388841302b856544,
  0x40e0dc02800764df1d9b7d3827082a82d000f25e50660b8150218513ced795c1620f0124029c47d10ddc4a417101f48e18c274f81be1c16fa014003c9794dd00b01474c0edbaba786efa1871cb0149584d3680640d68f3673b6df2b037d3820a4003c9602c7812cf5036001e4bca7cee480ac377d00452b2413bc220448256020440003b0a2054003c8792f2a1bbe84ac9044407d1126c5b12fa12a1682d87b38e045ba3a607a044000115ba12c1201a9eee200e3896c883c4d88f5da13e778725a6bc84381100006c14be77240401d851020001e43c97950ddf44a84ac9044407d1126c44a82d078041ba01674cdd56eb6374e02a8d022764df1b3b9801260408000790f282584e0ae0400a822710ef40b81c712ef8b3b8b3c4c5820b8d71ee452e061020001e52dd5b806a7bb8877ae25df1e23980c825800a24109d937c02e0685a36773002406b7474c6041e0007900b41e043096168b202d000f21e4bca,
  0x8614662c425c3399ff8f34cc99c6384e000f20c61850dc15c003c9794298574410133b92b8fba3a3d03c560a8a1f132a66164144003c979405c0e3f10e93a60686e6c8b0853bda79a2482723f1566b4394ea9cc3d60fd454d02c8270007902b84c4419dc6747d8eea8a1380001e1062b0b086f5bad8c0b81c1420a5702f34e20e03935b070001e43ca6e8e980b161036078428ac02e0716eb635c0284148395e7314f28763161b80d80079530d212521102283b2e15f209414800792f281531c4e206c14972a4d5081d04309c0ddd401b000f251f88b63b3b83c13b5ea12e210a40133b5b2560968138000776aa21a4384b0000cd0320715e10c003ab6ecebdbc5226f40dc003c914c221b1d1747e1c9d4518052001e48170381d0243766c829ded23f6f0ea1bd3aba44ebc0d800790f25e539202afa21bc444ac9043f07d112d880dafa3620a43d80512a0b679cf7710ef40e38977c7112a8556c823c4d9fd,
  0xdd1d30166eae9c1e80a7b208ab0d5d66c7003103338201c003c9794040088057ad11002047a40738f30289840cdb101b5822041281e15801c4107501842d6eae01420726b4289663f13026316a014003c979406a6c4f79660707d0fc9a6f3139273884fd45b2404c01a80600002cb74038a10ea1c442817038bcc038007920cc8580c07605012807008b804081c9af2cc7e0f14c601c000387c48d83884e000775bb07fa4ede41c0007941ec0d83803c2b1a023b09c20c3796102e07274b640dc0e4f281b000f21e53a502cb7450bdc46c22c498760e490a218af1394e4d6b3c1833985e0f24d062c3704e000f25e531c070dd00b2710fec382187106277c1c0007941380d4f79d2e20371e5714099c6b9171ce401c000792f29c9cb972a06c1c31c09c0900d4418853de7481c0dc7942d207090d9053bda1253a8d40f51f09c93a0a02773b80d80011b114fe364072168003ca4e21389d1612e415c1d071,
  0x22c39f12c26c81ca3eaf25f4218060007d2b80548ad5f4050000103ec7cd38811000fa4fc0a915abe808000792f29b12b93ca114269db7c4d90538ad7b4f34f989d018001e43c9794e65c93947300565cbe886f2a12b4b872c01c01b1c0180401983263cd884489610066801800790f240831e1122a04b19e33407040022274a99b12b704a0b4c7875020001e43c99ea1742c04404a79d5b96831f3b016875020001e40667da624128240dd229c4389388fc4198329125b006000792f29ba3a607601dca37574efa21bb60972ea40525661d2a1cabac274eb84dbb26f8ec1d9bb56faee1bf9c17040cdfda123807092914b00e0000380c02000c1a0362e8adce30250c53b0e0b7c6fa00c0000306a0c5609c304a7a401800006718319c36fa131be1c42fc1ac018007900cc1936258229c4408004a668f48963872a4972594b64987e0c64f6040003c8794199f69890dd229c4017713448e20330647965700c,
  0x158b7850c4d7b9100272357c4224760eb3b8695ee828000f281ab966c4b04128343d22b4561df06d4d12f2ce66f2b01a800792f280b81c2fd09c221dc06cf89c985f6c8bce5c9975722865c06b1d8484f2b472624b53383600011a06ae0088001e43c9794771f13a86c88d91dbac1434d2683ad356ef4d29f2126f04de1b377e25a734214d44d533b4025a3a53ba7a1740d8003c8792f282a02a0aa54cb19613a6d9dcc0257340d0f481b77a05c0e4257d2051663635c017c5688e152e6cd8b9c3eaf05dfa324709543aba812c244f03aa09ab123fb2e28ac9d9d90406a001e4bca638c7a21034000fe49d396764df0c0c0cad6a5d2f01b000f20330687f3308c482572d228370170380300d85405458c06000790f25e5362572794b798908a1346781b3b61a5f48ad798c08392f31426ac49a3d7272e65c121696d1c7b01b000f25e531d6382bd38a07036001e43c979415820967018150150142c2c7022a71,
  0x5bc78026850000f28ae0142c2b31b1ae073017df78ad11ce69cd97e5dae70349f53c0135c5045718b4d2a89106c000120252c254c0605c012070c90140c40cc003c8792f29ba3a602c030140560820cc1b31c4e2160b43620b61700e0177ca598260450a07cd0308b0500001113a012170003c8792f281a1e988477d5f9e6082938229643e605845bf7110818432f909b4d6919e50b6001e43c9794150151612a2e602639a3d3109273e2750cc8f033303805c2285f5847ce682f25f42182c00004a024c94ec2754c40e3e20e4b0826000790dd01b054054584a8b98734130128093255683101c0280d8000466e8d9dcc01b098001e401c02e5a8aebe902909c2685f3eae6dce046000f20b43621582b41b0250804e81100906c001e401c02f3b1b22e02ccf8a6f040000f28f49df06a0729a3374bc0d8003c82d4b8028035000f21e4bca06b31261027051354311686c4b05b49df080095b3831102455b281e,
  0x98809c1886b6c9365f106a564f793512c24c98c7ba624f431024000216f89798a15bc83c498393f61ac003c8792f282c0633ea42c2403909af88f7af3126285699b33782344b3230d2c98a9cd89a69a9a71350900019d94544c89c72869000160fc063000f280d0176c4032b58504bcb38f4a806234f9f1250988b815918f11135e0905b000f201285c5825a2290500001541902a0667a5fc8362750300d54e5000d80038802e071f49922fc16e128500be0d82e86315a160fc036000f29790a10c6d90fc3e20d4fd5192553fa234318000c6fd4341fd6842387ba6b67c9c8358bb1f0ff43180024249143b4f1ee1a00039167c198003ca3de7d44738a5dae31f12553c0244268455a618c003c8082f967596a730135cd1f5736e702e800020161792fa14216c000887eebc043058000f202815e0be105af8101422a4452539921400005015b3f1b22380d4140003ca5e428507acb714e312aa3911b45048be2,
  0x6e805db3b98036160003c97947b98e05ba5edd9bb828000f25e50482740a00e3e984a018f485d7f25f8361e0588d90268ad1527d507b9c7ea115cdb664787f4ee39a11ce601b20822044a1aa2627c018003356585141b000790090128062b8b816639815b0304739a35c6d9deb9b150265ce2383e8efde0806000f25e531c050090129612a658dcc4eb734115cd85b7380a0003c8793109fcc417e0c79cc4eb082e68af39b08ae702d828000f21e4bca006f9deb1e68880a1f88366381602f8412d05921c84502e77c2e1e9006000060347f217c0002404ab040600c0000c82a82a0904e80e058048030ae271098160003c88847a5f6c412fc6481a0417ca1627595e730115cd05b7391f5cdaf20be2197d0580007b8f988d0b6001e4bca5c0d926986a8429a9a61360b0001d937c03405ca99616cee60049160900001b36215a2b02dcf787207020c250900901280c5820d8003c9794fb5609e93be5f82c048,
  0x2e8ed1e87246c21c509f23e06ade0893122efd6fa5412c05c000ad5be814543c1470efc0b800790f29f88093d2a71fc82403405eb5c0c5015092f0286234d51ab69062fd8450966ced94cd1a2120024003e92745f9c43bd0381b212827568d900f02408a0900040d048059821da04e28507adc07224d658270002b56944511c090003ca608768439f5072f05c51ef77e245c6b900ccf3da434e262058003c8794f9c12025006f8c0b3b26f80240b84aad7030b41612e60a1ff2e00820e96ebd97c41b21140f9ac5b2a90629b4d187a009000f20560979f4fa4d71b146aec5be3db700df8140007d24ea1c81c082b80b796c03c1140b000792f28190540aa0a80337474c058b0953730e69cdb9c0501a8128090b858df4b8877a072759f86c6b321284515a2a4471f5782135c53bf3b68e1c68727c42a1c8066248484758ec50e9a8969334cea105e006000f282c1e92745f9f481c0d9094f02c43ea13435000,
  0x1e5087a68284f81f270ee20d5b8a126245c62084a82580c000790f25e50250b8e21de81c031095f49669bcea1f13ac75a05c2b3e56c8e60568a9734815f039b782e29ce3bf71a8e1c80a80cc3a4758ec4d44d89a27a25a99c628bc50805c003ca
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (1393, 0x2420000004000184, 0x1100000),
  (1015, 0x300180010e0013c6, 0x600000000000400),
  (1397, 0x210000a021000000000000, 0xa000),
  (1395, 0x100000011c4, 0x200800000000),
  (1399, 0x10000b031d10006021340, 0x2200042410),
  (1400, 0x21042, 0x40200000),
  (183, 0x2e6, 0x800000000080000000000000000200000001000811),
  (840, 0x50000000500000, 0x2000000000007000000000),
  (856, 0xa07100008c700000, 0x700000ac01),
  (320, 0x200000010013e6, 0x800000000080000000000000000200000002000c11),
  (225, 0x10000b0e1000000000000, 0x102000000000),
  (651, 0xc2000000e005246, 0x0),
  (677, 0x18041c4, 0x0),
  (611, 0x2420600046000184, 0x10000000000),
  (331, 0x80000008900000089000184, 0x2000810000000000),
  (252, 0x600302000202, 0x8000000000000016c01),
  (189, 0x28008c60600302000202, 0x14401),
  (642, 0x8c78600302000202, 0x496c11),
  (510, 0x1000000000001006, 0x4800000000000000),
  (645, 0x286, 0x80100000000),
  (647, 0x11001144, 0x20000000),
  (326, 0x60000a1000206000202, 0xa10000),
  (421, 0x4000000086000000000, 0x10000000000600801),
  (624, 0x1104, 0x410000000000000),
  (718, 0x2001a00100001146, 0x600000000000000),
  (726, 0x2001600100000384, 0x400080000000400),
  (821, 0x100010811c4, 0x200000000000),
  (740, 0x9020800000009020, 0x1000000000),
  (201, 0x982040108b000100, 0x400000000004400),
  (296, 0x14011c0, 0x100000),
  (314, 0x204200000000, 0xc0000000000000000000),
  (560, 0x2008204, 0x40400000),
  (294, 0x810095011c0, 0x800000000000),
  (292, 0x4011000000000000, 0x4000000000000004411),
  (223, 0x10000800090001c0, 0x400800200004400),
  (30, 0x10002e6, 0x800000000080000000000000000200000000000c11),
  (190, 0x10000a071000000000000, 0x700000a000),
  (200, 0x8800010047e6, 0x800000000080000000000000000200008200001801),
  (302, 0x9082020, 0x1200000000000000),
  (1, 0x4210000000000000000000000000000000000000000000, 0x0),
  (313, 0x8e4, 0x1),
  (377, 0x1002010000, 0x100000000010000000000000000000001000000),
  (323, 0x2000000000049d4, 0x10000100001000010000000000000000000001000423),
  (457, 0x1000000010000, 0x10000000001000000000000000000000000000000000),
  (488, 0x8000004180, 0x2200000000),
  (605, 0x218080000049c4, 0x400000200000000),
  (717, 0x20212080000049c4, 0x200000000),
  (219, 0x400000000000000000000020018000060249d4, 0x10000000000000000000000000000200000201010623),
  (632, 0x4022442200004020000, 0x0),
  (772, 0x10000b10100000ea24104, 0x200008200001400),
  (812, 0x10000000c040d0, 0xa02000000000000),
  (628, 0x6203a000020204010, 0x10400000000010000),
  (277, 0x49d4, 0x10000100001000010000000000000000000001000423),
  (531, 0x10000802124210000, 0x80000010008000000000000000000000200080000000),
  (720, 0x20012080240049c4, 0x1000000000000000000000000200010000),
  (724, 0x40000040000000000000000000008200a00026220000, 0x10000000000000000000000000000420000200010203),
  (744, 0x40000000000000000000008211a80026024980, 0x10000200000000000000000000000420000201010203),
  (777, 0x2001700100000000, 0x400000000000000),
  (817, 0x2112080260249c4, 0x200000000000000000000000000000201000000),
  (818, 0x211000102020000, 0x1000200000000000000000000000000000000000000),
  (384, 0x2000000040059c4, 0x10800100001080010000000000000000000001000433),
  (814, 0x9c4, 0x10800100000000010000000000000000000005000000),
  (822, 0x24218000240259c4, 0x200000000),
  (311, 0x2001200100000000, 0x8000000000028010000),
  (823, 0x10000a021300002121000, 0xa02002200008000),
  (854, 0x4000c00080000000800, 0x10000000000010000),
  (805, 0x402000004020000, 0x800000000000000000008402),
  (662, 0x400000000000000000000024218000060259c4, 0x10800200000000000000000000000200000201010413),
  (667, 0x10000004180, 0x80200000000),
  (258, 0x10000a031000024020000, 0xa432),
  (804, 0x8000980000009800, 0x200000000000000),
  (825, 0x10000a031200024020000, 0x8432),
  (723, 0x4010000a821b800861251c4, 0x600008220018421),
  (859, 0xe6, 0x1000001),
  (446, 0x904, 0x1000001010000),
  (530, 0x6008021002109c6, 0x10000000001000000000000000000001000001000401),
  (532, 0x100010000202180210000, 0x40000000004000000000000000000021800020000000),
  (120, 0x2000000000009c6, 0x10000000001000000000000000000001000001000401),
  (663, 0x210000082021042, 0x1200000),
  (918, 0x16001000001c0, 0x8400000000000000),
  (711, 0x310a00006021102, 0x8c80000001000000),
  (924, 0x21006, 0x48000000),
  (925, 0x12000000001c0, 0x8400080200000000),
  (278, 0x8211a00126021046, 0x1000000000000000000400001081010201),
  (203, 0x1080100000011c4, 0x200000000000),
  (179, 0x2000000000009c6, 0x10000000001000000000000000000000000001000421),
  (206, 0x10400001184, 0x800000000),
  (14, 0x400000000000000000000020012000260219c6, 0x600000281012401),
  (298, 0x10031003100000000, 0x30),
  (334, 0x5000000c90080001900, 0x18600001000010420),
  (341, 0x10000a031b800861251c4, 0x60000b220018421),
  (473, 0x2021200000000000, 0x10200000000),
  (534, 0xa020e82020021046, 0x200000000000000),
  (535, 0x200000000000024020000, 0x80000000000000000000a400),
  (205, 0x10021002100000000, 0x8000000000000000000000000000000000),
  (276, 0x1006, 0x4800000000000000),
  (264, 0x400000000000000000000024012000861219c6, 0x10000000000000000000000000000200000220010421),
  (73, 0x9c6, 0x10000000001000000000000000000000000001000421),
  (204, 0x4000000000000000000000200120002e2043d6, 0x200000200151c01),
  (227, 0x40003d6, 0x200201010000),
  (284, 0x8858000008100000, 0x0),
  (335, 0x900090000000000, 0x10000000001010801),
  (253, 0x4000000000000000000000002100000e0011c4, 0x2200000201010801),
  (310, 0x100000011c4, 0x400800000000),
  (100, 0x4000000000000000000000202128000e0213c6, 0x200000201050c21),
  (62, 0x10000000003c6, 0x10000000001000000000000000000000000001000c21),
  (102, 0xd082022823103c6, 0x200800000021400),
  (176, 0x1080000000001c0, 0x800200000000),
  (95, 0xc000000000003c6, 0x10000000001000000000000000000201000001000c01),
  (111, 0x4200000000000000000000000000000000000000000182, 0x10000000000000000000000000000000000001000400),
  (182, 0x4000000000000000000000000000000000000000000000, 0x80),
  (217, 0x600, 0x1010000),
  (88, 0x8001902100008220, 0x0),
  (266, 0x881008000000, 0x20800000),
  (327, 0x400290009002600, 0x0),
  (367, 0x1001b00109000000, 0x200000000000000000000000000000200000000010000),
  (373, 0x1001a00101000000, 0x1000000000000000000000000002210000),
  (382, 0x206, 0x8010000),
  (385, 0x1001882109280000, 0x400008004000000),
  (402, 0x1000004212, 0x1200000000000000),
  (403, 0x1401882109286412, 0x8004020000),
  (408, 0x9910090c2202, 0x202200004000160),
  (393, 0x1000000210, 0x10200000),
  (442, 0x1a0a1000000000000, 0x8000000000000000000000000000000000),
  (472, 0x21000020a1000000a00000, 0x208000000000),
  (329, 0x100002021000000a00000, 0x802208000004020),
  (211, 0x24018910092c0452, 0x202208914020121),
  (522, 0x20000008280000, 0x1200000000000000),
  (528, 0x402000000002442, 0x200000000000000),
  (533, 0x8280000, 0x1200000000000000),
  (287, 0x801000000200, 0x2100),
  (42, 0x600, 0x90000),
  (216, 0x100004011000000000000, 0x102000000000000000004020),
  (536, 0x881008000000, 0x10820000),
  (268, 0xa810090c2616, 0x200000000000000000000000000000400008204030141),
  (440, 0x881009080000, 0x1600000000000000),
  (279, 0x8180000, 0x1600000000000000),
  (265, 0x9082000, 0x1600000000000040),
  (469, 0x1000110001080000, 0x8400000004000000),
  (224, 0x0, 0x1400000000000160),
  (191, 0x2100008211490009840212, 0x10000001000009400020100),
  (209, 0x4211b90009083212, 0x1402009906134121),
  (257, 0x1201b00109080284, 0x400000000000000),
  (322, 0x100008011080049280000, 0x400200100002c100),
  (32, 0x10000c811090049300212, 0x100002c100),
  (255, 0x1001b00109080000, 0x600000000000000),
  (283, 0xc4, 0x5001),
  (353, 0x84010, 0x14000000),
  (18, 0xb0019100090c0000, 0x600004924001121),
  (34, 0x200000000000ce0, 0x2000000000200000000000000000000000000005),
  (82, 0x4281b00011840212, 0x40014200020000),
  (221, 0x1001b800090c6e02, 0x200000000000000000000000000000800008a04010105),
  (263, 0x2000000000006000, 0x8400000000000000),
  (344, 0x30019100190c6000, 0x600000804000120),
  (24, 0x10019810090c6e02, 0x200000000000000000000000000000800208a04010101),
  (28, 0x1900091006402, 0x200000000000000000000000000000a00000200010000),
  (121, 0x10019000910c0000, 0x4000000000000000000000000400000244000000),
  (256, 0x10019000010c0000, 0x200000000000000000000000040000024c010000),
  (43, 0x40000000000000000000003441414001842422, 0x4000000000000000000000000a00000044010101),
  (13, 0x10c0014, 0x8400000000020040),
  (210, 0xd0804c2, 0x1600000002000000),
  (184, 0x204000000000286, 0x8000000000000000),
  (31, 0x80000000c10, 0x1200000000000000),
  (7, 0x880001000682, 0x8200010101),
  (9, 0x1100110000, 0x41),
  (46, 0x300100010000, 0xa000000),
  (93, 0x800010c0c00, 0x201000000000000),
  (78, 0x1104000001000000, 0x4100000),
  (147, 0x880080050296, 0x480001),
  (114, 0x880100010480, 0x9002080001),
  (0, 0x4000000000000000000000000000000000000000000080, 0x101),
  (3, 0x200000000, 0x1010000),
  (12, 0x994, 0x100000000010000000000000000000001000623),
  (33, 0x9c6, 0x1000401),
  (37, 0x410001000100000000, 0x20000000000000000000000000000410000),
  (29, 0x9000984, 0x2200000000000000),
  (45, 0x2442000200000000, 0x800000000000),
  (47, 0x8000000184, 0xa80000000000),
  (10, 0x1020300031f000994, 0x880000830603),
  (81, 0x10211000042000810, 0x4001400000000800400),
  (72, 0x810, 0x1080000000000000),
  (65, 0x1000900, 0x12000000),
  (99, 0x210000402001984, 0x810020030200),
  (118, 0x80018031000000000000, 0x30),
  (17, 0x10001c011204288000000, 0x102c80000900030),
  (115, 0x210000082100920, 0x400000000830400),
  (126, 0x10011000100000000, 0x80000000000000000000000000110000),
  (60, 0x200000000984, 0x800000000080000000000000000000000002000001),
  (70, 0x8202000904, 0x10010000),
  (58, 0x1000000010000, 0x11),
  (61, 0x1000100010000, 0x41),
  (128, 0x20080809f000900, 0x400),
  (131, 0x3031008297001100, 0x400000000022601),
  (139, 0x100010021000000000000, 0x10000000002000000000000000000000002100210000),
  (157, 0x2029000000000000, 0x2000000000000002220),
  (158, 0x2000000809606001004, 0x80000120410),
  (162, 0x1202100802d000950, 0x10000000001000000000000000001200000000010000),
  (96, 0x410000805180010000, 0x800000000000800000),
  (59, 0x200000004000984, 0x12000601),
  (20, 0x1000100010084, 0x1),
  (44, 0x208100010000, 0x8000021),
  (54, 0x10011000000000000, 0x1000010000080000000000000000000001100110000),
  (66, 0x210000042100000, 0x400000000820000),
  (74, 0x18001c011000041000000, 0x2c10000000030),
  (40, 0x3420288290001980, 0x900100100030400),
  (80, 0x10211208200001054, 0x1c00800000900420),
  (86, 0x81000000850, 0x800000000000),
  (89, 0x8200200082002184, 0x410000000400000),
  (55, 0x10001881188000000, 0x80000000000000000000000000010000),
  (77, 0x12021880188000184, 0x80000000000000000000010000010000),
  (4, 0x8200000984, 0x601),
  (6, 0x8100010986, 0x200020411),
  (15, 0x2090030020920, 0x200000000000000),
  (16, 0x2090036121924, 0x0),
  (19, 0x90030003920, 0x200000000000000),
  (26, 0x10080060259c4, 0x800300000080010000000000000000000201010413),
  (51, 0x200800086004100, 0x0),
  (67, 0x3000000000003184, 0x300000),
  (52, 0x3000000020087000, 0x200000),
  (63, 0x300000002a089984, 0x200000240),
  (69, 0x10800300e5904, 0x200000000000000000000000200000200000240),
  (75, 0x210880030001984, 0x400000200004603),
  (91, 0x9c4, 0x1004401),
  (50, 0x1080036060984, 0x200000200814601),
  (92, 0x10410001300660a4, 0x280810001),
  (101, 0x10041004100000000, 0x100000000000000000000000000000000000),
  (103, 0x8940880000000000, 0x10000000009018040),
  (79, 0x8800080009c4, 0x4401),
  (98, 0x300000a0300241a0, 0x800000000000000),
  (104, 0x80000000900000009a100000, 0x101000000000),
  (71, 0x10060994, 0x621),
  (90, 0x202000002160000, 0x400000000000000),
  (11, 0x108008e000984, 0x200814600),
  (94, 0x20108008e000984, 0x200810600),
  (2, 0x88000000984, 0x200000601),
  (53, 0x4000001050000010500000, 0x101000000000),
  (87, 0x1008006025984, 0x800200000000000000000000000000000201010633),
  (5, 0x1408106000984, 0x80208810601),
  (39, 0x2021008124000910, 0x1200000000010000),
  (21, 0x3041600110026000, 0x200000000020000000000000000000000010220010001),
  (8, 0x2000000000000000140810e000994, 0x200080200810601),
  (22, 0x140810a1a1984, 0x800000000000000000000000000200000211814601),
  (23, 0x10500081881a1104, 0x4220000000010000)
]

private def stream4_0 : List Nat := [
  0xe31c7569686dc40856629f3ba803c152e04664bcd9e13bd704a54072a5d44fb95409202c5e10acec4595b671438c411096a53c004ec75c5c1abb82028171f3297577446b4092038ae14b8007194d04f89b038644cc07c75ea5de71d93ac215c3205708a5c0038e54a6fc1f8383acebc00048ab6a954b82e0707594b8006e2069d7cc275cd5dc10147cc53c241575780b62f1cb038cee0833831653c0007a0ee81e2f000718e35c72bb13e26e9a1913300703e14f6d4db1b736f396e19acb84400d7102ba874cd78429bfab8af0718e41ca934938bd4904892d25816253c000b217a9905e80071801dbd34c02345a64bcd2b736c1a3af740ea1e8bc366e149a2a036902143bb4930a6229e3f80ff114881cc96b015d780071cebd76c5e140ebc0038c0660e8ad81cad53ba803c1ad6de9a6011a2cdaab336cacc001c638d71c089d74ec2b470cb80140851c82e3e62bacd9b98486ecddeb5ca54068104d56b,
  0x800f812b4c2c65c00a05c54a0edd4d2f52e5c0003af345040d482a09a094149a489d3b8d100004e09a08410000d0c08371688dc8d152f05e13699955344001db54589ceb6773c134cd35a64567e90400054e75e6a41502909a096271a49dcebc003b604e09a274ee7826acd302407c095a6963698050b805c54a0edd49a252eebc0045720c794f513952e001c6b8e75afc9d639d5d28b00038d71d515d639d38759ca7ae975ea5d16019026ecdfa55306853c00410022fd01a22c2c0069d9d53458000b09600705800038da82f062e4861408b1160008213b299d596f4d319c36a9eb0400038c71ae38ad9552c870c1a02ea82ba9e08a01421fde3410000e31c6b43020dc66f4105b8dcdd4492939425bd34c3b0ebe0695b75e0000a01192409e9dc920013e0e4b6c8bcda8ec0487572480053c68b249a3c1000142eacb386d53e5d78007180cc1d3b62b60400e4de392dbe2f36e3b0db02436a7574cc0a297,
  0xc004e3c1180000640d3c9752180360695471e00a0072da6f40038c71ae39b10266c34c5ceb4302056db04de0664629e29b5b95203082537c59c0006a0d61748c343021378b4d3c3b14edfe007230001c638d35354dfdbfc0c01a503304410cd1db9671e61f602013a6d2c56db098061d0c7d3b1d2461319180000640d169752ce1b50075471f80a1a90014d0b8333536278d1343020ae19a0920ce812a606c344001c6b8e344ed59a3b7410f880c8130d8ea11e484412d09ab814772d05f433e422cec3335b670a59acabf80a784449a200068a2e3b57f8bc10406c344000082b89bccd04e09213619dcba043440003586a41027849bae408d300981198ad41a70073bb11cb800071ae3aa6d650ae1419e94f75afc91622b896d95b5c556d4d9a2a368a9c68a015442e06a4150250526f5bd8529dcde94c81a2c053c0002704d218b8019034a5d5e0140ee268c5970000e329995b98ca5c004ee7826acd334d,
  0xe384f3ae66604435cac5da4600038d71c6880c2e99bc5548c3436e259c503340c61a9083330f20600038d5d487c173732c751c08d3b2ce001c681876acd08c0a07f61457501a2d326803918000e30098180333b2a98140c05ec0c0005364600c813aa71e030118000e35c74de6682817521f04a184df118000e31c6b8ea8ae7698c9635e56c13833230225749a24c6ed4b3889000d0c084dea787629dd0902298c0006c0d754d5101a344001c616703204ea9c840c0050bd967000e35c74de668a71fd8a0034ba90fba904a184df967000e3a9a089686040b386a0d73dd9a3fe5da04656089000e31c75316662795c33412418c2fd4b0d8e8d8287910285200cde2f6c0c76167000e39da8890d68227bbae5da04c08cac112001c6b8e6662790433480c1b1d43e203204e92209479211fe3b9684d5c0a3417d0cf908b3b0b4d6d9c20c6b2afc409e1112af64a889000e35c71a25d2460b3bb537afeea9b34,
  0xd8a89220f54c6001c69141d48e54b800668afc4988675c2785008f022add99c9795827035d395463e1dc4b0518001c63b54c6afd9a4de10c278ca263000e35c7019026eba4246c028fa0e22ef88eea57846882b1bdcfa3c20e45474a8c64e5093180071c1b03206b5e149199bb94241982d1be41809440abd3880000c5344c6ed4e22bf2aacd14b818000e3009819908eb80a3e83885ee238605e07100038d71c1b03206ba48bc199bfc7728490985a7e46c9061c4102071642bd04a0b9d11e13880019a11857e001c638d71cd0c082632aaa5e6f2b86691704909c0c61a82fabc8ecafe5b06c2f60566646a8eb2cc7fa3c4d6454a128c4c6001c6b8ea48aec0ac8b95b1a8df5394783e08a25157e001d709e140045999639581ac172f152e001c6918686dc55c33412418c2f86a4c6ccc365245446f15d9dc03405635025974cd9bd34c0f2d3aa13a51d63d522263000e31c72145da1e2562bc028058bda63,
  0x750e416c1cb1020b4e3309000e31c6c4bac81201a25002137a513a84c60e8e4879930ba9fe042ab256808a63000cd1518a0029262acbfc4c6001fa37a6980468b559670daa7aa50000d8ea29a9000e31c6b8e112d8db239d92d4c62a9af2b6d981383303098cd12e96466a434860686dc4084de2aacf54e33410e28184a50030001c638d71c1b83186795eccce0adc4200443c87605a6f63ebfc768220778f48f8b152430b1d8cf400553792c8c0038c0d21829fa0e58a07e580149c858cb6cec05c01ea4bfc612001c6b8e808275ce9553b0bad7482c0d218043aa337a0504c4ec6674e906b73a8e9400047d9c89419391f284c8cde80076ac25fd9bd352174d4800718e362e553668ff034860026afe424788082380a05d3b05e1cf96f0c28403a41e33aac63449f9623a58480042abbe4f3ce11a7615f80071ae3a9a263020a30370630be19e57b3337c0444f4ac992aee352976429447f8ec64137976b0e,
  0x750168bfb2d5b71bc3e07b8e11c56d800aaecd1e6cec99b2fa7d88f7f62799abfc5ab40565800718e35c70e56311e5318130320423d4847f8fec1c220ac4565d40455df078ce2d08de1d165ca820c3f8f7263000e35d69a9669561d60a07f92851051b75005151a630006caa981903455cd9000718e3aad1b2126219d709e026046b0998636ffcab94b79b3344e5033640017833477204ea79b2000e31c70188b614027a9b2f2ccdb40550bf152108e41ca3f0299be0706c8240344a0040b9d1b0b6050089c13001140d15d1f8000de564ac6ea04f09f364ed80851b5ac050d900071cbc177bb97f88904909045072c2d82d3646c80038e4c62784f8fc0900d128010668b45408925acbb40a08d9734344e503a043f00038c99aea008c722b4a040038c71a39088aa2ac65e984b71020cd2862d1074248dd8595ac0563aceca66de9b50e36d93fc46d0f9992d87e2811f8001db2f0668ff1dc81339921292014,
  0x718279d709310c53ccc01302226e7d9c79693ddfc9d700011e923337502784fa08364001c601c03adb444d342b6db02a055ac60cdb54596661484f1c05e08219a025772ea009810a491800a2bd87c6204089210a64044800718e35c704804e0d0d78540aa5414995b66617d283710206c93183a5d33796e1c96e61e67c1d76d8109b515aa66044a800013e279049c703557aab263000ee5fe1cc38e001c6b8e66827ab22e911e6caaf558028eacd900071aff0a7b97440a8db98149f14cdb636a364001c605508c07ca89496d4db1b736f2a1568d906376a17c0832caae21a0d1cd2a0001c638d71c52574b386d55881c1506f4d3009811ac201da1b719f25400055a36404e763ae028f9aad9b200155d9a3cd10c71cd9000718e35c73648aa3f01304608e07cd7b680a815427c548425e4898e41ca17cd9034292545b50e34c6db2ad2cb0260423d484a9eeb81c014772565f30455ccb6d77c1e136b407e000,
  0x8048b225b636cb1562a0fc3ae098230476d06c8d54ec75004cd742c030001c69506d0b643806f666adc3583c112dc9b8bb63646c6423c2ac275c00357704d61c19a8364001c638d71cce99c1502b70602aa130e01bd5b950000e30125336aee0808b58706568d40362a000031bb50d417ea2b436e2041f9344a5e2266133a04c09dbd34c6706cde1b7b69b420199a59b63f00038d35cda0448007186a5ce8fc2a022431bb50d417da18102f26c8eb818526cceb18550a40cc4f09f54552cde5243805dd5d8e41cad1408ca7992ee5fe1c774a0600038c71ae381304608e07cbb1af6d0dc4080550a5568a59553765ddb50386f4045b61bf992f367fcb43ae001c6b8e364ba41304608e07e6f1af296156ac553364001c6b8e1126c81304635e156a9819034a90448000315902a1b2000e35c708935e1502a9b24a158d999d713e824e3889000e382301fab475d783b938eff04b09f7688a4e5b82708e1928000,
  0x5d6594152db000e35082dc0e90781cab16da00269ceca5a01cb4b62000e31c7459666c6c0a0112f14d04f3e866a1b1a09658cc0964d1c1564168492b593c8304099910b055b010a21035993a6b3163a47a87b610d84004622827e93a0d86c0001c701a544b2c1905a382d040038c71ae3974b3d03206a6f49a6821b4303352f0265d08614205e00038d1f818508220914d040038c71ae38b2c667f80a8e0aeb3441783497b67a002761629a604c0382eabd2528a3092da1a1e6af1636001c6d145d4c24003ce05a58c0a0115b74d20b9d70d6b590a819773278b2874054094eeab00ecb6c0038c71ca6ce09d70bc1a43417b5ac064eb80071ae3974a500a298d6e2a4596596a982a5b60000c81a2eab2c0038c0c119cb78615480004688f0f6add061900ec98c0038c71ae39d6963382a6dab1d7352178364782f004030cde5b89400038d1f8198309ba3780a8eb80071c600df01a0845947e00071a061f93ad,
  0x9bc12e5106466ae445409d6342a00038d71cff2a99c363412c543350c888046c7977638d54220000264403a139d1dc878a84bc2a0003e613e2796d81a0331ed9a2d6682a05408005b641d3827282a364650da772ff0e39ca0960b4f8adb000e38b9ad15ac16849059382b6de704b378b6c0038d564aec1c840aaa6ec192db00041c8447420e002acd339d8ce1b537a69804db653299ad0db8cf979a27a64ad6668eea7fcb71382365b502562001c645b039258a995b6ccb6cec3331445898d82d3b00000a011130eb9f35346c2cd032010032a54b2c6679c094f0ab21242880038d71cba59e81a0332699a0a21307904c00071ae38358516c405008b615d298db69657f80a812d533b0a91e721066b2783a41e56276000019596a8cb9d386da001c638d71cfc9d73e6a68bbd0433442a0b5b18197732783a2e673aeb0b2acc0cc70c1517b5e0181b080071ab6db086b0a2d880a01166b0129a08e13adb5522cb,
  0xba01c0d509612ae8540007193b00a0a84113dc438a00bab14cd0605962a00038c71b0104709c150e7c30338676cf99fa10548174bd81a033269750a00fe64c5400071abad0482a140595752cb0ba2a00038c71ae39b24551500740f9af6d054c2a05509f0862a1791c844c7287418e329bd34c0260468b2b199356666ad09fb3c5ff89c5ab2da81bce0974103a00071d3b1d71520280e1f30ca096cd4a5864aa25ce3905a7ee14d2601648e3c8e392363e3280010703271e0a94b000e34ddba85ac41d382721b23286d1f11940004f89b5a031c0038d71cba43a37a69804c08d0bab2ce1b5532686dc67c8740013b0a90140715883a0c70ec1e5101ce3c80680c87b08455ca584bab01d00038d936b404408d5d688425ba866a31c0038d83cb404e88d0e88856aaeb44a1900d04b0a722152906214114f71fb18e1d00038c71ae38ec1af6d01502a84f8431519997953639158811028a0574a200340663daa2,
  0xa67566763386d4ff009b6ca6537a7c371404dcc4a0000220506515207158a0f49b10e22104894000e31c70a20a8155998942b6a6c4c0527040454b0fc30005a33165382095c23877102744f3fe11c238001cb412ee44e80081b34d5101a130000510110283f0c00ca130059c8899742274471c9412809babfb6e6dc447000038da04a37a69804c08d16abcce1b536ca64d0db8cf913c27ddd4a4410e9e7f8940013b1ab8141282784fb904108250335b0b4d6565bfc7727284a00071ae39748ca722264403a113a238c71c9412bac4a0383c8a5829c991c8c198392c1280005401a0331ee6f4a29eeea065000718ff1048a010e66854000718e35c749635f4c4a995b150cce2c9181953b1748141445e1e702d4a0288000130232b18d918000e3a9a09e410c103606468334cb2c66022050511c11f84aceb8662428b8650000d62a29a20875c04c089188c33dcb80a8000e35c72e915004c089638c2d8a6982e,
  0x378f38ee092322204cc88582ad807010a64cc9c8b0c16102380038d71c1d1b1b65a8b156013f275b12e2a08e12828909cec0e0d5dc1014364d61c183607ad68d0b5c750dc9b8d2e034064b7338674cf19f3406852c4950f44768f85c8ac6be8d1aea290bac643a87a33a1d00037a698044098ca145564039536c5250b6d0a060168d60a200134e843386d53ea76b711940019d029671250b6969a66168a99ac0602880038c71aeb42ab6b6d1061b5029128de9a60116f6d36831a62a6570b13aa056b2cd28640b4fa56e34368d275a534b45e8b492094000e32764190280c01595da5e069d447b3582500038c71a541b42d90de1c15bb330781acd73726e25601b1b1364f0a7656111c001c6b8e458e743a08e03a07cd79536d01502a8941454ceaccec79ace1b537a026db2994c96e33fe5a4f740814c3a0006ae0440a3e675c81904b5b6b22740d2cb3001682920818e288003b97f87284e80071ae3974894,
  0x71c0100e81f35e54c2a8522ee046acbcd9930da52c4d38e0100038c526ccc4f80413c154291770235784c4a47740721b4099f713402000718e35c753192c54d499af158288020118a12b1e1aed008001c638d71c1cdda8049d92bd50979352d0c0801437423a4b3e60540baa59dfa6a1d80200068b4f24eb49158001c638d9bcc0e9e0a29d92be480143741b1cfc9a2f602451000718e3475370a7e044ad9ae8a12b264bc34a2cd4760a2000e31c6b8e6c813e98c962a66be2ab6603eccd4988e5d3379080790ec87cf206704a6f84700071ae3a9a09e11c044b10989a72b26482e0d801d9aaeda291aa48ce75e28f25806714e2a52388e000e3657cec028f984749114406a00c9a0fe6e90cbceaa82219aab282ad8049109128238003fc2cb0564d0252812da310a2000e344701a9346e9e755466a770b08927906443b081316250848fd20a9d447000604bf8a1894000e31c74662ca77cbdc9a0540943b06c,
  0xc53c023ac6c6d94d4c557e4eb625b6603115027074026044d948002200244cec6f4d3009b7b69a6943606434d20e4102700f251b40130001384c011365200270008953b1bd34c194deda6d59034694471622a61ac360642060b81597f3cc3fc4c0000c6ed4d4b436e2041f9344a7b4bc364a3913214d1cd3988138471031fe798270003d079ca088e0015100c018000e302f8630d4ed4bcb436e2d129e86d34609c1a1ad6d01d00038c71c061b286376a1a82fc55686dc4bcb44a7a1b6979a39d9129bd34c6f6d35beb4f5c0dfda93806a93d80c00071cd94d94559d9129bd34c354deda6ba06fad3d701ab6fed49c03549ec0600038c71a0603a06376a1a82fb436e2040bc80473ad8db29a96e8d1297c557e4eb5bb2dc9d912dbc37a698d99bcb7b194d36ac9622a60b8169e634a40cf39e82820100038d71d008d488e008ba66f2dc68a2b24b0e41ca1542930b94f240753fc02291eaf113008001c638d,
  0x704d61c19a7194001bd34c6f6d34d2099000e384c4899d8de9a637b6fad35a7ae034adfda93806a8e802e1a60313d84c00071ae39abb826b0d69c1b855c869dae387712d744c1b209923ce08120ba6104c00071c2602648f382049f5898000e35c7074a800607285c6302984c52f688f39a1aed58ef2c4c000750dc8313db6e2fac0d3a9862f2c4c89a3382600038a6be8c1b30743d44e697a2d23e1d0001e54f847c3a00009c2603a0a23640f5db52f6e2dc8270009133b1bd34c6f6d34d286b736e800c48534d1529bc8304e1d0038196d0a3c3a0007181384c0a23640d42603d2b14bdb8b7213000031bb5a5ed0da20a2001226760986cade9a64556f6d35b31a50301ac4c00071c04e44cec6f4d31bdb4d69e6fdbeae06a41add037f700d500c1a69ec1380038d71d08872b317ca1c18c36a426449b5818000d5dc135870604cd406376b4bda1b44026001c753709810647b63382125bd06b6f669409800,
  0xe31c6b2c558180252a02a4001c6b8e5c81f44814b2a41a82a06b364a3a1895079c76e978240c2cc0a8000718e38e095035018c2fd2f588d121d3432a400023357704551ac3830610c4ee39b072684a800071d0d51206b296001c737b6fab81bf143000e31c6b8e3321f914ae40d4f5cd929f09a4840038c1f8d944c3305590348c438686dc674918000e35c737a698deda69a60aa1b1471a579d47a6dcc906cb808c000a0ade9a65201f8001c62ac0633195a0190fc6644c00071afc99884e194b3cb90980e12267637a698deda69a57401682e1a61f920c13c5403401db42d45821dc380006aee08383836b123dc2b5a364e1dae0e41fa1742e3eb034066161a16e4dc5d49a5358100179550e0001c6b8e1f81d1148767ca84db536b1fa001aeb890e81d00038d71c3958c3db14c3f00038d0c419e979848580647200071ae39bd34c024deda6c833086982ebc14261c037b335a15183687000026676357,
  0x78069e5bb443e66db9371056001c6b8e6aee09ac35a706e15ae387056b91c4802082131761db7ae1ac4883c5a62583e8163240080038e84ebb41e000718e39abb82a80008d935a70a18c2f86a6b8e1e97818056d11b3454714bb1a19ea2d4501b41e904c0080038c0e00ac2684106a0f4d08646e4dc4ac94c0360481e118554aad962ac11418220ba6056001c6b8e0def58c3213312cb83e0540a68a4d607e7c6fc41e00071c044d90700c61a800d2f452061a242c0560f1c4b5d6ccd7dc534303254cf53be90750ca027d056001c638e09a1042603507b501b29a18aa191b90706e25640d81202c46041a293c0f5c249ac230001c638d336b50302910c2e994908a094acc8c000718e383887231a461abb826b0e0c1b169452b90353d70a81ae981b242306ceb1e02a01343e0490eabc41b0007182404a94b2a06c83185fa5eb11a243a6865a4000410980d4e9150000484a801a0325481b1a885818e97836,
  0x4001c638d7073adbdd2134a5443605a05e5d0ae01a114001c688e7073adbdb7da42df8b201003320cd305577c1b034ac10c74c169bb93ba1d427000718e34208350980f42684e086e18453839d6dee909a52b81b02d01a2e80f40038c71ae39c2ceb6f7484d295c0d6e6c3601a452b856ead4122f2c419d5114001c638d8aa22aa284e7073adbdd212c45700d81a2306d5eb8540d66d0d62c16e412037bca6e27755a1923362443e42709c0002f8602ea6982d04834a4600038c71b15426d45342cc5d68636e4139b895985a06dbd1832dadee1d88a000e35c708a056239c1ceba42dedbe9432c8df8080197dcad048ad30d2f5cd32ec8980ac0038c35018c2f86a343089a24546865aa168556d0de9a64286f6d34d308e00010dc303e062229c1b85114001c638d71d3adbdb7d287484dfb7f2a21ac3638005c6f80c3812b8d9a2a08e0340996a3685b4f284500071ae382084c5d876deb8540d6b043aad3,
  0x6fed4872d076cc0d40038c71a10dc343370b3adbdd2134a690a8ba09860b80c52a2b9151b432b034f296a03d000e31c6b830b416dc5ceb3086a5bdb7da434b5bf03698c694d204675410cd34320bc159962c1108214379dd7381d613836000e31c70720e26341eb57704d61ad38370a69dae38706e0cc1d0465586842cb726e2238a61d2050240f1229a5c1342e81635857c248370006c82708a02c066160e4342165b937106e1284715f89e1241b800718e395c2ac1260dd12222116269578370010e42008e000e31c70710e4b90c687d1211103a0121ca65e1a4c36390c4930f04942280038c71cfaccca290fc1380038c71a3f15609881aa6819836056e19c2ceb6f6df5bf1a674147cd2a8e79d36e8f03d000e35c185a0b6e2e759846f6df696b7e9b66941b0007185915a0190fc66415800718e35c70366620081583d09c10dc303e062229c2ceb6f7484d29510d61b017a234525704881a5a8ed0419d5,
  0x6e2fb95c1e0116e3e5e802000e31c683307411a979720b2dc9b894c04e1303137b0c2135bd3d78326100d02f092cc1eb2ab5662141780071c8a61135d6be8c51812509a001c603d34a124f02ac712d74419dd3b2245e5be384e395ec3666bee28951e54fc8c49c84c000104201b206c3f5f585c0dc0640d15505ef3823848342dc9b883d57078045b8f97a1000038e0def58c31894481f01e80071c6b017aed5c82583e99205e001c6b8e1c8188d0ae4688f383a343844b1c2e3cb5da0d80038c71a0d8c084d06a0f41f04370c0c4d21a570ae802e4eba4269a1104504f150ae368656069e52d406a000d429807a101a6cc46980424203d0000f42603d0010e9bdb436e2dea6384d000e35c71a579c11dd504934269a6dc3b03204109beb8521300038d736e802e1a1844d122a3432d90e9b41a68500f40038d71c0d42084c07aa601d1a10b218619b72876ea824b7142669a15cbd794de9a63cb3badf5a7be3,
  0x9be0dc0038c71ae394817203eccc2a06a0d66be98d344c656d5ba08124271d70871400d80919a06e0541b00071ae38203640a31559982f03a6bdb404f8a8b40c10e52262484e24c092f040d00733a0bc0031d5aa3c824800718e35c72902e407d998500d41acd7d31a6898cadab71242701b03702c0559abce3b20d015165080001c638d71c0bcb90510b6cccc201d0346bc279795a01784e2d505e001c638d71c0bd4801f6661403506b35f4c69a2632b6adc4909c06c0dc0b01566af38ec8340545941780033aae8090340545981b80081ad8a059633ba7655d0330200b61e2a310e2801acb093eee07c0360003947191021f24d1a8a616e9801a800718e35c705a0a2ccc0e81f35eda0aa04f0ab084239795a031c2f88d12427260ad575c21e8199405e001c6b8e352d8db2bad8aa1c000bec0045c81bb314560d5abb826b0d69c1b8534ed71c384005e6a01b0fd0b8facd2812032f3823849090cba97b72,
  0xefe0ba06c8a68203382f000e31c6b8e05e0d82604038608c2e85c30937c0481900ef344d8959bceb9abb82338645b887f9ce805d337309add55d2b73ac0d013d3170cd64ad36c708d71b735e6df5707186f2484892424617a08c0038e4b0969250b10de00188b171e21380038d71c07c0e84608f494ab1556626fcd780175cdb1b736f396e19acb846b8d7aae0e522644533924244991242461641340038d71cccc0f81d08c11cd7b6c6dcdbc11cec79b2f803bf930808c0035770408c4909b11afe4e6bf814008c0038c71ae3811b56022a40cc2d010e2082b05238c734e5ad50f81fdc335902c809c235c0b2d78dfd5c07f5755c823000e35c704009a1ac2a03735f4c40ed34080001c638d71cccc0f81d2a86bc238466d8155b72d56de05426c1c330e5c4db3509a0003888738d044e687c09a001c609c1106602600071ae3a763cd816ffc038107f9325cba0406eccc0e9af7f2f067ba210c41000005d,
  0xd21a8e08328ccaf019896000e31c697b66c8765802a236458412bc4688cc958ad4a6260002d66692c01996625646c8b23512c0008810f1c68cc4380071ae3a284ec2c734c1702d066a7c423b50be1a83186701a6fa6f2bb992af23b0875be2447c0e9478f712391e16e9052a8a401a00186b101d4244000690d9281ef53992621c002ef5e01b042000718e342a45b0aada027a9b2e90862a17903443c72911a1817c0846f42e9003807b102054cd08a10414c4241512421c7710210620c0038d2fab61cd88a000cb966038750a544380071ceee602280cc6f81c1c855c0fc420004da9b8830dd1fc9a5449ef1922b8672821060027637a6993d438000718e35c709c110ff20e00903201cba2a40aa180d7d3141acb24d2b89140cc1b000718e35c702f080da42a8600d80d8d7d31410cedda86367c0419fcde41a209078697f0204c9bc653e5ec170152c60bc00209822ed648810080001c6888142ff20e009,
  0x14c19c334e75ad2c659029000b7978bce188001c6bb5668a521e21576c1d9581e31242980038c71a03414bb54c63110b9741031d80a9951142085336682a25864ba865af395e825054d8178033052001c6b3542af383b2942bd160128d81c47e46480021e38e5e0a646a2dc64a1566b2c5ddbce0cc248af025054b8c5300071ae39d406b52891de706657a704170c9000e303006c10e855b30797761d8ca8921050545726c4e236062000284349358ae0003806b26a12c000084de12c054180980c81ac6205f10ed9a5b0292cd49019abb052000350250520a8e02df79caee950ae1021e4c8a0d12420a2ec5f82a37631029000e30cd0ae1042b80038c72e85d9a1731020cccd1661040a8129bc79c2b9b312f1f2440878e310f2f0528a625ca19400c41880025b4156c02b80038d5accd43506379d490dd9660542600038c0c01b19a97b5acf38168300d21a8319b9060001c6b8e3265d04086c0c021c4c096,
  0x5da3900038d0a8154648a60801ee4888d838d922d84f78c040414556d0cc1dac214510542d85a210a7c418ce084eda318a60003242045b6d029853000718271fe00903201cc00522f2b442f8c9000e31c684009e5e5b205f8aa0da2a42110638d4d8ce14c06864954074ed8082d65a2054494eca3740d4fbaaa4810a881c014c00177af00963380038c1920423787002acd5e702d096560af2f006610a3a4639569ccfe906192001c6b8e668b59688151241c28dcce53e6f8210c9000e35c72d766e0bc0c810097195779c18e6ed94f95408443cdfcf3125220530790ed1606d8c81c27b8530009e820a0ac632102980001f98255041800718ea02d02f3040680a836668bc00832d79c7343c99a57a20822ae606c0001b01f08c5501b00071c7041b1662a80b81b0007180e819d24378574228360005fe8101005e001c638d71c0d94801f05ed922a88335f4c4ad82901206403c019345d26f0810d8a92298c4,
  0x4a84c4472a83a419834020bc1da898000e340481900f0055049a10209c8c05f0c72bc6212a0008556bc8a230001c6bfc01a10028c592300404c015236a80b2827130001c682e05458d50015236001c6b8e7e4ed599a0922cd8e2d9be42a1843cac8528199e71c18ca460000258785788b0000f724446c1c8020415b882776ed5092150b4418000600d82847207b922235e3010776ed50a8e4000270508887f88380481900e1dd5c49a06678c50800718e38832154101e428c5922c390081760c26f812c3c55c3900038d71c3a59a0332cd198211c137c1a43097d1c83900038c01206403c785ad39cbbc9a9652c4308661884580006a0c6ed4080e91c802403c0195f268408c420c000180f91c864c40cb01faaf0150272ca3900038c71ae3819bc138659a3306c25670623a550d29585d2c64a62087e8001c64411b2371d83e4000e41c8000aa1550663a40038c71ae381853f2b60540f5292c66bc1680d,
  0x3e60880038c0dc162aa81532660040b4c55ad384112a6c915610c15268518fa9f32021b800352408d4c950005aeb59048158dc3f80005304433a913386d44a869b436e213ea936e1fcdbc259cd1a6001c61662f26047f034096736438796deab5b70826c915610c15268518fa9f34e234c6980071a004ddaa2ac00547f33505a73e100815e84e4991eb1fc001c615b5360ce88ab81245080038e76c4a823d5f39adbdb73648dd1562a11373091d260ed1da001c71c137c0fcaf3ce0707354db6f09edb8950006771a47200071ae3a989afa7c07413c5c7f86102d85d14ca6c148980da0a4002bc9bccd23b0678c82980001013019e320e51e69592a8c09c82f8578ba46094db20821211ae2ac1c436d999213428c40943a6d82c2600038d71c459779be79c1854a098000cdd784680cf19014800718e35c702914d4c4d781d2b6418720987501ac2d1c1064a88dd81a79d199fe033108ed4080e95760340a80d,
  0x1c8bb111b6803edf0aa0473b871dbf2d56c92062a9138a808c0038d71c08c4f09f01a5c8e1829094391b63681a60240c807802fde6f0817f0029b204f03e11c234552aa55e3d33490e7361083859c2483c2ca95117c310da1bab79362719ca4c0709ee01a0002805c06e1280038c71c3f9fc1426c813e2a9798420282f1c19cabc42202d2ac0280038c71aa80c0034090128ad3f45e2cd41c00a0853940755066921d670920f11762f8da1ba404f62711900280038c71cea02d1c140339427ade5360e0b095a0643f80038d7f8612773c10ae16c7681092234c0f84708ccd0e6abb8401e5b7b6e6c915610a744d44046980071ae38e09be07e089d4202a48d923704f8aaa6e2a0381c6e60de3de068936aa92702a910c00b21622452e09277634c0038c1fc509a1b71670da9ce838aa434c198225260880038c71ae3837022382112922a28ecf792692624a95471a5c0f2dbd56b6e104d922ac2182a4d0a3139,
  0x48a911ee0e8000e35c70011c08310b05f76a21443cbb6103d475a3948af707000071ae39088821c02055e8152f80419a06787e3d475a4448af70708004168302f8e0000e3848092572ae1dd881020845da85a41834c0038d71c6f8ee090124ae1dd8104225f4330c8000e38a98090d41ad0aaed4101d83c82d760d9028ab52c42422a8783b4094b2819024b2cb9b345aca90304d4a4c3e434b660943a07a4b10120012a3264ae2f8a4327094001c6b8e5361280480793422c362a02e80c82d1c1012001c72145da1d8169df382241124d40cc22c0038c71ae3a331663820941504a37c850330610d85f4de2a0686041e73453b8240491df322204cc88594ed922a88b73038d8404a000e39b34156c0380853267bac9c553081160003b3bb3b424825000718e35c709313ceb84337a69801ccc09b0466be9881d2b6ccced86a0d6095a74475da890b2a9f6a0f382405d6a2765480356aa22e93823000e382a055,
  0x6680400ca9477732849035000e341a8760f2d05dd8923b93294a1bb0200d19a2b60840d40038d0e60d5b4811353165ddbb91240bcee4ca528042aacfb02a0d40038c03406403bf766856a39035000e35e704b3760980038c71ae3a989af03acecadd34012add760920d41ad121db41085576b640a3155483b11040d64db666f4d32a134e012001c70090680cc132145dacfde733e0600680cabc5701e004800718e35c749e0f056c49224157168dda940203a66dabc06005418000718e3435051668bc0080605285bc308ab000e35c706b0c81b1501bca480686402553e34c1305b3820783cc9e0f0af5780150cf3b21e91e1ce4891c026000e390888203caf40ac8c020cd033c3f1ea3ac7401e000e31c70810f225cc29cf318bc0e281f03c19ce0c3d23c39c9123803c001c683804ca405587993c1e15eaf00cf0382fbb587a21d4b8ea16e3a12a8f804c000708661c02055ec3f1ea3a05591e47e2ac0038d
]

private def stream4_1 : List Nat := [
  0x121329114ee0a6068dd4e5190001c709f12a8a44180071ae3a98d3e35e07413b3ba680d576a1479ccfd9f0515d91644f0705280419a2b81255281a80071c1862d2240322495c070000e35c73a80b81694db330da27a921bc5440686418404a08d0881e1200d40038e7761d9dc8925e088833823000e38118091c8db02a0556d00d4383cd13631c4ab9170413d14b846dce19b79ca012001c72ed79c2ac31a08106d9027a9b5d915425c218a8a89cc0e30341c1dc879776338492240a72a27e2d82140400acb776c1c00038e9fd3c8482240a72a04bad802a1c2760106e2dea7f870000e34131bb088120aa01f53613e88b6e120dbce50ab000e35c73a806a26c4ab91452ccc2d01f5200d4000ab04c0d4e636f6dcd922ac547313f41a8007181cc0f9542a21181a0471d27300801976aee5780ab000e354d84f6dcdbce63ce9526edc10443946e5c438470e1cc0038c71a098e636f6dc13cbc85f06a07caa046,
  0x71cce000b6a458eb19880d0125c94d0351c8db1b401f0441402bb6e308dbc0d01900eeb811cec13e2544db57704728c8b590f8d6dae20044cd79d309aab8135cc2ba624110921bf244919240bd00e001c61cc414120ab02d3942084807e31808c0038d04420de68c70b61482b184034048c0022000e31c6b8e5da12023bce6661181189e3820b4ab01a308ece771be1da8901f8106e2240494a46e6898c8bbb02a2067f19a10a089bbb766c915610c547ba38e79022000e31c685b3080695105e0ac5e423000718e35b43331562782a856534a6cbc8e00bc08c0038e7501702d08303e24c4f3ae44601e7701f000e31c701f4522084819644601e7701f000e31c68e00e607c230472aa544e60100320d0bebb304607c000735361b43980071ae3869ae43822402304799473243a946de8880836e0a4aed9a36459d1543c42195117c6e8da2029b0f61301c0000640763981201302d7665580d0d3000e35c7226,
  0x5da851e70790ec0c14d53e04e1c14a010668ae04954a7460c000030798829d1a0812417e57c9e0240c00038e0ae704b185b06054d5a88b124094ed030000e34240330601c00d012375268180000640b4aa0e906606418057000e35c73a80b41b4b61c10200ca8a0e9378a801702d034cd95eab92cc0544903a98a7700f07887a4788a12247007800076034680e3abd124056529820a0001c62a22fe0d0082933aa17c412d740c1e027a2809a001c638d0f21d8ba01a34071c491dc94a5bd4dd0c11c0402380071ae39e702d95209a9214e382e094d8100b4e102797470e055c418b3be1d81a80071ae38b929a0b4704168d3398a6c3b05209e80d13090044001c72ed79c0b4a71c10200342a82203e12d4dd11120248e549e01a001c69bb54018d042d609e0554dd330440000d2a275412c0929b3001480f80071a5c94d0460900340038e41402576d140f41215d009000528e6023058121bd012a2a0240038d,
  0x448df812b7c53ede80d19d012001c638d71c1514d1840340640f3682940244f895136f35d89e2330d5dac8866b66451335c40c1f042b5e400aeaae062756e60dfb121e048924009000e381381c2ad4d176a0a05b4515d1e212e0780038c71cbb04f89e03c035d401f2940882a8353981e43b0470b470417050544134bf83256c04149d5e0be0499a3f72b51c806800718e35c745b039164ad8560a4170df0252cc07c13aa23781c28a0810f2040c28820d65c8233e9382815ab8856b31a1ae3127bcd787912249b57123b9a03e001c6b8e0d61b1d429476af890488532024a02b0e4b69648f0ba1d01ac0038e83eaf55cb3202a24a764a56981e1a743f6a4395aad130e00000d2a23000a2068120b80000fd242ca07c0038d71c03576c5903815de70520aca68df01f284094af01001a0000694a01a001c638e8b7164722080a4ce42f92a37c5dda734c0ae001c638d71d4c4b41af2b6a6c0f03003c001c6b8e,
  0x2eee769f5290661840c83000e3102dcaf962b08871140ed22a581e31542492900b000e38b09be024186628c40760024d4e502458c1a80071cff0111532cd19a69825054704df05b0c30e96c010236054302bc06ae61df90e2203b11b0220003f658035000e381a033044f381a82537c1861d524020e7e6dabc02a0880038d71c5954f95e06616c081c12aa0b41a8000f34510a81076a0a40038e10817ddab350c604074d14578ae00ac7612458c170c40b7314df21b7bc20a6e2c00ec0880038d052a680f80071ae382b45b0a401c2b92a0b86f94d34e04a50813b4c020a8a7615e02a0ed9a81e000e35c70650da034b416c0b4040e0cde1d34501703205aa880d29f572ff15e8928ec056574c5122b8def0f852f24d2880d000e35c704f0a46f82e40904aff0b349e572101048349b25c951046378042343de77a9348f9151d02f87925c4982f00680071ae3806cc39b4f5c04d3135f4d1052140f41e43a9db,
  0x8013d4d9790be03c178107a403c0050c9bc0d807800718e35c700da66029fe3c101ea4c111723093b82d9be7a07044702e05a0403701f01a0002f84019c07db20108aa239db42103a088002d65ae0540f800718e340c81a02537a6cbf77f013cbcd0c03c0294d00a00017c2aad15ae2700f000718e35c73fc78203cbc81e2e4a68c24ee0680cc2d9be5407044701505a0415d80f00017c200ce6c80ce2a9668421080ead6a040540f0000213cc468140f2e3e0ac632100740038c32a20a0a8968c60500038d09e149e8409080539dda9a0200cd5380f000e31c6b8e02256d4d84f0a54442b2082546f84809269cd30bb9809d817c0aa9a66a0cc169e101a001c638d71c0722c95b01a078b401f052418110190340d40583281a7040905b1881842e1770c002c0038d8b80441daa08a4181cfb439ce02e59ca4958bc42dcc596286c870889614e45500b000e31c6824084075ab0120160500700f662ccd49bef,
  0x3c0e181100071ae38e1a07134028079af04e0280038e0427802183e37e02c0038c71ae38091c341403c13834090528a69bf02e0295c3300741082b5230160347dbc55e64e00500007075817386014e110300a000af0ec83a01e001c704b068eacdf8387c075805b866b2035c235c1f43edaf2f3ab8404888e63e0ca46180a000e31c6b8e458eb198809014fda6d4c30ba0dc4f89ba68255e684c33007298b57704218a505430870c0b3c6024ae83d87f0681210095a070758173866b2e11ae2066bc02eae00d22243c2700f20a9ec631312707b4048005e8fcc9c28565430878a6701e00139a701963686d9f501a0009c9455e602c0038d71cccc4f09f0166bdb414a01aea00780aab33a2af00a000e35c73fc78203cb929a3093b82d52437c70417022021498bf1cd0f21400780071ae382dd149226f9012bd6c813e37455536d580ac547c03959bc7b7bc934938e81222c4590ea12491ddd8a34b80880038c,
  0xb687972a2774cd64df04d06c6bd5c0390b81340038d0b013d02b5c540269af55c1ccc758992409a001c6b8e060cc42683635e5a15c3d33c13942e96c5bc87a393ce074168df1e31348843039f3700ca6a90c826434802fe3f44ec1800071c18dd30645846f81c85c9145516b9d905a180191b80ba0001982791c7642e0006b6805030630a0000239e0660d6427b5b4028183184d000e35c70550394897636808d045008887f8e983181a37cf419a2a0084758e883208e001c6b8e06070c1b1af5707801383a067394eccc8060000239e0660d64278300600000e36808c805d33d03acd6418047000d9027c4208c001ada2740ed702b09a6bcbbaae0e663ac4c92030000e366d4c37ae088c23fc7d61510320906cd6e201e0060d64083578746780588c53e0ec1100071c1141703f3b26fde203b0014c41b00033eff168b57412d642b1e0a620c00001a033004cfc910fed5dc120174c02c050630a881a98b84,
  0x3c0ae027ce52d0a38518610ba6f94d0390b81740021e1881685180004e03c4580006c070233680e6001fc04d00136a61bd79be0c000095136088180647f81360187b044001c6020042570a89e005c1900038d0e0cc42683651cf4cf046604e7657703a9aaae085c0c5fa5102680071c14de09be5dc134324112ccd90278278aaba28cb688a81340038c71ae39fe3315345c8243ab04e0d02da8e38289e7705694a13c22b532b8d484734e686dc40834c9a0d5c0a84d09a001c638d71ca7cc206406ca39741e004a0b8df1518743a40807000015608aee6c813c152e86d11083200003406600b9c9221fdab812060084102b83c123820c230871fdd322143c1a02f0663700c00038d71c0c19884d0d60d8b41af570f4cf005b9ca8783186474c8196106e37cd901cc550b8d98aa1e39140b65ead70650a806a6b12c2b89c1ff5f8ff41800021c3965886e000e342c1740b68791386309e8183580071ae394d172,
  0x906d9788453827582f4e39c20485900071a2c90f2210d015458a9a162001c6b8e7502c4e18550c6b5c5900071ae380784b662bc5053ab08a1ce0e9c13acbe4490387a04e97b0b1000e31c6b8e0ba2084844431a0640d07f0d62ac348583820da72b303a8ae21506d1d20c81982d534cd43041d57cc024506b000e35c717454016ce084408a0c8ea8ab000e35c704d0e6cc0ea2b809e0ccd7a9a56a1ad0c85f0c0b0a5f86b000185d406343ab850a86004b2291286b000e35c705d7f81c0358362d0a39981e00b71990f0270c2ea0ec9be8780e831ab81301740038c71c16029a215dc6f9d406b3c00c82295c0d6001c6858096f80d4b3166a04039ccb3220543f86b0d6001c6b8e0330040d07f0ba1ac1b16851ccc0f02b80b73950f0617506f81c85c38678c319184245ba1507783a9e17e1380ba001c6b8e0d61614d17254016c2403438289d0f3ab9ca13dd44083aac4c4412463a1ac0038d71c13439b30,
  0x3fe35d3726d290378ff0c200014c2c2250e0001c6b8e0e0a38b4036162a7e008190340a03f88b10470c5e2214301801400075018c8c21d0c02f0000258862c40038d71d0040c81a0fe22ce182814738815028000ea031828668764ee8390500001402705454d7882c08875814000718e35c70701042c5e098453f29510c0944abb831845054ea1b21c16d052a2ac21179150080e621e65635c4629cc743fc253a4f3a8b91d4e4cd52e90c82c4107739363c1c00004573c07d6b36499d124a751c9c62f00038d71c0680cbc60fefe0278b1430b751081e79c1794d1c101e0d2729d5162001c6b8e7508740f29a01e22c1a0483a0754e984587933ce0862024179668b1000e31c6b8e162cc5e0870308a7e52c094428957706308a0a8bd364750704eb3688ab0f1e742166b0567542503c1c00038c71a0680cc010fefe05884f17887910ce20bc1554929a0682c40038d71cea0591c30aa18d6b8bc000e3807834,
  0x5c2c4eb1b079c2c80038e15e759e72f13602c45900005a0b9788af000e38ea0820c87820081907c0b83f9be146e9851800718e382e8920d6208e8150658749e703e38217910a257501897786b000e31c6b8e0d6064c23c12b904652a255dc11415364860704eb3688aaf3a10c2682a1ac0038c71a1ac0318478257110aee08aea0319d69c607c3580071ae3a0081a0fe135b204f8ab0c00f29901e22db44541ca4487324d24ec742f21e7502c83580071c751740820a4780df03e0ba001c638d71c1ac4e0920501c01b28e2d02c42d9c1185198ae027066bb8ec9dd79c174410c30210323596c290ea17786e78019c31c9f6c886e324e48aa4d4578f3180d9943b241be40936828000cd05305f0c68606180000eccd0f05d7502497786e93e19c31c6414c3cd2aa531741740038d71d0040d0190fe22ce19531840b4410ab3aa18036032434860ec9dd0c50f06100043cea031ba30dc461b24556cd05457096,
  0x540758e8032184001c6828184780ea3309ca0c9500c30d61866aa1a768268300125940a00021843c1786180071a0701b0736d02ca8d09a02481c2aaa01807581c1d25600d06100008a0ca941d107030000518070f40ee852a3287113b060bc3dd83b162522c80038c71b36900b47050780ea3309ca0c83086b541355da09a02481d6186005000086c135fc4e03580006c0702a36840f4684d012a30fe9a2b43050001c638d71c088180280f62366f41c803110320101101ac3faa93c0cc017466874570af1be0660d17706d0d2161df43c51c18c4c022000e381b0217c014cdf07f000e35c739d3085f54faec0c6ea27b8735527801706b000e31c6b8e0500841015191c1ac519680b67041682e07c570df4010340643387f5ae7544121e750184d842e1160a0000700ba24851800718e35c706b2d028c490b2104740a832c3a4f381f1c10bc16910a255de18835800164ea02d21e164001c638e1641fde315c,
  0x4ec9e067806000e553d13319e7f40180004000c00806843151ea4881cc441940cb19e7f400800a594a01c8cd000e31c6b8e558ba0cc81b0343a45d0ab0d2158369c135e0b43733583a3357e12f1ae860b606096139e288f74982b45aa60174001c71380c2c81799be23c945878f61ae001023050c30e9818ec19a001c6b8e7f013cb428e174a80368af43a7042f0ba000e38190278a00a8f01c12a60482d3e8188bc60e82c5f8bcc9c0ba000e306301ca6235db409c0e0fe1b204f8ab0862a0e6220c293025f160fed9b19a7823b17731d4c44b05800071ae380d25f1742c02a85e386705258342447745800071a6a5fc3372e8c7512a210394c5b204b0b3221b44555e2cd612367259075cc2626502f85d0cb19a33d458ba000e30cc873034134558581ae0004788613d4a0e803818c001c638d12a26ccc8190340a1eb8c23c0751984e5064a8061c2a0d61858021a768268300125940a00038d06c14c2c3d0,
  0xa08183100a0160180038c75a088498a010c23c00820042541f848e06032e95a250c41854e01003265400800718e35c70280602c05d09c00cfeccd01000232de08e935e2c59b1660d209c199c13b27746f02d0c037c7d90c4dac089ec3793f2c0608aa1768e800800434860308625383780038c71ae3910aee44a18830a9c19a0ce068322cc054e08b11566bdfc17a6d0d922ac210032208626d825000981ee002001c6b8e034064030cb1d23782c06935e7045883205a764ee8e00730746fa1a43018433a9c00c001c619766a049d00e0000c00a413560435c6e9471b437e4fce473295c6f80071cfe1b24551bc7043405e43a3780003205c0b4579dd3b2ea1d00c3430049c841d60051c9ab021ae9dd3b1056cd27c683257283d86f0001cc441940d70003947340719e001c638ea58cb0a882c0bc754e082e196001c6b8e0106a455a9e66e2e910a2573618830a1d5383341940d382049f3c1d0064e89b1fd,
  0x44c1a82a33406c0cd5a844000af0ec839088001c62ac3a00e01d800718e35c70065da8281689310c890edb5069cd30c607e3c4f901403f034a7c03000410fac0d0190507884b87e3260b4000430880b4ab028000e31c6b8e136254f138600c24c433e43b66341f87c53e0281401a064a801d87a768269c138440a8442a006000e31c6d18070cc02b28e0761861d2009b0178b583b000e31c6b8e077015ed05e478b0c72b4ca26d39aab520760020786e076001f81d00700280038d044018053eb0c8f050329fa62e101703f704aa4edb9c0f8f1c08006000e31c6b8e034064c8b9c0f8d5dc1359708801ae20674cd783500bab870d13392134c484580f068110a69bf1e048924022000029f5a0940ced1c2382014001c6b8e034064c8b9c0f8d5dc1359708801ae20674cd783500bab8a80e1b92090ead891bf1e04892400a000018d03365a42684603b4021840300071c0680caec738645abb820f8d65c2201,
  0x1201fa222243b68740d0756a0d39a63900a808010aac002001c685451d4c412b309a81500038d0a81494d3300903f15007a0bc1500038e0eac71c90750004a0930f04921e80038e464c707a075000398881114c21580038c71ae381404331a068cc98453e1501fa1488a1d421800718e35c707c0fa78843386034064220937c876c0503254015947036660231da09a704049c221144c1e8302195861842200071823e6abda0bc3ec8688c12e5ac9fcd613735c7a27f17a2f84600071ae3932a3c22826c004931ca25c0008c12a001c63da1181a9cf8602db3600943a58623c0038d8a23d1eca4e17a2f8460000a8159982ce07026a8c056000e31c698d332190c229f0a80b81f83688a7503a8e930e0404300071ae380d01933e0a1c138408876cdfba610c080192a01181802a2194221d42200071ae38e1a2601e26846000718e39561d00760701b1bf54c1483a84e24044516b0c1e22180038e0760c82209a,
  0xdcd9a583279c81f40038d71c1c8b41af0b61b8e0b66050cd43e0f41e23dd2607d000c992b9051e0c883e00071d2c48a24848e3d83d00071ae382c04f0a65d1981be0b60703f9c16d139e6ec540e4001c638e08808010ab86605461184109f0e8308af9ce310e08720541d59bb660bd054b589683a7e4fe93a088001c6b8e2244391e075000e31c732b360a343b05e3bd49039000718e35c704437ce982a0c4660ae27284f874705474e7054a802f16b0e32c07892b4a61100010e926efc520ec46c1c40053103813db42d18430549e0963f23707141d4e262c3b054000091982b809e10a392f10d6e98140436cd0544b1fd20a9d17f416088001c73981cc25ddfa471722fc91a68086001c75318720903984f9ceda168c5484239888c1562e25878a6817091c9e0625151c86e0e254e9c43b024000e39052080cf038df05b382d65ae35eab937472806000e31c70015d930e6d3d700c1c83898d088bb4219e2,
  0x126001c74447822228a01011e14c3f9be66013e52a096a6d49a734c81d2102db57382d65ae35eab937472888000e34c217d0c6e6e7bb6409f155980ce0420721cb6829d0841d01d11e001c6c441100404617d5a4e6c27a0a110001c70530fe6f95c83f0847844600071ae3a4898a316221ab8150a65d0df05b118705b204f8aacc00e3688a83966e888000e34ba2020b20189534c69c230002d27f013c44000718e35c74010340644087b0a822298ab8558080199c356a1d95f2c20be1500038c71ae38433f809ecc162021038078e1ace0eca9953833110001c6b8e0a6160df17415616c1f1c110c001c638d71c2084419f6ae0483eba80494c4b433057016836a0f382cdc3b02808a0c8f1bc829a2501d28e83a4256f03e8467e49e8540001f827b64661154108540e40901200071c150df054000809008580fc001c638d71c019b24550881c83ed312d0081982b80b6546119c105c19e1d0287dab5cd842a,
  0x4dc3684d80071ae385009b5aecd16b05583a70c1983a148014d9ade0bd394e0805000e30558051f5084fcb6826c070139f23eea489a8050002220a8d626c7e45580071c10a392f10507066885e36c071b41c88421d8444154d83485200071c26c310c40373947d0fb3827e4fe93a1360026901b1110543b0d61a262cfcc1d036001c6b8e6626f84dad76690f02a842386bc424033050558e085e36c071b41c80ecb2a8e012140001c6b8e1300940e0c45e218c141c238209d5e2a0066178db89b000da21088882a348689394d91c83b2a71300013526b4d236c44000987369eba08414fae8a0190a8001c638d71c0c02a3bb7f822298968656cc00ad140210e8b61be7360950a9652b818c1003330816c4c015000e35c74445720a8129be8741840849133eae0c5ac241e0543385a66e611fc05e6c824e2a871134d9a0a94012c4f0fc0150003943a89a0001c5b341515c25a31071000e60388710000e8199b3,
  0x6c813e2a89b7500d21802104007a864cd532168091c107d1fcdf2ab566b7841027074da19a4210360d00038c71c0d0df0ab104866864cd0b4048e0ab35560c81a00071ae38559c30aab5d500a0036da2108ab000e34559a90aab5d500a0036da2108ab000e35c71717a2168091c1566114139ba6d00ea10b340362ac0038e8e4af19a0a054e2603b08243207a8632f0b41201a1c13aa1141a000718e35c701c04ea642a85f2e8a482d0323822800038c71ae384d88243a078500210405454c8af3821799bad704e121d5b683aa74e0ec5484333c7291202493566ce124f17d648e82084048f9f6136001c638d53428055c2f024aad59834140002533373a612055800718e35c70a43527040085e540282532d704e121d5b6854d076108768bb17c6e8da4e27f4848a00000a01faf1148001c6acd54004813848a242800038c71c01618021040078a8a9915e7042f337090eac13c1d6d1084444151ac344fea6d,
  0x16c25dd91f9560314819ff6045045b0006c6d92aa0399cf1560e8919a43e9b312f12eec8629ff198505808b6000e35c72cd7bc2451e117122001c638e156080a88af382104df0611882c0152b366e04a734e3156001c638e656a34d80760bd4916bb2f0be2c00038c71c106622bc668048580c4054a9d469b00ec17c2432f082001c606259a1790ea8d104269b308882a4e45800071ae39470ab37c1846202a9caacd500129cd38c5580071c094620a45e2184e0bce1562090e85e66eb35d5012156001c638d156559502af0bc2d67396b2644e0800b083a7f43193742a1d85b2fb2c44145580071d371ee24716c4511e91a24ca105b00071ae38581c3160001792f527c2d40038e7bef71238b716a4512d23d0ec499653151de2c00038d71c121d51c302418d6621583a1d84d8fa6cc4bcfe89720aeca468c51560022c08882a4146926f1360001a0530b0cde52acd6f4d300951da37034db034000e31c704d,
  0xf6001c73a80c22ade30085dacd5d186e5c41edb207a8aa3d1b324f094c985a076290c916126b2721800038c71ae3826b648aa06c20ba80b45b0e0ce70c00a01043007c546701be3a60b8090825bc83c3b2b0074cd26905f6cc3988924c8da3c42080071ae3a729af374108361c204e0ea2e060000e31c6b8e66eb5c13832386a482f842000e31c70420410c0a88af38217820b375ae6f8310c41600a82080071aa38210c49ca0a812b378b826d59893024588210007182ac3045c1365594921d15e0cc4116253204831ab35841083b042000e3821039148704b10b526ebdd7d905084001c742f0bc048e0ab314826c0002a04e0440429985c18c300bc7ea85441076136d98729101ccefe49a4217e1800038d71cb5d9b86304e70c55800718e35c70ab0b21b56b85a2d8cdce0ce708a0a0192de3aa2090787616c0f8df01b1f6d989787572ca349701b000e35c73636c939cd7c5512209e6929a1f63e9b312f,
  0xaab380400071c090e085a0b6bb5053ce6c813e2a8384480156f0170102090c85e66eb5e9204b0bea640280005407012b379ccacc09017000da0e54210ec2d0040000c40216b2d702e1790ec301040140280012024a64844070001c70285daea03f0246c813cee45507c0fc1c0390b014d9bacd06404a70024000ea2392bc6680c8501d51302081c8000420701c2de112730434210ec2085a038000240494c90480900038c71ae3a488151382481a168a621042d9c10500e41003e2a26f8e98aa05d31433882024cd1612065641da0eab016809c1d0fa51a7e49713d3e87c8fa8d5068001c6b8e9ca6bc300421225585545c07257e7387b7501b228c64386f7033833126931611d12322b4910b90ec20928a05168294558390002220a8d21a29b05a0001f62ac5580025c4b4f92835043405580071c6f959cc50242a8000270650b84880071a180b64e70f61b59bad712219c300009ce1b99acb196029c55252,
  0x125325983570241f42d06d3828459bad70ec0c9e422651a17c0400071a014b91740aa0140038d71c05c028080b014c4305b448b80411c10b2144bf4e700a001c730e6244882880071ae39fc36409f154040590b4704141dc07c0fe391ba668aee6541d6601e0e6c48140a802aba03841444138f3ab39c300728be998809041e03d876288010001c711424496d260f60e4001c6b8e7bcc39269142392d430000718e391308530f39d891221e09982880071cbb51202879c7040408243a1781c3300f062dc7c1d0880e480baa3ec7dc6d00800104a051f63f834022000718a9db42a68420ccb10394da9d1390d8082000821013ec0e40038d09608550038000020c518b3910740e0242084ea050080007d97c1fc1a8090000770f0020cf008000e38480929920202d9c1050bb5d42006c81ca2a817000e35c735609acc9b205109e01c0cc556614941081c012cc4a536813c0162a11109c169768af09672950077,
  0x628c7093008000e38494c979c705ab81200c13d982d10960701c3d53941543b22a00c001c638d71c0141b1680c00200b8820ee621c7b2b5848515f4e70b417d841c121c0a2581dc15229c1f24c4cd1445c805000e303b878558ad55c0330ee001c70650b48443c2b866005c0b80071cbb50a2240501d83c3a63827795c52412617832800718e3848092992cc15c01202e16c2d04d5da851b23ce0501da2a9df0661200d85e2d624e0eba6048a461190420a10d3a3660c0001c6d24540e9a1181b000e31c6b8e382844140765daad436865a540e8199bc51c5342283e8470744a2de2124f4fc817000e3804017104164e085b0b41350eaed6c817a2ab375ae06c2405f5320200038d71c0a0ee2ed07c0fcea832540af0360335341640038c71c05c2d2ed428890143ce0ec77c5a0481f4abd9baf80bc2d49d16b4f24040b80071ae38e0a110501d8ee2ed1688981f0fa0d8a80d7aff04e5057d017000e31c7090,
  0xaaa80bf032686139b204f8ab380db05f668b5e390780a662ce60518903947a07c02e001a420668a17cd984e000e35c707639862cc504b6ae161ac9ba09c149b24558901f07a0f162412c0035cab8d782900071c395de3121e01380038d5400c8ea88508529425800660250cf85209e4148490d81e33c2400071d324493306ae14827b5937cd71af55c1cb3742180071a0840e5223981d8640170ab3295003236617c042d70f005c004a412405c0b80071a16834174048001c6b8e3228a4042261001542faa00646cde80530a4138901291d005c0022840c13c0400071ae397682879cb90030362d08502d87641477db20488aa0211206566eaf02f0331266d830806000e30494c95700480d8330bc6ccb5ba683aa4611843048d98821054e80200038e00ce8e88a246c819a2a80866005c3c0763be1219babc1360ccdb006000628c5c1d0484e88240a02e001c6b8e0420701c2e96d07282a89f8a81d94d0e5,
  0x180c81983166ebbce6ce553ee91e0bbe0ce1b9b206337d156323661e7055f51026420480038d0421fe72a9f032001c638d71ce8db245500ccdde08363611980606e066d995e2ef020654b60821110549c812000e30a895c05c0300038c71c0c822b362b94c40e0536d06fa2a0e59ba0180038d71c0640d4d9068015a480610424006024736704140593b80f81f9d5064a80368e00d8e80e18330241dd538171ca3d12b8f61e092d218b300a001c70724cc3d87824c02e0029881c1a60480038c71c8917682879c7043321d0bc0e00641431665c2f8620ec04973cb8018001c680c83a6a4220161b24106d13379eea86aaa072c030001fc3ec3540b00071ae380339b0487041401706c8443b2260d8058ee03e07ea39503c804e1e0242d71f44260aafb280018002ff5f450424000718e3a5209202cbb1ab330570ad5f6033126ab0a885f05cb5c4a105212f857f94102c001c6b8e02e10cee03e07e12025a26,
  0x1c638d71c055fe08d1240481201a038086203c10bc1a4bd98404e041df43a0c66f90ac3c0f2ab812a8e29808008000718e3a6ca0a43acd9b20828aa09c1028d1340941536637cacd5e4151101861d09315c2587f9f804e001c6b8e51c094151be5781861d0930e209c0038c71ae38ba3370b6610070102fa18e7bb648aa0850a87966c0a8d828e79c080a6021000e31c7055a2223d4e97a11a0a9b4421042080a494c0590f0df1d384c20a0a82100053a1e3ce03abbc1d021000e31c6b8e9074966cad75b0cd83185f0d40a82297d2f4704075111606bc1000e000e31c6821a6207288bc16d05d02d9842f40782f8109ee3384714e6c80ea2a81d8420700038d034030190315413954f869034001c6821a633954fbc10b65d00d00071c7041401273606a3300c0640cd9babc77c0400900071a27810d31032f0408202541365b20068aa0680038c71ae38090810f3450c79850202080cc66
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (188, 0x80008810000000000000, 0x20800000000000000000),
  (1117, 0x1408100000000, 0x8002000000000000),
  (351, 0x88008830, 0x1000000),
  (555, 0x904, 0x1000000010000),
  (334, 0x8000000984, 0x601),
  (417, 0x20000008e000900, 0x208000000400),
  (358, 0x1421140008b000900, 0x800010000080000000000000000400000100870600),
  (451, 0x304010029c006980, 0x608000820000),
  (651, 0x1200110029d001984, 0x200008000030210),
  (702, 0xb20030029b004984, 0x400000000000000),
  (444, 0x10001c091204200000000, 0x808000900000),
  (802, 0x20080009e000900, 0x400000000400),
  (424, 0x1000000010084, 0x1),
  (454, 0x2000000024024180, 0x8000000000000000),
  (136, 0x1002120000, 0x40000000000000000000000000000000000000),
  (610, 0x100609000984, 0x410000000000000),
  (675, 0x4000001a4, 0x809000000000),
  (714, 0x900400000004, 0x4400),
  (776, 0x200400042001006, 0x800000000000000),
  (832, 0x98000c000804, 0x200000084400),
  (865, 0x1006018009c4, 0x1),
  (262, 0x6820000, 0x100000000000008200001600),
  (198, 0x90000000900, 0x2200000000000000),
  (167, 0x2001900100006100, 0x400000000000000),
  (156, 0x40000004424180, 0x8000000000000000),
  (147, 0x400000006100000061000000, 0x210000000000),
  (171, 0x10001000100000000, 0x80000000000000000000000000110000),
  (3, 0x2000984, 0x8000000601),
  (16, 0x184, 0x601),
  (18, 0x104010900, 0x8002000041),
  (23, 0x600080000000204, 0x10001000000000401),
  (161, 0x100010800, 0x108000000041),
  (152, 0x8100810000, 0x21),
  (201, 0x8100810884, 0x1),
  (115, 0x1000000c110410000, 0x800000010080000000000000000000041100000800041),
  (288, 0xd08004102414306, 0x4008000000041),
  (330, 0x2420002000000306, 0x1008000000000),
  (337, 0x108000002088300, 0x8004000000),
  (335, 0x828000000000000, 0x12000000),
  (360, 0xd08000100010306, 0x241008002000041),
  (59, 0x6600600004000200, 0x2000400),
  (42, 0x108000011400140, 0x4000000000400),
  (141, 0x212, 0x1200000),
  (60, 0x600202000000216, 0x101000000000000),
  (1, 0x4000000000000000000000000000000000000000010384, 0x401),
  (72, 0x8008800880000000800, 0x400000000000000040),
  (54, 0x2001200100000384, 0x400080400000400),
  (75, 0x800000000000900, 0x8400000000000000),
  (110, 0x442105200c000000000, 0x0),
  (63, 0x9001800100000904, 0x400008000000400),
  (137, 0x6000400000006294, 0x0),
  (131, 0xb0001000b0000000, 0x8000000000),
  (134, 0xe00000000, 0x100000000000d0003),
  (149, 0x100004011000000000000, 0x140000000000000000000000),
  (195, 0x6010601040000184, 0x0),
  (46, 0x8000981000008800, 0x200000000000400),
  (205, 0xb000b00010000000, 0x1000000),
  (200, 0x1000880000000900, 0x8400008200000402),
  (232, 0x3041384, 0x80000),
  (248, 0x201a00000000, 0x10000000000092013),
  (160, 0x3000200a01000900, 0x84000000000b0402),
  (277, 0x3000300002004394, 0x220000),
  (282, 0x80000b000b00, 0x40062000),
  (279, 0x3000b00241809000, 0x400000000000000),
  (165, 0xb00108c296001104, 0x400400000020401),
  (227, 0x900, 0x10000000000000000000200030000),
  (297, 0x2001202100000000, 0x2000000000000000000000000000000000),
  (73, 0x14001e081000000000000, 0xc00000000000),
  (231, 0x80103001881000000000, 0x0),
  (37, 0x801002000184, 0x21000000),
  (130, 0x400084000000000, 0x2200000000000000),
  (34, 0x2403600106028224, 0x200000000800000),
  (6, 0x4000384, 0x10403),
  (86, 0x300128000c000902, 0x8200030000),
  (40, 0x3000200200000806, 0x4800008000000400),
  (52, 0xb008b04, 0x40034000),
  (19, 0x10000f01100000ea24010, 0x200008200000000),
  (28, 0x10000b00100000ea24306, 0xe00008200001400),
  (29, 0x1000010000009100, 0x400008a00000000),
  (30, 0xb000b00000001000, 0x40),
  (12, 0x100100009041000060080000, 0x0),
  (8, 0xc000b86, 0x10401),
  (14, 0x9810000088009000, 0x800000),
  (10, 0x94020200c000000, 0x2010000),
  (53, 0x200000000, 0x1010000),
  (69, 0x40000000000000000000000900080000000000, 0x301010801),
  (70, 0x595148000e001306, 0x8201010801),
  (79, 0x5051400100000000, 0x40000000000000000000000008000000000),
  (91, 0x810000009100100, 0x400000010820000),
  (109, 0x204200000000, 0x10000000000030401),
  (99, 0x940000008004104, 0x2010000),
  (47, 0x2001000000000386, 0x400080000000400),
  (76, 0x6011400100000184, 0x0),
  (114, 0x900080000000000, 0x101010801),
  (138, 0x9810000008009000, 0x820000),
  (176, 0x8820000000000000, 0x40020000),
  (111, 0x8820080000000000, 0x400200000000),
  (92, 0x90008000d080000, 0x200000202000000),
  (174, 0x6000600000000000, 0x440000),
  (162, 0x880008000d080000, 0x200400202000000),
  (126, 0x8000c000212, 0x400001010000),
  (106, 0x4111000041000000, 0x80000000000011000004801),
  (177, 0xc97948010e000206, 0x201014801),
  (191, 0x4018000008000000, 0x1200000081400000),
  (194, 0x858081000000000, 0x800000000000),
  (193, 0x85808000e008206, 0x400001010000),
  (197, 0x8080000, 0x1600000001000000),
  (204, 0x8080000, 0x1600000010000000),
  (2, 0x8200000882000000c400000, 0x1200004800000000),
  (214, 0x80800000808000000000000, 0x10000000000090801),
  (223, 0x2028000020002180, 0x800000004000),
  (221, 0x838080811001100, 0x0),
  (33, 0x400000000000000000000000000001d4120010c000106, 0x2000080000414401),
  (9, 0x818000008080000, 0x3200000000200000),
  (39, 0x8204, 0x20400000),
  (44, 0x3c0120010c000284, 0x4000080020000400),
  (58, 0x918000008080100, 0x200000),
  (148, 0x2008810608306000202, 0x34401),
  (150, 0x2000000000206000000, 0x10000000000010401),
  (85, 0x908000000000000, 0x10000000001090801),
  (0, 0x80000000c000386, 0x200000000010c01),
  (116, 0x4000000000200000000, 0x10000000002030000),
  (121, 0x4000000286200000000, 0x222800),
  (125, 0xc011001100000000, 0x200000000),
  (133, 0x600808000c008204, 0x400200000000),
  (139, 0x514008000c004312, 0x400200010000),
  (146, 0x81808000000, 0x10800000),
  (153, 0x200000000, 0x10000000002030401),
  (20, 0x310100000c000386, 0xe00000000010c01),
  (83, 0x3001000000000286, 0x800080000000400),
  (135, 0x110000c051000000000000, 0x0),
  (151, 0xf071400002021002, 0x10000000000000000000000800100200200000),
  (163, 0x6000600000008204, 0x600000),
  (65, 0x9000810007009100, 0x420000),
  (179, 0x10000f0f1000000000000, 0x0),
  (55, 0x800000008200, 0x21010000),
  (56, 0x80000000000000008500000, 0x200000000000000000002050),
  (64, 0x8000000702b000009521182, 0x10000000000000000000000000000200002010),
  (80, 0x4000460006000000000, 0x600000),
  (26, 0x110088008c009300, 0x30800000),
  (118, 0x1008000001001180, 0x8002000000000000),
  (7, 0x1141104000000000, 0x200000000),
  (35, 0x8204, 0x204000000000),
  (66, 0x4108400d001100, 0x220000200410c01),
  (81, 0x10041004100000000, 0x40000000000000000000000000000000000),
  (71, 0x40000002480000024800000, 0x208000000000),
  (21, 0x84000000000000009500000, 0x200000000000000000000000),
  (22, 0x4002422084000000000, 0x622840),
  (4, 0x300108000c000386, 0xa00000000014c01),
  (5, 0x400008400c004100, 0x10000000000000000000000000000080410c01),
  (11, 0x1084104, 0x400000),
  (24, 0x8000c00c216, 0x1410000),
  (25, 0xc384, 0x4000410000),
  (13, 0xb021e0000000d306, 0x800008080010000),
  (15, 0x300108000c00c386, 0xe00000000010c01)
]

private def stream5_0 : List Nat := [
  0x1d6001e684806c5daf0018a92ed1c05591b4001e7de31d776ef0b2680c3283646b0c2fda382490fefd03e25212e2212ca130c9196e884b024bb46500079af39e7dd7328178d490a024674890662c68f967b6e0491c1f99712d4148152c36ce7a84bc7288f1554f91d194369889ae10e27045aa488c3280004b05c608b180079a58cb0824224001e6bcea5cdb52031172d1f4852cf6dc7a0124700cc5a8292d258611629c7288e4754faa11c0428003cd0960b8855e28e0fcecbb9b1111496a0242c77668111d936a854f8de2140004a8973f6fd08500079cf3cf85cb64cf66efbde0e01bdfabf634e049be5bea5cd9d645e012e0d81a8374214dd5e2ec5dab2ef210a7e61a8ab22b225776325991d6e5a3eb9954eaa09a0b84fe3ac00335668ccc6f5e40005588ea2b4560008610a666428003ce1466740952ebc825d08042086b3db6983bbe0b23eabcb20f5212ddf000f35fa1cd3807f4458206dd230165e4,
  0xa806f0442e107aca55205e3246403111d0003ad285566545f4c053506e114f42083d8222959ec0000981015fa92e6eac250000f35e711d024f464387f768e00de55911178246037652a912805e3246403111d000f38ce1a90cca90001a25fa19928000aac47475dc62be5b6f016e06e4740002604057caf80079af3cd11a50c4668351ea4a14c4443993617583e11d000f35e73cf214fd8c2d714567c02f05d0c2474cdbe5030428005e006c8ac003cf3badb23f81823a001e6bce79f0d48539608f019f284e2c71f4f801822404aab1b23821f0445d68a4e6cc285d0bcc448500079af39e7c351b4e58f847d2140488ebd90bad94ce18a0ad71d259ea10e0f0de0883f60b816182214001cdcb5bad148fd80079af3e1ab6c72c0623ec7f8087743f87c7366f229088bac474003cd79d4b88505d30b3fea8990214001e7be06d8e580c47d8fe775cdcff8a43ae945532a0522aa21c5416b48500079a17aab990,
  0xf39e7de09180d41babcb60bb1b5832030db68e05e3d522a07dcfa6219935bf89d86245650416e001e7cff16f018f43d923a048890204a07b0f80180350242b3293d514ed901a000f3c0d002b54b303f82a7a2f40f54508aa4508dc484644080d00079f782460462ee0dc153293d41a952250000f35e7c04a5a1fd711bc054220f52e10cb781948373d8001e6bcf93d4b9f00f972c70587b113651f44406a8121f0f51f0bad4c5cc91d000f35e78187c094296d3006e5d4f20453d51c63929f542a6c6b8f9000f35e73cf86a475cb3d98fac645b812338158f55133d80607c9f00ba648c806216e001e78435dc21c3fa4b5acf402f41aa629fda0a721703e5408f9000f36038625f06404405e5fa7b0003cd79f4b85bd883826c9761ea1101f01e856bac66a29551736174101f09182dc003cd79e062949903341768e1f03d54c6760fd4fea15418b716e001e6bce79edb1ee01872d1f48e9f03d8049e887f,
  0x5062fc5f80079cf3c6d47f3e1642951656da1128e0eb5788e8290e000025e92bf40306c85b80079af3a145d312625c8549e034fd8c2d7116e048c53d91c10188911d030f74c42f20c21fc3e505b80b89b312e25aa080d00079af39e7c043181fc3e4295c46f1cb02a1111f4f55d60c8e6635dc023a001e6bcf3badb00c4047f41fc3e3963791f4445d67337023586c8cadb4f502a1c0001e6bcfa5c2dcc4c063e01863586c0d6621b6818a70600320453d42dc003cd79e2dcf80610d81ad7e1886da774440180554d4f5538a562dc003ce79e068c2d711c0048c53d923b018891ec4a0060f82f20bc1fd8881a000f35e79dd6d806296c043d81fc3e03d378ca0442a40cc1798011d000f35e73cfaac475ee4063127a0f83d90bc6a5b6b110cc06194d2d06e114f552b8a11c43208823666a21c72464a854f8e01c0002f00460636c0c480079e2dcf805d0bcdb0eeb6d0300aa9ad2d300c6cf4037a568204411d,
  0xf3eaebd94b2f803286423b1c124c8e0f8d2c9c8fd528d387691d000f342b36d3340aa38c3721e5214faa38e4fcc1bb2923a001e73cf64c841ecc6d7bd081c118aac042a0391d8bf1a09a5907e71a48500079af3e473298ce188769323216d82e8fd3e0a0e98934000f35ecc3b8ff580af59073707e353968a51f48e8000a554ad2cff7094b6c83f370c0b2aac5f1c91a48500079e2544bb856ceb9a32de03d4091c1043709188290bf000f35e78b7aac2fce08f91c06c8443d980c1f0759e80d61bd2d8b7000f3d88b0f4b21a87c80009611d098eb000bb97621008a3800001817f019f28e03d0fdab8989a702fc003cf7b29668e0650c8db5b59a51f2116b8c7186e540a60e01c0000c4a2986e40950a9f1ae380003ce79ec99083e37bc380f45270794d68cb6b086b38350bfb20fce348e41f16d85a9325069d07d0bf000f39e7c674744d0995b61fa3e05f85230aaf02e92c4d22fc003cf1d69e298a85,
  0x8aa068003cf6964e54a2951da4d8572863e04962ab996a82b8003cf0ca941271f08ab120a29465445dc003cd62270499088264001fac60268001e6bcf4b21a42b31d8e0924c42500f818d2d932000f35e73cf64c841ec91db4afd4c519c0ac4d0151825dc21c3f9aa1102e0720f61f123941a81b6c22c57133264a2c8e80079ecfc9912cb6ca21448b8170001e6bcfb20e6cfea3a0fee58e0aee8fa22021c523e11864b934000f35e711258c0a81217623a001e6bcf12a25dc2bf435c42a03112040d9e329ea0545dcba824214001e73cf64c7f5ec820314671fab67ba0158290873d4e11cc1b6ac0e0845a147008fe13c42878e202eb8aa637708500079a06243bb47015645fd2d1f421c3f9aa214222033e5224475fb5741f4001e7c5faba965248640acb301547186e43ca42a323a001e7d2d64c840febd98daf78164608d11a48500079e42a033e5224475fb3f57bd1c12cc8e0c8d2e358fa4f07c09b0fa,
  0x16e001e7da8480c9ae60f7000f387b40316efa48e8fa1ee6a6f005742abbc418723706e40943d16e0008e81e7fa3dc41bed1ee001e73cf13e26c513254bd04db3dbd0ae19177a540f6474003ce7fac2c41a15064794318612143dd31a641756287b80079cf3da134726a428003ce79e4a5eab471f4002908f60003900e8b716e001e6bce832c28ba9a90aebbc3dbf3b888fd5d8631c8001e681e2d43905b83006282c4189b7fa2dc003ce5fc70c4d8a27c36f47200079cf3dbe3a70102b85baef3bb74acc8ca75ceb1d4a540f6202099b91062dc003af762cbc813b26a0328003ce79e1682bb694bc6a44fbfd61620c2ca158bc108309eb46a8f0328b7000f35e73cf9bcff4b530b1073edbfb7e416108191eb3ca19430a3c15c001e6bcfb9a29051c1bba97786501a16e0487d10a23b018890202c64d1f1a59264196328870fe8f9251aa72cfd82b0888fab3015177117405078ae1c83d941a817324d9aa1f0,
  0xb04185618523bb7480400079e0c82100d010ff4e1c51b8c794f5c5c106f884c8650c8051b5c5d8380f6395bbbab6b4860d145c0200009b132f652b2530d6264003cd79c20e15b0a2ea6a44b5c488216031abb136001e6bce1090acd5b0a2ea6a43ddc488216031abb132001e6bce9bd3ec4296a6fec280f1c36f8df85720b062210003cfa2d03297c231322dc183e913826ed2326108fb41800080620df409b7de475c3801136001e69ab36e1c8451b4138001e73cf42b04df68320857823b1e53d60740f0640cac2e2eacb0c60f52f20511426c0052181c264003cf0616a2d23261f5049f6b381382109e930372a387c030000f35e73cf2d500c7b8fa1363280f30a2ea6a6f0099b8815d0a9dd1080c0dba051140c00009b7de855c43ba77ce29de5dc136000dc9c3106df1d3c13b331d8653a975ceb06500079c2366f0a540a951853aa03cea4e1ba71ee001e78b781c3ddf4c32b48c98093ed1086e0d6072,
  0xd816cf82ef0841e90389c000f35e73cf1ee008b5254614e5a033e303a07a3e9b9386c2dbe3a70c2ea4f8582085718948e58b820da43431e026400008136079fe899106f66eda53010001e73cfbc07c03485e0d914cc92f68ee19842b6b3840484d80079cf3c0e81e7fac2c4185b0d803529b1e3ba10ae19eb8ba1904c800132e5a3e8087b295a7d8700df0acd3808000f35e70081070acd59b7372c28ba9a9bc01ee4f5c41370190731822412df2866024061b599b08b14e394c6a0c4511821c186020003cd79cf3ecd58fbc0588eeb683e00602c39ba5a9552d3279ff1f2294c68bc4a6aa11b240d24618c52903f49d14245d15e8c9232445762b2b96c056c4d80079af39e780d010c28ba9a9bc170442a0b63cbd8d59b90f7710ee9620b0e6c290184aa96a3e4528bd4d66345624c04aaa29d8b0520a5b596b83b40400079d0ac0e81e9f6214e1b0b6f8e9c043a901000023406416034003cd79e02105b1e,
  0xb61b1779f00f8118213033d41bdeed1c3ba2dee9504136001e6bce79e0901330a4a80740f3e3617718f8061586164322ef8a61f1b5b030cc270003cf8a2fa66f0ae14a2344a20962c81603099414270191f081a1a4fc25a0f4264003ce79e2b861ce11020757b5e00bc7c05700079af39e789b03c075fe9c36162169c85b0d87c0230423d54700a0b783941094dce524aecee8637b21c13cac86304cc6180079e3c07da7816e001e6bce79e2b849ce1102d9c0901d3571955219c6145d43d9ea7c77123316115c001e6bce79e2b8d4b0abc05d4429f05ec6acdc85d0f77105b8617ecaec5700079b7827e86616e586031626500601e97d16e000095baa334685b80079af39e781d03cff4e1b0b10b3edbe3a7b84f8dd4b96b8d1f4f8061586148322bb31114ee945989edaec139965f7614f94f15c001e6bcea4300e28be29bc0205288d412c5902c0613227185b2703c36a1340d02458a9a818010001e73cf,
  0x9d4fd75819194001e6bce79e00acd5a67b76e2af5bc034da0120262d40c00409982b02c4e09d39cc0c0f0c31362b8480b73e176ed22590d2078000460848405b80016e2b8570001363285709b000f35e708d9bcd9185863186001e73cf03a0484e01f03c328618da3e01b02f194138001e78460840c9933df3d4d9ecc11a23c545168da000f3c61da43e176c6180079cf3c2304206430ee35167be82a8bb6711222ecc25e23444d52b332a630c003ce79f780e730a3e01f2068693fb14e032d52240480900079cf3d8589b187690f806b19400023042b8cf7c38367186001e689c15c2def01ce7e703445ad4138001e70b703c1b02f19416e001e73cf15c7c023042064c98f520a7b21584498a2154e45b80079d6912a3d915c001e789c13607af01ce3847c20687c0241a56ac53138001e73cf616da02d86c5de7c03e0464bcc983789b0013784d8939c22040e9ab7e8074003ce79e2704d81d03c70d85d39,
  0x31a19015478aeb43c8d80079e46c49d326cf59c0b01703267db7055aea6348d80079e46db4d6702c05c0cb6eaea6342c8536cf0904b88536a46c005565da5b97481997025e980ed5d92448d8005d16a4498971f6bac388196530cc7d80079e15c3686e31a8f80b854ace6188d00079cf3cf903841c84575c060334f622d67701621c14911f03b63c8540a6214ee24b8f14226a0fb000e0eda4101f0001e73cf3e6caae13e3aea17c29d0f8f07707680079cf3eb88200a615c2d0ed3e4369f753f85067d1d01302b3f86d0001b43e049c4e102eb6709b6110056b387c2f405c0cad307659dd63e4062e9cfe3a9932368003cdb85206ab0870fe056b39aa2f405c4403b2ce7e4188f800036ad48da00025052dc21da0006d019a92592155677693f9ee4b499a8e5db3b742212c1c0483ca368003cdb34baec084b0581341c3e65bc5780b88897072a084353cb3346d00079e292b9da980b5c41001702615cb399f,
  0x79f51c2a85733e46c003cfaac3eee136d0a6150c32bd0da0aabd97a2dc04e5c11a0001802d07130c3ec002e812625c7c0a57d404c0acc32fe84421b6d0e216a718f8000f35e73cf1f01c42d06030c7700adc437b4f4c108802e0b01b98d653632ba8f8000f3c7c015a7a05c7d8570dc6347c00079cf3c02d3d3e469ccf8fb0714fc3249341c770c6c957f75d42fcd31f6001e73cf1f60929ecc32ff4b5c020e42210c1bb82b10db56616e6d63e2490850da14c2a4794967703247aa003e0003cd02e04cba4162f562105a0e06c3ec003cd79cf3c7d89411a295f50a3130e0009815b526ecdfcc32febad072110870181e3822dc3e1cb0530a91f4ee1868f41b438b99af03b47f0ec6acd44880ed000f39e791a3e40e01b8fb2361802d07190c644ee36bb2359c0b01703267e47bd231a1a432411a115d5224d34f8db8f387d5044cc7d80079cf3c8d8a611c286272e96cf092b38160a61500b81933f23cbe1dc,
  0x12625d0703e9294223c4ec1e29ed408b5244001e72ec6d60f83286a3cc478003cf0ae14c8d99f76e0302abb63446069e3bc77c3e0000a080a291740130195c48d8da000f35e73cf1940841195e3b83b46d39b2da7c82c0571f0056a4cbe3405e5f50170aa0ede91673336dc313e3a86e5a3ec7c8a44a08d0a614342c65000b5f12028918938468003cd79cf3e99160a9c3e009cc3a4a698f185d0bd4cea93963331f43147c8a44ac9391db72c1d878a193a46a9436daac2161b25a400424a403c4363e00008cad828d47a901d44740011a147206dcb0793b6b9950a17f34a26c110234002d4a5a698959870fd1fd31a9412024243959a3419a468003ea97d4f4bcd0d02f26587be31f00002484a2c059c0a817a7a3b4003cf80a05c09967094b2a4016d0af6deca9a00c8368003cd79eb40650da2e83b6140f81464740ace1234328003ce79e46cbd53d3b805c1518d30417c3702c06f21abab6d6521c48e800,
  0x93b2452536b47c1f03f83772c15173c7d9b624c50b99bac2209c9bc8661a5b71e36394a25c0310784424c4d81f0001e7252b8d334f19390010e09780079cf3cc5aca06e4e44a08c146296725a941d0e2e221107cdf0053825dd728c685d3c71eacccec72c3fa3ea7c7324cc978eaafc9b07500079cf3d74b6b27a24c50871272bb5cb0548fa52cc6aec9680c4f1939001244054db86ce643f87ca50c16b111053ea814f0db296001e6bcf0b415c29aca2680e01b93927a250461ad35c0289a00079ab54d81b2040220052e935a24c9e800b164c9db3b74221fc3e23d272001e69812e97201013001459cd904b06362c993b676e801088870f88f49a0004728ea5a132000fc61c2d59ac1f11e930000f35e73cf7d45e87c1dcae20a8ba130a22634054df9b23e0003cf02e030c69827a50a02f86e0580dccf922246ca43806b3c47bd238310febb89800079c194351a73cc1c01f494a1f1e0918007d0bad74510,
  0x9bb5491f307332e58498a1b731f6024529ac1f2945ad3784414faa053c36c8800079af38d14c33c70882f552654c1e6b09335a6c0003cd2c28201e1a20002204712fa4b020d81cb0fe1f1cb093bad1f629189000f382484a2d07f9b580a9acfc21c1300f81a82d85e47078dcb0360911f5051532600021c4d63124c03e2e972cc1450c7d2a7148c303609082898000871358981650f8e58293058fac08a9c521425dcc3036312001022ed10a20694110ac4a855012030c001e69614100ecbb80011023a1c4d63967ec49953000f39e78530ae168f9130094028b39510012f9f514f80a5466fb7c74f450a78002cf36405151000f35e73cf02e0320b16785046dfb04a3405e4f90553356543159672d1f629448296d9d660930a210cf12cb3f87bc2e91862326c3f8d561ca654b91429e001e704e08079c3391a61e52c003cd79cf3d680da1f0ed1c001302a6061d525268772b8c882e83a83686e31a02a1c0a3,
  0x14c284e59c2000f39e7b6933e7c82a84a322b40bd0530bee7ea1ba00ca79a4c8433f8738003cd79eb44bdbe39327f9763a073ee58298528fa6663e452384160311c30f81fce589314225eeb1c200142db3928396002d49b94ac24ce180034e024db87c0fec08498a112e7ece1000b52720dc89736e001e73cf140292d49b0042770dc8575946dc252d1360001e7b06340154dc80079e2805219f0aac18c885f36e001e73cf141016173e85a16f88d8570327c8cfaeb0aa12cc8ad10be6c000395b035f6be3a26ed0147c3b47014f8c48007d53666f8f8000f35e73cf7d0b34653a26ec3e01182157ae6ca781302b01625d25220250460a314b6a4dd80a38259e7984a3e415c2c5c561c9697d2563c618833d4372d1f63e45225638a6311d698484590fe530a85a794a29a3745e2b0178001e6bce79e544d31303e41608816708e78c2eb0faa4188cc910000f362580a744dda4ebf025e53e4db6b312144d8047,
  0x73642c13822a20095b3acc12f5a8e390b000f39e7b6959b0a16823f046e5a3e90b8a412a2414b2f2609b385108624cf136b3de7f08c05d936c446a87f532a5cdb914216001e7ad12f66803385593270ec2bf40fe24c4b9fb216001e6bce79ef6d66b6902e6c0653d26dee70e11dcae2dc4109745a05e8150ad0da1b8d09f861edb11f466926e582a47da1164485b992db354c10314161fc3e4da15a001e6bce91e12e87037a11644963996ca798f38690c6c7d7d83111c81224085217754858000c9649b3b291424b0003ce79e7c8cfd7b05847a479e88f1018fe9f86e6dc82a508322190f30ad0e24b4965914dd42857a7e5041ec5680079c9a1328ad15a001e75757c679cfe80049541c389f8000f39e7c8f8f0084cfaca6d95d5f185f3cf42287cd339c1c4348a6b5364523ca80f87a0005006521c4e700079af3dcf5b397ce6ce140639c15c2c1a05a01541184a3325b4315b70cec3ea1b968fb1f22911a,
  0x3dea249b123000f382b9d70a8e91d290b000f35e73cf7d42b4063a201705885d712472b81151004a084ba9d709ee9096ba674a150d01c2360c305230d38e1744ba467e82b4003cd850204429b03d01bc2e85c652959220627e81f15d897a583fc80217430304d80006d8c442506a0d2928edb29087174322537e81f04bae33d0001e79c2608c305207c61a9182e9c20010a0428813607082e05d4a691245bf40f876c4bb66086129721c2000db18884a0d41a5b32c84941f032253384001e68a4b2a19129d150d21843599b360000fb2047e64b4003cd79cf3db4acd3b90a010ad02f45d06d02a3040b01b9230da1bad5b6b47c9281f49372c1527547da1025c49b99a1483aeb07f246001e799f2460f89632925a17c3587063e78818923000dad1f24a926e582a4ea8fb42091097126e643f87cbac4b4003ce0d4194f312c000f3d772d110a17c919224841fc9180079af3e5f3f62366802ad3fb2a66a42062,
  0x178d88eb8549f4635f600a9ac348003cd79e15c2993234615561b675901844984946eb2c328bc000f3db48bc15a001f553d744dd87c37c74f4505200023751e143f602b3fe928a0000f35e73cf7742b409814ab9584d42cd2ea5d0113db0a013c10ba2016280460a383a70452b0d6181b80a00079af39e792d74c42c9198c3ae305d23a572d1f4500a49bcfce3830c0ba21d231c1110280003cd79e29013b0d6181bc2e887652705f808801f121232e92a41f04ba9c5344345200079a204429c111053a245d50ba19c688d24a69103e3f453425c5200079e2922030c850214500a00004007fa1842e304608006d8c442505e360e66245d51a2348a72534881f1fa29a12e5380014a0ccc7d1084329c001e689a140292caae901ebfdf805c6527783184a336178d8399baa528a694e4442800012a1c3414d800079af39e7bf673678dd23a572c14a3ed95586d9e3e0622544aeb5329694c343f5690ba7f870a78,
  0x17d1e0c30005d8bb574b6b9af24438c78a00db43408549733676a7d5082d4a900079af39e7825049584991dc76c1a5db9a742219051aed5d30d666cb433732ad8c91a00538000a0260001e6bce79e0180b0ada4a094138227b7440108c024642cd330c1461f03fb04392221b20610c4dac28841414585f280a3cec3c33816000f34d7ad411048c003cd47f3fc3119921a001e6bce200578ebb62744e902a4fa74afb11cba60feed8e63b71107fc8580079af3c298576084009907d116b508000076c155dbac8092129044b51107308000079af39e7cde1a46987f98c3aeaedb14fa0bc6340512fad9358b087c7c127420d356d6fc1b304a654120c310028e861100c0180001e6bce79ee6c7f9a60a4665b390b0c224c312cb0a2104b080a2c4f94f386761e29446a061fe001e6be8348b202484a3005889800aad842c003cd79cf3e1293234c154ccb670c224dee23714a195202cb0ba19c249e11fe001e73cf,
  0x15a001e6bce40e101f29713c73e987d2893a40c84a1b212001e6976a5127481c9b4303246323453236c66a2840e001e73cf92c644d41e13c638871a6f4dc4e90200079af39e79f8ae2770eb82595d3e82f17548013c528854087fc003f62647a086c2514a251203d83f00004c52547e03df81e8000f39e7d3f3504c80ad25264001e73cf38415c981a8384001e6bce79e75eb89dc0a93e8300254805d45288509f370e100079af39e7d10302b4056acd140056b89dca4a5d23f94e0dc1b4a93960a91f4c308c1462944a4263828450700aafe0f28458d360001e6b0f494dae48cea06f42049d94304e64055c49ac1f0de5d61106180013247ced851bb7422548003cd79cf3d651a306e539cb0548fa548f196e99b2d03619b01509976ae99233b449c78a109f5420b529c00011c7a0620c9da380732548c30a5b00bb805152000ba5b58930e2548d3952000ed1c0005312646990212a4296c008d5dd412bc57f,
  0x12e4a870b4b26ca20440cf20652510a9b20e3180032b6b0cb0678cf000f39e7857a8e6a2a9015a4a318003cd79cf3c581d77493e924b0d18c0298656c0f8c10e4bf0110ca5b20631600003005474a901d307b4008e5dbbb618c001e73cf150fd9861e3146e927d12d652c35d300a74afc24b0b000014c2b932150001e6bce79f0a0d8023042708d31ff72d1f4545713b875c12bdb95d3e82f1750a22b45808c14b098e080a118001e6bce79e29096885102c44054387e06f1b5c901100568487c319758608b0000f35e73cf3126a00a980a4a10d00085102c158880a871098de07c5da2209e8c1891756940d115a001e6bf60a4e6cccc7c8a48109586215a2305189814a2521311d382c392b25a698028938b01514a0a64c6290540af2981c237d570a8000f35e73cf15a056ae56159a5a8baba2ad42b4003cea9149583b6b1261242898230609c5690998678e7d05e61edb69449d10a40e4da004300f06321b,
  0x5304300680079a2542b8d19fe791b38621270d594b9605d1f5cdc5201a58994018bb6034003cd80c034b0888a187dd028d80f81fd50a9853c34c068001b03146fa1c1b00000690701a0004a897428254003ce79f14c225c90aa158f23670c425c49c3572d1f49685d21f6eae202e01edb8ce018b54b443fc477a04088e4480ba00087b9b8a443c003cd79c175ec99aaa26700785d000f39e7b87774630d44893e16e801bbb01f5b48919c80d318d108889047087a2645a3408780079a5e56e03d11082c8382cac6b96280182285cd9744729a40a0a12d000e6cfcc520f81feeb1070000640f8cf1a2262b24ff0ccb2c818000ae0a0122e96d625c314ff3c834400453b92156dcc5e19e0021f88c000f35e73cf842625f401480a291da016118da412827044f6e884ae2eae8810851160fcc918c118c75e384fa02c001e73cf7ece6db49e38a8e927d30d18c02ab63fc3fce98253a52fae5a4b0520871f5b3b9a,
  0xba0005308e1436a6275c27a6118003cd79cf3c0b003002014c61a80ae16006b95b1efa43c076836da4da0460ba25eb783598674258d355cc07e37816000f3ed1bba4b8eec2e80079cf3c2318c0ba15c4b83989930c330623cf2c528a4f6fa0be2d855104df00fda0add57c4a846000f356ed4909aed1c03b570274c4b800710ee80cb8977767c2e80079cb3ed083a08c001e6bce79ef6eb0d5c6d2b36af16a87d3784600dad70784b89386b3fdcb1e48fa18823175a5b782229643d40b2373296dd58c1e85d3d819dbe3a71114ec0780d0014b987c71a50a7d508d71100008114744c894a605d000f3c0f9a5a3355db59936214d1879ea0ba260235282fd4d6b1dbf29920eab29808c000235c6410296975261114e823000204515cc94728c494949267aeab461098000591cd846b8d14904556a4c2229d05d000f35e788c207780f81750ba03451d651302944a56484c96ae2dc4848e6dcb47d8a53186c2a1,
  0xd41827aa0c9d61f2544a71e09a5350bd0ec001e73cfae2772bdb240ec086baad17b5018f312c0c16443c0000c8f8c32b679f8f6850876000f35e73cf73d6cdcd85d97c681680550466643c0760c418dd039f72d1f62947c25638471ca29faf8d6884a2da138941e364961c5307d646d22410511e13c93b85d000f3ec49f57f33d968be30f0001e73cf34e7c80c84a5a2f8e7d9f5800238da87b0f497cdc87c0ec0002eb87b1e174003ce79e1d8d02d004608476abd2cf200b59f22dae6c2b40609d6dec4b24b0e1f44008e08cc8e273960a353821c7d8a52ea410d82268910e8c92928c02300079af39e785dae2770c68210dcf8eba85f2e85e8f919f8ee6441c02a14c23850c283fa78d91c4e85c0fa3d0690d43ee7ad980fa44c8fca81e03f1312aa72ce663e876000f3c2d0530aee1d6519f2361182a81932217d68bda80cf902504bb09129d6893102e9cbe2eb758c09b3c2d36aea64c87c040900fe096,
  0x4ec9a4550ab0002ec5f2755582e85580079c204498945d0fd10124198e28c003cd79e18c3786d336b443003e41a24c4a0819d49083b00079af39e7bf623761e5f1a05a14fc2a823042665cd8620ba5ed6886793270d2acfb126250fb3f40ba001e704709c12db3acc2f224c28a553c4b2c33ba40ba1d9cb47d8a51f0958e394cd2442941284804fa87c0f53a6d3b0e98c4504b8d8438874680d51b8a5d178d91b6ad455880286511afaba2b2174000c42928bc4b8006bcd84ac0800014491fb7c84c1d8001823f41e82eb968fb14a3e4c61c738a531c810a452501184628746205d000f35d2d4347ee9846a0137a2782e80079cf3c2336f738176b89dc042dc56817a0541d83686e342b46030971422002300079cf3d6842e6ce1918b894b228f82a097000f3849a0c41a214529630326d4dd07b4841e02a37266edd07a375676200003ce24a38d9d878000f39e7d7b3e467c160760f0298475a9850c8e27069,
  0x7e21ec3f85e72c1481e25a60c7963e8939891492b11921d31913a2e1a00a0000480a260012000a7ae89bb568030001e6bce79ee202e8467d00901302800201401cde3186a02b8586160600c975bc01d8f839b2c4112033802c2df007d23a6419868b0a816131070a309603c003cf0bc158c99ea9fe149c13857083440008514af64260246d66b2b34530f6e5a6347d8a41300011412e8690e0d429a8bc5180079cf3c1702a64e7aa058566141d8003ce79ee6cb3c06224df2918670cc684320566cec284988514b02e209ab41ce583d84b8fa5e62904498cdac8a0978928710d0d4088001e73cf59a05c0980508c11800395afa174003cd79cf3c233a26ec0321405dae2770109745a05e8151820580dec38a30ed60ded03e0d61c02facc6ce1c4f79e28f4de06124148a215bd2ee6f220dcb2478fb099be3a7b04ea42300079c1ea760ab0f81fd262ee10c308003cf9d2bac468f19935c8ab95672d1f5cc8ab,
  0x8f82163eb237a81c612b3a0881e89d13b60cd103e04400038c714f71b6001e7d3f84c35e3bcfa92d18cf5b85704e106b80079e35eae3b46d2e71cf0db9fe14834385773505c23821ae001e70d434ee7c2f3a049a7f9ff8db0013fc345421b2001e6bcf2c2b541d9eb0d0352a3a3a0f4fd1830d7000f39e79675a2e70034fa73cc523b8810d0352a2b9f752e81d3c267fe7f86a80072c8123ec7c1a8001e6bce0485d4031680141302d053646214529f64041e849bdc146001e704410a294142024aa24c2600079cc8c2f05649affd0508d3fcba43d25a9221f1a4b452741100008514a7d90136b0f41fc32a5a050001e6bce79e15c2c32434c119f2cc35a2110053f001c01a259610900ec141eb6461580700079a15c074266d61464d36d2e20a0070009f419e3b846000f35e73cf0485d403167014585f80286461782b3148eeffc33a0a3d62341e36b088001e73cf10a2940580a766008fab1434c8fdb5c17,
  0x3951b83607a4881e1d4b7fb04e5a3e802000f357db0f11a40c003ce0f0916c13a9204001e70446460286fbff0a894846b6b1e0d3da40f51e2000a012e4ccd34740f0000f34cd98e00c110003ce79e039681810ae16829aca1ae111fb4cd9680196880a7e237c76cb898ede1919e5498de452cc36f6bb66633e1ea3b071a646703f8492807fc038000d5406120768007fe215200df0000c425be74062046b80079af39e7b24910f966184864621452a4d47f3ea63ad13ea0283d9708c6f727f865126c084949192ad245f13a4f2110003cd79e08411b9b01cb28d184a092111fb05b0b33365a006332355689650a60282420310affd2000e000f39919e510b30d018d5000f35e73cf1aac90054c314635c031652c21201d8db088b563ba559f4178499eb6461543db02125245a4c952742f93c844000f35e757611a2944a25f4146ec2f08649836c003ce79e5a0b2ad56d67c8d1b240140d8329eb0b81a06da4d,
  0x79af39e780e594f69f38b399afd82c85b00c640ccc390a8604768323cb64d918385d6294dc1ac0f4845dbb8276ce11c35551c70c40700079af39e7b244ab222618b35a05d029d50738019cf544166001e6849046b5d6c88d166001e6bce79e15c2c2d034cc912aa4d04208df2cc30cc179cd95e3ea5a96bb9c00c235cf36b88350828b966db1f43fc528f896871cf101c001e6bce79ee89bb00e3b96fa440212e85fd922d07bd334012030640c663c7a5a2904050d77e01c56524c6460dc3e4b20f6ba576a11127329068659d83f5f92701642cd3d2711d8008003ce088c8e198063050981bb6b1ae0005287f0f6dad742111260f106844000f3c4088541a0086b8375a2028223ff3461b27d8f1654194151eb00400036b6b1e309a19806088001e7aca0da3c43043300c608150027ff09881a3e6d6929cb0f09d51f43d2119221f284399b6a008003ce0540b9be3a7014009f4510648df88197a10621822013,
  0x65497dcb0520c410c2447d6cec1d6947c8a4250718e2250951eb28d5153165d8fe1632f490ab201c001e6bce79e00a9951b01d5c4ee50391008568a0d6485d1684cd0881b438d7b2dd2e19188514a6e80e36f9dadc4598546e4dcdba07848add54227d0cacec5b0b44c0008003ce8f49043d87f9d884459800a5c0729ec793706b1da07a422eddc13b67090bdc35551c70c00e00079af3a9a84410a2cc1eb6b2dc234193230d90cc30006b586f0e037c74f5e9cb47d204e66bc844000f38bf16db280c830323166001e6bcea645fd06a030641101eb6b11a29579b230c0110003cea5b65003060646294221ac088001e6bce79e038428b3594f9c6bb2441b3342c85b3206642a4ef1bedf9be00e000f39e7c8898635d681810b4121918d7000f34248232c05a9ce006a88e786b80079af39e78580aec912aad034d221f2cc3046e6d6896a2bce700339ea8436673cf06da3d4760e35011f0a147d4c8f5059800
]

private def stream5_1 : List Nat := [
  0x278aa5a70fe174ab04d00079c26894c4424a395a48bb1fa2f89c080248568ae2b8100001cdc5298c484902281a08b90f94816c001e6de02ea5903b0b40012bdbe52474e070003e8030ed1c053e01c001e73cf59a0140c3b47000569f00214c23850c28b52fbc0300e1660705a0fb16cc8e5c002000f39e79a65a008c10d4e3b8c8ead05e3c62d00044b3022cc003cd79cf3dd100e1670e8c081c16c0c45a4b898f5c4ee20a6471e838c330d235d789ae128028d680e0001f66adda06e2516920c9503b8748fe4da35c003ce16c182199e316c001e70b63c64e5ef0b60001527d54c16c001e755a0b553d9185f97078c5a00079cf3c118218967700e54fab478c2f8b3000f39e7ad034c08c10c4b3b8071cdd5a3c603a7d05e1033ed91a40086145cb0528fad9e2954d088c08070000ccb498389d98b2ec90cbd448110000487cb30d0501c000f39e788e1436a6691662ce7d55eb140f802a7d05e402fc6a6252,
  0x3822180100079c07d9007c9d2bfd2988da1820cab955542a60698c744407c003cd0c6d90ca88da1855caa1555308888281f000f384088501e1912a06a0d876c0780079a666359db0c61a8d380f000f35e796231a1283845d004001e6bce79eda40780201c004028030386a0c658f76815c2c55eac2098b54de168c2c0fd19a647a92ad1b0c8195db51c34ab2e2f3673260c69032772d02e8fc7db8c5929a8981351c68f001000f3e912d188e2680007c0f51425d921100001e789a062b4419080b8c3d85a8b67721ea053b8a306adbe3a772c23441ba98fa819d5898b04ebaea925252ec143bb2062002d121111a0b2b33968fa262631212408a14c0d019a531160b6000f345a87aa30b50468b50002dad147d11af52b30b5000590bf02c134001e708514b104d5b960f71f68e97e0642d84c4c6242481140d019a33116233134530a40d68884a54bb5d6922005a8fd69a200003ce134d247e8fe55826800135,
  0x11203c003cd79cf3c0781f05075cc5abb0a93e82f0616471fa3a8ec1c63d5322807e403c003ce79e168298574bcc8cd1d768eb2dd8a4fa3ca185ee47e1252441400079af39e781f05075cc5abe5761527d05e0da1846f8db7b88084981f000f35e73cf0b42f02b8182d4da0f9bff3460ad01b141473e8308ed050001e79a601ec30133047e0b2d5f36b0aa164294ff1211f9ec0ec1c63d53080f00027a5a826000f35e701f01e75d5f2bb0bcfc030b231b60a174a5512603c0000f0b6184358d501e00007cff01e0000fae95aa1e80f80079a234481ad5ba1e80f800596fc0262c801e001e6bce79e175ed82704a089d1003016030ba1757d12b81084f6d004c0100f7e67d52411b97c68186055a7e21c4330896c71c3388f4a8008003ce79ec9101bf674c75d893a474a151863f40f81e8e280f000f35e73cf850c9101bf6966204428023aec4860ba474a150d000f0865cc2545d0c93ec3606a03edac46ce9,
  0x342734320924a803c000750e67d40700079af39e7b690f21dc3a3e9744dd801cc27d0da00100ead00864402002ab41f100f48331d01c287de018d700a35a25178ae97e00dcf9002000f39e785a0af569743243e42981ba5f5d22740780079cf3cfa9dc0472e263d5a5a09342d0a6646038003cd79cf3c098170186fce000214e0867a2d02f53e08d82a48279830002000f39e79dc3ea46c11ad00040000080201c00ec7bdb002001e73cf030039da3806d14f80abdb04e09411510042e880781f051346013ef96e920261e39f40c65b1a60b4038004b40b72d8260000bd3ea5b031000f35e73cf03080d923a696ef7a66ac30b2aeceb8067485d5d285434cc302f0869520a0003cd79cf3e6f510406c91d308110af7a66a0d586d902085911a760ebb12576ba5b584a7480183d3a52ea150d305e336950050660caffdb34910f8d209f93e6809ac7301f000f34124ae7ca018b100a2c21069a80f9bd0096a1af,
  0xaee2425b875398c304186e414978ef88a058ba56a872052001e731349b1d6013ef4146bc44890000f39e7cd096e1d4e630c106131241d70e4dc1b782d316ba23606b0d92d81680079c0b415b233a30cc374ce3a40b40005a9f21302600079cf3dc43ba01802c09b897772b814b8b77b2b1c63bf3ab670cfa5e3a81969f86a39e9201f8720e73a4e308a0f68517559e8e638c1480079af39e7b143c61d5fb1c661875d2407b0f4dc1b798d0e01b9b3b083a80a43882b3aa5c81c8290012b9fb42862a0a0003cd79d66c05a4c35c2780f80079af39e78027b608812827744dd801be22e8fa18482101cc30079ccad00540fb123af0082a0600be0a10188396f2d80780079cf3df2cae0a0c48f2806647334c687b96f1f87a8ec1c6991f928c1d20a0003ce79e15c2d1a34bc07cfa88396e0c4264f903e001e6bce0fa1c9b3add0b2229922e9048124f981f000f39e780c01604ce311b3aec483005f0f41ed844b6,
  0x984e89bb1bf746dde6824173ae700f8280195680c3b4700ed5c09e0986135f101f000f35d137603e2ceb44c806a109da3e25a8ed63601f000f39e7805006c25f4882000f35e73cf0721cd2439d7386a8d61af13a2257a24d0b00e8003cd79cf3c1cb0c0e4921ce857738978d51ac1140e4003cd37e6d8dc08a0720027d06096c0d0003cd79cf3c16b887740bc19b8977673df19a161a194321d50725c01a1d60ac920398726187183007b5ea8304102d000f39e782d0eac30e303a490e742b91b7389780c9b113e208e202d000e21dd37c74ee25ddb7d75073c4800079c1ec3d03a710ee815b897760fc269cf3c764a469910c80e8003cd79cba0b53672da0ac1c1d73c61641580079cf3c2f860710ee9919a161ae25dd84f1047552a065074001e682d3eadc226b6f0746c4d520314422cdb02d0001c96c1b609a1f50182d000f39e7ba26ece8dbb829030ed1c001576ae0416c743a52d0e9cc395c13428006,
  0x6a001e6972066001e697105e001e697005a001e696a056001e6969052001e6962050001e696103e001e695e03c001e73cfab6f06b801e02c0044100f72ae5c0fc7d612da414828030ed1c001576ae041687596e731860830561c92405a05f33ce93de7c674e568160000d41a02f000f35e73cf0566fe67c343a41b9ef51b7c697a588915d35dc1580079ce541a0350560cc17b230e338db7b9c00d2b9753f8a8c749d3bf7056001e736305763cebc2c5827283a4b707e1360c3708d820dfc36f8672d81580079c168263230660d4003cd79cf3c1d0399f41cce92487cae74e9b9c0b06a8d625e1140b4003ce79ee21dd017026241c4b8b7760b67038c77a755dfbf04bc67eced760ca1a8e7cad07e0bc1407538c0d52453f0aae740cb6773823cd89c413e0a0003ce0e61c83e87b0ca05d743674289502559e124db0718709600d4003cd79cf3d6c0724914fdce819738b68d508b050001e6bce0e8fa43b879,
  0x28e001e7a4628c001e724528a001e7241288001e71f3286001e73cf3e44fc003cf3e04f0003cf3dc4ec003cf3d64e0003cf3d44d4003cf3d24c8003ce3ce4b4003ce3cc4a4003ce3c6490003ce3c2480003cf3ba470003ce79e7708d80079e7688780079c7648700079c75c8600079a7048280079a7007e80079a6fc7680079a6f87600079a6f47300079a6f07280079a6ec6d80079a6d06c80079a6cc6b80079a6b86a80079a6b46980079a6a86800079c6a46680079cf3cd40c7000f3cd30be000f3cd18bc000f3cd08bb000f3cd00b6000f3ccf8b5000f38ce8b4000f38ce0a7000f34cd8a3000f34cd0a2000f34cc89a000f34cc094000f34cb892000f34cb091000f34ca88f000f38ca08b000f38c908a000f34c8082000f34c7879000f3cc6877000f39e798c0ea001e798b0e8001e718a0e6001e69880e4001e698709a001e7185098001e6984084001e697607e001e6975074001e6974072001e6973,
  0x79cc2cdd80079cc28dc00079cf3d849b6000f3d821b3000f3d809b1000f397f1b0000f357d9af000f357d1ae000f357c9ac000f357c1ab000f397b1aa000f35799a9000f3d781a8000f39779a7000f35701a3000f356f9a2000f356f19f000f356e99d000f356e19c000f356d99b000f356b99a000f356a198000f3d68997000f3d68196000f3967995000f3967194000f39e7acd324001e72c9322001e7ac731e001e72c631c001e6ac5318001e6ac4314001e6ac3312001e72c1310001e6abf30e001e7abd30a001e72bc306001e6abb304001e727a300001e73cf4f25f8003cf4f05f4003cf4ec5e4003cf4e65d8003cf4e45c8003cf4e25c4003ce4de5c0003ce4dc5b4003ce79e9acb580079e9a4b400079c994b300079c97cb180079cf3d2f161000f3d2e15e000f3d2d95c000f3d2c95a000f3d2c159000f3d2b958000f392a955000f392a150000f392694d000f392614c000f3d24948000f39e7a48,
  0x3921ea3e1c81c601e531670b0128f91f0000f39e79ea3ce1fc3e1ec3b96f810ad02f41501531449a9317536d42d1e8378930d960dccd8e3dc001e748597c97dcd9c90b11f2530e33d8001e73cf3d2770a20210a8b40f50000a7214fa9960467a4003ce79e450ee5be042ba1b517a07224c3d0540547218a24d00f1e8c686e0e01acf92cc06e0b2c18713df3b0559e7000f35e73cf90a14c291995a0681cd9b90471484987a4067200396709c11c251f20c695a631172288c1178dc2280000b3c33cc001e7b693ca001e73683c8001e6b643c0001e7b4b3be001e7b4a3ba001e73493b4001e73483b2001e73cf68e758003cf68c754003ce68a750003cf68474c003cf67e748003ce67c744003cf678740003ce67673c003cf64c734003cf64a730003ce648728003ce646724003ce79ec88e380079ec84e300079cc80e280079ec74e100079ec68e000079cc50df80079cc48df00079ec34de80079ec30de000,
  0x8f52e03e07f7329310b1e671cf15c83c8726f25ca353162001e73cfb529357581b00e634c586b164001e73cf0a7214291a632ce6c4d0238a51f030b141c63882385e0f81fce4a5f51a806728513ccf321407e11cf15b3bc8250f294529e2622c8589086b4cb5ad8ce564864620b10016a4e530e03601cb396408e11c003ce79ee20098170190a0f708110a20c431053de2343e4f53e677010ad02f40a90636d5dc1c41f24a3e41b8f700079cf3cf61dc0425e81520c42cbb81f1ef000f39e78c29ea7ccee5be042b40bd039054831b683c0e27bd922eb0d801cc686e0e07c96583e020bba1308348e20c003ce79e0d81c1f20dc684348643de7bc003ce79e14829c8597c7e8cb1a0736724288230cb1f071ca60b07c81f1972f61701d9e23e6001e73cf3e07ba749dcb7c23410ae85a05e83d054054721b6a0c00e1c41e18d0dc7c81f02c5dcc904186b0e0c7cf10c28f4308003ce79e14829c8597cc19b539b,
  0x6ae2b07400079cf3dd08035dc7d0cb8e91cefa0382664cab34d28f4006001e7cb902a3c4365b50e24b89ba694d42f4fe00079c97c378630da3c4788001c736cfc8007336d4fb80079cf3cf79f22c60f41f0713c465c381f60001bc3186d2067bc003ceb52ba1922eb0f401ee24333924c4003cf0a72142919634ce6c4d0238a51f0308e31c411c3e0861641fa1408e6ce3380501b33c3140a8062c84209254b0bc7252e8510881100004806c13905108000f39e7ca53407252f9d90ca146414c5210b4a5d22443231462800090508270d82c8ac48211943287c6f108000f39e78ce02a018b384e094102a59f242c4b42884419c001e73cf16d2f92a065392976414c50a219d6884e9791165ea244323146700079cf3c299ec349395a4b2402a1a42f04b0491dc339385a206c08db984c234034452c88281b0b2000f39e79f268a4e82580009613812216048001e6bce79e2c6df11b0425fcba2d006c150df8b2,
  0x3e52f83101560e1ac003cd79cf3c348861622b029854ae25148d8213f2604ba39906c00d0689d1647c81e83e0d601d768159d05e991871802ca2659182accd00180079f0ccc59c90d60a9941eb0ca1ac0006e0da9285900079c2c592053ae246c108392fe0d85880079cf3ccb1a6046084ee58973614a3e09a1c6388594f013b2f82f015162b54d903d0367cadc8b1000f39e78e100f6e5439f22da4cc588000d22b029d712360841c97f06cbac0d8070ee1d035869000f39e799634c084309dc1341485600079c11d92053ae246c108392fe0d83480032c11c10847000f39e78b1102214225712360841c97f5a00d82a1313f21f0433990061fa143670641c034cb9646859060718661b2540e71d299a828bd0880000a8061e30cc3480079c78c1932342c8303883d9503a65f8740d3300560fe8f6999690f4064001e720d6487f191a160d96d61987107c00c74116232a7999157006001aaaa11d03d4ab966,
  0x88314000870fe7d4438003940c81900079cf3dc785871cc910088110a219ec2400ad2fada380026055c10243d63140000ab52028003c77242c5c893f71c2f40038f3cce39e30b1000f39e78166480b8161f20daf0d1fbc614af1d0b096000f39e785a0ae7c9c7391724e4cb184410a38c7114c51d31c25a030aa001ca336088000259da064001e73cf32c084ee00a08e2f82c861134028003cf02605c061a03732f82a8931340c91bd8701419471a3f6742959cb6d284028003ce79e184319f271c129c896772401d1ea3b3902581900046f3c0328a547e028003cd79cf3dcb47d3dc110f508110a00c50c2811d6a44300a0a6150ee145ae2084fcadd6ce6043406406c90c190610c61d0f900900c0ddf5ce8342c8c38b2813b29e3db3d1ea00c003ce06478c4edc64941c41900079af39e799615808c10d893b8e6c2947c8a4d9c4d0e31c4100358ce01406cd699e00c3140500079cf3c4e89e96a14424b23,
  0x348104003ce1b82145c85b3b4c909d0b9000764e4ce50a01850697d2662e5498b900080d4713a1b80002a8ce2412f82f013348154001d93e3398309ed2fa4dc6700010a294facaa0f650ee2855000f39e78167861603132478a954ed050956030d30550f821cfd1c9082178f1041000f35e730e03601c7f0f32c45042ab48418178209e20aa000429f50f496a63117242add198dc1ba3594dc572bad81b095b0aa001e73cf6d200c5e80a0aa39cee0ce38ae39c8b9308838e6d8780c01fd2f80a000f382d0550ae97c53055000f39e7da90aa772b882119c0e4e2b8e070e4575b9303601c2218d1c736c2f8e700005858bc3790f10240e39b731dd220174ae9867000792f2d981016a6f302400079cf3c05196046084439dc18a23a1400c34c120e2a3d09216e5f05e02a019261242ca2181c1089bc0280038f0b0e3900a1674c204433a57484902416400d2f91b2400ce120000c547a7142db8e064e4471b93,
  0x31223c3205c000f38a83114be19c2e00079cf3c29b9b3d814a3e01313438c9592a34c184e54f06921425585642c9c89d0ee52c154003cd79c091891d70a8154e2865094124b185e17c04c0b80c16c5ccba86a08676c1200079af3c29b9b0a51f04d0e31c413c429ec026054d306161c7280d807048588120004023714684f000f35e73c7082c48eb87c0a8154328e70bc2f80980c16d3a4ba86a11a13c5ccdc6d6170408105fe104003cd79e724282033953ec2e0b934c1855db6400e2346e8e700004c0bce90ee234038dd172001e788514a1ed01caa956030d34fa0bc50c25049982808ef25a1261952b0650002e473b0e39401c284ab0aa0327d055000f35e73cf0c6aedb200711a3741d3230181b0d30e700013c282ed954040409c41ba000428a50f680e554ab0193e82a80700c7205c80079aaec3b863036c382a80079cf3c290536ce625cd8938f91487192b1c44a820a791724802a88719d2f82f013,
  0x7240305887d7227d5c73a63c2e95d200a000f39e78164bcf0c58bc4790120278009bc03012050062e39c7b91726110950e31c45f82793a10221549a0c266090002164022141880079cc9101ba610ae95d210c0b61612f824000f3de3b92162e45c7120748e95d32030a12aca180c0c0178d300c000f39e7b960831f412055618e663e08773675d8907c2c202c3f19d112194d34fa062178431c99a4144ec1de0c402c003cd79cf3c0b3c2786e1c09817018e34ebb126192b81d00b0b81f94e3527923bde4347162f149f21240210c4317350a4d83280020c4450c2231883311005c000f3c059a6062178431c94061400580079e02c064ae4067284306f61a02c0012a1c67582a80079c14c2a1d7082001e6bce79f3782082410e154eb8540b86982f163392144282033953ec31abb312d900386411abb449015048001e6bce02605c0603a16d2b828a033942044305c3821783508d3b6dac218102e612990063,
  0x2080906f21f43c4641280043a86464024000f35e73c003c7900239c00e019cecbe2d2f6e7da5f3921141d8675b6044081972de138020000fa1aec4840044001e70030480881293f0640e02da034be214018000b0094e501b00e138b3825000f38113967804fe3e8380941259220304c16c560851033ec098173e07cc110000b0088e501b00e138b3822000f3aa539b03d1f0038e10480941905b15897c0981710a21e4f9140480002c06261c21cf64f002a030c98250000889f84a0920998306912604c0b9c42f67200803b0f5618120000b0c384e887b733c00acbe044001e696a580269b380c12600c058632c64fc4283840600c003ce9e0c904283840202c003ce016e59e038d27f1f40183806e129922032dc098560859f60540b9f03e600c000589ca02c429e9016001e7cbe0bc04cd300c000f39e787c72cf0023acd61d1f5c401302e064611e710a02c003ce74402813d100440941080b04815427bc7,
  0x2f8d8c0a8061025b8fb01184c090790f55051ec97025000a0d42940048001e734825c598b58af04400071d080120001702c062014003ce0096a43e89f13a51459068af6928b707102ac8cbd02a008001e700427f5ec1c16e3c68340a8100e00f8bd4b232e0a80bb237fe1c594004000f383706d00878c3184200ebac4f09d0f89280200079cf3c1c03605c7956817f27e8319186d02605c3017a31a2ed8a03c00e1927b2c20f8040e2004000f35e73cf082658ee0527366663e4521c64ac01da914d0a05088e368d9e2702225001093a9100a4fd2e8380b6030f1803000f383186204e78c0615064619e5d85100a094cb8430365bcb601500a0000b3c20ae100253c006e01404806947290b79180480140016002a47c7e0242c91149b96c2423f9120c829432c64ab6454359162b42922a55783700044c0c96c08636012224292325180240001381b03842c144a10259fb2f82b0ee4e809c0006732f2ec0b964,
  0xfa1f03d06971004c0b9e73900640300079cf3c018bd00c084100055a01001b83d102096145a910c10c301e301209cbd02a062f11c71e6722111c98030008f52006e0860010689675410c300095801c01290166455d98aa60545508b97aaf65bc0a8250007951b1c92c6ea41506774e5e86f81308600101ad8142100000570b48f41e80014c21501837000f39e79dc0080dc1dcbe0b416c0a81332c11c62c2800c582a7049062018004fb2c62c4f30580cc19de43c4a86120430e3b533941d80079cc5100bc43cc58c3000c06e000530854067d500ba0070e7c0f39e738010003ce79ee5a3e80304208242ad0056150dfac001220442b990080149207004b0a0508272f40a818a0c64716a5403d0d94d8b70fc55647c8aa9e006001e6bcf026018c59840c209c003ce41a0949fd7b4bf2a01f16e0d94d8cb815020d5c0b81b2f53a0abbff802cd48c825000f383184200ebac43025062c8ec706c04a0000282a,
  0x552e0bd013026000f5054020040003ce0ae1692f811000f3812820072044039ca02e4fd2638e0a8e45c98441c64983c34551c1fc79aeb00e0003186f0da7980bbc478cf20240e324c49c92a8d51c99c5d0170007a82a01902e0001603627e5fcf306e02605c3b80736a1ec3c1ea090f19e4007000f382b8530462581c93f4981641c38e0bed9dc88937268342203e1c665e508110361fce2011000f39e79dc0ae14c9fb8e722e4c220e324c751470f30962a975c9f0fe094000a111c3640a80079a534318425e66400388d3740400a9782f53a0da83c3921ea2d4cb6640400002e058858108000fe29852af749cba008063126710210070320005eb960a67aa3ecee
]

private def stream5 : List Nat :=
  List.flatten [stream5_0, stream5_1]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (1507, 0x200000007400000074000000, 0x0),
  (273, 0x120212, 0x10000),
  (506, 0xf071000030020000, 0x10000000000000000000000800000200000000),
  (554, 0x1004104, 0x80400000),
  (350, 0x40206, 0x1010000),
  (675, 0x400000004290, 0x100000000000),
  (223, 0x7420000024007000, 0x0),
  (234, 0x4c0000004000000, 0xa0000000),
  (248, 0x7420200000007000, 0x0),
  (190, 0x108000d004356, 0x1000000000000000000220000000010400),
  (183, 0x4003463883000000000, 0x320000),
  (25, 0xc000386, 0x200000000010c01),
  (227, 0x1a01400101084382, 0x80000000000),
  (245, 0x200000000000284, 0x2800000000000000),
  (249, 0x600000000000000, 0x10000000002010001),
  (265, 0x4000640004000000000, 0x2400000),
  (246, 0xa10400109080300, 0x1400000000010401),
  (47, 0x20000000d080386, 0x80002050c01),
  (131, 0x1a5160010d080304, 0x2404000002010401),
  (7, 0x20008000d080386, 0x2000000002050c01),
  (152, 0x2a0008000d080386, 0x2050c01),
  (28, 0x720108000d080386, 0xc00000002050c01),
  (17, 0x760008000d084386, 0x800000002010400),
  (155, 0x720108000d080386, 0x800000002050c01),
  (194, 0x200000001088300, 0x1400008000000000),
  (154, 0xe60008000d008386, 0x800000002040400),
  (173, 0x661108000c080286, 0x8000000002044401),
  (182, 0x2420000004000000, 0x2400000),
  (250, 0x1006, 0x480000000000),
  (284, 0x8080030080000000c00, 0x1200000000000020),
  (281, 0x10000b041b00006920000, 0x8209001200),
  (201, 0x1000006000d86, 0x600000000010201),
  (217, 0x8000d80, 0x2200080000010204),
  (285, 0x3000000052003000, 0x2000800000),
  (289, 0xb841008699000920, 0x600000000a30241),
  (316, 0x3002000010001142, 0x600000000010004),
  (307, 0x202100000c001dc2, 0x10000000000000000000000000000600080200010004),
  (233, 0x202100828f001dc2, 0x100000000010000000000000000006000800004b0225),
  (302, 0x800000000000950, 0x600000000000000),
  (312, 0x60086004820004c0, 0x400000),
  (330, 0x10000b041900006822000, 0x8229000200),
  (334, 0x40000000000000000000000001000006060da2, 0x2000000000200000000000000600000208010205),
  (336, 0x1001000006021d42, 0x600080208000004),
  (338, 0x3021000030021950, 0x1000000000000000000000060a000200000000),
  (374, 0x20280000200a0012, 0x1000000),
  (271, 0x40000000000000000000003021000006061dc2, 0x600000208410225),
  (247, 0x2000000000000cf0, 0x2000000000200000000000000200000000000005),
  (440, 0x900080000000d20, 0x200000000),
  (438, 0x800080000008d20, 0x600000200000000),
  (450, 0x800881000000d20, 0x400000200000000),
  (458, 0x5100510000000100, 0x10000000000011000),
  (461, 0x201b001809296000000, 0x80000020000),
  (299, 0x42100000, 0x102000000000),
  (192, 0x20e0000, 0x100000000000000000007),
  (19, 0x1000002000d80, 0x200000000010041),
  (159, 0x10000000045c0, 0x600080200000200),
  (163, 0x2000000000000de0, 0x200000000000001),
  (209, 0xa0210000030e1dc2, 0x600080008000004),
  (254, 0xa0210800030e1dc2, 0x60000020c010024),
  (191, 0x20210000030e1dc2, 0x60000000c014025),
  (255, 0x24210000010a0dc2, 0x10000000000000000000000000000200080208010000),
  (266, 0x24210000030e1dc2, 0x10000000000000000000000000000200080008010001),
  (268, 0x9021880100000900, 0x8200000000),
  (290, 0x4020000000a0442, 0x200000000000000),
  (303, 0x10000000045c0, 0x600080200000200),
  (333, 0xa02100828f005dc0, 0x100000000000000000000000000006000800004b0223),
  (337, 0xa0213001880004c0, 0x10000000000000000000000000000200000000010000),
  (389, 0xb02130060f0059c0, 0x100000000000000000000006000000000b0201),
  (487, 0x8001800100000940, 0x220008000000020),
  (503, 0xa001080100004dc0, 0x600000200000020),
  (510, 0xa001080102064dc0, 0x600004000010020),
  (264, 0x10000b0319000468e5dc0, 0x200008201008223),
  (172, 0xa0016080930e4dc0, 0x600000040000025),
  (167, 0xa0010000000045c0, 0x200080200000020),
  (175, 0xa4010000920e4dc0, 0x10002000000000000000000000000200000000010024),
  (197, 0x1000024030000930e4dc0, 0x2000000000000000000000000200000248010027),
  (139, 0x8000d000000, 0x2200000202000000),
  (206, 0x8000c089100, 0x600008212010000),
  (262, 0xb071000000520000, 0x10000000000000000000000800000200000000),
  (148, 0x1000000011400000, 0x220000000000000),
  (215, 0x4420000, 0xc00000000000000000000000),
  (151, 0x0, 0x10000000000000000100000000000f02070801),
  (135, 0x10000b021300088301006, 0x800003000008800),
  (12, 0x880000000786, 0x200008200010801),
  (119, 0x202000200000000, 0x10000000000030201),
  (150, 0x4000000000000001c00000, 0x800200000000008200000000),
  (170, 0x18a0101c29a000920, 0x20000000000000080000402e00000410040),
  (92, 0x1000000010000, 0x41),
  (117, 0x820088000c004206, 0x240020000),
  (208, 0x800198000c001104, 0x1000000000000000000000404200010000),
  (23, 0x200000000000ce0, 0x1),
  (69, 0x8200800000000c40, 0x400208000000000),
  (211, 0x40000000000000000000000000818002044dc0, 0x300010001),
  (222, 0x1600100000850, 0x404000000000000),
  (239, 0x3000300600000000, 0x40000000000050022004),
  (257, 0x213000200000000, 0x800010000080000000000000000000000100130201),
  (258, 0x2000300800003000, 0x400000000000000),
  (178, 0x4400cc2, 0x0),
  (27, 0x2000000000002e6, 0x801),
  (127, 0x10000c011000080300000, 0x90200b00000c000),
  (37, 0x30020000, 0x880000000000000),
  (0, 0x201000000000580, 0x1),
  (1, 0x200000004000580, 0x1000000010001),
  (13, 0x200000002060000, 0x801000000000000),
  (14, 0x200000000000580, 0x1000000010001),
  (143, 0x100010000, 0x51),
  (51, 0x6600000002000c40, 0x80404000200),
  (21, 0x4000000000000000000000000000000000000000000000, 0x0),
  (29, 0xe0006, 0x0),
  (30, 0x1a0012, 0x0),
  (39, 0x200a2002, 0x0),
  (40, 0x2c0024, 0x0),
  (42, 0x10c0104, 0x0),
  (44, 0x8180810, 0x0),
  (46, 0x40184010, 0x0),
  (50, 0x8280820, 0x0),
  (52, 0x20282020, 0x0),
  (56, 0x9080900, 0x0),
  (57, 0x41084100, 0x0),
  (62, 0x60086000, 0x0),
  (65, 0xe00000006, 0x0),
  (75, 0x600000206, 0x0),
  (76, 0x1a00000012, 0x0),
  (113, 0x200a00002002, 0x0),
  (114, 0x1200000212, 0x0),
  (115, 0x4200000442, 0x0),
  (116, 0x200000602, 0x0),
  (118, 0x200200002402, 0x0),
  (120, 0x2c00000024, 0x0),
  (129, 0x10c00000104, 0x0),
  (137, 0x8400000284, 0x0),
  (138, 0x800400008204, 0x0),
  (142, 0x81800000810, 0x0),
  (144, 0x401800004010, 0x0),
  (145, 0x82800000820, 0x0),
  (147, 0x202800002020, 0x0),
  (153, 0x90800000900, 0x0),
  (161, 0x410800004100, 0x0),
  (162, 0x600800006000, 0x0),
  (166, 0x401000004210, 0x0),
  (179, 0x801000008210, 0x0),
  (180, 0xa0000004a0, 0x0),
  (181, 0x82000000c20, 0x0),
  (186, 0x202000002420, 0x0),
  (187, 0xc0000004c0, 0x0),
  (189, 0x84000000c40, 0x0),
  (198, 0x8000000680, 0x0),
  (204, 0x408000004280, 0x0),
  (207, 0xe000000000006, 0x0),
  (210, 0x1a000000000012, 0x0),
  (212, 0x200a000000002002, 0x0),
  (214, 0x2c000000000024, 0x0),
  (216, 0x10c000000000104, 0x0),
  (218, 0x818000000000810, 0x0),
  (228, 0x4018000000004010, 0x0),
  (229, 0x828000000000820, 0x0),
  (235, 0x2028000000002020, 0x0),
  (236, 0x908000000000900, 0x0),
  (252, 0x4108000000004100, 0x0),
  (260, 0x6008000000006000, 0x0),
  (267, 0x602060000, 0x0),
  (269, 0x1202120000, 0x0),
  (270, 0x4204420000, 0x0),
  (282, 0x206020000, 0x0),
  (283, 0x200224020000, 0x0),
  (287, 0x8402840000, 0x0),
  (291, 0x800482040000, 0x0),
  (296, 0x401042100000, 0x0),
  (300, 0x801082100000, 0x0),
  (305, 0xa004a00000, 0x0),
  (308, 0x8200c200000, 0x0),
  (311, 0x202024200000, 0x0),
  (314, 0xc004c00000, 0x0),
  (315, 0x8400c400000, 0x0),
  (318, 0x8006800000, 0x0),
  (322, 0x408042800000, 0x0),
  (323, 0x206000600000000, 0x0),
  (324, 0x212001200000000, 0x0),
  (325, 0x442004200000000, 0x0),
  (326, 0x602000200000000, 0x0),
  (327, 0x2402200200000000, 0x0),
  (331, 0x284008400000000, 0x0),
  (332, 0x8204800400000000, 0x0),
  (335, 0x4210401000000000, 0x0),
  (340, 0x8210801000000000, 0x0),
  (343, 0x4a000a000000000, 0x0),
  (344, 0xc20082000000000, 0x0),
  (345, 0x2420202000000000, 0x0),
  (347, 0x4c000c000000000, 0x0),
  (349, 0xc40084000000000, 0x0),
  (352, 0x680008000000000, 0x0),
  (354, 0x4280408000000000, 0x0),
  (357, 0x2060000000600000000, 0x0),
  (359, 0x4420000004200000000, 0x0),
  (364, 0x2840000008400000000, 0x0),
  (367, 0x82040000800400000000, 0x0),
  (368, 0x4a0000000a000000000, 0x0),
  (369, 0xc200000082000000000, 0x0),
  (373, 0x24200000202000000000, 0x0),
  (376, 0x4c0000000c000000000, 0x0),
  (380, 0xc400000084000000000, 0x0),
  (381, 0x6800000008000000000, 0x0),
  (383, 0x42800000408000000000, 0x0),
  (385, 0xa000a0002, 0x0),
  (386, 0x202020202, 0x0),
  (388, 0x204020402, 0x0),
  (390, 0xc000c0004, 0x0),
  (391, 0x402040204, 0x0),
  (392, 0x10801080100, 0x0),
  (393, 0x80808080800, 0x0),
  (395, 0x400840084000, 0x0),
  (397, 0x1002100210, 0x0),
  (398, 0x4004400440, 0x0),
  (400, 0x8002800280, 0x0),
  (401, 0x6000600, 0x0),
  (403, 0x400042004200, 0x0),
  (404, 0x800082008200, 0x0),
  (405, 0x8000c000c00, 0x0),
  (406, 0x200024002400, 0x0),
  (407, 0xa0000000a0002, 0x0),
  (409, 0xc0000000c0004, 0x0),
  (410, 0x18000000180010, 0x0),
  (411, 0x28000000280020, 0x0),
  (412, 0x108000001080100, 0x0),
  (414, 0x808000008080800, 0x0),
  (417, 0x2008000020082000, 0x0),
  (418, 0x4008000040084000, 0x0),
  (422, 0x202000200000202, 0x0),
  (423, 0x402000200000402, 0x0),
  (424, 0xc000c00000004, 0x0),
  (425, 0x204000400000204, 0x0),
  (426, 0x18001800000010, 0x0),
  (427, 0x108010800000100, 0x0),
  (429, 0x808080800000800, 0x0),
  (430, 0x2008200800002000, 0x0),
  (431, 0x210001000000210, 0x0),
  (432, 0x440004000000440, 0x0),
  (434, 0x480008000000480, 0x0),
  (437, 0x600000000000600, 0x0),
  (439, 0x4200400000004200, 0x0),
  (442, 0x8200800000008200, 0x0),
  (443, 0xc00080000000c00, 0x0),
  (444, 0x2400200000002400, 0x0),
  (445, 0x202000202020000, 0x0),
  (446, 0x204000402040000, 0x0),
  (447, 0x420002004200000, 0x0),
  (449, 0x440004004400000, 0x0),
  (452, 0x280008002800000, 0x0),
  (453, 0x480008004800000, 0x0),
  (454, 0x600000006000000, 0x0),
  (456, 0x4200400042000000, 0x0),
  (457, 0x8200800082000000, 0x0),
  (459, 0xc0008000c000000, 0x0),
  (460, 0x2400200024000000, 0x0),
  (462, 0x2020202000200000000, 0x0),
  (463, 0x4020402000200000000, 0x0),
  (464, 0x2040204000400000000, 0x0),
  (465, 0x4200420002000000000, 0x0),
  (466, 0x4400440004000000000, 0x0),
  (467, 0x2800280008000000000, 0x0),
  (468, 0x4800480008000000000, 0x0),
  (469, 0x6000600000000000000, 0x0),
  (472, 0x42004200400000000000, 0x0),
  (476, 0xc000c00080000000000, 0x0),
  (478, 0x24002400200000000000, 0x0),
  (479, 0x8000800080000, 0x0),
  (483, 0x200000002000200, 0x0),
  (484, 0x400000004000400, 0x0),
  (485, 0x8000000000000000000000000000000000000000000000, 0x8000010000),
  (489, 0x206000006000d00, 0x100010000),
  (130, 0xca11000006006d20, 0x100200000000000000000004040001000102c1),
  (263, 0x6008000000000000, 0x81400000),
  (304, 0x4a0000008b000d40, 0x402000000020080),
  (494, 0x2000000000003000, 0x400888000000000),
  (502, 0x4001e081000000000000, 0x10000000000000000000000000c00000000000),
  (171, 0x80006000d40, 0x800100010000),
  (104, 0x8a00000006000d40, 0x400000100010080),
  (177, 0x3002000200000000, 0x88000000000),
  (67, 0x10081008100000000, 0x2000000000000000000000000000000000000),
  (176, 0x10000000000000000000000000000000000000100000000, 0x400000000000000000000000008000010000),
  (188, 0x1000106000000, 0x400000000000000000000080000000010000),
  (49, 0x2008280808006000000, 0x0),
  (134, 0x200000002060000, 0x4800000000000000),
  (71, 0x10281000002800000, 0x20000000000000000000000000000000000000000000201),
  (205, 0xe00c200498003800000, 0x800000000),
  (220, 0x9800000000008800, 0x400000044000080),
  (64, 0x2060000, 0x80100000000),
  (84, 0x600000000000000, 0x10000000004010201),
  (91, 0x830e0000, 0x4000000000000000000244),
  (48, 0x280000042840000, 0x400000000000000),
  (9, 0x201000002000d00, 0x400000000000000000000000000000010285),
  (11, 0x80000000c00, 0x400600000200),
  (10, 0x2008280c00002040000, 0x400000000080000),
  (4, 0x280000002040000, 0x400000080020000),
  (8, 0x606000000, 0x10000000000030201),
  (33, 0x2004200400600000000, 0x40020000),
  (35, 0x20017001000000000000, 0x50000000),
  (3, 0x281000102060004, 0x4400000200010001),
  (58, 0x4281400102000900, 0x400000000000000000000404000200010201),
  (54, 0x200000082040000, 0x4400000000000000),
  (60, 0x4081000100000000, 0x80200000000),
  (63, 0x204000083040104, 0x400000000000000),
  (66, 0x6081400100000000, 0x80000000000),
  (2, 0x201000006040d04, 0x400000000000000000000400000000010281),
  (5, 0x205000006000d00, 0x400000000000000000000480080000010281),
  (32, 0x4280000002000000, 0x80020000),
  (20, 0x4000000000104, 0x8400000000000000),
  (36, 0x828500000e020800, 0x400000000000000000004000080000050281),
  (6, 0x828500000e000d04, 0x400000000000000000004400080000050281),
  (16, 0x4280000000000000, 0x80200000000),
  (15, 0xc20410028f000d04, 0x400088100030280),
  (18, 0xc000c00, 0x40070200)
]

private def stream6_0 : List Nat := [
  0x522404730db2af5b616c4147042c188001b63d5368db000dc81a8310220880c81d450e98ac9605230b6208e647042d7d0006e6be9474d91ce5b4b50174dc000050e720406a2a1011cc9b8738000220640ea9186205d7d000bc8ce9b633d6decf9b82f8488001b92d31541ac55000672ceef633d15a001b934007f031a0d509a61bd4430302e556f2de70fa1c50ec2a2563817d0aa15a910550006e71ba2e8ac15e8def38006e722d472fc0320449b3a34d0994665500001ba69cd3000dc9b9dee0a6149a04bb36103203609683758f307006d82036d9997e0ca300980e8c0d0e8678c0001b904066b80569e090d41bd4430338c0400bc362ab796a80958c04ad752e926c3f173c600004d495a5f256002f52a465a0640d5e5bca000388738bb79ea832daa0001b8b726e61f2771b0b7a09c0c81129a55dd1c36072887035e7c100004a07344381800602c0981b03d8e9dd80f04dd63e617c38338b3ece704602,
  0xe33d8730e6000dc8a034206e0d93693e4dcd891d5ceb44d900d2bb0aa164e7d958d219c28b28afac9d913245f400181bf22d61851f40b818dd9e5b670e2da0e79cf000dc88390447e8f86fa3e0001802c3f24dc001b9d980ac148e233b6709b4003720bb7340d2bc0c0161f923a000dcae319d034aec2ebb3b308e0003727641f04e19d558638390db9ed5980d4753d80c8735390a6159bd9c80b039c003730556567b854378722f68610c4d00be22a818172a5a8e88a0dc810fa41e33903a0b258398003716845001b83627c794f45216c4069b404c0202a86dd390bc14c2b1716f765c300db000dc5b9cf758871c2db642e2d9c3034045b03222bee1b60007b0fa41482c670aa000dc5b937371378afb37abab80414a8dc041e03e460c0f3bac714dc1380d691f33cc1c02f83a670102030ad85cd005540c79d37c4c3410fac0c1886b0dea380cd6d85b01e360e115c8e8188000629b8318685f4c226c8e7,
  0xb9927e53b7a913142b00e619cbeb03dce45239d9ea3a034e9a3a9c10120002d057b52be8003726e6cf6e722903416e3adbdb2a0de3d06350a8d5f90b287c8e8800327bc8e8000ec7ba80d040b21640021f100204f7501a5f410494920c24148e8003716e4dcc153422760dc1b13e38ed893723a6c97391481a74caece09cf8d219c28b28afac9d913241ce001d907c139718c699e0e436e7b5660351d4f603219c1582cac7390150670006e4dcecacf70a8fc8e40610c45f10d2290b8d014740c06f52e229021f483d6f0ce25882c670006e4dcdb70e7678be8732ac80c1682c0574dd18936ba607010ce09c80a4ce19d8e6000dcd9ed727f6069d34753821582933bb28ce2030000c818cb5ba6000dc95dd660b35499e8006e639936837086a382f05bb2b6842a8e6000dc9b9a6e0b81751d475b9d689472bb06ccf99ec700640d0730563916502a0e600039acab821cc0004a0813bccf80047432ccf400073,
  0x6e6524c90400e4711bd86a0c05c4a28008856002b4b91cc001b9373012d85b4b636b4d49a5b4366ccb98eb0d68ade9828e660927e53d6e2fd28dc4c500ae159a347e8fe19412c75912e3dcd9927d8d29f8b48012001b88e60525e8b21450440858702605510e44a3a300274428986d063d890748bea82f203a6d656188366adad90730006e71e4f3a8e7548e8003716b4cd98c345b78565eab4d81c39997b3088cc6598852ad0c699931b300fa8bd000b684f81bb2f28008ade3d50a4cc0b20006e60260734504408473c8961c09a2847951d5bc1b83690ee19a330f3d0f95a41896941f4c71450015789f0371ce0001882a82b7f47302604e516ff83a0f0518c018104acc8acbd565ecc1988e6000dceda13e68ccbc673cec082144c078b04601a5074664d262fe07662144bedc704a184be0e6000dccee5d70f015d7d1802f57b99933119c001b8be926e0c4003726e75699a83101206c0e00700859251b04,
  0xacee3c071922921c82037b390161880006e50ccee84c3901602a224afa179c7800620c19880006e22283c4ba3b65261980e6cc001b9b3d01d0fcbbdcd0a827588310000648d107667a001b8dcd0f81da1799239053c0704c8a2775880000ae159835b70c32ca5a0665840004e4abb9b0fce2000b781482c8562f45661d84308ed6c0723a1161e0451c410b1eceb43c2f40013fc46070712d033c0b0cece4338388001b99db72a701ae8546be721b00493b09fc003726e6025452b16e80ba67159346082dec4d0ce7119e33b6706d0e4038474001b96074441f0e20006e4dcc0680c5762744e07c3885e8451db8a2114073952e6700ec8540c8225614910b65e8003716e511acfa246781619db383900e13686a0c05c4e20006e2dccbd14501c52e28bbe060774a7a7f098710e40600a884cbc0672f4001b89920ec1ca7b14f08e514a28006e2dceaf04728a0380845152a7743904c6f6710350602e25e800371,
  0x1088d42e86887f67d9100e0fa525f439b0806ccda3240ce14672a22000dc54e9e403a13d47b9b000dc5b939b7bac88075ca2926499e8640841d839818b52175f4a220801f552820578a3e3d84f444000d99b40a219e513e90015f21f8648c8f740037171e524c933d0841d839b07b520621fb9b0017902b057afec1adb8612024040008b6cc6e0003717362504f0847baf31f414932419a22042202061f28988f67582787d5226e01005d5212442385195a4fc808006e4af01029008e1009fbe936cf942ebe50012c6349ed77efa4001b67c0f88794ac7ca001b997787f58c2a04336cf81f2c118f60c027c8251e4048120020200074be07c4dadf0000893045f28006e60400900e77d0ccbbc3fac64fc2a5cd8c80c0db0668f6d3a33bdd000dc5b937371e64958b3d2921d839c44084c1c0c17787f58c2a0439546d9ec3e08930f9cd80002003983c5171e001b8b6201a030e2366584c4029059b9a1f04ec2f,
  0xf46440008b0f0639880000520b813c957cd5709cb2f88612afe954bea3381f0749965e8003716e65e98802805a0ae079422920c18732463cf54b2c4d870bfdd19846505d8cab12622c9abdd7c0da5d8003738f755230bfb2ecc7d93176000dcd878522eec19933283066104abd5000dc9b9b5a65d0f546bd5bc755e1d8096c8cbef136503ccc4294000a6cc8b29800da1e2205a05a4275880006e4dcc1482e04f5722182bbc66c0a0557bfb0fc25dd62a8110bd0006e2dc9b9b4b69801000805adcc1253aba93e398173352f40a1881b8202888290597d027042235538250808006e2dc9f4192292ac6673e908468dbd8200b0fb03e5555f4ef59e1b4676ce1f400085e774e404c70efb0003720e41c51acba6795559dbbd0cece0da3e90000400900e71f0ceb1bbe53e4fc1847b7d0160e4338064ceceeb3c0f97f9f40006e4dcd09b7b0c8234bc2350cecf0e433b670fa0003716e49f98357f0c08884a09e,
  0x5280c0c98006e20680e94f2760c0bd0006e2c700900e866ef8a597a99c2163da9406052c0017a0f01f231218b9ac7d9e01a63c9b59f51a71f5f43217a000dc9b9a38020636e319d1381ca42b070bc06abc28e2f00d8320542ec229148db3d0180191c32f4000f83686ced90e1a6d670cf05690420f7792a0df2ec001b89372812d8aa020034712bcdcd0f8515d918d1141c8edcf608ae56ca1c80c65140019d3461e0aa0006e2040071428660c06747b035738a4058064720a00003897354c87c19c001b980502c079b0b696c6c35a933665cc8d8eb452ec0846756d2cb0e02e15ead0184b4c400c8502e5d9d0e968844888312058001917f71883a59f280001b8b7268c3381402d05703ca134762209d920520a2d28dd99189064cca87a125682df98e7c8205149a50b6ca2beb2619c001b8de32f4645a53112804f8b213909011d979370757f4aa0ce7b41d0f98ce000d1da4311000dc58819131e210cb18e,
  0x76614a671777d01f1d1cbdc00048003716e4dea519376096fcce81f370500423e82ee001b8b73bc81582b8650cc5f53f3067641cd9e8182aa9f18387d0baf950dc7b0a32b41a02051e5640055f87e0c021c7b2a8074a5a220a4565f407c97b81ca5800b7ebfc4205e7d95f42a159000dc5b9de40ac19607d5f87ea193f17760c0c031bb267a1cd681b677ef8208c4520452c00353020048073beabf0ce1f8302ab1eca587c8c56a5113550a4d59f433e0240014cdbf108554003716e41582ba86aa8af13f3dd60ca423338f4f8ec8423e23be100a58001ccd49a299268cd2988940000dc5960e619c5265b1923461080d01d67a710d13060f81c9d98560a4fb1bd85819c0000800eabf0ce1f83019c5023d81a0af738670006e4dcede3b30ac148bf36966a514acc3b08e0391d078b8c63626cce51c6740e945000dc5b937328ad88a594906c64caa815b9a1f04eaac33a1780ea8e28a001b897a2a933842c7b,
  0xf01f02d2fa8c4cf13686a0c15f6dede10c80d8422bf0fa1e8f2940000dc5b93730345203c07c8ccaedd985a0aa71ecabefb445e02e97a0ce59c1b1241d8514a587d32d62c42145000778f28840f4658a58002961cc3e94528a0010220c248490002ce9ee1c4a58006e48e15618d138ec8391482b252c451ef59cda02f052b7a5d9b38456c87b0e184c290002348582b20006dcf6ace0d8f29e86d00cacb85d6c8721b3851296001b98560aeb5916c69b306ed6705c0c22294721a454131ee4451545200037126e508180452aa1e03e140296522e70320b4160e4140000dc5b997a8cc06ae6dc47661542d084b305e2d105d0ce59cda04c5ac1f4cb07328a3b10620424852c003f3418834688cb4ca514003716e4dcc2bc7c26e5095e066060068bc3090aa500003716c2d49a28ce68cd2988c0f26e4f8738380411ecaa020000634c907819c001b8b7228a0a09b9b8280339b4b35024648a4ab108452caca22,
  0xa185d99db1f670c78e41e8068500000781137190d85c290001b9140578160301bb280001b91480f0229882ac2801cc2e85c5f5736bedbd0a86ed680f57b40d2af83637ef787b9004ca500001768cc6ec921481ea3dcbc265200346e685525cfbd069480002544a07332c5e0001482ee0002a0580a284ebe8672ec000301245ac3dc1903441e8288012eb9a5200037231aab02e57db7a150ddace0c03d4389409ec500003726e61f04e89c764a28ce98e5581c82e85c2b33dabedbd3781807a9400ac148e437b4341304541a3d83ec229245ca4cc9980038ab396b0681141323246588a3e90520f194500003716e4dcdb114013a26042c7b3c4c00a281a2901e03ea9d3201d3039c7a1a3d51ac628223c41b1372840c0788006e2dc9b9a38b7e63156074c0e71c2e05d1eb6f51a8361e29947b9251e0804a40001d23b0920f50004007aa054183c4788006e2dc9b9dcd342ecc3e9c7558174a2800280514cedce,
  0x376b38300f51148a96b22d0651147d0fb41483c650ca000dcddf0d118471ce28280a8162bec7c0ce308003716e43081414208a0c0aa8785625d8d11bb0c03d4789780fa4cc923e31f697c5fa6276278c423074cc4a8610006e430845078b8c8e02e85c5775f6de854376b41670601eaf681a178abe4cdef03637e30800372344ac4bb01a3761807a8f12f04cc923e31f697c5f8c24c4839043b17b4b402e92eb409a03e8c20004007ba65266001671922ee1c47da2d88a3c400371abc4eaae0361b6001b8b720f8271d9072b8c565671bb38a2282e0f55635f43230708b592af82806c36dfbcae294344003716e4c70073be1e20a09b94208a0c0aac7b0f81e0bb0be766158296074507218f978064c78f40be000714dd8f50c173a329242ee3dcbc2651a22f8ff0be000dc5b98f1b704f8999401302163d9e2600f681a17828a1807ad64abea0b0383637ef787b9004ca3c400140638ecc2b052c0e5e0a433c,
  0x2800c99c1c20c8156d4866672a41ee03fab05000014005075c3eb080b6198da140000dcede9c10cc154e41400005007abbf0645667b92e39015c9700059c3c8a00006e71a4f02c99ee6ece40840c8199ec30751cf70214af25c001b98491ea5e17d1c20c8156d4866520a38271230007b16b3bf0b0b387a8006e2dc83b0721387b1c3bf72b33dca79bb390b382b88a6f6ac5ee4ae1e2000650f166a716cc3f50b056428828650ec593b243846e8190343e478cbc36e1083caf6a1a0f0224d9cba37a19d0d8f51f64a474a6724c4d1010ca000b6d731231ea001b92b13453f1720fb2529ac790006e43c42a0580a2565943b164ec92ca9c23740a0190341ea78cf90842f086a521773663ec2ea67290ac52f92a1e2001b91bb0c03d47888a0f0b3ae31780baaed681332483c87d8d11e2001b91a25623c4bc1332483ec7925f4c4345d89e33e4210192674124a822b071e200018034412344000760e45667b1c5,
  0x46b736f20611d24cc27078116ab0eb4aa07071c2e28e7bc0d8df812000dcae02b187c48c650f4522824270d0410138000e97b8b75b59255c23a40043e2664087a209194001b9154184ecc2b0521957fae6978678ced9c0f1390565df8f21121e10daac0bc308003730680c27b36077ed7cf10841e211ddf0386b6d74d99c00bd0bc273080f11898387a1f6f6688ae41d23c40012a242800ff0fb1f6001b93732a8aecf78240343c43c14885ea14788006e4dcd589e8246d6dae9c09743c43d0674363c4003712845301b1230000a25d1b40f41790d8f10001f03b0721393d8ac9c8064ce0f633b08acf14c8ad20841eef2541be32800371184c88650470863c49707811422c9194f281654dd02824c7657d03238430800178112b39840580a33650d1001e8b91019311d2499331260001542a2d02800001c0492467747a9783b2bea54123000dc9589a22464b8bc2fa2807c8191c20c61556812e000ec6349bb,
  0x9c0cb2d02d368014e0628760d661a087690a1742e010524aa84a9da06ca043197983e2a97e10a2308e4788006e4dcc5f4163937b8193380742b6fecc12064106985a0b0931448720ed3d8650006e4dccd80be3920e81ddfd98216143852c0b7b8610000ac15d43ce00a22f80037105209ec71376840806105017c1e04508b3b6080003726e77582c85a5a60ecf9dee6801460627a816174699081a85ed7aa45028371e50c2000dc9b9c950a004011bcc09c79e638575f4726f704b681566061a481709c69908b6437c8725917c001b93730720ec00ad1b32e4c2bce06801460627a38d02c2e8d38b0138003726e61f04e3d0820a4effa985861ca9103b114564ed1c9bdc15c2b340b453dd16abe81819544bee92a14222cd78467196e0fa4164881000069600c0b00001240409343002004003716e4dcc0b49f5755b9824a394e0807301266a06c0e0be19c36c6109d1311ec428745f581c1a0306007082a854,
  0x17c2ed981e40007883bbae1617d287bdc148788006e2dc9b9d99bc81582b8be50ec19698840a21504a0396da71cabb6f032052f89791a606a2c9a10ba1f6d00f10002703e0c27a032a2b0f1baf7f4793380744048c5ee15a32800340818d0490918b3e49429817026a1d834290de1d83012e33423554131bbd768849180003806d2482620008541f03acd40b01f8d8aa99bb7a212f517c0fa25c0008c12502e4849080006521644ced60ec18f381d0e00d944a920de49400010242a90cd4170ec2544685350f0a437860554aa00c921000dc88541f03a55dce8e049637c90a1c0a7135832aa12a484000730e4e7d830535575a0320605db6c0859210000e0183352aecdc0a45b215214c71ec0e44600041f76a3806d2f94963e07e0df5ce9b07b10a000ce59d34067903122341202002cccd0bc8189be5680220755219e9d005c4ac29be214db7b6d1e40001c83b06855ecc8140323c5be06e1e2001b9373,
  0xb0b0b9d20719160500bcbe98a17c003726e67320c828547638454c485d22d23a4b21c29c572464876b4700da8f429c005ee681031a09210f079c2012597a2518e353020c18a35399a24840012583214c970950e6428cb2a603a4940010a02f16cab5d654e06606ba52140008501d214001b9373aca731524470560756890a28d4e552b075a51883d038a2255c950f65c04b800013214e8cabaa76100e037a7a2140001328760c1bc4a8736116700c81d0c6a9acac0d060e96eb125000486ff88b97a2518e353020c1a68d39242001b8b726e64866d8532b88703007388ea855208a0e309cf44f63d9176eb0df26c90d7d8ac2420001328760c1bc4a87331caaa0681974448400373b33790555d79a0189be5680220640ed6a72655d52118be27cdb78446da14d439c10c62a8003716e40e41a6032af75af70f2680572060610c4d04af3fb44804c3307897a460d20aa84699c7c0fc4202a8000950e625110918,
  0xa2ade060718173dc69c581700004e07c154e80100a390ac18295eebf7814100006e428c098175a77f6678570b0fdaccb380742b85c40b15b031a00a300034c825de4a837c5c0006797b93685206ec1aac8ae000dc82683b02f6666b8560aec1a705f00ecd020640b7dc34c824285ea34851a5212af7d4b08d03a668518000be36eaf01009a106449e71540000e81181c6780b85f000dc5b902939b0409bdfd0e41341c83b2b3664ed0560af7b95bcf757c8b5a008a03b0311540b7dc1986990688aa497a8fa1ff52a4a85023237e12cd74ea3345c1f9040001b8b726e6082b28ca1e3158d80aa6700ec1d1015a648456a356801ac2fc0c0f0d04f384001221053d3960d04c3e86f6100440c9a08a91ea0180900008c09d8714e0020c809a72c1a7187d0120000b8090a64289707d0120002d0106d202614b0682600c3107d0df2fd6bb080d206606d9574a024001dcb3e17c7928760c0e0378a7116210f3d81,
  0xcd16984055022066cabfd012001b9373bdc015a00520a30318340b128254398d33a02a820ad33a815c1d1c9154001b8b7219abeb03ad3452c182687dabc0440cc0e29205c1ed9574c155decd58b433400371bdc14828db760c250399d00820f6ac93bac60fc0e817b333ac668006e2dc814937170beb03ad34520e41dd993e61983285092a08c098179aef31ca4e26801f43d3a3818af9703ee1ec99c650006e2dc9b9dee68014828c0c2df02c699081a82a9699e70b415c302f43936cad890e1589605c0006e20ec2696fb3218a2cda20aa19acb03d3a01cd5ba2d0e22a8003721700a44f8aa5f4b4d1203b073664f98f2bc902869c0bbe3031b7b766da27c00372bdcd002940c60d02c398d3208352145db4a82904faf40b4174792d3b624544f8006e2dc85508b10829d4e294b0ae90398716440517d6072b25ed14ad34481702e84d8b125869b40817030550006e24dd499dc077664ed0560af7b839b40,
  0x7400700d872acd47e44cf61e55786d8363d01306685e0a75e1bd8600c565c668006e2dceb31de58871c792d410816cb886045adec3230708cfe622c6d1f481d0592c19a00297531a60080003716e536c03b3571375404cdf13a2144c3cec08fa8118240fa08066e0304e098693035371586d539c008a11a8530ca5780480051e1bc6d338074404a3419b521aecc037070c22620190233162a9631b4001b99f3ba60c03137c3828980cc7a1b40017d60751e348003726e627cd82fac0ed09478aa0760e6cc9f3194134625fc0aaf2aca814904334003716e4d00288238185bdf70612d7358793084500440cc11810ff47f2e241681c620c4000a1cab8540285e4650006e2536f304d53a79008819a7b038babfdac24fdb035bb2a0fdaed996bed02063ee87d0207a0fe40e2a80037192a0a49cdf526e0e84f8006e21d0bc18f022080003720132ec1334204027c3c0ca19a2a97d6075a68a58304d0761f6cc9f3,
  0x22a001b94501b43fc988780faece9711557607012178b9c8d6f40da0003fc3c07d22a4d80e131a68250988002f04c49b024b9c496cc3be086056cac7a8ee4d8003726e77368fd8b2423c8e3884abd5a49286832c0d9a12bc7dea8a438716c51a5b21cf26c001b953256c6b69a82426200011813344454003721b43fd9a81c0361e08abb35764c4125692d981c2b26e0a44b82c33c0707219db381b40002985ea5a86e9787a26200303a6d6784b8003731fe45490824b9c494e3bbe086056cac7a8ee4540026e0c01aab59250017368fbb4242001b8b7202d5781b836b30778a58842157341251a5781813715f22a0003406b7de8b551071214001b92ac33a092e6d1f1e43fc000201b4001d90cd0417619a81c0363684807b1263fc668003e2ee1df51f1201c80a9968e82400018d33a1c8124f6acc3fc00372abce341bb6811a1ecf52ac8ea14db13676c96342b26db50cf06d0006e42704e87c040ab0c699d,
  0xdc9b98950e6252759c93a00fc259d425c001b92be34815c3005ab656c57a0d61589608a8006e205c11942858f381eccb694d25a0051818ae6058711a66a22f0735f43680009d0f8270e699e0e405ccd0cd000dc5b9009bc528dc482a05850c668daa56266973b366a0700dabb048456d46070da1b0b3099000cf08a8961041d2c19150000a87fdce24a4566e1210de1b6b492e0a40e19d9c8670454000530bc86c908001121eae91a3a58d4a46915000dceec13122a4d99a81c2f16a2f21012422641214538e0dc1c3be086b54f9015b2a199bfc7ab422640051a24b372b905d28a0004c8923dc7c81c0990004059c101000dce955341286b41253710f4e0e3d1ab4b370341360004540dc7d22a001b93731fe1f48a9310385e11a5e4242092e706e6f84c4003716e6e26e6921a3e6b4e38f20381a2b493b7ded0a43c0b6c5031b23766d6d9cf73682420029a536128090d6931000368119150366b699888,
  0x818255a0bdf1f03f07ea10064e1080cc70dec21d43fe1c492d25248156308003726e6308d80a368428c003726e627466dfd003745e8026065392915f8068a60e48f2114e4d449a4b3819c8c0b8000dc9b982904e334d8346684368274891704b89b2fac0e34c98bce10b37f020080fb0b0bcdd68c56a6fe06474c1402db4052303026de6076fb9484118103f876ae24167e06404e00009e6dc8928c4b82803abea2e0000170470b1e75d622a142f704e0a22e15c88a09c0009b2fa1a77dc8a8006e37b81481628cd02f9851286042065766072f42740b11531c840d31a84542bd59be412c270006e2dc8a18da9124b89b2fac0e34c98bce10a020a142c2f20f6d0ad2b521914d0660a004548a9009a36800372bae8a426931262001b9373817031bb0ad670726f8ded6de4d800489bdf16033065794154b6ac0010052cb05d1085f01ed8a8d2740389310017b814b40be6146065768164b8840d31a937c8a92e,
  0xbac050790b80dc18a35d71ae0460319a8542874388af000dc8b6a290ca2e00037254830839a1d15e001b9373360d0852136c0e3497d0d360c2bc5c3ceb52021e50a40002be6d3cec080203e979858152eb5fc8c8a1c2486609ac2008bc61880ec5c000002c326dc589c8cd5e50a401005098d222ae2bc005ee0a214abb28760c1cc4a1d09d6106ccd5907e2900001702608de33cc79c2e27245b04d15984aa3114690f3095c067ce639562030b835de70e23687024b15829057daa12a001b9373bdc1cc4a8013613bace34002c30a064bf392d04193849825595381981ae944a8000ca1988c0c2000dc9b99b06843c6164cfbac0ece485781538069b408170305c0006e4dcc4e87c138679e8017026669e308d0e428c5c4e4a9d66c610ed0a62b59c1c9be37b5b78a3000dca14c1319a1803159842cb31a00da818381a0af94903e085af849a42476800bbd768848da0005d4bc86319a002f7053046d0209b06,
  0x65f0044a1815462284a0006e21383e07dbfe55e5fdee070d02060946b2fa84488a6aec6e692a1a7cc6a0b96e0a6250001e730130d99104206ffd98c6c1c03912a894000e2a0e19930c2343e800bc81383e07d3326184684e000dc6f736e6d92125d8560a2c1abb0766346318d87d000620c0dee6dcfa9b631b908c6a5d8560a35d8270006e4dcc0337a132c3001344712c1168cdb66a028270a312b224520269c95962b094c062becccbfb52ce26087015a1ac37b408181f5e741985a0223645b91b2f00100054ca90f388485c1f6168e38d81f400027510a1c38070000f32c531c022d4ec5d560fa1c6cfba40a72fa09c8b0de1f4004d02037c4f9b6f06116ef6808028d01e74c72af031520620717fca307d15e211e658b0222bc005fa15f7a43591791692c578006e55e2bba281c218efcd950a62bc000afb332fc190b879d37e0c894128001522a61282e00037215e1d26fa1d1842bc0037215e0e41a157,
  0x148001b907c0fb7199e0f262a5fd9d0a4000551ad0a30422540002304828c4a0006e2250118248ea2545182274ee48c8196102200c3081000628c298210e28c003726e72704cdd8440149878990011e1c0c7612a0004a51f12a0864e4753e27a8468940001c83b1ea132001d93cd7db219d9d2912a000c4181110224c582279121a99dd8128001b937371303aeade27f8c644a09912a13a5d9b07ad16cab153bad0098f4d4808e7c31b1f80ac81a732130260811e0428cd45a784e000dc9b9ce4858d0aeb3fd2ac0e41dbc77ac134a81c9b2cc782b04e2ea08d8fc8968060a0484e000dc9b982904e255e294436008e4142c5a42540009c0f81f44ebd030a60a185ee12a138468867d4226cc9a96372401d43982ec6829c29132001b902412a139e63ce129666449870740ecc087b60eb4c3ec9c7237b98339e0a70144a0006e4dcc148275a2f14d83ce5a6e684a8006e4dcc27599076b4dc8cbb360e7cabb55,
  0x966620c088912a001b887a1462144ab001480886d99104c1d23d98330c0c0491233137004387a000dc5b95e219d2dc1607486f1ed5b0620c25b0adb4e69e4dca10301480004a81e1b609a2dc7b12a002f14a305958e3d830904254000230f4f304a81e2a83383b87435a1e8003711b609813c5b29358e3dd6707c6081b08a0f076c4a8001b6204000289600b4ed87d000dc41089596e3383b8850f06803d0006e2dc9bd04e10378aea82104464644b4a3001e9990241281dc428920ea1d30207d6a22925d82668cd2428aae92f27a4c3085a4d3826c8269e510270006b4610c02a06062341d1ac90f37412141610cbd8886f706d18ad1606622900037153aa69d507d000dc5e6396312604c0479742fac3d07d149612f7319636c6abc15f9ee1643d00014836c130a4000dc4a74847113daaf0a4000dc41702a05850d8a0818a0251e651f9095999c0a404208a290db322624c0ba19ecfac408001483fcd1078,
  0x77d59dce38412a608c288710cf5ced9f03161ec4a800108620c589612a0004987753c2084b583108001b93730540ad6887a000dc83d02b6320aaf101e184644518776942543a1861246244588416d2ec1360768cd084fb49681031f70225a47986903d044001b90b662209da30ce060349142350ca198b30b60011ea9cd951a4001b90980e87c9691e68a91e8200c56101942d96919c001cf9602d4174628000de19cb51600b8310003726e66c1a109fc0ed19a4b40818fb81144a3cc0e82014116c001b9482901656f147a04401d142356d2d484a18687c198491001fcc21040b618a7d8240382880880008404c310420006e4dcde608b1086c04fd865f581c693ca0728d66a93c6fd2098442b06c210000278b780e2bdd61a4e122a308830ef4620006e208411895798608c288a0f029044dee3161cac1b1b6342beba95faf0154610006e2ef556d682ce1bc350524465c8320af000618c408d1480004eb52,
  0x6d2d6985b0d6a4c4d9b32e646c758c34569ad502701f0441e8108a310e07af14b79460b18b88012c2083a3005286491030e110c3c29051328224499e33c821a845c138a1168d307b4afc03481e000dc4290510580c21914238ac5030316ae4224003716e4c4d5b19b30c60d8b880126efd801e30c2188b695b62cc52ae55f0602000037105cd71918951b6618c1c8f04c24840189b0621c38a9a3c648c180870002083a096b060b8003716e4dcc1182ebc57540f02105b03c4fc5b04e614c114a14821c43321112c7a5d18b8b81f8393064401481080012ad48c09883162244f8001261dcc308212d60c4a8006e40b81609513e614c119d578291acb51732d545b17fb9a15c395c505c001b905a766576e2b4e0e77601440f6a157dab830ac42d8003726e627cd6dcd1041d2df5c44400c01a0550b4a0c4f8006e2dc849877552ec8c018668cc84415be3c4d1c431e071c0c19014a63c27c0002103c20619c5b,
  0x97748e7a85111c25e7b9a1b74b043f8384da795fb05c7568a9d3088000dc9b98882ba9e044897122ebac52a33de20c1a51f544b581d06f392df0440006e2dc9b99a10fe20ccb0890e2a89819ef54747c2483a5ac72437b7c112001b93730a6cfda04f6b72b518340c54ea2dc505d1e462e8f0378e07b0a303e112001b885159ceb8471a104220c4400010421c0037110413a4e3620452041602a8ea538a1d1f3d4114270006e404c0db89bdc07d8309b0e6201438512baaa8b085b1040001352152c104400006e2dce4e0220580a8a7143a3e116ec1f103e231b43679ecd91369af09c001b8c891381f0ce18e0e33d89d8363bc7943f8450017b99e01fbb01f04e452338638388970452ee919599ef6e81c26d7ec8a916ba60c816d5f822000dc5b90212ba9e27b14e5163c81cc703d80f9529dd06e088001599ef6ea7b138070715fb22a45ae983205b57e084003720a414cae81f000dc5b937300205801361,
  0x74c380000b61a61682ad53b2a369923ee818dd9e5b276502d8005117be3049a2651b40010c3400a30315cbee11d4546980012a15c2ebd8aa614430d7116c0002bbd8680146062b97dc23a8a895000ecc0fdfe4301b4361660920004a84916d62c3f8833de7c447489042ecc0fe00042001b937338e084aea780bb3d945821000dc9b9896a4547d3d9460747244fad67664845b0000dcdf04f8000700dd53896000dc9b9897122c0cf7aa3b141268f838106a60a33790f20e9969c965e2596b06f6f8124003b303f3c44b0006e2dc9b9cbb04d48c490953421fc43c893ca106af1416100e8e48560ae19915095000dc9b9897122d0843d8a912e28419e572e1059655e2820e8e48560aec19ec4ef12a001b8b7206e0e09da8b072169d9ad6124002ec1f17660e2dd087000dc44382e6785e0270881120b0151a129c50e8f87f3e27be4488e3cb3d81b13b09c0004b8919e6224003716e77b99e01f60cb5244888,
  0x1e21105a93837c9eca31c16823ac2e1052060288d05482d5dc760d50c2471045b12f83bc6e2705ee43c8a8006e2dcc5880a2e08dc309142c6bb86e10f5ee028003726e6455ec15d4f0d002e8f281825a910f1216518691c10d2afc331bead82d5a090346e37177af721e1a40046da22f7c60c1d16a0008db4123b428fe0fa3fe2c45ab901620002abd8b2a144858e138a4540037212d488a303e37c19832abf216001b95993163c6cc0ed6128616086a0b8574288d3572a1da108e0640c28a9c21d63b10420e2583b4003720ba1ac3415db2a3b47680012d47ca303a1e2001b90f24f76605b5536840c9da030074a9cac4a006d332650f61da001b8cbb04d48da1096b302da291ee6702859c8511c2b04b805c0c25ac508006e2174b59680c2384003731c13ec5b0550ba1aecaa2baa6c904332864ed0028c0c816fb8821067bebc49a0df1ac996d60c11f432c50a721420010c2c10a21a82e2b911d492d1ca0
]

private def stream6_1 : List Nat := [
  0x4f0d742b22b292001b8b723e221c2252328c9eca19ea0bc0e847c68af1665b10620c3284a40000924b810dd879c4b80009a13665ac587f25c1d659b9728acb6f209f29045e9189625c001b9373546a898184638218dfa8546ba6c2541ee3d2cbdb035f662392730d71ad7748a2494bb14c50148000dc9b99c9b4c4c4a14bb04d48c703420ba1a2caa2b648ca193b400a303205906208bc46fa3f4782a054a5c28a001b93731e2fe1819f026c15031ca8360508003721423b4975d4b4c3c49b0685823802e15d25c002cada3a92238232a326c0003586a5824c4003726e77904f91712d4887890b4f6518e09e96bad824088e6becb581b82680cbc2a1be818cc4588e47be46897a6583a33c970006e63906e2f01c80017bce621e46800372b307b9b59152ba170792c122e001b88511c25c1608610b85ac8a8006e5226138ed13ef6034b40612b06060662e6456cc05c2ba146b896b0c23b4003726e625a9151f,
  0xad217097800b2afbd83cc80ca1841b1b925e001b981f093270229f1118245ba9ea6b4d6daf35d4568544f92e000dcde70ed092b50e389a1364c4cb58b0ea1fcf69f02980fdf79bf7044b4000939387c4768002944b824b326661c6ec02179c1c40037213426ccb07179c1d4a2b97bc827c8b896a469ed81aa3217488e13827ea150768680b8b04388001c93986b0d74b6cd08a50a4ba280768006e4dcd513035460fc231be38218c508006e4dcc508ed0e2726d31451e24c447136a4949a5005c74c1c400372bc827c8bd221e26584b10b28c9ecf4d950e2d823435d606e09af854b26d02060b17be33cb311a0b83903880025e4b532a0719e33c003726e7270a487c9122704e99c11c25ca514b392530f403f080a94a500070e130a600013e8b5150640ccafca58006e4dcc3e489138ecc0f99c6f76e84bde89ec7250a1384f0d74490456bc0ecf614a000dc9b9dd876607d4594811824c48b753d53d9adb5e,
  0xb2a0c0221b0a921623495e000dc5b937354e5454584006c104e4943b6aa1c4fb931e4fd41cd955b00f8ae00076607edd57911b802ff0971372ed5088d000dc9b988d5142684d8760fc202c195b0fe0e06c1c93dc19a740be11a0019c395a922b4e91042069346c0dd4a0360002982702381a0303b056c0003805206c0801e3e2744f709b04c0c1b5b95671524f5de415b77c818dd22c93c978001244b84688e10ea869188d000dc9b99ea9ecc90d83250ac8ac970000f8270972a17f12ec1352376c158490dbb320ec1d1ec3a41c8490006e4dcc4508e349619e93d185f3d80d07f65827edc9b042c0182c3f625c001b88710540b28f94eac04b49759825f272ec0450e2000ad12511362eec07f1072249792f000dc84d09b26362c3f92f8a47b8a79360d0b047005c2ba568005e422e53c0014525edee8a94f25e001a040c6828f82e05d58253c0054911cfbd819ed0c60fca62c628a000978066f61a08aac1,
  0x2a04c0884e294b04988f2ae4234003710480742707102606dc488d79c278b53062122684ddba2a2a9cd0cfb0801fcb19f20ea1c40001f7677fb004bb12e26d5096a000dc41730613426cd087f14b2ee7d880758b043a8660ce8cc848002d0118b38440ea7c0528001261dc4f30610eece91938b74a84183bf3d42780037313c1f84d8802c659cb416903f7519c0ad6eebc8978dd27042526a4e49e2944f0000ad7acb4800b2aa1dfa968000110180463a459c005ba2a2ecd43bf5b2ac90b1de413ee4cb385142ec9db5a1976e175941ee0cd6d69383752c58c0037243e5742e967000dc9b9a2fb461759415d64e144b18006e42358309a1365703f07610057943951516fd6cab2407c582cc84052cc2033d6c82c56593b2811a0004fb93acab61128391e4580003712b8684af07f9773ecb03ac582198ae00050e579fa846b2a5780059972a57a5d8269f6ed9a113d1a6860200516feae4b00006e4dcd43bf5,
  0x6e456c11dba2a2a8c1f3bf2b25853c15d0ce17479380b4b3ca84340114b5e060a78bad043fc8b7bebec9a134000dc8ad9530723cacc16c0d656c0015354c0f8a98006e56e80ac812ae5668995d89a56c0009a976ed81313d0824b80fbb30ad7badd218031214970006e626a7d9c1b74fd40c0152f72168d2d925c001b8b7260ca90d23b35160600ac899027a9db14d2ae0e4468009182340fdee10c5aa5dd2304c15acc8d8670fd1c239515a4108312e1362683b1d410c001b8b726e6da59abc4348c19523370640edc49b0539298295fe0fe7c43e08a8a4945298dd25c00008011938531520d8000218b55b92ae04c08815294218000862d426c4d4850fc1dac095b2d21fc6c59910c00300109000691508861144b8430006e36618351a13626846cbb04cd084f0116114582c0602de234003716e4dce7dcdea4270420bf5bb25bc301750c938a48c9472ad00119c98193a9f709e000da59ab5bb7255caf551,
  0x3821909a28c6f8182ccd0e268001b9373068532dcb80360d08f49c9048145f74eb9077243f934000236cc51a57ec209a599080130a908d000234b1d9810d468135236114841b0860001ac46d982c60002e86bae41ac0008db756600ad1a2b0afd6c934b321004352110c001b90656f85d09a0006e4dce842a56102341d039392a303708d000dc9b988110c724370662e82340003207e548430006e4dcdc488611a0400880860ca90a61c90da158361660100004d9789385a89a4bb04c0202d51651f5caaf0391e40200037105b27dad5ba01005664ca3902cd4ac88d2de5ec08d1a0c0c228b008000dc5b914d50e56c9a0f2b305b035934000dc81cd08610a303795b0016e80a957a100e56cdbb0de4d00037111a26c4d12e29a4d00fbb3bdd6e8b50189382340037250e5a1fa9349381f83b023b036e8a887f07c56c795982d81ac9a0006e748a841d4b761bc2d06b5ab3a27909d83c3892424b4942acad800,
  0x6140d80a94c90321e3abc33d2fbc45064372acc21c1a8364cc64d1d00e000760eb238821008ef086001b8b73b314228f838086a954ed5e02a348e087f902f0d5ad386ff20c3221258ad001fc0c59ad06a3d0f066001b8b726e64d0b1b0902b20403d1a57ec21c65086800ce0628c28ea983009f06c898afd99a7c1fc2c03a38368cd51bc11409a89007000dcc2604db3321c3086544d0903f9c19063ac7620841c4b0198006e4dcc431c7a10c21528075181bc3717c4676650c03f074d029f1e4818706d187f1152368ac8868201c003716e60e5c397202a01c46d1a3964ecf259907cc701987f0dc198e0b1e56b20e8a46a1d63b08ea081e8ba90793000e001b93732c61ace3d082e2a9553b0802b2063d0d207c5c94606f0dc16981da34f10784548d2c60002403970f664370665806e430972000dc5b94bb04c0b09d85a072a30b88009196628d06b57eb050d8156812060613454c4fc1a134000dc9b9846,
  0x6e347c27089342124cb07f59642a8d2c11ee001b98331defb5ad88f94a07daf4756ba0550a84e13e8ac7780033c1ecf8bb8a3f2040a8ef00010c0fdee0920cca50159027a9af35d42a8504f843000dcd6a03391208421815111206cc94b12ede4218002993b4440001100841080011e20c2189112e3be4ed8a10c30ecc2274612327e15997610c003c1a023bc0037210d66113a3007218d462e87564c9720c3000dc835d1a10ceb8f79590735ad4606010c0025dcf59fa2180058b02a21a845980d74690da26680182065164556ed16c8729940821c4515940d308f77b230c64a0a0860007a1284bc2b0003716e4c214ed1ab300e5461e83d80f81eb24a0a218761332009a0565ee26ade2442621decac430008babec560e31cb6c45600064d309948d520aca92b0ef00023d7412726a9a5350f410c0007611c683410218000f8270cf033000dc44d89a9385e0248070540b0a1833a341ac92abf610b050dcf9,
  0xae8cc728006e21ae8d2b07b618030dbbb32530868002156624650854e4300006ba34b04850006e2dcee1300b8745a8406038e400003710540b0a1bc302b47c968f70003944989d0ee3b6ec01f1de0a8163b8a3f2040a8e5000dc5b994902b204ca1ea106d7ac198c6ba25c3ca2b01027c1cdbb1de001b937309376244bce10a2600ac810100a877826a173d456b3839227e8b5bb2d85041c8f2424bac328d91ca9588690c46c394003716e4dcccc3031c6244add989ba1ae8d03a44d268e49660c23bc003726e67be84039918a30f906f0b13fcd8d6b0c73f0301c15c93ca371322531b1030e385c38c003726e6a898183a2b6724e386ba348995f861086002849e0010001b8808036070038430540b0779431ef7602484e02b2063a9ea00e002448f711f29654c751ee0007b88802b2063abc93c0348cb07f20007c90a12700e98335941ee0008014b0713e4e42cd0de19e38900001660f2d1a06cc2080000,
  0x3616659b8210441610b3f60e20003b89d2ce21cf552311ca84218006e4d6d9107100e395c484304604de70ef60c07dd9dee5165aa460933e201c003726e626c4d0ef03eecef728b2d523049dd23dd469c22d51de001b93731de71e8d06b5ab6e9c2b844327247bcbb4f05a0180ef0001442ba87a2c3dc004141261dce88ed0003b44d89a93810c0f96abdc10c003726e610c088ef1ee71c0ad1a0d76e9e72d5708e14e4b0708c5a25dd160ae10c003726e6542341570832ec133ab07a4fc2a1eb07f5d84c1c95701847b8006e52328412eacaa1cb40395185483783ebb2f3a0c8ef000dc5b982e32c4303a8158d06a83f9001de10ce3cbb0d746a4d23357eac030843000dca8415b072c20bda8c0d43bc003729bec180fbb3bdc00c7687712723077d085160440ac81328ea666dd90da3b4005fe2d55b9a5803006001b901b0380b87289b135270cb0490ea3dc860153541fc86900b300e4ad843a10a325d971,
  0x58e24a181c036ee5df48e3e27be290973ca48c1f03654a1380037309c1b00e01b7720b838ad43e207dd9849044249b2877328659b1097a0cd9036a16044001b8b726e623c41bba7ce7a8cb879a0e0e54609fb468bc3051a2bf71c2a092000f384ec891302142487197609a7ad00431792f68579e0dadb7d16b7623e809419fd42cf2d986e00f9d5adf5bc4b0388008a0b38f78e391823cf92a20741c4004df79ec180fbb3bdc00c3b8933e3231b2dba046651b136442c85c3606c0000a8163898a0071dcbbe3e21380037303a091de04e08606c10bce5a87c40fbb30440a9df043000522dd0220001c410892044524108006e4dcc3e09c8a46704709710e7244f94b7b007c490002987a01f84054a21c003710540b1df4f3062538f888e1153d8f2d5e06c1c400389716c18b501f7676e82187110f48c9c2a19ec238218001241f0098710e2001b9373788c1a1799c33c07d4508e12ef44124f49ec612f4335,
  0xd03c81915d04cd08110006e4b054585c060575a10951a61a000208b2a4b0218006e4dcc79068bc4dd6da95d382455a1051b320c8183b42d6a9c1d036940a7e650f60640000f3970447b4a60a1044001b9cbb04c07a13b35684085ec21343566469b82298ce06d1c17562b4760eb1aa419075ae1ec81a6512a2249717e8dc044001a0051818ae15cbee1b40840002c7120a80e03177cdd40d97832d21424d98010090ad12d010001b937324a1ae8d16c57e86d8434006c022064898a05155a5159143b1a091b1d66e6bd0d41aa41083a0e0c24912312c1602cc6b2734debb851008001494f730a0eb460f8008000138218220060700dbbc0421b019c8901007c24dee0060003888f106ee9f3c9d01021861d9846089e461599f92ec040006e4dcc441c913eb01150650e2001b99f15a94200fdee6ca248365d912f418360006e61b68d22f0d8001832a435007c475ee006a865d856b320ec6c40e006001b882a,
  0x9f6d09a9b556b0d02063ee7e6f7d3192a1f432d0304c000dc5b982f0ea130e3da6a112304fdbb70e0e4f913b04c0bc003716e4dcc35d1a5ab4954606013e57d19858098001b982f38f69a8409f5aaa96dd86905e001b906ba35765edd08a4a7b9462a60800e830575372190178006e4dce4480a0d02348604c91a71e842a56101a54609f0df6650b22e0740fda008eac957a0651505e3b075b413763548e5b1402810888bf4e6028000392e40f89186900146835bdb61086e843408181304f860b335d4a606454d438260006e2dc9b9d1602c432dd825098234e49ed91a1943088e2bf5d68a9591d83ada09bb41c3548292c482901398a6098001b93730ea2148690038e0e4ada8c45c27c340006e2dc9b982496709c11096a464e2da946a443c4191c913e42dec069680c2560c0c0cd5e5630b568240c6a80ab62144b806156a4686e00a0001742e2c1064001b9598262088475156f63b075b4041d03021bee,
  0xb327501d0860001be4e01f2d57b83880005e1c437d980c15dab9d740c61bc003726e6e25e35b951e5d06697902c0ee09d7650ee98e49b09d74582ddd90e20001c952b7655a6783e50ea882c06f1301d6cf06f000dc9b982f0440ece48620af0a6c702f00054cab02f0005e5c5ac02ea190110006e606c0e196773214bc0490140bc120220ea6a8389c7b4c3904b09fa4642d81aa3b2afd4318549cc3586ba5b228975248a0a14028003726e60c898802b6a5744b1ee29e380a13380aa099a106920c3506a9045e49086f86c47e1c4000a9150970360008162b6063400d2001b9af65e4458260006e4dcc111c7b4c2584fd2328c42c78d22b2a7a447468a367c9c10e42c26fa730d61ae43d2da4b2294292e8a0044001b90322636d4ae8963dc53c110681c0d66500400981555a13611c09a7db426a6d55ac3400a3032059061a8bc6f011604400152aa707411ab206800146a92ca008053c7006774c5ac9b026,
  0x26275e30981104303007638e200ada87100001b989879c2794396814afd6dd15107c29828d8ead35b02e85b43d0503aaa3130001b93731421753d8365aaa9c3b07e3a6aac470a2b32ce0568d420840eefa4d1ba298005e4726dae8e0fd5d2b95d78a20008590bb93142001b9cbb100eda7dad47581d83a9c157218c4f0006e45703b07e100578b4287b745441f160b32ce02014c610750ee8672c214456a1620840c2ea4d5d83744c00076607dd85ee2d41d83f4852d208c09d9942d5e6dd08081cce01d16710c2b41c0d4a927c097b027a218dfb086000a5ced88e10c001b981d0230383882310c274443990c0188e3d20a1026143c2179cfd42c067b1f07a790e2494921258ab0e2001b937351e5d0440cdae40e5e741350e16ce39b0684278440006e35d8b73f513a0029050850f76433898000dc9b997419b5c94385ba2cb54440006e4dcdd981f7616e545deea2116c84b6927a6c09c07600c1581b3c6,
  0xc5e0cb024080098e3896a476d4a30f1a447244f83e216150e0803000dc9b990b07c5a0e088e902c7031aa337cc78443ce1c93986b0d74b645124a5d8a62801f0008d4d02060b116af7e290cf1c8468440006e60f8191c1b3042c1f0006e418dfa81e946cd4df00707ca5cf487879d3805ab401630301f0006e4dcc191312ba9ec2a05112c7044404611c2342084d04c6fda106757e196ccb380d2350831041304586fdaf47e1b013000b568ed2d0a81300004156511a00234a1479d7908b8880015244703a3da208002a754a118230006e2dc9b9a872df04e5dd23684258e38327ec5ac30d990d0ce2500400d2e988310447a37d1fa3c0d82a4470754aa852d187868152206040000dc5b980650e5be0988238f46830308a2c018003716e4dce8413b2820e81c9c951827c410006e201acc5082b64eeb282600c001b986ba3462446a8d214afd0d8069801465dd8ead73a430860b356eca6006000dcc11882,
  0x32c21c1300e76607c2b1210928490db3c74c19eca1c8606111e8a6d24a038003736b421d46cfa9f0010471592966ece40389ed6606d8e70c00380aa2d4540c9d300e0000cc130722b221eb301a8ea348e4056296098000450700980037110740a54a9d90e0940009b135270038070016002b057a9a06c0037100e5e024bbb7785dacc27d6061804737ba2ad02063417dcd0aa5c982d75c830a3e00e0010c3cb01400003b2200e0000d825b00e682b54d010002294852f0124038082b2150473ef54401c003737e4c0c475151d80200ac751ce348e080ab304905a20e0860200003806e0b1529e40144944fab53901901fac5014000053ad2d6d02a5c0c0140003086459b2a0050006e347ca75982482d85a34241c0c021808000dc44607f6b6c88ac9a1b8723c0a84706d21c9f47550877df783424ac28df8b20c8e982dd4c00e0000b4a36f400e944ec00c001b937366a01c0189b134020050716ea21840485,
  0xa41fd1381c0b70fd6081c0014e806837000dc5e989f7260365a94e06c001b9373b9eaf42b05e36a0d0003716e623c41b8b97067c0c056116e3ac82bd0b60c00037212eea5e0303a7e034288580201f61ab5136ed41a702c000dc5b989a13601ccadd00ec1cc128102741081659077a17006a2f3421fc038006e21b9c98260eab3cf929b0a213c3f8a1b22170160000ac1996c21a2eb0d42881a36d18413000a7ee19bec61b220940037100f140085210840200d81829c6861787f6a21e00e09f7272d403800b200c9a735068014606303386fb8470447bf444798f84c27ec5d01c000dca1fbbc01c72ac842f69cd443c3502ecd0181c0c11cfb9efd11a2a3e0600734c259c5d1fb0360002b09f03ce4ebe2d8434150243408c7524e940c0e6fba8a80e0001f83b1ce010001b8d3f8e7502c000f03015dc994e96a01c003716e60100dca3286de8043350396e582c898a001c2700e12ef0444b7902a01000025,
  0x1e0b55e9950680944d0760e60c01c1a70ea5653e84036b1842e00d45f62c3f807000dc8368660dd51030959510d002804281959940592b26fb80a84807e5f08f8f07e67d4200005c69807a03f0007c951050070001b8c50034268478837162704583e2b3784d081505a1854405008477c168006e46d4e41210a05ed440604548b43202d0000c0cb159b6cc0c4501a0ec1cc1685613f51030b4096ac1e060427dc77e8a87f034001b8b726e60b4da959014d002940c7dd4543fbb9342054bec610baafce405009f209532c783506c661024ca0b40003e0341580e01a000dcacd1b52b21421784f69cc1c3e2a60704840d4822f61816522a0c8068004f70b20f80037129d0bda887c6a00cac58520ff3dd13ac10b60e00037111d2055100d0a05381800013f1a4a5ab71140700037112eea5e02a201a140a700f0000b0038349be0729fd407a603c038006e2dc80803006e0d8a71b585ed39a88780f8d40cf832,
  0xa21502c5fe2f2a300c435030001b8b726e6028acb400a49f60617d7dc1828aa8c0ff0d4279e403012e1fd9a0b2001b9373a8a1cc1317e03a0a11588e60616028a8c4310d61f818050001b8b726e61542a0288e6de80f027274ea50c27d698109a005200f030bec0b0c0de0ba2f20c8378db2f68c20a00037272615c1308e8dec0c0e8512e8864330260001642b54404cb61a04725af0d5c340c7dcf84770f93f87f5300c604c001b93a70ea0758197493419c2c8006e2dc9b9d3ab9f514d58560a41644617e99c6999a81829d0bc3d80a242cf2c833b6701380007811476c2380013423c41cb897ae2de98560a4c8ad1dfe64b0e9921d508a0009fc8108626841cbd7172e1e9b220ac14ad1dfe64b0e9921d5086001b93736f4a5583aa27261d4bf33503aa9a1a84f0901001f03735173ce51ab6b61499c07f6767859e35eb46d74218000e61d9a11e40141fda040c7dd4f241da3080001b8b726e64ec25807,
  0x5e6fd83c8644261680001502e08c0838b842f382701d0330b1d4bd3820c2428059b3212c1dc393ba34c3c015000159c98579c45d433059000dc40c01726f6641d03b3ba1f03c02868014828829819089f740b7bf4446a0fc1f03f4602763ee10d852d81be4aa7330121c138001200b49895c88e086001b9028bdc860db85a0500004b89b0a41455b8290017b90c2160ba0a0000560aee4e703400a30326c3ee7bf35ca604a5b006000495273224255990ac15c0a81d032045d4c812eb4e83309a9340980a8006e601803c9c136060cb075966214120260a2150bc8157311a03317591b2648410620a9092b8d902a00275d7604c001b8ce06801460616f7dd3ac30824342a9c3fd3b0300026fce0454144330659b0afc038006e22704d0839beafac482412e684030006e201a53c9fadc011c494db720a413ca3684d300380c016ea422d2108410c2700805011e283740e60980c004000dc9b997e03a16447303,
  0xb486400a0750c21515f16b2f80921a05c064c2209492818d003a0006e26583a3220291a03f1aa0ea564b797b0c2afcb585c0e8001b887f0fc010ac8142de5ec30abf2d61703f0006e224c170753d2684153240a215193b299364186a1054af7706c87e0001c5ba8610dd2510d024681031f7412a76a9c3a0006e35d8b70540e2000170750546a8f70510a8cb597d746601868c86e000dc55c16f0c20a80001302e015bab9379e0aa6b86d1d43ae12805000999320bb192321e106d000869efb407dd03035000ab6da9b584a07612c155915aeb60ea0510b81d51882a000245d48299cecb6f73306d6cbcf703d000dc9b99c967012c1d83a27208c0801779e1680e819858511d483d3a84f022309010fe83b9a8074001b9373778168ea2d50ca6dc3522fab37b9190520b4001b985e0b88bed38730ca0003a077b4c4c4195910c6001b98977520a408362bdc2b4508286c84186a3655e47486e8720ef68cac9dd,
  0x720000cc2603a046128cd04c3ac7e8230db0840c8006e60140cc2603a046128cd7945e4ba8eb2f69e98186611c8656ac2068103205c12210ddc25493bc1254280de1fa9987c9fd1724885e0bd4ca9dc39ada23c1341c919a9e4f13911000a00022144a9e4f0899104e89c45584d000a247f2684223e4250006e6015dc99692a1b96021a048d0028a898185ad8185d0ab02c475d2590dde8b80500026c1483d9c137c1e8006e2dac1d84a0960a4289462dec0c0b86198ce2e70875076001b93733920ec2504b0825180982302ee2c1d1d409ac21ba86579c1381d0006e60740cc2c77ab55e7047899085e98d3872134003724f46dc2c0410002444bba90527c1b15ee6ca859b203a000dcc0a83abc815c2b03d0e80740c8112ea1996a84d0961044013c84c11212c4e178341e1015000dcc4d08f7170d91635b3d2d75af34081902c6a4931000002249528805c220006e20164a9390941d04d08f106e2ec4aaf,
  0xa6334088000c41840301100e02c0601dabb1842127936405c25b8b84c8640adf31d03b866a666062383aa6135031c0426800c000fa1fd1f03e4ff266160054003726e756db54732ca01c2e05b8c26b8068140850d5dcbe760eb62fa2170ea0b9818101d04748e1fa02200131a641f004000097136ea407bc0606034060100fb5bc3c8670bcac8038006e34fe30ba9adf500058172749e421006000dc9b9816ab8dea6d9b066ad080a83abc815c2b03b00a26847883717626e401702825c30c9500c0740896da74201de805000dc4035a43201502a875512af812006000dcc1e80502805e4081392b0980e81100f095c99751d61990ca2c934d002ac0c0950480280032c04c28959bdc1dc3a838026001b8a7a2de5ec3085c57e04c0048900e0740897504c19a4d00700065803c4a8211a53d0262f6090190070001c430805032ee41c813046061e700500065a44c95894f6003b400a304039c0c054fb847515,
  0x160340a052c00ced9e00b000dcae7871afe1cc301b7896050000760e4698068006e211e261a40e686028df336c5bcbdd7c0c8180ba80b000dc49dbbc097642cd34e00e23981cba0a2d45a8007001620d388589e11da887c6a0d02063ee7bf4447e0c0182984fe8ba00e001b9cbbb1cbfac602b6f56cc03007a7f185d3ba98df5f8b2d400ba02dad817aba10806d43a820180000ca850d6b354601a002e5dcf0e60300037201801eb7d5e0bc1702dc610966b8068140850d6b33e77797d032cb389e1e03e2270e6060080e81d47d0fe9ff16e01c001cc06009e8a8e81d47d0fe9ff16e060003730160300e807aba589de8420ba18008b5b02f204ac0185441d55304f090b640444c57d0e8d5da5be61fdae9d56bc0300009a1072e25eb8ba75626f9b5a6446ac3ae0042ac943db243aa060003716e4e2c08b0a07813c9d1ca06a12d6c808898fe8d30110001d667303
]

private def stream6 : List Nat :=
  List.flatten [stream6_0, stream6_1]

private def exports6 : List (Nat × (Nat × Nat)) := [
  (1541, 0x2000300200000000, 0x880000000000000),
  (298, 0x100008011000000000000, 0x200000000000a01000000000),
  (1510, 0x180b1004200000000, 0x40000000000000b20000),
  (172, 0x10081000100000000, 0x800000000000000000000000000000000000),
  (573, 0x808400000000, 0x10000000002058080),
  (933, 0x400001104, 0x3000000000),
  (761, 0x4280000000000000, 0x800200000000),
  (48, 0xc0126, 0x0),
  (355, 0xc0204c2, 0x20000000000000000000000000000050200),
  (229, 0x1000682, 0x200010101),
  (638, 0x9105408105240810, 0x10000000000000000000000000000000000200410000),
  (705, 0x10010000090c6e02, 0x200000000000000000000000000000000008204010105),
  (869, 0x10000000090c0800, 0x410000006000100),
  (910, 0x1000100000000800, 0x2000190),
  (439, 0x90c0800, 0x410000006000100),
  (922, 0x6008880028080800, 0x4000080),
  (1003, 0x9004418011042002, 0x4000000),
  (783, 0x2000000001006, 0x410000000000000),
  (400, 0x2000000003056, 0x400000000000000),
  (339, 0x8200000000008214, 0x400000000000000),
  (377, 0x20080002, 0x2080c0),
  (340, 0x40000100c1004, 0x400000000000000),
  (344, 0x8021000000000000, 0x10200000000),
  (291, 0x90000000000000009480000, 0x4800000000),
  (375, 0x3002, 0x880000000000000),
  (218, 0xa2016, 0x0),
  (306, 0x100004081000000000000, 0x80000000000000000004880),
  (208, 0x882000000000000008000000, 0x40020000),
  (244, 0x8800080089200212, 0x200000000),
  (319, 0x4100000041000000, 0x2200000000),
  (293, 0xd101080069283002, 0x90000a00004921),
  (290, 0x282024, 0x100000),
  (250, 0x91040000, 0x1000000000101400008100),
  (232, 0x188000009080000, 0x8000000000000000000000000100000000008800000901),
  (17, 0x201000000000406, 0x10100),
  (0, 0x201000000000400, 0x10000),
  (21, 0x0, 0x404),
  (189, 0x9001000009000904, 0x400008200000400),
  (241, 0xc400000, 0x400400000000),
  (279, 0x300200000000, 0x880000000000000),
  (166, 0x4018000000000000, 0x1400),
  (94, 0x9004000000080906, 0x12280),
  (173, 0x100401e020800, 0x400000000000000000000080000200050000),
  (169, 0x4000000000000000000000609988000e0a9906, 0x280014681),
  (201, 0x880009408900, 0x200000200),
  (8, 0x201000004000106, 0x10601),
  (31, 0xa0000000d080386, 0x2050c01),
  (143, 0xe4000000d083306, 0x4000000002000000),
  (254, 0xc20400000d080304, 0x400),
  (292, 0x2102, 0x804002010000),
  (256, 0x10001000000000000, 0x400000000000000000000000008000810000),
  (288, 0x6001400000000000, 0x80400000000),
  (204, 0x880000008830, 0x10000000000),
  (183, 0x8000000098009800, 0x80000000000000),
  (111, 0x10011001900, 0x400000030000),
  (1, 0x201000000000004, 0x10401),
  (152, 0x60000000c201006, 0x20000000000004000000000000000),
  (162, 0x8001000000009031, 0x0),
  (147, 0x8001000000000031, 0x4400),
  (124, 0x1104000000084010, 0x4010000),
  (128, 0xa2016, 0x0),
  (163, 0x810000000040c1, 0x20000000000000),
  (174, 0x9104000800008876, 0x200100000000),
  (193, 0x100000600a0f7, 0x400008000000000000000400000000011600),
  (195, 0x2200008076, 0x210000000000),
  (196, 0x3200008076, 0x400000000000),
  (205, 0x621000024300b0f6, 0x8402000000000000),
  (209, 0xc201046, 0x400000000000),
  (121, 0x600000000000000, 0x90000),
  (131, 0xc020c2, 0xc000000000000000),
  (45, 0x2002, 0x8080000000000000),
  (29, 0x201000000000000, 0x10000),
  (30, 0x206, 0x80100000000),
  (149, 0x6000000000006000, 0x440000),
  (158, 0x2002, 0x808000000000),
  (72, 0x4081000000003206, 0x80000000000),
  (148, 0x4000000000000000000000f0d1400000004100, 0x200008200010000),
  (210, 0x4000000000000000000000f0d1408000004100, 0x200000200010000),
  (217, 0x10000f0d1000000000000, 0x500000000000),
  (224, 0x10000001104, 0x40c000000000),
  (266, 0x7000800003007104, 0x8000600000),
  (276, 0x6000000000007104, 0xc300000000),
  (227, 0x440004000000000, 0x80000000000000008440),
  (304, 0x6000000000006000, 0x804000000000),
  (330, 0xb830080000003002, 0x8000000000),
  (331, 0x2002, 0x80800000),
  (206, 0x100004081000004a00000, 0x10000000000010a000000000),
  (358, 0x1042000000000000, 0x40200000),
  (360, 0x3002000000000000, 0x88000000000),
  (264, 0x6081400100000000, 0x80000000000),
  (338, 0x9000000088009810, 0x200000),
  (346, 0x200000000200a204, 0x10000480000),
  (106, 0x8204, 0x404000000000),
  (50, 0x8000000000009004, 0x4400000000000000),
  (171, 0x100004011000000000000, 0x2000000000003000004020),
  (267, 0x600008000e00e204, 0x0),
  (236, 0x2400280004400900, 0xc000000100010000),
  (134, 0xb810000008003002, 0x800000),
  (145, 0xcc000000e00a326, 0x1200000000400000),
  (32, 0x4000000000000000000000f1d1000000005100, 0x300010000),
  (49, 0x6000000000006000, 0x4400000000),
  (103, 0x7000000020007020, 0x800000),
  (75, 0x4002480208000000000, 0x20800000),
  (104, 0x40000000000000000000010081000000000000, 0x800000000000000000000000000000010000),
  (107, 0x1001140000000000000, 0x2200000000000000000),
  (33, 0x8000880000009830, 0x200000000000000),
  (46, 0x900008000e009930, 0x200000000090000),
  (110, 0x300008000e009b30, 0x200000000090000),
  (160, 0x10c1004100000810, 0x0),
  (161, 0x358008013d000910, 0x200208000011400),
  (69, 0x7000000020007000, 0x200000),
  (129, 0x10c0000001400000, 0x220000000080000),
  (151, 0x18401c000a400000000, 0x0),
  (2, 0x100000c000306, 0x200000000010481),
  (9, 0xc0a1008100000000, 0x200000000),
  (7, 0x1000000010060000, 0x4800000000000000),
  (13, 0x4000000000000000000000f041000011022c32, 0xc00008220010000),
  (26, 0x4000000000000000000000f001000013862d32, 0x2000000000000000000000000e00000224011080),
  (36, 0x1000002040d80, 0x200200020010001),
  (43, 0x10000030c0d00, 0x2000000000000000000000002200000204011005),
  (51, 0x2c00000002842c00, 0x200000000),
  (53, 0x18010000010c2912, 0x200000000000000000000000060000820c010004),
  (54, 0x800000000000910, 0x600000000004004),
  (14, 0x1081900, 0x2200000008000004),
  (27, 0xb821080000003902, 0x400008200000000),
  (47, 0x1000000001081100, 0x220000008000004),
  (61, 0x8820000000000000, 0x400200000000),
  (25, 0x4000000000000000000000b0010000038e3d02, 0x200000000000000000000000060000020c010004),
  (44, 0x400000000000000000000020010000038e3d02, 0x200000000000000000000000060000020c010004),
  (55, 0x5180000001801100, 0x8000000),
  (62, 0x81000040a1000040800000, 0x4020),
  (63, 0xb0210080700a1950, 0xa02100200010000),
  (68, 0x10000000c0d50, 0x1200000200010001),
  (70, 0x1000000011040000, 0x410000000000000),
  (3, 0x1000000000302, 0x200000000010001),
  (37, 0x1000090000009900, 0x400008200000000),
  (40, 0x900, 0x2200000300000000),
  (39, 0x4041008186040000, 0x400000000000000000000000000200010000),
  (66, 0x210000c001010000004100, 0x200000200800200000000),
  (88, 0xb000000010008810, 0x8201000000),
  (98, 0x2440008082046000, 0x8002000000000000),
  (100, 0x440008000000000, 0x2200400000000),
  (89, 0x14010080b6066920, 0xc00000000000000000000200000201011481),
  (105, 0x4000000000000010000000b041900000000000, 0x10000),
  (41, 0x1100090000001900, 0x8000000000),
  (109, 0x1441080004803922, 0x8002008200010001),
  (112, 0x80800000920, 0x200000000),
  (125, 0x3421080004803906, 0x1000000000000000000242008201090421),
  (67, 0x80068006, 0x48400200),
  (64, 0x483040104, 0x200000000),
  (18, 0x3021080007843946, 0x400000000000000000000000008208010000),
  (4, 0x1000002060902, 0x200000008010601),
  (15, 0x41000010c1000000000000, 0x1080),
  (20, 0x20400003001000013860000, 0x3080),
  (16, 0x2001e08013028d72, 0x20200040c000000),
  (11, 0x400088000000c80, 0x2000000000000),
  (5, 0x1000202060d02, 0x200000008010201),
  (6, 0x400000000000000000000030014080130e2522, 0x200000000000000000000000020000020c111200),
  (12, 0x400000000000c20, 0x4002000000000000),
  (10, 0x4000000000000000000000b001408413068d70, 0x800000000000000000000202000200010205)
]

private def stream7_0 : List Nat := [
  0x8fc3b0003130e2a023e47d50000188af4268bb82455fad339ce10005c935ab20ec64f598e117d92eedab40481d80018880c01a0749983f4ba4e1372c50e6ca53997e098116b61c2000c457e8157ba3b00601d2675b41f9383843b0005894dcb1439b29a269cc26045ad8472b3ae63387080056c26a00189b50adca14c004f0f6ba0d8ae95fe7657f11c000c45891340915a4764e730eefc760006274d429b1d60f2b97a0ecad223d428ec000c4589b1da3cc1cb82f4abd5a23fd1350aa197595da2a1d02cbd56e217a5e1886c2e742604507ed92b59352383b0e10ec0001d439073ad557800311ac00440bba2266c9c1fcd665214c2a4ad0a2b04c4088abc035c881db12d0439bd12fcb22c155c73a37c7535b9ac00188b1d042044bbc972665f5d104807e206c3562abd572af0006276180e80db13621dfd830aab066b0880e6174bf168ab94aa6b00066c68a40076b120025dae66466a6c4073844b0427588,
  0x4a80744401aafea00000157ba4dd9c036afd3f1dfb647e15feb801d6ea0018931302205dd132766a4e59f04833a14c2a3292c614560c2a10ad3c472ebaf0dc47db6171e2e61aa29456dd143b531eacd40031303207635137670dd01b57dafcd06951e12c73da8cac811ccd400311624c4d401327c611cce8530a8cd40a937670f741b4bc9f8efdb23f02bb1142f01d510a00000913c2badb8b7020641e31364000c4dd1327af658c2f05158b1161557909a0744408511c4e4b8288aca0f831874518cd4003126260440bba264ea00468906711c80c85327267424280000c4989a80272c5c2403e094675948530a858cc49910a2160efaeb6e2d85b8463208d2c4908e6eaa0000312032075a99376e80dabe93d074641402614ce1d940000102239b01c29621c6111f809ca00000630c414c2a1e1a56bae3ab716e0708003116260a814c965e83b23cb388f6bf40b9c27ba03099d6d07e97562b35652a01a9a85,
  0x8eb18c00317272114243b57d4badb8b616e0e55c7bee11c24a3abee000a6abc04d1ec308eabee000c4989bee02a4ddeeb388c71f23846e0180766b19d8fac8c238798ceb15a6b4d000c49a688e102dd53734e9f93d0c4b4d00015029962ae018df84d6000c4989c6e6a6675918478ceb16ae47d69add63e8000eadd63f0006269cc1b04626a5ed42b4d69a0002b34e9f8148f49ea0e51f400311624c4c9c8450906742a053978efdf82882ba17a3e000622c498988f0fe244434306a159e8980c2f24e42284833a15029cbc5912a8f99ef77e179f52eb6e2d85b83a6a9041d16ab217a3045f0dd636ad631800624c4e36b277dc4e59f04833a15029d7b2c617828a8285422042b4f11c5c2b2aeb0e81c5b8c546c2fb8003126260300c81d8dccd6bdcad95c6742e8472c4b1430bee00023a110723f0139ba8000a814e95d7066a001893138c92597228066a4c9f73e308e67429b75744c9cb1d7b0a311560c2a,
  0x33aca97303869aeb6bdac47dc0c9919a7336e080e8710e817669d4daa035d0210269a0024a1a90e94e0ef08509c7e1f7000624c4c2793702f47e96cf9a0a1e5c18c82048306aa2112c35d0ca710e8eb4003120ac15da451fa50a61c101d70697a699150643546ba15a424090234d000c4989a5e73c4ea99074aa005c47b83a6840a6999b1af5350225e000db59725e4e81d140000624c4c46890ae29b5624f904814c9baee33a1e573173aa0410638c8204881060d51d80018931304e096c05855dc3b2792805e8b3da681764ee8a36ae40223a4468906711c806853272674240e9000c49898e933a11c241a92731f80c81d8d4ec0389373bc58e7b162590185d6bd10b03a40004f9f33fc9b80062615029b292c61449b80e01b0ada593962ebac245786e23d87db613a8726360b91d2b05148851d20009bbee722074b10633bef4575b8f6e2d85b84635900d823045536ec26f07b6b23d8611d526e00047092,
  0x4b4f0c273f00c94fe05073758205f7904a4d0a08185e444aa4690d200125584138a6459abcd7069e07411d3c270000273f00c875c9c000624c1d7255a984b989a8570a44e009515a7e766a825a09c31c6410204659a69d4d1ae8109a800654cd9971380e29c8ec81d5d61392d3714a53d237938000d340901d654cd99193858b1f8199354e60e09a800a2b4fcb847e3bd44d75caa2ccdc42eb614b51501187b970d340031262614c9b99d66a63c00312626c9c7634d7c663cceae666a4dd6246c0320480eb366e6d22a9c7e1d80018b970a2b540638c820534e3647e3bcbac273713f0d84444548d8001893980ae08c6bd344094863600026f09c000927e351ea581d66a0002a0535895edf885e66a04a8ab1751018cc7c97850d2eabd374a0148c78000620c8c918f0941669042769663c0053f07864a33800626cd41181d8574d29e19b66a0001101170adcda5b4d0a8ca6bc4296540e14d34d000c4989b88,
  0xbb4fd2d1380001502f5324b4fb29fd7a58000189d34270b00de26b44af0aa6c678bf41c319f0270001b9a22046e62a9b4c032895971622cb3ac2c507444002989700e6d30fc42209cd30000542c45959134c000c498982202805db9b4c26ae0d2805326e13ccea5e9f2ca973550190409062a9650c8d9f01d4a000188b120a6159b59a99d7088bf4b50b744c6b87b2ae810ee05d5520003d0749606a03d83234c9780057b9d48883a07a3512c01907b34c9400031311e4e1971a852e89438a220c6ca4b101da68cf9401bc4a09a6a75296d8144444754440018931333aca81c2e6445540642220001742a96644a0012d25e03a88800312032c5e9a1a69d21c42ed4d3794fd7325aaa031c641024083506ba25270000450906715c4dfb029f2c12aab0326a0007601702af8deeb3826a23c48ac484e3b00018f588fc49a85427014a983df4440480ecd626a00189d152e034811b4ba6944ccdd3a444002b84d6,
  0x78ebac68b716ccbb20d280001255840690d4c1c02ceb88e558190192989780031110a23a2493a0a054128017028c9d3417e4cae0dcb03b062db9d5a50000c4a309510bc67817a7103a08ea5ac71229400031262747e7cd055cc674350697d477e3087f12348c9d00011a24136938000c49899825dc3b1281381142419c32837ea580c93a92e0cc2985606e67876000624c4c9c05326e13ccea5e9f2b9aa80c7190409062805fa055eecc5370bf97f938000c4593a80024c5d941342740dd40000654aa52eb2877a1ed40000622c4d4b3f111e4e16b8157baa00095152e0a4811ac00a8969a6d3f2680d8a61bcaf84e00004a08a531a6800626fc14ba52094d3000312626674f853f0a2968b34aa0bab00003116274d22f9798bb3043d8318bd53433992a0e18cf829200009d974eb3506e5a08715240280e823500a00003134447c283c1e2c4a48000630d6589110006275ed11012a2a5c19f138046b0264292,
  0x9405453702f11042c0abe22989c819b8458edb86da179a83584c000624c4c8599d372e253933c05ab1c6da179a8358858006260c5f1019a2acf8f81f50c21765f10b0000880b8147062603486aa5340a75b2e064064de33e130001893136dc6746d2e642a941758506e242d764eb5703d87e8fb13022043ac14261b04d0a54082600010b22b330858003720b44c0714ea1e963a740da359534cc21026d5b244176260003cc46f3285d8b6136261200980013e682a50000c4989a6d1109402785326e15a7c9d933a1456c837070b98bb085124244c7bad2ec001889b85b00b56ba5464e5d81107b52c5d800311626ee9281b805aa000bb272ece203db2852e1a82db6e98436909a15135332651094a0001894614bc67a0c02f500a583dcb502af893901203b06ea236e116b1c6da1741a359400006509c80c81203a5baa207352c00188b130fec9d7ead702ab61f141d52eb540916c0e69c411a540c81b25ec2d,
  0x9f33e186a75000d6518d3156e6f0950329d64a8000f61fa3ecea25e000c49898276dd0616219d1b4b990aa502ecbad2037167cbb109a375702944d1be1ec85a9a5310e81e95ba192124240001903acba95ceb0d8900003134262944d2160e67960acc40b33351b80070ad2d09a1614a5d8003130a21382a9949f20b485be12ed3ce21b090c8700441db0e65c00901d2c442c00312626764ce88806e9b8bb000624c4c0882202ee229581d67c42cce9d95cc2212826f190408808740f48310c8d521600279b2987910e15b09594190de33d49e0ca9a03b0e955a30088216001893132ec23c4c04f0a64dccebf10e81e9730174a0e20641022028310c8d5130001dd0982160880b814696e21c293a6dc3690aa1342c2944c0000d21aa949df5d6dc5763591ec3f47d9d42740018931377118583bf12755be952eb940545b885e5d9060cea6e05e2204737c8334565c4540f642c0031262626230bf14bd4aa0c19d,
  0x1a40018904e0a2658ee83b0c46449500052c9696b81506cf76939bcaf842c00019024075eea224b4d30848006264268a9707c642c11d700a2594ca0157bef74690d200102a5c4320f6baea6371110d862a10b0000640901d7bb35884800624c4c48338270b100ac140494202993233a0dc76000622c49898ec0485149c0985889484790b774425f092a33b0601c2e64dc940442eb6e2bb120280a2aa48b80230e69cc4c000032075f125a9d61b140000622f8c4737c4e60768a9795001ed200006274a53a92a480054a63dd06c0c94b9b90d81925f25a0760753912a0009028ab3e52c6f011d34480000092404800028ad3567c6f12d03652c000953b802a0668a97067ca0011bbc7587022a06f254002055348a9561400002989481b0320664a811a5a0d94d54d812772ca495000696b1e9a530024076a212a00004411017706e5c8485fa529d695a5e03aae19f0d56b24aa05109000bb0708e26e27518c30e,
  0x1a4001893131204e1624140a64d49b99d0f22481c03735e2e400311624c4c4388a0f6e15a04b52e20640e87a13c60a23bbc298b1c1b0b90b4d042e1662bf31c3009e00092125b330d8182638b9000e6163b6d37252da689e000c45893131d83481213f28a0dcce8235891842986a0d2558a88190240769514c6a60d8f3a710ea08c0008f7c208e138546f510d294f90c61466004307670127888024f0cb8073046001dd2750460640901d298ca41b3b92a25269503b4b4dda6041e0c008c00170a6b454118530d41a4ab023000dd84f3b817208d2d036060531d61c002ca24443174faf80118006972e03dc536b31505c8b7ab0e029d8b90002792d29606c054a609e000c4989823a3e6765c07b3780da9dcbc32c6dea6860110f74c89c0a7b3fa1f89f21c2791422722627800311624c4c991825dc4c41b99d0a61516208f6e834884d152e042c11cb80f66f01b4bca9a4aa555794a41784428836e1601d4be,
  0x420001237a27f5fa7cd05ae4052aa8c82161656354f21c0021384f0ac42e7ca50aaa3216f8820495f82cac6a9e20800312028dd0dfade5ba5e8bf8824d0765b68514a8d9ebb989a9e164410001241e4d790b00042e6153f64708d6357e0b69488490900015029d2b444969292c609442c00312626ee9c444730442c6e3bc985061b73231b49d10a97646e6b93687a1b800294a754bc8c517b5915e2f45e34ba6272cde03621600189b6e1b93086d382a7e85509b4baea2693b9e582b3342c8dc0014ae9a86c984b1991909000c498981d66e064690ec73013c29cf933b5541c3238464f6bf14c0821652a2970aad2d640d2000eea5d4141d8ef09d542a521cc3a8723803b000312626db8ce8da5cc85509a501ac268284cc1d800189313588348c1447778e5dbb14ca560d82e85f0d85253b19d8300f43a29758c9bc473861a4001893137315ed12a5a2cb4acb103806cde430b7633a9792e2ee6e870abc073,
  0x6dc259a589813ca6a3b06d0c89504b0000d8d9d2a4a10db198f307413c00137a7410a0c5330980000b80d81101c52ab1ca105819dd50961241d23b3360c821560896000d6d5d1281fe8bc4b00026e13c2987912224a7cad2984b529fba855008c6a9700e81c2a5d1310a7ac410004422586ba194e21d011800a3f0bd72098046088088176e6c9c4f0b91a4370848210a73cd94854104978874bc2243847138f886de82c9dd04200117a311782f4579cb2240018983633643975b7a09cdc5772526c212918a2f58c4a0870009f2780de34b21c00189313612c2a9f837a64045720174b0b10c4a9a6f4139860215cd572a6b4b5dc7dea84c16321ce769a8224fce780631040018931371130a9f8375cc438412ee5895725c5725d6139b8a526c2dc06420c1aa35c10d7707c45527cf00b12f1b38579827d541ac70fc1c444041716a714729e2360840034b028084d7b8b6b21d87dc533882dab9ab424893e1f90d,
  0x1b8384794fd75485c6b0cc4043300005ca543c80034e0cea6c7080062442c4953200ab219c27374edbc6906841a3546b2151b8000550ab42c348002f459f1c5c8afd5ae05deec696533dc352c50e2ec0efb2a5d6141363719fa214472ec9091503dc6b69c1965e2c8521404193de076e34793b213c000298968d53097201d11eca89b8791241d19933605e09042ac85821544b0009031ec0c2fd7bb1a04b000624c4c414799271ed7ead702ef763415588e6083549d6ff1a4410005c82084b0530ac4dc27cc20f2244494f9a7e6bd950112e01d03854b37476442b8e64420800312626556239820b61aa4ecbba7e0dcc486c0ce6225086d02a038a525405a25800311624c4dd3ad1104556239829fa1a8a2d019854fc1bae64a0badb8aec12c23c4487f64e2444343036ceed7ead72f26e9df2d81ae3760d20e42e264861ff1040004b26e58a9c8b808511c1b41954b4e65383a01a58e2580001102e529c4317,
  0x62d3833850984db9982e61ac941069012042a90c89e000c498984f26e14e7c8921221e66109ea7eb992809618e2e4088176545298b9af3b84096f8cc65cec12c9390b6405012191aa25800313022b75a3a585bc13c661dcab06fa8997269e069b38cc0000b01d104036044d38744ca2150fa201aa330003e331e2e4005240240740c838a8eb21d80170aacda118855822780008d6704e0b9815208045b98b92048810f8d512c0017a2cf104234484656704e25b4305c80660a0240fe14c279375dc4e6614f90f2129735502083151021f1aa4512e90b0e0e9e899eb10400189313104064a700c8d425847ca188e60a4e83613c074a48cc7ba3866132a4e69b847082000ca67b86a0500a40295358b409d81df6543c975cfd1b8dc61dbac380bb1a705d10b150f707b1c200248cfe4283586e00002ecddde14a07633194cf70d4eae913b03be0c4792ebadd2f27eb7169c175763b319800189025293309b703d,
  0x8b02317488420cba0eb4ed5cc184414c330e0b5f305b93635067cd099d0844b000624c4c888405b8018029849a726cb485b01e33cbdcd01af08441000624c4eb780764c3a5e98219e5370414645c8258c144793a4e04f08f1121fd9389110d0c259afd5ae05c0a8f25aa04a309522993f6501519701741b4170bcb20dd1b61ae3756c42d42f351072eb1a2265b89ff5d90681080013d185f18b91e5280a885e9850601c26e27e23a80a7358e0740d2727c4278003126262499ad4733a074354a31720018981102ee20a502d13c3c9e6ca01720740cb7d74854a3514c2921743883b978b2019500758eac3b331732ea84f000946c5c354c26dd4fd732505d6dc5760cc172d2c47531034b06c0b238583d05c8006b23495d2171fe5d9378a010a83866000622c4dbe9528d45402e8719796044c1286b62e400079124279a04a30b61a9bdcc28311aa9fc6613c001890177100740cca17491a9d81494c2b21bdcf7,
  0x1642f46a4c330ef982304ba3627800044080734c20b523a7186a0001a81e43839a57d04e898b90b66381785d35876e038408ee278002dd604008038065bcc0e512e08ad160ee2e1192318422263acb8971a2f4524900100012c06c0e0cc1ae23070cc96741382a8516093184f3039e6c0984b6a3801181699612c0018909e0b4924201963094fc4f0006774cc29b0413c384000d7880ce827055a26c114c1e06061329f845605118b736a380211e845324835c005330a6159820d75bac096f3039907762c2e0108419709d69dab8971a2f4524906b8006274c8b727e11a35038449a262e4c702f0ba6e98f1db3c01003bc7782635c003129feba4422e88a314d730b96023526198708cf9825d1b58a35000313684110203005fabf8c21930b6474c605d3c04922323245e12c591ca38a2d46a0001c038d500cc0011268999c172000464227fa7718130313c0018931350a602998530acb75813045bcc0e641dd,
  0x117320b6b036043a4003116242203996f0260804f14207e3866b8d789e38c2602f30c6702905798e5842c0e10005012d0400ba6c43f07c99038c0033ba66386112e65d0ba6829062033b90e0d61c20018998633816dde03005a7c8a0bfc03077e560611c2000cc98d0ba2592d02f1ae0002abff7e01904f0003326182e85a4b467026096000229a288d1206c8de8961020096233ba6614d820d413c0480ec992f704c3b802000b9817ae85d27783c90b826e69951b65f0bee862fa97abe46a0001722c807c9907f04d9a30213cc0c701dd542a809609e000c4a4db4205a6785900004cc09722c4606cecee1dd5d22117409e3acb9a298612488c9178b217a3d46a4fa986278000790e104cb5a650222780001b038330d909e5261382ad13608ce54c04ca7e1146bc460045b8381c0108f4229924004000314f83b0c303b9ad1ae0018933ba6614d820022dc2793f9dc5d2211741d65cc1845c8708a64911922f,
  0x6223840e01ba6238c40bdc124238b602d0614d8860520ae658708006265bd430750e74d8860520af31444887aed3547182f32c100211be1c60008718405a38c000e1102f704908e3561301687693603e07cb49620623f3db69c158cb0e1000384718f55cc0bc88b3ba670897416f5d3414831019dc8706b0e1000b10479112540806ba5a0aa4440016fa62431d105201f3159548d25400045be137c045951110004459dd338445bc10113a5422c7a9bd1ea001891862b4154898005883d44790e05a12e46911a620804f0d722200146a910a24440007a0ea22cddcb00fc3d4003131eaa166b88f1c61301790e0f4fc60981193238c001b33801f8870001c74c67396f0e84302905798a65843840aed354718008447e02710c00004c101494b513e0985d0ae1547187a10ea54848c61b08550b8aa2273b47180055eaac89909000c499dd33844c107496f5d21f8102e83652c17307a1e4784c315a0d83d4001de,
  0x700d8cc1102168992c122f859a9501980008898d254540c308fa2a4b2ad9356b04b0000b9ace540004540f6c5e5c00f9c00fd3993245c8ad190b626a000800f84604c8000f2098672253490b423e8ab5832f1502287b3684b00053f25423e8ad5b6b11503db179c603c1ece0254000db54b8920f43f9b4254002998f2a6c61974ae65d04440001f1ea1f59dd33a547855f1860c81d82a9d81980003e8570a43328a9c005a0c0cb07d0011294c2931982244384c09c6f5ac9e008a4b56342c198001890e3a2aa4cd90510aa1383e87b530784de84c08a190cf2c73b0d082051a3161f4002e605e35299d365d0ba47a8001ea38c2b8521a86582002d9aa6cc2d07b3b87d0270d400145574a935d01387a8003bc7e0270e300015c2929832c23e8a82d3661ecdf0429aa168cc9dc09c35000311a8e2443cbe127807cb517057ce692fcaf0e01ed72513acea4cce5330b6b95732e87d4350ed2e9198f800f800,
  0x5b72356d2d83086582c04558c200001e13ae160321862d40018904e1582c8c30882ac67016c9b030581450581640002bba20312e20587b6b314c789242448b9169621f42b8e315600104cc32915283c83898d6286fa29b592484885912d4662e0571c61640003c8761649f00c0b2000c499dd33a5461cc31e1a1c190eb953000c457302f07a98d630800f66beb715311057e89d3331a555620ac2ac2000055b5d0ba4af8008a914dac87116ccd916a2e24a4b9c6162034558000e0234738e30ac158000df1536774cc71ae85d254c001559ae38d74ae85d6139b8a942a654c000570a4e88cb01805a9d0aa80052a0b64d8189581842c1850ba424632ec6b314c92153000c44a924d58823e8a9532a24b096000a7e3d44408526b56c7011a63871856153000cee998f22227855f0550c81d8ec15200070071d3605a0c02b85232c5440008810a5428988fa2a61888d5b9aed689ac540981ecce1b40b4114cb92c,
  0x4c73c66f83d0f06d841cc53eab642ed335304040008019804c0796fb0e33000311654508d783d73e1e93881da225bcdd0701980004787f9c4200003111982004887903f37dcd2be0f654ca141307e4044410ba2408289972338169a48570a4158cbbff31a1142c35a164a3dac8401e23d8969d545a74c5f81f00003c08ba293744a618422a60020983f11042e89513338169d11970301164f9010000bc85a6165407408b3503e2140f800622c4c400130405081f9712a644e6bac48215b8bb05a0ae149d11687fe0596e8582ea1ecbd31e3b923438ade8b041880c3119e34d038800001605604e8a6d644b12489ea64bd000622c48b504e6b4258ce44f060ef1398182c05d45907b8a6d6492176000c45892e605e0f4a01414e2b228708f0ae154965339ae35c56040936060b01751641ee29b592485c4002e83bcba496000310a642c0b2000c44960112840fc401539aeb120856e1645aa288570a4e89a4ad7,
  0x2d2e0648005cc0bc809691ae06c0e0d41eb39cb7888a2657cbe98d6b0bf56b8c911e1c41e02a58a504b882a000c4cf89ba5b1068830c99de324004c50cc185bf4ac2645c4004080960aa8a9ba084fe26a85805400189313a2c03cf81530541126aa4e0b00a800199a2915c7d0ef45c54c00312626b0caa1a03680a8288520f6638fad768ae1766a932324109e402a000c44402c41af39cb78f50e2ca8a103d07898caa87b1c75d8441531ae0019dd332585a400311624c4d61a842d25f68995f60e060c42485d54ccbc829589040c687b0e22b262be02a60000880f1ea5f4440f5000c4989813040ca8b4940282b21918570aa4b29998d1ae2b02e8402d126c0b4ac58e2c83095311021c84b5918c3406c0f11ec8e50a8d51ae000d8a8f0f6d6478a2e45a4b8a980019806df881c9ce5bc3817d3751256b80f5b04041e49a02c54c213f89aa160808004c01e2bb26b9aa100a980007a0f13903c000c458987f,
  0x96d60e00858a86c03d89600112549a983e7129638853df4f831c4e6befa94da4a6b0116a43a63328b460b5c0fa001f88912e01c289d3e526214150006263840f82a12c06c0e16f50c1f4383f12a007c003121a02204387d2a35d88887130e144de8403081f4003112fb44ca800f30c444c6d1511f5d82c99998b56c3d8526b098cce44f0965c5628d00002004b0d02de1d03815012c001898130412648983f1a022043c8d6d46b96e87a5bd39a9985b5bf160832b19da34c680001b0278a819c0f4e6868000622c4c648130405088983f1e4a15268d01b02784b19c89e0b4183bc5909cc0c32c1641842c28f12c001898570a47c9ff8581b00004408791a3d4183bc5909cc2b8550ba06084a94658318680d80c2162682171a434000020a32702568712da05806ac7a8d1586b8e0542a88968f5000d649692246673c7c8d7000c498996f50c32444087aec61cc3051308100211be1920028997d30d5d9df87b,
  0x165111990341164f913000081ff8b22e41147899945c8b5ae0c11e600188b131c21e8490d00e8f8445cdf57c04c103ff2da1f82c1423be0fe098ac09c2c84458189e7c87999945a49870800622c48708130405091125a2b40fd4c9df098115628ac09cf72469991b0d7870800227019ee40a0a23840c4ad1c200189c1250c5bc898630e60452783f52814427163612060873f605a44c0001c0362586811311cf70808e112c00189a862de18c399011c2439f9c024e444c0008f0fe6c8808000ea248b78d0000c4c4b2862de18c6817da2603cc685e7ee405629e07f0fec4b0007f345ab58ef2427388880011e1fdff2989c6fe02298833216480800110224380e11a0fce012721a000015096110224708f51a119df9a7212c000681c0a2a340000630c4a207a80005a0c025c9832cb1407b650bc63470800526a602704c9f0701860d0000f0cc685e12d4fd4c08f58aa220106312c0003ed1511eb14f003f,
  0x149a4b629802204488737c100ab0000f2244b5bf10e0540798006222026e33b09e2583cabe0b677c798552786bd30bb7084080079ac2841c00f96b03e0001802f3384f0003111e6d3c0982035c5099517407638479800622c1c9e2c64be018220f30f7371f884f37ad3c79800622045839452840181e8319b93c87084f0775ba46b1e1e60018931393664c0c0612c038400169a54b995f16a0ec258003110ab4cd6614503eb2c3caca57c0182dcdd0880f4ce19705a174a515e03007c001691e4b98c301f000c441349600407e798530a8259624d7100178709e015813879956026080a128994c9691103f098a64229996bc168010002acb147a83f93203e86c98744e38ab000622c4c0894207ea68c42940980bc4412150cec4899560015b8ab2c7030d6d8bb5d6b23fc7b1d324200188b130f41d1f0b9a022508f625f07f04c3d9af110d64178f32df5b99b30222700d4c845332d72049642e4e987d0f3,
  0x3806ec208080006342f2c5510780213626b0148040080001c5e844b10a1f40000811021e8c9bb0660200000862ecfe2a1bb10a0200031292ac218380f01006c0e006a3b4bdff1602e0445fd4490100018893103e14c2a4dc0360701507da7ea60478f50786480f8001a83d43e84e0a2d55b156e0fa001894956106342f2c5510781448426c4d624c05201e5803e88810ea4e2b5156ae6b4995166347303b22b16a1f40007d2e0fe83e80011e2243fc04516f0c3107d1a80000f81b0383519d84f12c2443c8f32e09829f95208407c0031162657c2b8552786342e99b080cfc223fe01e98cb85180f654a8a8d43bc545ac08810b1506a0000e01e4d61520014fd731521a82204292a1a8000afd3f5cca61f88d4110214953c331a57c000f32be23c449502be000b815f09c634c33582c86709e02d530b224c07101e544440858a81ee5a51626545d194012be00189852a4265020164000558b51de10a1c62595f,
  0x5006c08cdc284cec2783158d38c6a07b672d3c708420806f8140001ba5c079b3b09e0a0140006264452c18d1e6148ab44d6c5301ac0714e41014883191a214a98f3000c4c798070092bcad19c110215a78335d4badac19b2a6dc41893258c3cc002933f1454ad0002a25c0dac540e254c003110f6d013100f2a20022b859a0cdc17713c531454fc08810b1503db1797054e8b13200144c28b62981234201110001542b98d338174199971e6001f88f39b24e69784406203d8b9b537a2146e8006260a183d363c23c815006a2a352832c3546a903e8dd69f4d25c1bd0f60a00006c0ce670cb8331a8001898130400712c08067613c1554716a154ce3a1066c08cc3030cec14efb061c210aa09be0e8214bd8b5000c49ff95a3c0160308e13b41082048d16a0018952a3c256a2b86c32e6701982a00014c2a4dc03806c3e82a0103d69f83c3240200007f80b38c1887d000c4c7a9700fa02027051786d3cca087,
  0x980069ab07d000c4589cf30a61502f1b39b80700d8f5a2a98d4417958b470223f3a2c10ccd9bba2821da00ef7f207c00008114d144848c11acec2785337a1000f833050b98b4ae80f2ba6828c62048810f8d52e85ac10070a7e6e8040003392fc28828000c459dd3200c4c49dcd95fa03c0401e1142357302f37a5a43c952a145ac0d81f0012fca82fe602c000f00062207c040285cc1f409820038c8c4032a9b8cec279695d01e6a3ae903d414200c620450c0c4ac16a2210fa201aa020001b13b21ec309dc3c077c338b5000c4c0881e002b0e5114e91ad244f1723b205a56061334fa8f006703c0018887da7e2d43c8f31ba06c0884f284ba018ae958d4142d90255008c6a87d0001e4b5be10781c0db1ba10a108201b237c1ec798009b806d9abf110b12c6e8002d33708881b31a5c05a83c0a4590ab44d6c5301ac071081234a99e90ec2d40003c2224b0ad18d6b02204292a2a64e4220b5000c445a87d,
  0x3e001888d40fa781a780e01b4d0bcac70f66f8de843739454078e112c00015079172670c305b1de2586ecb20221ec5a82a0000300694e740d59a8d0a5fa3bc000962e0374003130aa145e1993110108d70b9000670c35410b6384ef8b5000c4c38074a262e6711862721ec2d84429c6f4cc00e69e17655896000c443e80d12c5c0089420540c4150000e01d2898b99c46709c87b0660c4de9b510a258003a129c0a02007d000c4589af359e965382635a03529934f3c01ec708420806f8150005ccba0962e90f34146290503e08c08b2aadc42c17d3fab8080bd81f00008d7980501808006b2aadcc54bd874046000b853f2a442c21023000e9d540081aa4500fd3f0785c03a07036d44c429eb03e00188813040034a13234e653817916080dad0f0b5146e280f80044208c8b008000c4dfa8029b2b0c040927b8238409013653c44801f0facec27d432d225a98ae60540800100011d3700e53181438c29452,
  0x66c044091700460018931306a0a5732e8258ba43c823a0a314831054180206a8080000a57312c1980be9f8490180359536aab85f08e2fd06a0018882906a0ad798040aa145e182110e2202149b30803d7a9425ed04d7b829000108201be084000ce186734bd57baf606a0018988d114240de9b258813c2b30403e0a8c02dd604b7981c568b07d58cae91093b5741d65cc184140820540018882a0514382049b01e509a84136040397b8796069f17b1dd5ea184c202a000b997412c5d21e6829ae18c3151021f2280a8004c3976e697aaf75ec0a00007e8442047481f000c4589cd9587370278530ac07c4509011a6c8de8810801101449b5fa03e853340f2034961345cc0780f000624c4c1a827066b45d3b26a6400402ac37fd370142d203eb9969ad4120ba1d42e9a0a7ad541050aa812831164e20a00031103e249ee0818443c89625b964b981680d97ee842898603e0000f82a9fe3c8f08962d46183b0b9,
  0x2f2a29cd04b0f62103b1886b314c911247183b4741c61080002c858332e302080f936210003130dc208b405d108030103ff654b21918b205e13030b9e52a7c044082000c4e9f96f50cb2038bbf1c6220be80f6545c4c4084000c4c1a80e01b2e16396f0f612c389881c6221f01f01040003a0cc2de0bc06c800dc0018999c30ce682584c0f41103708277f2b94305d040b2022000624c4c3b06e60e015dfcae0465502e87159038c100885151509ab40030208002dc01c03402a8aa9a160cbcac68403c370000895b83700d01ca2aa685832f2b02080f93611000312626552570230ba1c52b8e3040222a69358a8061a006e000c481abbf95cfd02e8204ae1100031101a038b7ce72f35d83d8350000201a808000c1c01808010000142e6258ba174d0518c3141a8cc05f4fc2480c01acaac4b6aab961c8e2fd06a001890797349580702944087cd711406a0003708560eb9011ae50e8085a801302352c14800
]

private def stream7_1 : List Nat := [
  0x1161d46816d01a0a4003dc124206b72fc0081325a25a32c0680c02d7be06800311010149d10570ac03d6224d2840fc4b029adc1105c8cc16a1002d4ae01d2e04207b0100001e8b516a001e184e10e78228b598a64906600062208006a4d5912b81484c0b41001ed0f0f635d9c98809c2e40010bab81d0178230800380685a0881100002906a1001e8b5a1e0803dac809835cf018809c0a400311a7e0f09a15516a0006f8e0158728e31e02442580040b8a6d649112d4662b85c1c6108000275135ec2217bc131040008587a8261304449fa26114cc8440012ecc218608144e46840000c4c2d0352d00d40007a0e904cb78881b07a8148000101382798d588f5c220821081e43a0960460a6b71ab6541ec0896e0100000700d2e14420401112c001898961085a01185d0e27e0444540f743c1e9519c00304200010b5b94a84b12c0018931360e00c118050e25507188826b1503db409700600180062203806ac7,
  0xb044118740540018983501affc154ae7622c83a06e3e4114b6b5c0f63e518a2d2368d11a8b406a00273bbf2260d4004956100a57a3dc09812e0618a5ea0a4003130520a8b7d3150c1cc318358ce12ce0029000b154a0110a32b25681806a0000680c0412ba4ca224b40fcf0a99098b14270ac08ad78c402a000c4dd105201f2641fac50540600d02906a03410168444168ef98809c068003132df4c45ad0b50c1cce03020c61319798a06a0014d1e0098138c405a3352b82280d226a64150000540201a842052110b780d0405b6400870f627a7893c10813c7912c30cb98040004b52b82e8840001c83990c08800188bdc124205ba84b2d95b8064b1084001890570ace88292c401f2641f81a0520d4220b52df4c4c21870e73142108706a0000680c040ffd2d04c08861817b235ccbb9cf4803695403987c18c31556116401336a8844000c4c3209e09c21c4416d21c1c97350518c3148355956235822000,
  0xa0d7aeb052dc43d36119200c3b00e4f8a282c003000c4ddf80335ea183b0030013983b0794f6d402c00e5140a40031109e15811c5a07e07c9a0480512ec680f204c00006820b13088143235cc4b03a0702385f97e81f000c444688a120078278560471681fc136a86f99a4b36080340f9340501200f000622c4808812268120cf0280970892e823000c4589a8503ce882900f8b40fe09d6e6692cc06881268120202f50b4208fb01e000c458901e01803c9a4ad090144ce187096ed17aaf75ecbadb8b7018c41d5701e000c1e2d41307e1d83cb344f72cc0700d10336a4b97b0980f65d8280b013a55a947af46e2981e00023c4487f64e094028015ae03e59c1026d0584304f98b3fd6cad8354e7c3b80d3635841e81a000c444001e04c0202985449ab102f0900340a4f004e15808c1f94201804407d0d1eb26dc7008000b154a1885340444404c06a2141553f2421d011b0201d42c1180092ac200682a,
  0xab877c872220e6080b781e000c480d01e04c08c2b85274403c9b03f05461cc48495ccc94261a906a075ffa87ab81c4da5500f6418838c618b33c2008813cd24591837ae35c0d000625546aca0422c100000750e41ccda5500f6418838c618b56667916aa33341a8000b4bd65702a6e0dc58c2f65ee6b8d10880e6d241500020c41e67cd219e0a80031162400c1181102403d75970268c5db88486c26782684c03e448220c97349cc3b029046001e0c5316e3a0e40290001d2b090b03e0018893307e00c0f81d01abac2758995cdc5b0b7020c41c630290881d401800052b999182a0e81c08e17e5fa0a4003126260a97730700c6a5df8676c26226d96150e13030871368a543d8888a87c04282a000c4989bd15361316405d83c81430893318819061101acad415000622c498999e30ee68263bf5901760f20557e24c3dcd36b23584eab15661d8859248a60a4003116244d02419e30e130018421a0110b7803,
  0x6124f80525a2ca0d96bd27982b622bc3d00600189313042014031547e500284ae4004bd1678040100ac128279b2bb80d4f30a814c01b2782003c0100062407810003114d504808d9cc6f809b5065203a06a560060018981201e0464b96358a114288627b2f680980062604c018125aa03c08b3e2c63d4b82c50a2178c7183098bd66d81f97c0756b3d9adcf1575b716c24481480300139a73c0e0b207400311652b140e9340063401180e031626568730a2a5001800624a28b0063046001893075c8bd167a47adea68f00080981142704f00736a46a9401c060beb3e10ad42ae55d0060000e80db1336d1104c3bea666d2eb09c1140c371529235b08732fd571ad8ea1f23dce401d000c242404e92e04dffb2916404c0031292ac202384d07e958c845a01c18c3101201e0454433e95a234483d62dc1468cbac31c1c1439e07aef187d0f820074c100000a4e88079366520fc15188314138261e0612f7273090,
  0x64d34331124b53026392d2521a01d881a8eee1181e479c0780006c4b40c01b14c9820542cb40792af9c707a58e06918a2f250074001297003f9199d3256068003116251092480a2800bc180369834862ba5601208aaa13f024b559f28858c3d42f38e321394ae00f85abadb8aec02731040d47770d6494c3570003c000710e9500e03590e604c000c42067ecfd10f01e001893130d21a803a490a017166bea59c79c0380085e029dd2e4a529d40205057c9200388f0fec9e5b017012054ad94c0bf170f1a710e601c0054201e4fcada880be0480c80800e531e106801317195ca82921cc3003b4e33a0f6b690e22143dc5400e0012f017462015de0fc1ee724ea1d516003c0031100e05c048157bacaca627f0e71703d8784e3510ba87136e2140400000a064a603629252c1d807000c498985360e01c10b3e51060a2380a274089de0750e69bc028009f2c2d86b0e56ec3d88004000c4c2a0534a414427194,
  0x2928481887b6d0c80ba813000ef25206001e9b4398882fc03c000740e2c1ccf9c0ade1cc44008014b1544172024fe0db8769c91503d80f000c4c0a02228e0c54bb8510b150040006252544487f11ec2034b4401201c2e0504acfa8169b800e00188b1294c17cab9ed4f21800934a49d3ac18807000eea172e40154a53a8040a00144787f64e0240a94c8b80c9ddceb00a002a13075c80153c2c551056c090190be020a632e0d13ae26439a8e014000174bcc1d724c2778ae1c40d500eb11de8050f63b0028000e81c4cfd32428ae0e00a311083c03800624c4c0198259601d292c411e03ddd42f5c802a94a7503a04c0fa8803c7a00901901253195c5c0e696aa241e328180018006261acada5a0b20d8cd81f000c4989a884a5308c1012a56e5c2f81e0000500bd2b72e17c0e8000c417a538120224fc0ece50f6079de4a9792e3809cc410351ddc35986a4a5c0013000c441c837012055634e5984579ee94c,
  0x25512539940c003c0031262604c2f00faf6ef0c100f000c49899df09c609dd01da5207809800624c4e2100a00cb9003982010024099dfa047a1758746e35240901c05b0e8ca05f0c129c0400062651d37ac70621cc37d4652f12042aec8a92d03d81c00017994812a8b2ae60d46026001de00f3bf408f42eb0e8dc404448a8d368112c503c0dc04000a52bb0e001e0e61bc040080001882f32979204a5eac606203c0006b8af36e6083600e0002a05109d29a6d9659800d96bad89830f42c806000c45893130d21a82998200b1097200a00f3dcefaeb0a0dc65305f2af0d294aec01e02409a6d0e61be248060285eca38850633ac02800624c4d83cd9584b15444da51201a8fb461100482b9df2f651cc12ea7c60ec129b800c001760740e204e6d1c00d01cc4443e7ca859088a3026001898330600b4a601302852418bab58c6567f0601a635a562140ca45c851fd0260018883458aa227f043038048698d6,
  0x2f2078003110e21d039a6a4e604191b202eb1503d81d000c498987f11eeecdc2715b00b439a5600b4b1280145d7059b89f05d906802800622bbca294b68803e5d13709f495782503b8bc4810c42061ec3c2f243006c0002d87803c36d2c33405011013064525282eb6e2bb00d8730345f807800626798f13850f11649700154ca946d01b0004206502d0580b81101b60e0055b2104a89480e86d1b4ae05d8b657425c4da3840627c008009a2cf05201d000c4d172bb4642ed5d097156a940e000624c4c3a0710e73d5e65041a532cff0851482891201a001140810c43f22546aa01026001892546f80893987382a0140408b67c85c6b20d41629c078001b632e76008000320624ec00a001893139e600c02a5258823c0442e5c8028078630d68892d0110240e01b01f29949c2f015304ee9e4b3e7789d4c80314e40ed348882e61e963c2c0343d117803000c4c07d1f01205c0a94c6571701925a52eb182f88e,
  0x249cda501f00019c361674a81b40d8006251097200a5cc5012b8010372e89b84f0ac155784f9a0ab057890218840c442f203b104470792e4004000096ce7703d8784300740031387806c0481d0fe23d36bbb4e279c3981b0005000986d9b40cc16c8d0380480f4ab0ba074004ac646a3c3081c000d11de0130db368110054dc06c0029958ac8c0a013000c4dbe0223ce9cc3980500019c3605b5832944401b5fab5c048019744dd7704fa4abc2a81dc5e2408621030f61e17921800200189c3c00a004810c818840de69fc12a2845220144823842a714e6044098d54ce1b50e90d95807c3a0711c4378ef23d2344951d801000940a02eb6e2bb00f86da58668088330645200e8014e2068f11e60f01ee918768b207097001000c4da587382a22e2c92e002a95530da002001901b911c5ec0e9e23cc1e03dd2303a001891404a80cc1681e646581901b911c9ce81a3145a3c40f800622044092736973a44587b,
  0x6815063b808000b980f0204e6051c1b85646b187613775a42c0f000622c4d93a976461240881227e5781905d03c078000670b61b1242c11100940781f0e66a25d03226f3a44580f000b253997e2e40503d42384e9225d00f04a0017337c04009d352732fc5c80a38375a1e9c2cba1d80b44c01f000b20100080b604e7581f010000ac00804409804000626009372c358a1ce8f8610cd0925f00a07ae24129a97150f004008000051c1b2304a1b4290657752e92833105abac6d37142abb01326f6d01d4f302600022039a3754c22c840ca56d3309389b5740980002584c6a25d2e40ea4dc128007790f28fa54662561e906004a001be34b04000189b2407ab2008cbe4dc184470883e407c00312626bf56b81502e025f113f33af74a681f06616c0d95b5901b5a5a5458e6e43208b0eab625f1a88793f5282eb6e2bb20d1f00409c9c23d26dc06c0031383a23c41c1c1a2aa9080a919c291118200013ad6334b,
  0x624c4c0e83806c12a610530a8019620079825765308f58ca5c2d05e0251161c4373be08975a566e210db83617d20986210310b5e22207b0f01d10d21b430264030001fa3d9c00260015bca04db592bbc2b8540ab308128375cc09a1384f010bc67ca505e44086210303a6a611c4f02469da001d000c4ca04aa588174cd833065368d48220e89cc22026000c4c4487f11ec9d623bb5fa13cdc4f95fe7c17f02500110a17820000c4989a5a0d81540998203c05c0e44203e001372730e623a6201e000c480a1406473ac1001c10f23419a56a8c19a243811b48550b21314a0700001e0393681681c001518331da890e05758da1a4dc50aa165d82995c0f625a8e80f00004401537005000c4989c245c80297325a296154363ba3049401680f0440153700f00003d39814646b1a7581970ae1807800041311bb8734de03c003130030917200a5cc06d9394b01003c0986d03cdf0112974dcf893983d110064399f2,
  0xa0dc67ec840fe23c488866952e0db1ba0180ee128050002409c3388f30c20a00a0a69c6610380060028f8205c80280300100ab10480039840e01ba5a0269480780903e00400311627051f6855a645751285d032054cdc23023080a083202600188803828091780545dc9681c04a0260714485eaf65740abc309d214018000366a1790735e35e42701c0010e00d8000a80880a30702e979113290433adc2c38af004c00311352bc97884e2ba17962a990288880400001001429938828014004c2070b981b807011050122f026e13d78a505e431c640c435334d9191502287139d000f20200008a1204e19c271828b761808cae3320dfadf5bc01c003110fe23d938202f0b100088d00b3081bae607006c12c1400c00029803828014003126260189c0039840dc1c0014b49496206c0aa23c0998203c0140e001001050122f05dc0184557167024046af19f2c09624b65e414c3fcc23b80dd819a760801800311,
  0x2e045c43bc29652591b3c034b194c86d5361e43a02941a2ac4d8aa44204c000d6194a9c148000ce1b02dac179a22042a501a4ef9758a86e2bb01486d0347883ca0e42e264502030340018920d78829a81ab90520004734b1243c9372c10313f408bbc4a0c8d75b715d8d6c0fa9b5321b4128002570b1508ff03e0027986a0d204c0f8360605380a81964ec5d445423bee21d62eb0a0f35b8aec6b23d87d9d43aa3080980003b508efaeb0a0dc67eaec03f0c13881f000c469107404aa216281203207ca4bc21b80edd61c029421404c542ea1ec0f80002e044a5bbc292eb0e02c80de2142fbbe7673d4343e504a0018881f770a2009019292f081d94a012d2cbac540f607c0001702252ca483b03e0003f88f776074005296133f428013001050122f009e14d78cc25e40e01b8068f31ee3d00901e0017202584e6a4493234e604403000624c4c0580a6971e5d2c7b8f45397e817828609eec820d21aa41aeb,
  0x4b419d12cc802ac5c14800622c8ca11b9074094002509f2321788c400cbc80d000624c4c278560a667578af201efca7900701602a3cc8100e000038135dc07572011024b9a7c937aa00144907918831c6281a432bf40481504a539ee849064764d62fe5fe01c0031293e6a48a11741a094003236546a40e8009e4529a383a5f00498b9dca82b7e5eaf95f4becd2ade5baf09f21d90ba19e3bc920340023cc7b8f40240980062222846b3800f0500c8158f2128a22e49ba0eaa0cf926e16e5e8793d619003800a3f2e8102ee5c8029734f9259540620c801e2299c1dc5bab7d6f1a634e0159501401e00003005028c8d951a901e000d44ee4384540300012551c0280002e051a3803000c49898014b10027900300a03c0347974b1eca701d5fa0240bb4b912f7564271304c7e415420d21d2418f25d7211b8801000b9009af087813c29af1984bc81c03700c0180031262660809cc205e0dd7301d04ab2138a73,
  0x68000400311036509953470740266034b0a47e1f70880f66c412800622044092637701ec40c5411038d4153903600188ae403ab98088127700141283c09268d2d07b1028942b9a54e64b00dc4f5d6a200ab71286d85c73598a64900280058c0f1394e30f6204d281b590fb0232748ee024b2825000c45128550ae03d75b716c2d662981b71ca30a1be602a06c001240b05640d8000be1792d01b094a2404025028019950060010e1b01a45121d291825000c443d88188f30944d78028098a15740760180031300617c2f25a094a5c31a2286c0440e003000c498999d5cc06975b716e03118c803350870249154b48302e8a441000c003130e21d00180610e220fa8e3a8c00c00312626c1d722c95de954400253e0b957343c5e0050090525dc06aa48e3aa0bac048c4632dc5a00066c33203985d512f80030000060a5a405202b315ee803000c4c718883e0094090294e538cdca970f6e3abb507052002a7849,
  0x696a1d6408f029308240475cc0e0d4c94ab954179107190bc667aeb09cdc4123610b55180dabe02a05c3b3c22eb1bc01800626599050cf04800189c325d613812b71ae0dc00b907190412a320641259867814000c4c02cf300c7c4438889925fea301500c000478063513ac040744441340927400c0018904800d1542503e02a05cc8bdd0c731c0300000c09403824028ca5111df00c00189aeb09c921b885a6e0598838c841533c678250000118c8c420e8726782404aca5111df048000090cd1eb0fc128006262948c20a496168120001c43794e007000c45792f109cb04ae8880e617a63c360c601800009975308242e63500697584e6e2dc18cbeb0e81c66288711132141d4602a05dee8050002284833802a05943d4669732401800622c4de9801100516238245e0bb803cd75889604851f040b900500300d30802af20e21d178aeb09cdc5b0825646124088124b4ee02ea250af304221f889e2200ac54,
  0x48227c4cb930609158b1190600009793048c0c0005823902fc17800538a747e82d0003948da2c058001f64365907801106308a12975a54582dc4268886c357014a8a4663dc152301fa1c54ea3217b23c158003a4e3c5e02a001239172321760a4004956113ae990634450d80881c04c00143a811101ce5a9a800e1ec3f0488bc69a64cc236e92ca01120821642f429510b140cb91076e40128000360966104808eb9a0fd5c8fc4b00b2eb6e2058003120bd11413b0700408808c3870a88abc3d11fa3d9c04294ac136a0d5cae81c5e053704a002182870360002ea250aa17e6104808f07d792f15d6dc5b81071913480a47e02ca04bf08802800188d5c73c38c440858b61ed8bd230244fd398389c29881d016000c4989b2752e6a5f587155a7d443b170240646b249448160510a19b0e280a000622c4a1508a11a2419c5710a2154bc2875e259440af202c054d32569b61180300062215c2b3480a402401806,
  0x4a8e441f390044000a093f0940580004808e6a404075088020002c850e058240475cd2500455c035540028e358ebac6408808cdc6771b96c2458135570660a47ba3000a0026101602288994ceb3be0ac27016000c44ba3ec0f41796395d4f41182707b3793e40b000af6c9c0a1650a20581282298412023ae6353252ae550088321644ee22c09939552024050000d5022ad0b106104c0002f0260900ac1157958a1cc4404d06201c092223bebadb8b70190310192c70663dc1a0fe1ccaf4110003aa2fc7e1d38aa0d0003524628cc5d833000c44bb8f50fce38db831000044112223bebadb8b706c2320838c49e00c9450311ac0880008b0eafa0190006231d4092c70e622026be83440b43e0e505846cbab520621042293d06200189085024588154f206008925a5727a065c93872cc7245811d23c2c418a4491e440e824221e2951f8310000e8821d0182de18d89a7280c4001180940bc588af15a746478bf,
  0xc605d792eb7451d1b8c63ab91d4378858b6c5c3d80c2eaeb802000a3ec74104ba5c8029772f000601027c270a6bc6612f209003c028030001fc4789196c6a046805000c44030140120143f88f2f0012612e600e245a51790240100001a5d6dc5b80c87d601c004f30a8a1c0d87335001c24004190fac02000008dc175b7100800002b4b0101542a3679845982384802a6a66aaf25e2badb8b7019041c124cf02d2b0088124e4014000610b011c2429902c0018881b011308240477dd5703d9796c0048ba808000c461904e2bb5c02f0170233691104d7a2a6415808000c44028550a8d9e6116609011c0a9a99d7354a05760b00e03dcac4c604802800624c4c028089840580b8114af3691132908c136759df8aabaea504e91ab05b88233e41cdb8361344698168c820e0cc3e0e5058ac4155231ac0c0028006220700b04d58f3684587502a01cd33dd08a92c890220c4179c715d9d01440b0004fe165f8288,
  0x5e44dcd107900800188b130260166e4c2352bc978aeb09cdc4ae814014071d11638e71f8388741c621437c5b62e1ec09019968895d72c802cebc0e00002a05c04a257849c80d80c0e91be5bcb410a0700047975201e48009028000278135e2b9179137352244098006233cc298540080140301401205c0ab4b7852b9e1c7f2bb5c2bcaeb0bc02842b7158adc1b084d188314a7c8874b2f02d05958ea203cb91018f78d638f760391c703a578ec858004000c4dd157b00e028b185e03614622811444588efaeb6e2dc1b0c635900512ca996e403426b8f536ec00d1c93aa2c00a0001ec3947ba360340002284a5822144402974c0200739571e30007b5b4635707b04d3a6050000be17a744078004a8136ae2335143dc7502f0100023dc7900e000468906711c80a8060001fd9389111f0425b0090182365c005000c458484808ebac275716e2575b805e0081fd93c10122024064b800800188cf3532b14d4b09,
  0x970ac8f79f3128f784e3a62464987223c1868a80900092ac221ba887e0135e5bde722b1e440e40f2e94e09ac7a82c1c73b20380018980a03623c10163038e62bd8515d617a22b71022dc1b096244518d6402258ca640cb9109ae3d4dbb0034724ea8b00320002284a582214440292e4e983ca2a4662e0078220000240a8176975c1e15130400002a1657455ec2885e88afa808a220380018884808e0717200a5cc0801107f64e246080090245e409000352bc978aeb09cdc5b08228611cd438159ec088003130e9250113a22c71f8fc0850df150163170f6064093919ed2d2a91c4382d6c580ae454088004940120540baee696f8de12726c31500907b968088003115ce1500d84e11e576b805e022f4511020000c458982e63b1e403bcf2d005c04be327ed2d96be790f44e9d3ca5d65752cb710bcd8562bec0ff041b23de1d66c4720f03860e80e0006220126104808e070468906715c4031788f2bc43fae4,
  0x151e645808000c4862ba200f07cbe80a0220340d0d64aeed46cb910108f9218b0010001ad8182fa3a80382f1ee06000312626bc5791a25eebd97a98973a11407009017234b1b98642145ea814000c458984808e019b1af25e2bac27371498b057686f0e641c830135601d24a0140bcf461998873aefc07013000052c237a00a02a62c78590149ce84c01ca6cda3bf0f6621f0014000c4d1285d01a7d67187b028002b701302801c2f009866e740980001404c04b9d93c42d39cfa02316e5a07b026002398710e91518b87b01a6d11284c59004c0031311e0154280500013c2b0535e2bc8034c29872ec25af55ecbdcd11a10fe0480004808e690d487f00c001893139b33c8c12ee5e00100908d120ce2b880696d1e5788530feb917919d26e11c3c9a20080018931302414cce84808e04c0900062204a610540331e49f00795c0240bb4b90cf75f1d135d6f28aed3a6e2179b83617d83108381c0fe24447c62,
  0xb0ee68049460260004487f64e244d52fd98ebfd7f012000c45782ee0240140980876c056b701c11144d26020034945cd04c0141e539ac80280442ba25030039c628aa06020003110a8178c425381aa68a300901c02c03c734faefc08d5c5325880a04574c03c60820000b04d70550f23300e000622c481f84d04e068a305401203805807af6e88b2ac80bc64028bec0c6b040888810b3803da646b21147fac67640605d22d02a0018931350a0200d187096bd40a88835cb057b84e5ec020004c393ce880481a000c4589d5c0280640494673a0680c00a50d534bcbbf23e1ec0ad76225504fa9a79b61f89729f6862e80a8008f36124581a00001cbe81803200188b126261500403f09a5180480b00ed20b19900a218d60ce711006116a31246f605d8080003dc751c83922fc0c00045a8c5198bb028002ae0085e2051791a901000188aeb09cd8db8a4c582bb42f088188c652981828ce754d0734380200bcdb,
  0x14b20073672ba5982f80d3ea5e43d80a0011e645010000c4c0396301405939ac802203a0f2c101a220be80c000c45893b60120680604808e0400a88711159a4694673ad6629ac135c3b820af7016bd80b80e53495d9480a95e0240006c746b180680e000c4c039639380280b00d2c5078058006221e5cd14601202c074ad95cefc0dcb907f04c09888012001888610c07a0ae8740ba06c0d80062203119a310282ec43888acd14c770ff16e51a9740891a104e392023ae3006000622c4c4287676cb0609b9a972518300092c6068003116ba0684387b018024bb807030030003598a62dc571c80340002404702ae7409d6e0180503db5d22515229b9e15c2d8e322e1667047397e4e65ec08010000c44bccb40180300031301202c074ad77e5a00b2c63021740616202a0003cd5c216e69cd8090165f8098006233ec2e05b1e4bd97b8123be1a409bb67340a0a304808e02405b6bab85f809000622c4cf3c22,
  0xc4589313304519cd2f75ec0317e810
]

private def stream7 : List Nat :=
  List.flatten [stream7_0, stream7_1]

private def exports7 : List (Nat × (Nat × Nat)) := [
  (266, 0x1000000090040000, 0x4400000000000000),
  (273, 0x100100003041000082040000, 0x0),
  (32, 0x1000000000102, 0x200000000010001),
  (264, 0x1004140414000000000, 0x40400000),
  (59, 0x3000000000003000, 0x900000),
  (215, 0x2420000000000200, 0x400600002100),
  (244, 0x3000000000003000, 0x9000000000),
  (315, 0x418001000000, 0x80020000),
  (355, 0x8000c000000, 0x400602000000),
  (124, 0x40800d800c40, 0x202050000),
  (1, 0x1000000000002, 0x200000000010001),
  (29, 0x3000200291009100, 0x0),
  (30, 0x7100000071000000, 0x200000000000210000005000),
  (28, 0x3002000000028810, 0x800000),
  (0, 0x100000a000900, 0x100000000010000000000000200000000010003),
  (2, 0x1000002060900, 0x100000000000000000000000200000008010403),
  (6, 0x2001000002000da0, 0x200000000010001),
  (14, 0x10000000000000001c00000, 0xa00000000000000000000000),
  (3, 0x1000006060d00, 0x100000000000000000000000200000008010003),
  (5, 0x20020000000a0000, 0x200000008800000),
  (4, 0x80000000d00, 0x1200000000000006),
  (19, 0x200100007021000000000000, 0x0),
  (23, 0x3840000, 0x200000000000000000002084),
  (24, 0x2421000003840d20, 0x200000000200000000010005),
  (7, 0x1000020010000030e0d00, 0x210000000000000000000000020000020c010007),
  (17, 0x20010002030e0d00, 0x600000000000000000000000020008040c010003),
  (20, 0x30000802200a0c00, 0x408804006),
  (10, 0x3001080022280d30, 0x200000408810007),
  (13, 0x20000002220e0c00, 0x810100000004),
  (8, 0x1000030010802030e0d00, 0x400000000000000000000000060000040c010007),
  (9, 0xf4810802b30e4d00, 0x6000000000000000000000000200000408810007)
]

private def stream8_0 : List Nat := [
  0x1365a0490858b22f00044a89217c5a800698fb1540a7000c3622c4233a18c528001405a0b189710e0018630d9fea74008025b6c768182504f4128382b052c516ec2910c29453b3168b3b21500c9d403804cd2332b8c452e05c461a58b4f4c42180030ca1a6657050ea1344a4c88738e2d46cba91791000485810cecc4eced52803a66c2b10c002153787a62f00030d41002de995f8e8de28008410d42e4820a413428478bc1b70b27984820c73843000618c36742638c657c478128e48d678076410001868879d277c230638ca21c0030b1b24c45a85816a0018680c010f4e82bb34c6f5e85b5f1b200185b0d7524c5918094a2a6c0742b16b42a85a633093843b08f8e53c05a8001370b20035d0902106c8db39d3cd040b516a001d9c5313aa503587780726805c2b001432853b30010aa82c2b5e0c8c0030b61814027d08a1e4c5d9ce975344c43323529188dca4e01223d7180e38eb8824511a208d40a9c7,
  0x54c4dcf489b13abdcb41632d208c0f8a78d8dd179a6d5ec210f02080ba3645e45856e17e1e29b06423c000a2147116210630d8780f0000112aad549c716a8200016591e59c491e9000c318681e03a4dd16b102cc5a966af32d0bdc0faf65a4585681370001282382e33a0800f1ce13c594b389610ac38b19ce000c355ac2c2ca59df2085124c3ce3caa574a842d05916a6a4320683d31495c86c56ea621e02339c00222c428e818ce38002ccfba1619d000c31868a5628d9d530a71b6d1da889d5ac674b2ad238f15ca685f6d036c0030c045071f5b3659a589681c7000c356aa9c2cec626f165178215e4aab3beaa45a99d00007c103e62cc2940030b72734c8dc37040adc1a2a614a29c6c81e1b623da8b47892b584ecad0beda0b2822610fad8308f000dc0533e06d208da70db000aa27eb020b2aa54a2ab13a5962e09111e5a4b18235751455c88f0002d5544fd552aac5e4d02c808d5d451572364003d8,
  0x6aac608d935047345993e62d22f2519651122158711b000c321002482b3797d2ef16aa9a0faa855229d5baab82c2f1961582c8ae55d15d0000888db737fe091fa41f734add99346666ae651aba73858c9a000618fad6691b5ad37e111655a4b40b14490ca5742cb746e520d4906f5d20ba3d934738bacb1aec2360025825359e46c0030c61a2365cb1414aa9813a3314e46c530d94e6089a708d000c2d86b4b3c0088f4bff048fd19991b5d2cc975a745d8e70b191b000c320e3eb844b34b2ad25a058a24cc63d20018693791026c4ebe668008dff82483b0599cc0b64ab64d5c218d93c5b59e00002346c8db26e26cb196957408ce72b779cae59245211a0009a13523c0c8e700003cc92291c7000c2cb29671782144930f47a225501c75428215312a2500c09b80004007cb50db000278499652ce25842c5a1b20000f01d620599b296913a08c0f96b910df446cd211a0001502c05023c6daa039cdc21d026,
  0x602cc25e1340b416e724154ad008a806c27a529802fe1260018693404ec9ce227470ec5d1c134000c99cb34925728e3a0427b21648e95e600bf89a0006183642d05b82b199aabeb04ab349e2d02a454035b826566841b29a11d17e3089d1b200185b2f2d846c0030b1b2a9813b2752e2119816c112aae519b5552091a9beb5a0b346c80061ae59a48d96f1056333eb04ac894b9bb108cc0ef8891b20018641464a1648cad9342579b539e5fd2b5833eb24a1048eb006025a67b40a1b2001858982ad12e2686b14a0018585a0b651c4c0009eec7656488604b1a138846602604489304f2e9deb974a824c0023c482090498002d05944d88f0002944788d052fe84981d1b2299530db0465a44d9652372c04680026836d5bcb023626cb1aba572c92290db0007389a0002ce2f042b0f41046c004d42ca36c001282540f45300004036db28a5000c31868a57f28cc8d89e1262986cb4d04537da74a21260009a15d,
  0x4c0ac14b938740955f43b0842384209d57f2bca08890003645289d0002115fcaf2822100030d10816a6f85b13052c0e0682cc54560ac010800185ad5988ad54bc3b45623c422b777ecc0acaba5722100001e03acf0b1cef2e663c4208e0012c04701e03a599884ac5eeb04b189d112a41e985b53315245bc75e6f6d7a92511200186b2704f2309c48b57c1d56015a13a00185b0d178294962b026809d93aa61b6070b34dd2d45ad4c89d9ac20cb82b35642626aa7311c2380030b14c070b316b5ee20cb82b3564260aa2f35ea499d0134000c2c6c82764ea9a1e92c1b61042101c33b1042412c000c2c91c3705c0b41292d56e1086ca97108cc15d2b98065646c8009be16c0e2909ba5accec4111c135278d90012b217488038c426e9631122f01282724290c268bc000e2245a590b62f0004d10422f26e8852d20719809b4104dd530a614a0018a38e960ac16b0a5126ac9c6ab3236364108229a2f98b4885,
  0x19ab50150071d6c454320319823c0030c61a7e4fc0d511a0018630d026a51271ad13c258e19c2088488174890448d43b8609470605033702600185c200484881ab20240cf0460a002661009800616c318682805449044cc90320684747e11f37446a6099604c113e093070c4108b114c81f09e530b0e4d386f570ad27e2b73842080030b1261dd4a0822e05dc4888200128db60930013284616d0f26f4be09111e00185b0c6867204788d4c132c0c08b4c30443ba940f25c0bb89111a0004e08c38646cb684a1221e52708f0001d02f07529e2380030b618f80e189c4c0088468901426f4b808211a0018a4982fb33045a2f8221dc468000fe1f4de88900001802bf77f4fe5ad0870000040140710c00185cde10cbe9812fc5debc54e29e544b95522cb578ad5572de5ce21c4788d610b49d788963a0a8160287970ec972b757c11ccec2c038078b3884124214c0caa6610655d23079c1a15cc5210800049889,
  0x616c353188b31e03098ba98a01591d06a11e0004780a02e21dd789714a1e5273fb0ac022504f401000186502361391db19f86a294000821400018588f8c2a5048a4e08c15a351310de1ac0445411e00185b0c61a1e4ef1b011e0200913175263ddb056116610488924a223c0030b618620478945cc6cd750465d2e0cf288c76c6d0061317521212892f1481127588f000c318688202a038c408f8fd2b42f07560a77931c543701e44188a5287943589d000c318688712e25131a940ee198d0bd2752030478006165fcc309210e0014a1b98c2ed0480779422180030c0ce184cc882000c318688610ec5203b1e00f2b1fcb424e737d9a88252b08c3f87d5940640d45d11c6b6712cd5a204c479c83d4bfd7f2fb7ccfa8c747938608a73abf576af80980061a26d9e1e7386bc179af411e00185ad39ba04c1e0890490561011c640cf04609b6eebc0e18225e8a6d7986011e274660d590204c001f73e23ac4e800,
  0x87013c0500e35c23828800616c365607b7762003f05195c60d1b04b10c19dde88236012c0030c3ba7842f08600028c5145b01405c0d84b096000138253601440030c61a2111b4e40fc6b62d322a040901829449d3bc0abbd8e2e843038b09600185b0c61aa7400b48866c754aaca012021eea364e01eddd87e1012b8c188677b1c60a05e35b1d5668a3144b46812d30140382583c07a9412883569e4f806008000c2d8630d86cc164d9b247a9c255130922785820340a20d4510848764f84043101403806012012ff20213899c1a03004b11e97940c281d63d8f7ad4096000630ca5a87c047800618c361907e939050121b70cc19c414c71441d0dc9ad078218004b33712d582c7f95a2080030d04e0961900852c1f8404610100018630d0560a58ca629622080401501c274c401731e27138b7b0ae15847c7e10f0044a0860100003a07572023c000088fd2b43a0750bcc16321b811e0280bbb665d0d404000,
  0x3ce0300030b6193fdfe80b0facfc8e1b70a13accfa6b1141982e17f8a803406800618214063b631e6f84d88b0ac15e2faf001a0be00ceb33e0783329b4a31ec300164dcc903600c000c2c2802f59a0051e91c378b444281e5e8b4d4daf30c005d888c794aa187c02f000b50f79f11f005c0030b618c357d80b0188d0db91c0b015c284eb33e228458662fe0340718863f3d0ae2515310b02e06c5febfa7c0cb1a48094190101800185b0c690a561984b0560a5ee82663209659432932282588128fd2b42f07560a889344483701a83c8171052852218d1200480030b6181444108f0f324a4685e124246508604541a0093b631e9c44585886a6d8cf050024001858820160300949b94223cbb439262620300941161402c1b433c8f85106613a33a029f21f63fe530120007c0f88fb14400185b0c61aa55222941252843b8604451203401729623c003a90ae032503b6104001861b00f2216309ba12215dff1b9,
  0x49e4d89d4069baadc2101e570b249f82f0002602d81e0e81d4354094dc5451d86b7040780030c61a540d6a584bacb83845b84c22010a9a03c0000f81084a23a3800c0b6168a81498ccffc3632a02c6f4098d37b8ce008000618c34678d035ace00b0003fc81478813000c2d8630d80ec7a562700fa2043fca214e0800fb3c84af984718b31cc80e41823866b66e8965900da0bb1c7ea0301e05a0b6488a49506552dd4d8121a6f71948120000487a8f340004800203408358090005925100600054216805800026b74018040100318e8280580a802c47976b280580d92c204448080001ec3f08036e0340030c04cef645cac0b41783087b1001f8decaa0f42064688614716c0500b03d16a1dbb876f3f821be459a0c130ad199c180342d302cf559206c01a3a0748ec3f402c002d43e27bcf80af01a0018681200b2adfbc8888efe83e8811121fc134bb36e095febde595234504b10bc03006bb631e7b04d85c,
  0x2c001e24a09b20f1f109a9b09427d8352a1318430000e80c81729b8d81dd8b074000c31868079409c2683cc7c50943f4d837a1b4d683d4eadbd3f27f1c21d0004665b2165c626d1d63a8749fb0a20018630d0482100426d945170e32c60b20d81a8744e2255a73cc7c53603681635a04c288d31b13759c2013fe2b0569fd02c00185b0c61a10c2d4153380784301f043320c20a112e93e5b01e000c318694984a23a501ee2a06b4194dd0d80f1c1a5110c0000f1c612a0d96445e0200780009b0962783a2b0562aa249882000b580f38d52e07cbf4dd0e80920aad97183ac750e93f61d00001d2dc71936ca22fc0d81a8597891981e0515301b434c430e80000b25d4b004c320651a68ec468d81e47fc288000fa1fe699bd04812c0005a0b6211522b57fea98de9c605e0ec1b2c806a1ec082542744d9278850840780f0000b6aa021800618c365627003a1f44087f4e629c0e33d390c81640360212458f83b,
  0x52b2214b89e1360741b2a88842d4090005ace341b05137a0920ac165b2165c60eb1d2a15431fc1640d80005104871936bed076dd02c93591535e3608d88a1080988210af104786d53035d031fc1e01440030c074fb41d88d4bb22809ce60d08d06c2825083c84780061a340689f49042ac468004a2cb1aa4896de2080030b03c144121c64da0ec2cce56e84d64546c9af380211550d09766e8974a33201b00003807958016562aa249816000b59c6816974ef0120361049b4430598900580030d0b61684c4482961a03aca14b13744100061a2784d9c606c0d51b88210c0d80030d7649b53aa360de1666e81f886528322582921a44300061616c2d075076ec9d83ba2a096137a9a0781ae35882026218bf89781909873501500208000d81a6e744300019ee759c3c31040000e816104058004d337a0900f0006160794b85103e0900b26d0b21d26e8a110c610170369b51b23747f0d738221b830d302532064,
  0xb582cb8d7183ba54a851a00ec000270c21782d150562170f2027000c2cb816f1140d80030c61b36e3045f11407d983f22340f0d69250bc1095f47a23aafc2e03b5ac915c688810ae30e48eb1dca1412000616c340807e0f62000f2cb8b25e1482b010609d4b81f06c075de0744844684f0243749b442a407a0b356785910c53808000078f19204e09ba9d43a00010802017a9e13c25428836048a8136aa10b20d80011a078495f40423801440030c61b2f44200882a67136b020e8215204b30784ac1b0002dc908bf085078900178000cc16c33ab1285110f205c04e00185b0d4e727d4b04b0fe1f59e01d3900ed64126090040bfb1f80c93c9b0426ac4ae2d82111118c08000616c3186b5003ec7a5cc9f040a59cb3e60fe1f4c11796422280b02523519827ad99dcfd8939ad24aa6c2085e044ca1d39461dcb59c638d02c000e29c208410494816000c315302704c0481787e1001ee2e4591061e80b0a7,
  0x4240f0003f873e9209584d0760003c816016a842ca6d02c0018681694009d4ba6d03e091e603b03a571dd06f0d310c0b00061b35e6c06d8fc5426e8653d622d4c82f4eadbd3f27f1c20ec0003009a8b8178000f019c30c2503f0ec231a0048541cd9510ea07624027000e0835824000c3186883118220121c603eb200b1e88fa9b5f106b65710cf32751141358e1895326b80e8640d254c0b00031e6280e824000c321288e35c0327105b29254234b2a02c00185a3f0f80d8de8790260018582402c0700807a0f85b00800002009660c66560b640981000046c0b07c02c0003e87e93e0900030b0485e11e0830f204e6d827778484dd3c10260001782704e001a709a04214417800618c344f33c04eef090b640a0f3cd69259c01215f1a40dd1515fcc25ace35c60ee1d604c0980004a0741781f043321d0c6353425c2c2406ac0f4934f20824741380061a0d83d87952c0741208304e0ed589e30c0170a1824,
  0x8e60ecb997612028cdd1b80600400030c03a0ec0f821743105fda71634059201b99ba5ed96894076001f9cc02dd2d8bd0954865c44803b0000514803b0b61995f94202800186a9703e0ec0e83c0cad49f147d2967a22a09054218c2cc784da2501d8006189c40b3892dc9083cb9f4da1ac1e00007728032c7d12090cbf4b61220ec000162fc5b84403b00027c4897a02c001860168e6a8405ad60b2a5dc69a34da1080f83b1da9c56c08c2e607468014028001868620ba7a04a17165a24045a752ef2d84883b000c3186a711185d0f597113e258340993d11f8349530c8a641d8142560c026a480280003cbfb08c3f80401498a3541e2fa6043846f1716252fc4a10820e2dc2697a422870718b91ea3e90e9dc3b2868778b32142b42811622e4088c21e43e40c0a000518a35470c40a00002803c0780008427b4253885c9d83a02cc28000618c35442871a61080003c1ca74ceb10b1be8481e0003aa7486f90b,
  0x352a40128640428ed4d36202d370dc97b128cb40b00061a041480270521980594e0200014b81f4842463f240319382710904ea0a40001d04a0840fa9767c19c2d94604e00095a4206024520025000c31868100241e4e308c12022d319897640943a86604e7b4ad45544aa6937bad122bcd5f8f71d8bd56b2f871abe56c02903f0ec22501818a00730100013e5280fd42c4508841b05200136a970ee1093a900722a24698250005d8b988b0240018630d03a0401380b3bc1e4e308c5340849588e0608942dabf2820400029703e108959000600403c9c64da2304808b02872448a5053004838cd89f60bca80650200002caa10280014d0d59503f469a8a5121dc090008e6a842c9a9346040cf1ac0ca04000069450a61b08911be3790920b20a0400030c0240414abf9685081139280fe22566bfa14c0a41101d63cddd24b4159016c062cf018001858106280a41581c98248c06aa004aaf8170130fa0503d07c,
  0x428d508002b000c30e32930f304da23349cd1ccb148616a17c12c981240f0210df4208308203c000d78e6906084000841076bc8446f83c000380724bf04a001860252560c00c09011822d308428353981e27703000118a2e0da17d9584200106a7336c0780018630d057104108252560c00c090116985284e01227b415800056d88108429b80f0be82b000c314d24c9cd375172610ecc54210006182326e2934c3068398688a00f0000252560c00c08c12022e4c4e044a0bc32c1a6d80ac002484962440c00003804c3e8100f41f239a90016a840a2d635268dc68650c81a00b4542e65d979890146bd63f187480be03489c9c53094d3ad4eca6c4a0ec1eee0d6c2f90308e4158d442c2c41e0e61ce85d3c106020000eb90820e84d0b8b70780001d82b1cc39d079d11680ac0002b41c0ac000bf1852fc1d8001682e8859cf426388158001fa1100c2162660a53d2791ce060000b417442d06cbf1c20a40001d,
  0x4362ec718e53b60980002907683c6050604e000258260fc200de826000c2d8630d3909cc4700b04d1f8159de28f374a507904e0781300003e08593c4105e000a488e0d8540158000d0a6ca8c760601c15f88b1187254d3ad4deb58488211d83ddc6a505b03f40b02542c43086b6004e000891144f80940033a5143540b0006160349201d03804c1287d0f41f239a9001605263016026000129c89442404608b01609a420272940ac0f82149e9494d02f7301a8d51510d60940008e2568b81802b0001a0a8a290e00c14d2258121a4138000cc16ca12bf04c00013a9004a00185b9362809891aa001a11c252be05c041a135a112074159bd47f24409a910f2d119a4738b402c0a0b58f46a4324fa04ad5c1e08c084d786fa10418410080004964ac4b0304901080036c4ee0f00030c61a0ac0c02187871d89ae95d4bad6b4df71aa5c1e0904c25f4c288b118bb5ac4973203b47a4e60c42456c2ee3527783cb6f,
  0x9b4061a1aa052c0740b3f31021e83e4c08ff1ccb616e2f5380472a1028255c19a635668d6b17103ce344824575b388190ec1fa93013ad84322c10b10a6b69e472814000079ad9d43b42e00f0001863045ea1303c00185b0c61a70c44ca299e2382180b2a11f8a382b3bc5266eb2b8ee501c1a2c0f2071d68975ac0ca7e0ec1fae354d2d802c095458fc1609f50b10d02c0008990e2127500e0000f62003f01e8b21e80c000616c355f04a08e04da135a1120600eb1e2489cd530a70260000c43754c29e5107e1006f40c0005400b80c2a614f289f24be03000185b0c61a0353980b9be77a228795706f55b81825a0840c0000520726081376f2b00f87e1012f40f07a02600269826000a801702602604c0040727a07c14800616c340e81c05e099f9cc01021e83e4bd8e65b0b717a8fc02d50814970254d5ad63465c5c68691208e8a9a5b0613183224c75a8e4760f71fac9d6c0d304e859622c3584b00fb0d5,
  0x86c020080135aac0c238496082240b30598a018c9c3f248bf41bafb880f8011813000c31868104be2003f1bd02c0018630d86c0216ab03608585828062760500030c86c020082955aac0c4487d6090482082d922c15734344468c97401975cf9c310130010d8042d5606c1182b074ccc2008000618020028075aad2a1fab45cd0d0248410a60b5743df349194070627ce030002ef57602c0030b61a210042fa604bbd78a9c53ca8972aa4596b195e2b555cb9c0602c0500a8080132470f55301463ca5805b4214eda404000616c318682003eb2da1cc325e09a6d029276c6d502cd016fcc4087a0f9300f696c2dc5ea702cf11c255c1ad634c6acb8b5c71a078480e102ceb4760fc1fab610c80b0002d85f20d02c00185b0c61a059b48890442382180b99f100a29602a11f8a3cb73bc5265a2d68ee1e40e0ec1f83f5c68975b0865328250160018681468429cd34a26e820136814000c2d8682003f30c97826,
  0x380021b0087deb5581803608ec182818000c321b00802001c024ab5aac0da107f608c1519019034cf4e304858f1c162be284a04c033e66e205800436010d496ab034eac126eb05392e2454813000c2d8630d86c020062d5606c11829ad026b680080281e4c21e84901800186c3601004009ad5606c11829925e4f297843d00e011a10160a50f80d3f158abed63afd35004c0030c61b0d8040106b42256ab0300cc118f3054e670cf6b3532ae98d41c85fa2717dc970280880d41a9ba24cbe88b02c0021b00857a11c24ad560602d5e304026c14c9afd5f60500b0067c10fc0c813000041ad13e0080580000700b0fc098006170d80400c5aac0d6d29d5b600401304260c1422c0f8770f5730495d0fc006000616c3186c360100316aad7606c11829925e4f297843d00e0121d03732a1c02e8713265356383558a4bca601a022de8060000100415e80b57803009b420f420551803956a94ba84901a0300030b,
  0x50b558181302cc11829ad08e6a17eafb2784f8030130001001f82002c00185b0c61b0d80401002c01003ad560611c1f342608c14c9afd5f604c0a0400324f490006064536561950f62003f4259fa5e0e349413604c004360100598184007b1bc0b000618020082db0020096e34804f1cd8f07b5ba7756f8280000403c87a49a09c0030c61b0d804010040b5581847608c14c9afd5f604c9e00600b15ca6bb932a0dc173e501c0983e07a1025c8ba9b11340800030c61a094c79884be26c130006160403d87e2fef204d0250010d80401000e0100a00c5aac0da12ca032069f1be55980181719332a1c039c25026db44007f9bb1f80980086c0200801603cb558181f608d2182c9d0391c02413c326bed7e820000c3186c360100400300529ab5581b4252aee58207d63ec162fc708581200f80086c0216eaa35aac0d6faa56091a18281e0000402031e0381f03d11b8e6248314a10380000824d52e1e430c73,
  0x5a2b4e6e81c8e69c8ca85c06e4a4dd00e024e11c03755a828809000618c361b00802001d6ab036852ad8207f0fac15192ca0320696733d5a271963ac57c46541b9292352140314d0b89b5358665a7375bb09e7489b8ba07b0d820d3188a7eaad95a25a02ca1863ad43e2058000fb1b03fd03816000c3186c3601004d6ab0308212416b0403cc14d683f0800594eadb004fc2082e8012b9a03013000c3186c360100400b2d5606081a430463ca55829ed60f0418482a7000acc9afd5f64809980e02c0018630d86c020082c70900794aad5606b1402b0463cc14d73b96a477a508850560018630d86c0200801e614b556bb0363ce358238c5b0c156cc083bcba03d0857b4b993924f12cef81484870a72c6d02a0010d8042d5606c11829cc32a4541480086c0200300523320d6ab0306eee58219560a0800030c61b0d8042bd08201c8f4835aac0c05ae6868c11f8ae860a064d6be775c1880b000618c361b008,
  0x3a014c794d66a1ec2e1ae2d8e9041cdd3d80580030c61b0d804010038fbd4aad5606b2802b04598c7983c9d61337569a723822584b8286a498ccabd306e67c1400086c02262c0d7000880e00c5aab5d81aca012c296a3a90500fdc6acc0e0f896c1933e0e54149151f686014000616c321b008020ea4062d5606abd822ae60a070ca83774867c3e1c552e2503318d4ca270140006190d8040105940640381a038b5581acc6852ad9e3e232a1f43f83704e4a8cf87b05005a2385c02c00185c360100880e81c607189f31c5304220520368f8ad1730647a914034028000c2d2117813c09c000085e4b55e501c2e72540b06c75c1a0f20831107140b000010a616a89e32e714340883c80580001c050059f793a02406c0900086c02162afb5aac0d63afd60864d8281c0010d804010024b296ab03678c7c40b48598a5c0300566a63cca87b06ef20090006190d804010594a556ab03598014c92ce93ac789e027,
  0x560000801c7de06c0b33d1029280b00002c070150450a44cc074c00500580030c61a0709e00600a5340b05c02c000080070040100e34203a0ac3f82c0a4fc40d33c2727200331e03a0000e01438c0699e02c000c3186c360100401581c85ec0c290190344e491006064c78f69c83873741409c56c9815a0224a26144a82b000c2d8630d0100400e0145aa0640d3e37ca0181913929b2582e07b1001f8bc16c106790341970d8645eb3830693bc1580086c0200805706e070932d5606c11829250360640e8450a40a01507d67809cdfa4b114d940e8006190d8043038fc7ba7a8a80540026e9c212c25d28028000c31868100ae4ac9481d29a1700b07f6787180e8006160200805792cb543d8800fcf20bc0a87067903606832e0580030c61b0d80401c03cb5581b0460a6b42003f0241140b002274fbc04812000c2d8630d86c0200801c5aac0df8b0459405982ace274b440d8280fa2043fb1f690cf0c0a97,
  0x5c0021b0085a8c296aad76067c1c6b041eab6182a1539843c1600061b0d80400c02404c27ad56060700b40f32464c0eb8077252c1580086c0216a2d56067bcf80f503a0018630d86c020080120e61956500700ab556bb03598e3607951037374f14a10f8e45d48c8044c296a2d84c47bce64251602b87311142e058000120ba1c43801c299118108117f604c00436010c0965ad560688166012000c2e1b0080200316ab0355ec1157305038c1e078133240481d03e3261c0ca81d02c4e2628067dec79a43c093cc2414380056a756d80953eb720d46701800185c3601004157b3b5aac0d5724660807182a4a32a2724b821044f949d0320560021b008614b556bb0371ac116c30539472c86028000040200370384e80b001012d21f7c2d006058004360100580e2d5606b7551803608b7c15b0508a14899ab45cc029ef80e0500a934bc202c002600280500018630d86c0200e13c5aac0c02b0429ac142e19e,
  0x6800185b0d01004838af2038bc1e614b00c04410cb925a0cc19000616c3186c36010040060125e4b558181c5e0c1182c70072e482b99f874a756d8010040bc242dc248c7a0829505464cef3f00122143206b5d04ad21a9b5cced1ba8210560021b0080200300905809e1196ab038e103c1587d1021fc178133240c23080600b11ddc813000c2d864360100400601257a01d6ab03016cd5823054640640d33c0611f43d97891c5b01c0832386f816830000c2d860080200300906557b39913b42039108058382384c81682237ce24540a92e93b841830000c2c080120fa2043f80100460c17800616c321b0080200300904f52ab558181c81e01c02b044d80618f307612b29672d15a60ad4eadb012a7d6e465936ba01607910a1e97319231a618c512d13825dd2873326075c002e8ad0d41580086c0200906b0e0b556bb03038579c6b040cec1417193614b60161cc39443c16000618c34090c818a7cd438aa,
  0x56000080120ac15c1529489e071d78790426c5da01f0010d80400c026b558182b608c14c903403a07dc9013000c3186c36010040092bd5b60040102f5aac0c0e00b5b8c794ab047df1f982aca012b38102d1326b4c0eb8005c57c3381d0010d8040120e61956ab032a2c1207b050400021b0080200495e830026b558181c016061822ca60ab39688160fecfc0f82005a07c0030c61b0d804010024af5652955aac0c0e00b5980158249d63cc1d69b0902c64c0eb80296ee40b00002004803cab6841f43f83006000185b0c86c0200800c024af409ad560607005b0460b1c0188397241202b99f53ab6c0080205e64d6e12463d0414ac9d4d10c8320457e0024429c15d06292192b12eb9841bb47440841a000010030092f2056b55780700e2174ca0340721221d02b000c321b008020049790325aac0c0e2f053a0040102f608a7d8f01852ac1583c9b8fcb283d3cd612b3848ad1530b4c0702c2af19450033,
  0x6f80540030c86c0200800c024de5f92d56060700380502ac11f7b1e690c156500e4d90c8c9ace71e474342d103e116272d30c006c0ba8f10ee01bf8977140540030c61b0d804010024bc8182d5606071780700e21758219760ac1c1229d00200817a9f63d0414aa6c3bcb298487a79ab3848ad1530b4c070290581ac1b95e1400900030c0241cccd81c06655c50029000c3186c36010040090715e4b556bb03038bc1c6b0488cf3182b0700c0458f024294eac0cb482bca55361de0cee0184baf10b1a16c30a0660ddd182904800186436010040060125e4b558181c5e0c11829ae06e0c4cf8305b60040102f5b8c7a082954d90ca3980910a62895a43106039973c576ae88108300010d804010018049793f26f2b558181c5e001c02b047dec79a430559403a3f2ce78ae3d6882b5a607c9301b9ba6e9da022700dd56a0a23260c000436010048242d56060718211d60a104c981f0d007c000120c01ad9581c,
  0x63cd20f6c3075605910a8f67c214cb224654ea00d8160000200800c02404d6c85c5aab5c0e05544ca51c6b3e718661c00c86fc0580030c86c020090070460658196202a0018630d86c0200901e5aac0d8230535a04c2003f0486480a81d02c0dc2446832619409800618c361b0080200495e81f5aac0c0e00b030c116530559cb440b34800c014a6bb902c0021b0080200495e8075aac0c0e00b956d099ab040fa1fd82c870320699e01f7ccdc40f800616c361b008020030092bd5940196aad760607005acc6a4e34ae48a6ccd8c0f87b2f05b01389e1060e0199224a064416ae87281bd35ae61ba25cc01cc1ce07c0030b61b0d8040100180483eaca3d11f56ab03038b31be89e0c91a01c033244940c882d5d0e5037a6b5cc3744b98039839c0f8006190d8040100180495ead560607005b0460a6b81b8310911a0c986402ab6c0080205eb718f3ef52a9b2192680121e44292b5366352180e0d02319744e,
  0x3766c53488502a0018630d86c0200800c02404c2b2ca4be0a96ab03038155660800fd0c207c610020600736e04c1140c00086c0200800c02404d790565940156ab03038155782cc6900a969c3003ab6c04adc03c66842bbb9e81b14d82e7a2b51c50723262880e80002099e3987b03c0018630d86c0200800c02404d790565940616aad76060702aaf0598039c6b6e75e1141299e3112641585c0d6df4ef3d17141e5d61b95c80740000c0261502a92201406dd7a5147c2140c00086c020080125aac0c0e3048aec1402c0f6910b40b000618c361b008020030090135e41580aad56060702aaf05b60040102f608fbd6e31e8fcc14049de8604ac9307910a03823849482a514d9936fecb8358680e4a662637c0420980a8006190d80401001804809af20ace49f92d56060717803a02ac11f7b0501c64db704502cd081337400c085ba9586cc1b00a800618c361b008020030090135e415802ad56060702aaf0,
  0x5aac0c2a3a963c65e3f0789baeaa3b07c0440021b0080200300901357a129652d56060702a80b5986541b8310ae0aa182d302e0780f82603a03c0731e2440040f80086c0200801200a3200b2d56060718f2ca31eded6609c81e6200f8006190d80401002404d65006192b558181c598c79f04a732ae00070211ef005304a5138dfe7181e0010d80401001804809807004b558181c0a8c100a30503303c9013d062018ca81d0ca1ed2bc948582780a00061b0d80400c02404e4b2d56061518230581e9721609e03a0000400c02404d790155aa0702a0555e01c03885d32c6502383a6860756eaa3006b7d52c46334a754f815000c2d8630d86c0200800c02404d792d55aec0c0e0545e0e358212374cc15838330640040102f63cfbcf680f613005e292d5300852f82e5b0c28e61ca21e07400436010030090135e4b558181c0a8bc18230532a15c1b83102ab7551803008b7d708165c4b29672d103a0618fbc2
]

private def stream8_1 : List Nat := [
  0x608e99829cc32a728878040010d80401202601c0100401ab5581b0460a6482384932605001000618c361b00802404d79015606071783997e258406ab45cc044033e67d203400436010030090135940640d2d56060702a055598f889119506205400008024bc80e2f07df0bc0680086c0200800c02404c0aad56061518230581e6482384932602d6eaa30060116faa502d14d652ce5a20343e88163f0b22f80b000c3186c360100400901308e1280c2a35aac0c398780c2a9db31a2554034ef47e03a21569c76722ab07b8c855a7d56a00d0010d8040100180480984a594b558181c0aab30ca8310ae06015005860b4df001701c3186402594863dbd88c0300021b0080200480981457a1296ab0303802d823ef60ab29672d103e1f440b1f8bf0b00580061b0d80401002404c0fabd094b55818650e60800581b012088adbb966a1e00299763c9563f0855a6e447b8c85a87bc0f80086c0200800c02404c11006,
  0x86c0200800c02404c013bb02c60d6ab030a815638aca860b3018c0f32aee40380086c0200800c02404c058025e4b558181c5e0c11f7b05594b396880405ed200300588eee4ca8316b247dd30040010d80401001804805807008b296ab03038b323687032a0c41c80f23efc80331e8fc038068040000200601202602d6d8090aab720d46701e001864360100300901300403810aca5aac0c0e0540ab25cac2cc8fce1a0799232b0060d3c50d80e40da6a65c91dc080e0010d80401002404c01049094b2894ad56060716600e04265600c976ff38cd888c01a00185b0c86c0200800c02404c058025e411c1d04c594b556bb030381517812f598e35d301b01e655d0ce60e2659e2948928a743db2e53f1fa564247030060f0dc008b60628c990129c7c8040010d80401002402c02ad55aec0d8f38d6091fa5630560ec2569b80614b516c00432672c380282187c4caa151f001c0043601004809af208eb5581af0,
  0x8012004004030076900040030c61b0d80401002402c0100302d2b16ab030380116531e59800402c0f34a535acbb932a0040030d86c0200800c02404c058020060196ab03008c798247e60ac1d84c1034ab2824ace5a2b4c03b8081c024ca81e07201c0030d86c0200601301600c3387866ab55818540aa01224996012c120d30532669423809000c361b00802602c01b0a5a8b556bb030087bdc6b045b0c14d28478da72c038f802e86088807000c361b00802602c01ad56060118230534a730ca8472231b40380086c020080120160096eaa3006b5581adf5c2a940b4ac608b89d88800fcc153480a69001c0180086c0200601202602c012ca0020156ab030381502aacc88f03ddc9956b20c4c913923e0100503a09cebcd79bb10a0280030b
]

private def stream8 : List Nat :=
  List.flatten [stream8_0, stream8_1]

private def exports8 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 10) (bits := 10) (mask := 1023) (perChunkM1 := 255) (steps := 900) (fuel := 54) (baseMask := 0x54000000000000000000030000000000000000000000000000ff7a0000000000000000202300024080908b82008400090ffff7370246180000fff001844004020bbfb33e611ac90260719122b8b0000dff6b1be390d0000001000000000000000000000000ddbfeab0220d88fffe69fc180fff9cca9700d94eb0d0ff8380692f3fc0f640c0600ffefdbf20f23420009eef7bc0c04000dceee3c0780800efefffffbff000f3ff7ffffff000bffffafffff000000000000000000000000000000000ec04624a29f3f000000000000000000060c30d61061bf000000000000000ffe400000000078ffe80000000007000000000000000b5ed5be827c2957ffffbdf33b558ffffffffffffff84fa4bc76efe0084ff7fc72f9fffe60000000001c1) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 54) (baseMask := 0xc0000000a000000000000033a1fff0000000000000000000000000359ff7f08840004000000048320000000207b9ff2248401010b7ff7247a5e0050cefff2408000080f7ffefb7e73fe9b00e0795f7338bcb00fff3b195bbbbf000000400000000000000800000000d47a8560208143214dd200404fff088e4b89812ff6e0ff81a0ed2f30d8ee8080e04ebedfff2baaf94db79ceefbcac00ff7dceeabc0680fb79d777fffbef040ffff7dff7ff008bfffffff1ff000011240210600000000000000000000ac0caecae9d69870000000000000008395c60f610e1ff000000000000000ffec00000000078ffe00000000007900000000000000fefbfff9f9b10267cf13a231d102ffffffffdffffb84f24bc76efe0bffffffffffffffee2810005081ce) (importMask := 0x37ffbfff3ffefff7efefbbfbbffdfffdef7feeffffcfbeffbffff5dbfffbfc6ba687a)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 67) (baseMask := 0x2000200071ffb0000177b173a10770000000000001bfb00001f3a1f7affbe0810100c20000008170000001000f3fff2000403050f9fa6230040714000fff0009c0385031fffd291c3b31400f0799a58ba20a00fff50dd4eea52002015000000000000000090200000c3006a3a50fb7202000020414fff000687880defbec20e01a8ff7a98f0ee81e0e5ef36fafed7fbff7bf7b8eff7f2ddfe00dc7ee3e2fd7fdfbfffff7f5d7000fffbefff79d000bffd7fff1df000001f5000c492000000000000004000ac0ce2caf9c698c100900008000000a39bdb29770e1ff004000000000000f3ec0007806185ae3e00005006187b00000000000400fb9f33ff77b6107bcfbea87db404f377ffffffffff84fa4bc76efe0bfbfffffffffffff70d1e002b81cf) (importMask := 0x6bbb5a57bffe777bfda4d2bbbfbd2c6c6602721f92220ecaae588afe9205910afb0477c24418205806000080452089b32a0995252a4c26ea11088d103877025ff73adefc8a06a)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 59) (baseMask := 0xf037a1ffb1ffb0000033a1b1b104700001f7b1ffb0ada0000032a1b3afffa0800000000000000000000240000c3be54308410010ef7814e37af006400fff337ae0283036ffb9affc7308e00f0788fd9bad4e00fff3a28deb1920020100000000000000000002000000041613c00001800400000430f7f14a97e00de56ff527d2080700079d2ffefa06c2fff7fed7a1fea003cadffffd2ffe792deffebca7c4fffab5ef7effff000fdeffffeb56000afdafff3fff0000004400000000000000000000000009008e84ae98308c0000000000000008808eee851a11ff004000000000000cfcc0df7a0070e85be00da5200187900000000000400aeda95f770f410d0fee3c605c810fffdff3effffff84da0bc76efe0bffffffffffffffef5ffdc03da7cf) (importMask := 0xff5ee38b6dd835a8fa73dffcfe002c5ea69efdffa1180204cb44480ad73e2298fd8ea8bb2fdcb6d238980185301320ed345258e5ee4a9e57831a4c2f2e53fd7f7ebfa5f309bc20e782441aa050844108c8073884b30425fda57f4f3623c1904c11397f0853f39ecce8c387a)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 61) (baseMask := 0x4177a157a177b00000000035b114700521d7b0ffa177a000000001f7effba0000000000000000050000040000ff7fdc75b441020f1b87c693a0000000ff94e7bc0203000f3730775b005e00f0791771388c200f7f30b0c71052000000000000000000000000000000423160532011c108c81200080fff0c6caa21da0fb6d77d2248fff8c7feffbf08ffdfdf7679a6806e40dbbfffbf20df460070ffef00e48fff298cffdf95b0008d8ffbf695f000ad8eeff785f000000000000000000000000000000000e40cf8daf88228e000000000000000a08ce84af1679df0000000000000001fa00ec520018e15b800ecd20018f100000000000000e5bf1fef069059c3ffb76285d552ffffffffffff5384fa4bc76efe0b6ffff7ffbfffdfe85d7a8026c5ce) (importMask := 0x7b7ffffff1fe2ffe5b830000c01aa0c23bff7dfe2bbff7a3bf59ffefff4ff02008702600013dbb7feb31e200008dd9aa483a08058402008000008c56c07195802e3b26b98f2d290800208300110c510060a176b67f27017b7127f2ab62008041019478910184fee4c182050460000404520c0a77e07ecc507ca270680001c1ef8771073b393cce89bf59)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 63) (baseMask := 0xfbdd017a035bfbda0000031b031a114f1bd2013b0b5a005a00000b1a1b1aff9e8008400000080000000000403a20ffff876580010b0f8ab02000a0014200ff86e6ac4521000ffff280febdf000f0711653fe9c3004fe72005639720000000200000200040000000000008c808190182cc582000004804fdf82164aae4c4fbfd7f080ac3d6998f2ffb3a8ff6fffbb7d9b967e70009bdfbfe9dfe800fbfea0ecfd28fdbefefffbd9f000ff7efef3eff000bffaff5ffdf000010442000080800000000000000000c008e08ae006187080000040000000f168cf0861229ff088000000000020ff60efef20668d3ffe0cde120608f300000000000000e6f297bd7bb051e69b112715b420fffff7fffffeff84fa4bc76efe0be7ff7ff7bfdfffe1bf73803ed54e) (importMask := 0x3bca9e3f386260aeb8de09f16be7aff5beadac1800800330869675b3cf0d282442b804a2cb80f84fc6502f8419b3e5dc152d225e39a3d007fe741062888c3b76dbf1ba050122e6cc69effcdb7f6ee548aa77b803f07b37cc300611d800403060048022004c6473d6930862d281fa8686108016424bbb593a830fb34410200805c0000401228483e2241dc0224924e611201c1228570057f330c4f0818fb)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 62) (baseMask := 0x1bc903d7035703d70000039703d710431bde1ad7abd602d6029402d403d7ff3e0000000000000004000000000000f84b2520300240040b27b88402284000fffa45f80180000fbf2822ce529800f0718800eaac300fff0749563850000000000000000000000000000000e0a9000000a4c000088800000ffe2b0c49f49067845a2022bcd80400ffdf81e0bc2feeffb92ff6ea2000bfffffffde6500ffbd6bf4ec0000bcfe87efdfffffdeffe9cfff74041cbfffdbdff000000000000000000000000000000000e40c644eb9c718f000000000000000e0004cce580515f000000000000000b3a8fcd0e02087ab3e0edc1400007100000000000000e3beedc07735f1611d20c0049542fffff7fffffe0084fa4bc76efe0be4ff7be70fbffffff7fbc00e1dcf) (importMask := 0x3fffedd7fdf7c7dff5fbd3bff4eaffbffeffff7dfdfff6fffffe0eaafff8403ad4065007ffff76873767f6c6bdfffd77b362b808543800d360733048a045102602b098088ea5c9be2a807a8090c95a004282400842c8dc142002b581d7000051681050010dfa180848d9c48120a054c0145c45cbce812d6258d802a0826208525f38c00100fe61de82600800406100c0080200220a9884748ac7921181683000008ac40a405204410044050000b656000d87254c06ef41000513181f1553fb18d4e80206a)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 62) (baseMask := 0xdbc90352035303120000031303121143035aa9530352001200000b1a0356ff4c0000000000000000000000000021fafc551080104e0c0007004800006000fc7506d04000000fcf4a4198208900f871873a8e1ca001ff1010c67810000004000000000100000000000000c08b002048810c00100000c10fbf2e414158c1dffaf66020fc39c0002ff8911cdb4fffe30478f72620003ff9f55bdbd900ffff79fe21000014e9bd49d942005cefa9caf850003cae7bdbdfd0000000090000000000000000000000006404628e29661840000000000000406000e78660209ff000000000000000a1eceef2e0279fb83c4eab9202097b00000000000000678f19d9370008738e7a031790707b95b77fdbfe4084fa4bc76efe0be4ff7bcfce9fbf6ff77bc00e97cf) (importMask := 0x3ffffffffffffffefffdfff206370fffdf7c7fafe10452186b26e52c198120dff2e1ffcf8439fabb9d936ef87fb604d40867bff5fffbff7c000173c00b0620c220407c108a9ef69ddc0000f75108b800000050401f109108ccf31a05fff72680008902044202032000c894042402008100173271d82211078c5200004182840120e857d806186841c80108a2104a73b497e608607772400000f020008200484001410480080000001a0080201ac4a20180097200002a4408001004000040510000b212000401200d04211101841210140042aa10c4604886f)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 487) (fuel := 57) (baseMask := 0x17e902df17df16df0000073e000b104717fe005ec6de02de02dc17ff005fff6e00000000000005220000000000000094d800110080000323200300400000dff300000241108afa008b00466108f038db2026d4300ff82d8a067c9308000000100000000000000001000028000000000f9cc2460020600b001cab60c2002000e0200004402948f27a60a0e02000302cefc60001483cef71e2d57000fe7421f0646fcc9ffcbfcffffafdf57b391cfa797d1dffffffdfe00000000000000000a0000000000000048c0406d8698418000004000000000113e007b9218417f000000000000000b937e8400000000173f9080800403b000200000000009d6248382b00008005602001020479efffcfdfffff84fa4bc76efe0bfbfff7ffffdffffff7f7400e15cf) (importMask := 0x1fffffffd04428081a620005066a017fffccf07528e380f800822830600fb9cfe7f41c77f93414bfff7d7efefff7bf3fbfbff581002100001c00108600028cc622001001100080008000100000681a99120068000001004000101108c00108000800228818800202000000034080081a200a80831220407040000208043789000900040030b0304d245050c1ffefa53818000020304104100b000083e8b10a0507024be6846100c0c20002262281063223970a288184024001024200301804401004212c04a326004c800449006741000e1208120043b22805a0c200b)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb8 (0, 0) (by decide +kernel)
  simpa using hv
