import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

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
  0x7da0b0179b8650001f682a0600c5a602d1ec3086417049cfc87b00065a148b53f2650e31970f61ec0008b96f68a70404bf2000fb9f7b2849c235cd1161ec6f82083d77ca1cc18f60006e48b00900ed30b532b0a6151100550ae7d9a600049093861b4c000fb9f7a4e122234b71a018afc88b1be3821041ea4f48ad65df0d91246ccc185b4980e1a18286b40e5a81cc35a9f59413a650001f9b2d06e9702a856440cb40034c7e6e5cb711665ccb8001172decbdf98000a45a9a61172ded14e0809698001f73ef0a4939cd09111a5b88b0e137c7054684107a0fd27b5977c364c185b498a1c1c13a686f0813894352d31a60003c279029861442970003ee7de9704888d19c901931ad19c001f73ef37acb53288d07a981df17b65a001f73ef2dc3148b1c1122234df32e00c0d81e96a49eef9228d90b6249260386860a1ad0396a0e24d6bf2000fa5ea3d40008ad1605f7e2001f682b05a0c934bf0000f3de73cf,
  0x4181dc142053aa1981fb407e4001f73ef122235088847101dc1fb400cc1a8ffb6c0ca1dc003ee7decf0468770d8d5d4e07f0ee001f73ef3b2994eda331222341f97f0ca701c202912422c6ca9c5401a9c308812c851380007dcfbc4a09570c2351d0660fe205bb36d0b6364003ee7de9804697b77c314000971909704b8007dcfbcb50510a4245f924f49c458b71a018a364e09be4b493004038072cfdf9bf407cfd8f616b4e0d0414027688174ff862710e104b8961088484b8007dcfbc2d85f122235b43441100a11d08070a2043fb63420495381a8352e55380007184e1cd9ab274c7d380ea4e0001f73ef7ea24446b430b617dfb0925402511d3870fe199b6bf6000fb9f7b831222344a23a1001fdc3a9d0ccfd800028688194339ff7ea001f73ef12223522bbe12416dad341050fd0000530ac7b1f980006c0dcdeb2e0001542b220190000610c82305c196a4e7e4308003ed05c738e600808677596800,
  0x55cb1050910564654003ee7de235d11452a8b90c28003da7fc31980000fb9f7b3a3b29944686507e0d0629dc688fd5a185b30018cf73660cc6444918553c318d13f87f24e0630007dce15c3894322001f73ef126200493830f8251ca98533a2c48710c1f8ab9612c4144614003ee7de24446ba228ab29660b11442dd568b1000fe1cc13826c398c8985732c814519e1da8299199530a001f73ef3646d1cab95000fb9ccb9b368fe4003ee734e5cda3f80008a02a8562d8fc99f809230d092d11718cfd8e78c27ea95d9a83467899cbc3f7000fb9f783806698046a65466ef8bdbf600001c043427e4001f73ef39c73c4888d0120a5a10c20500f9a822e48a2204305b12422c3ba0c184001fab400681999e0c2000fb594097370d3017097000fb416b2e18425c1732d376025f932c0ac155109e73c41844b8007dcfbcb50510a48a04888d2d81582aa4a4b431c8aa700860e1a822e48a73c440860b624845829,
  0x116645b506b7fc001f73ef4188084687c1001adc2b6a0fe22dd30fc21cb015a2c52a82e560bfc000fb9f7ba611a551d13a6000fb9f7bfc3a6245a23fb07c175a09ff0521d1c2388124259b13fb0000e41d9d97fa001f73ef3a6fd046bfb07cd0414b400e2da0440866c4830403fc000fb9f785b0be6003183d1222359d3716d02004908810c21d063837088401386c10ad8ccf3a6744551fd8007dcfbc7e10c1221f1622c22202dd5a19e0001542b3f267e46004b4222efd8631d27ea0d01c9d930a001f73ef18c0e44888d7eafd1a083e0b617cc03440ccd00c8880124e0dc20940d8679fd18574453caa14555eb29660bf33ab94630007dcfbc8710c1f824c402b40042343e2c417e2e8882b141253c43abe7f40015a2b229ead0003ee7de6544a88d6c6d9842b98000fb9f78950c61cc2183e040094469e06cc0d042b876c6200ca8b130ae88ce97f28a53d72ae617e44d5919e000fb9f790e2183f04887c,
  0x3de175c10007dcfbc4908b0faf184888d0ba17d0888478ae203a20046214cb79ef3d61c4b7382552f087d0946c4adc578be57aae0003ee7de2443e2c458c4495b80056a524a5aa95520015aab75702e55a8007dcfbc7d1081222343e2bf804001f73ef0522444687c786250442165b453caa1456e43f488abc7040016b2b71662f572b72000fb5f73ef6bee7c4888d0f8b68a00a557eadc5f2da000fb9f78fd2202444687c57ed7c003ee7de0904888d788859af88810c24845b614147d0308626d47d0003ed05e08cef9eb074dc82d8293e8d0ce93c50d41cc42081705006013a775043cfa0007dcfbca494b11aaa567909804001f73ef29e551d387c1faaee008007847cc3f86c6e47bc37b72000fb9f789111a915ac892048d6a000007dcfbc8b8087e67b0fb09111a1f1fe809230fd9fa3fb050748fb83e0b617cc00636d0ce8440867f8ff9d329f1f84308706c584b115a2c52a82e843abe7fe001f7892,
  0x66101c40600001542b1ea4ae0002b8583d45b8000590a8788698007da1482896a2dccb4171184501542b16c0ee9688a877000fb9f7b2d012244469184b431dfb1cf052b20238434b0915a83be1a6248458860b695d050770507550283f0ccd003b8006747713284518ab20003ee7de5b84683606e8c4e8809230615f99d906874d5c3c168422c2a86f6a8da04316e0000a08b9d27ecae0003ee7de020ef89111a0d0e982442c8684308b6a8614003ee7defdcc2bff2dc24446bfd67e7b1f980978277da10921160e8b78730c61bcfbb386d07f0148331102182ea0c710e144096e000fb90005d7fc6444306b6ce5bc003ee7de01cef89111a0e81a4000667d0e9ab8432869e08532dee08f596e0de1c42da31590aa42eb473e46441488078a82c4816e000fb9f78fa2110084888d0f8514598ab2a8b95640bd422af4452c46c42d563085106f09d390f590001f73ef1262004387c410b20450a9588b2000344,
  0x1010207e10c21cb11572b4148ab8003ee7dee7446945745020003ee7de3f08610e0f8b0957149292000a7945166a9203800102215b2406000fb9f7892116e1c46b650cc1fc40b6d6d61c2028007dcfbc4a8630c4e11c408b102d96020003e67d4349f3000d14f50097ee001f6bf367e46004b3822efd9640553d8cd0f202e0c2fdd640003ce78830ac87ef00c1b0375707641a2c8000fb9f7891708249ff9de3a4d041a03f0c67fcf306b0ce646018007dcfbc148281222350888471018d011ff0ccffc003ee7decd048bfd5700d9c2092116d9c319ff0d6808139e0074e1844096428fdc003ee7de7dc4888d050e21088846ce0015c1d3570001f6bee7de0b8e789111a8a01482859011c21b84700d404906a110219bd3740cab20003ed4ae7a0f51e43c28a03186f05c7dcfe1df0521ac1d340670001f6bee7de020038d31222352b96e3c8785140610c00b8f2bc13d07a8ef82412418c37834422ce0e9884,
  0x11a1d43b38070c0f9640004bc97493126000fb84a088426ae0003ed7dcfbd6409111a5b42c0577ee45d5700923079cf13f60da1a5b83be53e24845c0406c0dcecb540682195c34f05c160003ed7dcfbe05c0c1225b12d02e7faae01f4040c6195c4385103010003ee7de1f60623380825044096746850a79452a8a947e10d579010003ee7ded7c46ba3746001f73ef8082344320f106850148286c5010003ee4148204340c000fb5f73ef122235b408810c82a058637108a84202e422d0c1440b000fb9f7a3311a10e021cf0520a1ba06b6da8d03f834486d881f40b000fb9f7bfd8122355c06b6da1fe00ba36bf010003ee7de7ccedbc239c24446837070251feaae0d21b54f892117012050637102050520810cab8003ee7df024468666da1fd0520810d028003ee7de7a44882770c7781d4090007b4330673c66441383a3bd010003ee7de2543f1e666d01032c063f60a0ef3c507e1c202a2e3da199c39e3,
  0x458b21b2870708f043b23581e3ed6e058001048ea0de3da7b8348de000fb9f78750b81d848a9570ce104003a11690cef1262f099d340c71bce55ccb9427a631410de000fb9f7ac81222343486a3dc1d9c338452a0e81f08b6af02c3fc1200019c329ed3fe79834c11000fb84a08811c855b20007dcfbdb24041682444687c1002fc5b216820f18430bb21cb056e07f5b8001f73ef1222343e2c457e2d05a0007dcfbc4687c58ab005a410000fb9f7c10808d904887c106838852c25882d9b20007dcfbe023c512283813c10001036071482a0aae07800548ac04fc0e000ac55694881a001f73ef1f642c4888d0f8b115f8b4808001f73ef12422c3eb65570b2205b6c1222343807f103011e2b880501d99f0bd228e84a415029eab55f0fb6ca001d4ba02a02f4003ee7de2a43e3b71342f4572bd15c001f6bee7de2a4a00aa0f8b14548007dc84d0c086816001f73ef3ac2341435878a206020007dcfbcf6891,
  0x7f06ac9c8d871e9e4001362709e4721ab5083900025472a361c739735504c003ee7de250443831162590a405000fb9f783a1222354cbbe1100cdc31d2080a64003ee7de1a42b9f307424446a9945ca7c4408606622ce934381810031b8677e1adb687f802e8dca00068a5b99c338000fb48a8084d0cc0b70604500bd980000a21cd980007da154b625105c0bda1268000fb5f73ef4502444682e05e0f0e3b427820ec4908b2de72437873048dc0398007dafb9f780900e245b21ce784cfce33fd05e7cc2883a68a720138c466c798200620cae1202916000fb9f78950c21a51708d53e0cc4908b4790304207f78a851b686310cff8338c400016428b3201001c8a8de6601dcb60c44a21dc003ed05c0bc1e33344a154389eb1bc0012d3302d81dc0003a07877c1e0007da7842a9e201201ced9ce8220e4172260b2001f6bee7de0b0488770c01602c8542e034cf09160130442b36465a738edbfd0700dc6f1e6,
  0x7dcfbc4b89111a0a202c17474175c3b850cc1ac409f70b618db4230674218223fc7fcd8dd319e12e001f73ef78c2360a85d6b505dfd84404e7004b8007de24c400924721dc003ed7de3d84b82b0b01dc298542d6459981c438c0b817bfd074724e42790a25a99f8292310160b85d18cf05a1092116154fb96f0c6160003ee7de45c2f89111a15433191124e0dc786c0c4cd59d04018c111228c6000fb9f7895032095c208d08074819b4e4c0391cd3f82726ac6c38f71e000ffa043dc18e0b8007dcfbcfb89111a1f02d8630beda11818067421819bfe3a4e994f8fc218438362c2588b155a15410e2e95f05f000ce013c0522e9e42a9e70c305a0a0c482a6443306a4086013c8007de24c40092529058000650ce7fe0a8007dcfbde13831222344908b48c8f1c2a4306621032840806d8d0a2330d221a00ba3828001f73ef3c8244468613cae50fbb3f0c6461199ff0d6e194a8401007491e04448c9807239a,
  0x64ec98919754cae3c003ee7de64cd024e830001f799a342c99c780063e4e943a6f306db00028b50c63d8f8007a0c858fb201d23a40003b074f18c88280cd05da50007dcfbc459f7122234140276b48441d8391088cc37862468a682e8886d8de83529a000fb9f7807012244469f6784805a28630c4e104596b8180f43fb5707e0ec6c9d80505ac0040c4f2001f709537ad281c0817105ac003ee7de318468973786ed140554f2fc9a14156600fcb582804edc4fd3400d425c003ee7de7659e09111a0e0331cf05009da037a07c22120330000fb9f7b2d1222353c808048814df8660ba10cfd2403aa1844403f70c9e4003ee7df0547b08d2300fcb582804e7e9b8b400d49e4003ee7df0160b9cf1221981c386462188b58007dcfbcecb3c1222341c0430cc73d2002804e221bd1180006fd02838086198e79d50520fda00f6000fb44b82e12e0000480767e318001be382021feb3f12e0e81f1d97e80e04b800,
  0x116098440861a2704040d61e81bc1c367686ffc4b8004c2db0cd1ad1dc60dc49714b0964920f40009f13e93a1dc0009b921652374001ff6d4efc358386e8d9c13855686358000610c4da8688007dcfbcb59c137c2444680807a915aca2e11616d3ca9a19b055e134a0fed5c668007dcfbd4d08d0ab055a53574681fc332465380e519b6c4c26ccd08cd04e4d9c78d1422334003ee7de358469b51dc3a87bb7a270488143183c05e0bb8cd63463cc18dd1e866907a1410833400326652f4c663d27a23d0000dd2eac6d950f41ba0020dbb42be5a4a730c1ba001f73ef1a223508b7a32c6a8d2b271ac0003806f04c4e014122686c786e8d11acc60c5b1a2e25ec6c3d0714e2cc48f16444920dbb42be5a4a72ec1a2001f69412803f575c1b0003f0873b4834000629244c293cb8a610004809131e83200062a6518a001f73ef3541f4420640c618810025428cf448a9235ae3c6417432c9313197271e001c7c18,
  0xba3301ca2839e154141fa198001f73ef45a2341f0cc7f60a0fb85f0b6831b4086198001f73ef1261982abf5688d0046b410b6fe9d13a629e514aa08655eb310b110198001f73ef68af044888d12422e060c01988a02aa0568419c3317877c7552005b068219c29911a22041fb886a80e06000008a10cc89da0685e0003ed7dcfbc1703c3bed08488340aa5bc318620de8b8fe0330bae21c2881198001f73ef06c0dced09111ad501a086486d590b34f1020901d2143b80a4600007dafb9f7b2812225cdc02e37201c048c63ec805a2bc26c90542a8630c4334603880eed291a1c50cc119c3097000fb9f789509a104de9d466c234143c5408dec2206b808ef9a71c56940e8491ba1c8358909712e4980cb9a31985add7bab75a300600002b8ba17a2f51465ac003d0718484003ed282501db8f70004809125632e5cd2f8d600021440b4919a001f6bee7decb83b89111a25c180cd3786ec1ebbe48a731a805b,
  0x4048a0331ff000fb9f7a2e11a0cd479ff67417421aa06e2250141e039e7481a34a07417db43fc10ca3c003ed7dcfbc31862056d044888d0f80a014a8f6e214a0a85d450da19e03b074221b128f000fb9f7893100249c188d1283301b8363b2ce81a0620c6a7c378d2066d04140293a677022a9a000fb9f7893534cd046865652d411688610e83108139052214e7b7b1a44e89212363a348000d27ec3480031f1da9f9449896520007a8ed5083b400184306c65938007a0f4590bd27a6c8400139274c75910007de97cd10d24b4348002624be5dd2f800636fd8912624be5dd8f00024848d8db1f2724e98eb1b0004d89c31d274a114418b636001f6bee7de24c1703a3b8cd4e988d04ea690b37b10e2150829a000a6891318240c7c9d13963a4912fa622eea68001362710658c0007dcfbc6292434648d2c13826cc798e9a2274e59420ed534001f731f72e6d12c0007dcfbc49b8411a184312453fece821833,
  0x39472d9a8290c2de54d0007da020e31c46820b81d828392a3c003ef3fef041a0924ac711140557e48142285d0cc6452b0007da0b81e0c24ac000ef9da0867fc003ed7dcfbce19c51222341702f0760e9a71c91840a011c0567e810e41f70041742ab4a3f2200490cc0c2910200d62de2147225f7f0981cd37b24a36191023000fbccb9234a8958d116f000fbde0b4212422c2a86f2de308003ed0583000433f534a3c2d9ff066309a082878d0542ea286780b8e9bfb080300003ee7de3001a3fd67e244ec9de668a3c240430aa3082da2b0c2ffdc20c2000fb9f79ff11a188379a6638d69230281287e5a09f70d40e1a01d90740fda832963a218da1a34181fcd49944206accbb203fe001f73ef06a0d1fe88d6787799a3500ba0a0330886f4c70003ee7de0a60b9f93ee24446b410ba1a81c03570a644ecb5a0740fd8f32963adec429a636e840cf9b1638698003f64be4898e8003fece81b838682fd014839,
  0x4cc001f799c4a896c00289272a293b988272001f73ef3646bd91a54000fb9f788012423505c0c4322184808a6a6f0c148f1000fb9f789412ac79c33c304884442bc5052728788cb12432c003ee7de23508a0f42021d088004b454c6f8d04a837c0025b4cc5d8a98007dcfbde11ca6c8c784888d048e19088dc34032c458f14f23c4003ed7dcfbc4289412a16c3304f084235e1bc54321fe0619c4c8a24d90c935ec8c658e256eeaca18cb000584b41535da388003d0306388648cb634324003ee7de6d0d59b14c89d5e81af646990001712e4c65c698f2e8e49320004b465d292541b8370003ee7de64cd09a023ef40752891e26cc788007dcfbcda1ab6486cd392771d43a80025a4c85d52d0004fca24c4a89000fb9f7b2464a6c878a891e2001f73ef12a2350b21a10c22dada790fec78003ee7dea684888d10024a0621943482c4388a048241a9b4468e0a422bc3638001f73ef70af18c889112809022842,
  0x669186b0e4196fe1cb92332e650da32150c3c0398007dc68d2fa607344946c322196001f70c472e5f4d1a60188001f7190368a186200082a1560b9e70d61b0c8c1612e001f73ef22c15c303f7122234e39e77fa0e836869392dc014405729050620820006e5100c60ae1cc003ed7dcfbc2889111a25c150c618008ddf0330e67100436e3f82484585d6e2091b82161a2218118007da0b8179c70740d0659c93ea20831a8f0e6d04e40290e6001f78550b0fc9a13ce1807120ab3f7ead28e940510024866040196001f73ef11ada044086104020141c80be208001fc6e6175ff082000fb5f73ef0b608c19a8f1222352b02f3888a42aa050cc19d8e03438e10c22a311be188d00cb7843c44121a42c22cd08884f2f0cc99397a0bb4118007de47c12211266210411a178a9e4c9bd05daa249da8c4fe628410007dcfbcd91b3648bb4002771fa441d993a266a2499800754eb0b1a77000fb5f73ef766244a1bab,
  0x66114219cf3b80a48b0007dcfbe0a89111af19c282812825ce7c170660e035bbe4627654a83f0feca58ea103566d0d49a332e65190097000fb9f7835068244469de3b210c1bbbe48a1a5ff916000cb9962210aa184f38f00003606c0007da0b817873104360043fd1e0cb86425c0e6001f73ef1e0234f206182c7948b0693e6ef9b403311047c140293a6d881f0f0000e50f011f000fb9f790d67e2444682805274dad03607c0cdc23406ce1a83598022c00202c173ee1ac31a330700de0490d000fb9f78551e02444687c3ceab8348616e0ef94fc1606622e060f105074a02b4306c18e05233746550a794554a3f0872bd1e0001f73ef0fad5908bc611a21032867466db43fba32a853ca2c0154a2187e214578434788007ea25c1d1d93bc0e07800065ece0300d800001c048c668a7cd570c8104001f73ef0e6244468601044599f9c67face0e483a0507204bc1780a7903606b82ca65c32953ca8f0201d2,
  0x968ace2b3e0d6555c39e52c8bacc01762b05516989733499c358007dafb9f79552825784888d0f8afcaa8007dafb9f79402965344888d0f8b11612c510c44d0b1e5000fb5f73ef2c8510b28910f8b10b20007dafb9f7864088140171ba44c2443e1c570e1883306a524ef42a0bd2cc5648a112564b14a8940300790003ee3465f4be8007de6860c190000bad79175300000ca1974905f4003ee7de68cd01995d625c0041778a198283870e6000641f63e615c003ed0461cc15030062cbd100c801015d2e1f6082024df0230001cc6c0973880212b96e4501cc003ed12e0b04b80000e024e70d8000fb9f78d80103c04888d39c25cf23bc450184440690af059df29f06622ce782805247c1a1d90860dd1a22a0d618cf4897000d59b103e23e001f73ef0aa234f386182c25c8b035068780eca340500dc33c036e21a44b8007dcfbc4b89111a1a5b83be53e0cc459cf8180a078897000fb9f791611a25c34bbe,
  0xe61fcbe8286da6fc353bd17a598ac912228ac562950280ae4c009a046001f73ef0d6958dd091296594e2a340cc579c23881163360586b000fb9f784b094245c2077478e2042165000fbcb216570e8a84915e000fb5f73ef4aa578469401002483ba79096104d11c537a8b0aa94b4bc21933a155e468cb994b000fb8ba19d19499c003ee7de8303e027584f14860cd754978003ee7de140489ba04f05c33386096104e29bd0886e8000390766f4e283d4ac001f73ef2bc8804687c1002483bc0c096104d11c57e26f4aa9f73005ccd1baa42a3f0432c24184312a800194340b9a5d2e6001242554a6328650007dcfbc4888d0f8eadd68fc218afde1956454001f73ef2b05504888d0f8afdd58fc3ee001f73ef340670d125e344001f73ef2a85604888d5a67d4003ee7de680ce25d3c8001f7bc6050f1466bac81643845baa2bc001f73ef3fa6fde089111a0e44908b78d02d3c8cd0fe64039a102fa791c4041,
  0xfb9f78c80a25642b05582a7b84888d0a4cfc330c63e0704df0292e7014de1cf6600e01fb3a70c8e8361f90e0a809225a3270609024d4a05fcac80024848cca250248001a51d97fa7181c3c63bc0a0b980001001ce0966000fb9f78551901582889111afc8294153dc198f81593766f01eb5045c914e605b0120a5a18384663d0ac8007dcfbcac89111a0e41d9bd37e8cc1eb592968b9e10094c2db0f8b182b2001f73ef70a64448894074a5ca588507c119169be0d8095c234511609daa959000fb9f789511a915ab88b0fe9e4a58007da268150590a214863332010379111c30aa7bd9986608a8942c8007da6e19582e0a2148dc80900e318f62014ad05432226134001f682b05a0c9959b83721442900900e804fb33282a1912b2260d6001f6bee7de14c2a09111a1f01182b05a0c8dc1b965002403b640ae145009f60c618a0a8640d6719fe84b094595c20777888f11d38639022de34041086403340b,
  0x668c02d9a634c001f73ef0100904888d782858458866a88f0003ee7de764f808d0688b4c886c08ad41180860b6699aa35c116888003ee7de889f91ee1230543323c3e0ff5280521a61da0b025708f11e33643b622d4bb8607102c4283a3bce20a58283d01c12b1452acaa1d711304a001f73ef122235d2ba4226958003ee7deba97589111a2bc55ba44aa001f73ef67e318f889111a0a5a11e280a5cc4009248ae101986c6867482dbfa162e89b308329e515b1acc226441592500005cd268001b0788ac852478001f6bee7de0b86c1e23de244468520cc19cac9f1010091e0b591245e1110007dcfbcf833f122234149cf0660d41c35048a76443092116645aa03f2b2001f6b2e0ee5641703065a6ec6c1bc1ec784288524503d8003ee7de1542b1ef3c42444685c0cc19c289f10487c07b029231014e783f070e191d33a0d87e4382a0248968c99ba2409c1278f60009352817f374000b31593c27b028959,
  0x7deb22090913ccd94383c17081d91ac0f1f6b70370007da094f61eb3c20200385b0a48a01703c3be0ec6106e06e0d8c2825000fb9f7c00122234199f470474d088710de8c8370801249e505a0d4322184188a6d2f0c14b470baaa47d10856e1b8003ee7de6444888d0f8175548fa0dcd91b03c310af155b8be2102bd5ea1a1161b8003ee7de6982f3c51222343e029710f0c4a08842c4216d2c61665505589c2222d557ba773e53104219116af4608682f45e5710d4348bd0370007dc2504408e0d01d0373b05baa84c718d33a149d9afa606b8d4c0da1d8618b8b1a0d0001f73ef1102283e20857a304d397a2f2b886a1a45e8820003ee760b74c718d31667581ae334e5c4c931934e001f73ef10621042a1c1222350d4022a9005d388a786ea0879a6000fb9f78550ac0944888d06e0d8e88093c47bc2905d0cc8c4f8a3c3b27c01a02945b014361a6100249c1bc153e16c6934106609400191074888e7b42,
  0x39c76d9fbc26c8ff4288da68e898140383bc4201d3360da1a5c31ed0cc15c003ee7de2544108d10024a0b2450da3d8fc07078a2150820f10e4200040821c3f206ab41682fc7b0000ca19cfc1ed0d2368003ee7de2543f3c611a034ef03f322198f79ed0e41a9e2c0f10a3ec5a40441e2d9b0886214b08410000b2161e70250a2788300091043b0300001341dc008021d815de136468a1446d41567e89855839694744e283d0ae001f682e060738760007dcfbc4a8513dccfe0a866156a5cf834a10a09c6d3363a21b01c3846aa22c6d0007dafb9f78950fc1701e82d004ce446a456b216dab88b6d6f143fa140d88e8430d4166aed5e2bd170368003ed7dcfbc9f9411663e1648915587c4b390a75eab45b8b3000544a4152558350003ee7de1f15eabc2d2308003ed7dcfbc9f9411f0245561672a4ebd6491316cab4598003987281e8ab0001604d3ce1ec268003eb7d8270003eb7c21d0003eb7b61c4003ee,
  0x4a001f73ef070244468590f019433b844687b44583a0d2da9c30860f283dc40840b20002c9d4458034368693bd058f683a0cce1c2c8007dcfbe090595910584888d1002483b2457827bd1a03e0dc42206c0f1341e438348422a4c1388310c8510a88c54ce7886059000fb8a289f13c2744788c0fcae555abe57e2a8508a214835cb816d2d8bac4600079c36ccdadf5c2b806b8d7000fb9f7ade760b74c10db35e6b8ceb15624fe4798db000fb9f78b41222343e10b16c859b0886214b088400081a4387f2a6134001f693f27c3ed5106e000fb5f73ef05cf184888d0f8034ef03f70e1e43ab4381e3ee020b46c28585b10a10cb082c8007dcfbcf741566424433076070e1a0b03a78c77806858000fb5f73ef1a61602c89a1222343e00779c0aa089ce3b63b012bfd0701b8ea22c0da1a60b3c4708ef9b34044ac22c4214554ca889f8a3140af012800004024f10da000fb5f73ef0ae2441506000200996b45,
  0x214001f799c32692c850007dafb9f7832664804488030c87f5e087011702c4f8590a0129dea350d41b14bb8810a27c003ee12a8951d06a0cc2043f9fb6ec0344f8007dcfbc35803382708b31bf7822443e0048080e42488b3fa804dda798161c02c9900fe205c43c548227c4329744af0cbe83d1b63cd5b90055a2ec5bac10d6001f69441f2505792ad2b43cc0017f2ea5ed2c8db000198351fb4482f48091455a27c0003f07c7542c8007dafbc12803008f704f3c16c8775a29d612422c220430a502d103427e40a86c3fd44c1b9ee88f0b2094000670ca8004f00078c15c069de074e1c3a86a3f823c003ee7de7a20608d0ca1fc40bc60ae161b6bc00d40e9c3859000fb9f78660ec2443e297788e21ef4040e0f7d2b3e028aa882c0004408b01983e210e1c3c87546b03c2b8007dafb9f78570a4369b209104a004760c805476ce70390b0164e32267760e83c0650ce721c33843da800138790d422c4236b,
  0x7dcfbdd72b111a1f0562c02d8001f69442d4504a017d2f4bacba9762d898de731851a9b8c2140000fb9f787a3862341ebbd11642844a152d4dbc431080e045d58bae5802b0448007dcfbcb495f21cac0c709111a634568ac5b22dcc11172406e8c91715be45c003ee7de2443e2c45842dcc70007dcfbd2389111a1f0aeabe5822b05bac431a000c117f49e5ecc92ee3040018c11730c000baae75d833c67800498bc0c9182000fb4a20fc7545a8003ee7de224be8850fc1fcb510830aac5d72c0158224003ed7dcfbca21411f63f04a88d2f45a956ab175c284562d92d4001f716912a5a85d95d14e91d6a0862d4001f709502409cbc96a25044cc12172d4001f73ef2d22443e2c65862ecc28007dc254bc928304b5052af25b65fcba99d4945c8b52f46305a8003ee10cb6c52aeb12e5d8b62f4630608003ee7de6c8da3b82f40018b26e3085e40012a2789bc9e0007dcfbcb495d5861f0a88007dcfbcd010a,
  0xfb9f79bc37a1dcdf89111a0fd1d3860d87e42daa0248968c99ba24093d3297f0d6001f68250560b4190c80eefc82905182a89835b6400802599825000fb9f786b1220084fa011127f5a13c10e022e0599d4741402505946aef43306c52e6344286b000fb84a87e0fe204a006a31a1b0f72047800341d9a4094de95b90833a904431ae55aaf45099d000575d498e2246b8000fb338690003ee7de6742489111ad65a903d10cd50ce800808670c2ab755a400ce8001f2aad5695d338001f73ef122e21c305031a000fdb6b01a500003ef0067b9ddb330cc7c013889280634458846aaf141e85b662224003ee7de2002e89111ae112286c07a72d9b83b0b6a804287f6ba634003ee7de6806a8d5000fb9f78914728e845884094d54e283e280001f73ef32064e0c0d512223522a4b07a354003ee7de1242809111a8e9c306c3f62241d9c507aef44590a280420b618242adbc4307022e224000850fe614c1000,
  0x3e2198142973a6210363c470c2ccf0800376728010b8000fb9f783f07c1046a1e045e1f01c05b6b62cd5e2bd5762e0598007dafb9f79410840fc1c13f1a8088120913b4ab0019673e0ebc89aad17eb583fa791662cc001f966a16c1ea2e3a6000920d80d61ac003ed05c0c01900a1b00280009e82a020900007dafb9f79202482444680a010f0502b4512422c330044f28954b9f13701144202445c901e205b10c1b0fca9c77ada8ce8db2124507d3a027c3f4a1152558280d71713346592880a00074cca1714c05c4002e55c825c529d3000fb9f79a034264d729ae000e85d715233a001f79a1326b90bf80067e71002124000fb9f786b014021a2a05122f040206612422cf8a97048211e21c26a41b0bc08677a8b82d9f903af0c4f8fa2d90409000031c450a93a01f4001f693f2843e956aac228549d009f000fb9f79ce122234020023de198f802939e0e1189d90d60cc1aa4548024845886322d501f86b,
  0x3d80e80134a70c200490770d89152822c3f20cc2db637f4e88a290759a44c882b4024000f01d907029c003ed7dcfbc3589111a1f01582d0ee898fa1e1012071009fb006f0445c0b14e890d204a6c28ea020813d6401622bf58c2d4358007dcfbc3e8950ccf0d4b84a0a0210ed24110c29c6700b3763cdd72bd2a429c003ee7de638ad07c2a4aec798007dcfbde2b551222343e05b07ce003619d2b46395d95219c001f6bee7de254a21411f63e520aac55a5690400b3770301f1902fa600bd0f314e2a8ba9793666a8d68ce64c46c538006ba72c3f9524f2b247c2080007c0f70663f600199b420067d0003ee7de7104887c006011a13c103822cf0c0b0cc890d204a6c27711d404092204f59cf200405631e1000aad5695d3d6000ce1e8000d01bd05009473d1180d4f2640a991b4a4944bb1e1000fb5f73ef0d62444682a1701dc1ea4548022c431e1012071a28033e07b83306b000fb9f7b4212200cf7b33,
  0x3c23ec330794680e9b0c0416a28c871d478d03e0b06d3d8001f73ef55a2444687c1462815806a0daa7e0b08b57a28c001e378602c1d1de3c2001f73ef784d1c4887c0507781d361787010330b50264384908b55aaf4500fb000ae55314616a001f73ef12a04c35b8411a1b522a2c16b03c3901300042c5a0ce000fb9f78f611a1fd4e8b5000fb9f79e23de7d1a109111a02c3386607029da21d26860e9c33870d81d8400923f0914380f6166001f682e0600c86c01200800ce71ea0021ac003ed05c0c0f10da002738090007da14828920014fc83581205a898fa039076070ed1fb00602800012012071a29fb006048003ed7dcfbda11f412200cf71f13f6198140121660a8e98770d8a5dc2084024001f73ef026fa9fe8a71222341d38670e1b0400921201dd161f948a16c589497f476c598007dafb9f7812006244151d30ee1b1a53c470ce10f008b07085043354166048003ee7deff40900314ecfc4888d
]

private def stream0_1 : List Nat := [
  0x120706c21378422c45244708d79e40760068d14e83a792721e506e796afd5f0ba298b48050007dcfbc4434212200cf78da426f0845876708160003ef0a4144900580360240e1fb81600c45b77036001f685805a0c8fa058000fb9f7c05706f084881d12422c0229c3de7c4fd86c048f102c0007dafb9f780a0d68804888d0f8fc81502b16601001bdc39c76da289e684f05fe81c12422de32268161b81c3dd0b08d01d3876c21e4670b5140304899e1574b104208128c2c14b39c0d4028003ee7deab43e0a057a280003ee7de304898910f8b18f08007dafb9f78950cc1d817bc111af0d4b83a108779c400b3d2160383800b0001f73ef1b476c4888d0f87381c8b30387ecf609e68af05130921161b81c3c6816784330794680e9b0c0416a28c60913574b116314616021040b9c52c1a8598007dcfbcf609111a1f033878468f120b384075011b108b3902d48706e57ab15600ac3d8001f73ef44c24437038,
  0x302001f6bee7de144290910f84802c00900e3619902b06400d1304f39e478059bb37810a02225474199119503487ac4590120102d630810b0001bbb750fe540000073fa8982d825678128d210844a7ac351015608ad5d15023c001f73ef6ee2343fa1923a001f73ef0cc245128424561b1c40251242114b825000fb5f73ef28c2444687c0cc1611284e08472c0581d3760ac921ca010010f8b33048115e220e6a41b04008645aef5ba0341168703fa7753c4447e85b1b64545a2c457eac056058000fb9f78bf2202905d07b10e1980681d012050f3891560839bcaad522f0c290af0fe6385bb85158548b4115456bc0a98453026608f25922a0008a91d79cec5d918f22a000f7a05006518003ed7dcfbc3322512206c2104e00800ce51fd0560c82da2b0d8e2012892108a5c2c0007dcfbdbb89111a20442a1946ea5c43825000ccce1845036001f6bee7de0944888d0f8f1c0509411006c35a207e40a815858,
  0x4268ac1e9c338a0ece18007dc2542823a1aa5f4a21822105b1098007da510a097a3a09a5371aa288001f79a8352ee0e80007dafb9f7946122198e680400603d01a0e7880b0178310d88942120f09c8ace80703fa02c0a1bc39c0ace68007da114190ec398051078007dad15a103241c001f6a0802e7c5a103268a008e69cd000fb41602f062894e201b028820003ed7defa5a13c105c0c019092116a5ce68842487c10402970a73c2483537e73400018028708e697839a001f6bee7de2543f1fb522234148150ac73c1c1bf3b4cec1a833702e1ce683f6528b4da1ab0d87b0a113e27e161568e135244d83acd2b6820003ee7de6ec3e105226af4f60007dcfbc4887c75ab18b39bb000fb4a113e27ebf42c00003205cf8017000fb5f73ef0142444682c05e0c4c08510a41604a0884806ec04807570cc8458036ee028003ef28c1991284208ad3d9988b00800dbb9bb000fb435a1e05636199804006738f5001,
  0x23c001f68fb00800c80a1e0540acc0b4505e3ec003ed0580b5a2901000fb46d0fb43cccc1502b00e360e302f074d14e40191f6001f6bee7de0b016a201221f1a2bf2054064ed9ce67e0e41c0fb0ce1e0a323482ce11e24040dc0e8458b56c440c872bd1f6001a38283bc0e9e186628c3ec370fb000fb5f73ef0a41449009139a01c04a1600603de20550580bc188c60560c8de22609e73c0591e0aa001f6bee7de80da2bc10f80ac1683212422ce12263be1554b8840a07f50c8700d88119f00d348129bd10856e7ac5090157815400219538864003ee7de02c0a8916c6f0c28050000fbc45a133fa75c2d83d6fa864003ee7de1984887c67c69025361474054fe9080e41a8f5a045383fc8088157877c003ed7dcfbc3e8327c400512a9111a128281df67c7780286c01a02cfb3710b21542da2b0aa001f69fb0387b80c8663fa16ce182c062cc90b0007dafbda2bc10560b419092116eed133321086343629c,
  0x11a1f03b416708f104589d136b015e9021360008990e1fca9c4e8007da3f09f2a754c4148989b5ac26c003ed7dcfbc47002008024488da3de1482885d0cce0c0b8926840b9201780866fc2e8007dcfbc2a8910d63ec4e80400603c4f3c40ec518038a343c891130340aa001f6bee7de0b016bc167c244640920680a8371ce074e1db08153ac7f02b86a146001f68da13a8799982a05601c6c1c67fa0e9131c813c0644e8007dafb9f782c05afc91009111a1f0151ce3b6ff41c1cd13cf05a10921161b9e31df4687b81d20470e0543cb6119c2d4519e118244c422ba588afd4b09d1581a55209d000758fe0570d2810003ee7de1f43307652e245c33c41080e8ef00d3c6adc8291357a77c003ee7de0644887c23c7ec371cd0ce1e11a416708f101d3621163385a90e206af4e68007dcfbcde0910f21d51a03a6c23385a8a320643a073c60db058e68003e4f0c1403a3bc6f0000033de19c333447860a01d1de,
  0x1543fd59aaa7aef25ec3ca7b2f307d8c379a5ecb82f2034001f73ef16a2443e0a0182b195e0bb1feaac3c8007dcfbc4707d0667ec4889b788d8c3b06d0168d1001e30f303c832bf5802ec5b0bc17e451692bc1502a850ab37aef61ec8fb1865f8bdaf30da000819705de69461ae9186001e73da76240c0016d2f8f39ed3b11f6001f73ef13a2444687c11444cf0abf54c5144d80055a28ca408a0003f8899e154e1d4003ee7de0384887c3f60683387846851a0b3847881b9b008b12c2745a9033c2af40d0007dafb9f788e05a0a84d8141b42443e01a0dc76c3a8384683ec8309d57e2d85fad2298af8451026c60a005bc64122000d0007dcfbc470967d2b603e0fc2062a95eabb120408000b520628c873c63e50583c86d81c3ec003ee7deac44888d0f81a436a9f82c22d5e8a3000fb9f79062162444687c57e274003ee7de1d43b1e31222343e1f282ce11e208b13aaf5601020ea001f73ef3de788f8891,
  0x34001f6bee7de0b016a0e684f044888d0040101703012422cf880e2f08b92005b1102194b884034084f8024028d64070007dc1ec14815522f14ea9d70ac0d41c3853228cc1fb296fc4e8da1ab0d87b02c1831dca1cd6821000fb9f781a1220a5e19f0048f10363bd13e6747d01a000fb9f7bc56d62441c06c6a8769c303f034001f682e37e709140380860841222e3f616c14b4101c001f6bee7de028468551282200d05d00e0250a8150761ad0f02a05636017bfd44c19c4f23401c0e8e400a000fb5f73ef0a4145e11fb1224801900301e899a902f0760e4ed03b000fb4a30660ba1ad0f1f40540bcc085d000fb5f73ef0a4144368910ba01007a0e6a40bc2e8007da82199a0e0641742e8007d20200c80e3e01b4003ed7dcfbc4702c05a2443e05d784d45b205205cf55e381402a320153fd034279af34212422c4b06e48cd8121bc87ac1b407bc442e1d99f2000f24195fac01762dc5e0bf228b495e0a8,
  0x7dcfbcfe89111a16daca2b08a0ec001532369492897604a001f73ef664ccc4888d03005022b59020001f73ef01824402010128221bba4112c030003ee7de0404888648224041a97020001f6bee7de04101891056cd9e133f0d8005e202403a1c1c4085102a5d05892020001f73ef3fc24446b8053e114491d26f40740e8007dcfbc082031222359b3c267e1b0009be08ae003838810a2054ba0b124040003ed064cccdf1d27d00040800b4027f412870020001f6bee7de7c599b3212223419045048031aca407882204306c45aef59b08b416871b98800fedfd3b85b1b63f59b9110ba4541a03b37a154060007dcfbc5a09111a1f1582c457e2b02e8001742fcb61092c656978af05c031c2a800336648cc249076001f6bee7ded09073c11222341703006400802092116894f8bbb6641144202445c901e21c23ae16c440860d80514e36a77a7e5050db33a4247d1141fa4f8a13a02a4ab04c1ae2e2658cd251,
  0xfb9f780b01a24446b593f403c7d0007dcfbd0e21d1222344387f154a5d4a04209c2142e00f6c6868058aa000fb9f789543e89c2a88d06a2a8ef1fa01603d0d0aa000fb9f79c6776cc9998553e22444684a07e3042284e01a76d2008810c31c7f8921163e83606970031c000fa6fc3e8003ee7de580ab87c5843fc0016c1fc58d530fa000fb9f7b734388744888d10e1fc42a9478a1b0380aa70231c003ed1f050ca12a61820010e0870fe2a841c102d82a8000fe2c6e74550007da3e0a1b9d1060003b06c66c1700021f44e0d02a8007dafb9f7a0e684f044888d0ec0b81803212422d10b463b610ceb24070002c4408670ca5c4200e06a0e1e30550767199903f0d2df81d8007da50a080750aa00008075376ab48003b000fb47c93e544040001de78a0fc383556e8054070007dafb9f785c0a22440701a05e0c51284209c0300800f008f103603b028cfc158320947801280b340d34c9a4b49046806000,
  0x6f62004810e16e8256d8870e0001f73ef122eadd690c200000a511355a31c003ee12ae1d4b885376decb094a226ab4550007dafb89f93e28425417030064020030fc756ab4e711316e009bd881412b28430700007e42d80c66accc1b00f000fb417030064710e7a2e65c0cc060007dafb9f780a1222343e00500c5184f0660187a8008027c60ec1602f06231c5521e44cf90278343c00340580f0d9059e23714361a44a2256f4a5d4a8857cae21f30700ecf9d5b900546a88b10b654a028003ed0204f8a1aa554e2d83b0007dcfbcfd09111a03de221a0ec24845a9c4067f44a0706f4a5c42241212219d714731ca8c7c80f000448823a0212001f6bee7de0c86089111a1f0ed843480220430aa0d8f120b38070ca5407a970841387f906108e2045b550e08600580d6e81fcec2b76ae4015695a2bab045500043a8703f906000fb9f78aa1f42444908b0aaa5c2104e108ef5b180f1540010fa270aa0d4ef055,
  0xfbc3808b108d55e28140b6cc4380007dcfbc4888d41ade10d0800d805116b3709816d500850fed74380007dcfbcee9da7828b848840098248458840b68b52186c128de5bd8290c0001f6bee7de0b01683706c774dfbc16847684888d12422cbc04c70290cc8b7e0b62503629710a03c1237b6f20a4078007dafb84a9f0052f15bd8aa28431dd7bad2ce03c003ed0da018018083e27ec1400c0580c59900c000fb5f780f0d80319982d06e0d9972333a40a83003306a29d1805b0e024845973234030003ee7df015c1900122234ae14a0e02d85e0bf55843083ad70fe51e060851eaded94b1f2260e89b0ed270c454518f0e0001f71b13686ac7a8f50008194b88728e001f7b0660a6bcc7a836263d47a8007dcfbc6389555a235bd8be10a2055620652e41c43ace0e0001f6bef01811c17030064491971d90b673e028360981c08d08b018001f734f6a82188d0007dcfbc80383122584a50c72b81c0552ad,
  0x4a744d011c0ac974da11b722e3895814000fb9f789508a11df41d10ac2340a01841e6d10d33912422c2da971086ad1f3c56fa218363791ea58437a7231462493a752b8c1c510f95ee050003ee7de4b4d986f68e5a0263ae04a588d01a17741bc0013402c5a18430f1421bc0028925aa053d1890ac001f6bee7de7c44887c01eeed9982e0600c823a256648c4228240c01382107018e2484588447c22043354484051989c50b6131be8ed0d86acda3791ea570b08164e4628d6b1660e50c508a257603c003ed7de4b49a07d36616c2d06f05e0c4270277d205803a74522df91498f1c0159362052081b1d70f531c2dc9f143602058003ed7dcfbc891042c41f1812bc27c410003ee7de245d7bad2243d4002892684b5420ed000fb9f786400e244469ea41ade10d0800d80519b22d77a1305513b2522f0d79304f6629399ab53c9dd1f85b1fa4444405d5f22e8638004fea30c50bc000fbd449af4f4a04c48aa,
  0x6d84b8d99ad5129a8d480c000fb9f79dc12209c0cb861102590a00a000fb40500c0cc5180280701206016832096890038007da3b00a03101014828b453dc00c0c0007dafb9f78d83b62444682f0720dd1a2260800e84f4150061e02f1c804e0640e1ed0d21c9dea2b1161114a3580fe205bb014000fb40600800203c0a02b05a0c90f00c000fb4150300623200400000e020009ea002001f73ef3b61f02404706e8983386513d054a322400c00c3c0d80810581d1c8032070ea1ed6c81a5de88b200570ac2b621c3f0862c5028000020da01e001f68520a24800600500e0240782d06412d1304809a764060007da3b19f831082135a2a260da0dce880f000fb4a300c0020080782d06412cfa226062120ec80c000fb59f830062104fa20e06e1b4e880f000fb5f73ef01803c0220e4064041783144a108270140560c8251be44c780128483407648e25d49646cb9253018001f73ef67ef084a01444c130241e0,
  0x6f4189e238805a204b029c70a0dc0f9b23589fd3f13b030000201d503e4e89da80178628d6b1750a2b475b0e03e001f78301786cd430eb61c5485681f03e000ad83f03e4ec193170800000f98c3149e80f8007de2583e86a03e0a58bb7436c4f54331631e62c5830f2b4c355d8fd03e000889147580dc0018c3149ec190002646d943030000fb9f79bf3b4ce84888d0685e03106378c6452322e480f101f89465221916b5405a6d0b015b042d05c4029102830108007dafb8b382112a830409a975e7b02c10527c61d80021000fb9f781511a084421b7420c5cd8821000fb9f7bae12244dd682d00056cb3b17056001f6bee7de7b01088d27c5089fa100fe6c5639672b6c5d838e8042001f73ef00c244468180860e12024539e2204902804ede80c0007dafb9f79d9466244468620c6f11c20921160282283f45e9008d08810c0652120c6f4204063880687b19493e2843f0da1a935c968d199476a060003ef,
  0x5607d2323b45af184286c08ef11c41ab3684e8169672c056dd784a35a6282401f000fb5f73ef0fa2542da724fa234d9983480121379b1586ea49f0406042c0250007dcfbd83b160f82844c2bc0900002112c508a20c58470009e93e18b084000c618a4f4104003ee7de1241a09168270814a02418de83102d71058040a9c06e07cd91ac4fe9f89d81f000fb5f73ef6a86fddfa421222341a0626528edbf3c67886d0429ab05ae20f61602b659c9f3af20a100718e10560ac003ed600bf4c618b27e2618b27135a100003403220a41a1bf086125173410b60cc003ee7def044888d0f80c021a4011021905b734382003107f48cde1c32771fa441623ab2c40c0003ee7dece84888d0c418de2021682e2014b4008a9004408641820040b7a48c0b53b962220eac180007dcfbc2704f122234c8b861002504423f46e0cc108007dafb9f782c1222340c205782248458210860e1172400b622043341052809a020c,
  0x1485505d2ce030001f6bee7de0b84880a67e739e105100c251a289e40618831a95042205c400a000fb5f73ef0040240209111a0612b82000d059e21c405807d1088b014e012008810ca55c30300cb054f486903279c050007dafb9f787a056114468692300d1233c61021fc168282c056ce79675864f87e2a6060000f3a9c032205ba37a0c60b4143c52ce0d5d022d2a40ac00045086028050000c4184f39e9032080003ee7de24446b8448a18821a3303e001f73ef0a224446c15030718e200640a0c04908b03e0802703f08a900440860560d1232304768b42d8850d8e200c0007dcfbc1589111af11c005b710d04420cd0528494e03705a580ad9620664ec9d032500c5cd602b000fb8208423586b58b033000fb9f78610c4ef446a9b40405466bbe6fa16c158007dcfbda01911222341002906813e0bb410b618d5033a12833421b86482ef83608602ada8100007dcfbc1989111a0fc22a4045c2204305b,
  0x9461cc43005fe2d8060005fa2d8542fc3146b4c4b13094001f73ef39e2441382871084842048000fb9f7b401220a40cb861102590a0450000ac21a330a3054b9a022480a41c1cf056000f31e903210c003ee7de19431a9c1222344a386088109201c445e21821a2052a0ac158000861691583f66010c0003a7fa71da20a7050110003ee7de254e208d070900ec88607e8b5aa0340188e02180007c11915842000fb4310610300b01784239c80c03018000fb9f7809008008dc9c63882444683400c2792ba2d0a20fd19191124dcc4309048290022042000fb91981867ed14fc3c20f014403003032250e71e97860e41d34738c0341c1de030001f73ef012010013421220800305182a808138193f30159a9fa0b68b8221de39ed28400927f41ddc1ba606006048217030001f73ef122235d114f2a851557acc2200c0003ee7de41c8608d7440b8003ee7de24c4387b10ce984699e21c3f086363568ea162085,
  0x128a441685109416da0b88052044158004ac8c0ab04a000fb5f73ef684d104888d062f114f8240b6169a0b88052045c288012082c158007dc2044289440e044001c439c0100300000c00ce2003000fb9f78917082484580c67e76da2bc20a20180189439ce194a83a7fa1fc40bc038c19c1c3c66ba0a00600004c0440134200c0ac06035466128288693d28bc1481907c118e900c001054222023880a41c1cf094001f73ef08a24428b863d22204b0290328501a8007dcfbc32863096234060441907101a8941108f51f83e018001f6bee7de1204888d08c0e01aa954808bcecb4448c2044306907e0a016b5465305cb395b3d86d0d4baf27c4fc7e04a20aa98c398816cbfc1a8007dcfbc2289111a1a5c32a012812c003ee7de1452684511a710060941108f51f83e018001f6bee7de1f424291122234230380a2901179d910c0fd21354032de90602805a03040c172ce56c1a9ec75eca49f13f1f8414da1a9,
  0x10c4156884f000fb83f8346b6414432d109e001f71360520653c9bd068355c284c2a443cb394d758b40af88635a12d861b609a001f73ef75c244a73ad2202dc5f18077248c260007dcfbcb395221e245d62d575e2dc258007dcfbc1682c12259dd783d000fb84087f428d6c43034000fb9f78311220bdc32334040e0148193c072c1f82f00018c17b430500a5bd02f0000bc1c02f000fb84a08811c8f51f83d062001f6bee7de24446b8608ce012036c10c6b4941b36963b8c198f4d64e80c00a2a459c1fb5b0fea70c580c6f40b1d79b6614bd8a08fd628eb05282f00044089bac058001f73ef75c245d691016e2f98a01800043ca930961aeb05280c0004693d12e014001f68620c20a900a02004024149c13a6064028007dafb9f780a030245e200c0580bc0180613c014108310080ace3004000fb9f7bc267e80c488940a218d4ab881020c4003ed7dcfbc011ea6846e44887c0620d0e482b048249c2991,
  0xca001f707e0c42e9618fc2f24c4da2860c8001f6bee7de2bca087c57a18c0017a3a09b8310000b60e01d0346f40b41416729a13c1a00003209e0603406800040811818064308007dcfbc4a8460702351724010cd2c1e87f35ad6c1f80a37a6a4da12e4da16c003ee63e6a4da26e07a001f73ef3646a0d9a6e05e001f73ef04c0084888d3720bda503d46825044096540e141485b0727010138808cdb0d99b525016a029370bc5a488bac04c001f73ef122ebc883ac29c57c5db0c62a6282f0007dcfbc26858122ebcb4bac6be3f4592fa5f6be07905a000414883ac5a05382c0007dcfbcb394d5a224482ad409a000148194280a4003ee7ded299e89170c0f519a020700a4f003d0001903183d6860a014b7a07a001f73ef08c0e11709111adb0d984d6f40b41416729a13dc283d0586d82c1521589096988607a0002930c3146b58aad0172160003ed7dcfbcaf9410f8af4290007dc2504a81175e13d06279,
  0x7dcfbc8982d0f818ca914d57ac309f8e6608100003ed7dcfbc3e8953988dc431ad470d6c0ab7a05a4e08995233aaf47c13f5922d8151b44f83bcc198b0d2bf8cf9a314cba17a8d002a00187b0830e0a80002a02a5000a8002ce0b5d73c62d20d8003ee12aebc33bc6054eb85b98e5963e0150007dafb9f795220e1f44a86c06c1481508d5788ddc00f827eb245b8b659e6a9820a660c6c4c227c0803bc3499f32e68d7402a000e41c99750d2001f6bee7de44c3d98605a4e04686321841ca92c01f04fd64acf16c6a98230814c6d0331a3332e403380049cbd0b9066000fb98f9b44dca3470864000fb81f83a4708d84304f000fb9f78950fe0f44680a6b6d5c4300b4808502681905ade8058007dcfbc4a83f0742352011a35a4b80526a352028003ee7de25430b8811a1181a1b93710101d1c5468071bd02805a59ca6baf09e44c1c8634761943240c418134430340005f43f8d50c8190001383549d13c131,
  0x32001f73ef0fc0e80488d46c728430196f40b4ab15b4ac1c08990559eb00510f8592024003ee47013c391b4360a2c068007dcfbc4a83808c0d846828092f191d88575e008391c738a6d098a86004001f73ef12a1f81f83a03c0881202d01a009be290472235bf2363943b0ad8510a814dc088620a7b0fb41768a3e07e2c916c5e4199b4004001170640d80a0003ee7de0bc4a8d50fe2040a82778a2342303645cebc05849476f18be9130c60a0d51384e89e0779b42f4ca85217476c02c003ee0fc1889e0ba17eb0c7e179368e69cd922050000138286f409c0028d4dc610390007dcfbc3d88812b01046abf1f85e4da1ac26a9e98818b0e0001170640de0002786c0001181c04f45c1901c0007dcfbc4ab8811a1181c036700ebc0584f0c88d0d992802a1003537a03209d0a0150000b41421409a1a8003ee10c6b51c04078c19dd718e16e3e165840000fb5f73ef2a45342907c578c309f8e660819c003ed,
  0x3ed7dcfbc3e2bd27e50584304132118003ed7dc3f88703f5922958615f282e642eaf93460f85c83e000464911255cc0fc003ee4c4fe4bb9995d40f8003ee12a055c4036070ebce29c7216071bd1382260b43183e0d4534d6b0c1cc9d934984038001f73ef1228dcd683907460d348e561e9a8a903e0009f1388e707400135a7d3060e40004f07e0e8270770922e1e312e270a0c1c0007dc2541f046084d0de2b7c10a6d8110092700b4da1352ac0792b14d0703bcc198b4d8a101c81e000fb9f782411a44d88acf1480e0003ee7dec2c4888d35ab4c120007dcfbd4009135a8dc0f0005046309728e3940e8048007dc009a1bc510a08804a2f03c6d09aa864de60c010004dc1c8c183f074a19438b836e4bd4101e000fb81f0420121c8da13503c9bc048004248440e022000fb9f792a05a234ab25630606489acf6222900f0007dcfbd8809111a1f07e2bf
]

private def stream0 : List Nat :=
  List.flatten [stream0_0, stream0_1]

private def exports0 : List (Nat × (Nat × Nat)) := [
  (974, 0x8000000000000000100000000000000000000, 0x0),
  (1007, 0x206000000000000000000000000, 0x8000000),
  (1008, 0x210c2100000, 0x200000000),
  (979, 0x800000000000000000000000000000000000000000, 0x10),
  (603, 0xa2402001e, 0x100000000),
  (843, 0x606000e, 0x100000000000100000001),
  (807, 0x2000e, 0x4000000),
  (199, 0x206020000, 0x900000000),
  (813, 0x20052, 0x20040000),
  (1010, 0x1000000010c, 0x40100000000),
  (216, 0x2000300240a0, 0x800000a00000000),
  (1009, 0x60006000000, 0x101),
  (1015, 0x4000e000000000000000e000000, 0x800000000000000),
  (1016, 0x80008a000000000000008a000000, 0x800000000000000),
  (916, 0x90000000000000009000000, 0x200000000000800000000000000),
  (176, 0x4000442862400000000, 0x220000),
  (400, 0x8000980098000000, 0x0),
  (404, 0x1000981400000000, 0x400000000000000bc01),
  (919, 0x1000983460004024, 0x4000800000000009c01),
  (691, 0x88000000883000000000, 0x300000),
  (1017, 0x10008a3000000008, 0x4008000000000309c01),
  (1020, 0x10001c0, 0x80080000),
  (1018, 0xd08ef0083fe, 0x600200c01),
  (933, 0x4000440046000000000, 0x600000),
  (1021, 0x40884098000050, 0x400008000000000),
  (1023, 0xa4200020, 0x100),
  (1024, 0x850084000000000, 0x200000000000700801),
  (862, 0x200000000000000000, 0x8000000000000002801),
  (729, 0x208808094800000000, 0x82801),
  (881, 0x60208528810094000000000, 0x200000000000000000),
  (1025, 0x200000000000000000, 0x1000000000000002101),
  (692, 0x140000019c000000000, 0x0),
  (680, 0x100000019cc00000000, 0x4c0000),
  (694, 0x20015000000000000000, 0x5000),
  (897, 0x20482008284, 0x200000000),
  (210, 0x200000206, 0x80100000000),
  (365, 0x200000602, 0x10100000000),
  (598, 0x200000602, 0x900000000),
  (870, 0x800061086000012c, 0x400000000000400),
  (1014, 0xe020c000402, 0x1),
  (498, 0x80800000838, 0x10000000000),
  (1029, 0x600000006, 0x4800000000000000),
  (1030, 0x21200000000, 0x1200000000000320000),
  (328, 0x1040900400000000, 0x4000000000000449401),
  (1031, 0x4000402042200000000, 0x220000),
  (1032, 0x10003042610001c2, 0x80400),
  (1035, 0x1200000000005a, 0x0),
  (930, 0x200800082000000000, 0x2801),
  (695, 0x10000000000818, 0x1000000000000000),
  (293, 0x210000000000000c2100000, 0xc000),
  (711, 0x10000024200000a4, 0x80000100000),
  (1034, 0x810000000000858, 0x0),
  (168, 0x9000000000000000, 0x4080000000000080000),
  (173, 0x108010800009010000000000000, 0x4000000000000080000),
  (188, 0x40004090409000000000, 0x900000),
  (1027, 0x1000000000000000, 0x2000000000000002201),
  (1036, 0x82000000821400000000, 0x140000),
  (1037, 0x2100000421200000000, 0x80000000000000000000),
  (1038, 0x2000000c29600000000, 0x940000),
  (1039, 0x80019000000000000000, 0x2000000000000000000),
  (179, 0x20011000000000000000, 0x2000000000000000000),
  (867, 0x828, 0x1000000000000000),
  (1040, 0x6000001f6, 0x800800000000),
  (1041, 0x10000406240009fc, 0x81000180000),
  (59, 0x4000680, 0x10080000),
  (221, 0x104010406ac, 0x100080000),
  (615, 0x10400000000040001040600, 0x100000000000900000000),
  (1028, 0xc000c004018, 0x1000000000000000),
  (1042, 0xd040000000000001f040000, 0x2000000c04000000000000),
  (227, 0x98140000, 0x400000000000804000000009400),
  (1044, 0x100000001c0, 0x800800000000),
  (1045, 0x240200000000, 0x8000000000000000),
  (94, 0x10000d089b0043fc, 0x600029401),
  (1046, 0x180000041c4, 0x0),
  (118, 0x24020000, 0x8000000000000000),
  (197, 0x90009000000, 0x201),
  (632, 0x1200000000005a, 0x0),
  (841, 0x80008900080001c4, 0x800880400),
  (232, 0x4120e00000000000000000000, 0x10000000000000000000000000000000000000),
  (798, 0xc0000000000000000000c600000, 0x6000000000),
  (875, 0x40000000000000000002c620000, 0x6200002800),
  (1047, 0x40000000000000006020000, 0x10000000002000000000000),
  (910, 0x110000000000001000000ec24018, 0x400000000000406004c00001800),
  (196, 0xc000000000000000c600020, 0x4000000000),
  (608, 0x4000000000000002c620020, 0x6200002800),
  (1049, 0x8001800100000000000000000000, 0x4000000000000008401),
  (208, 0x50000000000050, 0x200400000000),
  (220, 0x108010800000000000000000000, 0x400040000000000000000004400),
  (237, 0x28000000000000000028280000, 0x2800),
  (243, 0x2c6a0020, 0x408006200002800),
  (204, 0x60006, 0x4800000000000000),
  (213, 0x98140000, 0x40000000804001400009400),
  (246, 0x108010800000000000000000000, 0x10000000001080000),
  (288, 0x400040200000000000004020000, 0x10000000000000000000000000000000000000),
  (362, 0x468402000000000000000000, 0x20000000000020800000),
  (375, 0x800098000c0004c0, 0x2220000),
  (203, 0x14020d002d0003fe, 0x8000000700020c01),
  (599, 0x40006000000000000000e600000, 0x800006000000000),
  (794, 0x100010000000000008c700000, 0x8000000000000700000bc00),
  (606, 0x880000000000000088300000, 0x3000000000),
  (801, 0x1300100000000000000000000, 0x800000000000000000000003800),
  (800, 0x1000100600000000000000000000, 0x10000000000000000000000000000000000000),
  (806, 0x100a100000000000000000000, 0x200000000000000a200000000),
  (808, 0x80000000000000000008d780000, 0x6800000000),
  (209, 0x10001000010026f008d7003fe, 0x8800006000860c00),
  (191, 0x10001000000000d00090002fe, 0x700060001),
  (366, 0x91040000, 0x80000008804000000001800),
  (510, 0x48006c0, 0x200000),
  (665, 0x80009a00c8080218, 0x404200100),
  (648, 0x900000000000000000009480000, 0x4800000000),
  (601, 0x90000000000000009480000, 0x4800000000),
  (233, 0x20602000000000000110c0000, 0x800000000000c04000000000000),
  (219, 0x10000000000000019cc0000, 0x804004800000000),
  (611, 0x1021100000000000001c40000, 0x1000000000080000000000089400e600000000),
  (200, 0x1000100000000000000000000, 0x10000000000102010000000000002200000000),
  (225, 0x821000000000000000000000, 0x200000000000a2100000),
  (338, 0x410000000000000041880000, 0x8800000000),
  (222, 0x10000000000000059cc0000, 0xc800000000),
  (528, 0x40000000080ac, 0x0),
  (595, 0x2021200000000000000000000, 0x100000000000010000000000000),
  (312, 0x1000000000000000000194c0000, 0x4c00001800),
  (602, 0x2020200000000000000000000, 0x100010000000010000000000000),
  (613, 0x2001200120000400240000000000, 0x4000000),
  (630, 0x8008c008c0000000000, 0x84000000),
  (306, 0x1200100008c008c0009480000, 0x4884002901),
  (748, 0x2060200000000000000000000, 0x100000000000400000000000000),
  (195, 0x40004000000000000000e200000, 0x800022000000000),
  (202, 0x40104010000000000008c300000, 0x2000000080000300000b800),
  (240, 0x80100c228c0080bc, 0x402000800222c01),
  (268, 0x2d0a0d0041de, 0x14000c0400),
  (239, 0x402040a025a, 0x500040000),
  (277, 0x80002c020d0803fe, 0x1d02060c00),
  (286, 0x9010000080009010, 0x200000),
  (215, 0x9080008, 0x201),
  (114, 0xd000c100800041c4, 0x808000000),
  (150, 0x9080000000000000000, 0x20000000808000000000000),
  (383, 0x90009480000000000000000, 0x4800000000),
  (399, 0x6020000, 0x10000000402000000000000),
  (380, 0x2060000, 0x80000000806000000000000),
  (355, 0x1000000000000000, 0x8000000000038000000),
  (484, 0x9000000000000028, 0x80000000010488000),
  (340, 0x0, 0x1000000000021200000),
  (483, 0x400000000000000042100000, 0x10000000010000000000000),
  (500, 0x80008000000000000, 0x400000000020600000),
  (417, 0x82100000, 0x10000008010000000000000),
  (502, 0x400240000000000, 0x400000000020600401),
  (553, 0x20001400340000000000, 0x200401),
  (201, 0x20400000000000082860000, 0x0),
  (614, 0x82860000, 0x4000000040004400000000),
  (349, 0x1000b40080000000, 0x8000000000028200401),
  (356, 0x10006400c4060000, 0x8800000),
  (34, 0x10001000000000000000000fe, 0x10000000000000000000000000000500000001),
  (330, 0x24a000fa, 0x800000000000000),
  (357, 0x6020002, 0x101),
  (441, 0x100200000000000030420000, 0x204000000000),
  (344, 0x99042d0801fc, 0x60000),
  (596, 0x91808080000202000000000, 0x0),
  (597, 0x208000a02000000000, 0xa000),
  (421, 0x1840100004e0, 0x1004004000000700901),
  (422, 0x1001126530000000000000000, 0xc2243200000000),
  (103, 0x1001136530000000000000000, 0x1040a41200000000),
  (112, 0x200000000000000000000000000000000000000000000, 0x40),
  (115, 0x2000000000000000000000000000000000000000000000000000000, 0x40),
  (155, 0x20000000000000000000000000000000000000000000000000000000000000000, 0x40),
  (170, 0x8080838, 0x1000000),
  (193, 0x11c010000000000000, 0xc0000000),
  (211, 0x110400000000, 0x100000000011140000),
  (235, 0x8000908, 0x2000000),
  (129, 0x90008a06e90001ac, 0x800000800140003),
  (245, 0x14028e3600000000, 0x368401),
  (217, 0x20600000004, 0x801),
  (109, 0x20600000000, 0x10000000000060201),
  (153, 0x2000000861600000000, 0x148402),
  (263, 0x11000000030000028, 0x2000000000000000200),
  (214, 0x141f1000000008a000000, 0x8d0480000000000),
  (139, 0x201000006848a000000, 0x80020850490900220000),
  (86, 0x190008616a6000028, 0x80000240200),
  (142, 0x190008606e70005a8, 0x800002c0202),
  (157, 0x400000004c0, 0x800800000000),
  (88, 0x40004a0, 0x10100000),
  (218, 0x20280000, 0x4000000000206800000000),
  (265, 0x2120000, 0x10000000012000000000000),
  (336, 0x14080000000000000, 0x800000000000c0800000),
  (376, 0x600000006800000000006020000, 0x8200000000),
  (377, 0x90009000000000000000000, 0x200000000000800000000000000),
  (388, 0x14080000000000000, 0x800000000000c0000000),
  (361, 0xc000c0000000000, 0x10000000008000401),
  (206, 0x100410c0000000000000000, 0x4000000000004800000000),
  (389, 0x1000000000000000000000000, 0x400040000000000000000009401),
  (397, 0x10011040000000000000, 0x80000000000000000000),
  (278, 0x10002011440421034420000, 0x800000022062c1009401),
  (363, 0x82019000921000000000, 0x0),
  (385, 0x10000000000000000, 0x800008060000c0000000),
  (212, 0x26020000, 0x10000000002000001000000),
  (136, 0x90008f04260609b8, 0x4b89000401),
  (319, 0x4010c81000000810, 0x2),
  (396, 0x5000700020000000, 0x8000000),
  (411, 0x2000000828400000000, 0x10000000080800005),
  (419, 0x828400000000, 0x10000000080800205),
  (158, 0x4010d31400000000, 0x1000000001214c101),
  (291, 0x900090c0108, 0x1),
  (382, 0x4004420000000000000000, 0x10000000402000000000000),
  (412, 0x80009010901000000000, 0x10100000),
  (429, 0x6020000000000000000, 0x10000000402000000000000),
  (287, 0x500000000c0, 0x800800000001),
  (466, 0xe100e004210, 0x201000000),
  (183, 0x81a0018, 0x1),
  (487, 0x2000000828400000000, 0x10000000080800005),
  (490, 0x2040000828400000000, 0x80800000),
  (499, 0x60406040200, 0x1),
  (506, 0x10400001184, 0x800000000),
  (242, 0x11050000000000000, 0x80000000000090500000),
  (166, 0x38043c0, 0x40000),
  (17, 0x2060800020c, 0x2000001),
  (106, 0x60600000008, 0x2000001),
  (205, 0x11000000000000000, 0x2000000000000002200),
  (18, 0x20014008e86a4000000, 0x800110000868401),
  (180, 0x6000000068200000000, 0x820000),
  (178, 0x100006062f0001dc, 0x800020021),
  (480, 0x14000000000000000, 0x8400000000000000a000),
  (159, 0x82018010820400000000, 0x4000000000000000000),
  (26, 0x204000c022c, 0x10000000),
  (325, 0x68400000280, 0x1),
  (276, 0x4040011040c21449880000, 0x2800008800e80000c921),
  (284, 0x4000c0000000ca0, 0x2000000000000),
  (335, 0x4000c8000000c80, 0x2000000000000),
  (384, 0x606010c0008, 0x1),
  (22, 0x110400000004, 0x410),
  (442, 0x20015000300000000000, 0x50000000),
  (491, 0x1d010300000000000, 0x5000a010),
  (525, 0xe0004000e00, 0x0),
  (526, 0x80808, 0x12000010),
  (463, 0x90009000000000000000000, 0x2000000000802000000000000),
  (323, 0x90000000000000006060000, 0x10c06000009000000),
  (530, 0x9000921026060028, 0xc040000c9000200),
  (450, 0x1000df0424000dac, 0x8000000200),
  (79, 0x5000100020002000, 0x8000032),
  (536, 0xd0109e1026062c28, 0x404000289000200),
  (256, 0xc0000000c00, 0x40000),
  (285, 0x10000204c3001380, 0x800080401),
  (443, 0x1000900441001184, 0x80400),
  (515, 0x190008686ae000ca8, 0x90000040200),
  (156, 0x10000000000000000, 0x2000000000000002220),
  (162, 0x82110000860200000000, 0x10000000000),
  (257, 0x8600810000000000000, 0x85000000000000410),
  (116, 0x14000240200000000, 0x8000000000000000a002),
  (137, 0x82010000860600000000, 0x10000140000),
  (154, 0x14000860600000000, 0x1000036a220),
  (250, 0x210000000000000000, 0x100000000000000000000010000000000012100000000),
  (258, 0x2100210000000000000000, 0x100000000000000000000000000000000000000000000),
  (194, 0x1201d250000000000000000, 0x100000000000000000000000000001400080100000000),
  (120, 0x201c010868600000000, 0x820014),
  (108, 0x110400000000, 0x410),
  (25, 0x9f0424040640, 0x8a00000001),
  (92, 0x60011000421000000000, 0x0),
  (28, 0x1000bc2060108a10, 0x10000000),
  (36, 0x100000000000000418c0000, 0x8800004004),
  (13, 0x50501000410041c0, 0x2010000020),
  (15, 0x2000000020600000000, 0x10000000000020005),
  (58, 0x960624000fc0, 0x8000000003),
  (91, 0x8100810, 0x208000000000),
  (130, 0x402040200000000, 0x10000000004000003),
  (192, 0x60200000000, 0x10000000006000003),
  (254, 0x11040000000000000, 0x2000000000012400000),
  (249, 0x821020200200, 0x4006),
  (84, 0x900611044180, 0x0),
  (261, 0x440000000000cc0, 0x2000000000000),
  (264, 0x4010401000000000, 0x10000000000000005010),
  (117, 0x264600000000, 0x10000000004020005),
  (255, 0x20001400340000000000, 0x1400),
  (281, 0x10000000580058, 0x0),
  (95, 0x9c000c6024c0, 0x4008220000000),
  (169, 0x800000000000000000009580000, 0x10004800000000),
  (187, 0x4100000000000000000041880000, 0x8800000000),
  (244, 0x20005000700000000000, 0x5000),
  (21, 0x20400000200d050900080740000, 0x10000000000040000621400d110),
  (85, 0x800000000000000000009580000, 0x4800000110),
  (14, 0x20600000000, 0x801),
  (0, 0x60200000000, 0x101),
  (7, 0x200000000, 0x901000000),
  (19, 0x6840b0009c8, 0x100820000201),
  (6, 0x604000000c0, 0x900000001),
  (44, 0x10009000b00000000000, 0xa000),
  (49, 0x4000000000000000000040180000, 0x80000000000000009800000000),
  (54, 0x8800880000000000, 0x4000000000000000c800),
  (32, 0xb80028080000, 0x44000000),
  (64, 0x800000000000000000008180000, 0x80000000000000009800000000),
  (70, 0x800000000000000000088380000, 0x3000008008),
  (50, 0x800000006800000000008380000, 0x40800b800000000),
  (30, 0x4000c002c000000, 0x402000000),
  (31, 0x120200000242, 0x200400000400),
  (45, 0x400042000000000, 0x10000000000000001420),
  (47, 0x40004020c7000000000, 0x722800),
  (65, 0x421002000000, 0x10200000),
  (67, 0x8200030003c4, 0x10080400),
  (66, 0x105200000042, 0x400),
  (68, 0x10310031000108, 0x400000000000c00),
  (71, 0x900060006108010c, 0x400000000000400),
  (52, 0x1030403100014a, 0x400000100000c00),
  (2, 0x10c0100, 0x401),
  (5, 0x90c0108, 0x1),
  (16, 0x1006, 0x4800000000000000),
  (73, 0x8000a82088000000, 0x1000000000001000a000),
  (42, 0xbe006a040644, 0x802801),
  (3, 0x1e00290001c0, 0xd00000001),
  (4, 0x1f000e000140, 0x200601000001),
  (11, 0x858000000008800880000000000, 0x10000000000010101800),
  (23, 0x940000010009000b00000000000, 0x2800),
  (43, 0x8800880000000000, 0x2000000000000000a800),
  (48, 0x10000008080000, 0x1000000001000000),
  (74, 0xc850e80000000000, 0x10000000000050101800),
  (75, 0x1100010010009000b00000000000, 0x4880083800),
  (81, 0x108010000000000000, 0x1000000000081000000),
  (40, 0x4018000000000008, 0x1c00),
  (76, 0x4018000000000000, 0x10000000000050082010),
  (87, 0x8818880000000000, 0x20000000000080082810),
  (89, 0x100100000000c818e80000000000, 0xd0082811),
  (93, 0x410000004000c800e80000000000, 0x8881082800),
  (37, 0x8010bf002e0201cc, 0x400000e01002c01),
  (46, 0x6020000, 0x100000000000402000000000000),
  (60, 0x40000000000000000000e620000, 0x802006000000000),
  (90, 0x100c002e0a00ca, 0xc00004050040400),
  (96, 0x1000000000004e, 0x4800000000000400),
  (97, 0x400090009000000000006020000, 0x802000000000000),
  (98, 0x80008010000000000000, 0x21000000000001000000),
  (100, 0x82240000, 0x400000000000404000000008620),
  (51, 0x9010fe002e0200ce, 0xc00004211002401),
  (9, 0x10000028620048, 0x400000000000c02000010800400),
  (78, 0x12000000420000, 0x10800000),
  (99, 0x40000000000000000000ee20000, 0x800006000000000),
  (101, 0x60006800000000006020000, 0x8200000000),
  (104, 0x848080000000000000008480000, 0x4800000000),
  (53, 0x9000b00000000000, 0x40000000000050002000),
  (41, 0x8200000082140000000000000000, 0x1400000000),
  (102, 0x10800004000c010000000000000, 0x4000000100000000000911c0000),
  (63, 0x10000004000d012b00000420000, 0x4000000200004080000110c2003),
  (105, 0xd018b00000000008, 0x5008a400),
  (20, 0xd010fe002e0208c8, 0xc00004e11042403),
  (107, 0x12000000420000, 0x10800000),
  (110, 0x4000000000000000c000ee20000, 0x800004000000000),
  (113, 0x600000000000000000006820000, 0x8200000000),
  (38, 0x9000900000000000, 0x4400),
  (10, 0x9010fe002e0208c8, 0xc0200ce11002403),
  (39, 0x4000000000000120c000e620000, 0x800004010000000),
  (12, 0x40000000000001200000e520000, 0x800008210000000),
  (24, 0x2420000020200000000000000000, 0x401),
  (33, 0x900400000000808c, 0x200),
  (1, 0x400000000009012fe002e02408c, 0x80000c610002403),
  (8, 0x420000000000000000004a100808, 0x400000000000000009010000400),
  (35, 0x2020000020280000000000000000, 0x400000000000400000000000000),
  (29, 0x9002f2002a02488c, 0x400000000000c00008010202400),
  (55, 0x20000000000001280002a020008, 0x400000000000000000050800401),
  (56, 0x20080000000000000000202a0000, 0x2200000000),
  (57, 0x280000000000000000082c0000, 0x2000000000000000000000000000),
  (27, 0x30000000000d012fe002e2208cc, 0x400000000000c0000ee11002403),
  (62, 0x24020000000000000000, 0x80000000000000000000a402),
  (61, 0xc38900006010105242000a200000, 0x9000080800200100a402),
  (69, 0x830c000080108010000000000000, 0x1040000)
]

private def stream1_0 : List Nat := [
  0x28535c449591e2ca90e0fa15cb8078800841084468890f2b9d76910140b5d700f365400210082376cc1998c52f0a7c740f1534ca8af8f100107e104210f0cb84494c666b5d6a0ae666002104212201e048c44112b5857331a263a19980083f0821085c0b6088718890f22dc6297853e64d97bce5aeba4a614a1e8cb5b81c06600007d910644cbc0032e65f3d8880e300108048a4a3be208ddd0f669428a3cd7a1c66c988e11748f2860e100057c1fa9f1e23a05d33163a3dc5d00018acc1998ba174002104219fc38e208894a0a1c248e1496cc4af8e1000a66880f11c6a7c1fa3ca19438004fe07238d258e3000849b1cfea1c7641ca4b1c6fcd0f81828145102cc02de66878b2e53229ccdb3466a304afb316680020fc20842f404487920c57d6a2e92954500016f66ecb854cc0001080a38789ae57e8ab2ba28b50708e3664ccc4c0e300107c7d9105c429d9732b2986666032b000a64718f1a2844289d15,
  0x9d928dd1bf110e385b2b6204e384004208420180188d1133c1f7a0d12018282ba54213e28350b25e70a86a3f1c2710713f372c0707188138c87a853639fc1267d1e23b3450b78eb4945699719866e2705eae11c20020fc208426e8408920fc20847087122184310630620c92736b3d492d972aaa0b0440100607c568300031d63ac00420123405d38499f4758ec81d1c6002104212842466b8891c492871959102871950fa15cb8071000053401f90e300107e104213741e0410e21127187583b2b238c5b8c52f0cb1969f03245309fad765e3880041f841085970e30f25309f9d96c60e52595d9dcb514eb2b1c60021042153277c788eb278d8c1ccfa9fadf0d79b3356a14d31ad68c3ac00420123405d38f19fc565e89109eccb9968e2148c9471000394a64ef931278a1cec8e007ea28788008402468888138c3841d8f17e687e3850a074061b19d93c53fa8a15a2decb8dd99866e2705eae11c200210421,
  0x840a5d4728f37ca380019236d4254f13a32ea5d4b8009eb2d64c13851a7d00041f840680d21af8febfca51310010821085f0bc82d0608d1121443b006007354ad13148821d5889053b09d2283547afcc1f829182e8436a1201280c0e0e36ff2aa208c100108210844006234f09f407680c0e0e33b52a81c0986feaaa2086d6c6304004208423044c0c211a1e56d898001082108020122343c9f46c638c36caa554304610985b67d0002ca59c5855500083f0821089105f23c218890049544138e7061f14e8008410847142748ae892208d1124c41a8904b6fcd1f0440520f875b816fea944081c104851018022620020f82d060018019d52b40021042184e915d124411a2243c83512096df98440523ac788f8216b72218b39744c40041f7850e2551490db2a5b18f10010821087c0fc225593f20da3ac004208423e08090b0f2b507180083e0bc030033ab374168e200107e104219d73544682b0620c828c4c,
  0x9aa0d195a4441610d22835354e9c40a1e43f4280f36311600036b2c52e3e0620bf1586a9738283540021087a8f287c808805a6b9c004208421e8489e11120edc0109038b6e4e3781722091087f9e81f9b90022a880d702f62a0b9c522f5314c60d530e2fafe5ec3d633a6a8002f52fb231871b35ea000bf1895eabd800420842550ad8895ce550002f55ec6a97a8005552a84c32c000180314e47e70b9958000a328e25a0b7e60a03008b1160020f82964b12d7f8510da18118a440560d1551ee1312a97f80052e42d9280042512c04c410a323d18a45954a5c85aff001082108f80f2b516e0b352e0020f8322b48280041f8410843d09012287c4488174e1181b0493a4939be9ec0040283e03151c0f4f120a7db1fa789a289e7d04c08b92d2396e2d715c22c000f81163cc4580083f082109622de530448795aea38004203406bd3126523e688004201164c5681f4178255e896551c6e1ed9a3344a0c45800,
  0x689142f85e1200d5058760a23051f2a5052208462247e43c43690b85a261641012b680e1888b000d91b30091820021042118222c46bf11160020fa1100a0265bb650600ca73a9d00108210a0a0060184688974621c45a400da1994e89010897158a540c40e92208b00108210aff112911058594633559729d5609704142e4a8a74004208422454e88948a0d5bdb2b42476c050399e8e9d4e80003b1e9c003b656000312b15fe8c66ab2e7e6cac1b2ff0000a592a1201310647caa48acb80041f8402442ca100520a1f9a1f100e9c1b0495fe914f48315fe002104211220f044a55104df67d4f99e514647aff0010821087a116fbd9688d01218a24a440a210c222319aa9141aa5807cbfc493a70db0ecb09502b6aec7c2d45a6310458008410857fb8011a1e4152123c21b59643b1f10fc8495b860b6c4110d5d4bfc00420842ac444866568cb4004208420580188d5fefc57f800841084480915fe22c44a31,
  0x2b61fc0041f841085b2bee8522344481111c21c178315fefcd202550b42104139674a85c1532f06c0d5f91ea3cc1f9973348dc5a4a99b2342d19e533760462d3f27d2549f800420842744448497e41f84033443c5a59734665ef299bb728dc6c8d0a662549f58c8d865e0019983f6e40005f8ac66ecdc004208424307c8795b2d18002ef8fa27c59929610c60c2337000f41e710c668000b496d661272638fe21841a6e43226050ca247d25245c9533f6660020f94d1f23d87acdc8fa4c0a194425245c9533f660000e69ca07e0fa8a46e94c5a4d91a11ec3e53312a4fac5c6c32f0010849092335a9f9970008b410ce8aff00107e104210be17870a0f11a22416830064011210f14aa209c788770e05c0db7a56000210421086110ec9cb11a0d61236407e0961607d11c8687880083f08210bee6b50a44688910e0bc21a551051540b81b6f438400420842384468890c6a740308b4141f44744c4b7375d1ba2,
  0x1173504688900e0200085192884431ab07e206c12a054fc0b4180329b20443e88e5668602d08c74e04400420842fcc46889022955d0084104169cb3a574e1fc2108010edd50b87e6eccd0150042e85a5b19de43cd19e516d3ba272371a1364c08661854d20440042013a2703c3305b331c7f4dc8fa4c0a194425245c9533f138002109ad2464853a18530d2858b09c3ba0021096d666484919ad4e8614c33162da0010c2299921f23a3342183e64e07f0010821081111a21c3f88412495808800841085cb08d74a108229d03c60d59782a3b2fbd079dd0c0e9c4007e42e2096f0fd5c2b987f07f0010821088d112acc2d3a70fed8dc7890724046751d90220021042172c2344482a03ce95f7cad0842050c1d03ba8784132f5bc3f572ae62e4e3c0041f841084a99492a02243cad765e0016fade1fcb780041f8410842284311a2243cba51211d1c943121a3e408c0979b020ba40780d0150f2260fe219baad4,
  0x174002104210f4591e1089206b5d748f3142b89e1000841084880fb78423444ba0a1e4e89fc9738ca614f95f326c8cc98002c80fa46b8f36447d393c20005d27e12671e0020fc20842530468890f25bd281645aeb586037600108210cee2de2243c8ae5ae5bc0042034a618d32856660020fc208421e05d22511a224acab02ba531281645acb5c600ba0011f1ee98634ca1558000074685ba95d9dc57400420842704e15044fc002104211242383d05c0b6180110206ac778468890c61841f2a17400468793f28f410979c653e2e8c99968462e8004208426b0d6a854ca604b100083f0821087a05222ce508d112070e604a0a0761f94e81002490acd793b3c4ba95979c98c88274342940b114c5ac22c001a12de9d000420842ba844aec44440131800840679ee98634c695429a1001080dd1bba08678003134cc600ba000364699870cc00098d4019e13a0021e43e93f15845800004024e587f00107e10421,
  0x442224484450a038d5a1932f6f38a7ad45ae400bd8008410861808d12024a1e3a72750c80042084327e6b88d112201d2a1c2eaf6c3f32a15c3e9704300010f931bdb00107e104210f41284688974a2404943c88aad1d393a1c6070c9b602f6f38a7ad45ae401e500083f082108a92203ec5388a0f4235e8d122f4f08a5ad62005956925079437132a6f2f6604c22fa2f6002101b0352bed3817c7940021042111421c3d4ed6dc370469774aa5956b0da12cf080041f8422a8541930f452d4c110206b50c9800841084468890f2f456b0b75300020fc208422283d411004db846a2232695602bce80c53e03ad7811024c9800841084880fb14f44846bd116e314bd0da1b864c001b13469c06e0002e93f06d0dc6323680041f8410853188d0f253cbbad35ba40c9d0008410844208293f35d9288d112201d29750941413f16233ccccec9d88822e9bb3dd2b22a0c9bce0fcf09d050f2744fca3c97664718afa98,
  0x123520164784000880fb14eb88af8ae3bd235c79b24e49dc9025f0006861817a00107e104210f527e1e44511a2244808403ae9d5a0502747301017a79c53d6bad42000800041f841084560a922029c4808a0f416c1281d01276846bef7a25dcbd3ca5ac52c4b36e7843688c9b134697cbd00083f0821096520a22846a554a052cc9cfc36268c6e25f232f28004203604988aafc3260020fc211562a85407a04009e1f19379c53d6a2982060800041f841084880a7120228470870b81642d82004a09c46bd15310f91132d7de5e8bb8b7296061b00da6dcf08d19191a4974c98001160210544c1160000207f2f60021042100c021050030fe8c0468890f214624a0d0c017df8ba310e22dca3f31202e831a1048a0a0251da43e9384047f93a1f1d3cb69332396badc15c22c0042084327c4688074b428251d917400210421052840468631162e9e54323b05ec490809aee95b71591160020fc208421ea4fbf2,
  0x1af08f73761b42a0559593bc9284133333c97c740ba001082108d81222252532a074591280da0006846c0008410843d091462939d2c411121f83e47e0c6e9d513ed722148069d1088125d02500cd1fd1ec402ee4456495c5a02c67acb59306e2118ba0010821087a04023444b947e62405d50a0c6201af3a70940f1271d58ff1f83e4b69332396e2d715c0800041f8410843d02011ad790804a01a744e51cc84c0f00f4227f282222bfa4a322a20ba649d22c4032d0cd1fa6547f0f88f6201682ee44564adc2b852d6847d1620800042084218c1008d1242026bc4174af08ba8500949f8b11d86ec3621f14779c2a05595922029db7082666bbcaf8ae240368d9020000f6cd094700108210c560f42443f441112034bd0a8156565250826666792f8e879477974ad72403ccd99b2624e3cc00d8142c086c0004e49dc901200000f8afd0f27e51e8233238c3a14f8e80002b8b250f27e51e8233238c3a14fbca,
  0x42e03cbd0008410844688974a24042092728ac52525574e0942204f3d83680a1c64be6c8bd1cb3a003c0a000841084d619f4bc988c1a5f001082109c61121e47f8f55a8b5cad9c600107e1042138cbac468890f256d772ec22053d6b9c6001082109772ca225761c60006148e28236400210269306611302822326c13d17a001082109ac33e978be184844fe5fd3fb756eb0df1180010f0ea80f1b400210421724234480cb7e32b908aa749c08c2884a6b832c0042084224431ba593e140250420fc924412180027b8ec4c13582e8c326d50c46c658002309c93b8d51740021042184f0a5f744c6c42342888700a08007c3c87c2e9f9a061b4140253a748c9f8b11ea1001f83383a87491dcb33333c0764a9de2309c9daa771964d5a182000046c8c25d230002104215c41e479ad21d000210421122939d28890fc1f03186674ee45c50490147446d0008402445d4410a0129d3a464fc588f50800fc18e274d7,
  0xc00240146273cfccdc8804227dc981c40cf338129449af3fa7396b2e0f44880201171a0d79a47b89a45011d4d6c40c382000107e104213586b46d07a116018e8ad31043d4a4ae0116000598a0636f70c41863489c46d00042e864a18188a64a48b92a67e22c0041f8426d83d07c5b43d4a4b21128281922eb376709488200000227301400107e104210222341602e0665ec45a0f92817c303f10400c01901410ee48480cb0a0128213a748c1f840a47104860009d83dd304d61c60220021042111a939d2cae0c632c0042084232c4688e494844038053aa36807c4187cb882804f028939f987e0f8e45f680d5d2734334402ee444b9ac95a05700a0008410850408903ae84e90445d20021009174e9184007e094921710008410843188d02814025042478e9c402e25d21f9250822f4004ec1ee9829280039404a760f74c15d20021042135897ce336a6d003d710000027b8ec0ba30c9b54311b38c00040b68,
  0x7f43b5b80a51aa8261d21710493d97ade1e4290bcacc7a04185280084108446ae65c23f8790008410841292327a2250f13b242d207680002e06d048d500108210c6c8ec2444498019060535b4c87485ccc1c010492997ade14a3c89f21e276cf06ac6d79ec887f0a5000cf4cdcfd3664a5a00ed532288518a566c2940041f7b0f94a6a990010821091e02e4dc44b3a43c4f9358003aca649da4a0010821083406c90d2088d112240100877dc138e30403d3350038010a2845210630bee99f83930fa0950c36610401238a4f3ac70e3513b2426b9db82000108210bef1120092e2540fa2384121848600210421120244101c6112100f4cd400e00428a1148418dd33f00fa2390d21804a209b324f0091c6351d625c4f48a1212464ed9e0200010821089147c224330650bce99f82430fa23845b931b400a32a1849e208e30003d67880d8da0010862f46835c22c00420842244271ea7dc225221ed0802392805f,
  0x3ee18c28a420be18052b1b726fb8413210841149dbf24a733d771302885163412a22e4ada08a5000fc0153f2102231289210991bd908004528603e31b001086679a7260510a2a7825445c95b415dc002104210fc2050c08910493c9d800841085f83a61131c41504c7e47b84093d2284b81292343c4ec90b3c24200138a7830a9e0004208422384387a14ab3022bf074d1c41532f06afc8f746f1001f88a12e4d70e90b8821e4b78501795c0b507a8a500108210a6b02e2249221e4d6002104210f42443124a540225b0ce76a47a4150540993a1cb23e48294129cdb104710dca1936cb30d61ad33f1d9a1291376b30004218ec6d5748008411a0d79a022e4acd24227f29d9fd1a67f6ff23b3fd75eff9660008410852508910093db788202edd52500084108529bf211a2081537572a06d25000841084d98801131b92804c33600210421080760f5089084fc1d346f8e20a8d61ad228704971c27e50883f081,
  0x671390b88d1121e4412a854093c2885265e8e5210f25bc188b8979140f91e82e0156cd8001e283d34c8f1372284b8e3a786726cd8800084108448bf2112c04210454a67886d0829a605c6acb472a712689716206b08f1ad4f0cd8261796f2f40d59c0204d31f00e03846ed488e000108210bf3112491281b934934948bb226ccd8004208431a18802a112130f42503486e5d7cd2620000eb4c16200020fc208421e9f83a69a2130b89798de519e81ac35a704e13e429c2cd6a30100108210891636e4c4488204a3680dab36cc1002146f7e06b091914844fe5fd0e77e4078a34d195a898bc9602e2c058833234ef419510f1ce00233cd01c85194a146001082109c1386f9999000841084641ae7a0225fd90f65469e393018cecbe35a4f6020021d2eb1fcca800160612c40c1b090010821088c6444f49dc733831b1979712c0f69919801cecf0738008cf340e3b220003c96f0fd6420021009101201001211,
  0x849281000084108637b713586b48a4717f2705359c266cba4cfa6b00108210c7411ae4c86bcd67b1bc8a1237f31d59e80083f0821094e2e4114468890f2b6d2a08467a0021087d11c2310c32400108210bf211a2241531008a95121884104131caa193b00943eb96620002104213d8fc0468891902102625426f1bcf51c125c6b08a4227f4c40471ae72648c73b100010821084809acbdcd08d1121e5512b40a31b12116372648e3ab10001082109ad10e70958a52684234c019f302d30cd19b5c2f44873ce1582a5923112c658c001712c0c8ccd8008cf340a29370004f6399712f2cc873800841084ee42c11a0301287d11c86864000841084480a53da83c449eb0c017c008079a8844318e711c21c7007e102320210453c534d281c70993409b99b8d02940031026e0020fc20842245f83a6098c8a379c13844b8d631035a4519b42223c4dc6abfa8d91d86446d79e409f03d229a3200041f84108426848,
  0x72f35e7f4b22e0f44a4a6b42a6d8d03da66c0021042135e6b23434c000cd8124e80fc71cd988122f3314c9562a45e16fb3600107e100910f6091cbb1022ecda7f16c2e26d8d007c7b4b68a4b360000913c468414350c3a7d0480021081c99ad0a2ea788d069da40008425f48ba714ea69da100083f0821088f0fa23a250890a2acda0360998070141562d9334ef4cf0684c0e214311645cd7a6b2531910a0835d04196fbd6292d040042008a01845c6222e6bc981c44b47859b4e838e6cc40ccc532558a91785bed0000420122c41cba6b2548562f92966c000d21b94d69ac004208432c4468f879ac40001712acf7135800841084a292b054235ca944254d052d0008410845288d1120180447a3d67a50904c0540a51f1ec7e6114472414b422c334621204ac8bb9528a5109812a682928004b7422024528008420524a02014afbc020020130d9088510c69083005f620c91d204c3d27a99e88710024935845,
  0x894acd1fa5110e1104037766c00210421054098013623b70a44680603911cf1b570681791f8650cd1261607d11ce8a661672d86cd0b2148911962bbbe8549f4981b92871dc6c97c762cd8004201061e0412d85e83e0d980000800db295200107e1042108e0bc468890400b41ba440c417c3024a0c6cd8f53657dc0d40100411c21df9c2c47ce917f890698e86313413884c08ba5a4e45e0d59712ac5b135ccd6ead34411296d4e5c3f1b338eb794c9520400022f92a6d40020fc201221edcace842b3f83e1a036cb69ed14969a001f91b338f361a698830c9c9390006d4874004208425e1b78892e25b13581843a700d5be13560021009179e5c0bc3d136671df297800107e1009172b3a26bcfe9645c1e89494d6854db1a07b4dbc0025a6d400210c684f06b4c3a7d6820021080301001a3d1eb3d20081aa3e66ce89d208e66c0020fc2084224048b4c682e9a82bf308a7851f8248c44c0e233610f3367a01c,
  0xa2e98271450b4d8c154e872a0966ba0e9405c8b5adf35e45c95c3d7f2968c41879b4ced9f199290a70a280083f082108910f608444964862b7d2988779a59c882d71ea5259b30c624c50692df000600c59876049c53d8d266c002104210f02090c8896361f16aadf1ea9c5861875be002101a630c69588c3d30eb7c0042084249c4688972ae30150183c6514004e99ae49c0042084205120c5e11a1942d3630544b410b95486096504db23a710a2a767786b01080083f082108302a50a44688985c49c1c0374887a4f58620c017c1d8020128f8609ec6c40a40e0156c684a238340cee992087d11c1961d3a2999210b615666c45c94bf98bb18d4121672e610418815d04196fb081320540045e5024a0c5a7d66c002109d80800eced3364887ac300620040241523e424d89b186700c0701a42c47e1f61d48469a4a493a814fa62c938005049b8c234d00108210b3611a225b2bef6be0a00e0900a2d602f065,
  0x5494d074e742ad0a423b27f30ac10a7530a474c327b30f184112f85f45841080083f082108f929c3d4a48610c4110238480600b01102704a018022114ea23444bcd9068d4ec18630a44d5991062e180203f96282c85aa3c646668ccb3b044002101a435e9a53791d7640021042174cfc04688e894e4c2d0256c6d7c153b100108210ba47de2343e88e89400802218434e3c2d3243b220812b634a60a9a14847e0839fcb9a43a9d4c31855f459d4c3cf75e0010e92b9b49d9ea98643a002104212d85ac46bcf7340020fc208422404208a11a1e5f7a544a4010438863b2e3d134057e9019fac077ed021fbc096eeb58b625400107c7c94e798e3c00420842fe0448795aaddc0047a00adc40024167c111b78000be17907a3d012010201d96b00021042111a2255988e5690b04803e24eb7dc601d03c060f1b3e0008454e80766c002104217e049c46b955be0000e81e6c652000420122024020024230d8ec867,
  0x292b80d39bc6743480042012024431c172288f0f10da6e3089fc8689a6479cab637f47113c27976c46c960c9273180290008410842436411a225ac36f0420d0272438582403e88e894fc1c985104ad7e73802008860ec88208093d1ec658bc474d727504200210021080108ecc2c009129f7851120ec4108008410852a23d11a195d7bb1042d7d078259a8181c9b956c6238a402204ee68eccc13584921ea6f3060840042004e148691af87a60d37a6924809c004208429c53a983358491378d2001082109612ce234448795ac28800420842614be9860f6225fcafa7aa5866d2d53801480041f8410847b14e12209c449ac35e9d4c298634ac5511c831ea09c0043d31060d3792d248c198d2691446146931604e0020fc208422443d86506477e6daa0112710292506be088dcc5e52a4749213627ced011000840690d7a6f87a474c3a6804400210421122514010043ee1f4473246367642d21a7e4209cd025,
  0x76c558cd1993786559432764c2d41080083f08210c946c48444682d0c6084093646b03501a04e4869061609038c238203933d2094090001a8d8c3020f48400828c351a80021042101a7dc468514841806a35f7de095a639311d0b02143d478788c1cd34de71096bbc7603906a00084108406804054764fb88d0810906a46825645d3b3f9248241a639587a094c1ce74de4746a00084290dd233e11c951c7bf073487492000841084d643d11a60cc40d334e351379ae2490b12c4e7120475cab9a4d135cb2172622350004208421301b1f03b27a66a08d9820488a00135883df7c227f2514898600be240293fa30cfec213f028c078e09391a51c9c9cad27c4f412923036cbdc4c7389cf68c41792c110d800f50240014326d2365140042012244c2d82a8e44e58db9395a4ec4101b9a25e4b03d021eca89f0008426b63b1390006054326d23644c0041f841084e09c30fa239921ae431344411792c0f99ec896,
  0x41405522a3009814651c4b1820a40a80083e0bc188473d2755220400c01882fa4a02a0020fc208420ac10015112dc40901401000c0302d06e0e0f49e0488130010600c417db223e052785090340c690631130042e892e08e02400210421388241a60210481f44711716a7b00e1432533321d1562d921096bb953670c1080084223dcd0b5306620c38f072a85a661b32ac2e1838b50010862e92a2893a10ab3c6206e4cc956688a6d82bdc1e070c5b0be6523c000420122ed93d1953344a22e1381d50e85a92d72a55a660b50011749514442acfcd20db6882d4004208422461639a042491cab979e821e6615625aed8c198830ec158330716a0840042132a668cc9bc650c99938b525a002100919fd35da44e87a2558723b6306620c3b0560e2d89200032a668ccb2864c2d87200084024410cfe69135e743d12ac34ddb19a3326559332816c084001831a662183b0516c34c00420842245cab979e821cd3ccc,
  0x18e324d21cb50b1062c8bb001082109af3582413ebbe30062c6c9c475ac5d8c0de1be2ec628986702ec004203c4071f803ba064e0a129b5387106a000840244e54a4044070d7b957e009db78b56c61122f1282329f4c3a602fb089fcbfa7f7161d513816a002104213581945acb039411a413f2102db8d2a7130647cc39884ba3508cc8690a440783d022e591833141482d4000a81771f08b8001066cdb839a1e00021088e10ec966b964622c485d8d4001178ea1282449f45a8008410853c11f5066a4c28d74e6119f907e49892c43827000084c1a5e4de464110004f49888c82100107e1042105a0c0193710285ed07bef0c017c48020090130279e9698764f80019a844e6085222810a113f93a4fe8a33fb382eb01000084108448b66040109d308e894e4c288256be080004208422451e820003350129d0396e4c0b8d511d0b0270d46c608813b9a9826b08f43d040001af9eb0cadbc1000066c01804003,
  0x10ed54e224c04ea3c410d96d24cc1380077aeec940d9001080a1138536a70e20d70010842333e6c6fc813c410fd3a01098323e62142d0273421d83c862ac3580042035e1ac1482704e0002604d3d22ec004208421fdb2b5f7de8344688900c13420cec12018060a3e0522d45d8de9041181db3e6c6fc862915103158d79ac844fe5b83fa1ace540e01d3c488c411a51072063e09560860d3d9242324a0ca99a7f6eb5498e9374f745a8008410844a8a411a2243c8a25b2b58b20950004986b9284f661cc40d61bf1854693f678cfc760d6001082109ac25a6006b8d930efedd6baa1d23a8ca99a694cfd498ee1ae002100df24862230a8d388a71df14225a0013d9197f6ea89200032a668ccb3c5264fc6f8008430b1f807d038920f1081088fc86f000840351208bb076758ec8c52446bd3fa7d2502ec004873069893d181250a1462800841084488297e0e983e88e49133040c488ae59cb73971770a932822,
  0x11a1a69291d80008a4228d8fe8750008410847488d112e912187d11c115b5a1a6d0acce608204b1c4f49c308094a67b423784c0a1c2252cfe8dba8c8d91a1a69291d2002104211211586b0253d21006f42c7e01f5b5a4810519524a788d069c748008410842284e7e435d29d021041f58dacc1bc00267b425dc4c23425a1ae0021042111ae55cb82a1ac0021042116a08013a4411a008480600be74404006052050f48d43c20de1407d0fc8f80e3a65bee5dcd0468c535e7f1b63885c1e891020655a7f8e4662a3077820001081b5b69104350001ed3d60205a800841085b33f30041f44736c6d601841369040000104272a50a4288b506e0e1220bb0be1806082747a3500b016001080048026c473c0302903835db19d208c8fe794fb6d60ec413691a800210ba4744238138008410865b82902c789f788d0382406bb957e009c230d67e40ec3f504a1071043a9e4986f80b000841084f123f9e541c6a450,
  0x70141de02a0020f81202a18c3201605e0c423b710401305dcd4002020289d14840b42785f0c0378020e008a108eb1cf02e04800420842732378898e20a8d611425cfca113248acfe99eab48d82009cb6833e38000420842fbc6f08d120d3074c6f7e0fc80f1469a2704bc9711def40878e072621d808de0010806d01b2c048c7031b95a209950e0001084de1a77c048c0042135ccc8778001021f9240e90010821089108a108448da39ee4c0b8876f21f1b5a491043780041f8410841008d1120b40a0de7ded6db31eb12017c300259a8e4c4708774c114272501c0204100008410840100486c23428a420be18074bf30fa2399236b6d0868410ef1203780d9cf080108ee46a8e3194d71c377e50cdca961bc002104216987a4200de49277267c711d8710e18ee35c3780042084200921b8f0f2c90229dc8e23b0e09c33586b8772520807a4971142464f5ecc732c043569bcc1883bc0042134e6f1a38ee,
  0x109114148c5016ad1b73f43607649408712488129a241c64a4933ce1f6442890dc4e0c0cc218150002c004208425d8bb88d7a24a40041f8410844502c05c0ccbd8de9341e485ad77f0fddfb3f54b2219100e325000210421120245d30e97e02243e88e9980a00e24d490accbb16e72f3364404c90843e4398334898a4c18176cee0cd1250010808a9af24a499324987f237cc0a8d8c243c004208421400a88d1943808a9ac1206bdfcb9590049887d057e41f840a4710492d260871c00021042111e1f447089498acc4604c1befc81480a3af20a4c28d5344c88780090e60d3ca624f43286500083f082108161121e55a394098314149157e4779fc8209343787190b780b5de73f8900fdc434457ec965fa3f51c000210421798234bb3cd1bc0021042110e248404801c623444b6e4a0f39ca9a533c440930209ae5901000030062cc3a610980006fb1376647c100008410843e88e4982244108c444fc805016,
  0x83f0821091e11a2243c844194fc80a9157e02422289280a48959c9a80d01e044098152f88f000841084e51d411afd00eb677e0088480843604548f36e7f22027bb97a08498e293f67e478004208422292cb9f10c4a12487d23c00107808414836138511c0002104210c41802f80b0287a8f488d11201e6a0016ba764318e51b813ce93641c0095c988e10ee9848084124e5c9481e79c8887f9115d4f44b000b00108210b639826b08a11328b089fca5e30cfe8c23fb756ea5d60e51ca002104213a02344481803689c470871c013db1cc135847889a621c0002104216c88f5d308d120210494454a6925cb9294bef38d934d1fe4448412c61c38000420842108271d06c7304d611e2269886e00083f08210cd5064134209ea48a8f4468890f201801863394764701250161f44724c5672686f08211922026222492fd00501d72ed9df84ab18a218d81154b2991fa9197ecbe5fbbf80160021042174ce5046889,
  0x3109b0500008410841280c11a2246e39311c21dd309010824958b972284a5e70ff222421762ea7a22c0570a02ce58124a5f9364c18ac7d1b6030003184dc61098000841086609ac2286b489c227f2fe9fdc76759340e29355124500035c6ba01c960006bc7bd183ee85218c028512c47548f050088d80f301d24a000f0cc123c0020fc2084200c0a0063b2224e503208335522a3d0c647828015194454d61257f2fc8ef020120204d7c806dcdc041a1f4a120a4c5042844e14d8200010821092c1122395a3f325a0801000083f082108de934404468890f2acc9692c72a21222c057e84b83ea4910c965fac067ed01dfbc087f102a5f12c000fcc9412e0004b09312c001080c01873504891126034a4b4000df7a460cc44614d4a28511976384b0004208424941480a3a8fcce0c45905224474852586be4c125001082108de9342243ca221046e8d2ad97ba2ac96000a085066c29f24a0008f029050d9c8f000,
  0x9a04d406000841084220506c02240ec456f2dcdd3083164002104213b2d90060b26c6334d648722651489186844fe5fd3fb752eb0cc1c15253409a80c001084270b211c21dd343c88a0600bb60164002100b2724fc0480b2000d8e608cd0010821080c19ad86609ac90e44ca291230d089fcbfa7f6ea5d6198382a4a681350180021042108813a0eb6011a2245908e10ee99d0890108249588b0252f387faea5d82b4570dd2bc581e889e222b85cb80f44b22250c7d26036cd811c3629b5810cd224601fcc61228704e29be66a334003b85106609a3df228002104214922352fc7d260374d811c044c38e811101ee5c6e800841085c908d112241c9ba61d203c3e8b02529208a10847a740111ac35e4c98b8b11642b5790b2000614c226926400067ac94084426891400033e439a4306611878cf001082109ac14033cc226919e002104212bc58046bcd210002104212d059c46bd1160002104213586bd87983
]

private def stream1_1 : List Nat := [
  0x84108430ba611a226400cd87c03dca9483cc88e4119e34a31c6c061001080489af22494df919e34a034e680f72a07a68a092ce5b98b98431633466800841084400894a120a4c3e238f3614f9120010821087a00e7284480d044454593f9542e9828c800a11ec4036e6e0940d299e904684639af930d14e39c053e2c800420842f38448a914ead0968cd30860d8ab174c031c638004baeb8c09958c2a2866800841084480841250f22280d6dce19ba08d160489cb8442524e9e70ac1523ec5926a4d061859000346611813163022c8004208424944480c895351f99d8164374318907da9183e0440a0f9dd080d0cc33406000842cb5c90871ba002104211223a43e39754ef9c0788793c3340041f8410845908d01a7b8273a6120e484912972ef387dcbb220af8a70b2000d3cfc00501e734213a66a31140e8b20010821085125818c0600700a2c8ec11e6c26b24391328a448c34227f2fe9fdba9758660e0a92,
  0x3d2762170033defb80600511c21cb127e3dcfcc6000d040620c08a04c4456113f97f4fedd5195334a48060005089b08d8c0000ccccf1a168a24cdb1b96402c80042084244446bd118059c8847d72b2040f0a9000281d30920c2280004208432541f01e11a225280800c3201ca80f9af0fa1d1592be2823f8a0000280cf333614f78c19b96862800041f84108448cc15d6224180b75da59c5048722668d328a00004885030c30a2800041f841084480848782343cc0080300a01861222f44bb1604c6b4ca586100107e1042179c1e4a7ad480818400420842ac51e88d112241d34e192b2892801d222201cabd1220080000440a0d80f301d0180020fc2084202c468890900800603208335522b627dc5893f23d0c6014470877e62c8308440a0e85283a61002404243c1604a407bce4c6890549117a25b88a0cd30061d3000b000618c2b15228001341833089818a98119a002100ca22afe43088412494c30800,
  0x3ac2243c96490a8896b1b317a4cc0042084223c540890f2210d8445163015fa12225a964432d223655cb39755c0b58c98fa42c2a00041f841085fac061121e5fb4077ef021fc40a97c4b40009f2022c459c3c610bf5eb1833686f4e43391620021042111e4944490916630dca8a824c888910df63cc74e48a80010821088d0f2f3d6c96724a0021042134a1e0418894b3208512d85b2590618a861c6d17caf730e2a0004208430f844879202b48abc857b69644191b00108028020140e984808488a4b9fa0a00010821088f0fa280220890f27592c81d106731b3bf018a240431b08784564d0de20246531ae02ec3e96b0a00002acab8e85f72208c8008410844784c49822441488118890948a018a454d612621efe46fbcc444074e93f0360990c09198c3151461bf140002100907e13308796e21e002104216ce2240e81c3ae88a3822190521087c8730669131498302ed9dc19a140000148286ce08000421,
  0x2ec3e96b016001085d33f00fa23084a4d24a4cc0041f84108499bf211a0a06f829382fcc3e8ce120710d7c8072af889f9262985b9eb8ce001410a0a9a53e6686f80084108447c9a1bc429e893e1125d8b70c988a21a02bf4244964968ce001082108c911e2242624c02ce54411cf24c888808df80afd1e912d31047d3e0c900108064967910f50cb1be37ea5464800841084b3925432224ac80a8fa888d2b0e192339fdbfc750ff9fe8c900108210c3e0f24056993e0010821093311a2243c8908ac6bc3f081900dc09a8831188712613824a5649eae15ac3e8998002dc59e3e93d001082108f31f023571bcd2ce4e000420842fcc44a509052628214252aa6cca9350010806f49a266fcc85bce900212229287e84cc0042084223c3e88c4982243c8a82662b04244580afd09112d4b221a1f3db2025d8baae05ac64c7d2162660021088f24a4cc848b380afd09139525a4986fbd2306621351330010821088f,
  0x28f0f8ac81c9aee54280008410842dcb33d42340294787d204ac8189aee548c800841085f908d01a444149d17a274cb711000a51dcac8103a4440042084321c110c5194224c19d14c4110c0a5050a68c7d00083f082109b019c234030030530f0ecbf272e45494926274f38a5910530bf06700083f08210cb33d41e40291588b0f1fc922162339f90a979c98c8894b5a6f4c800ce00107e104212522c131879296f4c802d25a72205bafb19c000cc992278a345880083f0821094f2ec234448795acb74838a900107e1042112024444ba60a1200651af162281f94463d401454bd02b24f54c3d12982dc6c2ed1400021042110222528482930f88e3a9a53e6685880026b414403f2140002104217dc2344480300caccec8a0194454d64227f2fe8670207e4058480e902c002104213581a80382046037a4d3f911a2243c851266d84421b088a10602bf42440761212d25cd9ce62590fa42c0b086162465edae0,
  0x4a2e9678c7e1001542a05d0c00f5f9b5291a1882b15b774110b2b7d5a6f8ca594f12eb0c50282772630ce3e50aa0008e18a6162800019130499d3711a0c4000ce994512a409a056001229080440cedf5c40180aa0002844b01e78dba8440a80003385c73c1400000500e804268000740f0f503c00107e104210182341803202883c088514660483005f4228e9f8b9b0b813827884104939d2b640fb3246e8254a28063f84135867cd6a5e2f9089fcbfa7f71a5d61ba50e658dc01602c00210421082610d184d3826d4e1423372659a584100013548a9426c3994a84d0006e4cb34909a00134a6e23a34537841000610d1b4b02c000028076a80480022a45a17c088008528c028a0100c0165980c00107e104210aa15a6b0541120440902c05c0cc2597b1c01802f8620160c214a4584e18c2880c09a1051e81611c21cb127e7e63e8502b40a0210490ce0160021042174d200468890a0f38888804a12088c806,
  0x232002104211f24361888d0f2b6cb08ae5a4444004208421a83608d4190b1d28731cc002104211a223444ba555c1b0688008410843d06e3ea831ad0890d01701caab8588f9f986c7421507c8620fc20274214218b707f95478a34400420842154468797030c486adb5ba2dc310008410842502a11adfc2a8005550b61f8bf58a15000420842434870f911a1e56e84a00107e104210580b81997b11a2240b05709a1590786e0d4fc5d02b3410ab8470871082082a8110c5198e984a014005273a58fc151198604748402205c0cedf5968181d32780b0008410843d03d0a92cc5008951c1a824a3b0ba18196aa90f91fc674b62d4b556c1610a800278cb57c5260dca8819c001bab7d0302800041f8410841908d4661811d04608813d273a56fa9440f018100e21128670f8e443100083e0c02a855000020032010ac0020fc208420f22320f3a6fb8f788d1121e43706a00221df8a31740821572010142104124e,
  0x842234448795acb5c8812e00108210834086234449225668ec359260001d82fa352440021042111f128088890ec1a42f8ff46a10d2a8821068a48e8008410841b03511a224f71d801a0290322701e3fc0041f6ca024010e60ae8e4158313a63980041f3eed88288314723980041f84108417830078548468897dcd9447087012008e9c466c40ac820e60ae8fc688344a22008d11d74aab8410ff4187d5ad0500ce1702a0d1001084373ee418d68438680e6151cf11d0003e43111a00108048084114e915686a4187d42e1040010821087a1cc34446a3f1040d07fa0c3ead682e42c0ce1402a0f9222dfc8649c5b8344004208421b8468897e2e94538600e0aa5f988004b234fe1fa0cee78adbc71feb0c7c8621fe0021042111a225d391a1009608cc3b6fa56c1536104a87883104238b15782ef14e29c004208423e48688d0f2b6c8e0002224648c8009d01f90b82a036d848d0008410852c08979256cb0aef,
  0x48a171cb32d1f80020fc208423447308d1120b4192396e21461a8579a800a739eb41efbc0889023a238438fc46e954358651048d82110306c0d51d9ee3b01da640d10010821087a268944468894082009b0183d0de88192298c498970ae16eb4c8180083e4e87994e1eaaf95b903206002104219764b89307915cb509d00001a028f41340000441a0431f84891d8600e08d47e00083f08048b2f0580d4f01ee3b0034052080d61951dce10ec17d031361f81f92b4ca1044987a0f556a3f0004208432703cadc24c00210421546f04468821f8409722b65cc2e07e00023a04493036268474004208420444688906a7b8ec00d0152b513b8b54e03c3287640c4d000134022498930008410844887b46e224358654aa9411b08210210a64cc554e1d9f980d4084d89a018130de89992e5b8b2057134001082109da11a03dbf9360010821081811a2243cb7a266b256e102268002104211f64425588d5ca4cc00420,
  0x27c002104210540a446a1f6c8e0040046076914f48730b8fc5d384a0e10e436aaa1f04297393c00108210ba211a241d185e0be82d220730b21101f03d4730b9f9c2c052808368541f246840ce80fc4310a1261044300023e46c0e82c80083f08210a3f11a2252d887092970484f40b28e41792a2560a814b647000ed229e90e61701cba70da1ae1c84900108210a0294e2342d06d077379d292b001082109db3b22341483b40416836cde74a4a80041f0560c4bda300b4808150296c8e002e2454160ec37cf3476164000494730b82480083f0821082b0628c04685a4040a814849120210492ab55e1782480083f0810f8800b282d072440b819d96849074ab0e70820948647e47e9e25309d12a2566813ba6634c124004f596af88dda8b2884e80012a2566818d2671b640c00420842498448792deb34b4ac95ae2b87e0008410842c85f11a805f8aaf74e20824a198a27487e07c9f2df02c8000520a12b83f,
  0x3e0e8c050872ca80036aa881b038b52bd57caec5c171000d8c14029014e01004e10ca5c0004208421809508d0f253df8ba310e57c1d9f0052594052000daaa206c0e2d4af55f2bb17053c0041f81e524b50001f0b9c85165000fc1c03250da50d552bd13057c004208421d83488d6cd38a162036fe1b4a194757aaa84c14f0010fc80ab728e00210421576224b0bc82880020f9502924b8a18008410840e02811a225019f00d21941daae74a20833b2c1f04249312a00107e104210ac7e846802012124860872540ac1883d3a0d3c0e14208c8091e0290bce9c4009243e12400046088748230000c01752220b41c164339420010821093f4b02343005f1213d1013a7052119c013f00082d0705027e0020fc20842d504482f85c4a84808412496277aad5560f9b00662540009e202896181ac8443dc0ec9f12a2564a80013e0bc1cdcf2b10a93d08d13e00108210ce511a22433bf155c20888b8755407071b80,
  0x50234449f23c27b83486505f0b81dbf1746ab9b1ba510e2083006742efb1c71190f82d80041f84123c063557de0ac1a09085c7ac4d94f0504a9b18601360027409b1360004d806052fc8a20601360020fc208422443db806cc4004483b0ec1c0f73a387221cb286d554ab84c08257ae0ca49501361f16a89b00107e1042100502e47b557de8c0468798182401583485c7ac5b14f0c80a4f703b6ff104a1abd1f042d9292e5b821c573a39741d8320008825c00041f8410844887b05e016093806cc4020983b0ec914f73f17461900544110e595002bd0da5260b2a85410560a0640010821082911a224f703b6fefc0af9430da21ca22b30d27f8a39440000740e43729e0021009143ed984087674e4000017029e7f45b01c2540a0ff1e30e019c1f42c16c0020fc208425c4468790527b81dbf06fe1b4339434007f8a3abd130aa9650702002d95bac92964416d8b600107e1042105ee01f988d0f20ec3b070,
  0x108210890108229d12ad10e1955590a001082108b611a1e4af93c06b0b997a453e07a5f482910487d0c80e0c07d83386d3e48d81f37f1541d9d1887100445551011f0429698aa001082108895693a08d2aa85a404562c3154002104210528ec4688943e1cc3405f40a0695dabd2c25a45c0985e6bc84080e01c0008090a1f0b1d621261540680042110e1227081c01c068b8936052aed5ea1f2c25545c0a68885c84bc7c18c504d31a35fc0380028560663ca080084268186c2b34ceed891c2282319dd0c6001084c81ad33ec0cb9000202429e3171000114219ec2be00210421278235f49e11040a5b23800ec0f9f8a3b7468d8300872ca195221115544f00041f8410849e02c11a7b9b183b0c0dfdf81ec0da57cb88879d0e889e0008410841488d6c81d9d18872784f0004208427b846879076e048d3802beaa88594310e3e221adc7462cc34aba2e2002104216c623414ba76c81d8a200083f0821081c,
  0x13654c3200247e780f58650727f8ec01c26c0ec2480083e29a1702f4600d11f8653e40707d8093d60e4ec1da07654c000fb2000a41cca73d80ec7d8003b27681d90000076dc00390767a47d800840429a71d57d20d01c88247e7a4329f246c0701fb7d14c002104211f6234449f113696d1f8870ca7c80e0aa27829804c7a7df0ba7a1007e40a44d80083f08017b5669c8edf48290ec17c413f34880685a2bd5765989e00083f082109492a62243cad424cb5c570b400107e104210f48c1b188d1120a50f8802e2511d3aac06b0b83b05f104914f4ab1706040a49535a84996b8ae14c002100780200a014abb57a87d098b42d22e05309802910cb915512f1f06314134c68d7f0100001b4301f61540004d8aa01226c0041f8410840106411a2243cc8f3c0fbd1fa5b0190b8328872687f8f701c076e01f837f64a1b5b1bf28821f95eaa32923ec4112625cb50570fb00107c158314602d8000aa16cd3caf8aa,
  0x216b6d6cc2d1482f0b0ae807a0027011c2170b41e80083f084248570ac7e80480204c0f51c82f85c26c0e02888e80a2585d0b418120b59088430f81e310e4f81f826001084bb16947e3ec8608727e0f8f61754164f84d80083f0821082b062190bd88d2ec26cb4a3f2180f4439424040a50f88074ee742f03d0001a83620e2ec0002303947e9103509b000070141d04040f42d23f0c8002108641368e41342e2cc5a51f90c10e5d8f61e9076098004208425d4fb08d4164f83383b07c7b91f25805259439cf4554fc425176001082108600be23444ba755cfc67a0822325d400420120210452ad2d20003606a3ec5980041f8410841781c050098f188d3e47b9b085e07e181d1a0b10f38c3382600107c15a3184a1b82f01c4888390586c0e68fc2c83d1360020f8640560c4bda310721b92206400107d1c82f0c84001c9e93d80ec320008410840e028896234f94470bc19e3c3a53b00ec320000921445b10a,
  0x4040a014ce843220957be90be0bd2203809076c3600083e0b0170332f61240041f8410840100109a8342b02611b2dc16033096764f78300647a5ae2330901702f8604740e82704407e1f447248724205578821068a41f800841085d33f34a2234448dd01a205d0b970d819807a0407e0021042112021046b9255e2481d00083ed95af83204c0020fc208420586880311a224030084140983e88e898e8dd125b0560d04803f074e08f88820bee0c0b00084223c011eb40323cf003a0d21d03b3663fc8f41481c07c769bfbf00921b61c0f820242e5d42d1300e8003637e51044649154a17c2480084223c28b543f4d7e26cdd85c17c2f0026b282c2e05907c124ed20e9d086c8d03f0d84adb202907e0027003f85a2ac5fac507e0021042111e1ec0e0286c22262d85a9be0fdc0a1611820441c2f1f12716dad985a2905e1615d01240011c9c10b4560bf58a0fc0042084223c3d83d112e050b08c10220e178f8,
  0xa121cc231929c578b9ad30260020fc208421b074be911a2243c929104a885e31b0a21105808702e06c0f2086f21a83e12c874171d30679944987b14e11e05c00420842db5f80890f8de5f68170ce7f80b8006f89343e0bc0010821088f3586b643984348c644780026063936184348c5c47800840245cb81b04b0e9f987c0b8e440d800842e4843c3e1aa1a90885c65ae98360008410844787d11cc910c2af1041680041f00c021050030ac7e84d8090921682f05f0c08081482a0d80bc18a390620021006c3b62401b86d0d80005d8481360020fc20842fcd0fb803b62342e0370701b4f20810d8abc3e0826f80ed1c82b0e86884d9f435867e2926223e1b00010e1f2b3c9316b1360020fc208425b8a608d0f2b6d4c0740010852c3a210e1b40041f07e82d2205c070120239d939610015a3e47219c1dc2c0bc0021042111e1f4473a21122403605d0b41811fab34881781c0590867642005a00107e10091,
  0x10e0241783c88cd88f79d32081001581e0a61b50606e0d43555723f40e208502170f81707c85b00e002104211444983cad85a42bc2e00083e52c7b2c50b60002805c74c14c00420842178468890361b8352ae47e2081a361054401be83803c0002e8608588f8fe0670360020f8300648e40980083f0821084b0580b81997b09a83c4688939674c180324661802f85a0748e82784e4a201d009e96b81102e3a61bae8433081252abc5808263621c0981742ee203e01e6f201c0041f8410844881801e225cbb799941f0932e429c24c478170010821081711a1e403b9210e20157aa2104145128d50d44b02e32d74c01c0042084224440aaf2522098d8bc10e2c02201300e845f686a0f83550b80700107e104210f42442e05b0605ec03808112a89f9ba601614c2881604a19d1d23902ee5c0f3790f885e651261ec3d56280700107e104210f42004885f0c1041c03f06daa8809c7f0f8104058517da6b0d6a3a,
  0x1eeaf436000840244339fe01e05dcbb8001a05c0041f8410843c06c1220c002806422224742a80c619d161607a2f104d09e1e6b5c3180083f1fc3e08f29c3cc7aabe57a2fa3e48730868d8c86c00107e104210600c83608d112108272b34588e83285e000d3a1a80509e0020fc208421351d08d3b213c272510d82004392955e20820b4e3ee7e1f386a01e8945e07c16023df694e1eab29628ad132adc678410010821085d0022f1ae20111a224220b00bc1a9f580a72e03dc404119e19caf1607e0b2de79060820021042124c1e5692d815e23c00420842e48468e955ea9c414c90d80021042110e1e8400b02521382f08d55e2082e9265a4a60578b315c5816c2ca4581f0333980bc0020f94e1e63d55f2bd58a2f82f0008410844881e6f0fa8338225506b0d78410820021042144a2344480f72e02806a280ba000061ef0ae134288000dc17d1581e00107e104210a22344483f06201c09bee6ca398a908e,
  0x6e2cda6a4353d626c2389a2441462506502e8b83185e080108439d81d2105578a2104b65692982c005c00237410110053630a20000b842080944ec8810a205c000600e08d44d0008410842384111a1e41a2af3e02080680a096e01040870ca13c512d28665802880083e3d4a4ab7570580278008410866488d54e12c004208424d11b88d0cae5d0200f0820011b0670ca8dd0403401478db18180e0e599f01700107e104210960b01703309283c4685103c0c01944a4541801d05e08221c2785700226cec1e902e24cf704e4a22015785d104004004208420340508945024c004208422440b8891001f874a5055013a70a460ce05c004208421e848aaf1122080b9ee0140350437b0cb3851e3800c6289694332c005c0041f29c3cd5eabe12c5815b86300107c270b00884a52886302e1f23f88f29c3cd5e89712d1f243984346c640b800840244742a802e844361265302b8599605948b03281700107ca70f3,
  0x2c8af95e9262d82e0ab09712c1a23e06a942c618aa811b60080018d3089e8c498860c1a800420842f2c449077141a00041f05e19c1c1d83b64002002903878cf90440ca8fc338004887a42f860077128f6153050d8c3380083f0821080411a1e4178170560941c1d83b64002002903880a23c4b3c67c8300670d1128f9aa80da1f03f06a1053bc43ccc2ce434882ce1f04256e01700107e1085110e17992949576af8b386a0010821088f11a1e4b39685ba178004208433303c9672d8bd16c0f80a2001009e94880ec301ec4040a812800841085f39cb11a1f41b8388501b51781c0f81f82f8603a4abc1d8826f805c0041f69c8e41580400107e1042100205c02002012234449f53ef0d43506e0265a559aae8947e07323f8ccd404388205e0f2230400560d12c051070944ed88104ad4880060054fc8008006fa281ba82a40e355b087074c8f83385100107e1042141ed95f781396e2343c8300642402bb55,
  0x612bd053716a67dd08c0b0e30300b00908005c7a1491eaad4048008410840b9e311a2243c80f72621d2c09072aaa00c07e81ae3129c0e0ca208b51251fc4095b8170010821084446ad4c46889464971280750ca24040b5755003c3e39310e179cc88202e0021042108e0e049934014234448791200d15407c0fd0351340e10e5a80b09a7382082e0f41eaad40b00084132c2e0a2104aed5e0ab16630d75816001082108587fe018f723511a2243c9f70881391925c4a019448081550fc20687c81cde4b50186ae81031870010f3d6eabe186024001672c0ae40400083e0c85b00700107c1602e0668ac0100083e0580380100c0200189b4140090085716c025aa9d505c0040041f05e8c0160b50707602003b3b40701414f3fc78c3284447e02400420842124048023e2234448170ae4285b06714c755a73e93c20e01b8820540a5221e946c865be85f0c01943e9f346eacc36bf308a21c3e07e2ca12965150,
  0x6a40c001ca57dc0141908e10e0a437873416024004208420a44689a4040b82003b4b08d0480330e2945520811040b0151f30cc02903829000d781b8710ae0b8004210ed12804ca500adc40b032006fb8438291340b8388574b00dc2000900108048091066aa02b8008410861f08901e970f98341267b81b8008402443e07e55e208479262cea60198001ef30c19000841085af08d0800ed2c0904a2204152af0ca2090382c656e5cf980d05c002104218821e661caa24c2cc61ad3058002104217d4e744680f068e5cf99340540020fc208427d5060898161c6060291269612e0400687b8148008402404887b5501fa06c0e2d40a55dabc1562cc61ab55a6250148002ce55d5c02900107e104213e27611a88d0f302c1d8408187680ec453f21940b1e70688f0380775510360716a02e59cabab802c0015cabc5762cc0b8008410841401c47a2343c9ff7d41c03b8875513320696781c5a95e2bb2120580041f,
  0x9200e4151f10700a43e88e546fb92d9b31065856a82900108210bf311a03414bee92210220c926fe074148008410844808a88b0f04687920a38d6b2f1184100004208421004682992211e20c926fe0741480084108442445124235124b908e00014a0c0d60a4004208427ec46889742aa4404bd7021000041f8410844408510efb92d87905c1f41c44510cfd1bbab27eafddfb038001084440380ef108b84926fe0741c000841084440857e00803c81d0387e6491ff9552f16106b2122fc560c42aa27d533c35b66cc461501488896d49322c5f88a97f856c36153171a04bca03bd63e6fc1c0002b0570a8ab706e00210888822fce4882c2e1249bf81d05c00210421115114440860f24156b2d55ae2f41600083f08210c1800683044879832fb8470870521ac3baa940ee9a0d08087906e5fc1c20aafd6095805400210442052210492ac052002104219532e04681d6fe0a40041f84211c240384568d404a33,
  0xad80b9550560021042111a225d02ae104498479592c85555f82300108210a581120f92e01f00107e104210f41201582303e0d046889548ab832b8503203c23b843e220205ba78181c03bc0d74b03a2296a972ad80b955032002104210f02104108d882499d28710ee9165543f1862cd68ac65a82f4240008410852c08d1121e4483a58821c43ba459548f21f86555c208930c3166b196a2d21720d0004208421e82425811a2244801c0ca9015703410415c9303b2b2590ec2bf5ac3f40e0008410852888d100e95d38770ae0021042111c07df508d85c03d2c1d87d00ec40ba526c1dc0e81c73a79c1a01c00107e1042108e0c0468890ca9015703e06821128ba51001ddd384800107e1042108e0c04680f7470f0f9385104e1c381ff2680f81a25174e20023800841084ec08d0760dced01d88b249d28770e2b45612d014611c0041f1ee5255eab61280a8004208421a43b07248a2344487947a8d41d837,
  0x862343cb9b4702104106574aaa0934c781b038b52ba57a2cc1b00083f08210c1194ad4c4683001ee6c423a509c108f19e401a0d40041f2923d55c2b51283f4a52bd6a65341a00083f08210c8f3c02343c83094ad89d182907200c43c348160d2063a55510341d81f81c7b83e07e2d40349a028046e9cb286b576af95e8b8050002104211202284907a4b0971bf12e97656d6a03400107ca5149296ad41480083f0821083506d0b8468893dc8edcd9e0108208033a55507dc258930140344387c0fcde45a04507d198169d901ed5c32b8d0e132dc812611f0cc7f0a156a0700041f8410841537100b2a21708d1120c014bf17471284381946afcc1c81c121114492584b92f40c8008410843d12e2e02340e01f07691438aa89ae1f85b8ae5a6070004208420d0243a611a225570710ee19522c420380020fc208421e80e08d0720640f83b120914b80715501f03f02374e1943802b2d503a06c0c8167d61c819,
  0xd81d301d88a03c004208428d4468890f2019f880f87d0f002871468aa01d87e0f80344d2af74e20a5892611e3f4ac8b956ab016b89900a002104213d6838fa88903ade41f0443ca7b80680d0010821089100ad492288901e0ec243a570aab8330050001bc39a0b00c000030033f400c004208427811988d00c0e5cd9f76c48e84208298810c383a55508e0f3a0e014062612250fc0280041f05a0c11982d00107c0e4ac6e20bc182300500020f87245a8c41801c00107e104210332b0468710e4fc62501c0500d0031f78170301b0356c40b40c80083f0821082f
]

private def stream1 : List Nat :=
  List.flatten [stream1_0, stream1_1]

private def exports1 : List (Nat × (Nat × Nat)) := [
  (1215, 0x4188000040000000000000000000, 0x80000000000081000000),
  (1299, 0x80009014900000000000, 0x10141020),
  (225, 0x4000c0029000100, 0x402000401),
  (226, 0x8010000000000000, 0x4000000000000008411),
  (234, 0x400048040004000, 0x802100000000000),
  (345, 0x1000100, 0x4000401),
  (681, 0xc0000000c6000000000, 0x600000),
  (151, 0x1000000000000000, 0xa000000000000000000),
  (304, 0x2020000000002020000, 0x80000010806000000000000),
  (499, 0x90009000000000006120000, 0x802000000000410),
  (417, 0x6120000, 0x80000000802000000000410),
  (653, 0x8000000000000000, 0x1000000000081200000),
  (521, 0x100, 0x4000401),
  (662, 0x80009010000000000000, 0x4000000000000000401),
  (804, 0x9010000000000000, 0x4000000000000008401),
  (811, 0x40010000ee200000000, 0xe20000),
  (339, 0x8000c000000000000, 0x100000000000340000),
  (757, 0x40510000000000000000, 0x10000004040011100000000),
  (756, 0x11049590000202000000000, 0x4840000900000000),
  (425, 0x90102ec2c100814c, 0xc00510900e20401),
  (812, 0x8810880000000000, 0x100000000000),
  (810, 0x9000000089008008, 0x800221),
  (668, 0xe8008000580, 0x1),
  (192, 0x8a008a008000, 0x1),
  (224, 0x64024000440, 0x200400000101),
  (240, 0x9a1008040686, 0x200600100),
  (766, 0x800098000c0004c2, 0x2200000),
  (813, 0x24200000, 0x10000000400000000002120),
  (815, 0x10004c00000000008380000, 0x1040800f802003909),
  (819, 0x80009800980000000000, 0x1800),
  (837, 0x401040000000000000, 0x8000000000000001801),
  (822, 0x10008400850000000000000, 0x84000000004c00001800),
  (881, 0x10004001040000008280000, 0x8000040800f892c03929),
  (733, 0x6100e000000000000, 0x1008),
  (814, 0x8000000000000000, 0x20000000080220000),
  (364, 0x4401040000028380000, 0x8000040800f892c03929),
  (476, 0x4400000000020280000, 0x1008000040200c800002120),
  (155, 0x1000c401040000008380000, 0x8002040800f812403909),
  (126, 0x2060004, 0x801),
  (156, 0x44000000000000004c20000, 0x82000000000000),
  (203, 0x10041080000000000000000, 0x40000004408000000000000),
  (371, 0x240024200000000024020000, 0x2200000000),
  (413, 0x6820000, 0x8000000000408008200000000),
  (416, 0x100010001080000000006820000, 0x408008a00000000),
  (627, 0x100010000080000000006820000, 0x80000408008a81000000),
  (353, 0x6820000, 0x10000000400008200000000),
  (637, 0x6820000, 0x100000000000400008200000000),
  (348, 0x100010000088050000006820050, 0x408008a81080000),
  (687, 0x108010009080000000006800000, 0xc08008800000000),
  (818, 0x6800000, 0x800000408008800000000),
  (366, 0x18010000000000000, 0x11000000000081000000),
  (885, 0x8014000000040000, 0x11000000000011000000),
  (663, 0x20014000600000000000, 0x10000000000000000000),
  (986, 0x8080818000000000848, 0x0),
  (378, 0x2060000, 0x801),
  (287, 0x400800000000000060180000, 0x2010),
  (215, 0x100010001080000000006820000, 0x408008a00000000),
  (231, 0x500052000000000000, 0x3),
  (185, 0x8000000000000601e0000, 0x10000000000000000004006),
  (279, 0x2460000, 0x10000000042004500000000),
  (433, 0x10000000000000011400000, 0x800000000004800001008),
  (377, 0x52000000060042, 0x4800000000002000),
  (737, 0x1000628062060000, 0xc00000008000000),
  (202, 0x14002c0030020c80, 0x800000000),
  (19, 0x10c0000, 0x401),
  (138, 0x80000000000000089780000, 0x8000007800000000),
  (217, 0x9500840, 0x2000),
  (578, 0x800080088280440, 0x1),
  (664, 0x4201420140000000000000000000, 0x2000000),
  (212, 0x242000000400, 0x110),
  (236, 0x400040000008004000000000004, 0x100010000000000000000002100),
  (241, 0x2002100a000000000000, 0x1008),
  (744, 0x60200000000000000000000, 0x100000000000402000000000000),
  (631, 0x81000000000000008580000, 0x4800000000),
  (288, 0x9000d000594c0084, 0x10000000800004c20002801),
  (314, 0x4000000002c0442, 0x4800000000000000),
  (794, 0x4400000000004c2, 0x800000000000000),
  (800, 0x2100e000000000000, 0x300c),
  (801, 0x100000000000000000049c80000, 0x480000c800000000),
  (776, 0x820082040000000000000000, 0x20000000001420100000),
  (325, 0x100000000000000000059cc0000, 0xc800005000),
  (768, 0xd010f000594c0000, 0x40000c826004000),
  (199, 0x980098041404, 0x100),
  (230, 0x1a20100000400240000000000, 0x1000000000080000000a6002100),
  (310, 0x100000000000000000049c80000, 0xc800004800),
  (410, 0x212000000020000000000000000, 0x20000000000022100000),
  (354, 0x20202000002c808e80008080000, 0x10001000000040000a222204800),
  (803, 0x442, 0xc000000000000000),
  (828, 0x8c00ac0049cc0400, 0xc886000901),
  (164, 0xe8000000480, 0x40001),
  (783, 0x20005400340000000000, 0x50000401),
  (618, 0x200020000000000000000000000, 0x800080020000804000022040000),
  (831, 0x140274008d580106, 0x8800007832060c01),
  (833, 0x9180000, 0x100000010000900000801),
  (35, 0x80000000000000009780000, 0x7800008401),
  (843, 0x9480000, 0x20000000800004800000000),
  (832, 0x8000000000000000d780000, 0x400007800000000),
  (375, 0x200020020001000700000000000, 0x800080000000800000052000000),
  (426, 0x200020000009010f00000000086, 0x800080000000800000072868010),
  (625, 0x200020000000000400040184000, 0x800080000000800009800000000),
  (873, 0x1100100000000000000000000, 0x800080000000000000000003800),
  (337, 0xc000c000000, 0x5),
  (434, 0xc00400000000000000, 0x8008000000000401),
  (844, 0x110000000000000011440000, 0x4400000000),
  (294, 0x9000b82088000000, 0x1000a000),
  (327, 0x420042000000, 0x1020),
  (734, 0x9000b82088001000, 0x8000),
  (821, 0xe8008000480, 0x1),
  (829, 0xbc20ca000000, 0x208000),
  (880, 0x9080000, 0x201),
  (886, 0x810080000000000000, 0x8000000000000000000000000000000000),
  (910, 0xc000c0000000000, 0x10000000004000801),
  (921, 0x1000300000000000, 0x800000000030800000),
  (161, 0x10000000000000000, 0x400000000020600000),
  (81, 0x2000000000042004b580840, 0x1000000080000c800000104),
  (209, 0x1020100001000700000000442, 0x1000100000080000000a0125000),
  (274, 0x20000000000000042840000, 0x200000000008200004004),
  (312, 0x2020200000000000000000000, 0x100010000000400000000000000),
  (324, 0x28000000000000042840000, 0x4004),
  (210, 0x20000840000000000000000, 0x11010000000009400000000),
  (227, 0x200000000840000000000000000, 0x1000001000000000b400000000),
  (32, 0x21000000000000082120000, 0x8002),
  (33, 0x20000000000000082160000, 0x1400008002),
  (239, 0x401404300000040084, 0x8008000030000401),
  (278, 0x1000000000000000000, 0x20010800808000000000000),
  (196, 0x20000000000000086960000, 0x9600008400),
  (291, 0x10081000000000000088120000, 0x10000000000000000000000000000000008002),
  (148, 0x1040000000000000, 0x8040000000030600000),
  (186, 0x4001c0, 0xa0000000),
  (216, 0x8600020000000000000086000000, 0x8400),
  (38, 0x8008c008c000000, 0x0),
  (180, 0xd400840, 0x1),
  (211, 0x20000004a004a, 0x0),
  (213, 0x5000700000002000, 0x800),
  (214, 0x1000300009580000, 0x10004900006801),
  (233, 0x1000000000000000000000000, 0x102010000000000002200000101),
  (235, 0x100000000000000194c0000, 0x4c00001800),
  (237, 0x8200820000000000000000000000, 0x100010000000010000000000000),
  (232, 0x1000000010060000, 0x4800000000000000),
  (238, 0x20082000000000000000000, 0x100010000008000000000000000),
  (290, 0x200020002100000000000000000, 0x100010000000010000000000000),
  (20, 0x40180008, 0x1400),
  (75, 0x520000, 0x2000000000007200000000),
  (221, 0x4000c002c0000000000, 0x28000000),
  (201, 0x200000000000000c2960000, 0x1400000000),
  (295, 0x8c082c0004800008, 0x1000000000000000001000002128008401),
  (296, 0x4000600000000000, 0x8000000000068000000),
  (219, 0x4200038e0202, 0x8a14000104),
  (228, 0x420043ce0200, 0xce00000105),
  (223, 0xc4002020840, 0x900000001),
  (285, 0x100000000000000418c0108, 0x8800000004),
  (299, 0x38003800080, 0x1),
  (303, 0x110011400000000011040000, 0x4400000000),
  (175, 0x4000600000000000, 0x400000000060400000),
  (263, 0x400240000000000, 0x100000000024100000),
  (206, 0x85000000000838e0000, 0x80400d400000000),
  (305, 0x100000000000000010c0000, 0x4000000000004c00000000),
  (220, 0x88008c0000000c00, 0x100000000000),
  (198, 0x90109090088008800001e0808, 0x2000008000000d600000200),
  (273, 0x1000900080080000000c29c0000, 0x4c00009821000000),
  (204, 0x12801c000000000003e0000, 0xd600000000),
  (275, 0x10001c00000000000000000, 0x80000000000c800000000),
  (96, 0xc010e80000000808, 0x100000112818c001),
  (177, 0x1000900000c0000000006820000, 0x10c0e008a00000000),
  (191, 0x18000000000000041840000, 0x4004),
  (31, 0x900090000000, 0x4400),
  (270, 0x16008000400340012d60000, 0x2000000080000b621002601),
  (282, 0x8010c50240004800848, 0x4008000000020480401),
  (292, 0x10011040300000000000, 0x20400000),
  (300, 0x2100010000000000000000, 0x10000000001000000000000000000000002100200000),
  (167, 0x1010180010c42340006840848, 0x2000400c00000b539480601),
  (308, 0x90008008004800086960000, 0x800009621000400),
  (311, 0x442240000000000, 0x10000000020400403),
  (316, 0x90008080000000000000000, 0x20000000004821400000),
  (200, 0x1010149011c027000c6961848, 0x1000000000000002002400800000ff30084601),
  (222, 0x200000000000000000046920000, 0x9200004400),
  (168, 0x4000000000000000, 0x8000000000028004020),
  (176, 0x2120000, 0x20000000000000003200000220),
  (249, 0x20000008000000086960040, 0x400009600008000),
  (10, 0xc0, 0x900000001),
  (11, 0xe0806020800, 0x100000001),
  (16, 0xa200e0000, 0x4000000000),
  (17, 0x10801080000, 0x201),
  (59, 0x40004c0, 0x80080000),
  (76, 0x90800000800, 0x201),
  (79, 0x8010000080100000, 0x108200000000),
  (85, 0x90800000800, 0x401),
  (159, 0x1050000010500040, 0x20),
  (205, 0x90009000000000006060000, 0xc06000000000000),
  (73, 0x4000000000000000, 0x8000000000000006801),
  (83, 0x80090008d7800000000, 0x780000),
  (84, 0x5000000030000000, 0x8000000000000004801),
  (97, 0x15000000070000000, 0x8000000000000000801),
  (272, 0x1050000000000000, 0x8000000000000602801),
  (280, 0x9850082088000000, 0x602801),
  (283, 0x10001000000000000000, 0x8000000000000002801),
  (166, 0x90506928f9000046, 0x400000000202801),
  (281, 0x5000000070000000, 0x8000000000000000801),
  (229, 0xc080c080400, 0x100000001),
  (254, 0x400881001040d80, 0x80020002),
  (289, 0x20082040000, 0x214000000000),
  (301, 0x218000000000000000, 0xa000),
  (306, 0x14402000000000000, 0x8000000000000000a002),
  (309, 0x1000000031041100, 0x10),
  (284, 0x14000e0a290c0fc0, 0x800014004400003),
  (293, 0x10019040000000000000, 0x0),
  (307, 0x88200800, 0x4002),
  (251, 0x8019050895000000000, 0x81400000),
  (258, 0x10041800000000030020000, 0x80000000802000000006800),
  (313, 0x1000900090000000000260a0000, 0xc0a000000002800),
  (88, 0x881808100000, 0x400000),
  (69, 0x21042, 0x40200000),
  (297, 0x90000e4a62000ac0, 0x100006a1401),
  (322, 0x8000000000000000, 0x2000000000022a000),
  (326, 0x29000001a00000000, 0x4000000000000080410),
  (356, 0x9010000080009004, 0x4000400000000204401),
  (361, 0x0, 0x8000000000000000000000000000000020000000000020000),
  (334, 0x80800000808, 0x10000001600),
  (367, 0x1000000000000000, 0x2000000000000002201),
  (323, 0x40004200e2000200, 0x10000000400),
  (350, 0x1001140, 0x2200000),
  (368, 0x4010401000000000, 0x4000000000000004410),
  (369, 0x24020000000000000000, 0x10000000402210000000000),
  (197, 0x3000d28000000004f000000, 0x200000c0a000000004400),
  (320, 0x60224020000000006800000, 0x208000000000),
  (25, 0x9040421800000000, 0x4000000000000004411),
  (13, 0x29040460a6f881204, 0xa018480604401),
  (265, 0xc080c000000, 0x1000010000000000),
  (181, 0x60204000000, 0x1000000),
  (169, 0x200001042, 0x402400000000),
  (15, 0x402900006424f880000, 0xc0a218080404400),
  (179, 0x9050000000000000, 0x20000000080020000),
  (315, 0x90104e1a6c00000a, 0x10402000411),
  (165, 0xc0a0d0801ce, 0x10040000400),
  (255, 0x3041384, 0x80000),
  (357, 0x200001042, 0x22000000000),
  (360, 0x82800000000, 0x1000000000000000),
  (99, 0xd080e02030a, 0x201001400),
  (373, 0x10000001140, 0x22000000000),
  (60, 0x100014028c706000400a, 0x8800000000728c01),
  (37, 0xd0008000d00, 0x0),
  (57, 0x6c0800000c00, 0x1000000000000000),
  (62, 0xd08000000c0, 0x220000003),
  (72, 0x0, 0x8000801),
  (108, 0x88000c008c100000, 0x0),
  (115, 0x5000600000000000, 0x1000000000021000000),
  (154, 0x1c0, 0xa0000000),
  (48, 0xd08000000c2, 0x220000401),
  (89, 0x600800000442, 0x8000000000000000),
  (18, 0x90808000000, 0x4000000),
  (26, 0x8000090098100184, 0x404200000000),
  (82, 0x9010000090100000, 0x8200000000),
  (90, 0x8000000090800000000, 0x10000000000080101),
  (91, 0x190d0000000000000, 0x20600000),
  (29, 0x202060000, 0x204000000000),
  (92, 0xc850600000000840, 0x6),
  (142, 0x4190d0000000000000, 0x0),
  (107, 0x60200000000, 0x10000000004000203),
  (98, 0x261a00000000, 0x10000000024100003),
  (146, 0x8800000000000800, 0x4002),
  (64, 0x40006a0888280a00, 0x10000000006),
  (78, 0x201a00000000, 0x10000000020120009),
  (153, 0x20082040000, 0x404000000000),
  (3, 0x90a0808000a, 0x0),
  (36, 0xd080d4001c8, 0x400080000),
  (80, 0x14c0340000000000, 0x20c01401),
  (93, 0x1d0d0000000000000, 0x60400000),
  (0, 0xc08000000c0, 0x100000001),
  (1, 0x20600000000, 0x8000000),
  (6, 0x60200000000, 0x1000000),
  (7, 0x20000005200000000, 0x20000000000020500000),
  (22, 0x420000145200000000, 0x0),
  (21, 0x260e8f04098c, 0x901204a0201),
  (49, 0x20600000000, 0x10000000000020205),
  (50, 0x19010600800000000, 0x802000020400000),
  (8, 0x60e090009c0, 0x80120400001),
  (43, 0x18000000000000808, 0x2001010000000000200),
  (45, 0x180008616b0000808, 0x10000000140602),
  (54, 0x1a00000000, 0x8000000000009a0000),
  (55, 0x810000869ebf00080c, 0x10090100d60203),
  (63, 0x18410000000000808, 0x2001000000000008601),
  (41, 0x60600000000, 0x10000000000020201),
  (71, 0x18010260a36000000, 0x80800000a2201),
  (30, 0x8810000088000000, 0x10000000),
  (34, 0x19090202c20000000, 0x104c0000),
  (42, 0x2020000165600000000, 0x440000),
  (40, 0xe00000000, 0x100000000000e0000),
  (51, 0x260e00000200, 0x10000000000022009),
  (53, 0x18000360a20000000, 0x2000000000000000000000000000000000000010102420000),
  (24, 0x60e290009c0, 0x90100420001),
  (27, 0x40a20020000, 0x88000000000),
  (39, 0x60e29020080, 0x80000000001),
  (44, 0x10c01000000, 0x4000000),
  (9, 0x10370e2d080bc0, 0x8000400001),
  (2, 0x10c00000100, 0x401),
  (5, 0x100000001c0, 0xa00000000000),
  (12, 0x80154289800dd0, 0x10000200),
  (4, 0x18010070eaf040dc8, 0x800000a0205),
  (14, 0x8000910091000908, 0x200)
]

private def stream2_0 : List Nat := [
  0x30c231cf88774e001a80cc1de3b8fbba5000d45a93ee0fc35872a1041ce9c5bb9f000d41a8b5212c6752a1bb3382383986f0aa218341762d20380a18b4f2618463ac10efb8650ef1987ddcf0006a2d484b080552b58470680f20580f8d94ae5a8b1a664f4d980d0526c20b55588310c6edcd88c79821de6b061e4e4109b6314480dcd8006a25f043b06720f095eb9b000d45a90d31ee2483f2151b8344fd390000d40770cb1da86183000800364003506a50202604a09d025d73af81453206c158290620b2d31262306cba04c81c439417050130003516a4015e9b9b2b703c490338360c86c8710e4b580736f6daaa4ee0341062060d2ab8241a86c8006a2d48b79b11240d06cc190e0b595580e820dbcec8831b2001a83516a41fe0e2d811c1ecba00d72025444b756da25ce11e1606e9431b041b273d8321361239d8520f1b2000b680e6e0dbdbeb9d106e7dcf390000d45a909211c9e40c96d4de18dc816d,
  0xd45a927a12407d3cba9000d444b3a929221cbe3ee10220e0a4054f6d945b949000d444b3a95541bc3d3642ecf360a0d31ca2f450ac043620dd48006a2d484707e42084c57414000d45a90920fc8550b0bd79a000340790265a567bd10de51d6c41281aea40035110007d3306f0f45a4bb3d10d0525b23631b8278568fb6ca8384308310ef34a48006a2d484b0800a4195d4afd00c2396c2aa03e0483ca792a05a9e8c0d4df0484397c7dc204418e542883c7d0120007855e886785048003516a434c6a07e42d034003516a4258ce1bb82c6743407910c1cc379692ec0593ba79118e7cf088774e001a8b5212c201cf3a5064eb1d39630d0aa96a86f0aaf45b22656c3035be88c4eef306e36310e855ba0b61e48350d8f773c001a8b5212c2044188e51ad94438dc30d034003516a40580a09211c1f8a42774f2618460877dc359072101f62dd093ac000d45a90520ca248472d855458c0f87902862d3ca65,
  0x3fc2c486a0a1d64589591447a2a0003516a47fd0109211c1f8568b14248f8003506a2d48768cb1247fd0121b1628900023e47e4588b0005e83ac7410455e3ac0024e4984588c80021a4652023f256434003516a42506c88e0a078ca480003e0786a9507badd9ac0790d06a41cba9046994b502d0285200f0006a4250410932fe354003517b0f7d6a261066dd8a8095002048188393381a1a9a5805a050a3812000d45a909673604849bce4ee0580fa660aa1cc379762d21a0ce2d574ad91b28dc024001a839e752048660ef8067dc4c812000d49d38327a22306a81229257c090006a20540b816291054438d50a4196012d85550343cc121aa001a88962bf05d550550de5d9b23cd1ab050698e517a2851221b106354000790d05d9a9c121a63dde69fa41834a0b8006a2d49f709211c1fa0a0d641c2dc7da1282a001a8b5212c9dde608e02c07c43a666cc1cc3787a7205a5e8868312d9040b631b886c4f3d1,
  0x3c8fb84390e000d45a910a2a4558490d601ceb074ad64d01cc870006a2d4832868124aa4850006a0d45a904a346df04908e0fc0a0090ec008009b315f4a814854095112fe55405010424ce202d4ca088a817f1b2f39f101f0ca7855fb5511632c7ba143128446d8a8000f75ae8081d8001a8b5203cd55aec181242383f3762a02a1ac2a80f21a0d48300383a46b2127d684c5ea791a8389010a8000d45a93cd0fc8586a2024067dc538e90002b85a8b640c358003506a2d48678ed1963b84b0063ee238ff8b01622b44da264563e90088703808d3196a05a0c86b0154b687ca40814403ac7637e21c4b52301c000d45a907d1182583885e0c6534bf27976e5dce588e064205cb01c810aad100eb2284388aa46258d5d560e92384291a01c00092925917228000e41c91d83b00012824e91d2090e1d6001a83516a425041093050f384717d10e524329a806071416be84488f86a0f740edc5ad8f41f2dd0540aa,
  0xf21e95511c000d45a90962e84701899c33a6ec3441910c558f200e10ea05e640c1184700035112c470342a95550648e0006a0d45a909629c4d8a815611c090071165ac9e53bc1902a230cea66540521cfb7210edce091861a8470003516a41c83889255267018916000d41a8bdf7b0f796a261346f744a801050dd8a915021c3b4778ca3dc438003516a425887082126355e717d03e05843a662ac7643d06f0e61a0ac176338d95b20dc21c001a8b5212c2008a08e022ea4872124262dc5e8bb4222048b068214d6154a090de438003516a45584901402cd84bf88c3b1054439160004388b17601e438000310726703425734e0501e947022001a83516a42584002501e0458db3a7522380d14705a3c87d9170d0aa4ce06f6767d05a8ae16c7bda0b4067a75c4088331283c4600f00069e073694187e869117000aa8cea660d00c46b1567583a48b0000f21e9ac114000d444b10e062670ce9bb0d01cc430d6,
  0x6a2d49bb15029c2488b15f638470009270f4044bb12c752069b083d01e1a0ab11701c4b56b06f01e001a8b522561f83792d1f63c8079f44ec2b85b0b5118839068871ee2e51180f000d45a909211c1f90921317a2ec5ba0925a001a8b5210424c6abce2fa038439564fa1a16ab65720370689f72580013301f1aa49d551a80d049c003516a44704908e4ec24c461c63849e01e83924f0643d12b5ac5d8343eb22e4700019d5541e4341766e5039b9b7417a39d06127000d45a9096100470471272510643d12b2ec1a1f783d22e69d0921381c0e45ead63f43448e0006a2d48ce092062aa4958004ccaa8068792ec4a0003516a42504109324f064ec887110634938006a0d444b080666e813319d01a0c58e9764ee1e4eb88663efb1913231547f5ba127000d41a8b5212c2008e08e10424c6a97d01c21cab1d63b29f4344195006713303163a7158fb226462a9e52121e4470000e63fc7f4550bc3ee2a80011c,
  0xf6b61551df34447000a5e238001a8b5226e4d84701f0785bd5206a344001a8043002008e413f1dc324659ee238001a83516a4090cc09211c0c8189a40f21e88e1df1fe0b9bf94737e7144388c10a028391dc3441a94701a02a9d4c38811fe0016925e028028c397c102028003516a4b615509211c3fdbf94737e7195208710c1a9471da0342053a8ff000d41a8b52392004a90920fc07d8e2775acc74460850e4c7ce032210e3fc770ed7507b84d0ff000c8df74141fe374fd0ff000d45a904327e2483f1773901c94e1dc5ac21dd83eb7562d85708c10a83ce48006a0d45a915e2de2383f31c0d4c755231f290c88e40006a03b8658ed3dc5dc00323258f34fe1480003fc7e9f8258001a8b52128208499d74ec218e00871106348e0006a0d45a9028066dd84900f4a2640008310646e1bd8b50e41c55480f000d45a91288322483d2ab4ca20e030b5000d401200f22c3b47795f3dc3280780001106008800,
  0xe40356b3b01ea3e03515803251c7ebeb1dc7b8fb898130001a8b5270e2387eaa41ea001a8b527a6940c9c1959c238390872de3796c00d2825d00706a72ea901b0de000d45a90de124239691b20f61a8ef91c1fe02ca0bf401ce5c1b38c38a231b788178e3f87a9fd1bc001a8b527162380728c2820348e0006a2d496a8920326e1c59a210203842c064f63fc003516a40d5caace1342484707e10ec89f731f3bc77c350681ac59cca212016dc81b0de4de37800350057058078006a0d45a914e11c1f8078ff31e0c41937b3261c8afb1c238c740502a4a297c0096f8322699131f3bc77c350684ca681d5036014001a8b523482484707e0f41ecefb1f644269bf94638a6fc46087014028003502023b9cc09b1347dc4d000646e61b9b742022f4fd101000d40770c91967b8e40006a2d493b3ab12420c439c0344001a83516a44704902a4a254000c195b04a0068382869940707b4ee9ecef885238000d207a,
  0x13e001a8b521a2349020920fc8547c0de0007bc4f89e4067f07c09f000035f794506e340003516a42a84908e0f50656b16701cdc06803d064fbce29c637454c460860d0df4f212b10221dd0c057dc2de0a0aa000d45a931b124aac680710d0f68d3c0e41a7ec690d0000d45a90923b8aa441c114ec230680006a0d45a919d5b02498e8321541c43c8687b459cd383401adc8a9bf471e0553c8aa000d45a900501201e0e1df1241f81a31f7b4c88393235acfd1d83eb3de3e04f1f7154001a83516a46404931d0620c9bd8de0662603d4195aca595580e106dbd3b08c130001a8b525b02484c16701a4dd6600e2a61a0efaaa0686c8392ab1062144218e130001a8b520f62483f1df554c7c1a3221303d5918d026e2a9ce2153fa7bc7c0a13ee2600000d1fe3f9ce1471a0340003516a42493ba7b10a3fc003516a4fac550920fc3f50a8fe000d40770ef1e07dc7a8007d6c8c681ef1a0001a83516a4f68a7892,
  0x34663c1503126c64c0086e2e2280003506a2d4a04bae7bc248a70a013e0a019b763204d8190310026e1bda6116a4508526534efbc1b09f000d401210e140001a83516a4958d187e0480a8c82512a07201883200264dbd9710de2613280d016b60b09476380d98e99f0d0194ef90163ec884f8006a0d45a90790d40981202a0224d8d087e3be0041b19f0ca5798e31d63ec88a4101250260003506a2d48273ae8122480514e00a01dc695b6382601240b7b83b04f8821262813b1671541c43425e1e7064ec887110634050006a2d48ce9a81240c5b92777383cc0035112c770eb872832219ed19d0680c5312776cae70689ef3f63cc550006a0d45a907a0f675c4907e33a7718e8310e4c7d3bbda644e71919ef3f63cc500001540c4ce87a83259c4f8710d0f681c9a707afbca995401c27c003516a46704908e3b827d432912a821c0cbef1a062e0a88c13e001a8b520f8379b809f11c7bd09beb1409e108881,
  0x3e67240014e4c2b5000954238520ce0680d86886ac0002c1b8b49480006ec431934b05a41c86e16a688003516a40500b09211c51cc582d118a7cf083910eea60a993000d40660ef8067dc4c954000d444b03206304caa06e2b01a0aa8161aa9e4a4148000504a32d55ae355b281f1b89a1b20732b0001a8b5212caad54ad61061a00b1d94fc21c4617d2a8001a8b5212c1b8471460d05a40a8166c262c4641510e760f0883290001a8b5212c200a0aaa11c1cc96b6415a361e68b641e85c460dc3165180008310c75ca08002281e86aa6803e470000a00040249b0a0000d401402a346404003506a2d49ef14e5a82484707e1400a1bb03326c004b89664c21b834b2415478d929917b221d938790d0ca47c0b50749600713d20224c4418d140001a83fd1fc3bcfba021324040032a7d6fb9018b61fc001a8b5212423949a8b0163e0003516a4248472ab5460f45a8006a225819031370aa4418795562a800350,
  0xcafc209832062760aabe46908f9a48f6696815a634d1400000f8162a24f4aa8680caa01b20dc6c6279e50bf000d45a91143925504908e17e7ccd686e0d278c43a737dc9c4710d311880a0a0a117a7c8508006a0d45a92fd6844f4cc19c3762484707e03e3a5a18680d87f0f1b4468ad191f0bf400811018b117e0006c0db40636c003516a47f8472c13f0298530001b6361061fe000d41a8b520dc1d0120d52ae6704908e2aa6b4303470286600798b4a45204608507aa7d6b839046ea4fe0006a2d4819031752248470235aeda1541c63de9a9548160d01b0a1b6c3c43e4790873e2fb8699f3000d45a906e0e62483f12d1f6769e6a1642a8245d9ef000d44710d3584afc439da000d41a8b52050bf40295e2a094c4908e826724d694d0dc1a4119e34c621c16a715a0a8c463e0072724003506a2d48190315fad093189211c1f885343046fe13ca7a7d63a4570b6400d187b0d468b051a208c3c6714370f2,
  0x6a4095f707e1b6388363580a44b4570da6c23ed6120e7982307e0006a0d45a902404a2fc470520a26ad6c1de35a0f40f8ff1b60009695c1b42fc003516a40c41c8920fc6703406c352148ae12d1b02990b21516e2ed048a90002d9062031ee298003516a4280d689211c1a4f18874e2230530395aca8c16be7140001f04022b8298003516a44ac4908e0d01b0f18877dc281d4ad61c408c0b23e2c834c500006a2d481883927a6a5fcbee1242383f01f0a4a2c0a2cf118f30e303d4b227d090db3fc2a4500002002984f8006a0d45a900a1242383f09f1400941382c7f863def3dd2a04d9bb044002644dc37b2e25983c8680d86ec37324546b58f1b2510ec9dd5b29118215c10b54e62fd2993d06cf8145383746fac7f0fc014001a800e808a20408a1192328779ee17e001b2c057dc2de0a0a1000d41a8b522022483f0a0048df0d19507badd8a400400454450882126f386a97d10e764371ad17e57a0ca53,
  0x1ca3f0003516a41b9fe8920fc79193b2965480cfba0214e374003506a2d484000126c090170a8346dd8aa11c1b60c818ba91ba1b034aaa2561cc96b6415af346c09e16cd847d8fc10e2ac4641441e2f441bca6faeb06d8006a2d484b27711c370c488143687d0f0ab156001a8b52100f310708c1f8001a8b521ba238370fc10e774430fe5ae1a03281a25ad90b2bcd1a62d9600dd0005a4c98fe000d45a9080798fb8460fc25a3685725a41c3ec7e0006a2d482908e6c0a920a8fc000d45a9096556b584708302c78c4397c2fa2306e8003381a0361a21b6001a83516a40100100911c5409b02405c2a0d18342282812995e2b6149542d86b01a0361a93bca901808605afa16bb5b1ce35101a014002b4500006a2d48aa09211c280371ad152ea4118fc10e36c362aa3381481912d6c8b5de68d81086080f8dd4ef050460a0000d45a90db1242383f3cd7dc8590a9dd1082dc5da874123a4292d81b6001a8351,
  0x1fafad4928c016054a1898000260431df0aa148379a52e80fdf783f00064c3706f2902e04c098000d45a91931241e83c8505acb61e8193000d45a90b51241a55583207e675f78522e864c0035112c6e0408830f864c438423803c0003501e032d011f71322640035112c4505c0b534a2a96b2a90d80f4342547de038b5193000d45a90960621041d19f11c520341007aa64c3d0505b068406bd27a00fca1a8b02a400003516a464c47086374b354c3840a45d0fd20c1a464c003fd3261a4d08f807eb5c6800d01c4f4c98004a8674291743f483069193000f648a2aa5aaff4291742bceb4801fa418348800006a0d45928967badd88a0fc37020c5c2a91542d55586c07a675f78522e83f00006e0de5218b3c30640356b8b8000d45a907c756fb84908c8290145b8b842e1f0003506a2258189487b2ff4f20871f83bd019f740429c7e0000dc1bcce9480003758b0027dc675ef06f0a45d9e33fd01a4013d20c,
  0x47c3d902a0a1f22c5090d3000d45a901f02c5509e89211c5101883238a1f1f40a40d0429b215c6c63605c00047c3d902a0a1f2d8c520000a01b16bad50461f0003506a2d481f89211c1f812827058ff1ef1362a0004220432e2598dc0a4136f64408353302643e08752ea70e03930de1b9b9a1682884d2a1fd1182d93ba171a20fc003516a5018470a40f4140f40a4000d41a8b525fa014ba2d41242382910a04e0b0f41e50d2230b52544ee038520006a0d45a91483762496b2a90f21a050086706204f208731a1f04638219626478a537c27fc070ca1362b567b943ec3e8290693f626c003516a5018471740a47a0ce869140001a8101140f796a14e2a036cb32612e2c901209926c3f0800f007067c3403f084290431df0aa1bcd283f000d45a9096100004e008e10efb84c06f0ca2e0af0503423f49621214629068a0e4ee230520005ae03405a9228e39469bc04062e0003516a46944908e0f41416b1a1,
  0xfcaac7888c3c283907a1016c2f8720bd1f8afc7b8db23c8cd1d9025e8e28620c34622f400108208bd1c50fc000d45a908f0a06244907e11662cf0a0e41e841f10dc17c2d95fa1e1ee3c46d91e4668ec8d8f1000420822f47123c4000db1d08b917a3018636c0023a46e4206d8006a034c12827812ff0c786c7bcdd8c88d3000d41a8b5211e4056a29b124009d7004012dd9ee9510d8fe03493638c4501182405a6b4ce2d706225d3bb621e43ecfa1da1a6001a83520141281f8821263c069825058ff1bdbde088540050006a0d45a909420223869bde29cb50a80db0025c5308246f60c4209483c6140f20867b26cdbb0d3000d444388831a3c0003506a2d484a1361aaf38be88e0480b8439a3150984a4b7603e058aa11c0dc9a0a29690a40e4341c55aa6701eb645ae371b28db000d41a8b52128010048022a09b0be97f11c1f9e702405c21cd18a8292dd8371ad1705bdaac194a6194d4831064715f4224,
  0xd4012025150439d70a8000d4052ad42e209400b8514a001a83516a423c4a0027f801004b764d85f5e717f3885401202d35a2953e9d975c1b1fc19c15a578329553c00544598914a0000b1550cad91b189e1f6768fa0ad000d45a908f120524280a8008b5c3f06c046f89fd2bf8060580f8f61ee588a220a148371b189e16885c6c0ad43c2d85f0a5312308901214648d8741042064091c8c41a6304528006a2308819232128c46100046a308621082168e06100018647c610d3204bd1622c358a32061000590b248c0d300030d17902186001a89102188f12011325cab4620006a2b1d6412a186001a83516a423c698920a030c12827058ff1ef15026c11000c062e25d0348a04a80d4cc29c37e0d832a992d423007277140001a83516a423c80ad453624801004012f749b1506ec719540241500b42906c0d2578ce1ae74a0c5b212d1b02785a0fb15a2f44b98931622c0f9c2304e20618006a2d496b892,
  0xdc9755f8f61ee7ac0d8006a2d49ed89211c1302684b02203c050951122802504e75d0253b14e1262304b8a80366f9dd19807a0c4e000a000d41a888f0660a0e127838d0441b03d3380c40d8ad32c2f83915e01c29db68053904d80d8006a2d489b89280c9ec5f0006a2d48073eb0fcdb47ca1041e350512233dc29c5380074a2f8568006a2d48274131242383f0be15a06d6b27b0e42d1ed0f91f43d1091fb3f42f00d8006a0d45a93f2036fac4707e1f22d10820f5ae3985b06a3ea7c0ee872646de99131c63ec740d8006a2d480f8071242383f2d64f6540390781683e47d0f44247ecfd0bc17c001a8b520fc841078e71680005a0ad15a001a8b527d6fc83f0f91f683cfa0b6168001a8b5214a248392d615a0003c8683c22a0003516a46703f41325a3ec790f93e883c5b0a5000d41a8b527f2280490821262956729b00a0941615036e110500006a0d484a0287ba294348a84d86dc013de5a8540220a5,
  0x1e130460973c07543186509a094163fc7bc4d800c062e8130003516a4a6d6a33211cf74021c238caa0af0360de550d692d56c3ec5b1ec09a001a83516a423d8684c1240b1fe3de31454185844618714260006a0d45a908f4ec71080b3253624801004012d3deeb7626cd395402431262c2908b2be578e10690d807caa1ad25a670c13641f23edc420f3d82d8260006a0d45a908f12820849b3209606c279ce3ba788390740ce150e688b3c2210e504c00c021e0ace50a0a1a734f38a711ff0277d406c0004c31c130003506a42519901101e06c2a0510986393b09104a09c161d56f61e02219b0360002a002008024afc000f0130003506a2d48478941047880dace5360141282c2a06dc2201b000d41a90941040a00dbde4ec5401284436e06c003506a2d4847894104140013fc0080259917f388d3c9b3ce6fed381202d036624e588b036001891d6628c54258000c6524280343381956b95e2be08df13a5,
  0x664238f104f0a0044078a75a6009fe004012131e74004d871080a9b2a01483282e05add8d4ad70f80e5f196157e0787795b604bf980aff600130003506a424d3b3de04a0b0a837b08829c003516a4009fe00909ca6c473ce4d8711bb02d0f81300035112a2240d84d182130088540a229c0d8006a2d4827853664238e78c1000d41a8b5201e2482508c12e7903c04e14e0941382c17c01403ace2def74a40a70005d89b40617c001a835111e5385683c07ad3d6bb4e80c61402a6414e2a0538006a2d48471be38cf74568006a0d444783c07adfda79362bea75a702405cce9bb375318708ce0396762b59e41914032c772bb14e001992b756c39c50000008024af84e000d41a8b5209424847027058ff0c534e69e7142219b332540348072de128003506a2d48252761242383f002008024e215f2bcd3c3c34e3aa62c0f98262a210beb13622128003f909e1300884c000c402584d000d41a8b5209e14199092,
  0x6a4cc95a08e1acac46a0006a0d484a0020080246aa6c2c22881419f3420b5bf9c0072320003506a2d48a809211c0b8d59a805ad3c1b8397d0d39ada851cc35113a1b1442880035002203d6986e04a0b1fe37b7bc110a806e000d45a90941004046414e7bc5403701226cdec008317fc5c4cec07290148bb1d33aafbc343d97661b800350048048d1812000d41a8b521283604008e3ba7384306e2e2005c28d50480b80f8163469a0b49540aa1a15a2b65622d8370006a01403486c2e2541991d1002e14170911aa0900f9a34d0dd8aa052338ad15b36416cd8c6c0006a0d45a90941000080200926c540473ce1aa5241202e346dd8618520ca6a41c9c505ad3df434e1901403e2d76cc9501181e5aa56c0e2fe47cbfd813006023200035b2ba569120d447c3200004e2bc1b85c1ad186000260f0110018018087820446186b09ee3a04ad4098001a83516a45684908e69cd3ce1aa238a110618006a0d45a904b,
  0x6a0d45a909410424c2633211c1b8438881e001801808022f043587439c568e68730ced39a79c338a0e422844352130003506a2d483130d09e2484731271d0258a1634acc540b98159ac2d861c338a0d018a730e8001a8b520e81ad9909211c738358006a0d45a904b1282383705309e78cee8740ce21864006010b3942bc1050d39a79c57fc6acce8270dc001a83516a42506408e04a09c1619d1d00a54d2ce69e015a70cb31632000352128f74781b54d8ff8008e8000d41a8b52128320470260520accb99f7a6391a783969c62c6583c2940580f96b190001a8b52124700da82d1c8001a8b5233a95049048008700b73fe03e32c00350190539f80d81960152b1657bad38d5b4f190001a83516a41001403c124238df8d8000d41a8b522a0cc84908e0729dce29b769e0941682e69c9a0e019d50ab8d722e65d0360658ed57c86c7c8e63fedc5df8cb000d45a92e9664248472b11e43e50d9ea1cc36000351,
  0x62226d89bdd62aa5c1f800202cc85c81e3a81a01f8020124d8a801c038001a8b524c25384908e7e00e81b1c507e001a83516a40fd7b82405cbd8090923466a0cebc3550bd40204e6ec0c0ada77038fac748d6038001a80070025409b02405c048d1bc303c078003516a41499904e124239ef14e0245d89b0010169860ca6e06c74c1e86834e2e4003506a2d4835b321242380880f17273ce74190e61bc038012e01d03d10126c5401202e3466b4aa3760dc4b4460c810e728e88680dc001a8b52664238ee9e210cad8540b6568320003516a41b99912d11c21de62b23883ec370006a2d499906e09a248470683ba788e68861023f8bf8041701b8003506a2d483486c664750491d13a621e0c87309a004038500e81b88088c26c540121a32a84b55a0b614c2b95b1ed13c3dc5ca1a57e20c5c8006a0094161360e8001a83322024d8a80243466b4aa37625aad0ce2d516c2986d0313da278558f7172afc37000,
  0x4f8b34643348146559a94c826cd819b38672ae0518760ce730d496365acb1958c8000d45a93321242395a9db39c28c4606256028c003500cc26c3a96303ccad96b2c32869cd402f190001a835229c99c3309b0ea079f808c694d24beb482d858c068052d4070003506a2d499901101e2480e08c024094163fc812f78a83a20e810c2201e136004dc05217d064419d5024001a83516a44041fb3203c2480931075c13589087628c54eb8683941bc5ca61048a554b03a024001a8b520029f8490165022e4002644ce0241f8006a2d480933203c248474190a4738e984e0c659930899560ad4578a31627e809000664750e606803c0000380103c4d82901209c048003506a2d49698921360701282c7f9025ef03f2a021c218447566e00e0006a0d45a91010382498831209aeb98a08762a5f4eb8010d0984121b73206501801c0001e43d3323a826c003506a2d4812827058ff0493de2a01d0220430026dcb3171,
  0x1d06746d00029c9d8748866f63686d0000820c4ce8e9000d41a8b5204a1380509211c1f93b1c539a205a78e469cf74ae19d5b8b746d0006a0d484a01101e3c06902504e0b0db99b088348003516a4250a708e0ee349360e86f6004189742bc66c0680b07262ca280e1a4001a8352128091ed3325b40b96c97f79d0006419d1960c8af1a45b8c716eb1d5bec79708cc178348003501da3bc77218198001712bb1ee7e8fdb741782f00001f03a998658006a0d45a94190de0580e81f28a57cbb09211c0e4e28e41903bc650cc3ee3200033256c3484f0f71ec7ac640006a2d48fb8921b8d8c4f21b13c0006c077000d45a90770f0cc8491d3098001a83516a4cc82606e02430426b1075d02443b125a8c518a9d71900981482b790a5166bd3196ebdd01592e65303231733ec601db19376c6820bf37daae0460ca39828c3b012000d41a90750cc0954c332398b50463cc002fa4658006a0071990060060212b38d,
  0xd41a8b5212c200640dc11c368db9c55be09016ae05c2f68d20bc05c330ce8c80003a4a594e088370003506a2d484927736e091ed02e33a32d6e95e5b8368003506a2d484b080190238431dd1b49b0db8017fd064ba1d301a02c31a707666ec1383129c320003506a22581202529cb69ed2d905c5fc6d031376a5c1a0da000d41a8b5212c200471c505ad3cd234e0686ec660bc1b4b855aadf1b8b74af2dc1b40006e0072be344fd2bb1ee370003506a225837c1906609569a7709c4b40b01f1e43eca28ab1f2299059e90d0368003516a4248f241900201dc297f0e8540a702e1903200035210424c6904d62422078314006c54eba830e2348003506a2d484a0515b61502733211c3482785339c734338883bab816f8da00c02142ace782d381434f38aff8ce9a8060348003506a42506d0280540b06c3d329857c0097f01c07cb58da000d41a90941b40981499d32e66c22bb305c6e06d0006a036812827,
  0x6a0d45a907f0480944908e7b4199ec1dd05c3ea0c9d30c63f54b9bb068198003506a2d498e832062cc8d28926403315ab22560c8c578b13f43f40035000e335990fa5b80c96e9a45be3305e2e11f40014b9bb6ec3e80035063a0c999320348c88663235763d87b9eb1e8000af95e00e334003506a2d483fafc10a2497d9d53961be0c97000e1a0afaf85f2670cc3760cc001a83516a41284908e10eeacbe8cd0520ae0b0c1812f4cafba01361d43317601a02cb598b01c128003516a4b4d3889211c26c688750cc3058931462a3342003c38a334003516a4b4e048dc124238a71b738a0b5d99a73640b94c1286e43cc668cd000d45a90720e2cc8491d31e2001a83516a4cc8273ab2fa6384908e5b20058b9742de5780680b3169b80703c07a6c8641b705cb698c2d85b6c6437b1a556fcc432ba570344688000820e422145190001a804d182b6c2a05101e138250811900b06c14e094001a8880106204e9081,
  0x6a41fc3309211c21c5e08517c204c3b0301c4107d4192e874ce72d680c18dff1340626e8ddbb30cc001a83516a409012b32124f68171c26080e582ad63941bc820006a2d485f0fa6642484741920674ce71b433618c1a3bc070eccd01ba0842f8003506a2d481389229c0c8189b234a6e01a103000d41a8b52048095ed332124239ec02e17d064e99ce19418cdd1bb7662f8003506a2d498e831064cc8493205ac6919100e2f8b659a2da66ab6d9b413670c8d9cab81940000097c2fc050a383d82a6901a3a53762f8003516a4cc8e58923ab06437b563a21a05e0006a2d4826866124c4440b1362a2f07d0be832015b7a8601c19800350048095ec33219a2b5ed2dc07a0b8d2411376b756fae11783bc652bb17800174b23576408003516a4cc8e61d411c18ce7900000d41a8b520fe1987d092832754428fe04e3f4a70660006d0d999b0683f8003516a40c41909236a6e0d90341fa000008070104d87d000,
  0x69e69da730430ac1d8487b19e3bc6722545a3ec5e000614cc95807b000d45a91b11240d41a2a727c110189c70d2001a83516a4250250f06642382c05939c766001d50a4b6d6c8010042456d17431c02c4a8863a618c348260526cc250006a2d493888e1b03f5371b47661a4003516a42500db3211c1280416f832148e71d90d8224e9866000d484a0f0094148399d90940003816f2e00042b3ce3c2128003516a416034b32124238e701b000d41a8b520360499908e0983c46904e09401801808022f04af8c109ac4204b1271ac518a9d777ab343d8220cc2318407a3bc18983964606c10ca1a834e0bc090006a2d483a87612476c3d0006a2d48800920ea1da051b132a531e983481e0c56b4100cc001a83516a4cc825092118400380661821d83ac0a812134eabaf74053042bd30500a4199b132a0d2079bb062b5a0804a00033407b1c0cc198000700f45c0380006a01981402a058661ec1a406419800351,
  0x21818c7437b36c100189a83686cc1c83a6ec979ef1080cc001a80260526cc860006a206d9906601001801bc12de42c448873a27283210b000d41a8b52210f7c470022f45e00b9727f4a14f134e10cd3c542a1216000330f0664420848560b472ce50910cc000b9ad37f9004848006a2d482885b124764840006a2d48051702de1f82b05a00272de7066000d45a90940cc12804006006f060c8d20a4765bc08910e168789677be0840117e094001a83516a42519916f6f42382c059044084e71d5122348448882fc74d6900201618c8402c71a348003506a4250822550486dcdb0460740c4d393907a420003506a2d484a0820fa0d41a17e11c9cc9f2f50640c4d39b838abd97bc0e79eacc7d8ce452410003506a2d496708e0502f0bf002016614c00861a4001a83516a425447869124158f1a8461ac0c5e0be30ac2d861c5388ff82213e3641245e0006a000804bf72600905f0006a0d444782766471ce2032,
  0x6a4ba5992b01242387cab544a38c840006a0d45a9066124238408ad4ecd3c0234e3166080f866000d41a8b522ea0284907e61c5fce630f03e0583081259ebe8332f8008be48418812a198003505a65d41482b7b842c0026c0e85386c15005c0e0dd90800006c69332210c40288522127302b0d2000421991090ac730ec052210001a83516a4cc8b816f1242382d05600201cf09ca108348bf98b102d380a1e069eb3c2dad60740e4181b03586e8210d2000d41a8b5202c07c472cf1a4010c106669c09814b4f372348003513105a44a84c1a4001a83516a42484718269cd3ce28392965406c066000d45a90821261288586601001801bc11a4438448871e25980117e6d605c250006a4250843df004ff0bd27d02e4382c0593c8eecf02a60ac438003506a2d4828972664238b30647f8728489cb1501b4d528569ed38870006a0d45a90941e01999908e0b0164e71d98007916dad900200848ada31c254431d3
]

private def stream2_1 : List Nat := [
  0x10c210e727131ccc46c0097f80099825f15a4d99782e07a091971c234862c882b056a3e471a13454894560ac000d41a8b5219e3bc472254463e4880006a0d45a910e664c384908e220c3c4a883230048ec2f501a02d7d2f73166097b2f801c6dd7cacf7fc6edc910e000d41a8b5212c9b04702404a979ec02e1b044cdd1c5062460003506a2d49d982d376d3c471a434eb75a70cc824b70c018281a5e4898006a0d45a927680c238128270e86289a0055dcb3977833374440003506a2d4806023008ff04908e76e2b5a7b4e3166017190e532709ee90e000d401b03727853599032348b91732e82103bc67a23784438003506a2d48008072ec238330260520ad4c9a407612087086108638118047f84c4df02d0cc001a83516a46ec47095372d3c16b4e7e26281190e000d41a8b520e8cc84908e0cc218420ad4ec78138b4f0b63601eb4e1f469cc582402c691422e35c8b99741081de33d11a251f219800351,
  0x5ce21c691005cc7280d86f0b2754688f10a4c405c97d004638b30865c6b908d826057004d202508ef64330006a2d493889211c460e28410626e88d80007a690d0036230001a83516a4344470260520adee1a42ec11c241bb10c639fe02338c9cc1e8d1000d41a8b524e2238689185f4639d5886798004ba00d016609372f80780f57cbb33646ecda02e1a2001a83516a4025fe0022ecf304908e046711a783c6fe0f5a73b326c0b8d398b0489e9f290e3483bc8c0f94548b04e0e74064600022840039c8c000664fad580f921c001a8b520aecc84908e39c74c318d2000d45a90d20cccc8490643981cc291d9620198003506a2d482b8560c82b1990925a674cf20260520ac4abdc3484384218e7f800a009590a2190003506a2d48471b905ad3cd9b4e62062828bfc536438000590b8424560006a0d45a9332216248470560b4730e58668325d0e72f01580a415a995389781c866000d41a8b5221ccc84908e,
  0x6a4f744908e3840c16b10e1dc3bc89a22442358870001ce39902113000d41a8b52176238130290566e54c9a406e120dd8bb000d405db32106c84ec3200a44788f92022648413b1d236c705d8006a2d48471b9374f74908006a0538a582504e10dec92000008c0200276e47c001180660f0899130005d0bb00723c0004181a3065e40691b00006811947034001a83516a4d3dd988e69c6ed6eadc3046000297601a4d812113226001a8b523c02484705b176a714cace0600e4029b96fe2ec003506a2d48143dd176238139ba376ecc5d8006a0d45a90ad385045a789211c6eda72dd060b716b182300438028bb176001a837f068f74779c2376af5e10bb000d41a881b098cc8e50873c020cec05215c5bc0080716f0048602516e001a80742025409b02e04868c1a0cc3762dc003516a4cc896ab01242b90aa161762dcf58ae000d45a907f0ae3484908e39c2244b9d50a0765880d1000d41a8b520cccc849089,
  0x6a419868b32124730378590e0154e507362076443855000d41a8b520fe72c4b88516e2ed738875cc7283790e04c0a4159a408e120dd86f000d45a910e11c20c971372541088c1ba21c001a81207f80088f93423c090789a326e001a83516a4200143dd61cb904730f5c60489bb3f23c4b99f1ba67609d9d11b25c001a83516a44856eb4f11cb71a712e3044b8000f10a42e4b396623e4dc003506a2d484b11e11c0348fbb72f848081b9f0623b8778ed5ac44d0ca211ac4b8003506a2d488709223c3c42931017259d71ae425c4a1ff1a552c0bc870006a2d488c0922964b9ff02e52c4b80035025c09c219bb25c000e11a306c4b80010e250f742114b05c4d00140621c0002104134a10800031064694950006a0d45a908e38c6e813928000d41a7b4e21c4848c12304aff09a40621c001391c10460dd39923000d40143dd376ecc908006a0d45a90275ba2396e18221c460a714b38208c1c27321c001a8351,
  0x2d25100803927a714193e814900c348006a0d45a909511e22c46a74312d39a79c5388110320006a0d45a908d11415c2b0d26647383309511222d868500aa7900400678200cb3ace54e088108280c8ff9fd0513621a422091108718c030c616154003fb7fe1900028f0a21908481b0aa001a884a0aa00d9900800cf043785a0b2170b79667f80085e1cc39414843b104fa128003511a434553095178000b3b32044084378d139625c429830de001a8b526641bc4908e39872e0c9ce7f44dc5e052620760448871e25f9ef8020de001a83516a49556709211c0901508910e4b8c19c510c0e8231c4324d4d3d04926e001d99184e64b8003506a2d481408e17860c4208621c0d1d99b23881245e0004e69e81990e000d41a8b5212a224478bc12478c4230d300c2d8612838aff85e0008322ec003506a2d482b8561a42484706612a225539e759cff9fd0285b0148d8844072708378006a2d49881db12419800351,
  0x6a2d482d858664238378730d273cea06c1402c41282c7f83e8b8869000d45a91a333e24847036074714588006a0d45a90287ba6a16c09211cbad75169012ff0013762a05a95403923ef30e2be314021c779ff4043e458a26140001a83516a4250410691e0238b88097f800880bce4d85401202e3466b4d48340727141eb4f5aefa1a70231785c94286c78639c778ed3fe8090d8b10d2001a8b52664ad91f09211c39c7b2074143e458a121ce001a8324448cc992a3e654ca1948bc000d45a92bf11c3d902a0a1f22c1150b0000d40008074d81d01210135a68c761500d20d0348006a0d45a916f124238008070e8405c29500480b8d69a30681a4378bc38a710188863741bc003506a2d49a789211cd38c581603e5a53d2d802008cc111e2c8218f78cf8062f0003516a41bc4908e38a71137039102050a217f03e1bc003506a2d481ead769e2484734e3160580f9694f408c378006a2d484a0d579c2380b01f,
  0x63ac70100006a0d45a908d114ecc85b4f69c62c1018a29c21841b20376c745531c30403473bcc19821c100006a0d45a908a04008c0600423ecb53d13603e39c1202d7e42f8b78cf1de3b8a69a7226cb11632b1ac3ec7c9564444184222d43a270a28c024843c92a4d18a31888acb5943a8912ae040001a90c018c911229292349346000020e90965ac618e454828c049e3000011224c9248380020e4748323720c001a914524843d2414500090d2092628a001a83516a43d84908e38a710430836406e98e831060c71389a923621c8f1d90a43d8003506a2d49d9b4f124239a718b1ec628a708607ac80dd9a763a0d98e26130407c7b0006a0d45a90200042389b02d34e9948f8234f439c678ef3fe44c7ca2c1ec001a8b527d6cc8490d656a858730e7000d40678ef57e280001692e2058398006a0d45a90941043c048bce3b223938af50020097b87731cbd8431b70626d0d9bb36ec9b80280b2ce1bc00350,
  0x348738ea847090c35780c018a0944e095112628c730b108c30dc820000168560c6000d484688a3461bd9905c348754238481386ec1688638c3140035211a228023fc00468d9906f0983c42e11e34875411847090edc989c605a300003506a22544488f1166f8c4aef5dc1bc003506a2d482d8580520ac4908e346ff0b88732d262c0a06c000d41a8b52128208348f0664238ec9ce0a05256d9d55b200848ada31c43043069000d45a909412616c2c40111cff0399692e262c0a069000d41a908d11419169b320b41a4ea9ce3a61b0378201801c48f0c504a09c163fc1f4318e2bfe088270d9049040001a83516a4461a788e240d38c50c6000314a72762541088c3cb7de314003506a2d480611f11c7108c1340480b4d20c5000d41a8b521622481282c7f8f78a80445386dc43bab180001a80287ba080128277f82701a0496ec6c9ef0f1040001ec9bb31c2104e0006a0d48450f61e2478101c410cc808d9ba,
  0x6a2d49c008e10c630598006a2d48488520d2239f79c476e2bc003506a2d49a7808766239a7069700dd49f0864e63c41918536422082052000d41a8b52114d288f80c7f8025781c45debb9c008438e0f06291807aeccd38336922cd3334821c54c4488b0a497c5780c000d45a90cf19c2391522d1f6314003521042cc598006a2d482805a124c40ed8ba000d45a908d114cc8b39d50460884891f2fcfe85f1c738822445a66064764291b215e33867a2d4543ec598006a2d49992b31242387bab515e2e9002251c02cd168af000d41a8b520b61620cbdf664238010097f8404588c00b4a98d7895066fc175aea2a6141ff9cf356209bd83706cd3c1eb4e6bca14110876f25f8600006a0d45a93322ce24847023044300e7ad87f40cdaebd60487149abb3180001a83516a420834bc311cfe9fc9ab2fcd3c43b4e50a300003506a425041093066d75eb02436e1a4003506a2d484688a18c081990260520ac36069,
  0x18213c7829a59cd3c02b4e51262c2d0670a468024049000d419603b6565a4b596a00807c1193c0ce001a804a606c10c919f04a188003506a4228322d30aa168278c11043c0311e259ca6802b7f0cec0d820521d00b82a8002d45a48f80253a9b016867000d40143dd0a4cb195969004ff0049361aaf39e18a20c4001a804a606c10293dd33e64812855000d40d41a9058148001692aa008250006a0d45a9020664730472d31043c0149d809ea254d34e69e124003516a419c31332124238e7046000d45a90560b41d5991cb124238e60821e0244ec1ca09e160e7020000d41a8b526641284908e5da2302aaec04000c04006782300e70ba3aa59c108227f4030b304959c4dd2a88910e2081202a36e6d8bf12e08c0c405939018001a835211a228140c604a09c290b369c02da793138a0d02493a34e0e8248006a4228410910d2149bd93908802ce197e116148003506a2d48578b311cd3805b4f76e71063000,
  0x382382a82504e0b0da0fa3286dc1bbfe3741d4003506a2d4810055172248498850ea7720508d0e25d40480514409814bb604a6d14a83b040001a8260144f4c128270866d0510006a0d45a90280680d403bf6124654dd8252980c56b4106e03b47739d432ae4590a2000d4045026052234129b452a0ec468007a667cac83b0046eca604211a001a807f058d9d33802114001a819507e0943f800040198100006a0d442d8580eccc82a84900c021e087f59c21ce52d1610cb58386209e3044502504edede43fe074148248006a0fc0d0a566580d81e809656500b5822114001a83516a40a03f88e09e305fc8821141a596852658cacb48027f8024d5bc369e089a716a50a168439af2fcd7dae07f000d41a8b5266472847087122a14f0b4e0b4d3d5088a000d401484a620d2033b4a692650d40241d81fc00351664760e50870ce001a90931181fce6055000d41a8b52092cc99689211cc218385504c0a415862,
  0x48679ac1ad1aaf381901f5ae9a534023018001a83516a40499909211cc856f00c08c1ac249ce09ec40ec88910ec98e986d3aa080030af01000c013c105e2141202a328a581d008000d400193827e09c428006a2d484a09306c0e8471c50e2001a83516a40a0470a21801c4ca1a71640901282f05a1e9ec0850646e81780001a02c598c0000650d39a805e2c8003521262883d0a200054cbf01715e001a83516a4250349a811c76438888042088bf0020166043a88604eb50578a20004e49f3b30ea001a83516a45a0b2332124c0d95817608cb0bf30765ac243d8ef1927c55d0d70e2001a83516a40804908c65a7703d17d3b63c00080231c2183a8a20e20981482b164094161b43280ec100007a6530bb04201ab60590006a2d485127111c4a8211ba3760f1d98a2000d40143257ba6a1922d865803595964144001a807504c0a4158a204a0b0da1940761d40019f2981081d9bb144001a83516a425843075,
  0xf8c498a068000185c88ea000d44478645a6184701721ceff03a18a032380003516a49d8de08e01208ce213606c0b5318e7000d45a900770a5403a1bc1240b81cad84ee07c700006a0d45a90650ae1e1990c72e0238b786100201c10026056668ce04707610c64bce39e7517809512e1bcde0c9000d45a91bd6647484908b3807502282f192001a802a0581dcd68c7000d4010026056670cd038266510170490001243a020000d41a8b520400a014bdd664b904908e620c48062e3628738ea9dc6622544bb3018c1983085662a4a14c32f04ecb93b1800080300009179c638010c6000d443e88910e744510006a25409b33205c0bcea2a812a124003516a4250410931aa3c1e708e03e058a20391c86fc178006a0d45a9028052f7599092018754e989512eb4c308560405bc28971004ff1e72a8040001a83516a4004038fa124f39bb0245b0678d701f0629dc100006a015c328782e05bc3080100e3e9bb074,
  0x5831c3b84c35c2541f1be018001a83516a43804908e0920040116f2e23c42e05412ac418931462ab341302737c9d8a703d12e0c4e0049000d45a90f6664248470540a0738e78650ae354b781f02c01c24849000c41891576281598aa7c1ec001a8b5200e4d8a80201240b8178780a8b618828103e080003506a2d4864b32124238e71d53a6c344b89518c3800080231c6284230b6184a0dfbfe1c0001a83516a4381ed87e04c0ad87068274c3cb79384a6194028562601981282e0a2aa0700006a0d45a90072604ec4908e04a0b8df2d869e07da718b0d0001a83516a4030140297bab9171868002008b79722e23c44ab7502a61046064018001a8b520d0cc84908e2de194e7050620c48ab9786281598a868000d45a90071241d1bb0686b0b602a07803ec4140868000d41a8b52128208498d579c3e83a00a5a60204717803e058120460c2158343152c24f5b59440ba0c0321ae38a4282603269e9a1a715c,
  0x6a2d49e993b1242389802e37c6a55402d072f38e010b000d41a8b52664b4c4710b002008b91710982543227631473012827032dec9d844032001a83516a40a8160c71b0238261ae12a0f8df10f000d45a910b664248470643a8130410d579c1cd363fc012540171a9072390e290b000d41a8b52092081991ca3982482d0911049b0122534b60c8189c0216001a8028052f7569ae45c6380008022e45c4260646eadb40a8e0000d41a8b526643804908e0b4410ea04c104355e726c2f01cc1202562a024d69a920edd8a80503380e4d58327d0d3dad90669cac4ae8ef1cc89870000624c50838001f23ed029060000580f9552ba140828006a0d45a909511e191991cc1049b0bd17804ac0d8a9c44ec3dd4f054624c50820006a0c119911060e1ed848f7000d41a8b52092cc84908e0c8750260821aaf3936073048094049ad352dd8a80395aa7141183d5ae38000332396731e7049000d41a8b520182382482a,
  0x880800080b2de5c4a78650a211cea9910b802c003516a4081990920f07542a310598080001732e21580c0143384cc1d820000d45a901d21ecc987092224c3c261d30105c464801040074003506a2d484a81566424802950224004b79710ca1448988c12e454ea82504e10c2e191224001a8b5229c6f04908e0726f8e003d22a001a82d34ec15812827086644898006a2d484787426c2493b1be05c24c4609705a708e0039224001a82e47bab8c0a84c03a5c40081d000d45a909511223c85985118dbc0a0152e405400332098750b88d503a07c3a26803a001a835112a224479854ec1901282c6da3e80a972216001a83516a4031990551242387010f0320981590b002009299710981e02e09539c754c518e61a211859b9618064003506a2d4888b3212423812bd32760b89e90b3a8130413ce3520e4721bf216001a83516a42544790b1246f9a7b4e3166240f88b4a61242e10b000d401492f26001488800,
  0x124064101d13a6750410911aa9b0120c90b61c8af819000d41a8b5235acc86389211c540173c31966a0b903907008ce28e405ab5df405a20ce38282b14103bc73226192001a83516a42544488f6647103234f6fe728e604969c208488d50b49b082b8e0480b929a5b0a0150290316d83907c910560080003516a41587b33219a248470650a2738e98c70a0254a81363aa0b9e72a8032001a83516a41ac2e85f6642884908e032010058550402540e98e31409814b4e08ed3c3c1b939c210ea85c0a0c5588107016000b497102811c003506a22540ea7605807400332098750b8873002354100006a0d45a90952161913b33239824802825104540db84403a001a83516a40759909204c0a41590f016744261d43a6348b88910ca6700380133411c179c008a02c003516a4255990920162304b8200f07542e19c08e0ecde80b0005cc2b19c08e0ecde820000d41a8b526646384908e314d39a79b937c6fc42025,
  0x1aae393604f0a80b5b629e1f23c81cab043470077815000d41a8b52018cc84908e126154e79d403225cea85062041c7b0010045c42e315812b341314e02a0c818ae3380b900600003a064003506a2d4806019664248130290560604a9d33a80746485b0e4334060000ae1946681d000d41a8b52124238c534e69e6fcdf0440584e89d818030001a8b525a6cc84901903a74cea0c90b61c866819000d45a90941261cc2388e3163240001d03a001a83516a41599909219a194e989502a9d8028270589500c8006a0d45a90027f80240cb3212423813029056030101d13a6750410911aa1002d8c778a4ec171a80726fc7200c00094cb081f080001a83516a425447bd36646f9a7b4e31222ce51cc378208488371c86b820039276080003516a4031e9b3212474c690652be030003506a2d484a88f1ecb94063d337c249a7b4e316628c488b3780dcce1ae0ae1581e83c2ea4ec28bb8072030003506a2d4969b32,
  0x1ec8686b8ed000d40013fc0123540b11a04c0a4159222364e8228390b66a48d0000724889200003e058b5816000d45a90e4124238df922000d45a938e09c5852a0920a207c6c13a34c0ec1c9b822a46c003324d8b4c8d05b0b472d9691b22a4749003905c6a48d00027652c6c1200000c0189a623a001a80287badd8d42d565808d9596a236001a802471c138b08f109e07c829157fc44cd499e2740e08d0006a2d484908e3806fc16915000d41ff0270606a4898006a0d45a90280483b1bb332124238d41503560e416be86b63987b21742aac45b105000d41a8b521da3bc4921b1ec001a835112a23c0a98a31cd39a789004c0a41581802a001a835111e240322d338a711991cc0583186e1cb0b4240003506a2d48478027f80259909202a098149be69ed38c5989116730de04918c0ec7b05a0b8564f304f02a001a8b5233c414490487fc7007b0006a0d45a908911e19024b32388b4c491cc6fe168410c6,
  0x13aac55a0f916c7a90b8e6252001a80f61dc398feb5b13a2740035112a410323320e472c270544ed024820006a0468af1600e44988237b0480953080279c41490105000ff81d05224c001a83516a4250143dd11c674d40272261c530bc36f69dce2b7c04641416a650d44140035112a31882104000d401302b4a64680006466472c821227fc0e829104000d40143dd5c901d718272089d801104000064230ef000d45a909466474c4709539c318351d502a001a83516a4cc8510920181182a8153a8744e988224a2448d0ef04c0a415922274ff81c8443505306c00c000d484a0821260040397f02c4940012224000077922074480a58770826a07780008a110d414e1b04800035004e0c4a70310000e41d0302744800383a0004888d8006a00a1eeae4350b8c388ef0600e49d93a00e3bc003506a2d484908e4ee6dce28ed69e5a5a70720b6600ae31509e41c778006a0c0d95b32608cb183b2d6121ec768ef,
  0x174142048ad000d484a03a664744691d3122194b780100e1d0bfa6c29c1dc748cb22af741d0006a0d444a90b4ecb8c162e42240e8003506a2d499900c11c0e8e79d45e01a84a88915a154e606404c0a41586f030ff0060006a0d45a908f08c3bd990923aa25c568260520ac0c0027f8024df06f69e6f1a70373166702b1592ea145ea35856ae04718ad000d40322d30ac3348231062214589b1559a09c56a7655000804bc426cdfc170ad000d400f9047fc414cea530544100035006009ce1105000d45a900100e248bf96103e07c003506a2d484908e36e71412a76012eb9bf85105caa0820006a0d484109302a3c07785824a4141d0260520ac9d13800a57d2a072058360a600279c4908d9a97fc0e8003506a20e9e709118cbd5388950ee50474af76f6bd81d0006a0410949227fc0e8931a80e40a81615f7a60e8003506a2d48143dd6647517209211c6a0ceae3074715bda7769ed38c031520e13caeb6e,
  0x124239ee94e33a6a17931d5bae4978b1e5beb54769d7198b855a2e215a1a82a2bc2d83e45b1ea42e3982a0005aecc95b0e515a001a8352128039990250581147405a3501c8e99d10b6244b49cb656cb596072000d444a864664318e5872000d41a8b521289d8a733212a1dce99d11221c82d85a2d272da400e6949dda4bfe350038003506a2d498db3a1b8cc8ea09236e4893b9d30d2038ce9696761c99e0ad3ae3302a04f1a81c8003506a42502303a02a15c328ad04c0a41599c3340ec218da0ee6747482e36a0e8003516a42504994279253047014316368003506a2d484a045664238a72760ee2546e1c536e9dc6d03d048b7ded2e005c75c6599d5ee9857b0545ea98de711b1980d15b2b44c4394568006a0094160dc6f6114003506a2d484a3320740981482b15a254691d33a2670328910765bccd11b00201c218452fe0bde48d8074001a83516a4251990c611c46cc534e69e6f8160447b4194e71d5,
  0x7a755859340ca6300691e01a001a83516a423deeae40141f8ceae339e09dbaaf038cbb977815000d41a8b5202abe19909211c750e7895112cc4c518e660cb997814002be820af90526e4df08404a1c9480560b47542c05408e65060801000b4c48056082001a83516a40041d08e1820a6049be002001a83516a40a01608e37c050003506a2d481d09211c0981482b33a6fcdf19c082ff81283b00205099001000d45a90dc124238e283a000d41a8b5212820878332074494228260520ac0a8ad12a2d8e985b0b0744489200a8ff8d4015000d41a8b52128200cebfe2406d44314179ca5d9bb16668f6d9b33516c001a802c1b0530568006a0d45a90c611c480c53fe69cd3cdf02c33a6a03905402a1600a8006a2d482e05b664248ea872000d41991732d2169a41cb692d282a0006a0d45a90945a6238390150b01153b14e12a1dc749c536e9dda782d69c151e71415b2b6d6d045000d41a8b525e639012b32,
  0x18e01ce7aa87fc02c129b5622c4c038006a0091dab8604a00019b5d0160d8329a6016001a835210401d3582405a5000380062041c068006a2d4828051664248eaaa81080cd5280b000d484106920e144038653520d8d683d4c6141b60f920c3ec679e900e001a8b52128cc8471ce0a0754422d107a98ca187100e00030b770a61d833005000d45a90ea66402c0088e0c0178b817500e024028930aa73c31801000d41a8b5200acc96989211c0981482b76c0941600d0b2160e706609ef682184402a224439b8756014003506a2d484908e36a6fc40b4f314d380a8006a2d48ce99b124ff824043018224439b8756034003506a2d484908e36a700df88369e629a700c000d45a900c664248472dc63801000893118154ea1cf08c2544489701a15c2b0723aa5cc35001000d400682a0583600a3d807c098ce00d000d40068260520acce99c0900ecde80d000d41a8b5211e055868dc664248e01152246fc3530c,
  0x6a2d4813b322e4ac84704f1f6ac413800052138bb0250b417034bd7056001a802204202d358247ea9992f82e052001a80280d2998058006a0d45a906b0ba17cb7b3211c5c80b82100e09c288c7052750e78955e071177aee30002c1582406ce5c0380000696c9c1400640ac003516a4250410262f0238bd89510c348149c523aff89d9a90720a4003516a417c12b3211c1a4d487106e6b81ea630f853c2d0396f6fa1d910619cac4148006a2d481308e388098003516a4c41da0920ac15ced8270001455400b016001a90820260942886954c1682b1a90e20dcd726307a098003504d60901694004a001da0560aede0098006a0d45a90076642484a9d33a874426065104244250c72f604d3591b04847529807000d41a8b521281a40137a664c38471a961e1c4041ad4a617d72b990600c9cd0e002605ce2a6307001da78507d0d38aeb5b20cd687322b026001a83516a4cc84908e388d3da7186300c5406851,
  0x10c02ce2bfe020348391a900644c1c82827602c003516a4cc9c704e2c22482885e0446ace985009e194b53a6020001a80271a41c8018280d202cd402206e0c80805e5aa04c0b96a0b4140d7b5c77c389f300b000d45a9093020cc8bb37a4be2382d03935edec1e8ed7d01288304f562ec867010000d4001a6b23609089938006001a83516a42519938e09c5847888e0bc088e98250ca0a0348524a80dc182d56f6d640b82d2d4fa02835b13a39958a1e1e409c003506a2d48471c4056178138250501a40582c06404c1305108cf5c2d2652d40b5f881704c001a8b520b2161990924ca7541683d1086d8190006a0d45a909433acc9c708e0a20b1d302e0480b5319430a0739b60651f23c84e9ea1c23990f02c000d51bd82e000d484a04f08cdb0898521f2dec4e9ea1e43847321e058001a835212808810b320165853582405afd5333fe05c700a508418a09c2c85856aa9c2b1a72d6cac6bb2c560cb413800,
  0x9c5844908e1e2178111d43a62083297e02e5a828004016714083fe008001a83516a4251a788e69ca084300b7fc1a4db82405a500058006a2d484a1a911cd701b99e0600b816be84f6d6c7322b43c3c8058006a2d484a02100871d992a611c5a83c9c40783152a0e9562da8db8fb1e4870020000ba17c51007000d45a90076642484700b39e098030953a83483005e0da5d84091f044754392d80b06bc0183300c001a83516a4248471c400cd3d5334e0b6601538277fc018003506a2d482b05a00ccc8471cc39ec21783075de0ad7716a30ac0c0b8026080a1f89a7054fd4030006a0d45a90220420199908e2d673d81af0608bbc142ee30a009f89a7054fd4158006a009016bf534e0a0002a85b01c82e0221085d8e38510eec413f83204e001a83516a4cc9c704e2c23044908e6621442805e044e99981d42d425432aa8388755ff32f5accb9dc98056a210629c704c001a83516a42504108e2f05ec13095,
  0x1dc398fc8170003c87da1c0460016a0f12be3480580b000d45a90061242384a8090c0178d8ba01a408ce28397fc6a0048006a0d45a9096100d3c4734e3006184307204673c368812ec00c110355b008c003521040a4128320681a4b49a902e3b536823000d45a9096100750e98821de5ecbc086012ec42c05b2e25a52e00309e05c19ad53526ac1b809000d41a8b52128cc8a915f2c2950470f122600ce29b70d2090169a94c2e902789d562ad0790f91be878f50e6012001a83516a4238e218569ed38030006a0d45a906b0ba17d9909211c5c4b907809805ce70956dadd445b0d616c30e29c4386110020006a2d49fe009004cc84700611221c038041a4040059cf3a8178368812ec5f811802000d45a90821101f4bf0170425a82c8a23a0178080006a0d45a907d38e248471c407a0f1a7b4e01673cea0600bc1b5531b134e16c1caa7016001a8b521042204717e302084190a251a178058006a2d483ebae,
  0x120c0178668460203058800d4f8c54080006a2d484a08211c5e0bd88662adc00681009ea84080006a2d484b0803a6750470ef1045e0bd88662afd00681038a3a5ff14c3501c4090006a0d45a909469ecc98708e69cc3c058120043c40186933a6a5341136e26dc708e645687879010000334ae04f016001a8b52012cc84708910e02c0b8d202073cea05e0da204bb17e042024003506a2d483e8964a8584af88e0443c42f0a23a67507788211044cbf1c536e05da782405a5a9a714c0d4605b50860469ed58a2b
]

private def stream2 : List Nat :=
  List.flatten [stream2_0, stream2_1]

private def exports2 : List (Nat × (Nat × Nat)) := [
  (364, 0x190008686b6002488, 0x180000040200),
  (216, 0x600800000442, 0x8000000000000000),
  (773, 0xe000000000000, 0x10000000000060009),
  (932, 0x10c00000000, 0x100000000000c0101),
  (939, 0x19000000034000408, 0x400110),
  (972, 0x10019000000000000000, 0x1000000000000000000),
  (1043, 0x80018010000000000000, 0x10000000000000000000),
  (936, 0x90000000b0001000, 0x100),
  (1044, 0x19050000000000000, 0x601010),
  (212, 0x2402, 0x8000000000000000),
  (328, 0x8200800000442, 0x8000000200000000),
  (268, 0x90410000000000000000, 0x400000000008040140100000000),
  (280, 0x140000011c00000000000000000, 0x108000000000),
  (547, 0x800000a091800000000, 0x10000000000020009),
  (573, 0x8090000091800000000, 0x0),
  (234, 0x2e0000000000000000, 0x40000000000040c002200000000),
  (213, 0x421000000000, 0x10200000000000000000),
  (235, 0x50000c0, 0x80080001),
  (265, 0x1000000030000000, 0x49000000000),
  (275, 0x8000080098000000, 0x440000000000),
  (278, 0x439e42000000, 0x200000000000aa4004),
  (277, 0x1000010411000000, 0x88000400000),
  (298, 0x1000310411000000, 0x400000),
  (294, 0x11000838e92000682, 0x400008a0100),
  (300, 0x21800001c000000000, 0x0),
  (16, 0x10c00000000, 0x401),
  (299, 0x4000000a400000000, 0x10000000000010a00000),
  (374, 0xe00000000, 0x10000000000060009),
  (455, 0xe00000000, 0x1000000000004000b),
  (153, 0x9000838c00000000, 0x100000000000000000000000000000000000000000080840000),
  (14, 0x10c00000000, 0x4000000),
  (244, 0x10c00000000, 0x100000000010c0000),
  (254, 0x64006400, 0x4000000000000),
  (207, 0x88000810, 0x10004002),
  (221, 0x11000600800000000, 0x40000000010086004),
  (242, 0x11400c29686000400, 0xc00200),
  (169, 0x1000200010020000, 0x800040000440000),
  (180, 0x4000602020000000, 0x400000),
  (247, 0x4000602000002000, 0x2),
  (256, 0x90808000000, 0x2000000),
  (283, 0x80098000c02, 0x440000000100),
  (320, 0x1000100600000000, 0x4800000000000000),
  (325, 0x19000194e90000400, 0x8002000004c0100),
  (343, 0x11000594ed8000c02, 0x8002000004c0100),
  (339, 0x90c00000000, 0x10000000000080101),
  (473, 0x400800084800000000, 0x10000000000000001808),
  (494, 0x19800090800000000, 0xa20000601808),
  (498, 0x19000490e9a000206, 0x60000460909),
  (509, 0x800000418000000000, 0x200000000000004120),
  (160, 0x1d0d0000000000000, 0x5000),
  (158, 0x80049a400000000, 0x20000000000020804120),
  (165, 0x1000000418800000000, 0x10200000000000880000),
  (168, 0x19000494c99000084, 0x60220c80100),
  (190, 0x1800001e400000084, 0x10000000000000001000),
  (170, 0x214080000240004a0, 0x1000800000000000100),
  (220, 0x15000490c00000000, 0x800000000000000000000000000000000000000024121000000),
  (327, 0x482040000, 0x204000000000),
  (152, 0x90c00000000, 0x10000000001000009),
  (151, 0x1900038086a180200, 0x10000000040210000002),
  (123, 0x5000000050000000, 0x22200000800),
  (163, 0x8010000095800000000, 0x782101),
  (183, 0x5400094c96000284, 0x60200482901),
  (239, 0x4000000000004c0, 0x8008000000000000),
  (218, 0x401cd10000000000000000, 0x41000000801),
  (251, 0x36530000000000000000, 0x40000001040a41300000000),
  (188, 0x253c8084808600004a0, 0x1201000842300880901),
  (195, 0x60090110000000006000000, 0x2000000001000841300000000),
  (210, 0x2220222020000000000000000, 0x220000000000),
  (193, 0x80b2d70000000006000000, 0x9040a61300000000),
  (164, 0xc01011ce11000000, 0x7a0000),
  (167, 0x4018000800000000, 0x140000000000),
  (179, 0x11c010000000000000, 0xc000),
  (9, 0xc0, 0x100000001),
  (74, 0xa000e00000000, 0x100000000000000000000000000000000000000000000000),
  (76, 0x8000e00000000, 0x100000000000000000000000000000000000000000000000),
  (77, 0x28400000080, 0x801),
  (192, 0x8000000100000000, 0x10200000000),
  (166, 0x800090804000c80, 0x8000000000000001),
  (194, 0x5400098c9f000284, 0x240200082801),
  (211, 0x11000523100000000, 0x0),
  (215, 0x8000000000000, 0x2400000),
  (227, 0x400a000020080000, 0x200000),
  (106, 0x100000000, 0x30000000000),
  (115, 0x4000602, 0x8000000),
  (109, 0x9000080d000000c0, 0x100000000000000000000000000000000000020000000001),
  (154, 0x9000000100000000, 0x440000000000),
  (29, 0x9010800100000000, 0x40000000000),
  (62, 0xe000e000400, 0x1),
  (184, 0x12201200000000, 0x101),
  (27, 0x90420a090c000c40, 0x10000000001),
  (162, 0x10002240300000000, 0x40000010000000000),
  (75, 0x1000000100000000, 0xa0000000000),
  (118, 0x8000000000000, 0x2400000),
  (157, 0xc000a010c00000000, 0x2101),
  (202, 0x820082000000, 0x2100),
  (203, 0xe000000000000, 0x100000000000e0000),
  (232, 0x820402000000, 0x20400000),
  (219, 0x820406000cc0, 0x20000000),
  (128, 0x408100000000, 0x802000000000000),
  (199, 0x8810, 0x20c00000),
  (240, 0x1000000100000000, 0x88000000000),
  (204, 0x38400000084, 0x1),
  (243, 0xe41cd01000000, 0x20000000000000000000000000000000000000000000c60000),
  (249, 0x6020000, 0x101),
  (252, 0x100a428002020000, 0x440000),
  (253, 0x100e028402060000, 0x0),
  (255, 0x9010800100000000, 0x0),
  (257, 0x1000c000c00000000, 0x100000000000000000020000000000000000000000000000000),
  (201, 0x56610d01000040, 0x20000000000000000000000000000000000000000000460005),
  (258, 0x1002628806020c40, 0x40000),
  (111, 0x80000004c0, 0xc00000000000),
  (121, 0x402000200000000, 0x810000000000),
  (26, 0x100000000, 0x24400000000),
  (122, 0x10010001100000000, 0x4000000000000000000000000000000000000000000),
  (189, 0x2041184, 0x80801),
  (264, 0x4000d4800000440, 0x1),
  (267, 0xe000000020000, 0x4000000),
  (263, 0x10818201100000000, 0x20000000000000000000000000302800),
  (271, 0x818000000000000, 0x10000000000380801),
  (171, 0x400050800000440, 0x400400000001),
  (209, 0x1000000100000000, 0x1400000000),
  (279, 0x411800080000, 0x600000),
  (208, 0x900000000, 0x100000000000000000000000000000000400001400000000),
  (173, 0x1901001d100000000, 0x0),
  (182, 0x90140119000004c0, 0x4000820400000001),
  (25, 0xc200400, 0x5000),
  (285, 0x438000004080, 0x1),
  (286, 0x0, 0x4800000000004801),
  (288, 0x90044210040404c0, 0x280000),
  (290, 0x1850000008400040, 0x204000),
  (295, 0x8804000080200000, 0x0),
  (297, 0x600800080000, 0x440000),
  (65, 0x600800080000, 0x80400000),
  (101, 0x400240200000000, 0x100000000000000000000000000000000000000000000000),
  (186, 0x100000001c0, 0xa00000000000),
  (269, 0x9040000010009040, 0x80000),
  (99, 0x2000000000000000000000000000000000000000000000000400000004000480, 0x1010000000000001),
  (175, 0x8000c08095800000000, 0x780000),
  (187, 0x800000a091900000000, 0xa0009),
  (176, 0x40009180c080000, 0x0),
  (114, 0x95000000840, 0x2000),
  (159, 0x808080800000000, 0x10000000000080801),
  (155, 0x9400000090060c40, 0x4000000000000000),
  (107, 0x400011800000440, 0x200404000001),
  (110, 0x2000000000000000000400000008080480, 0x1010000000000001),
  (104, 0x40001c0, 0x8000000080080000),
  (185, 0x400200000000000, 0x100000000000000000000000000000000000402400000000),
  (196, 0xc40000000000000, 0x10000000000600c01),
  (178, 0x80000000000088ac, 0x4000000000000000),
  (69, 0x100000000, 0x11000000000),
  (73, 0x85200000050, 0x1),
  (81, 0x8a1080100000, 0x0),
  (97, 0x1000000000000000000000000000000085a00080040, 0x1),
  (84, 0x801100000000, 0x400000000000000),
  (102, 0x12005b00000000, 0x0),
  (126, 0xe0206000400, 0x1),
  (137, 0xe0204000400, 0x1),
  (140, 0x90166e1a01000540, 0x1),
  (116, 0x421082049024, 0x0),
  (174, 0x1042001a0000004a, 0x400),
  (177, 0xc21202100000, 0x0),
  (191, 0x800000000000088c, 0x4000000000004002),
  (112, 0x4000000, 0x8000000001100000),
  (132, 0x1080908, 0x401),
  (7, 0x20000000000000000000000000000000000000000000000000000009000000c0, 0x100000000000000000000000000000000000000000000001),
  (46, 0x820806c2, 0x8000000000800100),
  (161, 0x104100000000, 0x8000000000000),
  (197, 0xc00000000000440, 0xc000000000000001),
  (198, 0x8094000000000, 0x2000000),
  (230, 0xc1841000e080502, 0x1001),
  (233, 0x4c0, 0x800800000000),
  (103, 0x2000000000000000000000000000000000000000000000008c088000020c0486, 0x101),
  (72, 0x10c01100000442, 0x0),
  (246, 0x818001100000000, 0x800000000000000000000000000000000000380801),
  (261, 0x8000000085000000000, 0x200000000000700000),
  (262, 0x400000000000000000000000000000000002000200000000, 0x100000000000000000000000000000000000000000000000),
  (270, 0x8114100080000, 0x20002000000),
  (272, 0x2060006, 0x4000001),
  (70, 0x95000000840, 0x20),
  (31, 0x20000000000000000000000000000000000000000000000004089151090c0484, 0x1000000000000001),
  (63, 0x830401040204, 0x2000),
  (200, 0x95000000c40, 0x8000000000000000),
  (23, 0x2000000000000000000000000000000000000000000000000c080000010c0c84, 0x1),
  (28, 0x30000000084, 0x201000000001),
  (24, 0x30000000084, 0x201000000001),
  (245, 0x2000000a000000000000, 0x100000000000a0000),
  (274, 0x8810000001c0, 0x20040000),
  (276, 0x4008000020080000, 0x20000),
  (284, 0x85008000000, 0x20040000),
  (289, 0x400a000020080000, 0x0),
  (21, 0x821000000200, 0x2100),
  (291, 0x400a000000080000, 0x900000),
  (236, 0xa001100000000, 0x1a2011),
  (282, 0x400a000020080000, 0x0),
  (48, 0x4000c40, 0x20040000),
  (287, 0x400a000020080000, 0x0),
  (292, 0x821000000400, 0x8000000000000101),
  (238, 0x20100000084, 0x201000000001),
  (281, 0x10400000104, 0x4000000),
  (293, 0x88a10040005c4, 0x20000001),
  (156, 0xa8a3400000000, 0x100000000003ea000),
  (30, 0x402820400000404, 0x101),
  (260, 0x8810000080000000, 0x20040000),
  (217, 0x9500c40, 0x8000000000000000),
  (13, 0x40a92510c000dc0, 0x8000040000000005),
  (83, 0x4000085100000c40, 0x400100001),
  (113, 0x4000000100000000, 0x80400000000),
  (172, 0x8000001000940, 0x2000000),
  (57, 0x400820406200cc0, 0x0),
  (19, 0x808000000200000, 0x2000000),
  (11, 0x20000000000000000000000000000000000000000000000004080000600a0c00, 0x1),
  (20, 0x20000000000000000000000000000000000000000000000004084081200a0c00, 0x1),
  (0, 0x20000000000000000000000000000000080000000000000000000001000004c0, 0x100000000000000000000000000000000000000800000001),
  (4, 0x4000000000001c0, 0x100000000000000000000000000000000000800800000000),
  (12, 0x400000000000000000000000000000000000000200000000, 0x100000000000000000000000000000000000000000000000),
  (18, 0x104200000042, 0x8000000400000400),
  (36, 0xa00000008410a, 0x200000),
  (45, 0x4020052, 0x8000000000040000),
  (2, 0x400a8810000801ca, 0x401),
  (6, 0x100000000, 0x8020800000000),
  (1, 0x20000000000000000000000000000000000000000000000004008001040001cc, 0x100000000000000000000000000000000000000800000c01),
  (3, 0x400000104000948, 0x20800000401),
  (5, 0x2000000000000000000000000000000000000000000000000c0800000c000808, 0x1),
  (34, 0x4000442000000000000, 0x200000000000620000),
  (8, 0x200000000000000000000000000000000000000000000000040082010e000bce, 0x800000401),
  (10, 0x284000000a4, 0x200000001),
  (15, 0x200000000000000000000000000000000000000000000000140882050e0009ce, 0x100000000000000000000000000000000800000800000601)
]

private def stream3_0 : List Nat := [
  0xfedfe89810a25dd45be0b0e9df822c7e349d0821b06a730003fb7f8ff5843e13ac258495820ca9c138dad10b6991da2c7e2e9df83a83ed6d9e61c6000ff1fedbd77cf844b0921182287ebbf0ce194e30857929b82c4223d009c303a56c549c7e8007f8ff4401f378f6204901804cf214308b4dc1c4391c6b14160e658d0c0718003fc7faf85e3b3368ea28493c800618143422b1a161430007f8ff44008a4de2583027077e001fe3fd6682007e885ae89c4ea8651fa001fe3fd1007cc4b0920300980ddbeb04195d0a704e367ad6c7711766cf19f7b393b988d4c1135fe8823b4580de09dbc664b220c0fd8323f4003c9b6ccd1e6334000fedfe3fdb76f844b0921336fec45b70ce195135c04d89b9e0872781600f8089b636e13903a0c1654f03bf77cef8003fd130214f81f21136c6dc03ab2a0f916362b54180f05c0000ff1fe89a1069c1388600c4216db9e03d49bc2c01812ae8adc59243e8701e5b7,
  0x7589c82d3ab12b15a7ca39454dd84714e44f4087e8007f8ff69a39b424259e6527458f2de5062000fedfe3fd38d13df08961243f5d301bb107303386544c841b10600c4780f43ed0309d13626eae8fbc393eeb3206c003fb7f8ff44c085458e801483374f6710dba80729dd9808ab549d00052707c86d080007f8ff5f0bbf4e2259380600c47813781812ae88e65a6a4f6541f83e360730003fb7f8ff44c423b4e24816d9247686c1e1cc000ff04c88cb76718003fc7fa06df08921188403386544d1a2c1d9438c9b1375740e4f26db351a39665e6033a752101eb9ba7006c001cc1176d99dbcc38c001fe3fd7c36ec490994207183386544d60eca01b4d89baba072b6d4d505d99799672a6484a740f5cdd38036001fe3fd13021513468740732b9dbb1256da9aa0b132f32ce4eea987d81cd7f43606e33b30b5406c003fb7f8ff5f0a7112c2144ba703e76b5d43a74595fe939c243766d08000b6c9d1e61f3,
  0x8143cc0b93127c2f45a8ee3787fc474071a07e2b60871a0001fe3fd1282144a88e748ae55f0815074249b8c7166ad85656f30c61d6eacf20455cab1525c55b6b70d01a0001fe3fd89a24840bf47f55c9e3bf2791675d4db4006018044a903625c47862b2c9bac28690d42644609b26c0624a415006001fe3fd7c318cf58960be18539136000fedfe3fd104190330683d02584907b0b9652bc26d7934d53b5a1114188013cdb6567105a260720e8153ce384f41e8d166f0dec5c0aa0ce3f53d0724e42215ba31afc4d946062000ff04c89bb62e847e800798ddc338007fa23c411f09142203926b0c4001fdbfc7fb6d6dcbe112c24add01b0540b0188621fa9b9d61ccb109c4338654168982c2103d0d883001b000fedfe3fd13224e0e57212cea9d5a3ba4e125d29b047209c1f88e437056ca5ad0bd2861158d9f2168e60007f6ff1fe89810b08df0892a4e124d859b437622d685e1322320e58d4db64d133aa,
  0x4462584903606f5851db2e7484dc090007f6ff1fe8500b625aad1d63886a41982936685ea1c1d7440a0088123a604cde03e6c8cb839a228183ba05011000ff1fe8801141643702812c249af83606f0311db2e7483ce052b427c3baaf9ff11222cfc012000fedfe3fd30c0b409011004011d0096124a053da8238822419b48aea210fa011000ff1fe86e02288a060961242041b23b65c3ce052b42624f87755facc618003fb7f8ff44c88c1268e8409522ae72206a81b1f5693f871abc710d488e3920c8ff82875404dd59bb75b4e5d74e92a4001fdbfc7fa24c2805b4fee844b281b1f56ac188e0e21ba0e9a93fe0a419013034889089bb8180dac70ee65d020ab8007f6ff1fe86d12c340e49c881a0a290356ab41b8e21a90740a4191b3444e901b32e26f0249893eabea4ca90007fa260428954ea1b20640a2624f9bc937000fedfe3fd12616c281d66ad5684b281b207122586e0740a4191b34450301b32e,
  0x255784b08174503079c0a5683b89f0f9876e0444a3a000ff1fed4912d59197210000ff1fe9bc3662584903e30e8ed9706d0255add140c6750284388927d2d1c0957000ff1fe89911824e90096474618389574448446803603ccb8680007f8ff40981712c249001eb000ff1fe896124d991d8323c0001fdbfc7fa20039836ac2ec44b3a3116ec80bbb3378ed29cab1398001fe3fd10088ad40961255851db2e11605cde56aa730215893e384001fe3fd30d6a04b092444cb91d83702e6f2b550da1c3e49bba20e261c003fc7fa1cc37096124a08c30007f6ff1fe8500b6046ad58f12c248409d60e312ce255e7b074c198130346f01f23b65c0c9d21377b2f69edd4a81143477563022001fe3fd124a053d88926e001fdbfc7fa1b4088961247262840d05156a259c40520cd0b9b3abc0e40908a26e1cd3d5506c88f81a8843787fc0a012000ff511a78ac22149b8007f8ff4090961241b839a82024001fe3fd,
  0x81c25a07d573886a6bcba00660a43e81201c01006b2d3e8cb84208607cd21a7477022001fe3fd38e722068961240410b9bc3675781c83e024cb91dba1064264684126cce9039878034888e9c0c0e2048003fc2a4048c388a3841cce61e047d048090007f8ff42d8500ba1704b01101c010069ee3e814eabd7965a21842348022001fdbfc3ac14eab9c43535e5d003305285eaf039022cb44c9570e61b8c31d31142b40d01e02077c088007f8ff44d1bc3a73444903e0348edd19e06c8342470890da9f0ed88ba2558c74b7c53ca80568ad000ff1fe89a4442490801e3676041ba3b1a1030389d3034e924708926e9f04508ba25594ab8007f8ff6050f313420c491311dcad0ff8bf108ad95f0891667e15d08b1a0000681570e61b8e981a022078081df022001fe3fd3782581f3640da76deb811022001fe3fd4442584908142008eb59bc36655c1f08a4768eab550d81030c7c93e562cc445957000ff1fe86d,
  0x68a0f80981a37877c080ad000ff1fea22aa4258495646600a0e13293a60c89f071ab102cfc5451e9518e60007f8ff4778ed1dc25840ab454ea94621c2000ff1fe8824702584903e478e8c19073aa48889d13e80eab44527f0da846058ad1dc3d0441f815a001fe3fd03c05cde1b312c2481a952132cc4141571107e0e107330cd904506da2476c748f9a94548005521dc3bc76d0d54e708003fc7fad05d20960da0ddb22230e655c003fc7fa2491e03215a2204d9f83f25483718682822877d122a4001115521dc3bc9f50d54e548003fc7fae904b028034d9aa39d30e623038a22aa5030988bd16a4fab60ad000fedfe3fd3d60444b03102503e0755a0ae14a069ce902736ab80e01a1f5969f4b142183634e022001fd85c0a016c1682f84885c340533da048003fb02214828ba005604a07c0e66f4a015524b451a80687839e044003fb7f8ff42785b3da25829d28055492d146a01a7d0090007f6ff1fe811,
  0xac63115a00b000fedfe3fd83c0b417038016745884743d35484b0920580dc1b1a90e2fcc0f9fc66501a061cc1142189893e16aaec058007f8ff51c09207c8f2038421155619d1cc000ff1fe8823662481b9521334804da384781c5d213a27d03156aac18e3ed548fb000ff1feb31124708141f8748220a90007f8ff428d5e12c2485680e008034f73a11322c43986e74677da283e02004cde0ad00088aa90b1020548098ee1da76e0586d162001fe3fd3b86fc4b0921021c49f1fc423030450b5556548003fc7fa2084d3313847049893e064e90430b116c2d55a2b554a314588007f8ff55d896102229569f2573334588c854a2c4003fcb062b5d08992a41cc371863a62280981aa2455c0f0103be2b4003fc7fb51841331366c9c4b0921de0d5bf95718222155b7c15455c003fb7f8ff44102eaa488849564a8e70a031d327c1c605d4516b5185f8f45587e044152000ff1fe95215a258490993981cc373a3,
  0x26ee1cf32a2b5128c418248c568003fc7fa600c095d20840cb7188305150f495a420e50c99994be5680012423cbd108000772d9d2d196236bf0f48003ac560ad16e2f65e17a96e000ff1dcc3f86cda5cc195324978eb00072ae5cc916e4b45b8003fc772d9db49953a20007f156894558003fc7fa20aa909612473024a200848c04434e0be5494008aa242fc5b2ac398001fe3fd3566984b092020c75d185f2a48c4e1088402d20421cc000ff04c88c4fe548003fb7f94a0d49c40520cd0b83915b3918b4e61f602c620730dc61a904cb3c88784501a065448ddd4607d51c7c8ef53ca8c5a0ad000311110c40014a4728fb000ff1fed5212c2486201003e078ef85f3b604cfe08c11544aa35631e8310003fc7fa6cc4b03706c5484c88c1369fdb305f188001fe55e0161cc37186a4132cf221e114068195123775181f5471f23bd4f2a316802c003fc7fa2091155212c3ec0f81e020730058991dc3b552aa7,
  0xe21ad4133668222843088a25050fc0ef162001fe3fd38f5784b092020cc4d98ad111048fc3a1b60e8db207126f050450efa242c4003fc7fa2594188aa2531074d46190a7d500cb15a001fe3fd0162580200d01d391d09ee0a2266af0b10e6ce5a7086016000059ceb06144058007f81c00585162c3ec620730dc618e7ccb43c7904502388544aa30ef1f2a79518b4016001fe3fd38f5784b0106626cc5680b8e8e86093487482101ba220e69eabd86d016001fe00bac28883986e30c74c450132af44805800050072c4ba13a60c837071445576a80ad000fedfe3fd13223049d202a426c148964794ed1c36330ca0dab0700e21e02fa22ae01c00005d0b816c0905015a1a0299ed0d0001fd831024048003fb7f8ff4568960540b2bcd243460b81855701a0390c0513dc1342615a0e748da72311102b4003fb7f8ff4e60921c44c097a9f54e27c708af34c77dce0490be2304539f2ac881421db462ff9db842,
  0x414108620007f6ff1fe80b12c2483e87590415e941a9448c5a87ce43880a60e8fb0703103c1cf03c05cd9b2706c569b206b0e2a09ae88aad542c058007f8264461c9812568003fc132232048b1162001fe3fdaa42586215a0be73c0b82364e0f8e4d476c8708351e4188001fe3fd13224c4dd201048f03893e2624e949aac17e724003fd388e80621c711e56858810aa0cc4351c23c8310003fc7fa208ab95212c248ad1c23c81c4b74066540d8118104607f04488aa242d85faac2b40009f131a6e5b8003a2a8e1c41f1e473a04cad0007f8a113f88a2ae000e38b1020cc4d99c206c74e03071ac1570620007f826449d204781c49f131392a4eaf8b1000ff1fe80b12c2482b85281ac12ab80d01c710f73150661dc1933969c8f04300b000fedfe3fda50258d49c40520cd0b8390161e05880401a039d0b3969c21805800162738e4051162001fe3fd0e02c44b0920a2c58e78fb02e08d93b313660d414364,
  0x1f4b196593b356002be9a33620ccc38007f74a10c03109b5f4340007f614c088687400ae9402a06268c088007f6ff1fe8980a224840d57af2c72ad02938885c1c833abc6ccde31806a8ec343640da1c43e1873a8068edbe77d0fa5f53eba954347d0cb5421a0003fc7fa264460932a54804c03c6c2204c306d0b288cf009580f02157b811e01a0003fb0e6045d0030a7d4a02fd243c6044003fb7f8ff44c05112555ebcb1cab40a4e22174440e419d5e3666f18c03706c8ec08d6b12b42eb554d0db032050d080e044003fb7f8264a95200b20b81c02c9da1b4361d98180a2053a480e254088007f6ff1fe81112c2484b88f0d103a0780b05a0bc18a170ae14a069ce9020340707d3dc1dcefb3969c040431fe40204c058007f6ff1fe80b12c0a81657960868dcd02eaae15c0680e606144e78100f01d02f95740a54843084080e7c1f332356134621c21c44c070a9f016000e1552384001fe3fd3c824838b2a,
  0xff1feba410321a7e0459e50f0c40ff21e6688b92387b3c4a50fa9ea7306da2b55822870ac31b60005414c27aba9758db1b6001fe099118e09610b4398001fe3fd1306ace6092102255359d34d86bc780ed55e6ac003fc7fa8e8490815642e85b0b7810b1dc108b1128b9360007f6ff1fe92a25e2595e3831e09ac003fd13025db23a26941167943c2143fc8791724647d7aa5f000fedfe3fd1300c8218419aad90144f28786207f90f314668ce1172470f4a50f01f4e5d1d1d318a2a89e88936c8f89792a57874c003fc7fa24840ab25622d87488b57e8f8003fb7f8ff55d881254aad1d00046eb1a7e1d3000ff4e61af034e924304c08b3567943c214628ce11f6d873000032086e926a828398001fe3fd44567c4b0450822304548635ed9145b6691c3ba0440a54e3c1c2b83296724000ee1da3bd540ee000ff1fe89911807a75576b668cacf8320786d21e4f20506708b9231fe62887ba47170f44a8c1,
  0x74b0740801fa9d010ed86d0d0001fdbfc7fa260429f412408c06811b5e7882885f7407b54402b05c0c03585930e1a0188db09a4eda48993570b18db662980f8088007f8ff44c083066248a609511323935b204da22d55ab23e02d85ba3e55e2a8d58007fa261d2366034114d72220870ea6f3a21fe43cc54d376f358a60007f8ff49d892636c64201a4050e904a8899d4a2ca608c11697cff93b000ff1fe898066204d58954d64ed36a6c564aac20843174889b23a2422e0e1d43c294540c44f5276001fe3fd1e02604908155e3b4ff9ae11674cf8a6d000ff1fe8991195f040a37b667c4e9aab2744ee04382276001fe3fd1e03a04b092102abd5d1313a6001fe3fd1302143301e0047adb342174824822828034a21111d935d35c6d84322f0e8c40ff21e62a6b1ab000ff1feb18392248d5b1b3441026a8281b70b04acea29823045a5f3fe36c003fc7fb5d84b0819e50f1140ff21e45c91cfc714aac7814c,
  0x2774a29f5240be78ced010022001fe0533da1943634273aa1408040132218421a66ca0f826b2c276001fdbfc7fa0340f1a3344258493a56840c6ad04d0a739ad20655104ec2cb4d3570b1d23660340a23f8450951a4d715063610dc34fc4563f07488a5863f0003fc7fa2644609312c205d0a324693aa1f0fa810e0c9d14d55a4ec003fb7f8ff4150961254a029ce60ca371001f46940683639d50a1004208680813419b2c1b8001fe3fd03c034c38173c4e944b09210369026833276a21a6859356370430893f08f84526ba25476a30ef29aabd5e0f01b8001fe3fdb3f5f0494d245c45c9191f0870e8850ff21ebd51f0007f6ff1fe9ab7482580d47f6cc6b8a50452a010e5c22270d0ea6f4d3a8c6688b92f9e2badc68dc19ce5c6e0007f8ff44d1b0b3f5f04902345cd3421cf26c9340f800087cd26868f9356001fe099118d26be59f9b44ec003fb0a21501853e1b6001fdd79740152ad1a93880a419a17,
  0x114724003fc0a6074109ed3924f8d781a4be130203a49b8255db9d98589accbc7d993378cece235e001fe3fd9d4204cbc7d9924a08ac3d1f43c1c12b2296764003fb7f8ff5d8bc2102ec9e1bb3788ed1dabc576cf19c419700010421ba21b84f8003fc7fa2644609311c242b95b303d64440b49b3f5d821bad9d4371d71a4368ebe74832066abc628b8874628c20ff598238003fc7fb0f27919a33865cc418a308bfc6e0007f6ff1fe89011a1a2bcba0102216a48540a2c700f00dab4760149c442e0ce0ed5e378c601f23b0642ccc306e0e6230ea3640341b43e1db7cefa1f4bea7d75287d408a1aa845f8b3000ff1fe8dc4442049dd6b12aac859c8e1a03e5538b30000f07e38174432e0406d0f84eade29d1662cc003fc7fa3c09f0961242055793b0012d1c08fc000ff1fe8991274804808e0e2764408593fe0a0773a455f0204a8f0702370003fb7f8ff40886812c2481582e06036c6e0fc6947d10001a,
  0x870ea699841fe66a7b1177fd3f1dc47d86e168003fc7fa26841d7c0821144908a35cd99b20864d74487794b55eac078133578530003fc7fa2404693e0a607440899b46d34143a4858218448333f07c04526ba243bd57ab01e053499abc27c001fe3fd11b3aa1f081810ebdd73adb226ada693e000fedfe89010a7d00682311c0a8189a311c001fe3fd120236940539cd6b2d79870d61b14408e0b24f9a4b1809a6bd3894c9bd0b0448336413484599a3388b821c3a3153cc470007fa260a6366094530003fc7fa262be04108a24845b6685822419a2f35e001fe3fd11a9b4d788109a9c5fb9d927c97c204f07490b04483345c8bc4593e000fedfebf5120115fb3663b30b1359d9000ff1fe89844567c4904108a22db342c1120cd17a71000ff1fe89011b3a8e488127c8d04508b3b27fd2fa6c1e03b557a6d000ff1fe881564ac4a58c35969b0000dc74497c003fd120115b20409b8edccb9d9000ff145d9f,
  0xa922644232b0940f9d2b650200e4da811000fedfe3fd0b42581582e1b74a19b82a063492d13038d40340834a3c61b02d0007f6ff1fe868af2e804b092102216a4d5a0a2e680681e3887201483342ec61849bc1f60d51d85a11d4e4371863a822845ab155c3b42d0004455a89dc082624e94888e000ff1fe8980da1693d275118168003fc7fa260360734442060613b81428c79a936f22fc4aab60b4001fdbfc7fa1402781112c2485982b05c0c06d88e0b4d29001f403424107d280bf490f19da020044003fc7fa14cf6896124194361e10b2a244c88610823426b3265812848000b2ad942008d000fec0681e74a1342d02a06268c2d0007f8ff44808da5014cf6da930e7603586c5101649f349132d34a642c6cc118252229bc1682d0007f8ff44808d1060cca62229bc168430893f08f84526ba243bd57ab01e053499abc298001fe3fd120234418640b41600e8013d69c1b33a40d01500d47f3fe7e0d714a,
  0x876ce5888a8726344a9b646e50c7e4b41a64b8710e1167114678950011e62c8b396a3bc660cf5c634c003fb7f8ff4328661212201001e01a0504b3bf256394970e212e14c4c095685694bf8b31e03085794370b15d2913c2c6581698950012d56b2d71aa34cafa4916600111381286260002b8278aec610af2868922bc354a233c689605a0254003fc7fb1644b0921023e49e0ef58cabc78090000ff1fe89911824c4d82501e0080409650aa251959faec8d91a05e0de18c1a83c74873a1d4d7050620cd1173493c65c4d911c001fdbfc05b076bd1a938814c198fb6c6e96020990460400f87143c0c8345073767900988b000ff1fe89a07cccaac092746cc04327d0e67c82fa2411542a890f90d0001fdbfc7fa15028d5a12c248e25840660a5b1ba542e2641181003f076af54e6ca77c36a1c3b60f809d446528881907362a168003fc7fa7ac4b01181d03c2d0570a5034e71cdaaf4d24080d0dacb9969f4,
  0x15e00280adb86a35c66a4112a001fe833068239a682812a24059846448184663a43122226919b998240003fc7fad0a598961244cd44859748220fc09008c541123851982bc779493106248790a086b9127a50174334b1ad51200021ac399fa34528a462c0330003fd8790e8cd9899982bc003fc7fac784b0921c2b144c0007f8ff43328512cd9021cb1b670e44518d120394710989fa330780af286e151ba534a24f0679632c0b4c4800096ab956b0cf1980022c89046e3e4a1b811a6240003fb7f8ff44a8921661181aa2464c6da6908810c66c919f819847c450d5a3a4ac70ab81deb04a82f02e65d133095000ff1fed1212c24840d461de541578d5000ff1fe8cca8420499ab5a8c330004cd96e4d4660007f8ff44d36412410dae9be9628d42cc39748634c7403494940c11602a8330b13fe76eee1dcafb87e5d9b70b3000ff1fecb31244cd44859748220fc09508a0d51ba32114254003fb7f8ff44b364,
  0xc7121a9022285f9ff3b777138ddcc8786866d331734b6d9c6d4c64c810c6d0007f8ff49e835586324a7c3c9e4668cd98972a324003fc7fa2584938758a2fc798007f8ff441020748258490881667e25995070a3bd578981148dc1a8cc344c659018921e42870cbd5be57c7700019833c000984640d44c0008582181ab1b166001fe3fd12c249b204343c8d42c88a15e11d1242732c66e4fc342502bc003fc7fae90490881667e259cb115e89213a373366801ec7e15e000a18af9692d5630ee1f50e4798b831b4052511519e910578007f8ff440096124e14778b7278abe30cb21f40025b03307b1847700010c2cd8d83d166001fdbfc7fa3b84b092103022052a71e050d57ac95830b0958af000ff1fe89911824c4d896aec8d2cf86115e128470d1708544a838711c001fe3fdaee25857a3686a3448ab842a2e1c780f318b405208cf19ab98578007f8ff4728fa81025840ab6280344003fd31243cbea44,
  0x3cd0e2761582b2bd9811773329a0110002204289211f5ec530003fc7fa23d919b61242281a03246f0110f23010d37a19cdf3426748c90231d3826513526453d5c0c90007600801f83e9f8440af1dc1650f0431928463083515e000f71e19de1b0770000860c9089b606a324003fc7fa69aa49ba62f398490340656943c35e682164578007f8ff44609b3fa258480007f8ff44101eb52258493a53b01b04808e69a0a05784a08a890308ee192220599f8966541c28ef55e2604523706a5309f18811c001fe3fd192258a815170e324003fb7f8ff659b869bd518970c91145301a9a5636368be9891ff33921bfe76f0d0afbb83210b9b3996192001fe8fa01e4f82198935c42927a502c033522a432b8530000fa4563e8003fd86b3c88a90222810ddbc3043d09a1a19b27c001fec3c9e463e7617d1f4001fe3fd0027e8748f3192c6c6d1891fe5f6672437fcede1a15c770674c82f9774ef1dd8c9000ff412020,
  0x6a63c64b851d23bd62aaf1144a91bcd233445c8f99b3390d61c98e130001fe90a3125bcce0007f8ff4a8135124e19608ef31e001fe3fd30ec80491882146247f98a76e10e5c43c33447ccd96f294541cab861df5196089e314001fdbfc7fa3fc4b092102ff9c2bb81dedfd57b928704b84f0ba5d4ba4b796f00093d280d72c0614accb32a04cd6c2d4168628000cf30e001fe3fd1042cc4b092966541c28f91deabc710981148dc1a8fa6326889e0e958c308c397d31290caf95c47e260004be9fa9452195930e001fe3fd9e43e8c40fa0000400fc1f308c5cd31bab4a0d0191e143e164c20007f8ff42289644818030b4c3c23b8441848c26881a984000ff1fe8c91240f81ab1e640228b10220680c918184000fedfe3fd10418c3083e0480801401000800a59b6312c248f71a22a03c81a0cc70b2d1631883122e89e0b6878abccd19b25ce54b10007f8ff4664de045348880ff3126688b924336ff8a63b8,
  0x8082640f01003e1c4e79c743e17c1935a0d0058003fb7f8ff42785a62d3904b09211743c299edaf41941788e02605c0b3176526aad28410860c942a22132181d127e0515600b0007f8ff4228961248884c01003e240fe08a02c9f844022b4aa147d0358a48440b000900d688c84a37c10dd11271f40d1159904ba488b9a5b23c5887f907220be2679141f4001b8c35228588003a41f43fc8391042099e3f17a1f40021ac392285a12a0fa00132e77859044001fe3fd0c21800b4ef12c2484434c3ee6281ac5207cc7c7d1620640880b0009008dcd091933261267c3520e6280018531c4097b984000ff1feba53b02584904a0c2180fc34637c22021cef69c264460284640d4d203497033e6b98833445e6ccf1130001fe3fd11c2bc4b18474ad0ad23a308a12911061130d3a77828034264461e637c8c8218353480d25c0cf9ae620cd1179b33c4470007f6ff1fe8881362083085e3f2258490283f02601a18a,
  0x2c4041d2b4d2df5f02288a0b4d984442c0666ae1c98d31d00d251822a8edccb8fa3366823f154000ff1fe9883123fcce3b78fc65cd09a04c63e8ca9ab000ff66619b338001fe3fd135378b7b6674622216033199348c499b9985bc001d84220402016231e001fe3fd134d30490982ded950884a0c233cd7189034e90444d245c668cd88a1f4354c50007f8ff420162124041d29d8094184679ae312069d20889a48b8cd19b1143e86a96f0011b8da96200013026b65244001fe3fd086844493650c2134250cc3123fddb88b130e90444d23f0668cd9242203e9c595029b06dca898000fec9792e72a3e8003fc7fb3500f8921107e04c0003c47840f88e000fedfe3fd21404c0d3a43c334a7a19a33647e5c16f2a0529c3395a8c4bc458007f8ff6ad0089d0006c289612503dd1da511a1341132996010d112110c016800013034d08dd010044001fe57902d03a0785aab543d829ce9c8c58e241d1f60e9b1ba5,
  0x640428cd19b23e48d3119421e62666022000ff21c98e31a928b018260443c003fc7fb1f8d01a190e98c921953106248510f604924b010a0010e5b818e248001fe3fdb5225849022652088003fc7fa258493666ba1648f0007f8ff44d16f2a82480680e698e8c22cde11610c2016219c04044ba54fc8b82508a9a4330cd19b3123ea8914b292e5467000748c982cccb19c001fe3fd42301049061094e921d4d21133d07f98933445ccd8fa1168b845512a8c540a6c1b72a22c0008b97079678cec19c564923022e8628c791e2ec788458007f8ff66c0961242055a41b55eba85b18f00062986c8790a684c500023d201309a1314001fdbfc7fa668c406f09a0b9f981e02007c9214c010e2c4b0927486e90015029a26cc4c1b72a490000600d8fcc043a142f61508a7e0a810044b0d6b204c379e52de001fe3fd13463c300612a8d95d136408a128664de3126284c1ae034e90444d2338550003fc7fa26821840,
  0x24688a1d0289ae620d219a22f3c65c4d9046001fe3fd24808c2d04509488869843422e8a1d060878620c499a3362607d4b329a541cac1b046001fe3fd35c2480981a1a63f044cde91d3493f22e33466cc388a3123547d0d3000e91930610808447e0007f8ff4255b3b0a2484504f5128dc3784044a845d143a1ab0f0c418933466c7d0d3000e95b281003e10c201ac36c04c2d0007f8ff42d09612568ed482302e1b1d2b4d6c80a02184064c6d9aea35110228fc0d38580cd9010a33466c8fc2a32843cc499c0460011bcb32865365a0fc58d2e4a5b19a3aaf45b9492a90e65918d1a634c003fc7fa620c4ad75ce564aa0009753f61ccbb2fe6356b14b0000125e1242460cc920007f8ff5d0896132488111242460cc251a301a0398eb3210c0880008d19ce943601f9cec542c9240006c4e280e246001d2a1f03e1658a8ce000ff1fe89a19c2491159f08a1041106c6c8e8c8f04001a08c430893f0c6591033,
  0x214794213281fc6207f907221129ff3b7420604823b8206654cea5e2364697f023000ff08bbf33166088fa461fc410c03fe76eee0f49592b10c92d11b32464d808fe000ff1fe99a32adac8f8007f8ff5f9c4a3023f8823fe76eee08199a32a6752f30023645c003fc7fa23c4409a0b20380690f69c564ac06c48f0c9b7b414b46648191b234bf881800772da4878007f8ff47e22b3103fcbec4a7fcedc823b8772da1b491b32a964850007f834c8244a48c6087e0004a8944b50d3000ff1fe9c512c125d1b3263a17c43285130001fdbfc7fa08c2604d0574a04b4ad74a0a84c8109e87f42288a08a0020704f0b4001fdbfc7fa36e941ed1240a8389a66bc1242139f456210228007f6ff1fe85381e13c2a1ed12c248328220540c6d100d01c08d8a9c50b212024a896642667a0220001349109074a040118000440101184c09b010110007f8ff4118961242644609b50ad8d44a364688cad2059094118203a4,
  0x160444b88f0455e40b0520ae14206c8190503c0680e0260b60eb0438840c19ba5020240e5d510ee004003fb7f8ff4410987c47b83f01374a040483037389f81490311483e893e3a8cf907a0f27caaadf30b753004c003fb1c04aa3b28d13e40c003fc7fafcc7f8920961282320f9f6881cf8350de40c7f27d06822193233026228df346a3a8dc21884744de875a3a1e439d4db8017c04c003fc7fac0dcd092020211a31fe02640c003fc7fa6a84b034ab0cc93f09b1fe001fe3fd0ee1d8e59d012c11408339746e942584a08c83ce20351fc9f87108844610c4c1be64c0504c0007f8264462321fc001fe3fd4fc2584908869c1bd41345114354710007f8110df8133fc266ad8848aae1aa3098000380708e252e114003fc7fa620c5a4a4a6414118007f60ac170301b608e078220a0088003fb7f8ff50789612414a9402a063492d100d01c26026823098115d2cad0d60404ccf43b4698feb0346204c2488a,
  0x2d1d0f28071302827302a34c04cd104b09a038dc807000fec50065060488d69b901c280003fb62d6601503135412425cc39832fe6136b140001fdbfc7fa0e01d02d05cc58df31012d65c1506598613c2ccc197f308d54160966c0073130888458935f45618272b4e222219a58221c64b0984c0708298640f22a2e15630b7934365c8ae8322565c6098000ff1fe880a24258495461e454155aaf16c088003fb0cd398150310260b8181a60933ec2e07b39e058001aa620124098007f6e940f8070b01a641d9850ad681708d0813a0328724620a84439a690210038007f74881503100e6990904902289a7d83000e001fdbfc7fa195b2896890138dc8309060fe619be9852fe6085936d65624ba40bf3e9c834c20002ddb8a002262e800110013fdc22a91e4044003fc7fb448408eba8caac7900b000fec2985405c6a9058490b26f9884c29821965fcc36ca11189c4985ae428913800e001fdbfd01001c0085a,
  0x3ee94500000fc19450011018039d2d9a87612e39b178e417c0880002212cdbb173741083604e6bea14304716a804400402424d95d29e5b0a13824011374044003fd11efccd6cc5991614070540a66e58a04ea8084423a2b6bf11a4ccfd6da46cb9a5e140001fe3fd6216284b0480920329700eb348b59843b35a21223447ac51c03f0007f601c5007ea0c7702b0550b1660173036160a8038007f61482b85038e72e9a3d201c1de278f4a6a7927402e60ac429d03a072849b2d410fc1a81ad990fc001fd8563bd55c3e27e1e8c0d850291e8001fd8f4052c381d0396ca3d0003fb7f8ff5cd1aa406206bf8357a68ddea0847aae7eab0396ca3d000098a0c1482b8503a54d2ab9cb01c6fc3bd8a0fac169d016a242800005c0ac1ece7898000fec2985400e14828534907194e7ce80ee0b8f21bf62082c1d039a754480b2126cb5043f06a07d664038007f8ff43d874b06206a90be16c4c555a8e1ce058003fb,
  0x16506c632971640014ca8e14a294000e01c637d470f400154a8913f1b2001fdbfc7fb20641572a6a258491b83f80b8039bf4160ca9d3cea24281881e40740e5093658a20d43521b158001fe3fd1041dc3b0964f4d313f3cf1ea221e8d1651ca50560a9558280003fb0a814c088520a14d241c658860b8dfa0b0654e9e7512140c40f203a072849b2c5106a1a90d811000ff1fe8820ca1dd3f0964f4d30443cf1eaf468b28e5282b054aac140001fdbfc7fb1d0f28960220b81844335a0c4071b909a1389123195a194350721127b1a434e0b144042276022001fdbfc7fac5acc0960540c427859022280328d96ca849d283909d1480fcc297f306619be434c4c2fc2d74744a249387200440003807530a5fcc1986364df4a885ae4289139a8c364003fb7f8ff4d841612c0398984e74488d15a110c1395b234e222219a58221be38c96130980e10640f22a2e15630b7934365c8ae8322565c60d9000c40f603a
]

private def stream3_1 : List Nat := [
  0xb0038dc84d09c8c44407a61cc28f60490c81c994a0a084058003fc7fa1a43d896746d38248750e4e7d3c2841081e8003fb7f8ff429465a68258dc02e4166fd1353a06544aa30160f4e8c3483e73a8683a8726b0d32a4016000fcec180e1cf6285287517d5483d0000f41f42a4013bc0382e0007f6ff1fe85d0b61702801212c7b0ee80e03f4b82a0640a7276cd4749cc160152260921219822d10958898013026001fd82e0606b42c0007f8ff44b89a026fce5e1ed44c794490df1c61242405845aca58b87e94a212235a5075420512a91e305dffb5808404c003fb7f8ff440011150258491dc3ba1582a8588221a69ac74b300ba9644335b4481500ea8c814dc84009a489d28721e402ea5aab660abc9e811000ff1fe8820a415c280961254d2278ac0ad006ab80e1e86fcef5120f839ea327e1642203bba3698d16bf8f50ded7d470440782a1932ac1d62a0003fc7fa39c4b092102aac550b655e39c000a5,
  0x7fa2644984a074259994914681118907a000fec1a02906670c380000ae61acf9c402ce85ab00283a0e8d4d4e0e0074003fb0540b02420402c001fe3fd12604c4b20065c0680b0110a0a042cd8a0b6761a5804026001fe0930ae61940d9f0e27101f049094e84de00402875c0b0007f824c069d50261402da813b0e95a586ea4967dab1c407404c003fb7f824c0885730ca06cf87138804d9682a05812102013000fedfe093043490012816ac6a438c1d0742c414a2302600240d3465a0440040100803806b3d12015c2832da6801c003fc7fa0640280903a2584941c3f88004508f00ef340885c0260582a8570a6774028007f6ff1fe882a6a258490160cc1e1a2ba30f41483b5348ca9e9a61b805c82e9d3cea24f3ea30f57a3459472941ce2a45a1d251e1a40b0007f76623a50605d4b02c48d0d2038150314106e4ef84009a1d4392312ae9e1050881094cc3d0007f6ff1fe9e412c2480b4db95d6601502e,
  0x74a2faad31138812eb403a74638c3606d3d89f82cd5842a11116c5aa8cad47a0007f8ff5099e312c0f41db3037e050718007f6ff04d0830580c4e20480940ea7a22d66483c425688a75195a8be000fedfe3fd0262585480e01a2c5973a5096129889c40622a40005b0ba7b0588007f6ff1fe89a1067540e8920b6cf1d2889152228c359f3881281d23b458d5d1b0840d8110ff9e3b1e050161d73641c43e5688b4e015a8bf16ca75598b0152001fd829054c44560007f6ff1fe89a1062a04922c4771ec421ff6560681d0a905812183d4dad078e890143ae1f1d24535602fc5b29d5662c054800ab485ec79a90775a03654d0d7448225691520002304a47a8a8420a800016c2e9ee0fc000ec1d50b6074003fc7fad2c4907d0b6804f601a026001fe3fd1322304980712c0400988f1375c40e8505025482ca830d87b0ea80e00e001fdbfc12607640d344027f99781a02875c0687a3880bed9843624074003fc,
  0x20e001fdbfc7fa15c4b08120e1dc3b34c7469e82584a38671016c4f4044401a90a10c2122ab2b56a23ea3111000fec708e025ca5d4709c220001fe3fd65a24847a0164a050850007f67b03e07d4fc415871c405e41c003fb7f8ff41d081405559e9bd57a8414003fc7fae944b07d3d81e1d1b4e1ea3d1d0b111582244355b07ed3d3986d40a0d84541d4560fc003fb062124e20f50001d82bd5ba68cbc7a0000a02a69200400556a009d53886a40805b066e94548007f6ff1fe9dd158258490100262a4478f43aa0742dba56782247a82c0635e4d8b07094122b422da9a210f1905014d182c871500e8845562152001fe0842001f2b8ba41151568954620a001fe3fd744258490146c8d1839859748a002388a6be4000055a6235a0e21a90960e87ad4d3c684c1da1537e1c40a34d1ea001fe3fd07a2590986c0d6d5da688a15b4482cd6942a1107a8007f8ff4718960d8e8c718007f8ff40700d026258408b1,
  0x3880e90306c0f0814ec1e30766fd0a8140e275c368007f60b018a023880e8418000f8e96ad07d0f07107186d0da001fd82c0626cc3e0007f8ff588d5a742258495683661f03687150422a8911110681998c1d0da001fe09a10644474b53a94210430c3196acc418007f60d6d403605284c1cbd845759c43111000ff1fed3412c24988d5a7435a0d987c0da8201a83d076d4d98a3b10c2b4478e3000ff1fe89a10756ceba834f42485688a10823e891ff9883bd572b018a1f0003fb7f8ff40680e7a40104b0921020fc081de0b87743e27e0af4d2279c41c6849b2bd307b075ea1b5370e71ea829114c1082d127ac5148387769805005a0011e0fc000b2533068838001be38146a8e13e4140004a0740cd031050ee38c003fb07e1c07182c062808e203a07e001fdbfc7fa446ad31112c775d09c40975a01d32e40c80847bd320e38c3c0e3000ff04d0833d841c3e07d0e756d3f552664f52273d516a2d9eb29a,
  0x23ee5a18bb92f43752e06d000ff4c497d99c90e1a15f24e6412036a2122a4004ef0d8a142a0ff0e05441aa296fa3ad4d09c18f17e1a9143025f96906d000ff1fec044382584903c06aca42a0007f82644609b07e1440200e6962c4288007f8ff40e9d512c2482998650255c2c86c506144003fc7fa2304d81e03e0404b1fd07e001fe3fd0a815828896aae01c5483f3a4755eb8100da1de068570ec00a9a1d84f475c3e8a414c71025033074818038007f6ff1fe82d05e25907a180688181a90a10c21051a83114298003fc7fa1fc7a32f12c2114188a146710d9d55a243a6620a46c8d98a294f566290003fc7fa4d4a3092102a3559aae148290003fb7f8ff41682f12c83eaad121d331051a067467807808fa5628c003fc7fa4d4a528e1242054b8a6146ac0518007f6ff1fe86d12c24a92002903568e21a90520cd83a1774b0743e8786620a18983206eca9110140dc6f1ae8350da0005606d106c46ad04b,
  0x4b803c003fc7fa07c0f01035a6e44b09206e89030061746d32778351102f8d28143ee7d84522946e2105f0007f8ff419034124d791e3654390ce6f0c99be6740a4e137c2f8003fc7fa1745885b0240680f896124c40f69e43f014c370711102f84615250617c090007f8ff45f0961242b2914744021207a87c45ae8a2e03a88c2122385f500229afd6208f1c10c0be0014901450f7450745f0000a21b40200e01b3905646d16214cee810696e945f06d0002c4578007f67542d86d3b0cf1d285311074857831ab41b4003fb7f8ff4e20960940cc1d1a9a1e00816048696c1d16d688b711c420af3aed9036342200052b11e5114165400af000ff1fe8820e21ac4920e9500ee8435528822959aaea562f0578007f6ff1fe81f03c0404b0923a4196318534fd1b58a088a480081682f15e7f4d69b90282281b80b4444b895a9b0da1bdcf2890860ca6f22b6ca6a8a88351530d48a1023025f92a3fe76e57cb43b8,
  0x1141a0980e153e4b4512180c216554aa33ca3b454800a57448a1d460d0001fdb16ab543c013143890741d1a974ad95b182902007c0f0713bc8783083244805c1186807c3958bd0a0be08c001bba0e050f2023000ff1fe9b212c0d998017000fec29c6d6287b69200205a0bc328be69ae941407002e03c308594488782080f000ff1feb1312c11d11060152128d803518e38c11b4e1b4050df04401e8a51388a01e001fe81e684c6c6d1892fb33921c342be430941905f45d08e2651b4001fe3fd1122cc491f802838c003fc46e8c8450c7000c5c120a9000ff1fe9b991a24823a240c21800b9a69de0d4444613f00500b8007f80901a8174648dc450170013780b817000ff1fe896124d9021a3543d09ccb19b93f0d094024000ff01a84a05000a3081402e6f8dc84401ec691488a02e001fe3fd152210318640300541200f028008d409286a7dc0f114204454bf1813b0951ff3b786057ddc43484aee4cd970,
  0x2e4dc52f11d01e001fdbfc7fa1404b0920da0280200e01b392368ac8e82bc188f50a67118b9dd09017c082852a478dd2cf4660050803460e2028003fb7f8ff4090961240284c88c1360fd44b4b50b2b5d2859a4817d418533db5e81682fb6767ebe0fe086c481434e0e0e9068b842a2e1c640c118a542d582301e4f89a12b89c028003fd3125f52224321808c0009586a5708a25401e001fdbfc7fa03c118f512c0a816031a486c58a1dd090041169b3696210434460742a4051b21fe428980e11b4444510730dc185b22a33ca2d40d29c6901ac050004461c4f28e32220022a8be214001fe3fd430258490610b28d911b4611438c0a5123c63bc35d521fe001fd9301c23694f0a21daaa4718007f8ff46589a346248fc321014051a105f6c81c5aeca8076369930be8aa028003fb2603854f8da000ff1fe88288e26a380be29051e2d5085668d86588a8b232c003fc7fb51840ab517c001fdbfc7fa11c4b236,
  0x2ba600a9bb7860dd5b819b234001fe1813165f968917000450bf1155b242c001662cae3dba1721fe0006885f2000407fba50da1e0688007f8ff4e50961240507f81e0167f045100000ff1feba51241e1951e4aa41c4b70ff000ff1fe9cf12c24840b640e28794113b114aad594b45522e8688000dc1850f3130642b4003fc7fa755839c712c24aaa01017ccc5d287812ad903587150422a2c8e91f35284a80006d6c1124120ea2b44a8007f60a816031a483d505a0c3890002bd2a09077504810024e943e07801c0344a9ec02c1ca901e51c6cc436812000fedfe3fd0be1f0ab8962a53d19822d462cca2349988e310369301c236a380e05382e45a8836e24808eaec5e05c44a80020c42d6f083000ff1fed5212c204768ef568ad6a28c554a1b4003fb7f8ff44103808f492c208312c7a82f9522ae8b67a4461092651b08a0d09a8980e11b401d4e12d1442d50c2a30e4e8807a4848c418090002bc92db9106,
  0x142a794945f0e5010558322847001f01530245124015000ff1fe88002a2204d3ec030050dfab6806600af0e55c7100b299b324e59300dd02a001fe0801182284409a0f01d03e87b7d80600a01556c920f21090e493908a6f2da5b0292e162c60c72ae3840054003fc1a35605583e1bc9208491449c5b4b62e1498608558007f8ff4ae98030257970c03304dd1b98dd2e466d300de00045e018d41feb69719831a20019881f03c2b40ba2212e001fd82815a8901b0371a2c4c960e52544ad4f8a2142a48101cf52a3c0100007f8ff42f8202ae549478961242d45cac553c22838a788082184245f6640784b9ca0283acfb90b8063507fada5c660c100002ba600af2e42cadd1b99722f2659760d4000ff1fe91c040248fb91780625c7fada5c660c4b8007fa574c011a2bc25c3007b0f0ef6042e320c352a92e05c2dd1b98a11845c86f2ed12e001fe3fd0286f04953958045e018832343fd6d2e3306470003fd,
  0x12a1285f27e3865404415156c028003fc1322307f5b306a0f108895000fec6f8e025ca381000002a08287d5a0747100a8007f6ff1fe8520af204e731412d1a28e44f05a1d83b81041e082aa8be0fa9e853095087624df870028830ff04aab62119610a040001fe3fda9e88c4b0921021bc3ab6468c541bfab41de254003fc7fa2307f0966ae0d4100007f6ff1fe8150ae258490528d073a40d1c6281d83bc4f05a04107ba565f5544cd5b0fa9e84a88401a2903a897086caac48140406f40a800a9e88c4b8007f8ff597b1712c2484203506c6f40a32a08688c3aa831462284a8007f8ff4eb89601ad303e8007f8ff41e83517c258409c36af1b0450c118aac4100007f6ff1fed229c966287d5a12c2480141d3886a4148151322304d952a408e11e59030c1a81f032448c48ad028664054003fb7f8ff44a89712c0a0100ad3668c51201003c220ef1cb3fa17c451574ec400e512c2543940a28f53e2d45c8a2,
  0x45a1802fa2350a2127a2361141a09812f55250d513861d62d8472a40b2290003fc7fb28a46d2224824808004004d35d29b00501c0253130c21651128968c1061601423c7882f8a4000ff1fe8a31242644628769216402002a486c11a36306613662b130860a0d20a3000ff1fe92212c2485101c91b4880834d050c4c2cb445100502f9e2146001fdbfc7fa0a818d242462582484845b31dd14690be0700a1b93c60400e0004236b80200ea4470c240a2000fedfe3fd81e258013111580c69a0576922649112309212116cc77453d23485f038051991e303c25c003fb7f8ff44781512c488918490908b506ba26ca1802fa2350b3d0422361141a06f930a6e50d513861d678c0801f03c6e82b8007f82641fb4b02a001fe3fd0a41402bd57b5d1ac4b46801c034080760ee19a3d3a374a130251c3024001fdbfc7fae804b08111e0280901590703c29802b30c50f6c4f0a40b43b0770cc041d29d804003407317,
  0x9c001fe3fda662f840bf6148fe077bf9a8aaa0568007f8ff44b092102abd570c5148001fe3fd1041ac418961246c49180e01a1342733174a8c42d878110d38308722ae795410e31154493b0e91de212a52ae1862700004909020c2d87840c20c001e374b4442681443079c39083000ff1fe9ed61c258248481488b43886e62488db205f2ae2127a00f74a20c388007f6ff1fe84d12c8611b08a0d04c06d12f1c2a705c89c1422d62f8a615657807a4b336608c1b9501e0012424620c2ac003fc7fa2683e23112403806c47162cc8620420da8d441883000fedfe3fd260368978e111423c17014552d014e0b913828476c5f14c20d241805c6595ca99b3246592f0830005ecbc2f293c298001e50347b0308e3aa41b45f0ed66228c5200028e535530a3000ff1fe85312c248f68660ca25c5188f1482640a83f136a154480474b6942c9b009a129b3097000fedfe3fd244258510a40540c491849090e89b2365,
  0x134139a9a0d10c0f5b30570c21a5cea080240c0090008ea7940a057000ff04d0600bed080914d0608201ecf46a48291b08428622954d370d0274270007f8ff44d4780613d1a920a46c2144208a0d00c0003fc7fa2644d04008624903b5046a50c428841154ac1800070cdf875812000ff04d55b3b003806b3201e001fdbfc7fa0284902b05c0c0090976154a1078100540c69200f133481a4a0169623c0d0b12a47f82f86a0288198904909848c050007f8ff40784e12c15c919b161c13406ba56941e0078007f8ff42484812c8b6350830d615c003fc7fa1384b0490908b5b23128d51a43607802878c270007f8ff4919b161c2589100d0f0d28270007f8ff44787112c270270490908b5b23120d81803c15744678dd28849e82a40a0573ce7380780f000fedfe3fd05d131d81233622584900109c1349100e01ac484ba310b61e0e7b0a110d4906b4e0c2828213f5654050ff08415a4c0978e11beaa548141,
  0x661290309c000ff1fe84007c259b209d000ff1fe84c09a258493a26c827047a886941a406a133600f84e0001381a4f2a150280c8213274140f8309b0ab20344e0007f8ff4030024274884b0921020f9381b00aa03806d2d69c2f8308a402413905328084270003fb1be4be9b29512e000730eda6e138003fb0800aa98032004cc45f1c11483bc768e6526048003fd74ad34910570241241981640d4f41834b11e138060007f6ff1fe81001807838b9c12c24840c8d8d6130269221140a8293527448c43db6469477c478880c202d050693ca21699d0317c210778f2702abca700b000fec9812f552a8c768850007690280ba5a02c003fd0cc194910570e2e95a683309404a9a0480a48340e34b09c23c4180002007cdc87100070cd800e0ae001fe3fd0661284b0120a41dcec3a301a048003fc7fae844b09201e0484783041ad4d4403d8d21a586814024001fe3fd0be1804b1e20291a5142771140c0003fc,
  0x8df150c1a5a32464dcc07f000ff1fed12124206a5ab0148048003fc7fa034f2896124051af3300841247e1882aa5f6253fe76e411dc3b921eda0cd195236978060007f6ff1fe80b12c204060784f425e35d34404049e709c79e1a5e8d161523a070d370ea1fc268330ae02c003fc7fa1fc7a32f12c2114188a5634485807f000a4147a8d1542a4003fc7fa1fd070961240c9442820ae23c4509d0668e0de8f41082729e0bea242905b0bf558270003fc7fa7984b014698270003fc7fa1fc4e4e674356c4b2700d203042213080275b20573601341900da5ed283a88f024048003fc7fa854f28960640682b87013a6f40a3a269810c06b08138001fdbfc7fa1484e0961240a818a060926c42b80e01a13026b4a6988c44788869c18505042654050ff3271082a43489709c2f852097000ff1fe88512c24a99a821142a4003fc7fa6e1d08961242104309c0ae275098693caa210a81a11ec980a3a269810c069b3,
  0x17c258408c1184ad8060007f6ff1fe82b05c258490830161ac3b00c0f005102a060800fa968573601340700d462d284788817cd3839075504794ab88a4ec2101852b6623c80580017d448520ef060001fd82a742c2d09810080050268330ae050003fc7fa8c5988921120c0195136548540a0723c2050003fc7fa2682b89207cd99d1a360e41d40688a3caa20d988f8f02f93b5121083bc52030000fee7f0300180a98581074a13419857018001fdbfc7fa26902a0240c1001f4f40ae6c02680e01ae95a534e02023c3906167d234ed08a0629d80600c000fedfe3fd134130491e274a1342b833094815015050808b688cf4108050182363ce2283901274837c97c7801ca51490583ee2b8508c094911e8c2e08df150559834b4574b89927320c0003fb7f8ff40807135b23635b9c3b41302682a062180452310fe9dd3b08f098001fdbfc7fb11c4d084018248390121be4c097aa95282b85d8a1180b228c2e0,
  0x25818c2683405a0e89682501a07a5e002a4876142896708c109585e2a315db0b87985258784983f4e4c9080b000fedfe3fd1267edd08960320681603115f188d8b4b5120542404903c1651db62648c54f605f0c00e821065b2a88c1d80a000ff1fe893aa677540896a48165b088f1365494185f00e001fdbfc7fa0140380a0aa13c2d5353da009e680b1322302652e0a41d83bd34020c51d002db6623c1f84365e1fc3820400a001fdbfc7fa0ac1746b1240411a32f0e080d02043020001fe3fd126d244b08f02a1e0332822a41a4260007f6ff1fe80b7411b44b09262823c290760ee0b418c4f0809e8080be0983d1d2b2f0cc2105200c1155f1412836ae1bc34a096aa1381f03537e15c1900b00020c260664040d019857098001fe3fd0fe258430848aa030452364660d441800a5c1c10604606a31c3f8007f8ff44127e3b02584400e01ae8c25150386ad8a884c000fec6f92e51ca504f040000ff1fed2b,
  0xb608f11c06415e1741dd87445426a9042b40d982f80b000fec0682d074898080007f8ff5190961248d01e03b364c481acad46c1902122201a001fe0930b6195b1a8950a1642f80b6240347f23407802c003fb0720e016d1f444036614c104a110080359f069c0c80d000ff1fe89374825a84b667080d4a813946f411c38f3584b14cf1981e22d579825000ff1fe8931202580d1fc042001fdbfc7fa2081a02d04a0864ac96004258d4b874e4546b938414f02072819178404c62cd59c4300c8004a093c6b8d619ab640c8007f8ff44983f12ce8e1391833f25cfd01a3f10a4c918c300bf4080007f8ff41a07012c2480d3663f9425c21502664e5c3aba584b147b8c216a034bec5e3124316c00d0011148b1154ac580acad401a001fdbfc7fa24c4102905e12e488960740e1b33a39833091200d0167ea2749656d311579401d50a613901318460cfb8901600284b842a3260931292429a0068007f6ff1fe8e5,
  0x8d02581281f04c8914208809a1182385f6cc1300053f0635682801a03e0982d84c09a1202400004c09da6cad0a00002485d09813000331a76134003fb7f8ff44500242e25849029345631122370760d594b5c856130000740be55c248000700e9872264428dc3703b43a120003fc7fa2c4ef0925121641880003407e1d825000fedfe3fd1180844d80b04a0b04b4830a67201702d0700e91320b448198328340e0184305096cce10a8133272a587980b000ff1fea3235a258490354688dad38424188243002e000ff1fe9c76ac9fc4b09207017d40a245061bc160000ad004158007f8ff449b634782584085ca4ad841d83c11e26c1f8219286d0128350a61911204106e82d1b5872760a958408588aa45a025000ff1fe93a26220556aac524328150007f824d40d1b4fec4835025000fedd0b3d0540c600019000fedfe3fd12614027c0112c01c2980a0134900136111e26c1f8210a32500580d0200b6c33a5,
  0x4488dc309de04c09426d861100d5b320c068148003fc7fa0e0269b312c24a92a3ca760a01b836a180ed89b640e4148003fc7fa142768923bc0e14486f448120003fb7f8ff429c8312c248240510c81981e87b448a10168380d2c3e92a3c07d431d183d000ff1fea851241a5448510001903307b448a101e86944c8742083d000fec24002012720282856c617c383044180b4231a246e0d4240007f8ff433064004025b09c812c2498722450817c1e8380734951e40707ce8e45c140d4120001ad06e0d8389b94180981984d07a001fdbfc7fa13c4b09209014c2605050b2b5b1a890e16902cd8a0480b41c03a98ac551223797f30e614c106ae8db201e07926da6c2724b2ce499392792487cb90340221630c85dd0ec76af12ea4a177824000ff1fe9a212c0918a83744831c1aba36c80781e03d69b2fe6142a93e5dcba92892123c120007f6ff1fe82f12c6e41ba2418e0d4123a3048001fe3fd0b62bc2e864,
  0x1282444102d7b80098204c0ac1903322444c0e1ee839a4a8f1ef03eb0ef7c5f3e00a41edd1b6403c1341401862a7c4394418292b09d0ef16943561028000ff1fe8820780ec0430e3d1548490332740a898aab10ea48fb0f80dacc4290000a13b43804c000fec2784c05a1482307e04e118003fc7fb2b5428509da258495a50e00e81c28998ac3d124c1984148d3818698d340f052000ff1fe83512ce8db201e078d3613cb324a4e64993c1f2b08290007f8ff5190961248d01e03b8ba0d59201e08c07656a856c817c260000cc1f82602604a21c2681008c001fdbfc7fa2281203d12c71c290510f6154e5d3503c11816b040ac1783803806609512237246220308356cc090003fc7fb4ec269b3b60258493640508f18a8750e48928605e000c0cd68563720981284d1114242322446e1841aa1908c0002358c0eae05421430d32a90b4a308c001fe3fd0640d04923c0ac001fe3fdab54c42409609272c0f052,
  0xbc001fe08a1340a02a85ea6a1d1819ad0c60d81bca06c41c43dcaf050001fe3fd134890230920c0a21b106907c84c3a0007f8ff44d0340661c00307135a2482301a04c0da5023b6c4c3e5c0600f69de4e346a341c8318007f6ff04d04c05a178120790be1803d9cd4eee940c08604e07ac303606ecc82f0007f8269120460c0d88e583e03c6f01e8180bc0001d03808c13000531ab40a01301f07a1181c02474a1803c277514210140007f82691223d0c02113c8460000e81cb3107a001fe09a3bc185122770702184202451417c3c1ca438e940c01eb0c0d41bb32050001fe3fd3962580f3623660d8120007f6ff1feb6112c2484780b0480a13fa816ac1a43502d0914fc2483d67c078231de0ea8901c5253674ec1ab640160001302509a22016046000ff1fe85906225812a831100f4003fc7fa14c4904607a7229a82835a8c91a0350980c82120c448180140007f8ff4dc89604a8d84404c000fedfe3fd,
  0x70248d8a240c0185443623bc1b81ad8b44ca0c2d88a9382a0358344340a0003fb7f8268124830a71403a02d8001e03c88a0fe060e685f4f20a0431b30c60900048e0c60f657a260cc1fc003fc1341e43005f4489dce688410c0602f58603e07ad40376641e4003fc7fa2693cb6205024842086363618d9a8804c079a70720c34c9120790000e83822604c07c3306569a1e0003fc1353203a08a0ee9e5b10281082181a84a6c018c3306569b2700c0708c21d0003fc1341802fda84487341b81846d2383b8000e801ace4e80ec00a503040660d03830f0e20983306569a1d0000360941183b0007f8ff44c89a0516604905f0c001ad42774488ec420425146e4330659381d0003fc7fa2693cb621242181b2884481bc323a503e079a7028000fedfe09a38e0a19ab9c108218168630480e1120600c2a0c120007f8ff43a09650609030a240480002f85e3940603a0007f8ff40f81e12c7f43180074a0f5cf878,
  0xff1fe89a0e824857ba503c0ec41b625101e42c88991cc54f70180ca786020440728c11c83706a888439853164092bbb78b1098ce9994d22200042f2264392a8870001802fa1c44820e470183c21650fc051ec39289083000ff1fe88212c248d883e476cc821083000ff1fe83706c25999082000fedfe09a052008049a3076d883c83610c8a81d8007f8ff43005f12c24ad421c4760ec1d8007f8ff44b09269ca202c879000fedfe3fd1354fead09205085ec7b9c0534842f88a98b239443620d41641a836a4cd30ef46145542653ca63105f6142422100a0003fb7f8268140791141fcd9ba50b62c42e8260e962d4183d30c17c2f30eb5021014a2c050001fe09a03c18cf90860fe001fdbfc7fa2683c8920340980fb2ab0c0f5d2b310b61742222573e0a44222a4580d83c8007f8ff4ef0af12c2482c86174a87d4422403c17e02d141c80ec1e51202e3d83c80004c07dd283d0b68983a0007f8ff44d03a,
  0x6c0d42522461c19032c9c69a1c00c461122001fe3fd1342444989203e1fc0f0b11142501d88391a1c5b12880f20dc1a88910d239125954541a8193658f9376199353424644d89747b3ac418003086644d8007f8ff4490813eeb0076ab15943904b8007f8ff4eac631241940c27e6ca224770790b3695adb0c078250003fc7fafcdd29b312c2485885d0c806813224654cc41b4896c5690498007f6ff017cc812207c3f81e0e22bc45037449378499d58c61940c27e6ca224220ee43e1bc488007f8ff44d0610c12204958a510d381a86511221a475956ca8aa3e04426a21e1998e2046848c99d99453c992b81260000eba59101901b224122001fdbfc7fa268168921107563101d8c616c3281f0fe0780c27e114224410791dc892d286f618d6c1a83c664d941903a63a8f442088000ff04d0881141fc4603a0701e1131b144816c3286069ad880c03534e220003a50e82c4460001100e81c07847a8a842088,
  0x1622202984291d18ec30824481843034e084001fe3fd104259123a30c0244003fc7fa2680c093124244212240c0185d1d8a69cc54470651122185983280887d180391320d443902316615dba578b1098d089b084001fdbfc7fa248fb8302544ad5c0ef582b00790b7576264003fc7fa272768967462641b1b107c0e6ca9bb6ca1083521f0840002f8603c216651a1e138000728f9a2424c004ed3aa1953f4041120e4771c50b21110f891000ff1fe80216277818d3f12c248408610b28913721e0715ca51c0574a394478bea243c8618f95627d442088000fedfe3fd1340080308c74a6cc490240a616c5885da7e0681358b6540f598b0e73e0f022029108d642fc105060d845229106001fe02409e0a0298881062440f87f03c1c0451a61500900001d12224e470940b6195a6891000ff04d30f066129b122c0c02111228a08e2291b094000ff1fe81804c258588703c468cd3da406ad88498007f60be5048d,
  0x2249542e800498960b185b000ff1fe85912c078412240c0185a7059000fedfe3fd0520227203d74acc4e4081386c3c3d8560640dc3321e44872c3786967e7844504f08d44847cc429eab076059000fec7212a258a55478ec09e001fdbfc7fa268278421322482cc8e1360680fba5654cc42d85d88410c1e0443aa8cdac88a0bed981b2240c885c14c49453118424a7019298728420002bc44ba503c26c00002132001fe3fd10718c4109644818030b4e112000ef55310418512083000fedfe01804c00858ba50fe078450830b2c2814d210b2001fdbfc13414c4409c06c0d6d222434f3dc1483243e1666fc3369c6848c88910c26c4c859000fec0100435a68814802000c323003535a270003fc7fa6e8d307e12c0d0193a343f6902c9e1110001fdbfc1340bead1ad37214c1ba24106e8cd35a40647850f859106001fe09a06a008d2d950656910f8590d4d38448c9106001fdbfc1340b441cab0fe07c0f08a,
  0x184b09592a53ea54640c622f17d4a2532d2570b3adc0bc001fe09a0ea8901b05d3eae8c4205e0ba001fdd0955328c9d8f00e4ce04205e418a549505d0000e6475861120781eba538a1643a8374480e4003fc0300e40f07f956148450930ba71ce51cb0be0e4003fb7f8ff429804800258e69c80be185d1a245525047929517c4a82e8007f826ab90593bc7b02986511d2047705f10c9e8290007f8ff405b2774a6cc2c8960480d43aa2406e7141c85d0cd002418533aa7342fc8b7461a90f4ac1ec3925551227614845039000ff1fe9ca38e2584905f6c81a90f28211424e518f61c94482e8003bc7b033059000ff04d0558a082c2c81804c7343485f43c0c98a9bb38a1841e03e448d9035cac1ec3928908a3f47c44303e000ff1fec8eb0c2482c81a03eca81eba5663456210320788983d8663974242e861448aa65193b0d213c2c8007f6ff04d517434a0c1b069114a8c9f931a24a50960a188816c86916,
  0xa12aa49d8f0254a54178007f6ff040027a626f0f7c838c614c320668013ec6cc661ca4ac9509f142aa6220c0176a56d22766b20628c81e210449260270013396c15d71c64cb93706e44580f0007fa624bead81b034926818000fedfe09a0100624702f0ab4d4e41b906e890308603dcd380f3a566219822283606878450694260ca890e4254a514a89f1d8a3c0400029e4f1be8320002269881e906e94dc86406e890178007f60f8179b906e890045310a6190e43a50c2078290080001682ace4ae507c0453539a72005c8d0d21841f21e3dc10c1906b808c0c320080000f82ad3539ac10dc8690648781f000a6320e001b90640dd0f2240de190293a503c0f8003fb7f8ff44d02d1240f81c81a04c07ec58256556181eba56634541e442088175ac86c10342677b450d40e40006c0be754360007f8269b3036448190e3a8311417905b9a88d26653ca6a4cdc129c03252434b3b74102001fd82961c1ad9c084,
  0x1340d5ac86b0d2e899c34c1080307212b52aa51518f017a27e220370b717886827000ff1fe85f0f61804949c68c9d9125a80e54680f800800c0c0d0007f6ff1fe89a05a0e81c586124099121c70c2181419cb1154240321e6501b84220b6700d0353666b20d4030007f82680301f6cc0682583544ad6435b4d670210060e4102178d380600014c3c40004c001fdbfc13415407009390899058610c12e03c36650672c1a88aa128683486b744ce04200c1c84ac962a352aa50600bd8880dc2dc5e21a068003fb7f8ff41a04400c24905c00734c182a87330c1b8e5884115424063431c84b035aa353ea705a806000fedfe3fd0842481c89901162c1281a03e099953a5663454220430788cc450270aa1ece420b05e1843251743472c34d095464fc98d125284ac5d8bd13eaf6220846861ac1b96b2c89340400006e16d264eb2c656d6d83700045886ae506e001fe91230662525836000fedfe3fd4482581b3a3
]

private def stream3_2 : List Nat := [
  0x7f8ff44d53138ee704905501c0d04539f43cd1a8e8840821ecfab7b4483c03aabb57a8645c0ba294aa8070000e41a90a1ca06b4781a0007f8ff5d133812410c42328066000359ca4260d68f0610e48910f04101c001fdbfc7fa2680730373424813853108d0e32009094830d32360be1828488a06c890060e42564b9548f12860a43934d066620bea442ba3616e0090000bc19a4b2c2b70c0c0372ee58be033000578b6adc066001fe1823169281780082ed64148000cc195a6827000ff1feb9f124195943060860240003408e0240239a034c0d120840a61923234d0c01950639f094010003fb7f8068148340660b4e3a1773815445226a3a07e8482703e001fe3fd1347d4e589210807d9401f00014d130660cad34168007f8ff44d30a73871c4905511489a8e82743cca034884426ce13b0350e4181b302700007c1386105e8907213b0d0de442027000fedfe48c
]

private def stream3 : List Nat :=
  List.flatten [stream3_0, stream3_1, stream3_2]

private def exports3 : List (Nat × (Nat × Nat)) := [
  (819, 0x600000006, 0x100000000000000000000000000000000000000000000000),
  (958, 0x1000100100000000, 0x8000400000000),
  (498, 0x1002100600000000, 0x100000000000000000000000000000000000000000000000),
  (453, 0x200000000000000000000000000000000000000000000000040000000c000808, 0x1000000000000001),
  (26, 0x20000000000000000000000000000000000000000000000004000001040001cc, 0x100000000000000000000000000000000000000800000401),
  (102, 0x60002000600000000, 0x400000000000000000000000000000000000000000000000),
  (252, 0x108000800, 0x1400000400000000),
  (97, 0x80100001040001cc, 0x100000000000000000000000000000000400800800000401),
  (309, 0x40001101000011c4, 0x1800000000),
  (2, 0x424000000000000000000000000000000000000000000000000000000000000000, 0x0),
  (310, 0x8082c00000000, 0x4000000000000000),
  (389, 0x8000800000000, 0x24000000000),
  (479, 0x4400600024000000, 0x20000),
  (490, 0x400000000000400, 0x110),
  (207, 0x11400000000008484, 0x1000800000000222101),
  (250, 0x90800000000, 0x10000000000080901),
  (337, 0x10081800000000, 0x1000000000000000),
  (341, 0x82860000, 0x100000000020100000005),
  (464, 0x20a000000000000020a0000, 0x10000000000000000000000008000000000000),
  (469, 0xe020c0000000000130e0000, 0x10000000000000000000000c0c000000000000),
  (342, 0x810085800000000, 0x0),
  (365, 0x145200000000, 0x200000000000620000),
  (449, 0x1900009c000000000, 0x1160),
  (569, 0x500052000000000000, 0x20000),
  (618, 0x442240000000000, 0x10000000004022040),
  (459, 0x81004100c0000000000, 0x80001000000000000000),
  (466, 0x1000a000000000000, 0x400000000000222048),
  (218, 0x10000000000, 0x40104000000),
  (314, 0x10000000000000000, 0x400000000000602040),
  (219, 0x194c0000, 0x8010004c00001800),
  (406, 0x1000100010040000000000000, 0x200000000020000000000000000000000004100400000),
  (456, 0xc000d4000000000, 0x2000000),
  (619, 0x411cc0000000000000, 0x14000000),
  (140, 0x90009a1080000000, 0x4000000),
  (212, 0x19050000000000000, 0xa0001020),
  (203, 0x10000000000000049cc0000, 0xcc00000000),
  (178, 0x10000000020016, 0x4800000020000000),
  (206, 0x10000000000000049cc0000, 0xcc00000000),
  (143, 0x6008, 0x1400000000000000),
  (237, 0x5000520000006290, 0x800),
  (331, 0x1000100000000000000000000, 0x100010000000000000000008120),
  (390, 0x10000000000000049cc0000, 0xcc00000000),
  (141, 0xc21000000210, 0x40),
  (249, 0x600060000000000000000000000, 0x10000000006000000),
  (289, 0x9000900000000000, 0x44000000),
  (353, 0x8180808, 0x12000000),
  (366, 0x90109900490c0800, 0x20c004000140),
  (138, 0x20000009010bf00594c4e00, 0xc0000ca26001141),
  (285, 0x4000200060200000, 0x200000000),
  (205, 0x80008a00ca200200, 0x200000040),
  (290, 0x42840280, 0x40),
  (339, 0x6820000000000000000, 0x10000000400008200000000),
  (89, 0x602, 0x10100000000),
  (210, 0x14000000000000011c00000, 0x108000000000),
  (270, 0x200020200000000000002020000, 0x10000000000000000000000000000000000000),
  (286, 0x10800000000000001080000, 0x200000000000008000000000000),
  (68, 0x10c00000000, 0x1000000000000010d),
  (225, 0x19010b00c00006000, 0x4000040a0001000),
  (253, 0x10000008180000, 0x1000000000000000),
  (258, 0x20e00000000, 0x10000000000020005),
  (0, 0x80, 0x20000000000000000000200000000020000000000000000000000000100000141),
  (33, 0x19050000000000000, 0x80000a0008040),
  (151, 0x2402, 0x810100000000),
  (159, 0x19010860600002000, 0x2000000000000000000000000000010000400088100020200),
  (216, 0x1904001c000000000, 0x10200000),
  (164, 0x2040000028600000000, 0x80000000000000000000),
  (177, 0x51000038e00000000, 0x90000000000000000000),
  (230, 0x10050000000000000, 0x10040000000000000044),
  (87, 0x4010c, 0x4000000),
  (91, 0x108, 0x840100000040),
  (16, 0xc00020604000400, 0x1),
  (21, 0x100600000000, 0x8800000),
  (111, 0x4180, 0x80020000),
  (121, 0x4018110008007100, 0x1000000080800000),
  (18, 0x8800090000008980, 0x40200000040),
  (28, 0x30400008384, 0x200000000),
  (125, 0x20000004280, 0x800200000000),
  (167, 0x440000004020000, 0x8000000a0000000),
  (171, 0x90000000900, 0x20000),
  (176, 0x10000004180, 0x800200000000),
  (243, 0x9000000680008800, 0x4000088100000000),
  (244, 0x4000680, 0x28000000),
  (271, 0x30e00000000, 0x1000000000200000d),
  (260, 0x20e00000000, 0x10000000000000007),
  (262, 0x859000038e00000000, 0x10000000000000000000),
  (123, 0x80008204, 0x8000000),
  (62, 0x0, 0x1400000000008040),
  (83, 0x8000981088002020, 0x40000),
  (174, 0x10000004180, 0x800200000000),
  (198, 0x810000008580000, 0x0),
  (22, 0x1000000011003104, 0x400000),
  (103, 0x190d0000000000000, 0x80400000),
  (189, 0x80019010000000000000, 0x0),
  (202, 0x1000000d0900000260e0000, 0xc06000089800000),
  (217, 0x1000000090800000000, 0x10000000008000009),
  (226, 0xd6800000000, 0x10000000008000069),
  (265, 0x1d090000000000000, 0xc0000000),
  (272, 0xd4811400c00, 0x10000020008000049),
  (34, 0x24420000, 0x10000000402000000002040),
  (108, 0x1900001c000000000, 0x1060),
  (278, 0x2060000000000000000, 0x80000000806000000000000),
  (211, 0x2000000242c0000000046000000, 0x40000040c622400000000),
  (208, 0x1002e2e000000004f000000, 0xc0e622400000000),
  (124, 0x1000310400001100, 0x40),
  (31, 0x20600000000, 0x10000000002000007),
  (148, 0x10110409080000, 0x1000000022000000),
  (20, 0x8000880000000800, 0x1400000000000040),
  (161, 0x1d0441040580, 0x4000041),
  (27, 0x14009c00410c0780, 0xc08000041),
  (162, 0x40000004c000000000, 0x80000000000084800000),
  (165, 0x24280000000000000000, 0x200000000000400222000000000),
  (163, 0x210080000000000000, 0x80000000000000000000),
  (14, 0x1000920660008200, 0x800000000000040),
  (86, 0x41840180, 0x40),
  (112, 0x41080100, 0x8040),
  (132, 0xc6000000000, 0x1000000000c000060),
  (77, 0x145200000000, 0x200000000000000062),
  (156, 0x1000300000000000, 0x4900000),
  (168, 0xa0000201e00000000, 0x0),
  (17, 0x190c0421000000000, 0x0),
  (19, 0x90002e1a010c0f80, 0x900004020043),
  (47, 0x190d0000000000000, 0x1020),
  (11, 0x1d0d0000000000000, 0x0),
  (63, 0x60600000000, 0x10000000002000003),
  (4, 0x8000000000000580, 0x20000000000000000000000000000000000000000000000000000000100000041),
  (6, 0x8080d0804000108, 0x1000000200000401),
  (9, 0x88080f000400098c, 0x1000000a00000041),
  (32, 0x8000000002008, 0x1400000000000040),
  (12, 0xc818090008081104, 0x800000000),
  (15, 0xc8180f800c001104, 0x880000000),
  (24, 0x808080204000808, 0x100000000),
  (41, 0x41c010044200000000, 0x200000000000320000),
  (42, 0x10c, 0x40100000000),
  (43, 0x48180c0a0c00000e, 0x80000000),
  (45, 0x481804020d08010c, 0x400000000),
  (36, 0x400000000008c, 0x4040),
  (48, 0x8800090800004188, 0x200000000),
  (72, 0x810080800000000, 0xa00400000000),
  (76, 0x9810000088009000, 0x0),
  (79, 0x9810880000000000, 0x4400),
  (80, 0x8810880000000000, 0x10000000000),
  (71, 0x98108d080c000108, 0x80400),
  (85, 0x8800000008000000, 0x40020000),
  (10, 0x88000c000c00038e, 0x100000c41),
  (60, 0x9000000000009000, 0x880000),
  (69, 0x4400c020cc00000, 0x800000400000000),
  (75, 0x4400c020c000000, 0x800000480080000),
  (98, 0x4008000000000008, 0x8040),
  (117, 0x4400c020c000000, 0x8000004a0040000),
  (118, 0x80e020c080206, 0x800200400040400),
  (119, 0x9000060006000180, 0x8800a0440),
  (115, 0x9000060086000000, 0x200084440),
  (126, 0x800000000000a, 0x800000000008040),
  (39, 0x94000d080c00038e, 0x800000200000c41),
  (120, 0x4400240000006000, 0x200000000),
  (58, 0x4408c008e006004, 0x800000601000801),
  (129, 0x4000000000006000, 0x440000),
  (134, 0x8000000000000008c700000, 0x3000008440),
  (139, 0x9000070086008180, 0x200080440),
  (150, 0x8404c4000000000084, 0x441),
  (147, 0x44000e800e080280, 0x800000480000000),
  (35, 0x94000c000c00038e, 0x800000100000c41),
  (146, 0x9040000000000000, 0x8000000000000001801),
  (144, 0x40000c002c006000, 0x400040000),
  (135, 0xb002808629e, 0x200000001),
  (1, 0xc0108, 0x801),
  (130, 0x40000d080c006108, 0x40401),
  (136, 0x40000d000c00718c, 0x40401),
  (152, 0xc0108, 0x801),
  (78, 0x241a00000000, 0x100000000000a2411),
  (90, 0x420000000000000042900000, 0x9000000000),
  (88, 0x410000004188, 0x800000000000),
  (107, 0x10000000184, 0x201000000000),
  (49, 0x4010401000000000, 0x10000000000050100000),
  (23, 0x20024020000000082100000, 0x10000000402000000000000),
  (29, 0x70225060000000049000000, 0xc06600400004800),
  (53, 0x41080000, 0x40000000408000000004400),
  (7, 0x90100c008c00038e, 0xc00000100000c41),
  (37, 0x9000040206000180, 0x980080440),
  (5, 0xd0100c020c0013ae, 0xc04000180084c41),
  (25, 0x2060a000a, 0x100000000),
  (44, 0x9000040006809000, 0x900000000),
  (30, 0xd0100c020e0893ae, 0xc00000180044c41),
  (3, 0x90000c020c08908a, 0x8000001c0000801),
  (38, 0x9000000000009000, 0x8800000000),
  (40, 0x40004090409040000000, 0x800000),
  (46, 0x10000000000000009080000, 0x20000000808000000000000),
  (8, 0xd0100c024d0a92aa, 0xc04000182044c41),
  (50, 0x10001002008010a2, 0x800000002000000),
  (13, 0x90100c0a4c8890ae, 0x800100182060441)
]

private def stream4_0 : List Nat := [
  0x76e6c01c8c0000e39c789c252254288ab2de0e01b1c20be1c568aaf092164e18ab000e35c738fad09c96189504e1244694936b15eb607558c7081c9b22461ce4ac120764b43d2931ea3ddd092e45e2ac928aa1d04d0989f03ce97c600ab0007acf111a24a001c712526648cf3123000e389b93b1d67c0970007d14d49680071c272939290700da5a27a3841642fab45a21b419ac6252001c6b8e1395ceb32725f009c2488d292b462b85e0beb18e10393764a53d51a076bf89480071a166308f745e8e6090f515434c559294664101da8b7870223146325200214c2c826ed89492e25a9a134a6a1584a40038e1395d4e2848062b44a485e0bf15d6303b51621ebb0d31b08eab980071ce3c2b85c12aabeb8000a346ec2f05f0e8b181da8b10f5d8698d84754680038d71d5c2ba566ae60b6bb831af15e4330515f6fa443d7a37e0fe4e1bb11a1b1033e9000e39c785f0c0194ad09812ab4557c120661b16357a,
  0x139008e744c0762ac0038d2cc590168a2000bd8448875300e13715a7f82840038d71c272a882604a0665f3e909b5c01182b05b23ab43e70a35d53c8310905262b8a15a35eab61c258c0fc1dd1a5fc08c0038d08a70850c3b10f4ea9cbbd18c3d47c1301d44c91d9e03c643c5f25f142001c738f1562541904584c7081187155ebe82c84255aa2c43823000e35c738f13949c4a85f0460e13d5720b30ae16212568abc46c290d8289561ca83621e9ca9318e3d47b41a4590704f0b073121208823000e35c709c066bfc5ec570840e545887a723d47b22f458278511039094f208b98144002053b476a4d05e80071ae384e0c009002450aff78621e2b823a7252a0dc1a1ee9c9de82300103d458a1000e39c792907603aa882384c256ba8655fca2d5786c78621e8c3aaa731a48c0ff1a6b9c8223b142289e11301d44c8f21e04ba2f4118005f06cc1c9b276e4a40038e71f5c8e20955f09c82c849568abd3a06d,
  0x398a302883b074074ddd27558ef83607276417e0a98927c508a2c0c1560ac8142b85b0aa192f31764f535ad31e603c0038d76d04c960f33e902c1691127b0ad7a8ab000e345e82b0710984f56f4de2842989e000e35c709c09b4ac508ab0c805e03a7a29423614c2d85619a16033ac8ea44f0720c08d4dda0d2060e9e7acf39c3d47b44f2603a5e589e000e39c788313945cbf09503b5b293acf075032082f11e434a029062028f61909e17692dd98873270544f00071ce3eb409817b5c5370650c8fa82f8603506255a8330cc075f32b402e2f40038e71e136958a11301905581780ef9846833ac95940ed272fe17c301890ccb3c1d40c378bc5d90d227c50a09bb61e03cc954034d84185e8000c959df381d038182ba9891560000197b2de1805080071d25c508a209a1201c1491565694930011a15cddc1c07203e263e70c070a2cc1847231a8900f00003c040062de180e14598308be0f0af01e001c7089,
  0x1241820b1c20810601a41928c8ee220b621c28c9c93b49c910448a05244ccf29212369785e80071ce3c1e8982b6bfeb63e502ea71f383b0be54ce103517c001c6b8e71e0b4043ce2b02604a8170726e2b62b355c1b05e80071ce3c4e01903c09266095046a5980a9d074108af8ab09b5c0bd52a0a2195c8d6013c70a7283428c5540e48d5661b05d8001575c9fe0372b22ac0038e71e2704317a2f29cc4a8530f81ae29c000ee1d0e120a56743043d694815005580071ce3c4e02312a136b817a4f94a9f3d750a35c824987aacf38ac41c072278210455387397f1c203821df041b0bf58956c1a86e248364191c438e34a3b16ebc614109046001c738f36e26272ad113c001c738f0462604a97a2f29cc2986b0700d8d3c6a3840c8a907236e0cd6887c0be5d40e2955380e8118007f95be6b023000e35c738f8de02401098aaa26eb1892adc08e9280f08a7084f08c113009dc2f631405c26d2b11b455448a1,
  0x2f29e3297759ebfc3586d423080468c61af449210e0000e94b0817061558b20c00000193e3fc2f42f40038e71e27026a7c12a5ea955310a2c040e8bd1460605f19937223672aff55c15c364bd56ae684608906e8346983451cf1c600a3000e3ce59ca12434c0038e71e2725c3c6068a1e2200b2723749993b78325dc8321892074723224b8acc8d8e78907a4959281c07cd918f11de9b46000071ce3c1c83d1302554a8be000e39c789c10c2f84a9b8ad83017fbe75661b0331bd42eaba5e9c478e2483003783e708204180685760c9478971111d99a2731189d90e14640099a364883345025c2367a52d8e0146000600172ba100211c27351c8334bd180001c738f13805cded1b12a5282b8560d92f55aad01180dce803538557e0813b1d910dee1203de3000038e71e0f41c8985ff46eb63e502ef9d4e05f076708a983517c001c738f1382185e8950302f9f31b802f5b1f3aff5661b0331bd42f2f4e23c7,
  0x1de6e13b0670ca05ce24e72a80dc788000660f0a90ef000e39c786f0d62604aaff55c6ec0c0302c8a001b83c2ba05e99bf33841807180071ce3c4e0e012a0c0dd86b1805dd7f9db52a05c3e092030a7235ac706a7083905f2d11f5ead351c4eb06508c112b756f8a7180001c756daaf17c468e2000300a94e70661c8dc97c0f83000003c06e6e46007c2f83000038e71e5904c0371c0062341792a8bf94e06b0661d0db8e0000e39c7a8013030037aff0785740bd335fc708368602e63800038e71e5dc4c0172a8a7019ce73721dc6000071ae39c789c10cc044a87c18019c329c43840deab36202f29cafacf5feb380e0922aa6243a1bb84031a0f0d715e2ea890bc48917c46b6432ed9446089998d9a10a49314321278a946508a119214cad9c9b1194c42a40038e180060aa8e03761acbb81753b558ca9641180d4e10722f8aaab488d8be45880c2f45a33c6000071ce3c18280130254421640ee0deab1c2,
  0x32aad2bad721192f6b10230e8180491bb14070a0e10f2188e01180071ce3d7389519aba45000071ce3c4e4e459cbfc4901c03a30293be602f5d55a19597a1b0460603787082041c5242344fd20a687384389f000e39c78c611a2620c39d13f0645023b16c2dd273c31830c49991f3d09788d89f00049c8ea5e182001c6b8e71e2701c9583762542b86c3aa61d402cf5681141dc0c3850ae1642d2a70a460c0a826300782f11a4bd07bc8085c300001221ca7986080028a2320a911828bd46093d5a43000004d0a669c5480071c270518bd0a71e0d3cd6152074600e31e2bfc3e1b8194388b21520600d4dd9c20e428c0038e71e2704303712ab414e0740ccb241829e1188302f9c28403186c8d748a3880038d71ce3c4e0f312a0ee001642a47114a9db06a1980c092384f8c2f9689203287156d4443d46500071ce3c4e29c12a05e8c018332a544683053c230449d11e417de8ba61e6001c7a0740c24879000,
  0xd83013ac1a1c4001c6b8e71e454868fa10890c6000071e24a9b0bb00028c5d8250495c94e846146001c738f1391be959ae12ac040e8bb5ff394dc0be072060edac93a054ca38920ae230233e253805c5d80071ce3c4e04707a254a99c4370060334479c8ab8a813927615de4ab58a22305d80071ae39c789c8df05e6b1524e0256b055a08c11c0ed2b39d12d7fad010f55e7285f0cc234dc4bd4321d0492c983f5287d23a7363505180071c271e80bb147494548bd8ac9f29885109208c1c036388708330c05ff3942fbf54ecf945f018046001c738f138df80e81c2ea54c5157212a17c3001759cb3cc00928590ae0604213f041640bf1c465c4693e85b035dcc5f180000a28c05ea4685f93c3c22fc0038e139134a50c05e265c9f42d81cee443d391c4000a2af527a4f0f58c0000e35c738f80c2cc7b89812a2105823f13e001c709c13e08d7f95b08a7082fbe702ef95e7018046001c781c03a60293817,
  0x13025426046500060a80be33100046c4e9c84e4998e450cacde3bc51cf131778d91a896532c29858405790e2000e39c781e032254d00e3000e39c795212a118aa024a62b410c0660ae61c7100071c23ea60a3000e35c709b0460a01502f1525e828b9414638a6b15207008c0038e71e270248951c54c47184607112ce73e010e394c994e72c2ec1c8f0ad80700ea75ae005cc3d751c4001c738f2b626022a9c52205c46aca7c217c7800071ce3c0c0954e23947801d0bc5fc0b995aeabf85dcbd42a1d07280071ae39c789c59cb3c490bb0cca3d46cbd11a1d03054918c3e91d2351a03c00038d71ce3c1882a05f098ad8981801157fa915381782f88d02eb31651802fc2483a41f46a8e8680e5000e39c789c2a67104a81c0301997f8be2a0664468e353c100212cc53817c0bbe11c600044c4b1a61301b15b1c6001c738f1380941255103225666575ae55c023556538bf8e714e038f1043be08380e55689e,
  0x6fcd840e00d130254422ce59e8004903775d52a9a96400c236a004201e845092937461c835d451ca001c738f1385f154aff1021dc468349208216508712552871000ade3640f024ae55586c80071ce3c4e0a32a4bdd389ae06e2300e0180ce1943e15456a668b82ff02e2044686b1debe5042cc12421e3b0d9000e39c78a31302558081d1b20cd7f86f0f25cdea0187aea545180071ce3cdc09812a1bc35aae592060183f32ba05c6c80071ce3c338650f82604a9730380617faae3320cc1a06b11ab2962092146001c6b8e71e272439727ce9c04ad590cc1e4338245a0c064820a41a0dc0ed5710e5917fd5e11a108199dd592a4cdc09285a062afd497464c8980f51843d92d023000e35c738f01e2604a8235fa38c1402a05e2a62b3940a228e95a1856415c0e9870cc388720495fe1b90a0927b6734edbe08000e54e1b702e1153a8187ac661ef88d1b2351ef2ea01e000a79520703900038e71e388d72d0,
  0x601aa780f0a0154273fa8f0fa8d3c779ac08c71d54a4a5914d83703a1ac519722de1e033ad001e000518aa2ce6b96847d1c40cc409b82f81bc5180071ce3c3e1642f826154aff1021dc4683c5fcb300b8342bb1e85500071ae39c782853628c4c09503a9c4d71548f60603399911b17c6b0d77d828c0038d71ce3c47896a9aeb5bf5432c82600c02c5009c5f68810f2b3954a170780d0338723826e03586b000e35c738f1362704302312a364b3b436882b80f0190485baab06b3881e03ca0a566ad17f08768a07149b4807500233a750ef51e334791548941180071c272928ae2a4bdd389ae06e2300e07c56a6697f8771022363d2cc15c001c738f1391f44a8ae602074710333701bc35aa92f88310b88d1022304920aa9421c5700071ce3c4c2ff0de1e4dc1c42e6f541b8187ac3880038e1382183e0e26fc0700ebeda581e10508768a395a40338ce57c0bd565fc591f88fe442889100ae15c001c738f,
  0x47e2bc8a23715e001c738f196341730951e60002304a2c83c40052b0b86d00704ba5e3c00038e71f22a7809812a1440700da6267cd70180966229f0661ce001c6b8e71e26a378090095a0012702a51c44ad6c0212042f8513811003d17f15c0c42284439223c4688e39c6740c8d94fc31c7c857474ba0680e5000e39c78d7130254420d01a48fc6c80071ce3d750842269086b8005033381f83e2a25580a0ae000e35c72a275e0095827ca5426c17c7440e2344bcec56e11ea12790941995d8aa000e3c4d04d0a6a8904cb10041bc358500f2fc0c40050d6001c706b5600380689b1460140818815c3586b85f1e4236762b71541995d86b000e384e17f2eb1dcd0ab6018a103308c0966894f0aa1ae0004609756c3c82f8d6000e341445c5082b80004a07c59267048154001c6b8e138564ad3f00501282f05f8963c8cd08d146001c75222a4014081750be3c8468979d93a8244ce0d60002a511046002a5c1d,
  0x154001c68230520b0174330d62a82805509cebe3b879882fb43580071ce3c4d0aa12a34558a17038074068574e054872c6f8e2146200660b239c18a81212430aa15104c0513f17e7fa10c1e1c0894efe1a13a28637c748ea642ee96a1f51dc2a8000410605513f026218002130022125201327e7fa10c1e1c11cf44e8e8e7000e39c789a0941044aa7e032674a888e0907548480071ce3c4d1ce5fc10ce61c011b44ce40e7000e3a3752a5602d84d8e5000e35c738f1343944aab04f94a84d82f16c39d3c952a8417c2f07a01c0342604b33e73a258181a21453901015e6006880071ce3c4d28103a040cd27211a238332fe0294602bd44204344682ec1a2001c738f08e1184c1ce16c001c738f1342180700d12a3c4cf9ce89605023afea841ce9c0af11a238810cd1a08c92124116c2bc0038e71f5004c0951088dd1f914204001c738f15e3cc4c09510833560a32212451230af000e39c789812a211732e8,
  0x106234472411d4001c6b8e71e26813b7e6fef318b284414254420020121cc3f9675465c4de9fb00c0800c83074947d3f0e9000e35c789a1102641446f39b156968e0000e35c738f13409c16cd5514734010492f526e2a8101374b4b2a840a83804000e0de61c1b85398c1b42980071ce3caa9721300d03d0d340a2347000071c2700700d30e1e95aa058962341a1cc0de0002cd312e40382a00071ce3d5b89811a829040760a6001c6b8e71e2682985409a2563c3af5f8aea5886f006018140df0a01e5e9bea2e67126b01c0311ec1b83875a5c0cc9b835c2341e2077ac1c9d584d000e35c738f134b344a89b1540ac688df0be39c0e81ea4b24cdc0ef3b60e9e90305381c9401641c0c021fbd4920f59f58661be001c738f1345d61209503806018836332234471dd1ce001c71c240e0d84689750955c6f80071ce3c01bd30040244c05f2d47080b836322a040e8d1000e3a19959780f4c0105e0bf5607908d,
  0xe35c73af57409c1452a762b340109b14b1f95005f11a81c5280071ae39c789cad81444a8aa2d45a0158170be344c8c029687003383406a710ed8378b614d1d2e0a243d05280019c319195120a6001c6b8e71e2682785212b1f8298e03669f1d8c8e75c0100116572a9c0b928a3200c5a88106a42942cd2721276c180ee50a0993f0578d83a48204f0000d0199c0372578388702e25d80a109000e39c789812ab3ced8ee0604100038e71e268370759ce6e44a9c03b61007727d04c9f82b8fb2e34487488d1d5094801044583a40038d1ec31d174dd1f6001c738fa0a3cc4c09510916e414dd4728c91f8b31d2001c738f1351f5e98841d22003d20511ed51053560e0d5ea3c8314a36d188a5000e39c789a1d20804a89b11f1b0ed510a0c814399c0ad89f6324c4924e7d120fb1d2001c738f1343a4100951095b03a9b938139c1a9db1dd449040978b73751ca3247e2cc748000e61fd3f1710323b80038e,
  0xe35c738f1342550b8571280b66a84984c5281a01739670a0119111a1c40ea125023744a00071ce3c4d0ef1d3098a503402e72ce04025166444687103aa21090371ba9e9408661dd1344a1668a45049f9443ec2500038d71c2521c04219e3486d917814764760ed2083d8869ea1bceecf91f127e2500013723c4813010d00099d33140208000dbc3819e36c8ba341dc001c6b8e05610d440d311a3a400065a567080f0440860d0aa8dd000e35c738f134f318b52a8ac255d805119c0a8178472a454ce24d50920700c0660ce6b9d6950333339e388d11c1786999342ef255984079015d1c82489cc006e88c643451ed8ce000e39e82fd4f826c2483d19c3a6b605f9cf339c89b6a621000f0192a23380038e71e2684aa170ae3a5424ce03a078362b55662304bbf802e34c8515706871c1bc452a66480c0e900019c32d313840900f01906854669bc878e1b1d08e9000e382a4a56fc01869a8411a25eab8ce,
  0xae1b21d2fe898fe01810e1fcef21a1448726284688eac21440038f1341465f01e0486445456c0ec6e42880071ce3c4d09542e15c38a810ca848542ee5e23605400021c34a1e8a8000e39c789a1434ac4a851373092b601dab685eae99111a2383608c7f043ab0c3d1501440038d71ce3c4d1524f23784a85931556cdc88c0db5b10b8570e28494082b8750ed7f45080efe27bbf98685121c8ec000e39c789a0860d04a9552a69c0a781eab71ae9588d11c6e42f47642e1b07580071e268220480654940f02497c6453c9c01bd15c2c8e60ea17cba8e6000e35c738f1340640302412a85c2b8714241993e8e6056105480e6000e35c738f10c6dc758e6ad44e61d9ee3d83b08f1202444d4691173ba4e1322631602c530a421ec3980038e71f3984c42f5e03b0000d219f438740001d0398f68e6000e389d8ebad43ac0038e11a238ee8de000e3c4d1cd1ba25074d6c84c52a738170bf21df38940000f4778dd,
  0x4888fd230b514a000871124523600038d05a125408ce00010e528a8000e35c738f134265bf3d03349e8b988409b294468486d872d041ae6da09c3936f4e4dc5b90a52003f1100a5000e384188d11c89d208d014a0003c08197a2500005500c00e54b950f2ebc2880071ae39c789a09ebf04a88400c00c528ce0131bc012cd136250138513b6b381856c1507001f8ed1b43b8758fd80515c888c61b09182780071ce3d1d09812a4212b9110014c6929b91fa0006d8e61dc0000b8242ba3ac0003a1d631e2d4581b50086d00071ce3c4d086006a30c898d12b4a81201711a238aea9ea574953f08c0ae64dffb9d8da318aabdd488909cd8fd2102dd280ed0015b07600071ce3e6e8e61302544223f4ae318758001a48e5190b31cc001c6b8e71e2684456c0ea1d82fc1d39a25643be79525d4141db0481e6ada7ca4a9f8469b90aee71cc8a8000e35c738f1343bc4a8e61d67007605105723a19c3b0ca6e6b6217,
  0x7cf3ecb88240ae9f87e00071ce3c0e8a513026dd6c6f004318b916f6853ec3d3e7602092929cd682d005280071a1782f86b6c6d88e01b60723180038e71f27c0681d6d61444c0952f71fa2b0240bc17e378ee32b3185288c8ae2c11fa4448c2d45280071ae39c78f618c2604aa2c45e95c580b0000e39c780d03a1accab6b130234453a0990b6d220b514a001b59de9974496b86b000e35c738f6d62604a99911e2342908876023813828a540c0c98023220913f29e0fe230ff1de630c5c2a80071ce3c418510065bcbd49f1302565c05f9f91bc0117b91c0914e1918000e99f87336c7f02cca6a4132c290000d41a5b5a010a20027fcd709e001c2b8609c001b5b3d67c1340038e71f25c4c361798c5a8f80f1102643584d09e1402a84e0a2fea3bafc5321484d8a59521e03ca0a01e001c6b8e71e2684334901c0344a89433f2054d2034152400c52e0f2624400a50203393c8485020acd534a698d3da80d8,
  0x130254a9952038124cc9b89f04680056c232001c6b8e71edac4c0953b6dedbd05593b3346307b39a2941401d038ef8ba97f0c217dac0b021c1a66c1130d67f84d8a5000e35b188a6c53a0db4eb226001c69006d6d65ad1f8a162308700036d1908000071e2219fc9a18c001c6b8e71e60cc036b130159bb37767e734140305faf40461b73f0de1bc8b0000e39c789812a6644788d14a026378021603f06349a0c22228c19102e2940038e71e5a59f89802e6447e00000459cb705618c001c6b8e71e1a428bcc1302567e4d8760238bab3906064c0f33853c778460b0000e39c78a509a260bbc562f205c2b29c67e106000610ff3f45280071ae39c78690a22604acfc7602381382806064cacafd7e82301229e14a001c6b8e0aa075df0a576009c1452a0600085806a2003f04d8c60aa001c680d040dae3f1b3ad81842f8c62f63b8e04be6c515db18b05af4485800071a1a834b6b1f817ce01fe6c4d8c80000,
  0x9a87f03a0e90002948d8dd93b3343d8c699c4a4220020131bcdb12a0be0788fd251d2294000dd2eb3382f84436c4a80038e71e484948dd99c2604abad0a21a48d0480883793b1b633205c2f81d2ec4a40038d1ba5e667056250124150e42520006ebd09a8400391280000600c92224e4867f0512420006ecce090112928de36c34c2f8972eb55c9380071a0a8178472a6488000dd7a04008f85f242001c70dd6fcdfe529b82ea03e928d33482364d55712e47c0011923600804c6f2444843511f2360006ec8736047a4705f04939e5a1220001a86e9b92421102f9b6242001c70dd3733ec2404424223c6f051242001c738f0a8374dc89812a110cc9b603a192939210004649000071ae39c79191bade80c9b912adec8f048089494ed0693b26d84385f0c83a5faa7523e0024397b0c24780038d8ac1a88d91d0300a8178472a646c001191ba9f0dc84923a0008c8dd2349f0dc849236001c6b8e71e0a817847,
  0x65e0965f3302ea279ff09e000e35c70860ead84e003f6c4d8cff0f20d1570800ed1b43680038d71c2703d0766c27082003f6c4d8d0c88740e73698827a540941227976200a5f03132315c6d0ee222578298e9000e35c738f0500be3797a130254689cd3b6ec19fb7b6f4eb46f867a6217071ca61a2001c738f1048044a8660d07f02bca697a38c6f80071ce3c910471ba2604a81c0306648d4f80ce7106880071ae39c78c693b3343e0981940a2379cd5744886e8560305e48d0ca000e35c738f6d6b344c0951363a4e69db04e0c1bdb7a1bf26900cae3f82a9ad074056344dbb596b0e94c055903a3280f0ca000e35c789a6c237c2b32664ac908d9832e2ef80485f7fc2314097f3854940bb62322d8e2b85373a37c0038e71e2680ed5b03ca784a88e11864c8d80071ce3c4e0e923e37667095236664240441bc3a40038d1d32681582d1543a40001d0384a88f8000300649391b000e39c78dd6d726900895,
  0x1141765f1de98c0d25a0a5000e35c738f14a375b589812a801b009b11f3f9af9da004025af35d3326480e8ca994175012c5372228488480887745280071ce3db59759f6260388570d6808450ca000e39c786c0e81a46eb6b23c261014642f55465f08a3bc2940038e71eb35b5cc213026c2ba00404232a897b30e1984f00071c2946556c1a2b344d8531ba2788e9b90040246d049090110749c01bc1d6ad92a0a6001c738f6d68044c0953f81d03991fa306440b8e9000e39c7886110cfeae0954027f03305794c3680038d71ce3c4307a0ed39c6eb6136c11021b626c67f8fb9fd12421d0385ca56094120192ab34c048688ac2780038d71ce3c4e08612a76dbd8e96f414c4433f68021c44a013f815da09933fe1cda10660beff8bdcc63855681b053000e35c709c39a09e950307620086d09e2365d5df17f0beff846017380a04c8d258ae3b8888530a6001c6b8e71e2197e20195c255999fc6641d28c27e,
  0x5b43680038e71e2084433f7dc039f7ab01302540c059136ac4fe2010dc15c3997e160001c738f5fa2604d89e9af1c64700d01d0f0b2a9a9026424f83c1132995abf714a001c738f61d3d44c00d90264028b3f7de37c2c89e000e39c780300c0220eb6b09e2604ab6162c14cfdb1514b276668c60ad2c5048d113c2c0944fe0d28002980071ce3c6e8027a6dac4c4ce5ec186928444055444508c3bc2c00038d71ce3c0436b09a2604aaff3b67ec0e81c6f6278bab7a99b329df2020fe2c0451de0d6c5d8c09e000e35c738f0500bcd20981ba7346880071ce3c4f36b1311bc52bad2f4800360691a22940038d71ce3d898181302558a1223b62940038d71ce3d8ab6b13c2944c0955fe76c0e81c628c4ddf07f1b4bf4010ca994808451de0d6c5d8c09e000e384d89c10c231002020fe1fc0038d71ce3c4006a00c021b58984045e84508c0d67798c3171b4001c738f14adac4c0800d55ad0116f91d15812551,
  0x71c2708a11103b204c833f1be4440038d0ca19dec36b380621bf3616c41a1b19fe228001c6b8e1371b9412843000041706e9c92e03acf80d06ae6f8319c04440038d71ce3c4e086400254fd8740d81cd0117e2d5462010891180640f059321544ca193880ca8470970d51c64714c2cb2f263031656555964a465b4428432e4848c06e0e900135e7ab0e160001c6b8e71e0340709812b204c819f67ed005837a682dec7489e08f470259d06841842e85f2fc444350592ef2997d810a162454ed3b18b4dc4f00071ae39c7b7e6c2dacc00953f81cce0a016c4e004db63704351c18fa708b5c888005debac6a0d4000e35c738f1f44504c0951088fc7680071ae39c782f956524a689812a040c81d567e23c4f48a0ba17cc0059a1a3169b89e000e35c738f1052681602e6fc2604ac335fe7ec238da0af4715a84a096224e808a116d08cf85d2fc1c439aeb38242c850d043e9587c8e9000e35c738f1f4451b5898,
  0x6f4061bd8a54f91b81682e2caa681e0480de6f4dc86c970805000880dd3f4c38570de000350800de1bc00001a0e2945280071c2704337e6ff4a8c3d2b01e1e99fa000de1c1d74c60de001c6b8e04421a9527c8dc0b4170c51d3154bd165020a10248387613190087018a001c738f0d2145b5898401355d856c3721247480071ce3c4e0860d4200bd0958aa040b28c54007ed0107f0e01cc44cc639a0dc1e44b349232988d303225cca0c5000e384e0760f4466534c639a0e27395518a001c6b8e13801c00d071d24457e0c504523a5596504e0c4d9a8406e0740848f3205de5306e044001c785111120545022300a12720319f01d4b2cd9044001c6b8e71e2704307a0ec2003536112b29a471905145940e827366701b14a76c676cff0702eedcdba37598a46e730c51a42dd1c0c5000dad6bd10236001c68f61e8b788d00071a0a41602e8e2444350510d32040e9805081ba724b89f01d66f9ab9c00c488800,
  0x71ce3d7e09812a2941452d534734edbb003aded5937a10e6745280071cbf44d86f93b3346311d24e294888a5000e35c738f1380380689533ea68c837a250decb282b7a010c0828424f494d91cb0ac2355b927000e39c78690a2dac4c12740049c000470900f0dc928000e354217f532dae92848088d62948de2ca25de81270be184db1f86b2d689380071ce3c90b6b9fa2604aad90acb58588b54389188b927000e35c738f1f030c610c445626125117242001c738f0033a44c19023a001c738f0d2145b5cef1302550011123e4a8cf8102424440038d71ce3c4d3b0534dac4a81d3b6a10ba8300633f02f9653fc0ac4b9d6222001c738f0380604c09533e3a40038e71e2944c0951d247c9519f0204845280071ae39c78dd6d62604a9003607ec3902b0ad3507480071ae39c789812aa68e69db03a0c1bda843005d5bd0316b0184c19650ac0acda9b10bed666835a14a001c6b8e71e270430c512a0380699f,
  0x96a754088815e2bc0011929e5500801430049c0001d01a54d380461cb2e0aa3ee3000508880071ae39c7b166d64444c09501a0384f19f1e2de9bd8df13623cea9cf08f508259270d29f4d78140c21768c180964040e099a62e2298c9295aec6d8e0df0011b0bd48a020174c02810281cd429270000068389e2940f84f00071e3c493c4b2582219f8df93e5e8da010096c046f80071c2705b1c73209e6a107f0961b8958694fa6be7e0143346000812c000e39c7b6b9145e84c0950be040c0301502051428738d8b04e708d11c3e4812d71a04ac0038d1843e47d0c44988b8680f9000e35c738f24edac5b098a8412c958694006bc2f9fe382d8db1127000e39c7b6b9145e84c0950ba040e7281300aca5901450a1cd0808d11c4a56b9021a04ac0038d71ce3c7c8fa12a9652b0d0252001c788867edf86fab2aa40409380071c488a38014e053c30810a5e12cda4f40d223e7e111000e397e89b0de1bc0038d,
  0x2ac1840a10c2a22bc004f80c81a26f92c001100a917f3721985754638017c5780071ae39c78a51300a41602e15f276668c623a4b17e9591360414204ba84120189c939c4b81f1b00d2198c40a5000e35c738f1062727e20112b504ba88e0ac0340719d53cde84637b57c4b80038d71ce3c1402f24edac4c00d01c44478ab056226e258b6a8412e2e9b85020409619a2ee235ac1f76b2d689600071ce3ca99221302d8e488f24e001c6b8e71e0340736b130254cf8f16f437dbd89b11e73cea847a8412cdc28135c042ab86111546094b2f6b0cc1acb326b4cd259911000e341736b16c71ea104b3706b830d1865ed6198359664d699a1f895d2cc4609725237c0038d71c1bc1402f1beac04d8af00227a700af000e35c738f138219b091112aac4cf8191e312c938af2584b8340643fc705b1b6215e000c42810cc12e9fd3e25c00008543aae12e7c18835c19a7e12c000e3cbd48a02017e5c18002917823d42,
  0x2caeb81c42403b2054d39a2501c08280071ae39c78510d2d846db6b1312050001d2ea17ce01fe6c4d8c8480071ce3c9736b12b238d9965298eb81c1052aa076409fc7341cc8280071ce3c82b6b12a076409fc7341cc8280071ae39c7b016d62604a88890241484cfb3b6dec1837a2e32543987112e7f88280071ae39c789a964d85b5cb812a700804e73b6d89bdb636f47f8ce87311caa07d91b20a001c682705a5306d80071ae39c78290580b8d989812a2bc4d88f3a8dedbd19d33e2468e83e20a190344e135a36c5780071ce3e714336d66cc4c0db2627e6748882a49f46ecea04c7244b8304269f830105000e39c78960bc175b5a16884262610575b4808690db5da4151e50f12e8f86d80071ce3c97131004dad00898902802714e52613bca38af15e000348663104c40038e71edae7e0989b28002f930000e34320686d6700ff3626c64b8001752ff2e086000acc9c0a90109700c4aa9b92580f85797f,
  0x580ba911522502bc989b06f0cc01db79665178e71f96680525999d1883d04743649233c3080071ce3db5cfc4022627620012e17cff0af000e35c738f6ee36d4536b5f82604a9130c20ac579b02123bdbc1db6f20c0fc1b512e17cfb86100059540831226001c6b6b3f2c05ad031064d64b29b10564240038e71e1a67e01d6d68044c09540017c951fe3b644c4b830316c00130af000e35c709b11e2b9b5acd986186a99f812e7dcef31862e2b80038d71ce3c4b0290580b9b081c03adac26afd3a8260a90af6f64a1bd4e8392674188916022b84bacb1d017cfdada0ac3d1708ae000e35c738f15e36d7e36b1302548289b11f30ced37b6f467c0e9092601a4321c09b2101b1165298d8c189f7602174441719f65d82b8264fd41caf18c73c46dcf8c44a84140038da0cd85b5ac2381321b15126c6b5c980002eadac2e8619d2b14fc97f41c7e01d32f0d225d3ecdc3bd36a4e109000e39c7905212262471b3,
  0x71ce3c0e810130254cfb7a6f63801402f8de4153900113ce4c7000071ce3c354f8aae255581cf1184140038e71e6cc4acf825c7504d8e0000e35c738f5f8dac4c0951001a8528ae0df238020022ca36ca61b30620dcaa8af19e38283d092bc0f0ed83020adedbd19d26023a831c06c5449b1ad719e001c6b8e71e0dc1c36b53a25413194600228461dea24c5d6bb18260001c709b11e4c08280071ae39c78e0070df9b0b6b1302540c82633aa513e8700e71b0fda9d0ec238771c0551399b111b6c63800027ea620d67d9c09643800038d71ce3c4433f0700dc4a85994c7689808f11aa74ef56404cc5e95b188e6bae890cf000e39c789812a6414d19f67e0f00c95ea5741c5780071ae39c782805f1be968e01312ace6b3f0b349a530ae000e35c738f03a0400f09812aa68cfd6b2f94b5bd0010f4decc81da94c2940038d71ce3db58a5130256378020084164eccd18c474c801d2ea5fc5732f6b0ddc30829
]

private def stream4_1 : List Nat := [
  0x13cbf04006a14a2b837c8e004010b28db2986cc188372aa2bc72d07a12578199db1e0dec183180ecde9403174052f8ef0971146503780071adf9b0b6b381449b12d76c63c00038e11e23aab0ee000e35c738f1cad85b589812a701b1035068d8d3f1db032098cea7d0e07dc7709153a220474e65af4487280071ae39c7b180ecdac4c09562e808780e5110cfc44d283bc064451941ca001c6b8e11add4ef37497cdccbd8f0000e39c7b160045944c095298816943a20332f82ea943bd3210703012f30c980e5000e35c738f0520b0170e06d62604a82805f1bc4f0e54e40407833f56e49c4788d01a0385b19f1e29e8e61ce38e1e98b8da5621fd8c3195d64a58db1c13c001c682c05d106388670d46207000071a33c1482c05c3808282805f1bc4f0e526433c000670d49e5f78e51ca0000089e28e2780038e71e3c1b59aa1302559fab711f3f05b0734f27ec3d1320011c43792c009098a99550624140038d,
  0x40a2386780071ae39c7828a5a260e68ae000e35c738f0060180441d13013d8b06f13c0a0911cd0de001c738f9fcf404c4a814a9e8c481e502120189cd13c001c738f0051bc4c06f03a078c688f950294c486f000e35c738f2ea5fdb589812a18a788173f70099b8563b4cd951b3577c228ef06b62ec60378000b52c42d00071ce3c028070121844c09500707427b16030070ccbad11b28a5406f99a2bc634de1a32c452bd09a8374ed9cd5fe0e818062538715a102477c27857061000e39c78839341584a88e3f42bc0038e71e01e6a0981ba2f8e6aff8820c4311ae9fb3edea0691c42b80038e71e278be1781301880bcfa9a80f01da9c13c000318810b73f45280071a7117d88e93f2ba4d1786b5351ac35913c001c6b8e71e20e5489812a18c314f133e61d7f825aa33304608e5f67f423b183bcc5c378001d22c03080071ce3c29898160d858b0e90c21bc3d87c0b431904853000e35c738f19edac4c095,
  0x504884c1cd194001c6b8e71e1fa5136b1302544d88f3f61c43789a050488e686f000e39c78969fc7684c0023146340e86b19422a7889a000e39c7882110cfc4c0950b016d011871c6066a8c6f332228ed06b0de001c6b8e71f276668c66d62604a85a0de474580cf0040123799003a5fcbab580c618a789fb62a1597b0271a20a416152062c044d0979923a170ada1e81580038e71e269b5ca8400254c4931032814ce88e134001c70d1226dac4d88f987270fc9de12e3440038e71f2a04c0953128280c93133a8148488e1a2001c6b8e71e33db589812a0a41602e1a2564728102ea18c311fb0ac4144d88f9c633c0038e71e136614a8130254c4a0a0324c4cf19d40a1fc4719420a001c6b8e71e0340709812a67dbd37b1c52a0529891ca001c709b11e258ea0e2000e35c738f0500bc93898222034c42b10f23440038e71e2b97e36b1302544f29902026e540a53120380c97333a189001fb0fe4c42b194,
  0x3f2c04ce891096144da09a000e35c738f0d6bf1b589812aa64ed002008dec6db7a33e6740e9946853c42e88a3bc0fd8b8402985958c0313eec044886a9446d25ed5604c1bc0038d0500be37cab1c661c3580071ae39c780300c0220e84f1302558b06f1343284f0e800433c4d88f3b4628c681d2113c4451de0d6c5d8c04f00149cb4108000e367f36b950294c397303c066a8cf111822a664f93bc2398b9fd6303a00038e71e1683f4a20113f9b589812a7ec4d88f0041c4ed18a31a0803588a9e21527d89e000e35c738f1042219fd310a82542c05b03c066a8cf194c6804546f3bc76a65b176312196b908134001c6b8e71e1bc4d09812a2219f8580b661cb9ca61c607aa88629e31bd8088a3b4778223175fec603586f000e35c738f194dac4c09513c0086789b11e628c681d2ea18a789fb114268ef31862e2680038d71ce3e540a51302564c9899e209a5f551114644ed1de0d6c5d8c0cf000e35c738f,
  0x3202780e8919502965498897a188132000d26d02584a2ac2200038d71ce3c4b0e26f6261bd19d1234741d09a19e1603c878412bd9fd05d0612813f27d04c24400009312098a41560600c4e18cf00018c409ad134001c6b8e71e221b589812a1fa511fb1363899b99e66ccd44400071ce3db58e51302544409b950294c417397b3c43101e0322310019d51c6503488e36871818088000e39c7ce30ac2544799e9502940ccbd110001c6b8e71e2084433f6802604a8580b6d065306f0520b01709a0500be378e333c624c3b7a0fd28800b7b3f6808479473aa73c3880d08ed08452b15f6174489f70de001c6b8e71e2684a8e333c625bd4a26f63884d0000040104d09e97a6201301e0d46d02584a2ac2680038d71ce3c3e87e944dac4c0953f623c710716f737dbd4e02a667c1881d2aa2780038e71e269b58950fb288fe08f1c4c5438cc99be74a6d83a30e9f41309a000e39c7804310dae54cbd12a1740f019,
  0x12e278470db515008181b43860ada90312aa6ddaaca46ad441213571b90850d88e000e3581001606ec0e58dd086100db89e000e39c789b11e25a61a99130768010db5146401801d0b148c3105d9e2814b506a6b03442c00071a1624ccbd6d670c3105d04c0c44f02b722a065bceb96c1a8c6311618c3d86858000e384d88f3a46d01d0690d4a144f00071c18c2d8a5a4626c4880071ce3c3eca20fd30db589812a26c479fb3b4a643880200836d45190060074440630b73ec4400071ce3db58984042202c1c30622444f088000e3415bae6c2dace0b626c67dc2e972a0e578c64b72362780038d71c25a8ecdf5326d01d06a50ac066d097a0e6308d8c41e831d2a2492062440038e71f3edb58980ba814fb86a12e7e44400071ae39c78290580b9b589812a2201402f24e0340719033e0047889a30e1603cca80f0824d49a256a26c47a7d0ba7180a08a2fc4a6592da5aeae485079000e39c78886d626001004,
  0x12a6667c04f000e35c738f10b276668c69347e44c0950f81ecfdca08f00741482c82e2c0279f811627429a0a051104c41312db2a00154803a0015c1c707c14c0038e71e1c83a09812b3426c0673100140c01c33213c0004f0060180ed029ae0740038e71e215b08980a67e04589daa28282b1892fc1980b97c32a0740e80071ce3c0c01c2f8dac4a9920ca234fb856000e35c738f132214390746fa1365009812a3ca684d8400df027b630cf53401b62038694b98280c67082980071ce3c584d112a13c318a50eefe84dd309a06803381831013c0038e71e21426b3f3f02604eca83109ec028090300717f847078581e82b836e0c02780071ae39c7b6b0a62604a8610ac13c583160de1e4572fc1102442c4a83120380c81e2e667d4a19d0c417678a000d2238014be04c36d4518b060228da1c33bc3b98bb1812e3da730f418e34926a5490a098005126d6b5c4b80071ae39c7905532dac4ab040feef8ca351,
  0x71e2144889812b3e03406413d33cfe4ae0ae2742c20235a1784880071ce3c428670b82604b89d0b0808fc1ad0bc2780038d944dacff12e6c6d88df1c108c25c0038e71e2143c88e130254fe4ae0d815c4789d0b0808d685e1220003386a0b8622534bd01238c4700071ce3c278850de2604a8880f27f25706c11e276980589dcc04d68440bc705010600c0001c68670d46200280701206220a7975a0a05b088000e39c789910a7e44c0950ca1a8339f7310234028180386643c80071e216454ba0ac7e4309f836822c2584a3a21bc0005c0ef34030800a14274284f10ac001c788509e158d54b29753426785c3f06d04589d096128e884f000e35c78859f04b0320680ad2ba511fe25c19db182816cd88df056000e35c738f136276980850b0d86771c135a112789550ac011ae29b338d6c143586b27202b0000940f8e9858000e35c788599e7dc33b636c4700e09be05103c2b00071ce3c0280703007139098,
  0x96e3940038e71f4906e0980080354daff090370004fb2e40046e0000fc17a922fd87800a7d8d20002444ecb819f2f65480e1a2001c686809af925c0979fa09c1685495633c0038e71e2144c2020bc27848cbd952038488009f01a03f4d9122244000030105c84f00071ae39c78914f62544d86b50470801009700531c08318e0771cf4ea96f2184880071a17826be49fa25c2a027002f284880071ce3c42b3f130255a034111c2c00180601140a67cae3f83b04e8574042380038e71e215b089812a23a679fc95c15c4d89da608082f06e6841ad5300401cbf65e87e11c001c6b8e71e2142e0590d41944c09594c2383589104e0b655d2b0a80380c81e32822d011f80bc2380038e71e214474bd13000c034a9aa222d011f80bc2380038e71e214340971302544ed304047e03f05e3850f1a11945ee0641ab00122001c6b8f10a0a41602e8662c1b086067e244d54ba0ac7e42e1f836822c2584a3a21800038e,
  0x1d017678ab20051bd7b0e504e1740034254c3a0005509e20d8e10e5000e344f3616fe3713d84d1220240205d2ca5d41592c13c001c6b8e71e6704a9a003004cb2a7905a3700038e71e2144f0030102602b919404278000480713b86900071a00c0409e1a44660e85d4f209c249a813c001c6b8f10a1a8328671227ddb1b6237e33cfc09d1163443ccbd00601aa8891000e34344a212e708138b61a2001c6b8e0b869413828062700528811367063e0cf0003442e09113b2e0678a57db1de3c3b1122001c70917f71e13c8d29a26205280503823ea6891000e39c78850060184f1201302565c1fb13623c360d21a4001c6b8e71e33c344f813026c4880300c0204f54d2413c46901c9b254cdfa7906809d5e091000e35c738f9e200c740985fa81401407a9cbd81b8274fa3480038e19e2469827b1363486e0e80c63944880071ae39c782808e2615e0e8000e39c7896a0226001009546bd86d8318e0772750f0,
  0xe0046e07693c1f872cd91e0001c6b8f0a8395b0b16956dac2682662ed88138991241758cb63366c6e48b1c5ae3940038d0a92ace00271ca0025ece401c370005570202440038e71e0e04ad323a80e41d9c111c001c6b8e71e26c4789613a2144f53090e2624c0910b816507a120d61d8470dc680d05a120b6c01b1af8e53b8a6daf0046ba6503580071ce3c4b048070260eac04368108e08451ca001c6b8e71e3484a9dc3b0a6c1ccea9332dc3f486380e79c03811b80002b4ba13c001c6b8e71e21667b011302565d1fc90f2618a8574041b83588e0900e0eaac26281f989c993402440038d1b800804c991b65943f1b30562380038e71e23842b0e12a1745800300c022811fc99f2b83608f13b40c1201732e1740038d71ce3c42b61130254489fc99f2b99889b11e276983011a4278372020e415e6f05d1ca18c7400401a038ce1a0a9acbc09b0c661495869c80ba0026cd3d2ca0247280071a00c03008,
  0x71ce3c2750470e2544200f09adf0130991240743005d9aed8435cae0da018044879741c48288b3f017030b3f1080029897b67f3403b871000e35c738f1e01b44289812a22c828e562023481b0f3ee1dc3b1fb0e22525e85967f280bdb0c00ac347a028a5aaf03680071ae39c79b03662601383d5783d0000e567e8107280071a1642e4bd6d6396594a23ee3d1b1b621ca001c738f01c0640f0953284140038d9b342c448f40502da379658aa3d00038d71ce3cdb1c013009c1e9ce956f66988191e8001c738f6fedae4c0950b8151058dc00e005beca20e3279be4d91ca394004bd9520386e0009703708186d1e81b40038e71edae4c0980b81642a0f400e0050049e0ec3703f48e1ca3700038f1e0214fc05c0c2cfc780009743c08186d1e83c00038e71e20e6c0980ec8008180071ae39c786c0e0dae5c09812a604fda7b6f40600cb7b7da1f8dd82805e2da55b3fa563d00038e71edae4c0980b81642a202,
  0x10a184bd8983f0014090111166543000d0b2d1cc8b46686d10358763ef2ec4686d128001c738f6d62604aaff5667ec358737245f83580071ac5dc036b630e04fb871000e39c786b6d62604686d5b54d56a8b822e29c83a1e53a7205324749040435800186310612470da001c69cc394dad9803d6649f99a4b318431061a4822c4191686b000e35c738f9ecdad9fa041302566806162040c3b30f9407ecbd8736180140801161a5f8cab2f02cc9db62ff546175a19a304cd11b6b2868cdc194b486e322633b72a001800038d71ce3d9836b09acfc4c3326692cc610c45c288c8385d000e35c738f04e2553f0300647401300071e0984c89203a1740e80004cf34584d70060180441d9fe0980006b0ba099e68b00060180441d9fe1740038e71e2484286012a175e68b00060180450299f2b8fe06c11e2768182402e65c2e80071edae6bb616fe098490600d72b83680601121e5d07120a22cfc05c0c2cfc35800,
  0x1622b446cd83fa1b03836a6d26fcdd04007270c1300071ce3db586da6a2564320b0d8bf96c90616a878568a44922b40038d71c09c14026606009b5a7e6080c0194889305864308d1a0b5c1300071ae38588056d62366c1ca3fa1b03836a6d26e81fb7b4fedea51182162001c6b8e71ed44e436b0da255a9486416d54363565b2d5c5a8b1492878648b1000e39c7b6b130255001fb0d84200038e71e214308713f02604a88b20a3940090111241cbc0160265f0cc87611a7dc7280071ce3c0901112a654021a033804c8380071ce3c780982f00540b191202001c738f02262c4c00d3223c00005c0c2cfc3080071ae39c78851282559f8590b9298bd9f802404445995008034d019c6f4dee5f8b00ec7de5dd0b11a30c620625c43940038e71e2604aaff132120248c318870c580cd4a245c8c231160001c738f45a2548c2514a42d45800071ce3d7289519a93c5380071ce3db5d3513045d6d099000e35c738f,
  0x6d4da4838b104e0b4834ab2de42800340682424001c33566f81a907000e39c780d01c260cd3002062d0830001882c4840050223243806c1686fcdd1c307f250e287e162001c69746d67f800b631b6d88df0c90001c0361bf3741005a00071a30d82b0644c6ac7b8b1000e39c7b6b5b74d64309816a2d12221d1702380038e71e4141309567e1725308e2f601c008db106a900219633004c1300071ae39c7b0c02404483b6b12a655a4804340de9bdcbf11c234819fd0d81c1b51ba6d22380038d71ce3e79b6b1302550586c3fcbf9b1b6211c1244f9d506ec3587b1115a6b2514947432186808e000e3645b4a6d72bda6b4f15a0013f1be0982384700071ae39c78266d6254568800b82950186c3f4da9b49ba6f6de8c116e0080980038e71e5ec4c00700236c4198d5480345680071ae384188d2067f4360706d4da4df9ba386100418001e0044091956040040102610017052d2a7e4ad81300071ae381336b,
  0x2c60a017c9e15b1d4ce1a0500058260b03a23940044b1122d8e284c15a001b0b7f62c16c2d80071ae3c428290580ba4506f9742799f8573f06d04584b0947443780071e16c42c87974278fc8e50b6001c738f10a4284f09813623c4ed3093015cfc2020dc16c5685b000e39c785c0aedac4a9fc0ae001c6b8e71e214fc1ff130da90936920e09c16cab029534b780d15a001c6b8e71ec30028111b6dac4a8028ead70d019c600d6dbd358168d65bd974692051a5b42694424d61c80fcc364a2fd61eb6e4311562233529b12028001c6b8e71e0b80981497edac4c09513e124229d537ec364b30f30ac44569ac0fd251d0c861a00500050609b260888720b71b02d80071ae39c78853fe261b52126d21d888d4d55408071911000e35c738f618015b597595c255a48043f86819bb3566d3ccd602a694389a5b4d61ad3d87b1195e31061ae2222001c6b8f10b2b872cb82101b83b026612d0845b089ec170471ff,
  0x71ce3e5d0850c2c1c4c1f81163965407a0b24dd9fca004a4550252a2f4dd55c2bc6e60f676b744f871cda04c1ca001c738f2664ddb59f7976260314a211a394032a954e0587280071ce3e85898112454c217d98e0040a99126e0000211522a001c738f6d62604aa003f61cc9a00071a3964e1362684c03102a60c839828899584563fca44e63940038e71e1101b09812a7565c936000e35c738f2402609803460cbfd82816042a9cca8112680007291ba161887280071ae39c78250bedae5909812a395a712069a4c01ab4a069301a4aff056084ca99487e4cc0038e71e7444a9d0800104980009820d890000006018040a104a090ca825000e39c791b1ca2609000201207c1046f1b652d54d5411a6d0e1a9706e3940038d2c6ea0140162965f23a920000e344490a22a58c1402a05e2b48d80070a0080f98b22a001c682815a4440038d60a011831630500bc5690a000e35c738f00a0440909532ac1402306,
  0xe39c78770ecdac4c202106000458331072a03d1372100cc0013994420c2e08067e6188a883000e39c793b26e2540100900807c9d0db8041cc41a10106001c6b6b8aa61000c9e1b66cc83c91710c75c4b1e5b0c7d9013b0000100faa52740009c85c100cfe688a5272001c6b8e6d64e49d08d10640cfe82d0e0da8e2369272001c738f2704cc4ac9c06a82ce286c27607c9d13a0006157f0070020dc6d9b4276001c6815022a91d43491132b013caa274001c6b8e6d67de5d88d2663d5710f6188be09c80071ce3c3b0772102609a0339501659fca08eefea9548e4f86915e03d066001c6b8e71e0cc4c0952404c01a834980bfc1582002c084e299c06f558449ce0230fc13aa7328235a4cb0066001c6b8e71e4e04c08d2720a8b180200807c104025fe75c19833000e35c738f5ee2600216305e444d619b08c11c060155384e40038d2660a8b180403ea90ca812270001c6abd0566b01c0373a24cc0038d,
  0x66e414c933566c05d7c97e078344ea8890712fc2800071ce3c0b81613065405d5b97e1201c29102e0006785c67e16c0038f10a7e0459050a01a2510d138422637846556bf80a850000e34bf27f02a0581582f9b328c31050950a0d838480784c29930694cc14c59950161400038e71e07002818130254cc81c000e35c738f10a1bc4c05b06623c9b89d13d21e4c05740483c371ff6d4da49e10704e0b65598592c1b0e246c0fa0cc0038e71e1d43b13b6d6254fe0020131bc360db40270cd589b06b550a593c000e349c82f93858c9d80071a714d602a06a58c9c80071c26c4781503e044cb137000e35c788595c396438331064dda14f60b2170471f83feda9b490704e0b6558ac9446124a0042de0cc0038d1ee6b0e28f51688a11322a1582b00038e71e4e5b59371308083d1370001724fb3f22a294c3139000e35b59ff3f0239b536920e09c16cab26f288c24940085bc9b800388714d607006b3609c137,
  0xa0001c738f02c0544c095332048ca8043402243699108c000280460060180407d02e1719fc6a8eefe852a7c02e001c68689f0dacff1747ead8c0f82432ed88cb1bf1123443e80071ae39c78856d02904ab696d47fcfe9fa1162359b905324bdc0e33566c05cbf06c2e94ec7aae45c63540b80008c1f42e33f9a22942300019e1f43e80071a1a2514f812edacff01c04e36db18026c4fc9411bf34a1185b2bf212d082300071ae39c7885148255c43893fe7f4fd08b11ad8c3601c6c44e93f82b05a0bce083ba3274a534903903c18230360433c0038d20e710168a4000e39c78850e27dcfc4bb37e2344581c20a1f4344a2274709f904657e1f40038d71ce3d3f97e1300ac1682f1f128c0a8160fa0080240232b4c80903c5221f40038e71e1f4ac89812a6640987d000e39c7812188254ca8c349e8a642a5214843d2429b1121f40038d71ce3c42cb80e27dc4c09537e235c405b038e24fc0503f422c01806,
  0x1a27f4d5b8971043c001c037c11c238000b61c5988d168441422802008a7c7c00071ae39c799c1302540b1a0abcde9bd9d008a1114f045000e344e85e9e233d7e99c1c60a197816a2ccc1861c861a3440038e71ee1401020130a8c678000b66fc2d80071ae39c78853fe7e04c36a662809b485e20e09c1682e9561f43806a2e801006ab23395343f32f6186b19830d0554743f00071a710df8680fc5d21e00401a0381519ca9ac0197b0c08a1302033061a68a5f9c86844243e80071ae39c789612421432864038260fe1f90e4cdd98a020bc1b8ba9ff008035b519c341535b4b2f66ac319833661b4767982a3581700038d71e21428cae0ce1940b8290580b82807d0b8cfc528976c41c5b1cb83fa6adc4b8802e001c69be3800a05b097000e35c738f10a1f5b40959706adb4b6a3fe7f4fd08b11a1b0829cf038afc2084a5001f40038d71ce3c42cbb3f07dc4a88b11a414e781c6f65f9bd0460fa00034097,
  0x6f72fc1c03b0880d94883c000e34df9be05c0ec0038d71ce3c1db6b1302541482c05cbdce79ab4ee011bdb8800e005bd3893407e84486c96a6b4140310741061a95e3220540380071ae39c79bf4f0260018060106557ba7702a07c1502732c5704483c0767381d8000620e024149070001c6b8e71e1144aa780520b0e7b7b6f4680ca0040b80000181a32a07c228001124540d80300c06a0480b036001c69864f12881482e96a4c0df031036001c738f0060204a99432a6100d815035288bf01a000e35c738f10ad85bfb161302540b89b11e2749bd300b81a8330673f87e580b376621b90105767f3d8688cf6845d87199c08a68006b2f66b4597fb3066cc3024b0d382750e984c02e001c6b8e71e2584287e0aecfe7b10f0d416cfe301662344360d26845d88280401a67022d1665e6f98633004ec34e406a0001a87c06a000e3c428713f21a82d85b000e35c78850520b01705809d3a04d0477001c5c0b31,
  0xa32b84c0670ca01c2bb3f14a0697b16b54209c140060102353e18d04001c000010046100d00071ae39c780710a2367c1f73fb2e1b536920e29017007000e35c780710a7e0ffcb86d4da41d90793809c174ab06e2900201f0d05d00380071ae39c788b10a0f04a84800f2702e0890352e0351860cd2881482c96a444d61cf062e21bd9d1712de81d38a2bee2c2338c5b001c0038d71ce3c4336806e255b4b6a3f41b2480666081980038e71e00c0300812abdcc91953080d65143f0d4001c6b8e71eda17e1866d6136540986d328852a006d4e5d3f8623fe6140288b02a631813039592b43300071a71083ca204e612558370001200d4bb06e0680038d71ce3c4c095340de9bdcbf06c110ea85c0000100f995090001c691530d2881b82996a4c02583138a0dc003974fe7100281b95871ce303706e001c68270500c49815994806c0001b97001c038000361700d80071ae39c78120160844c095332635bd4a6,
  0x206c3c0483c02a044cd98e2f05dc058240141e0ca03360ac1c0bb0605814e00828012001c6cae40863c8180b32ac1401cd20f00cd83b0606e5881402f0a669c1e0002404c01b80071ce3e66b6ba5c2616d2d59434d45950043c2981980071a4298312026005c0038e71e4148080b12ad0c0499432a0600a97e012001c6b8e71e03593b6b2f88104c30c00a23d7fb0d2fccbc2e9a3362d1019346260d2194467652b856e8fe012001c738f0662618701700e26c4789d26e0241b857074cfc34868102fec0d1842d60800318d00e000b61850020e80038d71ce3db59f81308082f06e3feda9b490704e0b4174ab30a1a4340a406e001c6b8e71e258428650c87f0fc8980e41b18ab31404178371ff6d4da41b802012010103fa2ea5d00900831a4f084829684bdc0480071ae39c789606e2600900b042e9dd698d7eac4d9f909276c51a102905873c1b80071a5d98099c006cbc9db3005812ce9837000e35c738f,
  0x71a0b0172c03680f825a9d036001c68091182294c9cb0500280038d20a6548097b01ac0835b03012001c6b8e71e248428071302564eccd18d26a67cf60f81ec67ca03f71e004b3762a3ca6808d634c3833b1901426c4e9374041d00d96c0171d4ce1a002ccd4cd336618019869861c418e3b807000e35c738f12cc580e0e3a606804c317338c4c0b3143353cd8600661a9fc710580506980d80071ae39c78851e426105074404228054f204805408996052710d381b7114d56d389170b600500071a0a4161592220a40038e71e0904c012016084c6824000e35c738f32a254018170520b25a9cf2600c0189c5048001c69c434e9feab02800af000b80071ae39c7b1620adac6781c130c5cbf01602abfd5180b32ac140180a0520a98327f34ac1de847fa6ab6a50d212240280038d014420160532600a04cc010da0280038e71e9fcd29bf12a0c4e81d10820280038d71ce3c428770ca20d0209513a22d8808d,
  0x1632ac8316f03c001b58613f004c000096d72e0844879141b83b2fc04c1c0451fe012000308100e204804b3f0b20240000902729804800020078bc17b01141c080000260c00980071ae39c781b130254109a033838dbd018026058bdb7b3b67681502f358a002629d0926f8aa05f1603684c88a1880c52b2581742f11801300034066a55062002378483bc2281080071c028180090360a43d0599512810252a11a72c0900071ce3c0f0120160844c1783220540500071ae39c7830012dac4c01b11a7dce58760140a0009de323008068090000540f8116d67e0ce1781184141800071ae39c782903672c4a82705070cef0300642314b1050c00940c3040140280038d0580b8da04a096a740d80071a07012029036dad023040121d8df1f797609c1688a956414ca9012f61b40480001202000d0754e6707808c012001c738f70a008100983220a400015022a9c1200001206db588c114028719f700c28404800,
  0x39623436ada22e90122c8504c001c6b8e71e0c00f029130254719a06260618a17e3b6769978280540b19829d38e110450d30240025303003c0201302e240a740400071a048e22fc0560b4030084e40200001503e04471978060001c738f058254ed03f8000b80038d05e130e282c000e35c738f0426f84c09534038c16b130305f94031402a76ced049098a741300071ae39c7893120ce59bbcc670084d00e366a060bf33665e054ed9d93b4cc01402a05ef68db9ac0980494e84987c490934273d44709a92f3be0480038d0580b80dc5402a07cbf0e303c001c6b8f12624041337042774ef0e33400a01502f66a062559c566c5f8bd84c3b6cbc0a80653acc0a60497b45521f12424d09cf511c1c24bc092da8be45e42a40024000620c3184968090006d72b80f0092681d65107a0252e243c8a5f80983808a3fc024000610e342c09089024001c68136d620e5c10890f228372fc04d27d8490711cc201382d,
  0x37c2541e84936c74015036000e39c781212a0981a1d0024001c6b8e64edb0df36b04e124e593011adb59406d6e0ca64337190a321b9248024001c6b8e71edac180950360225101204cd894eb633fc1cd0831061e0ce9037b0812e47b37a3866807b8c745e0200038d71ce3c4c0953b67697d02805e1300ccab3865ec1eb0c362c341980071ce3c1b0441302565c9db04c001c6b8e71e084df36b5fa2604a8e334009c1682a6f52adbd97b3b61254e9d078a228ff2eb0e634065a2e024001c738f0102604a82e53a0d8224b93b60200038d71ce3c109be130254d037a6f6768ed82c092a740400071ae3c498906d64d1001fb0e8cdd8a81001004846105202c0800b432f6014030112fc06cca816692a68cfb3566c0981b83400a001c6b8e71e09993b6b130254e834a650d3594b4f05672c4686d6a0b69710cc4508a45c826000e3581b446d6c11a34f6a3cd21a13508ceb741580071ce3c24b6b130254e1832,
  0x161254e82c8007680900071ae39c789812a76c2137b538de8101a0016001c6b8f00a24c4836b970420374879143a57e07093e8043b1033fc41c4502705a36c82a0b95602d9b97b0226558280d33ea699a84966d2fce808960c1b5844866143206830b48e87466005000e3c4836b6640d9009fc0e61d00830100b2a01f01e0240980280071ae384e089118c048284820260000815a5406ce68494f89f81504c8960f80001e5640840900071ae39c78936d60140905f90f22874975a30d240200d01d41d4d17b0926ace182a6940c94cb4b1134a54508d0dab708b9187ec0140038d71ce3c1b0936d61e82cca82693099f8cf8ad154402050780298808da545e987abc6180458681b1e868ce5826a5e0f54e80e4fc1301b00000341cb503c000e35bf8050ec0482b88067e81c1db817000d80038d71ce3c0809812a0204488c20a4040097b00c0440d99501aa68cfb7a6f604a5103604c0d0e8012000e35c738f,
  0x4e0b4058873967341008d07a070db52f2bc0380ab0053a1300a80006002c2483d53a6da3784c1c6c000580071ce3c0589812ac00ed8e30731bcdb00b0000c80f01e0000640f08703c001c6b8e71e1d82fb6b130254fe30190ecdc7497f2ea05a83b6c01c67d4d3002f6cd42483266c6ac1536d3b4db843d2951423436adb5b84601900091406e7881503e044bb81f000e35c738f798dac1009807ece1b1019674d8c1382d676736559c50680f4d64309e3158bd28a6a20454e84c360d49a98415aecf00c80071ae39c78f71843d84c2304948bc858b74701040038e71e70c8389812a0d4204f13b6a5821819030554bf00300805683a9d4f81300c80071ae39c79be6d62601382d404734e5cab38a0f44681c4ea0580a99153a0a42104c2c3180db17b0c46b01b4861a03350d03f000e347a8f71888981b00071ae39c78261306f81384939a0800001e060048e19be0161101729d03c001c6b8e71e0b4e2895,
  0x3f802c398040be018061c004e124e6804000e35c738f0500be37cab3962622b1808aa5e84694c65ecc0db80ca6e3e8610c44589285980c000dad6e2db2300300038d71ce3db5c87130254749fca305d59bd070180100717ba54a68cfab260033a94b354f82359b02a93c764d508701ab716d918008001c6b8e71f4dc7d0c21ec2611624a16603400026016001c6b8e71e02c4c09510e774ec88d6f6071bd17f02c67ccc80600c000059c05651bc0580071ce3c01b6b12a15e4fb3f0101c83b9fc006001c683b1e4d89b1808000e35c738f6fedacff8101302540fa0203d2883a81504ce01c09fe0e60204380104e0b6559cd0690c22ac562f45546db5102203806a9d60067c26040364d49a98411e6b5c0180071ce3ce189812a0d4202963b606021955006010069900029f0bd04c022a740080071ae39c7b616d6020ff83012a0554ea10620c3c19d200852e47b1c36003dc71a2f18e0200038d71ce3cdf098,
  0x71adac04b3300a00e5c1080dd22a43afc1d327c3820110641c1382d1b72ac020029445ea4a4865b6b645a802000e39c78ac6d66b0e2ad91302556d8b51fe45a4323f5fcec0880d54500100038e71e00db5b3212b2a00205793f3083d1fc4021d00180071ae39c78106d62604a81f4041e980a01
]

private def stream4 : List Nat :=
  List.flatten [stream4_0, stream4_1]

private def exports4 : List (Nat × (Nat × Nat)) := [
  (1391, 0x8000000000008020, 0x400200000000),
  (300, 0x19050000000000000, 0x90500000),
  (290, 0x20280000, 0x20000000008222000000000),
  (292, 0xe000000000000000e220000, 0x2200000000),
  (161, 0x40804380, 0x0),
  (160, 0x10800004108, 0x4000000401),
  (170, 0x90000c020e009928, 0x800800110200411),
  (189, 0x2020, 0x1100000),
  (210, 0x42000004520000, 0x0),
  (188, 0x90208000900, 0x100000401),
  (238, 0x1000184, 0x20100000),
  (241, 0x42045200000000, 0x0),
  (168, 0x40006020000, 0x10100000000),
  (192, 0x10011040000000000000000, 0x400000000000500400000000),
  (159, 0x80008010803000000000, 0x30),
  (158, 0x8010000000000000, 0x1000000000081000000),
  (190, 0x10001004100000000000c620000, 0x400000000004c00002200000000),
  (186, 0x1000000d0800000260e0000, 0xc06000089800000),
  (191, 0x4080000000000000, 0x8000000000048800000),
  (226, 0x8800000000000800, 0x4040),
  (227, 0x104018c, 0x80000000),
  (34, 0x0, 0x40104000000),
  (162, 0x10020602010c6908, 0x800200004000001),
  (213, 0x2041200060000, 0xc800200000000000),
  (214, 0x411440044000000000, 0x14000000),
  (216, 0x11440044000000000, 0x14002060),
  (240, 0x1004180, 0x1c000000),
  (242, 0x8002800000000, 0x400000000000000068),
  (257, 0x210080882000000000, 0x28000000),
  (181, 0x1002000000020000, 0x8800000),
  (169, 0x20e020d08010c, 0x800200000000401),
  (230, 0x4008a040e00800c, 0x80000000000a0041),
  (83, 0x10400000180, 0x800200000040),
  (233, 0xc10000000000000000, 0x8008000000000000),
  (250, 0x87800000000, 0x10000000000780801),
  (259, 0x11000080510000000000000000, 0x8040000000000000),
  (268, 0x8180000000000000000, 0x8000000880009800000000),
  (220, 0x184, 0x20100000),
  (221, 0x400000004c00000, 0x8008000000000000),
  (229, 0x8000000095000000000, 0x20000000000000002040),
  (235, 0x10000000184, 0x201000000000),
  (234, 0x42100200, 0x1400),
  (252, 0x91008104180, 0x200020000),
  (167, 0x820400000000, 0x20400000),
  (205, 0x820000008200, 0x21000000),
  (215, 0x40000028400000000, 0x20000000000022800000),
  (14, 0x80, 0x20000000000000000000000000000000000000000000000000000000100000001),
  (76, 0x100000000000000000000000000000000000000100000000, 0x0),
  (77, 0x400000000000000000000000000000000000000000000000000000000000000000, 0x80),
  (80, 0x9000000100000000, 0x40800000000),
  (81, 0x9440090120002108, 0x100000000000000000000000000000000008240000200401),
  (84, 0x4000901240001ac, 0x2000000100000000000020000000000000000000000240000200441),
  (251, 0x1000001a0000200a, 0x100000000000000000000000000000000000000000000400),
  (197, 0x100000000, 0x100000000000000000000000000000000002010000000000),
  (255, 0x885808100000, 0x0),
  (269, 0xc85908000000, 0x8000000000000000000000000000000000000004000000000000),
  (280, 0x10000000184, 0x201000000000),
  (285, 0x10800004108, 0x40000000401),
  (289, 0x284, 0x28000000),
  (297, 0x8a1008008384, 0x200020000000),
  (286, 0x8a1008000184, 0x200020002040),
  (126, 0x200100000000, 0x804040000000000),
  (217, 0x200100000000, 0x8000000000028000000),
  (236, 0x200000000000000000, 0x8000000000028000000),
  (211, 0x8008840884000000000, 0x8040),
  (275, 0x10000d0109000680, 0x800800000000),
  (281, 0xa000a00000000, 0x100000000000a0000),
  (33, 0x1400090108000c84, 0x100000000000000000000000000000000800000000000141),
  (196, 0x1400090108000c84, 0x100000000000000000000000000000000800000000000041),
  (232, 0x400000000000400, 0x240),
  (284, 0x402821000000600, 0x101),
  (288, 0xa820400000000, 0x100000000a200000f),
  (295, 0x881000000000, 0x20800000),
  (296, 0xc40000000000000, 0x1000000000c000060),
  (248, 0x442082800000000, 0x1000000000c00006b),
  (298, 0x4028919922a0b00, 0x20000c000063),
  (222, 0x1402821112060380, 0x4000c000061),
  (294, 0x20000020e0284, 0x8000000),
  (299, 0x10100080000, 0x20802000000),
  (267, 0x1000820100008214, 0x0),
  (301, 0x1000090109000000, 0x2000000000000000000000000000000000000000000020800000000),
  (304, 0x20000000680, 0x100800000000),
  (218, 0x4000602, 0x1000000),
  (274, 0x820006008680, 0x20000),
  (305, 0x109010e8380, 0x10000000000000000000000000000000000082000c000040),
  (223, 0xb0008000480, 0x800004000001),
  (237, 0x9000, 0x88000000880000),
  (164, 0x1002000000000000, 0x100000000000000000000000000000000000480000000000),
  (174, 0x8100000000, 0x8010200000000),
  (89, 0x402000000000000, 0x810000000000),
  (173, 0x402000004000680, 0x8000000),
  (225, 0x8280000, 0x1000000000000000),
  (201, 0x402000004000284, 0x8000000),
  (153, 0x10011040000, 0x480000000000),
  (82, 0x1016001200060000, 0x4000000),
  (87, 0x4018000000080000, 0x14000000),
  (78, 0x80120101010c0000, 0x2000000100000000000000000000000000000000400020004000041),
  (85, 0x10001800000000, 0x1400000400000000),
  (120, 0x10021100000480, 0x400000800000041),
  (135, 0x2030001080480, 0x800800000041),
  (209, 0x400a000000000000, 0x80800000),
  (231, 0x8000800400008004, 0x400000000000000000000000000000000000000000000000),
  (157, 0x10000900000000, 0x100000000000000000000000000000001400000400000000),
  (144, 0x4008000000000000, 0x8040),
  (258, 0x1000100100000000, 0x8800000000000),
  (219, 0x438400000080, 0x41),
  (260, 0x8004000000000000, 0x4040),
  (243, 0x2291a08080000, 0x0),
  (131, 0x404000000000000000000000000000000000000000000000000000000000000000, 0x0),
  (28, 0x2000000000000000000000000000000000000000000000000000000100000080, 0x100000000000000000000000000000000000000000000001),
  (108, 0xe000000000000, 0x1000000000000000f),
  (112, 0x10001100000000, 0x20000000000000000000000000000020000000000000000000000000000400000),
  (147, 0x9012011900404100, 0x1000000000000000000000000000000004008000000000c1),
  (152, 0x19010200100000000, 0xa0000000),
  (166, 0xc001c001800000000, 0x30),
  (239, 0x1006000000000002, 0xc8),
  (256, 0x1006401800004002, 0xc0),
  (263, 0x1000200100000000, 0x1000000000),
  (179, 0xc004800000, 0x101040000000),
  (200, 0x100011c504801604, 0x2000000000000000000000000000000000000000000000000000001),
  (261, 0x500040c104800008, 0x801000000044),
  (262, 0x41c401800000, 0x0),
  (264, 0x400000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000002000200000000),
  (19, 0x200000000000000000000000000000000000000000000000c81841cd06828500, 0x100000000000000000000000000000000000201201000089),
  (86, 0x8000000100000000, 0x400200000000),
  (110, 0x8010010900000000, 0x100000000000000000000000000000000400000004000000),
  (172, 0x1000428002060000, 0x4800000008000000),
  (272, 0x1000428002040000, 0x4800000008000000),
  (282, 0x400000000000001004428004400440, 0x4800000000000081),
  (36, 0x9004010800000000, 0x4000000401),
  (287, 0x600800000000, 0x80400000),
  (303, 0x9004421080040000, 0x0),
  (309, 0x8411800000000, 0x80400000),
  (307, 0x1000200100000000, 0x20000000000),
  (276, 0x1006000000000000, 0x881),
  (228, 0x9010010904000040, 0x100000000000000000000000000000000400800400000081),
  (306, 0x900c028c00040000, 0x0),
  (311, 0x900c028c04400440, 0x81),
  (130, 0x4000000100000000, 0x804000000000),
  (310, 0x10000000000000, 0x1000000000001080),
  (312, 0x428406800c40, 0x0),
  (314, 0x8428404800c40, 0x0),
  (27, 0x8000000000000, 0x241),
  (163, 0x47c404800000, 0x0),
  (79, 0x100001c101000000, 0x2000000000000000000000000000000000000000000020800000000),
  (150, 0x100209c001400000, 0x0),
  (124, 0x100000000000800000000000000c81845c406829100, 0x100000000000000000000000000000001400200800000041),
  (206, 0x2200200000000, 0x880),
  (70, 0x9c001400000, 0x20000000),
  (90, 0x801001d104000000, 0x20000000000000000100000000000020000000000000000000400400800000000),
  (68, 0x9004415100008040, 0x481),
  (55, 0x200a, 0x80800000),
  (58, 0x5c000c00000, 0x0),
  (71, 0x9004000000008000, 0x881),
  (91, 0x200000000000000000000000000000000000000000000000880c000000008800, 0x400001),
  (25, 0x94000000040, 0x3),
  (57, 0x114200001040, 0x1),
  (54, 0x9004621800040000, 0x400000),
  (22, 0x9000068207009400, 0x1),
  (6, 0x2000000000000000000000000000000000000000000000008000000100000000, 0x400000000040000000100000000000400000000000000000000400000000000081),
  (35, 0x18001800000000, 0x1080),
  (40, 0x1002000000001000, 0x880),
  (26, 0x9000410800009000, 0x4000000),
  (9, 0x1002401800000000, 0x80c0),
  (32, 0x9c00000004408000, 0x4000000000000881),
  (48, 0x8000850000000000000, 0x200000000000000070),
  (15, 0x400411800000000, 0x8041),
  (18, 0x4010001900000000, 0x100000000000000000000000000000000000800000000000),
  (43, 0x428000800000, 0x18000000),
  (45, 0xc00429004800000, 0x10400000),
  (42, 0x2020d00000000, 0x101100000000000000000010000000000000000000000020005),
  (59, 0x400021200000600, 0x101),
  (61, 0x9400c91800008000, 0x48000000000000c1),
  (17, 0x2000000000000000000000000000000000000000000000009c00429004809000, 0x1000081),
  (53, 0x10c00000000, 0x10000000001040009),
  (64, 0xa49c800000000, 0x10000000041480003),
  (24, 0xd40243d904808000, 0x20000000000000000000000000000000000000000000000000000c1),
  (0, 0x9402498885808000, 0x4000c1),
  (7, 0x205d300800000, 0x2000000000000000000000000000000000000000000000000000000),
  (10, 0x400411804000000, 0x80400000),
  (12, 0xa091800000000, 0x1000000000808000b),
  (1, 0x2000000000000000000000000000000000000000000000009400010900800000, 0x200000000420000001000000000000200000000000000000000000000000000c1)
]

private def stream5_0 : List Nat := [
  0xabd539bcc618c0fe1fcd3654c0740057aabd578000660cae6d0e57b000ed5db3b7af75f9d657a73757849cc043a17ab1bfa75a0a01582d75c75e0e2370880fc24d2b9255f40e80c348074003b676eb144781557c6480dd7d00004808ac5af8001da9d805c109fd3fa000ed6af02805a702af00076aed9f21d8664bd2af55a0540b017008006019bac2c7cadd0c501fa7b5a8440823e3578003b676f539cd88f6f35d83b07142f5ec0057baf95eabed7a000ed6ab0740cee6d0cd63726e4abf00076a0a0169d73801242505e3cc21c42a37afa001da9d86655e81502c05cfea4f85e8392debd000aacadabe00076b2355b061af40a0169c0af6001dabb676e7619955e12623c17008006019a93e56a20080f8207fa7c4f68887506b1d3d7a000ed5db3b75ee24c1402b05a75e0e04aa56b64070200433c961ab610ead8003b576cedd991d812623c0400300c0b97bbe50840080f8207fa7c4f68887506b1d3af7,
  0x89564f70423821702f061322662264d1aa4001db3b700407c1045912623cd29ef925564003b5aa409816495ab31ceae16a005548003b676e1702f061ae624eb319892407c101a5ab2001dabb63a417a399c057e0a444183ab320c0fb7aad5532a900076b5441402b05a1263a84a83879abe05c94821693aa13660040245977540aa880076aed9dbd5112623c1a03f088794f708710a108f68278b35c24a9b3af94981282458b544003b5aa41719f55104c0b2b0c95aa2002a89d2aa200239d79aa4001db3b70bccf9cd89311e859a7d6d10f546a9551000ed4eb9d90595fc003b676e0d01f88f3ca21cf6ad68b35e8003b657e22042d59af2002b9887aa354ab080604b49ab0800af25a80352604a092b9d730000080645eae663c08d79000ed9dbd5e12623eb6812042640d8825ada001db3b7ada23cd956d000ed5db3b769823da71ed04e0bab84953040540d01b32557800391758d42bcd7ba40076bf49f,
  0x76aed9db80200807c1045912623dfe9b13dae9dd4551000ed55318e8960b808c8893d5f0c1577a42001db3b77f612c47aa857802a4f000661226a749e6f3286468749391300fd6a660001fcd218c319603c9e93c001db3b766154449c8daac1d2b34a4938bd22601f041164d2af6104cc0003b576cede90b9bafe24c1402b05b2902484a838874f32d910e214101b3aa2001da9d86640a816006010a869080076aed9dbb9baa224c47c8daac1d2b3552948cc01302c435254cc00903e0822cc162d86662b9a500c1bc414b73da8b444521660002a59d73a527c2203fab2644cc44c9a3548003b50500ac16c65838176524a4000ed5db3b766023ea91d704c0b24a9980120100f8208b3058b63fd8ae0cc031ed45a22290b30000ed9db83407e112bd08f3ca216a900076acc0e908504c0b24a96a33001ab252604acc0003b576cedebfb9b1275450ed520500ac16c7583817252551000ed9dbd5212623c1a03f,
  0x66423c1502c05c018044af03f156b51ed104bd0003b50500b4e0330000ed5db3b773624d0eaf70500ac16849095070f32d910a21c101b35ee001db3b7660e6e4a08f946bdaab07842e870392f6000ed9dbb9b91353847ca10f085d0e073946001db3b7a4328dcd8938991cc0300880e0080f820ad51664f98fa44bda3d0250b021205a1daee178eb2f6000ed5db3b7946e6c47c4c8e60180400380f4980100903e0822cc9f04b48a3d1a80b122a05d326dedadc536e6d9494e605e06314a939eda42001dabb676f485cd8930500ac16ca48b47250e8278b2124254a3946001db3b77374844988f0da1e10bb4fadb12ea918eac804a8e19358405a9080076aed9db81f0415aa2c89311e6c5a634e3da7b04156d000ed4c744b54c0480882e910aae4f577305590003b576ceddcdd48126876a8c4baa5484c74f0059584091b85461600b51c585484003b676e0e01e09311e7bab08009a35c8c605802464ea9000,
  0x5aba2549c5858179c5d727f0e29fe1940246d0003b576cedd5fd5f1261fc142254434484508843a6ccd1087019550ca186714e2d1280076aed95fd6d7368517418374b23228ba4110e8e41ca70bcbd8003b504e0a41745c37129db636b5d0001dabb6928e6d7b0280560b57b861369209fc4606f4cb674088858ba183d2c2204a4c0a6e2426d0003b576ceddcdd5f126875108883446cc00887ace604175505ee001db3b757f5b44988f0c35723018307c108f72f6000ed9db8934422215f9a2aa60319babf000ed5db3b7ad8e6e4b88f66ed2cc334a692d226f809a56060ca00336469e9e087980bd0003b595a0a8e31b60626180001d5ed5ee902f40cf23431ca3accbdcc354e03a0000300833301c0fcc7946001dab323340b40f9d76681257b80076abd17b8280560b598062a9d071bcca35e8001992c86615982fca3000ed57a57f0500ac16b305ee12a0e05e0c2748cd03fab2bdc003b576cedd7a1d8,
  0x598b6809225000ed5db0900b0e6d12d7f0500ac16b300941259744a024044b98045866c013ba7986ea0f2a7e0ea186521d2a02e45c908b7268615f80076ceddcdd281266110e885366ada978e1a22171401922503711ca7e000ed5db3b71208f19957012609c1482e8b3254e09b00b8e9dd41ee3d822d1622bad2185129b310a794218483048940052b44a894003b576cedd6089311e080f69b1750e9d1e00076aed9db8907375bc49a2e45edcea8d11364b04c9371052059b92c23d94a045984adc37042b1060078c85225000ed9db88f4fc9f13b0ab308001dabb676e075cd88f90f29a91c84a7085d0a4b3438d3c39b6f718db8c257ba406d230bf900d00d711d804ef940fd6a03a001cdb32590fc80630766e4a5850d61428f0da00076abd0da00601000e0398444a1842f2e894f491c538b3080029e184018610003b576ceddd7d5f126884444ac018cdea99863bf58413c3544a001da9b45ec8941402b,
  0x76aed9db890478e6d9927412609c1482e8b21a445c9536085d0a55b74e171d41ee5d1311bcb7a5bcba0002bf8af4acb600c66eb6824057380ba00049138215d6d00c2d45b00c2bf000ed5db3b71208963989300c02203a7a8b2f25663a70c2ea1669ec02c22de1225000ed5db3b799024c478203da6b1d43a74f40013d54e44a894003b576ceddbcc831268842e86144022d3a02b8b4b7c13a7a000ed5db3b747823e2c9ec360ea1d3a74000ed5db09044ae6e67a740500ac16b2e3920480884a0925cd9b8040b074ab283f5d41c953cd135e22d0d21810a894003b576cedc4823c12609c1482e8b3254d83a77507b8f608bab69d13d07b598b6809274000ed9db8584e8e6c4787ba028ad66198a9604a3f04835f536391e51b838442a5d4f4001dabb676e09c1482e6994a04988f3088bd1734f8aed3a9596c0186beb70dc10a9d13d1e53c64593a00076aafd1282b05acb8e4812094cdd1280044a8f02bc59,
  0x406911280076aed8481b0698d3a60d3904e6e19638b0020322f38a66e64c250052f0894003b576cedc482254fc24c0300301101d3d0270520ba2c9ab74eea0f71ec116f0aad9b931219c342e83720015b2e800c18e63d5d0325940617209010cb89b9097539541b9000760dd0570b08c56d06d8050e9740000b81a5cda1456c001dabb676e241740930500ac16a7ea72ea1d39b13600813f00076aed9db82705d1644988f360e9dd41e93c69fa623796f4cb15b0010191783205f66eaa02527e000ed6a727e05609c31ab6660de82b858a98b680900c5609f8002b6736b603485c5b52d40950410b4be95302a523855b0000c3301cdd2810a610d9d2f1c2c095b00076aad8158274fccc1bd057a98b680900c5609f8003b676e9f96c39b12617118b6f6dcbd25a9b30bc2150ea7e000ed6958199beaa9b584a6d87357a00076b3003085705a214eb9b34fd4ad3f0000d2160322d8a973003088556c6cd5b000,
  0x92421cf2909975574f7b2e05442a482724d25b06a9ef00004808d4635150cf780076aed9dbb730088504788a6e2dc97404608e7bc0200076aed9db89311e7a4f702b5d0000dc804008001cdbb46069f80000c042094c7b9bac4aa03256143873435a25000ed5db3b76e68f1cda1412623c1582d6e30b1b91ef3d0128238301108603887036885ce481b03202a900643466ccc3d4c008081dd33502417a9e004000ed9dbca690948c49c99368784f152007a618da000392aa1cd8649a2870c906b42e001db3b712623cd89b0040850003b576cedc2284604e0a4175168b2e6c4988f6f3532a7492372018044073dcea1d39ab3642201080c430cd6b105e8fa6e4003b576ceddb9b9b12623cd83716e47b8159e91106cd0c0190301c15504a3cc7bdbd52f93f3fcdc80076aed9dbb9b03a23c4b08a37329a4252390f2650a217116e31a7a2500c02203a7a3d9165d43c974e074003b576cedd3a0930560b512802,
  0x7686847af610e794f7909066030d019e110862860702109a9372701cc2e139a5c16885c001a856a054f780076ceddcda7a666b0c4788891a7b50c1f10e20fd129cc94c6d0003b576cedc0239b12623c4b390372e3cf7b8e71a6c410016042ad50b8280560b4da17d07479abe0872ee86800d4e912de564004000ed84b8810940c2610884301c438492368788e483d080190e621c0d66d0000470765f55a80076aed9db897102cc847c89924868439a767633c07183926784181085ec9a81d1e658acf47333e61a85c003b576cedc409ef11e2210c0710e12490d087aaebdc1402b05a7961604a08e0c0da2173934fc3242243802835ab57e87bc003b576cedc3f3af6ec24c47b773dcde01d847430bd8f29a42120306717d66e9a80a87558b520914704e6bdc000160425f57b0005ecba1990479127beac9ef000ed5db3b71020a01588f3c621d0d54e912de5643f25ec001dabb676e2059908fa412255e21a,
  0xaa068f797c5565c8e206391a03a4fcbf33c000218483847482f1ef000e6d0c9df0bc10e3e9b9000ed4494b1a56e6cefbe4086dd1baa190d01c8c7aaba706d0003b576cedc6801173623c0ea761252c4efbe41c2dd137b756348664686b8e067800336096cd0340726247066001d000ed5db3b77375a04988f03aec1ac3b1764d650abb36e69f8020d301001801c0733c2584527a8b2118d59ee6e2dc80200076c870dcb9b4346780101f041589fed594f4220f8ca533c001dabb676ed3df2b9b12623ccf1ee69cd30da49210e784d31a704c420178880420953826e5508619a8a31734e02f30f33c001dabb676f47dcda7a66624c47bb0111234d93b24307c40602104aecc1fd6266a9f9552253681843a8d294d21226bc7368001dabb676ed3c1d847368e6c4988f5ed2490b88769c7bda600c358678440154305d0380363cc0ccf002f44a7325319e000ed6a74896f2b8985108438001dabb676e25c40c92,
  0x56b0c0501d03a000da5365b0bdc003b676e2540eaf773623d0eb3660c870961284f83545b8b44e0c111d86b15e8e00e80076cedc4a892962e6c47b505c4c090c8e10e4986b811f3c0bdc003b50e0d4ab83513c0b88003b576cedc8710d12a20dcd88f4f88950ea1c03afc98f0550c2cc00e8008d6ac00b0050225a55983d586001dabb676e09c0080a66c24c0e84b0946b6772ce01d480348681067117186193e1565101d0003400881d03a000494b15003851280076cedc4ab3292aac9cd88f3680280619e42ec199b21d258871128726082fc5ba7c33c001db3b7382e6c4986193e84db7b6e44ab0cd6ace02c1a4ca225000ed413d7000a0455581d5674e06dd664763696180076a10c241d9ac157818855a714acdbcdf6d8dad128000bc1c0e0a1c000ed4494b173677dc8be4724dd1ca37572ac09cb217000ed46710e33c678000600e615a661b4000edccf095368e6d6733635a8743486809605971b34,
  0x76c24aa80810048664386733063d87d14604d20003b676e254f788193a21d9b2f743a12c2521c69129a4fb303de001dabb676ed21cda13126669b7b916a14adb717201c6b408b340e4bd29c563724d45c9b536aad246710d4e09b88fb48000d59cdb0269200000b485c6cd1838550221a4c7348001302469c15ee001db3b712abdc40b3266c87425a1c690b8d9a05502a0440d1ef2f86b4b94ae01c708cc0613de001dabb676e1ac39068004e6d1609311e7056708c6de184028066dc649b58166d86c4dc05596ac3d8312c63c36c6d23b69000237b1e00077dcdb02240c40003b576cedc6710e9ea341248934d82c587800125542ab072372bdc003b576cedd0a08f74eea260ae833c09c14ac303b4d97ba3337c1800e80076cedc0e89573623d0b1be0bd27c30a2d4661a4343074322480e80076aac815ac35860000600a328cd80a84b668c1c0001d69e074003b576cedd1e08f0567a0cf00076a09c1499e,
  0x76cedc4a8815ef234e089210e76430c9f436af1ba3756ec001dabb676e2541788f3c60acf6abc664258342216c4d85b046c03351d5e00076aed9db8958702056180caaf274ed04b08200677b323bf140342210aa63da10056865c9a254368cc15a391f4c84b526a4a162dd4003b576cedc4a88104e0a4172c3018d2047b740027bcd88166ea65ccaa160f41d434d666ad12c071723de001db3b712ad2dba08143a871baca6accd580752b2e4dd40019132803a95d389e4d59ba80076aedc4a9dd79a0adba00008e120219d26ac001db092aa020439070432d2c003b55ef23413d4f690001dabb676e25440ba7014ea047ae83de6f90b49f0c2179a4336096b399919a9fac05830b42584a12c9ef000ed9dbb4a1266b5670160d26516700076cedc08805014cd1cd88f0d0d2a43d38324aae8e043305451a5a38602371a500076a3408724f496371a580076cedc0139b96ac3d8308fa28c049624f4ae2b1a5000,
  0x31d12ce5cb66f0028b95146a6d5181575a86cd843b54001234309c1620001dab76578dd17402605e75cecc87578001dab1004caf25349f380af0003b6102af10e377426e31bac6b02c084c8b8d01c071ab172578001db0921028490cb8c0e4dd4ecc6b84e0c41081c01c5c9bb800002031c6cf06ea001db3b712a206ab21b43a76443abc578001db0816eab0d0e001018ddd884a693e1ad531986ad161984aea56ab8be9720d2056a500f6691f99b3066084b58800076ac41cda13432e31aa38d6a6a99bc02d620001da85590f4e256994716e29c680076aa98cc4ae6a072da8b78000ed4391c13b2c401684a54caba9c310000ed59939b4261a1b7b106dd2b9b64bf54cee695cdfa70c40003b53966e0e2b9b0ab59953391aeae4983393620c40003b676e248438817554790c88f3b5275d486b0e522e779dfa84764342ae6ea1e953575620c09f811f6ee001db3b712a206a4556436874ec89210edd5ba800,
  0x5872565b8320672e806070371432ae855124a9aad51c6f0001dac8d3b20d0c1d5d22729a4f86b6ef3301882f6c4ba1b08326c0bda3591300077d61c95124031bb189314044349886ee001dabb676edfc0780e73624dc09ad704046a1b3460cc1096b76000ed5db8952260981882f5d00c97b1cd8d74e034b383a4ce43ab3a44244c003b676e255e69df586e6c47832124030dc2a343b3002a816362028d6b750d21d6a5d7460c8ec89a43248985360d52260006d8da4768ec003b5314aadcdb636fed91c0b65704d9aa1b6760c4bd23a3a7902f457a456ea001dabb676e25440abc11e8598837594d27ce09c037ccc03a02695cea0f0ba76ac6c57b2bc000ed5ba8266ed21e9c1d905e0c4e8b75000701e71d754c1781880196d1ac1080e2e4dd8002c36e8004063546eadd4003b590f4e1cd9c13b302cca05e088129d19cb3bee90493a5426dd4003b576cedc4a8818b0a984782d95c120e72f60d21d4d89c5,
  0x3c621dbb80076aed9db89510276847887426875b79d16dd21e9c52c30337db58166d86c55e3a70aaea0df05e0c272dba8009886ddbd05e578000e01d20bc744003b576cedc4aabc10223c14332226858e8ca693e1bdbaccc04cd88ebb6105e0c5b02e88d60c97b113000f35c7833975236aeb773b2dd4003b56ea099bc38e90f4e0ec82f062744e880091a7641a02f062ba0191cda701d4e9378000ed5db3b779ab0c478320672e80650caba249ba9cb0ea1d02f18a3b2dfdbb3810d0e0913b75000ed5db3b712a18646aa311e7640b1b174e065d41ad6eb4e0c537f6ece043438244edd4003b676edd5cd88f0d356975514a971d91c3011b8dd4003b5226de25349fa901adc78269e152ceb8010ea1d018c6b91e44c003b676e255e6ac392a23c190339740315350c723574240922f8bd95701536356aa48196eccd9c780076ade01338e90f4e02a9d995a0bc192e86f0000ebaa605f345742a4064e38003cd,
  0x2a6c59d8730accd0db83d36e001db3b79fae6c47b011b83851c33b000ed4da07d0c065cdf3a77507bc001d238017c8980076aed9db8953de2048988f0540b24342c6ea0a21ab326c72983cc8797737df2816020690d8ac2670dec0cb64314cedcf37f67ae7dc0b3f740e0da0543708d045eb39ae2ce83421f17a000ef89266c2f5bb23b0d0c305e80076ceddcda2712623c2aa166ca001da8326c824a8633967489c2f061396d90003b676e0c819b9b98024ce5a1d0bcd90003b576cedc4a9d73a423c5e82f0627a4192f6348ce19cb3a44e17a664830d0d8c003b676ee6c49a214361a11380076aed9db8953beac9cdd1e11e2480080c43b569f285e0e8629b1b7f6ecd91c08686cae0a41366a8689db385561836d232457902f45e8006eb29a4f9c06ea001dabb676e255ba88f6ef21e9c52c302ff26f81002c690d8b3874e0659cba867478e620876f53019b2ae062dd4003b676e25c409d73a223c17a1d,
  0x328040003b576cedc4a829670031cd99411eccd9caae32e0500b1e19de028c589235adfdc0b82a86c05820dc16e8e93412e67e001da9b78d6ac810cf055c65dd3ba85d0d5a5d07401d2f4f780076cedc0080c9e024d532ae3c2120db80076aed9db89536e23c1602e90c44e53487a712ecc0be5020044f7994664dadc50163486c5d39d275072c3885f37c040003b576cedc1eb8b6d80a01681373624e2738c6dcdc24d8d019c9b13591b3a4001da9b73a4706439c0660099992b23de030db80076aed9db8950bf27c302ac73623ccd02b05ae44e9487a712edfe01032902db5b8a02c690d8ba77507a4219cb6d8e2db738c6e126c680ce4d89ac8d9d2000ed5db8940570b0e42a6aed5f82dd2c3a4001da8276e8b0c061ef6640b4db9c038321cdb80076aed9db85f93e0a01739b33424c47bac6a14acdbbad086d45d71726a688c073550ac6c5a4cfd36e001dabb676e0b5d59d212623e2cd385b06504b016,
  0x89b338d6b36694c198092f1b88e83c80076a4386824b492371a5000372c1c49341000ed9db8950f2d004799445a059a09ad66c12da5079000ed5db0921030e10904b718731c5b41000155c6a20718d00003b536e0a45e8bd000075670000db520f780076aed9db89504e0b8f088f587254060bd59d5583a06d328058d8ba7014ea0f78923be6e42187237e2f4003b576cedc4ab9b38746c478483be2490e86d32927909ba302c709d29b10cae900518f37a731a130f686c19a212c68d1bda3ace000ed5db3b712a170ca39b11e058d8ba7014ea05ec9aaad2d4f7b5012477cdcb510e41a1a9aea31ed56bc34917a00183b360e412d671ef000ed45e82912477c21aab39b576574b193d0e05e80076cedc4a9ad5bae6d9b30711e0142f0655572d587b0625e4b11d31e1b836930a571622f4003b676e1e02c0661268840e80076aedc0e8957362f69b0100500a5f787d0c01f0da4cc436ce8f7ca667f1ac0b021,
  0xaace681893f2e8e1b64000ed5db3b712a1903a88f6c88840b33a56add1742eb672d3815b38698b063609610f518071a6698001dabb676e254d22cd11e338681b14d8e9dd419e10e9a44d0a34dcd90003b504f459b180003f5a9a380001808635b46000ed5db3b712a65047b8a02c056689a4362ce0053a7750ba03c8280560b4f18bd90ec4c174c155c21c253360f2001898686681241e9cc626001db3b768023d75313000ed5db3b7550a984784a0920b9578655d512c392ab17a001da8bd6cb21c3ca3c55c10c24183abac4c153e568cd1c3418a9994b42ac850f2001dabb676e205b205e11e78ce588771684dc6347000ed4e39c50aae2d1038c68c001dabb676e25440aaa06277c491ad426da1c638b71a6e0e5b13674179b506867eda5fb1da2c2578ac20d626001dab11684715cd8d068ed0da3344626001db3b762623c97b111b892528405622001dabb676e2541382905ce6c47b410cad003c85e,
  0x9062ce686f6cc0029c0698e6d98003b676e25c40b1011f49d0db6534c1a29300a6ca001dabb676e09c1482e6c624cf0b486ccd20003b676e08406093340da0003b676ed99a60932ca682ae81632929a4f98e33070431b660014e00319831c191b38006ced30ec1c16cc181b300090f5583a001004661ab55d2e4d9c0057038327cca0152e25cc243660014e00444c0d2190ec198afce45a600076cede46d36ae0d21882f73b0e6c4988f3b6788d5a1b6ca21842ba60d077c01d260860940d973690001dabb676ee5c0834673623dccb63760e69d9215766d3d3f366698158da332590fc96400073686849218698ab8238306e8d30003b591b4d9cda1a124861a636602c89d5ac276e8ce19cb67674fc90f366000ed59937443cce59d3670014ac0753244e002622270c2de90f21f0d0878003b576cedc4a9a411e004d8ba7750ba0cf03b08e21db302805678db300076aed9dbb6411e0aa433e53c743233b66,
  0x73623ea404a0925c955ae20c80bcc01e410f2c40c80e324640d23386f6ce5be33a6fadfa29b1060636c6ea3d320001dabb676e4346826e12623d3823d1c22bd3db10000ed4f04386a32c5a82e2000ed413ae28b2d2cd9b50590001db3b7a3423cf603f07c7650f00076aedd6409572ee6c0400600701db43487ca9e8ceaf743ce65d839a764ecd3f0d319c9c1883749e00c29c2ae33a00091847638aba9c069898c40003b712a6800b2f79e129a9c1945ee001e68065ee590b2d5d6ceab81a84886abdc004c5065574b4af7000ed5db3b712ad315708f36f29a439943b0058d63a7014ea0d6ae812412021cef95f0d418d173b21810f00076aed9db8951032369b08f43cec1d8bb242a869d9b7310e2493f1a633a34c673714e09b9b90a35d09a48f90a3bf2bc1319d000ed5db8953b07650f2f76c40c417b615d0d80ce9a0a4ebd98803243c001ba3666cabdde8af70000c8199df125301b318aaba5ea1a815,
  0x9a2059541a4a6e33a59b0a621334344cb0d0001daac166421d0e108060c4135273a9127c3787561a398912af438001db3b78e00c113b4611e9cc348681cc48957a73000ed9db89a1269c1370a3620001db3b712ad1da339ba3c9a847c704e62a05d0e615c9c924a4a1112505fa184348553835202048c7392258889c003b676e255593323be7844780119d24c218330840ec0b1db362029b25380d34f8c786b00a5c867a6a2451c139a1c000ed5db3b712a879b988f0500ac1699005c872162e202021d739e493e0bdb957f6e34e0d899302c040003b576cedc4ab737368525888f754dc40cba96e4040f23107ca006689a432489c35d3e020001dabb712a0459a39b0d66480981689c6919c37b672df19d37d966df9bd4530c2c2d6c9260d08f9880af606c40003b676e2544a48d0920f6b8040662d1c47d7f3c8ebe714a6a6f4e20e42c02471a599936f405830ccb5b21a10e00076aed9db895438b22161d9,
  0x33a23c4408942a860388706a48680800800c00e03a1e6c6ec1f2bb27669f86986810e2b835c9f65ab2884b0e61a3980800076aed9db89715c23c1310895ec413826a06d1c13d9231cc39d620ae000ed84b0973c277c218330767361c3d1a70191fd98f8a02b8003b676e7c44988f3da0fc341e10860cc1d9cca9127e3e868000ed5db3b72113244988f4e09ed3e0bb0d0001dabb676e255b9b4611e1a10f0100500ac168ae858641998873c8b9db904093edc5711b105e058eb993a70040003b505cb205700076aed9dbbb012a1f9b1bb27669f90e0280560b486c2c0d0b88843104e09b85c8b84e621d350ae94d27c359c20d0001db3b78e089c47a7b0c82b9280ae000ed9dba1496223c70a7c4f62ed3980007a12434273a9127c358870ea62867b0e61a4883400076cedc4a86838c23c3219302c6c4d200a0d0001dab474292c40caaa0d00b8864a6a9127ebfaa80ea629f4cd12fa9cc003b712aa94e351e,
  0x76e7b46789319c675381b725d21d2424448e2d8f880076ceddcd89311ec046a8dc4e08e8971ed000ed5db3b719c43849a7025c951288dc33a001dabb676e1e4478280560b4f1aea17a19643b3407a124e633698221c3c80076aed9db895138e6c4787336815838b34436fbd9919aa1a0f415b9172678dc92bc39609c4e00076aed9db87911e0a01582d3c62704e00076cedd9908f0f27b03c80076aed9db86811e0a01582d21a78cc80655d41cc4e068000e6d9a30424e640003b517b21c4e02e982ab84384a66c2700038d626e6dc62d842621c4e00076aed9db895028d81cdb3211e7b03c87c0c06d16dccc6c4ce9b0b3f0d06fc4919036f21c4e3016083705b8aa4749e097068000ed9db8ce13826849a6c25c91d2424416c270003b576cedc14814736cd04988f37ef80573016083705b8aa4a29e097190000ed5db3b7138338870934d84b92a2511b82b8001df736864210430671f43400076aed9dbb9b,
  0x9434c003b576cedc4a87ea714f83c0580ccd1047c4b79755ab907c9e06390eae4684d0cdb5400780c8e484b870b8a589b04e8d49a9d2f692d543400076aed9db89503a23c3400880e01801b6832805c0b1a5358e9c053a835aba0490d31bebc03c8600f862c0b80076ceddcd89c12623d808d51b89c13723a17237c000d33681c42b2231a6001db8951a6054d69b77cb3202ab8d68021dc606543e8896d85e1a6001dabb712a09c1482e32834c0b0150cab6da08d3000d000400631c34c003b576cedc673104dc24c47a7023e77c130273032be640e121421d3909c00034c6fa394743003c80076aed9db89568c23cca36b7153440b01534a6c5d380a7502703cae80d07c41402b05a7b5750ce42a195382ae54c5dc2192e90e748e585f31633d23a444902d83400076ceddcd9ed12623cdfb010be3546e2384e08e85c9ed0008543005f9fa6690a80033a6fd0a80076acc83e0603167c5571bf0527c4003b6,
  0x31a65c32cc604209665ac992221d63010000ed5db3b71be6404988f318652bd86598c096659cc7f6cda6549195c789540270aaccd648871be001db3b702c054499a5320001db3b7018650cb89302a0586f9b755d21c21bfb58837c003b576cedc1382912678421cab5401ca658df00019a9c44c0e8001dabb676e2543434632823dc54d102a058d29b1014e9dd41ec0500acf20df3681d15733338e1284386598cb1a6599019c435882704dc2e05ca470d0001dabb712a6d81739b668b6d0c8493781d22fac6320674868740007b4c8190000ed9db88773623e58d2f9b2c04709bc000ed43e06504e0b9d11bc82c17ccd33b36c0002b07136888cda00076aed9db8950fc62c4782705c37d0b1b60cb3199a04b07a7306f80076ae6cde05e424e31c59c6092128e6c8796d12e989b600037cc5b3496012c1e87039837c000650e437c6f80055cccc2508766c62c000d373712e95b8d366e3043a131be001552ab,
  0x1202540b86873602003027356f35d38467507b045a137842480b079340271800dc4f94a40b80076a8f013bcd02e1180b80076b4e167061736ccc1382905c1f5ba02b05a118e041c428b60300695988ac45a1a1252c50c52f0eac0e940db63c184003cd92a37c232d802e1f43e80076a0a417006006d9e26368aba190b93561be001daa1402ee9dd4017000ed5db0900c34783105a0fb2865987b6f4fe6300680500ae039e3428ea1d38610009e91e0060d0001dabb676e2404a86173602003407793321d3827750f34231ec11684de109202c8483a86459a184003b576cedc48095428d19cdba7750ba26099e04e0a4230170560b5981d7980184250929634a2aed2f2e4c14072d90d2b343408b60636c57a4a4ec4a112861000e6d74b002361a0003b61207b1cd88b42624a589df758d42a2017000ed5db3b712ad1dcd88f0207bdacc946b005da28881121a0040060061d2039f03d80fc1f3a874e37cda2d2,
  0xaba5ed9b09242e4388556e4ec184002a838412c3b80059c1a5cd9c03826f8c7ccfac21222b8052f81843dc7e42e8ed9b3066244b03080076cedc4ab9ba508744789242f5b8682760c2001dabb676e2404a86173605c1402b05b070d834674eea1744c13d0118138770c46516c0160c06903c8560fa7b4dfb012523711d017000ed486a150fa0003105a0f2188003b712ae6c3eb6f116db83b99402b3440b1a40142704921a35a2f402c871a61dc003b676ee6cd9af411f21c5eaef4301c04e00076e2544e39b1248690e8770ee001db3b7366e6c4988fa5e0640c0d30f6c150b0706048608f8575c22700039b42624a58a12aba0646986399e1f4003b576cedc4809502e1a1cd87d04e0a40300379a6adb404674eea0f608b784058d000a35a249091df0be10d50017000ed5db090664851a323c736181d3827052ea1e6ab20f21182d0563d8650df88b02a7c4573006023703e800988b79bd079000ed5db3b7,
  0x10625008096114020010208d668003004000ed5db3b7120255cd8176db2982b8080500ac16c1c428e9dd42e83d0118138625b01803cb300ac1b50b008000ed5db3b7120255b685c0d00200300304e0a4171ab6d0f34313a708cb31d41ec1166a5b58166d8680051ad12477821cf2abb31eb345f010001dabb676ee5dabd1f428cc91e39b12623c023a70c009c14ba80f2f342b04642c6f83685c000ed5db3b712025430b9b0500ac16c1c360d19d3ba85d07a2608460f61b42b86c43a172589c2aba0642583d0ee5ee68857000b62508570ae001db3b712ae6ce01d70b927c2e84a5b22290ecb1aba038b907b000ed5db3b712025430868010018018270520b8d5b6879ae9c233a83d822ead9a96d6059b61a03b8028d698f124778219732e557663d700ca1b4c4d280b905624914890a003080076aed84821468c1a1993a704e0a41706f0b8ea1e6ab292a118051ec0ee22eb0848ab6770309c337e7122b84b,
  0xed9db9cb12623c3f91449e95c6e1244c222c003b676e25c40b1e11e1ed21b0c24821d342614cc2dc4500014a35d2507b000ed9db8da22a24c3fa584cc4903400076e4584a03530477d288611b81c92a061000ed9db92b25824c3fa680c4001db3b71222398f07f22c36c6d2511b835d30a471622a636c002be57237061000ed9db9151b624c3fc694cc9148905c000630c74d10ae001db097102e98c744c896aa0e01bd8eb3c42581d8715f0ca0252584ad34055000ed9dbc6f11e1fc8b2624a2370128007c005c004a08e421470c4f6344a808000634c488a008000ed9db89575e019540773806f40e87f0e4652b21c3a3677c490082564b134006000ed9db88e128c488b0db1b49446e27c1642c236c002be57237008000ed5db3b773747847ba9008ebdd5ba6742e75ce398700b1d9e34d336d3da739a7325c01438167a5f9c133e7b469a6502204a22844855310f32bd804000ed9dbd42126e5dab804
]

private def stream5_1 : List Nat := [
  0x76f13c4988f0ff1c1312619d84488900076ceddc489311e1fc6fa604c248c8a0001b83551e8df000ed9db9d71260d81b9c25f0ab83abbf3aa2a8003b677a3a04b88113c998590844e09b05509e000ed84bbcd3c2b70410840b0bd46c00077c3606d24317a001db3b712623c3fa664c29a05b8b2000ed9dbc721261fc70bbe8d24905ba68160001db3b71aa38449a6c77c4904e00076a09c1482e08d2224a80c31c0459a18909624172aec10e240003b676e25c483e08b223c4189c99e6600780e0ee6c63f0684984913ba6c1aa240003b712a7643681d45f244491df138001db0977c00056e0583af5fe3f4cf8e46643400f498cd84f1241089b04800076cedc4a8330652dc47aa402c642689b136f3c005075a18b744903300022c00cd1a66ad4ca1c059c22c003b676e25c40cf0564a9ab088f36f1f82417c59cbd8b91b11140286d89096a22c6d255248998609154d10e04580076c25e3eccf5bb25843890,
  0x76cedcdb1aa11efa1fb8460864b8ec2ba9e8c860811b1d49d4852b88880e5032071f46d8003b676f53e1c087108d8ced08f82012c1a9a7550ae8da44707313cf212a22a46a8c9b6000ed4850ce19e9a4da00076cedc4bd08a0e23ea784608b40d7d2c03d20fcd980076cedd160930ba8bcd800076aab01382e91143a259ab000ed67a90b216000d0072668b70258450b075cd000076cedcca89311e02916a2e55017425a2c87068000084105400cf000a06cd16e1150b075ea592d0ea935270be25a00165a2c320210cd80010c210089a3a8c444003b576cedc4a87e1100add795c15475c740360609997c2ae1cc1d531b0d3a8444740001653407406d154664003b676e21c4208f34e6880718800075ce00310645f0bf000548650190583805c0003b592a0ba3d15c000ed9db883a9823dbd22922e001daaa6052118e010f000ed9db87e1114d53188f4c02cc8791747c2cc003b676f1c07087f4c84b0003b6,
  0xb07641b800040b716d47f0de21043c3861e76825bfb9e8aa88b3f48de05c1600076cedc3a85838224c238375d6080003b576cedcd31b38b322e14b4712623c1001f0540b2474b20c81796db358141944219e850b7486109270cde9e8125806b0202f20d74b97703236d414a80f740880c7c81f000ed41303106075c9c00076aed9db8972d423e9f81903c6b169b371a011c9f109270540a31f78404d9e99562c25614d909000f507c94a9f08184c13850c4e0003b736c598a81460807dc9c13e26c7e89f0007a91107ca0636c001dabb676eab1f7c8812623c1382e00f574029982d4178321b302a069e09a932a6b042021328cdc358437d06cc003b676e6cc4982166ab6c230653b06cc001b35b46cc003b576cedc06001004fb22c09311efbe7855d00a0ba1f0640bccdd6d1b302a069689950d66d8245107d0be2a78871081160841134c7741a9b457513c1c9152543988d1e4a32c9caf14552c698003b5,
  0x3d47a40b04456e6081c1bf0006c0272a934cff42ea2b09c001db3b753c43d531c0126039620453780003947f99c6cc003b676e24c47adb45c1c8d300076a09a9a2ae314ebc1a83186aaa80799c000ed9dbc691261fd2aa66178228003b612e8be6708493003c074f966a1ac191923b82282e05c00060c2412f0021d4cc00f01caa83d87b000ed4133af6672296e15c09c1be3f8413275544380d3074fc3daaa306001db3b7aa624cc1b3501c4bc003b504e0a64449531c03097829000ed41747a300000162a68fc0827a12f0006a0c48868fe104003b676e08000b3353e24c4799801c03d5507b58acdc20858300794e088706d1fcf48b0040001db3b7a201209789311e935621160827a43d80076cedc10333126cde3e85845f56043820000edc40020a66a7cce48a5b800426c7f0de638431938fcb948b30c8de1ec10000040424003b50520dc00a9f05866007aaa096cd23f86f8708ac1600058acdc25845,
  0x76cede7680e1273ac92bc85884989280076cedcec460374aa4498308c70b22783617eb141080c34a3a4000e61d29712d8bf17e0000900cad8641e795d0003846e0d547e9ac5594400018c508a07e097093063000c21848d70c6001dabb6122239f7bec55801eae80504e0b8cc0640bc6fc0a81a3526b0ca821328cdc359c40a2210aebc10a2001dabb676e18df43af35525c47846086121fb8240a30420892e5533d190d5d1d4510853f55711101ca068543e8288004ea28858be740cbf89c94464a510003b676e244470851090e0401a73b545825835369046084f422c576881624cc9848e95e3c8574000d91782e62328664a4d8a23262c4000730ad2542de8ca9064e550af3282bc0015444738e4cc7d9f92a6bfc8015d2c4828ae80076cedc4b88102e4b847a664c22b48ed193c871c005503b0fa0231c4000ed9db9bf1260856daad0ca118ec1bf000ed5db3b704f41d6d33712623c22d0308f458422b9,
  0x1622b5308a2000ed9dbb1e12623c3f8c1494934568b14c22d4002a63906005295c0031a09c19e89e6405a97c150000dfc7e89f3d0e20a2486931268a514a001db3b715029d2289311e1fd2d25d1442dd308a20014405f46916421a0a1e6388000e01bda066fc003b676e1c0390935aeb6c0f05d31f3566919e3740009c1d72e40d0179d33a01c0d480016c2dd2e111000ede3508002404488ac51644685ca5d16a001534f031d4ce3f0119e867a279a90de6256e3340b04bc01869acd2603a803000ed9dbcf90fe1d6394ea15a5fd2e8e10d2001db3b775e00ce0aab1261149103a8b0bd834adb31c1d4cc47217b3b45aa460060002451025e1d45e99825e001db3b78e024c4787f4c22f05c8be4ba28921a450b06519bd1c3140348b2c438a468d480019e338682826463c8802ff2c40002204b3c04fc003b676e03c072aa12611025ac408c120e0ce61e07fcfe93f1e000154c4b012024001c937a0d0af000,
  0x11e114233345f02fc0d0150bc175e81b2636cbc4208278ab40728e5000194ec04508c71c061c53a60680a9950d665197864a166440e191000ed9dbac5126b100e0167a06b96041b08874c0016d0420700b3d035c5a8cc41b0c81119b9c7000ed5db3b701823ce28bf0340562799536443835d5010465197ad00c8f14c88e563293c8c1c5000ed9db97189cb14499af588039e82c0836110e280076cedc1a04411e7941a00076cedcc2c601261fc00aa69e063a3f2e036b3d22783216a7885391a4ba6840019030a614000720e08907100027e12d628c1000ed5db3b710025c5447a11ea88c74958f6004134f489e678c80a2342630378c12381c0c68e24c292d210a40de001db3b79ac7523907f2fe47056a5d238000e11c006c624003b676e4b44982134a304003b576cedc4b81102423c540a504d1fa9995c9e913c510b50decd0c4adc25e1a6b34ba8ae1d59aaf15ec0e05400076cedc538a212623c3fa5d,
  0x5680e0003b676f5ee843af66eb684785003e0540d2d132e175f42ad10c070d3c1a1880e68841713082600a10070400ba8380004048390441a310003b522c42a7a098000ed9dbafd55023c1ac47a184cc7d8393f2790a994e5fea74b1839000ed9db898126084061a5320ac5e083c03c7155404b078001dabb60fcebd6d50866e4fc0a843090b46861e05faaa0d905d7c04689711b4bec846910a1d4a22092892a426062284130001db0977eec808d0ea22aa2544154234001db3b700e24c1096a078120e6c5b0dab6c0a9677a53d2279c422ac94038000a06617e81503471425817550079e81ae2d4210cf3e17ee34a090be16226190a501d46c944a88506310b50008cc3fc219c5000ed9dbb3412612d6daa80bc078cc198000ed665d08098ebc03b375b405421848108679688ff2d46c97e8d221c1b42590a551049fbd3f1302c60328800e0009e1353fa6c8002f38543fc7d1fe40c4d87f80076cedcec093,
  0x864a10aa00076cedd9b8930c90fa9597201c03cd69530001903323629c001da82d392cb825049af84cc003b676e7504988f0840f9622bd3a00e80caed5ae1ac8d00076cedd56893064b6d7706b22c0007c94a9f0a1c500dd62a280003b676e1081d8933ac1902f33739cb6d6e8120d607a82c1f57441c003b676f190f58935880ec8200076aed9dbd7f38023e8102f1ca208cf1d03c8420860ff66e04a8296e026400211d636c5407f0f73f8810a5101000ab42f05d81937c8000076c3487d83c2b4565921412ac8447f80076cedcaf9556483ec003b676e53e848e50004d09914740a3480020f4165601e0000cab7168815072000328584540e0000387fcf78c88070720840616d00e00072d080b00556d2d1108175f4039000ed4231d80b104e07807018cdd6d508086120cf08402a3fd7e90e19cb442590a0ba6c9544127ee2c541a8828e01c003b676ed8c499d80b019609c0f8210441e1e20960e01080c,
  0x1127803a8724646551a06c0b12902f53016418a8a91f4ae93c56075000ed9db8498b2b615589311e2582c57c46c8c83a86b5b31061e22f02ca8e212491b63428c075000ed9db89345f2902e85e61e2c83131e1b493d2b8b11b40002a04d09e6d47900076cedd9b99412623c253368566c56a06b048114231c25f01741200076cede158210487644988f428b503686a5f43c8b72b87e253ca34313e44e4764d3770d69ad824000ed5db3b712e726254752a823c2504b66f3cab5d7c3cd0e02c0150aea84be05d002b651a00e0d7270d14fe5f0209efc4287850a8010d638c7c73942000ed9db95a29e534a30ed7c6ee1ad1366b6a29ae4e7882f6cacafc416508a100076c558fdbe329656800136290a2a20c2a40c3e8ab00076cedc0902112615d6c85d2a8001dabb676e2044208266c23dfb8e725cc847526521a9ec5b0ad23a708aa3ba7e233ca7946864a2cf90f21e4001db3b7002338bc4ee7e233ca7946,
  0x29f418771f23ec4d47700076c6c9ec0ee3e67d8a594b0003e14f4917e2778b516300058eb352b55610cef16a7b06c8770f83ea3e0001a32d34acb680076cedc00aa82c610e1daab29e015f8cee2c6000b19de2d458c003b676ecc8e09d9ae08d84988f094cd02f2322e6b643580d328034003b712ab0ceec9d00221c6316d9dc1955383d0934ed9b43f2d4318003b676e00487d7fae024c478da6685c695c3e0bc1916ca3401a1acca16d0000146d57f66c194332a75560f69d8433985a9f8bd89783b8d91f33ec7d4630c6000ed9db94f29a7d9f10ee2d4000d93d82b23b8f99392c6001db3b729e534a8a8c2b4002222062b2001dabb676e1280097255624c32066acc43eb180e5b2174588ce21a4393825923e3680006216447d2ba4f1622c4003b576cedc6710d1269c13711f1a0001db3b712b194e4c4a092128b94383c41d40885731ccb82e801110b64d100e0ea001db3b712acd15988f0026386d088,
  0x5bb0f288ad6788b020fc410e09e46e8de4b4930940eb4b73d04d870000ed5db3b7ad6054089af542679ef8d121a4386d14f1da518a83b86b5351ad8ec000fb5f32082ae561951492987ec6d00076aed9db8950fc7821c1e266cfdc8f8e74c69fc868d0000edc4a8650961297c4383c0aae2081c344340595181ce070003b676e2543f347aa0704ecd7043423c2e84a3c43c91a2d95560343501c2b26880680076e255619dd93a0044396f2b2194331940dab640743e1880f424d3b87e5e0b50c4000ed9db9c21890fcbc14f85efde189f22563e89c93c26c7e0f984323e46e218c4000ed9db84a1b51506243c11e0695c03f29653ca8a0026a3b078a026b4f748da8c8862e46200076cedc0a9c13b224c478da0342fe959953630fa2a05e0c865035b201ce9712d9282b2002221591f481ca580076cedc4a8c6112220a700d0cacd01e8493981b56d8162da005541631dca79f8c1929e4e6188c6000ed9db94b,
  0x9c23c40d9953581ac444ff21a31e2094b29e540a33e39a84c1dc35a6b6374003b576cedc0acb4126cd0328f101f4f56e8880bc174e88b1460438868824b24818a31d1ba2c4003b576cede2916b9030f84988f0bc1921e44166f029790217be1ad6e8c75dc4348cc801e2001db3b718e53ca83e351e4d863800888a3ca49fd3fe7ec638c70003b29d845ae0210332da1d8001dabb676e3784988f0943acd788466c7a8f384708675c32866073420ea9c20da0440dbf72966b07392e23653ca81466433d0f90ea21a4d93a9f81363e9488ec000ed9db81502c24e842c5588764238eb000ed4172c566e79abe0150c8218d519aaba03cb90de000ed9db93339319449888096128f357c10c1c0c7001968641e098c01e0382eadd0e0001dabb676e3b006012042638b407033cf7c8690e1a2368a78ed2a0519dc35a9a8d6c3800076aed9db8700500b9d7cb4126054d72cf01e1756e870000ed9dbb3412711680858,
  0xd6320003b676e25c4091911e4c0ca2ae0ba1297d2d9468cd8238430d6bd4ea2dc9b90a008c257ee5d0b215f24c4b88d8d9872ffe1225f19a322700c8000ed8a7064964220980002325948c80076cedc108935b21782e99a3240789400076cedc8c893094aa80799a0bcbe82384387a7648c80076cababe14e2a62208c80076a0a0e41bd09e13c003b676e76d719e012623c431e20875f162b3702a1e9e02bb3190ac35c4183046d8c30b64427c4f8001e21407d03dae0125701dc5503b87d0003b6b8c430650347647d000ad6a84088f1000ed5db3b73b624c478863c43c40d1d766c194335080367099b83902210c369e03aa52dfb88825c770d62b09e846c738ce21a9ae7289b1360002501a034001dabb676e0ac0902101824cb219078203d6ead00da174e08f1000ed9db8de58acdc4988f110054320663c0668e083f57c06c0d2d02e4174072dd034001dabb676f2d21e09311eb7407bc487c209ef864,
  0x643034518a91520005c0a35290cc5180076c2a53699f1102a4003b77b90e4ad94d1862a54c29352432c5480076cedc43881846418afbd77ba3d09312e87297de099f9b02207a00076cedd5542b11f4fcd3bcf85e535ed8f40003ce8403d2705f47500016c0f4be974270046840b60003cc0897416c0c19b8f42602d8003b676e25c5b130328ab81893866c1b03681b384be9fb97608649a069d48510966f0fb28c2d8003b576cedc4b8811e8ff0478d3328ab9fc81b0624e0d89765a87bc3606d81a308e12fa7ef109dc35a0864b873b5b3a8c86144259bc3a9eb9467b89787d90d16c9ec5b00076cedc3306429c24c9c19a1105c80700f35a3d00050858a4e07980076c4643f3aa756eb099541009474fd0f41e6408768001da4c5e520118430800299534504819024124080035c5f6d75afb5e2320009a1402767d06c80076cac9dd2b001c220d10cd000ed9db89725023c6403d2ce5a5520112601756e234,
  0x9f624c4787f4c09846b0af244941378b815e001db3b7a3624c4787f3024b130a60246330003b712a134261c85b0a98614d1002d6a358cc2072e1571380940c03286d24c0f4ba0111fabe8219d41c8134004277fa0387e80076cedcbd17485003aa318a7fa4c66d95f2c04187e95186ef769d8e71c82228c4d81c8001e983c2b051506131000edc4a8660467097c334086044ea4282e852e210fd2a249869b3684d08c9300076cede1295f85c580834377ba67c720889ae498000660c84089c19a2e40388180076cedc668115660f424aa4562bd8b490220610c23c1d3a90a1fb1d701d518b09580da62a6d8fd29a54610c2629482d0629c198330003b612e774441a201c629fe85d5f440c001300c92c844902000ed84708810a78c7a00076cedc4988f0fe9893092e196001db1e05be2206180076cedc4b8302700c5d788f0b01960e52c3841757c23488410cea94b8503f47a3367ee06e128e725c5d8afbd7,
  0x11e7507e2ae3cc19843b30afe0febe9760ba06d6e80e2e410978af80d60fc003b676e10c22093afe19832ad15f01b47e00076cedc4b8645a2ab84784a3ae194369c25f010c7e1e09b70940cd3f8ac57d6a08786cfdc9711b6429b4730a3146002720d31f8001db3b71ac24c109a5174001dabb612eb740f0c73344346882307f10421176132548a52003fc3f0118001323dc7f20513200100c4451a4ea02a8e4b62e84c800132f7c4b00076cedc9109612e08d6008f358220118009002c88d8c7000ed4868d118e2744ca5b7d62e900c40274264003b77ad0a0a31509bad71e9bd5244000ca1920c806ccd1d42ec03c1f1642e40c08300076cedd6289308eb108180076cedc4b8d6022054ba03d1c81983283955d38436b365f410ceabd9851094a3155860390003b676ecc0eb89311e1295706433558c1f976afabbe7b85d0d63457c3be882390003b505b420eb84a092b146b0000a4150281c80a8001db3b7,
  0x7ea394211067864f49a9ff044001dabb626c0ec639221a24346a0428829644c9521f2528ff099000488ea122000ed5db3b77eacbd5b88f8821ac442f28ba190868d44b24d8001666684e032934000ed9db89366ab6c238480ca75c930001923294b8c9000ed9db8b28e41fe3e4704ce2f08c00076aed9db8970ce174868d411e9651911f0e63993ec700ce001db3b729e3dc7f20040a528830001cc4e9009fb294398001ff50a4dc730002e4cdc980b40007283d06e5a271a2703d146001dabb656a6bc1f8301d4cdcbe81120c1983203a78267cea1e611021c5185d3841accacd6210434688ba4a49552d0b4074001db3b723039849a6d4e23845da531740023c4fe0d628c003b676eac44983d3c40fc003b612e2e80899f79e5d0440e507a0fc1081e32428cea0fc3cc21d6e85d0da7000f000086110bc8fc000ed84b864146be4f306510ecc16e85e14600025179afeaa8218659c73905180076cedc4b8a3,
  0xec0027b93c000ed9db8935c84b865b0b1aa084003b676e1302d89311e8d40c145024084063682f2690444e9118060003b576cedc4b82e27823c461460babc5ab0430ca060ea83d030001db3b70732d4ca09311e1fdab4723d2370708884ba518003b676e25c47a340ba6500b13b1e84f22793c000ed9db8821082c8479411188c8a00650300481083d1f8754a280076cede804f69e824c4412e3d4504003b676e24c47a344641768419402a5000001102a06cba81b0000640c17b02804e844fc030001db3b789e24c47a352802327a19e2524f4f11e00864f4001542785000012a07a7792c92127a001db3b712e23d1a05d3280589dc38a2649c70b16278001db3b716424d6312b25c32d288dc276001db2204442209a8000a74382980076cede850580ac2604987f014b716d06c328d298f105096f809547789e998440a4a8a1580043889c2c895905000839069051f20001141e2dc208098993ae0ecf3aed,
  0x12623cc79ee70b1d15ab86228e1dc4114000ed9db82f11e1fce62a88c51c53014d000ed9db9c395aaac4983b78eb09e314a0000d4ef938242001da90d19c90120a3f1702e0000d519c32c3e00076cedd84893236c2c3980076cedc3986a0e289049b341108981e87a396b70218929721c4000600f93303000076cedc4988f57a0656bad50ca23177bd0a1e4867d0760014cce81d607c0d55485407c000ba01b0254202f80076cedc2e85f12623d789d408616c0018d32e0482d00076cedc4c0251261fc9544f4cc2205254504a0002d5366f2130003b60ed0f80a4fd36a88c2e8881e86e1ba0b207a46c9592e5c69443287a6ac050003b676e2542605b33423c3ed2b0da194c9d2c028058c82a7292775f708910e7900a00076ceddf014612623c9492e62c9c06a949000951288dc28c001db3b712ad58479dd4642243e80076cedc3b05e8b823cdf2e60981b4328873287080b1907dc1f40b8b225c9452a0dc,
  0x76ccda3c84909405abe2bb2ee6a81d82e0342204f81a00091d280d717c001db3b711e1fd312678e02f0003b514809c1712b5be6e03291b49e3845c91f4a95829c0b90011629c2ae32810c971463970148da501480003286c26a274003b521a3381402b05a00a0e19547e900cd0e113a94c010009e82046e53a0421b81080076cedc4b88166e7984787a0920f4f297d1482222791d24e985290bc102001db3b712e204f394444223d308be1722f12b0ab18049d3944f1ae29127c088123bc7a8f6794a04520002524411fa40172f206e00076aed9db8279fb4ea7a1db12623e4e86e0420f4442e43ca77a27be080849c6a8002204a497241198000949106142bc003b676e2544408929c23d141c30d664c0b02a3621f8003b576cedc4a8940fc2204482a7cb47c0908f5ce8a2160cc754b100203d15f44826c701aa4b06e26497c8f88f02a0002250f11466453417bbb398046310b3166001dabb676e1f8bfc50,
  0x5592a8138520a057196031442638061bb1100440d02b09042ebe44f9e84a88a9c44980300005e0ba4d41880076cedc49a2144c220390c132aaa00502b000ed9db8805be220608e23926548580a89f3d19b1c410c76c9524c14e2ad2ea5315a068003b50560b40781a7f2a9a7802ea2ccb0060fa01e001da8500a860013d16658004060fa034001dabb676e149fc89311e03c13bfc858044091870348982106a32a0282003166caa8433f33513d0663355e203a2a80f000ed9dbac511e1259b2aa10c100f2840000ed421027aa8b15998870920f576842000ed9db83006224c210bc1984a4880dc66a28d20b091c0190ca042000fcc671cc3b21cc328a30840002f07a5b82759b84a060765f98dc9e8068003b676e2019609301806a9d2e010c0f4079e20e6338594f42362852f00f0001783d19a66e6502501566c5c40780f000ed9db86e0d424ccaae40140684349d3b62202483d2f077802842554068003b5,
  0x206b10e88598f2438421af62f5b80700076cedc65c4f0fe2b470a5d0b20002c2da5b867836072328655a5058000ed8440510a2001dabb676e1401382e75e24c479af5b52540b0590b1404c72ad5b6698230480e4222be1cf89e05c8eb17090001db08433c6c044050000ed5db3b7a5d5fe5408f05e31c1910c210790b71b67d43dc7f3eb40a26a7c032000ed5db3b70a01504998009c5b0440355b6cd4391d032c0bc1b3fd33c2099b0d421492d260ac1c69252706c5eac74918350010d0820583ae0d8003b50ba17a6a99e3ad3486a10a06b3cd2624906c2b125864352cdc3c0350006e809064000ed9db84907a24cebaed0d665929c7c1c648d91052000edc419380944d0930780da0f518aed7fa1280032d6f4108003b521a3520202b000ed5db09709410cf533558c2202e876a004346a404034001dabb61222382919aa7137c0b1b101434c1718b55d2745784a178cd84900f000ed5db3b712823007893,
  0x2c653e0cc3127209c0004d8580ec003b576cedc1309392a63a3f0b289e0bc5d8db1ce9316112404c001db3b711e1fd3026516e0bc003b676f5fc498463d404c003b6266220a1012000ed5db3b703224c4448609602c2c40e0945caaa01210b3b8d6d3b026cd15186507631cecc2d21a3446a10805e2092c90624047c33a7826451c533bc402fb5028f9274a54629433fe329959370160011bad51082080c94e46ccd832ce1032001dabb711a12c05c862ca16021972aa804a770c2026d68c92a30320f41dad5668214329183b30b4868d11a8420178824b24189011f0ce9e09914714cef100bed40a3e49d29518a7fc64948016001db3b75d024dfdac40b0001db3b712623d19a34108209190780cb3866d1ea08612c003b612f23d571e658d3e01dbbc4023e4a6157652110003b576cedc16bce90d4f449aab08810cf502d0001600707254e114259d708a001dabb676e6544988f014aa025ac52e2110c100e,
  0x1db3b712a3180508f5b20440aa3402c334ca06b1102240084301a76c0e03d2f03b80080076c31843be802c0444408901a07066b361a03e01e8430003180b0111880580001600a31862005000ed9db85d0bc24c479943346400b52b36234c0500a000ed9db91d24e23d8b030000ed4678ce21c4353525323a0b8003b576cedc143ce54cab847d2c0da7011903008e225ba028000ed5db3b7076b61b182705c3199849d3b60440a8661101241e9942ce5d400bf1
]

private def stream5 : List Nat :=
  List.flatten [stream5_0, stream5_1]

private def exports5 : List (Nat × (Nat × Nat)) := [
  (1405, 0x1000058100800000, 0x2000000000000000000000000000000000000000000020800000000),
  (1017, 0x4000e8004800000, 0x400400000),
  (1403, 0x9000000090000000, 0x88),
  (1404, 0x9000421090208200, 0x80),
  (1402, 0x9000000100000000, 0x8800000000),
  (1406, 0x438040800000, 0x0),
  (1361, 0x4000a1800000e00, 0x8000000181),
  (1376, 0x400000004000000, 0x1100000),
  (1379, 0x400cb1805000d40, 0x81),
  (815, 0x18400800000, 0x4000000),
  (389, 0xc21a00100000, 0x80000000),
  (387, 0x8208c08000000000000, 0x0),
  (702, 0x8800820406860c00, 0x2200000a0),
  (693, 0x8010000100000000, 0x40c00000000),
  (531, 0xc00000000000420, 0x80),
  (743, 0x408000020200000, 0x0),
  (757, 0x88100800, 0x2080),
  (692, 0x8008810, 0x20800000),
  (440, 0x1442100106060000, 0x200020000000),
  (548, 0xc000c00000000000400, 0x20c000000000000021),
  (774, 0x5000d81000000800, 0x80000a2),
  (706, 0x140a000002020402, 0x8000000000000081),
  (782, 0xa091800000000, 0x1000000000800000b),
  (797, 0x8090000091800000000, 0x0),
  (853, 0x1c000000000, 0xa0000000),
  (883, 0xa000020020000, 0x8000000000000000),
  (851, 0x40a49b10a048d00, 0x8800200020000083),
  (464, 0x18001c40000, 0x200000000000),
  (274, 0x18001c40000, 0x400000000000),
  (826, 0xc7100000000, 0xc000070),
  (465, 0x100a001100001000, 0x800000000080000000000000000000000000000000000410003b),
  (438, 0x40289000c000800, 0x83),
  (28, 0xa000000000000, 0x808000000000),
  (494, 0x1000000100000000, 0x9000000000),
  (717, 0xa000000000000, 0x808000000000),
  (841, 0x83800000000, 0x10000000008000039),
  (784, 0x85008ca3800000000, 0xc0000030),
  (837, 0x400, 0x8000000000008080),
  (838, 0x1002000000000000, 0x880),
  (866, 0x1002000000000000, 0x8800000),
  (870, 0x402080000000940, 0x800000000401),
  (871, 0xa000000000008, 0x8080),
  (758, 0x40a08010e00890e, 0x8000000000000481),
  (783, 0x20442000000000000, 0x50000000000000000),
  (173, 0xa883000000000, 0x40100000000a8000033),
  (412, 0x4000402883000000000, 0x100000000a8000033),
  (210, 0xc2000200c200, 0x4000000),
  (394, 0xc8000800c800, 0x4000004000000),
  (115, 0x402080000000800, 0x808000000401),
  (399, 0x1002000000000002, 0x90),
  (120, 0x2000600060000, 0x100000000000000000000000000000000000000000000000),
  (118, 0x510401044100, 0x8000000),
  (3, 0x4000000000000000000000000000000000000000000000000000000100000000, 0x400000000000000000000000000000000000000000000000000000000000000000),
  (5, 0x10c0a491c0786c900, 0x80000423280000a8),
  (7, 0x8000848084800000000, 0x480000),
  (15, 0x1980009c080200000, 0x4000000018000060),
  (22, 0x1000000000000000, 0x8000000000038000000),
  (84, 0x1900a491c0186c900, 0x800000028000020),
  (86, 0x400091800000c08, 0x0),
  (97, 0x14000000000000000, 0x8000000000068000000),
  (96, 0x8010002891c17821100, 0x880001483800800bc),
  (103, 0x11000114000000000, 0x80000000031080048),
  (138, 0x140a491c0e048e00, 0x800000020080089),
  (50, 0x140249100c000c00, 0x8000000020040081),
  (143, 0x1408590c04000e00, 0x800001228000081),
  (155, 0x8000a19c000000000, 0x200000000021000062),
  (175, 0x1d00019c000000000, 0x21000060),
  (177, 0x20015000000000000000, 0x0),
  (188, 0x100000019cc00000000, 0x4c),
  (215, 0x1400500064829000, 0x800000200000000),
  (157, 0x11408000000000000, 0x1000800000000002101),
  (169, 0x1001000598c69008800, 0x80000),
  (222, 0x80000001a00000000, 0x200000000000000032),
  (273, 0x19040439e00000000, 0x20040000),
  (299, 0x11040421000000000, 0x200000000000000060),
  (270, 0x98401000900, 0x20000000),
  (278, 0x802400000000, 0x100000000000000000000000000000000002000200000000),
  (347, 0x90804020000, 0x101),
  (367, 0x91409808810, 0x220000000),
  (381, 0x418403808210, 0x20020000),
  (391, 0x8440000000008422, 0x4800000000002000),
  (408, 0x15400590c6d008800, 0x10000a2100),
  (231, 0x11084598c69008800, 0x80080000000c3180),
  (410, 0x101840180000000a, 0x800000000000080),
  (300, 0x9000510c01009000, 0x90000000000200080000),
  (413, 0x19050000000000000, 0x802000000000000),
  (415, 0x90184d0801069d00, 0x20608000002),
  (266, 0x90800000000, 0x10000000009000009),
  (426, 0xc0804000c02, 0x100000001),
  (431, 0x4018400800000000, 0x400000000),
  (435, 0xe000000000000, 0x10000000000080007),
  (437, 0x10000000000000009cc0000, 0x4c00000880),
  (317, 0xdce1006, 0x402006c02000880),
  (311, 0x418000000000, 0x80020000),
  (30, 0x90584f0004000400, 0x400000f00000081),
  (54, 0x9000420082009000, 0x208000000),
  (43, 0x90184b0c02029a00, 0x4020800000b),
  (264, 0x8020c02040000, 0x804280000000),
  (31, 0x190184b0c0e049e00, 0x80000400040201000003),
  (64, 0x9018010c00009104, 0x400040000000000),
  (383, 0x90800000000, 0x2000000),
  (40, 0x90184b0c06001e00, 0x400040208000081),
  (386, 0x9018cb080e009e00, 0x80000400040081000080),
  (122, 0x90184b080e009e00, 0x80000400040081000087),
  (91, 0x190186b8c06021f00, 0x80000001104008c),
  (137, 0x1041900001c000000000, 0x80000000000000000000),
  (411, 0xca040e008e00, 0xa0000),
  (421, 0x1008200800003000, 0x20000000000),
  (434, 0x18080c00000000, 0x160000000000),
  (443, 0x1000098401041900, 0x40),
  (77, 0x1018480806003606, 0x500000000),
  (98, 0x11016429600000000, 0x80000000000022000014),
  (348, 0x1012401800000000, 0x8080),
  (190, 0x468000000000, 0x10000000000000001280),
  (232, 0x9042468607000400, 0x81),
  (292, 0x11050028600001000, 0x90000000000002000044),
  (349, 0x410c01080000, 0x400000),
  (8, 0xf0806000400, 0x1),
  (239, 0x10000001000420402041200, 0x100088000044),
  (318, 0x1042000000020000, 0xc8000000),
  (353, 0x108010a00000000000041000000, 0x1000000000000400f),
  (302, 0x8010598c0c000d00, 0x80008100000c),
  (104, 0x1905011840c001d00, 0x10000000800010000040),
  (2, 0x90504b0c0e008f00, 0x800040200000081),
  (272, 0x800000428000000000, 0x10200000000000000000),
  (424, 0x4d800f808204, 0x20000020000),
  (441, 0x9050490800003008, 0x2022400088801),
  (446, 0x9000018c01049000, 0x0),
  (451, 0x19010000000040000, 0x81000400000001000000),
  (164, 0x9050498c00049000, 0x400000000000009),
  (180, 0x90000491800000000, 0x10000000000000000000),
  (161, 0x10050418400000000, 0x90080000000000000000),
  (167, 0x9050498c0c000e00, 0xc00060000000089),
  (392, 0x118401040000, 0x80000),
  (283, 0x1905009c00d000c00, 0x10000000000000001140),
  (110, 0x9050498c0c000e00, 0xc00060200000081),
  (192, 0x9042000000029000, 0x48000000),
  (225, 0x1042000200000000, 0x22000000000),
  (388, 0x1002021200000202, 0x80),
  (416, 0x90524b1e02000a00, 0x81),
  (51, 0x8004000000200000, 0x40400000),
  (433, 0x10000000000000001840000, 0x1000000000009400000000),
  (452, 0x10000009040910013840908, 0x420001280),
  (151, 0x9010000000000000, 0x80000000080080000),
  (6, 0x90504f0006060d08, 0x408000f08000281),
  (55, 0x9004000400000000, 0x8a00000000),
  (56, 0x9010801000008000, 0x8800000080),
  (59, 0x1080000000000000000090c0000, 0x804000000000000),
  (209, 0x88200000, 0x200000802802200000000),
  (228, 0x9080000, 0x20000000808000000000000),
  (250, 0x20202020000000000000000, 0x100000000000002000000000000),
  (254, 0x2000202000000008d2c0000, 0xc0e802200000000),
  (255, 0xc60024002610, 0x400000101),
  (256, 0x90504f808d8c2604, 0x40a000a02020881),
  (259, 0x9810000088003000, 0x800000),
  (262, 0xd0504c008c0c3400, 0xc22800881),
  (159, 0x20002048010801000000000, 0x80000000806000000000890),
  (277, 0x9010a40084003400, 0x2000040000),
  (281, 0x50504d404d003000, 0x2804000),
  (306, 0x9008410800080000, 0x4000080),
  (333, 0x4c0040000000000, 0x800800000000),
  (341, 0x90008104000600011840000, 0x400000014004460001080),
  (321, 0x94404d08030e0c00, 0x80800020c000081),
  (35, 0xd400cb00030e8c18, 0x200080c001081),
  (241, 0x2060000, 0x80100000000),
  (116, 0x14024d08030e8c00, 0x880000020c000081),
  (345, 0x82100000000000000000, 0x10000008010000000000000),
  (361, 0x42120000, 0x10000000010000000004002),
  (354, 0x442cb00439e8500, 0x9824004003),
  (237, 0x439e0000, 0x8009c00004002),
  (197, 0x14024f00038e9c00, 0x880000090c000081),
  (330, 0x10000000000000011cc0000, 0x4c00001080),
  (195, 0x140a4f00038e8c18, 0x8800000b0c001081),
  (217, 0x9000d0000000000030e0000, 0xc0e000000000000),
  (111, 0x90104d08030e0c00, 0x40000020c000081),
  (221, 0x90180c0090048c00, 0x400000808000081),
  (234, 0x9000420052008000, 0x800000090),
  (235, 0x90184f00030e8c00, 0x40200080c000081),
  (176, 0xd0104d00938e2802, 0x406000d6c008091),
  (220, 0xd0106e00938e2c1a, 0x406000d6c000081),
  (154, 0x90124f00138e0c00, 0x400000a0c000081),
  (240, 0x9000410801088100, 0x4000080),
  (158, 0x90524a0a12068800, 0x400010000000083),
  (78, 0x10809080000, 0x104000000),
  (295, 0x4004e0000000e10, 0x400008080),
  (303, 0x4800d0000000000, 0x800802000000),
  (199, 0xd4804f00090e0e12, 0x800000f04000181),
  (204, 0x4020000000a040a, 0x2000),
  (216, 0x200a0000, 0x800000000000a00a00000000),
  (280, 0x600000000000000060000, 0x10000000000000000000000000000000000000),
  (193, 0x400090c0600, 0x100000000000900000101),
  (236, 0x810005000000000000202e0000, 0x10000000000000000000000008002200002048),
  (242, 0x9000410010009000, 0x800020000),
  (181, 0xd4804f00090c8e10, 0x802000804020081),
  (233, 0x9000410008009810, 0x804020000),
  (168, 0x10001000094024700190c8a1a, 0x10000000000000000000000800000a84123180),
  (194, 0x1002000a104a0000, 0x0),
  (202, 0x218000000000000000, 0xa0000000),
  (243, 0x2c0000, 0x4040000000000000),
  (257, 0x4000d0000000000, 0x8000800802000000),
  (304, 0x100000000000000000009cc0000, 0x80400c800000000),
  (252, 0x1402, 0xc800000000002000),
  (83, 0x9080000, 0x20100000000),
  (213, 0x9000410000809000, 0x804000000),
  (227, 0xd0904f00098c8e00, 0xc02000804000181),
  (258, 0x900000001000b000, 0x800000),
  (198, 0x1d010000000000000, 0x2010c000),
  (149, 0x40000006809b8e0000, 0x10c06104c04000101),
  (34, 0x100010000d0106e80998c3c08, 0x10000000000000000000000c06100c64108181),
  (251, 0x86008, 0x80400000),
  (29, 0x10000000090124f00098c0e12, 0xc00000a04000181),
  (62, 0x1012000020020012, 0x4000000),
  (185, 0x40210520c2000000000, 0x8000000000009010e0),
  (57, 0x90124f00090c8e12, 0x804800181),
  (179, 0x84800d0080048204, 0x800000000),
  (229, 0x102300200000000190c0000, 0x804300c00000000),
  (261, 0x8a240000, 0x10000000804000000008120),
  (293, 0x1000610040003000, 0x880000000),
  (307, 0x1000410010041006, 0x880000000),
  (309, 0xd0906c0080380058, 0x100864000801),
  (289, 0x1000100000000090019cc0000, 0x10000000000000000000000c06000800008120),
  (152, 0x100010000d0906f80992c0058, 0x10000000000000000000000c06100c6400c9a1),
  (33, 0x100010000d0106f80992c004c, 0x10000000000000000000000406100c2400c981),
  (248, 0x204000000000000000082840000, 0x8080),
  (260, 0x11000000011061100, 0x8000800000008000010),
  (85, 0x901009080506bd00, 0x40828808000b),
  (82, 0x6020000, 0x10100000000),
  (308, 0x12005a00000000, 0x0),
  (314, 0x1d000881040006000, 0x88000030),
  (316, 0x190408d6840064c00, 0x48c0000e0),
  (26, 0x40180000, 0x10a0),
  (319, 0x94808c2000008800, 0xc00000080),
  (320, 0x1d090000000080000, 0x20000000000080000000),
  (324, 0x190008d6043084800, 0x802000c840000e0),
  (23, 0x190000c60432e4c00, 0x400f8c0000e0),
  (315, 0x1900001c000000000, 0x1060),
  (124, 0x40205e0000a0000, 0x8000000080000000),
  (325, 0x88000000883000000000, 0x30),
  (328, 0x14028c3000000000, 0xbc000032),
  (19, 0x14020e2003ae8c00, 0x880060098c0000a1),
  (75, 0x1000000000000000, 0x100000000000000000000000000000000000480000000000),
  (36, 0x19014891800000000, 0x98080030),
  (89, 0x882800000820, 0x80),
  (90, 0x92009200000, 0x401480000000),
  (94, 0x9000000048180810, 0x88000000a0),
  (61, 0xc600c000602, 0x180000000),
  (95, 0x1002000200000000, 0x100000000000000000000000000000000000440000000000),
  (112, 0x1002080208089000, 0x412084000000),
  (114, 0x20012201200000000, 0x20100000),
  (123, 0x8000000000000000, 0x200000000a0000023),
  (183, 0x264200000000, 0x10000000004000003),
  (288, 0x442418004000000, 0x80080000),
  (329, 0x1400c29686008400, 0x800001),
  (178, 0x10400439e8f008d00, 0x80080001000e0083),
  (41, 0x11006c29409043d00, 0x80080000060000b3),
  (125, 0x11406468489049f00, 0x8008100804000083),
  (174, 0x402040200000000, 0x80000000000084020000),
  (203, 0x240200000000, 0x800000000000a4020000),
  (212, 0x90160c6200040000, 0x1000c000062),
  (219, 0x11000064200000000, 0x80000000000084020000),
  (128, 0x190160ce2890c8e00, 0x800008000101040000e6),
  (32, 0x190160ee2090c8e00, 0x8000101040000e6),
  (1, 0xe6200000000, 0x10000000004000003),
  (156, 0x12004200000000, 0x108000000000),
  (163, 0x14020e7008008d00, 0x20000000000020000020),
  (184, 0x140a0e7201088d00, 0x20000000100020000060),
  (187, 0x80019000421000000000, 0x0),
  (189, 0x82000000821400000000, 0x14),
  (63, 0x900042008004d200, 0x400000004000000),
  (48, 0x12000a00000000, 0x200400000000),
  (11, 0x10024c0200040c00, 0x400000500000081),
  (14, 0x1140a4c5200008e00, 0x40010104000082),
  (25, 0xd0908c6000083400, 0x800000c84400801),
  (42, 0xc6000000000, 0x10000000004600801),
  (65, 0x400040004, 0x400000000000000000000000000000000000000000000000),
  (73, 0x1010490000043006, 0x2000884020000),
  (81, 0xc0040106d8001002400, 0x100034004100),
  (53, 0x98104d00cd003000, 0x200000000),
  (52, 0x90104d008d003606, 0x2020700000881),
  (49, 0xd090cb908948000c, 0xc02004c2202c881),
  (79, 0x19010400800000000, 0x802000400000000),
  (71, 0x190104c0804009c00, 0x2020609000080),
  (80, 0x90104f0004000c00, 0x440000f00000081),
  (88, 0x19050000000000000, 0xa0000060),
  (13, 0x90504da001049d00, 0x2000008000002),
  (68, 0x90504d0801049d00, 0x202020800000b),
  (44, 0x40088b0008080000, 0x4400041),
  (67, 0x3000606d0008a00db0c4800, 0xc0a000000100180),
  (87, 0x1408421022003000, 0x0),
  (24, 0x94404c4000000400, 0x2000804000020),
  (10, 0x94004f50090c3606, 0x2200f044008a1),
  (17, 0x94004d08030e0c00, 0x80000020c000081),
  (18, 0x4008438040080000, 0x8000000),
  (46, 0x814080000000000000, 0x10000000000000000000),
  (37, 0xd4c0090c06000c00, 0x1000081),
  (58, 0x14024600090c8c00, 0x8000000304000081),
  (38, 0x14064f04010c8c00, 0x8000000b04000085),
  (39, 0x4028f2409008c00, 0x8000200004000001),
  (45, 0x10060c2000000000, 0x1000000001c200007),
  (47, 0x400042000000000, 0x10000000000014200000),
  (4, 0x140a4f00038e8c00, 0x8800000b0c002281),
  (0, 0x1402cf00038e8c00, 0x8800000f0c000081)
]

private def stream6_0 : List Nat := [
  0x97132c96573000e61ccd7a108104452179f0002e257d0947a837bda384a013a8d59c2001cc399120c34450164ae6784203b42f27c00397730e6448407614d4c4507a05a0be514c20538442f8589c216d2e9c0a74174df814026ff999942b88a3ed90b81095e1448d980c0025c64714c2a9413fe0011b320dcec8e2f05b280666001cbb98732240298526142283d35380e0b417a7d7fc1602d9c04bb9a014830b767b0f70620d1924f69bf9f19aadf816c9101a7c88d1059a5f733351f91c51a7d000e5dcc39912199814830b77850f601002a18c3161537e7b8f68830d01301fb0bc86660c3c9f002ffb09e67650209ff000730e64483c100a01cdf98759ab5b35e6710620b09b2893e001cbb987322433608a0b017c2da5d3807102e81a37f3e2df81593f4901853a5b29f7233550c49f4003987322432408a0f56c841884ae6365455375129f45c27d000e5dcc6660520c2dde14cd80400ae1510621306e6c,
  0x37f3c000039070b702d0709e0042e306abef75ee8882ba0212ec4f000008715355b9c1a8720e69e09f86fcf00016b6ea5d50d07a800397730e6448029057374dccd5aea2283d3c00207042d1eb3d80f8254cca5267c069dd0147aae430dbce1a8368831087a63228c51a35afa9c1000e61cc86f0f470a9986d3d2f6ab9b5711b3fab40848c8ced46a8016e7a800398732240e0d7d1141e81f04a9994a4cf80d3ba02aba5c861b79c3506d106210f5464518a346b5f5382001cc3990de1e8e15330db384f53daae6d5c46cfe4142123228c500a345bd740013e2ba4fe50171eb98006ab71026b5711b4ced81f0b934cc003987322403408a0f573c9ebda51485c6c88467b72e998003d6b34f45733837226d49e0db4cce080073224104d7a11a962e4000730e64481c11140292bad69f0704003987322403408a37e034ee80a5ad70026cf8b3d5cee106dc82b665c5c8ae6001cc3993d13f8455ce4ac50d99e47,
  0x11c1046cd39bcad609a8454194e400062c9a7b41fd73000b831a03f07a7b6d30629e0001cc3990be710ff08e0361042019e07e255c80452831166f0626aac9808068c653d04a80072e488a0d2e282001cc39986623a1a28416e2e14ccde000e5dcc3999b0c9c471d10c54208e9228670d1420b7170a65c800072ee61cc84105a0bdc7b90036b8a6f63411d5f82281064e66c315082450ce1a0955082dc5c29912a001cc5a4b2d3c0cad33106211895686761aa728388d97389e9372769f99d800730e65aadcf11c2283d13d514a3c6c93a676cec003987322483e5331141aae793d514a3c4ddcc5302a699800b953969980006b3c90486a11a6cee75cf27b3c00057a1093e1ab835104c49890005a87c6e9801a033225bcf0966038e4dadbaa16af32dc06f5e8ff4ff392001cc399120e468008a90e23611882432041a70313937184206abb0c982d0385b886c1b9c9000e61cc8903d42290c8319e08042d068,
  0x14ca594189f3be001cc3997b37a0451df5463649ab3d3d21acef800730e66daad45e42384505ab49330252f6b58776f78359ec82441cff97c7d06c8d20d5731d593d968a6054dcc000e6049195bd14cc4f0839177a83530d0e070ee7def001396fa92bbd40027fd33b2d4cc003987321f14808a5164d45a20e1057389ea7650635af4000730e645d8bc13c2394c09e000e61ccc8b11d7dafa86abdec36cb070bc6001cc5f410778ef44ffb9e70eec0000ec1dc0881061d75000398b94e44edd0d0b572efcde107020ecf9cba1a001cc399baa806c608e1140c43806b63972c000220237aa973b11ce3847281f3761a037a7eb94001cc399111491c8b045b8c30474c80d40def08334a6c38ff0681040427f86b6506e041d0da1a001cc3990ec1dc088130f472c41a8651a2805626b2564b193a6b0001d83bb0eb92001cc399044030471d0b60001cc39900e0068088e3147401fe1f5c4042ba000730e66da4be,
  0x732bc84708a15374c00d01050740f8cc8bcc16af0a9833e040db06abee0d10c8318c175ee8dd6ba020c54800730e66a6dd540223845219062a600039873224a921b95a82290598d0216926604aafb67ed605a3bb3f80506a5b0c34d98430e070e5f5cdb9e3484113d968a62fd8a9ad0a50418a9000e61ccce5bd594c4707aa9aa3e5a0b93d84a1374fe000e5dcc3993d3404475d30020a0149d03e2bca642969fc042a6dc561c6fc351e900016ae5dc5000e61cc89236c2283533d0b572c1c5ad432c9818870baf7465f5d01b420eeb4fe000b712983306e208ff1a56ae1ac0d9b867a001cc3990ec1deb15c911c229ac01d0660dccf1fe9fe1bc41c8b1b98a10cb26076a5800397730e66921b95c223905810ba9730158483be169ac30c61c12a9186d0d420f25daf015714f4800730e66f988e1156926604a33ebda948167b2134ee80a3bed5c418809fd3fd0749e0db2f899dcf3be002459df13c9d4550d6,
  0x940f83586d93c654cfcbeb9e35ded09e42ea20438c2000e61cc8880f624cedb5711d40e68258b806cc385dc97c708690d71b373d49a95510a1c5e0bb164358a20b499cac079baa54eaa4618c3000e6159ab02deac00039873222e5002004202c0480411c1e98a58431a740e64e6a98220498116af40e6825836a1a0385e197d7dcff21a42c4b4923a97584c9442875262f05d8b21d82d06b4ce99a5bd542b328ed81f10c2182a9861000afd349f1be3000e60410920940410604d5eed5c0b5c937e6783383a3f1694000373fa19cdf816c9530ecf000a727e29c8007302490646c28b73ace800730e664588e0f420d47cff16d7967f0002844ad3a942000e61cc88f0942390604d9fc81cf98830ba178f8594ac67c0003987320dc9608e3faa48380816513f8002754ec5084f8a4524a4800397730e645488e0520aeddcd5417374f61b90b4040f757d618c3a919e80d420ecf5a5ca7674a2dce998001cbb98,
  0x7a805ab9930c6189d28453fd77e2c9722cf198ba993000e61cc8580b62292f4d2000e5dcc39919648c910cd1149a533a9c162ea80039911eefec30733dc7b0192b300002c049ad52a001cbb9873222e7208e0f4d69adb5c3b822049cd04b1700385dc6bb2f8ee000730e648708eb817483506d5e66f40b1dc000e61ccddcb48239ae99fb5005ac12f321c001cbb9873222c610c30f423edcaff90cd50ee0100520ae6ab646b3375e000a09042c2d10e10e85dad35b6b8a54255c00cf6bee10c2000e5dcc3996ca0156c9951141e9b35040dad9ee05dc6d0d7a3e35f52a001ccc9d12140c33868b817212c04a07d5f446cec33e81835dc3b043646bc5021c001cc399116242e91ec0f57702503e0d61b64f19533f73e823da13c4f5b021751421c5589b1b2a56bc90f21c42d1c90b000e644807e11e084059d0186001cbb9873222c6108e0f4bfe433540220401482b9aa779865d394816861a0b091748f65dc,
  0x1fa3c1b0345448001cbb987321a02e38d029644c235811c00d1200d61723826cb205e0fa424771fa890002118e80f912000730e665200c6ae76d8608e1141e80b05a3bc765878050e0b5ecb16597c35c6ca875102f8a2282326001cbb9873248c910cd114a094e0d92ca002e3cbe66e35ca500072ee61cc88b326238e60111800b0174fd9a810af24eda313cea08619ea0d192a5a882978dae2230c176efb9a6c1532f0c4561e5c9b0c5979a6022d0c0000e5dcc3991173581502d05f288cacee59d6267bd41c44116c504cbc2d80ff3570c6f3e2ca5a4bc5c8b99803031ade894a296891192c729c53c601142c6b0563165180001cbb9873264e76de49fa2381602e08010830d1864a96a20d340bb3b16eb0f05413024ddf4025c8b39738b3150c9800730e66c7d3436a23975011a68001cc3990bcb6c4730f0920d0c35dfa99784b91672e71662a4ec000e5dcc3999ac0a81682f9453b967210b0f62678831,
  0x948238450753b6779879d96ac1c5d544d3883546ca9cb0435400398732cdc4507ab04a2d4129c1551340039873235c6907a50ea21338be66e001cc399116e7ea1e42756045634e8ba77744750393a76d861de9fe708331e566e1d16dc4d1aa4dd9b336000e61ccbcd0f435c6928850e99c5f44d000e61ccd8211c2283d280516a285e3cd000e5c918cd66aeac003987332f83d0d71b2349443ab4ce2ed9b80072e0be585de5ba0026eadd0b4cdcc9a24448001cbb9873222c2907a93a9567fddebba6e43349e367290065cfb80d5ced9de2412f86b8d950ea205f144504cdc00398116c312f535019279122dd0000880b1db58c001cc3991173b8c788e09169aef06138962ea000f3bc76d87965294174a50006191058552a022b55da3bd026b0400397730e6445ddd9ab37447005b22ec9de98b388058309d9398639864764b497a413d70916a422b4189a8082f0e51da299a18bc8f08908fc799a3212418d7,
  0x150001cc399c501e86ba883260029f6282ca52800397730e644587b294239651ada366b802c61b232b0348737ccef4ec9a5358809b235906f2297a1f6435345ad36524e4b49726d4dea2d453666b62e85e8b56ced714e3696bc2a05540a818551afab12922a00039773022c064a43b67797a50e6c8d6402ad70594fa7e8402cad69b2e282953c4f294a000e61cc9341ae3483d2874c49a451165000e61cc88b0f613b1428b11cd590a28a0d21cdf28bc17228136d1e0d8d99ad8bd4aad9dae29c6d2d78540aa815031e535f292528003987323644708a0f4a2d450b61aa001cbb9961501daa08f11024c1483058d63c0a4d209c8901682fb12b75608520c7990c994a028001cbb98116cd86a82b05a0bec4ac10281492a2563d151c331ae5aa0040a00072ee604582a05a0bec4829061070f03aa385502955913b6779648142cab559bcbe0c419d2a0140003659bb370001842fdde754001cc399a941528d80c,
  0x3db621858725ad6cc260315e81fad903db5b4b043a5b0cc4bcf206125e001cc399117001671e011c1e818ad8b100eccf21001a21d858733d896c1935b5e8d703f4136bb18945255268001cbb991516a9a982a05b002c3c61020044d6a240fcefe09cdf0d21ccdf1b425e781598a8000e61cc88b1204d02107a51495544887420a7cf787854681e7888d25ea154265417c4bc003987322f45a88a542a789792f0004fc98bb9ca8a8c003987329b44838d01a00e79a073a022846e50ca82d45ec505424bd4f80027e5172a26d000e61cc8d61702294e255000e61cca245e8238452ce3c00c8f60736169740b00e0ca6f8d186308ac5512000730e64214fc3282380730b0d21d4399be448890003987324d20a5a811c2283d28a5162f451d1e448000690d72689989a00072ee61cc88b11e22049d8f58c2385402a05b626111948c2848089ad3b67797a4a4098d5d7b878092528f09ec0e7944c9c11134a8d4f8d7,
  0xb812f84708a36603ae7af32661210b8a8000e61cc88b02830c4707a94002c048040420828a8a811024c9784f9a4300292544ad792515de6293fd2c0660d0635005849cd7def0cbeaaa86a5092d264a1d440be1d8a080a0007302444288b75a6b9d72544ac174331a825e001cbb9873222da9daa0f40a81682fc36d91acd8775cd69b284f8c6971b335b6ced71b43696bca2e9b887a300ecca6226bf02c5400072ee61cc88b02813c2885683929e530a825e23c4409358d63c9a1653bcbd0f05878c3460d6ad70760281504c5b16200a00072e0b41bad734b644f000072ee61cc88b0f60329501111c6b4d71ac346668ec8730e00b41b9ee4047990d2167d13449392d25c9b94528b178594001d53b6044a500072ee61cc88b0f60b27ecfcb1676d7a08e8c2108ef1ad5aa52a9f0720f0850b2a8b5145185e0b95064d000397730e6445daa6a6239ac82a05b86e7cc00b0f185d70116b40289a4d4a7d3f02100e,
  0x8084d99a811c1eac204f9a47c681dd34b1322a60686ae806f0df707086992a160e07fe5f3ac2644b5d4924164369442873b02f05d8b41d93399a8d699aac0b7aa828ed81f1153182a986000072ee61cc88bb54239ac8a81872800580900808010a185e6d68603ad7ce6a24e86d150001cc39911613d8a08e0f52767335b6b8d754528bb518a05e0b9146c953705a180001cbb98732bc84707a0520ac184ddc206e64349d020045d5cd50142a25306b0db278d9d213c20386004d5e621e818c261876c6a87779ab59ab8d71a4129432681004d6720a8000e644807e21692c340c2000e5dcc39911c2283d2176b4d6dae4626ba955450c0000e61cc85811c1e86107e618168600a80d61b64f087a0d2f8d9dc001c356e7d6d3b6349798ab2662c89e9dc090a2143080a082ed2c3607c23d47c0f94422a000397730e64f62d859c2384507a09011d0caf3082d680735b384691ae5e221c300003987321ac369c3,
  0xec80b8d658d5028700a04e154278560a2eb64c4a68c268d7a03702e001cbb0c6a8bfc148300c31cc2a800730e64458140a61568485015023c44093b1f340602c61ac528098b23663042b4a61846bc398d395a8690b2d5074050003987323d46988e0366941b84608a85069800730e6469d22c5064c3d04a1ae7ad43be506827c5a2114c64b05229b1a6001cc399a3224447cd331d5fc22be331635aa001aa4c6347a800730e64451d73bc0446b00073022c00ca4018bd0d99dea4e34c6104ab0f4616a83b184001cc39911c2283d3565ee1cdf28d31b035d37a6e5142e869800730e6727993c505149608e0f435d48a9b4c22906100072ee61ccb545ff218450290560466a9e16187780504d0eed5c6080072ee61cc88b09f349aa2ff11c1ea435e44a896014811757354344dd618778051b30e0d5ce14be1ab73c690d7164a21432871782ec5a14499ccd46b2b01e6a9d0f96f164001cc39911728005809,
  0x5b0b54268c1000e61cc8ae1262a04730c018618c204d070b59015a43ea1a192470180001cbb9873218c3088e1141e9014be090d750cb5c6b4d6c57000ae209c2a8a8000e61cc815038074c2ace11c6f40605da52c31920490b480849800730e644588f11024ec781700423a50009042764ec54004ed64540ae09eeb40b800730e64458c09621e8d9d410a5104315420c286a50ce097c4b46ea8715c001cc3991161445708e1802a256a1a32cd6250cfb754d597518f4001d2704be26551054000a8d504290374002a02f8a8000e61ccc97a942383a8616ac80022cfb9a865460000730e644587b09d34a9f852a822a1001c306e1890d2169c12f8968dd50e2b800397730e644587b0c21780a00aa82d612d08e4bcd580302c06f64c250a8a858a1ae8dd6b8d0d43b5b15c35c98b5a1806290a8b2a98414b9d5a45e5bc5400020e3fc792a5180001162302a82c800397730e648f8d111c2294e3411ba515a18a8,
  0x730e641680c11c69cd44acb221c83c1a3404b581c19406ac903a8699d2eea54cab17a001cc3991162403f3bf0e76f5010320702f40e80a328730d39a802d6b1f44080f072dfe8871d696d4286625c49533087000e5dcc3991162405e82d0f563c0e46010eb65d6bf90f01c52d87518097cffb5b11ad72aab5d8c4a28720bd00032c68331180000ca0bd5ac6cc3c0bd000e61cc88b0d21d56cb5836a2383d1f67d01e1abbba11a36d450bd16aa709528c10f025d90bd000e5dcc3991160a41583011d90b08487a86fb52e0520b03003f3c0b7a12101062b6c2a80e80a73a730c298602c134df9cb10e85c1dc7c1fc3f6ad0aa000e5dcc39915422c482020f40540e460b1e6fd6c84610e1a104a1711ad6987b5b6b8d763128a1c82a80039873222c481b318280ac8c731841796f46e09ad5d6b08db48825ce46f9065c8780fd6c11f1a2a1710e819d947d02c35c551cc5263485500008a128d22d609a3080057d,
  0x469743e87f7cc195879f6b061b90bba507604800398124746118aa1161f4428007336e80480b0420803f07f0fa21c0b8aa10af9e5385e116802a7e3202e001cc39911c22987b0d4ba1b855000730e642e85e3ee2290052d0760f10b88b000e5dcc3990a8149f180910f3159188aab1296b2cb1354050c2d4f400174141f7a5a0f01da1710a001cc39904e05c4388a10b0b1ac1b494eb2419202abd5390b86791b4b41d817001834d50740e097c438000a8148019aa34d29437d4f4bed603a085000e5c1602e0060240462baaefea17844aa0c79ac05e0c26a80b8007302444281401001801d4587205c43ca001202d91bad09e0500039773022cebb646b22a9f33545d2860278560a2d6a4c1e606221c5e827036bd0d183710e001cc39917a2380a81c33ceb5fc834018c917a1b40e01cc1c8370ea7f05e800730e64458bd1ac2397a03906e80a340730e40692eb2436a6cdfc86506818d68b0002c2f400397,
  0x10e001cc09210e2f4090330640dd0121b63c68c3ea4f9be1a0698d634c030ea1b4104069ab9b20d80480055f0c4030d40d6000e604901536cb48df862044032632f734ed5c1a4ac0381b16648b7483a869800730e64490d3114054095860ea1f52ee0d0ca6d8090003dd10c1100c02469cd30697d007245d2b1d438c7406250804800398732248609ee11510c1100c02469e119d135069834be8aaa1f43153c63c96c360d3000e61cc892b0c1d44507d0fe977068aa0ca058db0c100009c1354dabc698051b875e1944583763c86c3607d92c30198e5324c2f40048c5b8bdab308b000e61cc892a9e2284382704cd617b54db0c1d43ea5d42e1960f83b0dd6b186887000e61cc89210e22806358b0c1d43e87f4bb834329b602a05855087000e61cc89211622ac30750fa97443e0d0ca058d4887000e61ccadc114088090850bc1740aa4d36c7d83ea5f0c4e941d83c42e22c003987322496d2dc64822927812,
  0xa9b578459d40660deff49b104800d185e0be06d32b28370195321f526235c002f66b022c3a9aa02c6a5e98653f222c0000a11731045800730e64490d71142fc1983740068c2f05f5b0d5c0d01e1021fd7d9d301835c003981241d44d0d70180897d8d7000e5eed8087cc474682694d433c4d0b55041c430ad83760c40b1f936e1944d000730e64472501af5a82f8613766dc0b0d7000e61cc8670ca1a44708a4047e52ed4d0622206ba008783407543a7dc35c0005f0c31800cbaf1ae001cbb98732d604543b0180886985d0bc7dd262000ff76eaa91d23e99d348cf1342645a9ab7aa0569683b078839010d792a8c4b40bf744e848e0bf0005a8832261ae001cbb98124bedab5db0fe47587a6a0be801339371a6001cb8290612832139f37205c00397730e6449017ad2f9ab588a0a80a2758120fc2f5dfa4db0d22a2185e0d2030110273eeec01a2195ee0c40900073020c4203906e86c5e800aef10cd1837,
  0x3100d41a20030e17c2f06161f1a8312841b02753d0663f2c1a4901b17e001cb9e617e47413a691a76544c099aaf80c8f0f50660c90155e354b402f49a4002fc003980f271e21af61ae1742f07440099d0103616a2c41e55d3eb56eae4941ea001cc39935423830b564000d46b800a9b579011aa0e8179ac20006e34c003980f234c2e85e48e80045d55a5b5641c0374042fc3a0bf00106cd3052134002b4be60a990a5399a1ae3d44d0263a9536af08211669aff49b014984d8065a769903a8a036973a5608b000e604900c04469e565db5f76fc34af91ea001cc0921e40ca4ddfe06e0cd012003463d47c09a0c29429d867134000da30c5f8068411b26ae1b07c0000e81a7002fc3682040d3573701b07a8006b01d44d0f21e4001cc3999be239280f202a058ea54d10280987e520e23c8000f2ad46d8308f200019c32a023f2f4c188db4010f0680ea874fb8790000e21863001975e36c003981ae24813826,
  0x86ef5e1b0f9000e5c2f05d4003e4228f506e622af8283e23d4003975ecd60458420580b8908443f356701988aad8081b11dabaaa07c80008d64d015a2080160fc8f5000e61cc85211c22af20bf61ad5836a7c3f2c187ab585ec6542d85a087561910dd67ed0c9d8bf000e5c2504908a7c4ff11f0bf5953a81b1ba2acd227308619d008f5000e5c2e86f40022c1b845c56620140bf000bd8cab5806c16c2d3176440f0458007321f847884b7549243ad47cc825e060d0a412ad2035af96d6219f6b58f101385daa60480039773205c0908f11022c058210416e84d00984776c3e8d01a22fc2a05294b790d511f0ba1bd3a9a94e4a09000ab1322bc4a1201b00de96a7c7ea0e29b0f5b2ad60ca87423c0da99201016001cc39904f7c845555c805787aa4622845c87a40076834bb3d28ce5a8831554443d4001380837ec1b0465805d88bbd28ce5a8831554443d400397730e64494a71142fc16121aae9a48eac8,
  0x1623fc1e0345ea3fc000ff06262a1bbd786c3fc0039733066c143d786ef587f8004e2a10728fe000e5dcc3990567dc470345ea0f101121508ee0728f9000e5d675590582a8003987322485508a3a22165f9b3c1a18a18a5b64219ac1a195ea10c4280072e178012004bf5542d5570580deaa08510a002ca89417e3d44a00061cd62c9b2143619c310379ca3d40039873216b06a5f6422384525b0e153586ce50cc2fc0039911176c680d11292fcd9852abe6d02d861b24802a6e2eab20f01b3170cc7e619894000e5dcc09217e3d586b561f2116c984a3fc17d87894abe1871d55e156484332846083613c27928c250003987327e44708a924c180d8ab000e5dcc5e43e28088f8674ea9c84c89415e2adfaa741fc0ccfa8343280ec829071fe5d1190940008bc591542daab48280072e0122343523ce8e5cc2b1fc0017b3580b43e430a000880d4ca8f9000e5dcc8880f66e4e3de49408081c03c3e2bb414120,
  0xe604181c03cf92398616b00e6ff2028911262510f000e5dcc399102248451d30382c47fbf62403e42ed684008281f03a0c30b41e31c302808334488535b8588000326796c03a0b07e47f8000837ec7c800730e640cc8ba5c2384507a1b8a285e0b6172a1858a004fc169ac57d08c830cf130162001cc3990c217d6cd7d11cb61060462615a058800730e66d208e34082c25094000e64105ba0040241087d0fe2501388511176e1d8d11622cd00282aaa3e47fd593740dc2c05b8667ec428000a43fc7f800aaa42c00397730e662755911c0a01b9940708082d5a10c4139869c30d0384fb3f41fe001cbd550595647c800730e642f85e11cc3c5980072ee60494bf3b26cc2906215441c8f5551fc80090898132809eaa6eb263947c8ff6681981c27c5ea2cc5883d27642debd5b23a2c4004377af0d8870007ac5ad562ab2a242c0005b0c2d5d0003620e001cbb981255547c8fe4001984c0992429f0fda02,
  0x40070885e3203465480800730e64ccd6211c22a0f85d60cc3433101000e647a9841104bc0b1972020f01d1076aa7e5820661ea002c99885b80d430a0025e002d6be432e06c1e03a786bc68a03620200306da41ea61c0b0f5000e61cc8920320985888a0fe4041100c1668008598503959d6905d60cc3c2c0b1000e60808920fb836219bf09417592101000e5dcc888bb7091eb92020207087d677c8bb497901000e61cc892722fd87f91c114174952000c217e21d7d25efdc1d31c84a198bcb268530b81e34322c8087234989652c80a1d202001cb91f07313d0112f0000d823195254001cc3991242c41100c5c60fab42e05a40d44405d78954c58800732250440b1238072b3be44106801b8b1000e61ccbf611c175ab03e0946808e00016243dfb0ff0ba4710004606c65458800730e643085f58c05abe88e114d60df20c08d5b421c2d854c70c097940419a2444b85313da1dfe1c90b88b3492964050e91c,
  0x3443d0001b46b00701cbe41e80001e03832e32800398732168df88e5b86d03404a648220878bf000e66af55f367534ea0821ea05880e2e078328488bf11010cfc9990cc3d030907384b380d0910015adf183c070fdcda443b060580d59308d65a1442584e3d00035733816c252dc17e001cc3991222487a1971141f83ec3102c0645f8436b08642509100065edad68b780582d90bc64d5cca8410346887a00072ee61cc892014666b108a83e10c333063641868ea0024032c683a79bd0cdebc2486f0d04ba849802e0651512da5b1a5ba12c05908da3e194001141522a6d2d551602c83d11eb2a1943280012f3084040039909d374cbbe4b480e8441f90dc198dfb030c206ce10f5000e60490b11ea088060278462cd001c2216610c298606e0681c567404168314e761a1a058800abc752a68822026107a92f0fa059711970783d400399202058cbbe4b480f01d00a110d54fc86e0ccc0c80800c5c404050b3,
  0x17e054978cab264cc832f75c6439938621fc0eab3b1d038199fb012000629690fe1fc001cc39920e1844708a59c8000e0415dc4380039707cfdcc510e5a40707f20a06b3696fb9d0b6e69b0357bd6d8420c8b5984808f8664e025dea9062d78851314d20c001e3d6420c41800397730e643e934114c9cf70664b6222edc3b19e4787f0fe0001842d907400d5da739d77c105ec39a6c07e5b0bc7c04419e3134000e623607f12482906035266001cc39912480aff88221d6901f08889711e24449310b8eedbc525e001cc3998246284708a61e0702c30621c001cc0928466cce88620fa8088d8bf20e438c418f0702fc003987320f4251f7114198fda5b7b4220875db8610d04b8fe21c000c218607046c00397730e646518f30c2281f107314b483325b11176e1d8cf23c3f85f8001220980c8f421e8085f891000e60490f4404169ac1bf0941a1ab10f000e60490ca1e96b5060610b61fd003572541042301c,
  0x18a438000680e86fc83000730e644807e11e211e00791156ef06a17412c867c1bf0c41a1ee25d61b1782c0261c6d5d46a9778832c7f000730e644888a0fc23c423c0b778350ba096426fc310687b8f762f0e4122001cc39912421445091abc808130620b46fc340b18a4b341b8bf09ab582c5620be9740e35211112224c478975eddb03b3f57114127c1b2244003204141f50dc488be40111a2e29e2fc00398732128473266481344444b88f12224d6d68f7f8cc03a3f46402c460162001cc3991241241cd7508e228c887d0fefc448bf969d95e4881eadf6359260dafe6fe3984e0d096c3306c3677ae45b421a04f142091000e6049091abeb9ab7b244be17848800732244131bf0b783581888122001cbb987322482ece2c84229933240c41984456f63976eb69d30743409181cc869f0951369103654105f686a0c720910014a40f3588e618442800730e6449012114216922d47cd21c290b112203011027,
  0xba7092f888606d421d8580b6e99410e104a001669ee7e216f06deb80922c7f0007220150105a0c43f80e01924016593d23095122feacd0b2001cbb987321642682911c2283d35738a162273056a2c181d868738bb2918880b2001cc3990f22482d185390b8dab2f7b422280287d0d0134292ee64e1059021b166d3966c05240001cc399124d55869b31141342e85e5eed5ce1858034d441db9c08b48d8b0881fc001cc3991201f8478847801e6a988ab767450de0d42f3e2be3570bc161d38d01d5191468bf000e61cc8921222280b0191621f8478847816ef06a1764348e7c0625bcc341d8687382440055ec5c11c58800730e64490911fc482af20204c18c830626b0d5858845a471496688889112623c4b17eed826bd95ac162b105f4f8a09a90d9122001cc3991255d4238480fa1ff1735604c4197bd7021c2cc2ea5f37e2202db03240001cbb917f2d396681c7b0fc6b3d62bd722c903ec84d00d1bb9b,
  0x1809dd6bb0216fa0625ce8d04a09d8de241994e887d024001ccb8fb22fba4587e11f5e1dfa4d1bc1c1388de000e61cc8e81d59943d284704e0c90000730e644708a5eabdc0e0315dc3100039873224812af56ac098398596b01847f07d4be22062025000e5dcc39949c238450785ac0c41b2ee6a59148e8d023c9a53389916a9b94c8e31fc001cbb987322483faf7aaa7feed88a062d488f91d1a0479772694cf0d04c8b54dc244718bf55c8bcb68fb458310001562ae5a1550bf000e64b3973552310aba2d4603ec48800730e644807e11e2112688a4b6864360315ac164003987320f6d6838b5822a068190c58bac288fc1a96cfb06604a001cc399124808398720c6efdab4c68029421603406a1f50d8885d94f419cac5daeb406012000e5dcc3990162482708a0240a4158309406e42909101808813bc430a6105f8590735d42391b09083c3e81c02ad597bbd85dd5c01285a0c4c9c058007323f81285e,
  0x6482283c0881bc208e9c600380c4de9fa0cc378003036ae198189fa1bc001cc3990fc23ddf8bd1082292687334132c382024b60d01c0591bc1942c800730e64678927c622aa6a02abc1c839b554a01f490037b580ed0b888bb72b257ace240001cca1b8d02200701ebb6b3a57920000e61cc87e11eefc5e884340229268739961c10125b36a6d03606676eee867800730048490cf4041c839cc677e941ab30d0fa0541312f2412b0d3ace0180d0d001200122f328e325e001cc83308a86c445db5d92b01a2ce240001cbb987022481903804abd5ab01904c1cc348753ec7b86f3270f0ee8de8cf7d207067800730e644807e11e212b508a6a696d0c8190d80c4debba8c12b1f48de000e641e8256aa1e06f07e11eefec30699d2094003981240e31700c04f08cd39d161f2b03e869a78378003977301f0140150106821c80c75aec2565ce276481468a126e37a34025000e5dcc09200cb34d88120640e1c0825,
  0x430870228357b95f17a3f90192b0d528d0c6184718ea4fe33c00398732220a51db768bac4180c0680f4d39a63d92b031d1a3dc33c003977322640b0220433ac161e6052d50288cf5e876c1b88843832c003987322644705194cf9dfdceb3cc32c39a02070bd69683d43885444099000e61ccbbf11d531868780e480c1c838c0f4b44421c196001cc39902e23991b5411e2200141b122c34d53568821846bb1f328116568990001742f259122001cc8540a4158d881790ec8c0102111e222529aaa9751c0900073002c4905109e15a534a7836fee759e60240581112004c16448a020e41ce632500fa4be561b47f218e5780b000e5c1cdad070d606f0740e01d65facd1961f43fe0d25e47c8e8d023c99d34c341322d5370e34e01e05fad606c0c6341a2122ab91796d1f68b04880072ee61cc82a02a00cd056a49c2381a0660f03f96b0360631a0d101ea6069c658d06603646fa7b53238c65800730e6449326,
  0x7de3a06b80073328001021b740819187e366222694410c4186c9593c0e33c0039773232e43d246a80ac1808412217844260108001cc3991082386bb56308120062020b41898630d11e33c42000730e640b0fb04423845260648fb52e861090c30df884af41990bbdc7bb5e072084000e644788858c3ec00398732238453560908082d06261a064130cf11e2222444989711e6930c3b4c3c0608130a069728d70957f56b0431ae001938435acf69e2b479164ac6b8007db1b87547b9175e86780072ee61ccca00436e81032311c1f84409161ad5a208790b555c1620207381c658000680d50a879000e5dcc81294e32c0a8260413ac161e6052d502885977e33c112c65e82201ba1c0b2001cc3990f21cc0aa0211c2281c8381ae1f8478840b29352da184380326586c0e00c4d3835bd7182563e97dca3547a7114216400397050040043e65e90c80620234f2b2458e81d4ff46b800730e65df88e1141e9ab0cf
]

private def stream6_1 : List Nat := [
  0xbd265001f906f23e19879000e61cc8e21d83443d28e116002af85283a22c698798a55443c80072ee604902c9af24a10aea4007e6a883475417d86ae8422d6033493a5e34490a695082746c27a1160002708496357c291b41541842da00b240d6a69889e221000397730e64490840580ba76cd7bc9249755578b8ea82f9f90690b1ac0665d0c5e9792123d824593ca2e6210000790bc1750008b08a0dcc44f1108001cc39911cd5980052abc126219950c20d50007900013dd6859000e61cc8830162382c84e09e210291b1bc86e650002012086dd0206461f8444d21226edab54904e1e42d54830b7840580072ee61cc88411c22a588cfa48d501583069cb35670d711e2207d8819a43a187b5709a3f80c81c3b6c0d8280c0cc1a101048b26bba65841640210000b130c0307f00004c09c588e8000e61ccda44c0fb44708a0c2970f705809482de0219648fc58648b01808ac99844040dc34062ca707cfa9b3,
  0x7c60a41583002f4a4c2dbb40ad3845380c84134059b933c8102903b5b08082f85820c7098e31a7b393c4409dbfd0e94a1451640013e2821b227400397730e64490840520c3211b90a42743f08fb656ece8dbd40402adf0623b26d58688d0ba17a91cefa5364442000730248740793b308c4e80072ee61cc8927cc2103f08f3a36f4051d911a274276420a8305dfa4d05017abb087108001cc8906a96d69220941748ede035b226544e8007302483cc233b209c4204e373492af101a9a21000397ad39082a0289d634ea69a6abc21000398124028061d93a82083c800730e64495ba041280010090422283f07d0fe164ec1d903609c459d40f22104e9aa69e6982f54d400c841b8746b00240039873357c4208e114c852d865a9b64d755576b13c830884000e61cc84e010210471b1600d3c2f54d400c841b85a6b02740039873357d9088ea9b64d756376b00d430a00108001cc3991102104909a0f2c01a7dde,
  0x238001cc2bf16caf4be15d47843c003987324f41f04a9031bcba1727d842000398732b66be9851141169180a1ae7481da171dc3d46c15c2c458d1c901000e64be9822fe9087a8007305dcbf1834763b800360214420788ee6523a000398733738470d06803880013128aafc6c000730e66409802f8908ad16346c35c0039912013927d860d26fc6980072ee61cc892182750451b9a482086982b060216af58a0721243ebd884285109bf1ae10e01d3ec8070991ba3318a30400052abef996a569405534650f56aa34c003987321382a08e1152600bceb7cd536af20236c41832a57182001cc399124228ec08402a070131d91041fede8c111e23469d244168241ad23088654420007322402705449e9366f85e36834c00397730248593e61835a6b58540513ac6b8751a692c60800038074da3580660dd6c2000be35c003987321843adb811c801ab2029b834c0004e5a86e69205221e4706080072ee61cc892,
  0x7bf1e9ef14e2d6879f60f36940f80039873223d66d20322b5826a058d87586905c2020de919ff1dc3d4840d83065dd1d85c000e607a9082f85751d908000e61ccb2b4845c4b798058a42000399bf85b88080022a5691a2382ba3d4003987322202e529021480dcdb7b2207239992082824773df1ea43c98bdb47f7f0be32b0b8001cc1832ee8f07a8007325f4c12444844547700073258cae17b474348003987322486087e11e34cdcd240a482d880d25a82506080072ee61cc8900560c2baa02b702283110637e6d5aaa5d09b7102c0ee10508c469d25c83a104d230151fa94ad68f60681f12b38720e379742e43c07ec7f68aa50690d2000e61cc8676ae388451012103a40f4523863b81b945a4635c9883b42e3d48e15c2c458d1c8ee000e606c2be306470003987323ba40c6f30060cba1727d97f057b482b858d1d0ee000e61cc9310762290b992014728e78ee238570b11634723b80010f2fa3d55e937,
  0x730e64492da40e2510608a0720dc4420240075ab686320c18a24c481047480e0ff85210cfcc2dadc0e8004433401842d83a384800d101a8c04a80d00072ee61cc8920520ac18017ad622a4385210a172dd8b2404758319060c4220df8e2648974a1845a461282c5c05ac3488084d40a7fc7a8f318a574bba424863606405c0003d480000730e647a8c52ba909959802decb079800730e651da3a30031400398732208451d20382c859000730e644907d0fe228eb0880b9690253f1432c921c10611296d0134e0b0f61abd707d900e1339b46e3142e0000bc174e12d1b222240039911221a75acd0720dd90a1743618c311067bb911920e42865142c3425ac3a826aa03fe2b06e4518be74c803d8c1c88c2e0007321f8478d3373490293c06200f96a09407c001cbb987322403e02b0601210108ab70188831bf4909760b0581c850c2e03e0955f49e9ee1d36440e4733a4648411d66aef6c268414146247ac6d,
  0x112001cc3997d0ff04207ab9cff4720ea4decc8938a114449140a8e1795e4bd2b556cadc63885000d80851091e03c596884000e61cc9802f66095f05c000e61cc892340d60450610c68081e03a07c75844219062d5c3c1ff0b8164604be248cc5990ea0740025649197cff4921321d49a02e00072ee61cccc676020816cd91141e1b51d2a61182340f907c001cc3991241f43f88a3ac2201d2192480c6189ff2649a1338ea074001cc39997c238450d0544cf87203a000e5c420160443041303e0b8f980d028a493ac2a04e0740dc199a34016446dad81f017c0d00072ee61cc8920f8f8e219a01141d41d0883ac3c84107f3a4b9d2824bb700726c8340c280a97200254b603731c8810f1bd50a76a2f85d8ea6f70f547b7c526df49237e53428d3bc3e87e5495937f2e05215783a000e61cc88e114c912edad0ca808db063074001cc3991255ad6a56990e1480d04a0741fceb088649690830894043d00d000,
  0x7302481f0864041c839b0d07c0001e8cab5b4b4ce80caa4218003987322397ab561941cd0103e000e61cc8920320981d0370720ccd1a02b221c839d7b59d3181a1d66482201d000730e644903a07c228115ac10c1f847ab377f37c1a0730d2b650ca02958071fe01e076ee9fe9b23a4ee2340781d41b0413ee95d080eb125954fa81d000730e644919a6b01d4430de6480e0442023ad49443000730e644907cb5a0d00808a40465439063a4b6da5601c03cbf92c5ce0fa68a340650d839144d0710c001cc399124764450820fe761a75bd0386816c8340ead581f000730e64494b159a2281d1d83b2072633b00fe1e03100c5ac808d01b40620f430a1907c23c1d00073208ad60340741f847bbfb561cc18a025ac1e2631d610a1b0381b25b20701d000730e644324e0f42142c8c0b9c39044a7f4fc3a85e0af1749a30905c4de26c590a25135e4bd2b556cadc63885000d80ac958292521620b20002d450a6f,
  0xa5ad54d1878b2206d6c1d9a9823412800730e640c8260393acea88e11416567088018860da03133d1801a0780e2c90398754046c41caf40fc929270803b22140d000730e644900903413c2888a0ad29e533fb9d67981d025366b34d88780c57850103e070058ec52d3476440d8593b20303c87f11ab6447bbf49a1c004800730e644903807d6b045022068bd83f08f77e86418ad60ca209d81d20140f800065958ff2e73fd1c83ad42865000164da0c00e1738720894fe9f8758ba50a194003987322483288a02c218ec0254041cc3930d04a001cbb981240e01cb81a5a094d1d91036164ec87911a094003987322397ab560701cd01086000e5dcc3991241f01f08a04426c3987210cefd2835536a6a2635ad1ac1f5b5a584aedb0388656dabf5b708892085c714a80764dc6f99d0ca001cca02a9a0e01c87e11eacddfb5534137c348785b2eea563fc136001cc3990e6238453bf648358442575fa19443000,
  0x4a75daa01c056b381280072ee64f31b319e189aa2020576ec23ace2361f87f01e0181541280073328001021b74c8ec987e11181c0100072ee61cc8251140280c826040b596a5243ae7542682b038220c29bd7da24d2e00c1d01982e87eb644aa94c16b76824ff9454043b8808d25684209880a000e64054a0004086dd3230fc2201385a40581ec980a000e61cca5a8822382eb0d04e001cbb9873321e75ad4a48228159d73280e026a025ac168310271500280d9c30fc23ed95bf39e615ce9cb0bcfb52e5c437e2344239a1c51b8808d26c23ada213115e35c1bbdb9011bc05000730e666905811423d2e03a000e5d669b1056d520d8cf04a001cc3990ac14427be711c229fdca694f3aceb9e6034094110161f68601d031136808d9dada9a1e19207e5ac1940d80a11a73c0d00072ee61cc8730e40b4f308e77ed55869a8062bd25203b33c0dcce81e074001cc399132238128384041cc3930d04a001cc08c,
  0xee16af080984602c108c3a9abd900d8c0861c177b5602775405800730e644907c0155357b201b19640218703429606a81b02620cdea9851a1a8445da96a02c003990fc23ce480a000d5061d4da9880404800730e640300301023845439a8a02c0481a02e0282a05202521d2b03a0400864f1ba3b006c0300072ee61cc82c0613f66bb917cc23aabb23084080108885eb4b01a017000e61cc80a11c05ea1b23040085f380211e221010270e818d8000a000e5dcc3990741384500a05009413019040d50eb9d5056070441851260303f5b2a521280500073209a50021b740099187e4042202d02704c001cbb98733215aa08a05675dac82640446edd8470181f87f30c1f6fb52e0ae04c001cc3990b41884735509a11c1355e8580896c30db2217a39826000e61cc8900fc23ed94ea0b4d91ac88ab7afb52e04a9cf5f67105d9071bc4230d2083c07eac28f84588d23948291863026000e5dcc3993cd2c4450cf,
  0xbc20225b9d1b9c2283506d0fa6c0270130706de5b13b5133242a000730e650088a062c6427000730e65aa88e070c36c607009a001cc399a982282505a64a9781b86b3fc12800397730e64160294037844708a0f40e2a6b5596c0903506d07a718d825678204c4199e91732afaa8a14f32425000730e643b077034160d808e6aa08adcb0d0de7f81b9fb077604344bebee369d603e000e5dcc3996ea0400888e6ec068058263a805c41080102d510e5010420dd7999f32a0d00b8007321f847cb71876fd79423015738d40e61c81a8df825b6c1d2bc4b31be098005cb5069bad68a41434014006f04a0003b07736a0680054d03405c0b800730e64d45c911c1e8350120321d12c0836ef22dbc5f56f206800398732e44045cbbc28044500102c04c18cb75de06400398733750450120b572ef0a0102767c21aef02e001cc39936ad603506d06e0ccd91fe6ae04e7f81b60820d78088024001cc39936869c4708a,
  0x7c1d83bcd20b0d5529b0d8461f4d8038b9c04c2a8680f2c64940a0062bce618889a202c000654e2eec3c8001ce39537065000e61ccad111c0d179888a7abf4418550000faa63545b015500de1070d565b06a07ae701f000730e642d41e64a2382a86a88303f2988828abcc2a800730e65aa88e114c343441f4b486044055000e603e4230fa0641f04a0d594e9e0e5106a39808ed07c001cc39911c2283d30d38c1d03424961d4f329be302220e9b8e56027606ea8e094001cc399bc20984708a110bcc1a4e70d4d541c5a242e0c41f000730e641153da5c23845083a6e395809d8992098003987321682688e1141aa9e6531063969bb013b13240c80007c048135b9024001cc39909423845423032048111d10fa155aab0d0701bcff58c06e1a0fb83b42e2229edd9106048003987321a83687a36004cdb1b71172e02a48b5212d0418a65013fc2a800cca29c2a0000b415011019a9a064003987322483e04d,
  0x73214eb9050b09356f24dd3e33200b9a60160800ab5436c1a81f08c11f6e4050775b82f41bcff3fc028003987322483e084114090428770b094cd808203b738ec88325f22c3e8dc3a0a2c440b64d6230003987322484288a0fa1fc978836027600e885000e66e55b011021400399108cf42d0123d222286884000e643ba966b094c44081bfd4bae70bc4ea9b051884000e656703e0fc23edccfa39216c1f0007302481f024108168343560693d80f9bb33c160198313f60f8003987322483e0800ee1603ca533602080edce3b24a0500a1106bcd43088108001cc3991241544507d0fe4bc41b013b007440000730e64125bdb602384507a3a220c4448b7634b871df01c219545286140154003987322483e1b411416c2d5e102467e66034110f08e58839177e071df00e0a2993089260a181f000730e644907d0fe4befbde111573841b584b0c043801d3fc761d60e6024001cc39902402d675b911c228121d1,
  0x6aebd5aa81f0c4bc50088307a760ce813146001cb8a10558931355f08404ef09921440002dd620b06d16e0130be6f8ff64c08028400398732e78c308a0221081f84b3a957d420990b15882db1d0266fcda64c132001cbb9873224b161866ae229c9381132222c4b17c06285872dc3681982485d638264003987322483088a3887f80d80f088700c92ee6504f050e202c25e1a68a10010bb00918142002dfe36136001cbb987322483e1226c7404450cd5a56b509d14106174da60d0e01f5c1393678c2171cf0708e507001b1bee19cab5170ee5b1196b2d28a07b2c3226448862bc132001cc87e11e30edca7d126001cb83002e240003987337900bca20173596d18db08d4e815991860844403ea5d08eede5db9c20c2f8b61782e6f3a004fc2301b874022d604680004f51cd705b07c0f8003987322483e4230fb76c4553751c20cec9d81ba2300065bcba09ef085a07c001cb8290566140b80094522405800,
  0x9a820e0ac8b7e19945c8a20014b8460b915c001cbb987324848e8920fe2285102a245889b00ae15e96c20042062221fa9fe795172da2f55cc5a0b583d5508810896d144001cc399114c758c83215e001cc39912418a8930d6aa2283404207f39da8832026835a819811007c530a89a980c57419c0256c889782beae91c8c615c00287bcec08530570008318a4bb9142208e4540007313b58408314c001cbb987322483f80c048045a99f98ba228440400847f97ab558b817c312510ca4784b1eb308fd41e831794844b416b550880b68a20009c432865000e5daa40280f08f1139a6c0d845139e30c0442103f09757c50a0115029891121132264003987320580988e114bb8d1049150001cc399b5ab4847328428174419b49161c09d5f097c29800398124288120113a22982c1c002665c1faf56aa0f422062b682880039812428cc801332e0fd7ab555cc0f422062c7b69b0e0a6000e61cc8400621084708a,
  0x72ee606011e0ca304644d418e20c600004002cc2f01f5b78281ec5382e320003987320d81ad5511cca30585e18e002d104e06d82aca05e182001cc09217620f01e06180d5a5b0420782be738660ba1944b2841ca4e9a10c00001f422608018044c21fe0cac4c5d8967eaf28b416b550880b68c0000e61cc8929a93b5751d911476009ae807a13ad99eb61b970330bb000e5dcc399125738450ae110c2da99ddc3a2e81525b17620d2fd3c9161783366559e7ac9d0ba000e61cccd411c2283d5b35d47649dcc95122ec003987321883408ea7994e8608328aba85d00072ee61ccb9e308621a9834088221fb98b3fd4b20d01faa41861187d30645059883a7a4848f2710ca396ffabb2ee2d400397730e642d85807508c3e8a273c610c43533f20d02208808461cff18c6ab14c2f58b0c420eed92123c1945100072ee61cc89214422ae70ae110c2da9d013ba96c150620d0d568950c0840fccc03203e834530a8,
  0x8d4d54340421802581535311029819b176ae0d00fbf30bd1104b000a56c6009834607815f98a6000e5dcc39904403311190114e69b00136c26f6880962454301fd93cb0834440a65402a25d4d768420c9caa412c00072a7a6842b460000730e65a988a110d41fa03c1da8353c13018020f01b097869c207096088fd4653ca2d0258003987333b66a05ec529c0c01753022595d0c0000e5dccde11800a8910cdc44a11cd3601cad84608c8110fd45de031945a201bec574604bce01176001cc39941e2282120e19a001b12a868c5b68b0ca000e61cc88e114c2d2d8c810697c2f1eb194bd5aad830cc3200013a078d0a73866194001cc3999db3504705eb66baac18490cc7bda113a190001cc3990c3875fa88a3fd3b42056141c304c0175302ae860800731804609782c2535a68c1000e61ccb53110300309fe9da10041e033f380b020c120e0db05a01180001cc399c44229cd36041cd8700b622f0d1860800,
  0x110258003987333b4ff50b11c22841844080118440815dcc6daba590cc06d84846000e5dcc3991042483e8a81442d44561d0c2222769fe10780c22040a7abd5ab18831cbb8671211a20ff1002a026a0176e22272e69b03611742ecb39731f8d8a33229c023dcbc17921ab1c510007d900da69662c28d45d8002d05af108ba000e5dcc3991246d1ac30e1142d41504cc598ef1d049084175771be0262d400397730e64c7353114124225b1110c88c5c5c1674bc0d92160e19af051023c0d304c557943e85a800730e642d8581146d1ac25b0be220ff64ecaa2a0000a20b6160da0af0be100ff0a2000e61cc9d4c497844504214cd61778820c3874099fe9da221768830780fd9160606c28800398732044450a216a25aa60a6c7564ef08680c61892d25e6aa220215aa64742e80a127a118c2f1bd1063b207e53a78515ffbeb12c001cc39964a22830a1a3fc1005300072ee643e87f174474688ce2422ec31862,
  0x64284510b5c4e7402a8000fe1f7128b5000e64446330fe1f7168a2000e61cc892049870446330fed5c0f81d3886642f0406ad15c508000b02842f9c00487f80ee32136001cc3991242884502415f6f6d80831107340f85513616c2c20f63a20820031b68bdc1e8550018c8195b4136001cbb981246f71983d136d58ce05d0627b42a9990cc4889091dc6aa102a8007302483f87d16a16c2c1c015e07420031b68bdc1e8af000e5dcc399bc22d430e1d9da22041d3d2444848ea841823945a800732e945a8881740c4579990cc074de8b5000e5dcc3996aec884708a03a700ec0661075829e0ed2444859ca8425c2e8003987322384525b3ba1980e9bd16a001cbb98124286f0b5841e184414ed3fc71041e03081680c801ba104889091d50826471a975323646f8b84f8c3c3305d3da288003990fb895fa8ca2d0e8d1516da22604bce01132001cc399132086dd08e12c752af8a214c0e82306136817813b0b,
  0x1141743330f616c744403142380dd994e2a489d12903046001cc3990c4239aab0da240fc341f5182001ccd4c6a830592827c778e84403f0bc174601f4180001cc85a0c3785019fec0e300440c1000e61ccdaa11cc2f3105d180001cbb987320400a8206a8228cb83f1761602d85f380710ff01d18008aa9632c0683d93b1d10418818b90c8b0c49111d8670d04bbf5cbe2ec003987322489519537e2282285dc98c992ec450ce2228414112a33a1987f86825d0a2847eb80c718caad85a115ba32dacb9a615b1923195c8c0000e604909632b784191061442d585e27176001cc822c382204d8630c425a893a507ab6022e3303eb4de7c568b859cb99757a2258005e141e2085d01f7847103e86113626c003987326f44705d61e2e80009664e0f6d104e062198cc9bd03a26c0039873223975356106175e1d1012c001cbb987320b84b08e0200541019780501daa03f73d889cd3606c2154318623db449d289b,
  0x88a2201089528376e19c3412efd465531298e8d9715b2bcae04a80014a6571603214a001cbb987320900888e3a23003f87d14a16830de13fc3201f8a741ebd5aa83d40213818866c0464009e3918c2e84401f1178bf1f92223a339411372718e141b3815a29400397730e64494db19022b110c9734d816c39c6c207c4585d616c35ab0880cc84441ddb24595b2ca0ec7e320003987320c42588e320bd5aa813174b440f85d6178f0440c900065ce201303e6656c031190001cc092183784528a73ec65c2ec5361a19852800730e644907d9b60fe8aa0f5ead541ea0109c0c4331990262eb0e01f1118c4de05e14e001cbb987322485284b07eb60fb08b0bac2d86b56111966c492210776c5280072ee61cc89296d1610782307a804270310cc6431c8c60262231e8baa218bc45e3e2444746705e786a0841937270a75418a514f8e0b43a38079015d17614a001cc39911cc2c2f5b3cc431800398732248119f6,
  0x48044d52c869e1ce8c88304322c380770412f871df0042001cbb987320ac3c88a0f4dd1b9b724a494c370663e57ea9e54c0fa084000700ef2fac65f09744e835355040001cc8591200282ade494402cc6deeb08d4d6d08f11140add0210414b84689512e044728e711934aa665a2589d9362751480280039714a25c1654d0b57c44b800730c3a20b580db76f270839fe294003980b00e82dddb6b020f274ff12e001cc8880a5664d709a3501bc0886db2b93840d486b17383e8741733fb32895000e5c293ae1261541602d74015400397730e642aba011c2281502f59c6171139a6c0d845d8a50b016c1d05f8467f84a8240227443e8ad38071009d5203665c41e03c640fd8eaf56aa1043143111128c9111d8670d04bbf5cbe154003987322b44531d08395ae70ae1114052dbc80c42b400398732248228335d46732a88303e221840ad000e61cc892ac44a8cad5f3a822809db137c8502ee4c10780d2eb56,
  0x11a150d7b550d01d037b0eb020441d9b634204c2a0000da1d8338540e992c099bf36c0442a00073179c41c8bbea1502a00004c1443786b3557500884ea9a2340039873201000b543fc23aaa83706a0d8e880f96c1f6cb8380ecc88288007337cefb8110ec1a8135c6110098003981240400a9a90d531821dce354940720e61a81f5386650860003406fbee7fa5f03706aeb263cb41b44d5d4043000e5dcc3990580b8185e4c378ac278518387a1b882b0fc23e5b80e39c69441cd405c001cc3990420ac2a88e0f5724f95ed8d0038078433a3466a60310fe685878d50e61c0105e55200ac003987321dd6418e11c7ca930343c41a986b550e61c01004397d2d0d08d950210c0030eb92d603906ab4f7867a03431c15400397730e64080157106ac4708a0f4b21a79977121aa8c88306922c158e34a6d61c538b7194a25d84227c865310889360ac000776df7b4f9468062038079a13763703987097c0ac00398,
  0x30001cb80b9ab01c1482f984151640100236682f9c401c6b82e9e207e63d65d9f0dd6c4e01060261500039904c7100780e09c7c82584cb3e6ec2edc611185c2a0009a41602d9c00274e8c50d507f1b021dce09c63ca1bcd50036827000a60040db06709c001cbb987320bcffb27a2423822af7086001cbb987321bc3006b0bf28af208e1140a52e888c2e09800397730e6416cddb09354475dd6a814264043030150e887d0fe13836b5561a0441c06f10a7f81358c97ceb02c0da370060000680e86dac081307668442800b92c382685a0da000368760d421008d4d09c168dfe4b026138001b836c04c42000730e644901002a228db06a1082142c05b37094c0e8823b373841c8b25e3703eb3ab602d9358880a80000c02401c6941badc0ef716a68101086d835018000e61cc8920862282a01804803ae4d4d9391a01b9a05b8bd81ddcb0e8c712b834106c46458828984ac6a0e64d810c003981247443e87f,
  0x2015400397730e6408cd511c6a8d2873beedc41a82b5e61dc2688802a201da054000e61cc80f11c0ec2a0775b00c6a61a198cc3c3a07009b4c01d800730e65873584a61e80a810b260cd2499e35530c2b0730687b02a00072e044d5073beedc41587709ab600a880a980ec003987321e52987a6e8dc9b982b000034070247226ae3406a06ebd2635ce1c83986a26c4dc9c25e12b050001cbb987320b9c41e80f4e2412b710420a015ad90aa0cc081f2354d3c3c07310694e45b8a1c74a1c5b8c042001cc3990ee238451f2063530199a1026680d58340d4bcdab2131101c041ddb49c0ac003987320340739134b7b44708a0f53d8158780ef752e4cd84a6d3ccbb72106dce45b741c74a25e03bac686444028000e61cc87e11f2dd7080e8b73d8e74f110609400397730e642b0180fc23edccb7b7e03a2d9ce1076ba7f828052711aa4a2c56b4c284c806f742e72dc1c96e03b8250300000c054ae56126a9f1,
  0x56c3828800730e64490740d168c455fa06a6ac4407f0fac3809d3d0227604183b000034070e61a8390d59a54dc9c1360682572f41400072ee604902806c0ece886d61a1fc3e8110a97ddb882b0ee0640c8000d0128420580a8001cb81002a0d41ddf76e20483b8584a60ad6ce4b066074cf4c30680ec00398732248405e133e04af3034398741ab0831101c245bb1bf0048003987322483405a00ed5980253af820c411fe34a4bee700f0fac3ce806c11145cdc52e5b23553583b000e61cc8920d41d81add39aa7443f87da7820e68258111406ce660b8c7a8088360000400a9b606a001cc80d01c090d28379b01dc2d590a9a040db06a024ec454888050001cc39909f464108280fc23e5bdfa01c1a8e72fa1060417c021000e61cc82811c0d4390780d46ac098153420c60f9f5402bd41e828000e61cc83b0aa694470540e60dd7a2d9bef3183b87009a0d485836b4405671af3070680444cf06a000d51af,
  0xa0ae69b036106c0000c0210541602f85b38071009d3a036354c503f8d810ee7062a112f8c78da286a0015000730e644902a38817830b566161204402e6b00441a0628e2c9c15000b3683d01d8ec358630c83400013022da28e40b80039901eb602584c8d967d078ba31005680dbf090bd844618054001cc83a614220109c40c209c080157680840039873203c472d8096132cfa0f102c3cec891106084003987320341100e006238c51c407e1842f85e9b0c302646c65012422c724020600039705c060092d735a0a81682f96186c278290320a01580f01c0d010e630240002f84e0680026930a0420ac0039838817f0602110783d85028000e6444617042001cc87e11f5d00c800730e66b90509bb6126a8213e2d52640120fc23e5b80e39c6962d88306f73ae84d81c8352db26e0240000c8120d40d8d580d024001cbcc6b9c0a02a83bbeedc42881002a0483b82b5b80dc199a501f4e0cf03402400028870,
  0x8a60bc208570cc806c184700000ce21fe01ed5c5d04c08204ecf999086001cc0920b017c2d9c03887f80981bcbc62b0183008a1317b83000083ecfb583f66202083d7bc540b5a32204e888b91918a914af030000e61cc84b07e238c50150267002c1f50cc1758681900006001819030000150303d810c2c05b3807b8098363140f0150000860f02598a5b07d40a81301e700e20660c27b98759302210c000360067bacf861310710ff03d01e61d6c01308266421800b261240818f06c000310633da0fcc5015026304e0058060001cc39912403407003114628e203f0c31b0f69ee9e81883304c3d89481ea1441820f01bd80fa96c44141bb6339fc434c2c59cb9d05054001cb8290600a81b03bb4c188f683f8e26282c0133800a40004808e63cc4010076001cbb987320341100e0062384518a3880fc309ed5b33d1860620cc132361ec4a4122ddbd84281f441a5b1114f4a08ce7f048c4c6167aa59cb98ef,
  0x730e644904b07e06d6c1f501e710309ee065784345ff820208b94656515f00d8000b016cf71c006404eb99ec0360000c80d044038e20610bf36313032020288cb8b507f89c0c80003212c1f82e037784318c1020054cb8190001602f9c038804c0d99e036001cc3997382382e82e5b003ce2061886044cb8158a6c343302e0001602d8075b314c0899705c001cbb987322480c8580be16ce01c43fc04c0d82341f67dd29fb10465cec862062e4041e038621f44453d2444746643386997dfa819000e61cc845c642397a8100460000c8610b410ef088241e0640001941f67dac3a510408c3102a02b6fc53819000e670e1971742204d80f78429c15000730e644904cbc20c8452d8182074080153ba65c51096032001cc3990542480c0198d80c0218b30c217807b566162202384905c0600039941f67dac3a50c411cc53c207b8bd01e308eaf322e1672e6d8a2a3cb79211c0039771a0580a8137c06b8cc98c,
  0x732248f688a0c5698040580b670129013104034260320928310a07d10696c4453d7e448404000730e64fd830b3ed604703132e0901e99c5ea0740680072ee61cc892010228260320920d90646c4280341100e0fa20ce206137c1992d888a7afc890808000e5dcc092060336cf88205c0c4cc808026184cb9c49da0f40780ec06bd4ded080cc4886711d1984844ea6e16e2e14c8af1320200039873219053062723600008085b47eecfc076b01ea0e38e0cc0900cdc137b4400d8080000c2cf8613887f8070443100c0003580480441d98807b60ccb866026700180006af67c079c40c2b701201b3101101e98c31205417000730e644901911465c1eaf503a2bceebb111006c0001502628ccc819000e5dcc3990302480c81b3da188f603241f67cf70820c216ce21fe01e038ecb5710780c209990266f4cb86607abd68412219c4746609d4dd0d05b8b85334c730bf5194e8d1514d65e5b4b0b4cc026040c000,
  0x7617385e2834dc3b4940c40100027dd4c10cb580a81f76801c00397730e640080711c22a8a80a6e00100905375c14827c0280e24c1682f053889aa39a6c0d840c0080960fe89842022042af81301e18587019b4c06c24a1310722c9f13a280a100200072efe09081b000e60491c43fc03c070443a2bdc3f80f000e61cc85f0bd8b31d08e1141267a31c0cc064001a234004c0980001006c66d9f1040741735864e090310300be06415008000e5dcc399059314533915b501cff08a19a1004131d086160180000c216dc8ada38810c0702e000075c880735ab683085b38810c0701d000e61cc89264eb72cf862060090c4044b696ccff45c61ec2de600f2e71a4b3b628a8f2de481d000e604904c03a1842f05f0360caf08626aa0400a997142289858b5c4e06c0001b8d806c001c43fc03c0702303a001cc0926ae03ce205e6501142498c4020400a8621431a45107dc3c06c000610b6711ab80f01a001cbb98,
  0xe5dcc3990026d16b88e7cc1d41653e0214b8ea081b9c2d85c80a022bdaa404202523125a501061e22848b61e4c2d6001000e604907cbb61f441a8e62a27c5f13f4d2048003987325156d9e311cc547d83310776cf9a500f0044003987321843187a4fe2f9438b0140fb93788327f3c4f380a000e5d66808362014088100b2b5cea1b39820b0408780e54b8f95ce1722f141a6e252020000086d60300500f5ae6d1fdd3e0c61840852e3a8206e70b91782d93f008000e5dcc0057a8fec1c8373c0799011a31072b1b606303d22e8e00f000bd1ac0630c20296bd3e7f54b8081d41057385c8bc16c9f805000730e643e0058c2229fda02b307981c44202b2b0d11d3b5abb6974be248209f492d50e9a45f00a000e5dd6aca8c2015f402ca5c0201c83740468c3981e35c0200000a010d601c0224046b839808000e61cc8630c21e8d64beb2220df70ac168a19438e1760bd00500034d2c9ac0620f039411007
]

private def stream6_2 : List Nat := [
  0x17ca149fbbc006001cc399064498471fd2721166bb56106b1aedb30018000f39e508802800398732015ea08e7cc79a5652e018028110fb03c058d61a37620deed87f6b020c3a8710c29600280072edac0636c02ad609300f020030003990f61d4040186dadba480105e81fee7013172054003982580dcf026134620e8fc8b020001cc39901e1ec3188e4056601c44202b6b5ab3267d21e28f5eb1a8a3c040000100068aaca00af52563e634c02a9702203c040d6061002001cc39959546cd708e0e61a501038064c60f732707a1e17abba038fa4050006d6030008057a8049fd881ad72b00552eb9c0405c87503004ea62f458d290a2cc3002001cc39911c92d280830f01caf6018000e604907cbb61f6e708351d4dd8009c17c3a534813000e61cc9d4114070e9812000e61ccb585f82381b83910268d015ce03c1cca2b56020001cc39901ed604708a0ea18d015980711080a9a23a76b41888164cca03c00a,
  0x1cc3990c357c053e6114032cfaf4084bbe4600302c03ad64fc07820cfc3096041980180072ee61cc87b124e45c00035b6c34450440f07f4d1b0f7036b46a8810ff7a433251704e11c2a7f
]

private def stream6 : List Nat :=
  List.flatten [stream6_0, stream6_1, stream6_2]

private def exports6 : List (Nat × (Nat × Nat)) := [
  (818, 0x11000897011061100, 0x800000008000030),
  (1021, 0x80100008d7800000000, 0x30),
  (1029, 0x14020d0802008c00, 0x8000000200000081),
  (1182, 0x1400302846805200, 0x8000000010000080),
  (1248, 0x1000892c00048b00, 0x200039000008),
  (1271, 0x400000004800000, 0x8008000040000000),
  (448, 0x1402490c06008e00, 0x8000040308000081),
  (785, 0x400408404804000, 0x8808000020000000),
  (826, 0x1140249cc8e02df00, 0x88000400210000ab),
  (320, 0x9010000000000000, 0x4000000000084000000),
  (1480, 0x9000000000009000, 0x440000000000),
  (1491, 0x9000000000000000, 0x440000000088),
  (1495, 0x1009010498c00049100, 0x400060000000009),
  (1506, 0x19050498c0c003d00, 0x80000000840010000003),
  (157, 0x402000000000000, 0x81000000000000000000),
  (1330, 0x1140a498c0e048e00, 0x8000600210000af),
  (1513, 0x1040049180c000000, 0x10000000000010000000),
  (478, 0x9402498c06849f00, 0x2002800008b),
  (488, 0x9402090c06008e00, 0x60200000081),
  (1227, 0x94024b0c06008e00, 0x40200000081),
  (657, 0x1081006490800000000, 0x80000000000018000000),
  (495, 0x10110124d8804820000, 0x80000400800489000000),
  (321, 0x1000000090800000000, 0x10000000000018080000),
  (1277, 0x10019000018800000000, 0x80000000020000000000),
  (1436, 0x11002000010060000, 0x80000800000080000000),
  (1336, 0x1900285e0058e0100, 0x80000000400000000060),
  (1437, 0x190108d486480cc00, 0x1000980800a0),
  (1444, 0x900288200682ca00, 0x804100089000088),
  (994, 0x80, 0x100000001),
  (194, 0x400, 0x8000000000000880),
  (660, 0x60200000400, 0x881),
  (709, 0x8810000000000800, 0x2080),
  (822, 0x1c010044200000000, 0x200000000000000072),
  (212, 0x18000000000000000, 0x400000000000000060),
  (620, 0x821400000000, 0x200000000000a2000014),
  (329, 0x8818000000000810, 0x80),
  (193, 0x410000005140, 0xa8000000),
  (19, 0x0, 0x1000000100000081),
  (134, 0x4008a040f00890c, 0x80000000000a0001),
  (188, 0x400000004000000, 0x8008000080080000),
  (153, 0x60000000e, 0x100000801),
  (260, 0x9000828000000000d600000, 0x408006000000000),
  (170, 0x2c200d003100, 0x2004000),
  (169, 0x2040004030c, 0x801),
  (262, 0x40000c000c004000, 0x800a00040000),
  (178, 0x4000000000006000, 0x4400000000),
  (266, 0x4000000000006000, 0x440000),
  (147, 0x40200000c028810, 0x1000000),
  (248, 0x8004000000000000, 0x40400000),
  (297, 0x2008204, 0x40400000),
  (306, 0x1040000010020000, 0x4800000000000000),
  (261, 0x80000008810, 0x208000000000),
  (269, 0x800904007842606a104, 0x802000208001080),
  (176, 0x900004000600b000, 0x908000000),
  (190, 0x30020000000000000000, 0x80000000802380000000000),
  (302, 0x1d0c0000000000000, 0x1080),
  (144, 0x850080000000000, 0x200400000000),
  (202, 0x18400e0004000108, 0x600000881),
  (250, 0x800000000000800, 0x400000000002080),
  (206, 0x18000f040400010c, 0xa00000881),
  (88, 0x206, 0x80100000000),
  (138, 0x4080000000000000, 0x8000000000000004881),
  (156, 0xc0000000c6000000000, 0x60),
  (210, 0x4020c0000008810, 0x8000010100000000),
  (196, 0x84000000000000000003840000, 0x0),
  (255, 0x10460000, 0x8000000000000000c600001080),
  (91, 0x82100000000000000000, 0x100000000008010000000000000),
  (136, 0x800000028400000000, 0x20400000000000000000),
  (177, 0x100010000000000000000000000, 0x1000000000000080900000000),
  (133, 0x1000060026003000, 0x80000080000),
  (57, 0x8000c0000000000, 0x400200000000),
  (38, 0x9810880000003000, 0x400000000),
  (1, 0x18000c0004001008, 0x800881),
  (5, 0x1000000000000000, 0x40000000000000000000000000000000000000000000000100000481),
  (8, 0x1800498009009400, 0xa0080),
  (25, 0x400009004, 0x440000000000),
  (76, 0x1000518401003000, 0x800000080000),
  (73, 0x1d080520800003000, 0x8000000000),
  (10, 0xd0808080400, 0x100000001),
  (22, 0x2000206, 0x8000000),
  (139, 0x81901000000000300e, 0x80000802000000000000),
  (61, 0x198100d080d003606, 0x2020500020881),
  (143, 0x206, 0x8000000),
  (146, 0x1000090000000400, 0x8000000b00000081),
  (100, 0x2040000838400000000, 0x8180),
  (173, 0x1901000000000300e, 0x20000802000000000000),
  (198, 0x50504d000d003000, 0x402c40000),
  (204, 0x9004000080040000, 0x2000000),
  (165, 0x8800090089000000, 0x802000000),
  (167, 0xd0800f800908b606, 0x800400b00000801),
  (69, 0x18004d4009003000, 0x4000082000000),
  (185, 0x4000420000006210, 0x400000000),
  (192, 0x9000c20002003000, 0x8804000000),
  (148, 0x190000d060c003606, 0x80000400020100000881),
  (150, 0x190100d080d009606, 0x20203000a0000),
  (31, 0x19000038401001000, 0x10000000a40000000000),
  (131, 0x83800000808, 0x100),
  (37, 0x90000d00010c0c00, 0x24604000081),
  (36, 0x4080c02, 0x8000000000040004),
  (84, 0x300a00002002, 0x80),
  (52, 0x81800000800, 0x1080),
  (39, 0x90000d08030e0c40, 0x60c000081),
  (42, 0x98000d08030e0c00, 0x20c000081),
  (32, 0x98000e0002042e00, 0xe04000084),
  (51, 0x90106f80838e2c0a, 0xc00000f2c008081),
  (58, 0xa2002, 0x8800080),
  (34, 0x1000000010086000, 0x80400080),
  (12, 0x40000c0040000c00, 0x800a00000004),
  (3, 0x1000000000000400, 0x400000000040000000000000000000000000000000000000000000000100000181),
  (6, 0x981047008f002908, 0x800000e8080),
  (14, 0x901006060d000d00, 0x1000000000000000000000000000000000400080980000201),
  (16, 0x19010240a04080c00, 0xa0000400080080000080),
  (17, 0x9004000000008004, 0x200),
  (18, 0x81d010260a00000008, 0x80000802000000000200),
  (23, 0x9002260e07000400, 0x80000000081),
  (0, 0x901006060d000d04, 0x400080100000081),
  (7, 0x1901026060f008d08, 0x1000000000000000000000000000080000400880900080285),
  (15, 0x39010060e0b000d00, 0x80000000000080080005),
  (4, 0x901006060d000d00, 0x400090100000285),
  (9, 0x244204020000, 0x2000000),
  (11, 0x1901024c204000800, 0x80000000000082020080),
  (2, 0x1901026060d009900, 0x80000400880902000086)
]

private def stream7_0 : List Nat := [
  0x114e62748dba127703f41b000c644bdda4c3760454e983600079ddbba8ec4003545a202d4e8f3bb7751aa0006a8a741a0362966b80d0772aed5000319634078abc311262403b9ae06a0bd421980fd74daa0189fe609a588a6a80018c8972fd6b274bfe115269aa0006317720da425a3104058296a90c4088f94e2a743f076763140362466dc3e40031963457cb389312020406a5a07e6f04539876e4150932a84029228000632c684110da6224c484e142c221db9e10d0ec4003196340540709312059dce14b0d01053f36e000c658d0931209681f9bc115141cc14ba00674003186321eaefdd54b69641fb99bc0db8074be5a652e04041114ec4ceb986c61f8348f96543e40031912e9c14d87e0ec1053914b10c76445398a017800031912e1456b988321775aa585082ff818875022038c52724e01a03508634adb9b7000632c68415d59c224c4821242d780668f330c51c430fd07b4c2ea8003e87b856de0,
  0x482520003196343ec4134896c24d2c83f290e64f90740eeeed9b0cdb147c67d0c117c2b4595004208204508617886c7d8006330225208a0fce6247509202cd8001f266c03a5f16d0721f83b49b3e40018cb1a48c24c20a702961f83b58a352eee7d101a12cd8000620eb7828080e2967c8000fb3e5756ee8621f60018cb1a0e81dcc7081776401e9cfa1142bd079f20000bc798fbbab138315de1f60018c3196341dc3a02d9df5496b8030092843f2987a64014d1f22da250455071f60018c98f484eb002b3e862d51bb3b11b49647d9570ee1d2529ae2aa0600a03597f269a488a840e62110da000c644b81501cd54a595566c3ec3a8629d2218f288a1f60006e81e2ae1dc3a1551b4825040be1b400079836bb66b8323b1000b4405bb14b306c073552963eeed5d810d386eb8bc6ec0018cb1a0ee1d2100931026ba52bbb1a4d59bb21617c51c6da081f63ec0031963506c4b8f91201dc3a1ae94aeedbb182,
  0x1726740044385e0c4ce99d000c658d09510a2512b89021d6c8af9512bd404cf8f977c52cf91b537e0b887000632c684a83197c240c28174227c800319634256159f21204383ed0129603c071854b0845e31de66c1dc87000632c684a8830ec1b59b090112248ebce61175c10921120484400319635384498f44e51983a48e66c0018cb1a12acd84807c4807c81f9bf3e40018cb1a12ab5e808907160392c1853e41d836b369c24187a42066c000490899cc75e1e08b66c0018c89778c77a7087720c3d2101f2000c658d0972902403e3c65353841f90e37e4380031963425c41d011205340725821c84a70a1678cedc369480003d0831fc21c0018cb1a12e3e44807d0f8f194d4e107e6fc830f421a7f07d800633404cf8303669d0450f9000c618d39d530250475d91f236814b4870e044091568830c47da9d4e21d83f14801e904871f21782fd060da000c658d35d9c2240348883c27c80039c29651c21809,
  0x1200e0c2bba2f2370691483f22f508800632c68498901028490b0dba125e4000dc1a47e8a40001bc3ee37244b1e438eb88921c0018cb1a29624c480348ca960dfcbe070921dd07e0db262a58fb000c684a8141f61f1e31de21d3843b99828c91018a581a43786e1fa1bc0018d09506963ca580e01e60c87000632c684b96412003c0cbe12966141a46597c9101c349775261e186d78d384690dc3f43ec003180520ada4012324e1c0890e67d5d01819f4ae5e54e95f1f6520420866940c00031912e20c3e979a0267dc59f233a03807a5866c21844bc63ae1b4454e52f2000af1800da226acce11782fcfca0c1ea6740031a11c676b9c3153a9c4cf8300ec1b4c54500620c00031a1041f4bcb928634050894b33a7c8ce800ae6578afd010ec844a5a110010addf15167c0018c87d86267cce9809e8220454e17302fc5e4214183d50880001c03cce99d0001d83bc393e40018cb1a10467449de00e97167d216,
  0x1ca74a58341e40018f15e02237800318632c684a885106d52680cf5b03783e87c21cf18ec51000a04670ada4883ed6e0360680396f1a84b0b7c3790d3fa7e0fe0b619e0018cb1a12a3784833e4b03c8c28fb02c9101b54a32a24818ce19743d08686d3f8a68fe8bd1ec7d86f000632c684a81501c240a5c98068f60a31bf67c0f920b3e000c684abb566c962d9a410dad54ebd2132c408795aa8c02f4eca080e83c8001fa41c290791f01e40018cb1a6ba24c4808142c8485b9d70000446f4242c852c1a2111bc0018d09546856402811b4657ed915e0dad540a966472024189476693bc1754c35a764ebbad0e822670daa19e33c0020817a2c4f820e19e33c0031a12a9601898d9df530ec9d70e8226474e11e8408fc9fa17ad54003196341dc3b0933bcd50003196342552b94b9302404089606af614d33437e1b4173ad772848691483f22f59f000632c684abb5120024c2b36000c658d0147c2064a3093,
  0x468015debbe46433c0031818f0b20ea32194e48f58ed1327d879000630c658d08319e8dcc9392022048792d81f2b683e57478c216e44e16a87616e2de5be3ec670d53d433c0031963425ccfd0112052cf900e4b03e5e32409c21007a0fb204354df1ea1083392f8f90001b4875c83ae3d07d8ce1aa7a87c800632c684b8de2a36c8cfd010ec1b4ce94b3ae2147c8f24b03d07d8ce1aa7a8790003f47e45e8fb000c618d08512809c0a8dc1b32f8b3460970e653a19f05c3c8000cf1e43ed0890e534f181ace167d2600700fb665913881219e0018cb1a02224c4816401e064a59850688440f211000c644b8776a87944208ab3ce62da5681b8cf8003196341d8368933af5645f8bc3f2830690d34b05907a01102542c8700063c3791a0110241d8cec4635a3ec0031963425c4187c1bd5d03e8f24b0241e346530b384a5817b143ecc1d101143d10a4213f8cac7900063225daa1f2108046cf1831143ec0001e,
  0x1e45640295146aef8180006303c8770c783b0b0fb0ed19113479000632c6a188934be3796c0f478d3845f8bc17234c3bb5467c21274d74ad0229309fb1a43d000319634820fc8931022906920f4202286998302204938a700e834c00319635620498f40ef7253800b0286107a000630c658d0826aa24c48025a42b687a4e142c848440b73c41f6848dd15896500b7c1e80018cb1a17e2f05c893102820fcadf1e8b794dadc0e87887a000632c68413551262fc5e0b94107e4520a841e22ac6220028901383ae0e84347ba7149c049aa800632c68414e11262210b1e20fa5e6e2a706aa0018cb1a1041f83b06d3ae2fc5e0b93f28305220f115299e6a1111034e4b1641ea01521a5f0005667a0124220018c25719e0965c52131a1b46f3c64232b9e042c46233c0031a9c2438f90fb6a8214425687687ed08800632c686e0934b0410fb1fb1567c8003196343d0690934b0438000fb1b62f0fe8f900033c79159,
  0x889614d00d0da8e479000632c684a885668240408d34af3311f87d0acfbc23cbe30acdab88744e49c0495990db14ebc9d71fe85069800630c658d095ade114141631201643e05433065808bd6535512314de82079270d9a0d6436a10d3000c684a08e86233db4baa5328fe141637271d4c48110243c87a3c61bd3845f8bc17234c678000f81b4c69d706e2fc5e0fb28e830048f54863d00031912e36ab986d31a0ec1b9470125980aa9b0f0a767b88a9d34507900063225eb9bc64e21e0ef1e59d22286d000632c68410da19ee4c49a3f53258e144750235d0095081153cd08cf848e96c2b4f90e928ddd80f486100a38d819b3e8860afa128405e0ac10c86c67800633165d1cd10100700200278aef1089598ea4d04557402467a7495fb621586d000630c641302874658dc9811ae80491abd09ed3c44550d0ac9bd38ce90db606821d76d490c86b6419e0018d04c0a6139b4baa1b41482803019e250470f4,
  0x10070020021985646f2358ea4d064012ae81b47619e1d6800afca23fd1184f89e0ac2b858db191c6bcfaa2144b0d81982eb22d4067800630c69c9c282c64d008bca1900491f8281e30c91a0f432427c4f0c70ac9107903406c2504737a6f75cd38cf2a06de4a60f50943c80024372238c885051ea00273d0b6683d0003196347f049890aee2fd1288515c9c4ff06d1e4001b4baa47e58de50d3000c658d0cf1a624db4baa84b0a0b1a3f3120465c18d0daf18af4e121c7c87d86b4e077a1ccbe10a536ba49319e0018cb1a1a624dd1d860100740e004004960ac8de46a4d0095740da0c4af9a20ad114ce8d3000c658d1637270a0498110244d069d731e55f12ba3f10821a5c5699c23d04506d3ca9c4af06b0e928e7100e20896069800632c69f41a23af5644808188d0f05e1be1fc8547a000630c658d4f1050c52be0931e415937a7110c1b670d592ce4340aa581e40018cb1a62942ccb23577824e5c045,
  0x8e8d26d8c76d07f0868f2000c658d00535c2426904408ad00860180285a4c344f10c438cc35106d7589bb416b44300031963425deb862120e3c0d49a4a422acd80fba29901f0694fe43800005b391192d81ab425b0313513004dda0b5a2180000f00b26a114cb0560c66623284726406c0b4db2d215081800630c65e93857440a4158ef9a20200e81c468578760633f43f8c015f1101882cd93359239f98331154787f0006320486e9fc0c4164d648e7e610419daf1145084351e1fc0018c3198623d5e93857440ae6880803a070012341fd138c015f1101882cd93358fce470331154787a800024376d15b71fc0018c0260500b5d1b5200a3d4cb0450893487f01e0164d47a8001fc061a4c4f2f22f106a0e1823f80031a1054d92db9bb4240d0688410c3050a8fe00015831d173302227090d1e4078059351ea0028c2710d6061a6c4f1e40027ad021a60018c31963414026cf5126240678d31e4e8ec34d1,
  0x2168006aae63f2b9452ae341104467800632c684908909f44cc99b3120204f1b43710852300ab17680067800630c658d0cf7da34d4c5ba11c3c87aa457a4e14010089a20740e029056314094492064303110e7e6218455a018a002d736c2204302e85cb293bec951d2180018c9ac7e60f41988a34c1525bdbc2200009a8412646a80dd942180018c31963418c14c4e1269c02e1ac2da0ce1e903000c618cb1a945138441031fc438778ec4e36b94e90c26a10418cc50b9651c25920d259e8e3826723148f9cc7024459c12b254a48628006321882c9ac7e60cc454b7b78438005ae53a21277dbf2180018c13b1fc0fc779a620615075cef886a74313f3a374688180026a104d54ee0c41194e903000c658d4e186224c5f8b91788202e062536a74868fe000c601302805ae8d210051ea1502e96971e0587a800ac73c28b0f5000c607a8fe1e20981402d746d48818ca21815a8bd1889c18ccc0880d60607944f,
  0x30a3346c1ef0d416835c3928e000858d41a80012dd73094904a1000632c68498904b06fc0710e2d80e208be71144ac003196346565c5741264392c57a1a64400031902a038a296c0690452a08a21c0018cb1a1a611e5b09010d378c310c8221b845290326e607e8d3000eecb658a4153747e10c000c618cb1a12a2159a09019e8fd2bd96998f28238150facd8c29033109cd710897909cab887819e0018c319634256680310640ac2380576acd94c8908a691cc288a99b046b89030003789e06d9be3d400318050115399885c433c7aa3427811c67800632c684a8f2310240408f54253844908936744d33987068335a3aaf1b10514541756c3d400318632c68858d404c0a016893102e9a089de5c61a972bb65cc3d40016c1a81ac3685a872350003b61a8809050b11a8000640c718c7a879000630c658d02605a0b27580500d3844093420842d002e65cab8e08ca341435069800632c68ca8819d633e70904,
  0xa1c33c0031963436849da14e0438003196342086a5733245b21889342c03ca14db1ee1b6870cf000c658d0a1126e8c0100800961a6881d0396423a8de4b004a9a2340db118193fa822228e09c0108284003196350a1c9963126240409345c0044090cfae62851fa57970f28871bf36a9604208602b2fa70d69474dcc6e08a0db5a10a9e58227ec5306b4102840031963425c23d7497c91c484b630a43a088731149c1cc06daf2438003191065b08758a0db5e50ba14b002283c4fb21c0018c89778c9c27007821c0018c3196340a2ba2fe310205804465c42846f13c4681b41a3ca9706320888a604e618250e60a28400318632c6895d745fc3c849881600440a3c110dc1cc45302730c11828a1a1c0ec3510e4e028400318632c68bc826050012b9d0b30e24df3d0e84ed0abf86a2847fc50a703d4f0850800630c658d02801e03ab99429b624c48185a901b620179000c658d0d42d824c48081424858070af,
  0xf88d29a2e01b404a232e219e23908c31114b8da5ae5a1cb9801000190331001fe3fe2b86d000632c6849a587f40ca0888a380704420cf000c658d0a112823867ba3004020024d10396423a934422378095744694d04506d77b3a5cc50e86310c7b8a1000c66141637260440957426833d4ca3f7950c4a14112202281dd0f9d23683527519e000bc96c284f186f4e29c22fca10006333f03688a3b53a4bc800a195d4a380063236aab4fc9d2228a100063225e088731149da74910000c618cb1a050620498cf21d3ae18910a1850a088731149d94dce9b4233c005731e95d4a1000630c66d90290508446f13c1141b47bb98a1c440003196348d2858931e43d2088731149d94dce9b42438003196345b04980f01c9694d84a0d69729dc1610c3d00031863233c14805ae73ac1d8478632d94e945a18056bad7f0f0e627d88a19e0018c31963420a2cafe1e95ccc92346003c867c110e62298110e730c1036b05,
  0x80100003196341fe5c3ca1262406025710c21270d69114796088d32d841023a9d97c158c2bbb1ab6285ba179f43000031963424c4825837e0545a3601a60018c3196340a0498c00da9c54d05609411069ce34b0e9c0a9441800018cb1a9bc11c4989028a054c2a700121cd4e08621834c003196341fc69893120960df8152d05142b0f51a82d06a980822229cc0b71bc3006122442666da60c0000dcc7a800630c66870805c4b9971ae51bc0018cb1a7762047e0d516e2d10bcfa16800100a0c1aa354003199660392a16c1150446a00063011423d7b4b6a742505633634d710d3000c658d09510acd0678907940ec2394502a6159b0d453291c3e8561ea40eb8d780dc1cc459e078822467800630c684a828ade1643e0543329c2b70d4000c618cb1a12b39d1f8810ac0a2b78453241f02a29aa8812a6f009adb6683587399ced86a0f642c33c00318632c680e01d94f619d1802010010af0818ea5643886d,
  0x539684430400000d02398e3201cc678000806403c07353a6381a040000c658d08221c8d2858f21262d02043148336c2506a4b745486d0e42c3000000f012e84b48b40001003906a1425a54ea65a2b4c672040000c658d0750f14ee0b0931207927488a142002271634e35cd5f0060f01d4b74390800018c319634134010a12c6e4e142e00240449a04012823aba0b447e0a2859920ac9c43886d9f95113288a99d159a58de0040018c319634f2a188931203001d8474a0a765b0150ac51ec00287fd012bb08a9e93f2088b4777389298cd17f380431b14363d85a000632c68602e01262402b3db4de9c43886d9f9510f0a65114024448156973a52e25a1bd44a2599a1800018c319635600411478ea24c48028533444454f49f904538a9a168eee831bc4a62bc5b8cd1ec8410d0861800018c31963433eba57b1203011f828a168d0c905688c4ad4ea714df09c3886d10c210455442d0350df41101333ab553c,
  0xc64909174503d0001ee3203fc71800632c68218422000d18a00500cdf89a3da3205b8498900b61e6ae1fe82c629a00ae162218ffa211a81c8c013b4e2d04220388a238c8e118454350001c839a38c71800632c685a00e4b824c6a000631574168cf1910c8630d49466386f13c4b603c2524119e0018cc110dc350455651a80001a04333e3780006e0e67b8b48b10127b52086a094a686a000632c6ab0893120e9d37986b109062104a9f6a6d2d88ab1b59067800632c6a758938623028605d946638678d306811c218f43166003c55c1109bcdece911430000318632c681402d278a744980e0f09c03507114234c0031963420ac03bb1202bc5ba10110600070cf3726e07e8cf000c658d10008e82849a5a21433c00319634146ae8012c758618893120e9d37d888853ed232704e422823871110d2e5b3e52143f5480c0000c658d00531024c600cf794a765b42d8621285a50cafee62c008a0801e27d9d9,
  0x9880569cb4278212821800632c6a860900e0308540561809bd388712d6784048600e00018c8d5a1b6005d08a185045050c20009bd3888410c1c61a29c2d602460000630c641693c53a96c5a056094a7286d8011022abfa771500018cb1a0b36b42a44f53024138a9d3c2024448609c2d0042341a7ce507b8a83ec1c0005848bc180003181903c675d0b0ac9c43886a3fe5a4b41fe1ac10c003196341006009319e174b718e0c01c0698430840d0c805b82d3a44308a37a10000318632c686982805a4f14ea5b86224ec03bb01c350220fd4e0694388d3000c683f8850f110a18d80776218578b74203500031963517aae0933bc640ec871aac108451a583e96c38000630c658d0c81e231a194a31262404fa0b1a838c9e29d4b616eae0d1884110251fe1082b858a213fe1821d9b86830dc7a3450c00018c31963425c2a0600e01c60683867a240278151ae87d0027068227c5885b1e888cc53458760aa1b860,
  0xc618cb1a1903b0758971b47f84820015c2784f8b1442d421c0a80008d0af07134c0b8303af86370c3000063010c760eb190368fb06a13c27e853500b36b54ec360695158f9cb2324694391d45e8c09486000171021800632c69d14282c73b1c9b5b126048088400862a275c31a182dc2c85db5a15227a7153b28c04847b142d0db20a8bc180255832146c1cc08a080002b145e18015abf5801aa96c850ba1822dd05a060dc2dc00318632c684702d058b4000b937b69c537a9d2c761438d8108f510250090c15f4550f736068045073696828850c00002a02c85db5a1c02a44f53a9c651c310136285a5818bc302c11a80682a0003196341a84996802b5ae9d3422146c9cc08a1800018cb1a12e218424e9121385a508a21a2fc5e25c3c88200ad9a1680018ccea11559a8945e4826b4048562d29c4388a80001522785d00d0ccb7070000c658d0431210c43850b4686482b0b44de9c54e8710d5454f0968,
  0x4424059f9fb43d132cea29228455139ca1be0c0003196350c449881038cb10b35620e0c0000bc1722fd0401c000c64434e98fc228040000600082884b0a4fb40100063431427cf5004a604a08e080e8c0e81c0153440400472b1d49a0432b218054431b70376db802000c618cb1a1da33075a0013e2a04f3502ae16c2e1fe2a45560b1ac15c2c40d8868600d0ffd952c80d61dd3823c2d0951294604a14312024e390e30a8000c658d59739e240751b839c0e05a0006322d0b25601bd3f80d8a8114e85b61a67c82a00005d0a86b1b89a61680018c31963511a51093120220300ed1983ad000a813e2789e29d8862dda80ec10855c2d85c0f07f8a91aaa142c4570d7b30a3d10c380c00001a1aa0ba1b839cef7187fc350ae3fc2a0005b89c36ec3000002511a510880c02a0218b716810c0029dac01645b8000686a82e86e0e73bdc60da0d42d0001570b61720b1aa1096601a13c53b1206a078b482a1400a8,
  0x45c148000620de65021800634254202733ba10c3a0529c21819b0a807e120ca2410de100003196351f449a414b44088320e41a420540001b83487d86000024844bf201e0382903f0906512086f0a40018cb1a36824c20a5a0a40018cb1a12aaf8028062e076d49890080228493fc365384d894697c070815aa8cc418c2a091a029ed4d2241d6ac3f47d8c241c750e95188b466843000c618cb1a12a1182482798c6d93989011422c1c9db3cc1bd2080901ecda5e405112d8e709480800018cb1aa4224c480810602144a3326c2d525c82f79276c450927f8fe67094597c070815aa30a8207da0917a2c453a0e4201fa3eb44b5241ed5a8c8c2334750e945a0c000318632c6a2700197224c4802f3312d92c862072120a2cbe06061404a430fcf18b6a5c0803adb0b5f1e031cf608416c40511830000c658d58a9c22040e10242e82483840000c618cb1a11c25c180c818e24075b5f6ca3c0f8b7213c2cc5c1f9,
  0xad75aa9e34210c6c8200006342144a56c0a40018cb1a464100290856649d1d305b115154200006294b02eca30a42c429000632c689d98085a24c4084a078148c68150b6510c5c5798a224354e13bc4346e08442f5a029000632c68070930a4a692da5a0e54c6629691b0334351f131a7bc7c0b1000c658d03c126240c685b4e09b94d86911d37934431b15695050be0a40018c0c61e10c8f989e0800018cb1a0a613826587126241d9234754d61c3812022c9818362081138ca8b105e1242305207e2a0de3981140c00047d48214a9b3a710c18270852000c658d25b53a24c408a80c485d0b01c1620008290120e83454000632c692d89308c6d8290006342144a35432a1001785212476c310a807e121cc8434821000047d4802a00a80e2cee70349941500019b2411500b8eb9940d22a0003196342567086066c2a01f83909051920a5c0861f8811068cc76c0e16d3b16a86808a8131fad4d22b57464738e8,
  0x2d8148078482822dc003196340440909389c2d0b60700a4120224ab94313c2cdad0a805d4ed3f085500d941f1141c0003196341882e05d1269bd4ed3592412422a85168000b60520892ae2785487c1c00013b4b603c07049ba09069b4c90a40018c3196356d51bcf572424c48026746044090400a41c25405d2d82d05ba9a4b64ec3880f01c5a6e825a93e1a85d0781427a0470400009bcb456a1740018cb1a078120c5093102f7c2d851316d085b80e02a6021694498b15c350893bd384420dc21b5a10b8b7000c658d4fb126229383980e241cb4da516e0018c319634320780f18642d049a0b1320f0c505b3dc62c6c8ff4e127c350b4000c658d4354b64ec4984201c9685a000632c68428946649d03988a3b61c00031963414ae609312172e965c789e1643805402ea7424d3d1147902d96802b5aeb553c684218d9052000c658d040126240295ccb974b02ec4f0b21c02a01753a1269e88a3c816cb3815,
  0x11c16d3d0ba0016b5b6084b7e1c000318632c681302d746240384231740505f0bd2d81882e05d53a5a024b864829a434861078110971afa48d7926d230c20018cb1a0c224d4184208d494d7924712e28e10e52227103080001c03ca0848092a74dc85917b736e0b8d17a0018cb1a03c02c49dcf25e4b81e0be0c41702ea6e11d4ac6039065306a1e8be000e34605ce50818c60000632c684a08e0c418424842628bb63401192ef6d4e1afa4ae02e95a824847c92c23b4ee0473367180000b643d036124dc8bdb9ae36e08590a8a10b4c3e0c75045f000632c6a37016126238441690a89c93205b17a0018cb1a16e24c0f00b2fd73c978ba17a5b23701687a03c471690901242a29a3721a44452a4c82e8003196341882e0ba1269c1c80ba000c658d5cd1202e8420862d90f407c840901244529a37218cf4c9f11c0f93d8540d34a9320bd000c658d0970c41702edc24dd2dc475ce0922e8000b789c2dc000b4,
  0x3e62a44f0b867f4989291f384898890a9000c68b346e11c221320b4000c618cb1a0162c6e79565271ba4d08e11567e74b411943c0789f31334989212523ed160a90f636ad95b8990001882e05d1622dc0a0700e00000f00b2ae2c400319634c5137a9d2d024c4804970c5053480f0d01a4ef086109481a688ea521142108a50093daf03c24847dc51c21ca444e2070000c658d09510a2519926d0b816e2d96e3b603c0708a30618400005022048ab01d89c2d0b70520781202218d35f2842d861a930b45881d000c618cb1a08409c16001701524b70934eca6c0701584651008c572762104300837a238451e90c20018c31963425442894054cc936b6174c16e2dce13b66344503c364a687d10b0c680a4e8ff03a0018cb1ab74185b5a3f1262419a811024074054d100928a270702774d41e04817411817d376fc16c2e3f307f7004525211359d3d08e0140018cb1a53a9309e0930c56f8d508910810697a85,
  0xb9e4b8cb03c0c665c050004dea74b40693c465c4483c0884b8cb06b6bcd36918426cc18400318632c682909312113937a7132b39e2f04472e218425362d06f4300699c2784f30f01e2d39a0a0613c27059d2667e47c929c24563847011339214800319634078059981265fae792f32c109af13324847c1e1c225c70c6f852000c618cb1a02204937a71126242271959cf178223974b4210431680c06f434ce13cc784780f169c321a0a0613ccfc59d2624a47d159c218830c899c90800018cb1a2d824c0e80e01e50424848372660cb8640b265673cfd8bd73d270140162285d0b4b3221034d9e2d30f80e80002204a2705232a1100e800630c658d04012613c05587850e881681d8461843838f01e038a08480926e44ca9d4b61900a0b7174224c188a153525370fe11c028003180b7155a0884b3d47c780c61e22a4f88a9000c68c226d11c2e800318632c6828028b9ec98aa9571213200b03e4a62dc0031a,
  0xc658d097106d883089014691edecb60f42241e04807f2f9cca534dc9c14e58a11c1ca3f1931142a10a061000c658d0971075490bc31120cac4721315e28c3d3dd4dc218424e1ad037051800632c68afa031260383626e1460018cb1a12e18523dbd96c1e84483c0900fe5f3994e0a6d3729c08223839008326dbc308000921843d09e01c0549d83c07e8e829061000c658d0935369b847431ae4434fa32c1468344f000632c684b95f4e21004800e01e0f01f8520c2684390413c297044861000c644b8830c457d2381d8741243803f738100073784b40c298b2c42c7cc579096b81c00031963425c290611205a037a7802a8ecc98890121192e07000075eac8308a0184003196341a0360931209f8c98460a40018c89771b3841825a72edb8b406c0800018c90d10641a98a176b82bc180003126581781d000c601800a7648d02780447f0a016baab7407431198092100a080f0a40500c9690de1840f00b,
  0xa044ab5491502785a0700000380a93b0785111c8170d05a45a000630c658d02d6c4278498905320380a93b3000f044a3a9c21a06c8dc3d082447572150001378701501702e8b435f1380a3862d05a434070000c644b84605ea153b086168000b70a900a044ab27189c2a2aa8680e45a0d15280782a00013728203c54800632c68540900340380a93b2ce0f0341444d205c5400063225c4f05b0c3548c683c71a96a7090d1500018c3196340b5b5b87120044ab44e6c41c02e05d13c055b71673001a26c2690121c00031963425c3816e1200380a93b3005a01f8890d016e70a7e0601c0003180520ad8a58700202c4f38774416c30d522121c0c603c0804ec38000632c68803cf4168244088a17685038000632c699589010280d0ba1315e18400319634d61d509300a044092992ad1383816e0c20749e3774b603c0707a078120a226e4e15252188e0e50c40416aaa762844ce18fd6245e08a3eedfc52008,
  0x162170af8b778d16c4486305f53d3cd5a116cb0dbd8b07ee5c04000632c6a70893b169705b80063276c4555e124feea34e1aae2c4004d7132171d306f2bf53ea155a6e4264003192dd154450927f738421099078a68395581320018c18d3420984c80063091d2202d0e00018c0080e00785880b024170aab6b15209816849090264dc8080001c14e8640c41e8b70bd16e2ec38000a92a759341e0342f4000bb53a2b59341e0342ec00318632c680a0111262045d36b26e2a41300e0909b94db8d11d49e70c314a02285c8fa41e2ec0031963496c49890078120548051684f0a2a9b4e09b80788eab70c43916ab142ec440bd532d0948a904162286b0ad4402b400086aa95445e800632c681e0489c26e8408bc1148250a1071760018c3196340b5a40b14b36f65b29d12624040b870222241e04807e188ab4be28c94ea4b994e09bac54e153823839431b126e85e20511441d0a0b7000124380640c41e8b70a9,
  0x2dc2a4028112ac2d04307a0d82cd388727dd35c1e00f2762d000319635554b486112762884d523e262aa403c4b42cc003196355244989e4dca6d3808e0d555a18c1610c43670886000c600d02d48ed203d01166496c1e03f3346703401a000c618cb1a03424c48396750cc856b586d6a541308a46262c5d84537296c0a5ca174c9c3408970c7a1c708ea5b3a5a08f018c818f98b51662719fd2668ad3c8881a0000f024141336024341621760018c04b04e0165b29d2ac4f01e0480f4514d124301a1a00496a15a0018d16e0342144a3dd8dc1c00d00063004805a316d60985080053a1e85081a034002a4a9d2ad0780d01a000c618cb1a14224c480140237285d36b152c9d4a86804c1200b58a1147a11898b71a514474e11f53a5bf8a1000c658d25b126120548052ac4f05a0ad01e9b93806a486238508721420018c319634021990931202144a4d00d81e936a5e6c36980a01530acda2d0050e01244c82d,
  0x341240c89905aa65c39566c40c042894665699ee86c02a668c2b360782c6e813b4b41729858ba9ecb2ad0080000c03519a0784ec3907a2d01842039721243479b2c3e60c00007201cdb8a58759261c80031963425c419784b455d3700111d0c64590db0a00a70d5071a1c8003196341a0360931205a4f219c3d0229ce03f11c4eeb200e5361a80031912e5b83519a0784ed4d00e4b42183d03016675c390300001a0360a83381a81fa9a0d40018cb1a16824c48085128ccad34d96c29b5ee86c02a6159b0998b40144c80016a2d05a00002804593941032064000b50f41b02e3a62d0ea9c399a2ac8d41e42c72e184848f321a7cd960b5000c605a80570ed60548260ba8c6498bb2982d40015616a2e837c9334490c1e14c27603c5a800630c658d02c628005d0169126240408093c87a0e9a432822284700a0ea1762216775457cc48f29d20362b19a1e751d4d8ba0001a0b48094861d42ea7103a1a85a800,
  0x632c684f0930ec9c030800632c683a87e1269c0074084d8228218002bedb93889e0ec1000007a0ee1b1388610fd140eb90d0600018cb1a12a2144a3320d8241aa47a2be59c0684330acd85b8920351540d00007e068ebd8b97b53445889830fcad50d1170338f581a000c618cb1a0fc1bc1482d120f18f31bb11606800319634065b109312006842894664d51ee86c2be59c0684330acd81e04807e100ca19b0601bc0c800534e5c3f1d720d5699542014810c0003f3280c0219d7538102993f281339845c188782e2ad040000c658d3c6113538481b70800018cb1a07876c4808a1252f5e79b78130223f29c9c21f88343fab50f05f8bc173081048a70604988b122394714900300000c08d9234580c0001cb38e38818000632c6adeb14002d214ecb64b224c4487a0780fe5f3994e09c83f01a000c618cb1a0540b18a587488ea9ac0930f4cca5b03c0912f93807e15a68a46019000c618cb1a01024c480a1
]

private def stream7_1 : List Nat := [
  0x88a0b8421a63bc1a40500003e084a0019000c601680a0140018c02a0100200005009a5400a800632c680509010207c101542a25d82db320140018c319634d209b881042b68ab1542a368d9dadd0b6b719933a67808e7a94173c02800318632c6813c5926e2404081f040550a89760b6cc804000630c658d585126bb6c75b0ba40081382a0591640504b0a361c0404e754d61c3811024c95688190920551a98903a1dc3b3546649c14d27189cec0070862961d649802000d880d0300801840a8432760f01f87e0a4188cd9910d0054000640ec14aac9d72122f05ca090a40018cb1a0e424cef086310190292960d423832000632c683f0750e424cef086310190292960d42383f000630c683fd525a685d95ad420eb58f9b9a10c0018cc084d822839000632c683509097a228f4c5c10894435000632c6820d311206321f8a34a21a80031963410c0709312052dce408926108450624fc9a93606911c98821800,
  0x3a210c0a996040a18012c0140018cb1a65024c474b836a4c23281d000c618cb1a8ea576db131102acc2b4b87de0dc1dab22be239a30236eacc0b99e21100680031802a07c10a3447e0a00c8006316e4aeab30acac8afbf7040524aca3f6a60cc1245202a0018c0270590040fbf72ba15805000632c680a8931202040404f0a6144a81529ea16d9901a2ec210101630436d9d2a8111c5c8451e42ff045d08872aadb404000630eac0400a052b88c78260321380e81f0428fd4c8840341b02e1530100018cb1a2ac550480810b6cc80d17610808d4088e2e65c84408a2fe07400319634ca04988e3ba06800318632c6ac29502a224040aca5c807c10acd5c6cb99094b65a5fcc09980640cc448846502394c0190465394e2cb598570ad0680de54c0c800630c658d58561e518ada9d48e205f7b2f29654d883130dec494e17704406400318632c6805093120204c7826032558aa151b4616d9917604608198141,
  0x6341317fb0f59458cb612c12020581b13600b35811812fe2244232811ca625c130620c48bb822666a716603e5964e011000630c658d13125a24040cb85b42396e1722fe2280d000630c658d01d032bfc4808103e0861416347ecb5818282584e5804d2604210c0819000c618cb1a5f16e448081046bf01033a2ecbec42894116be59402926cb184681952a4b01701a2ce1642b5339de4f00c8006300a49e13a06c0a40031a10a8e00ca4b0320018c319634b2811a3f1202056d17459ab70bf88c11422cbb824666b3165c5229365c11800630c658d5852724dc48081594b2c14b9f2e8b356624266608811800630c658d027054c7211936120204132d304007c173a55a8ce8bb32812822d6308d032068b38590ad4ce7793c03a0018c3196342556205b5e2241611e82584fc348245340fc9d14505e06800318040a649f089584ff16213a2d14cc0c800630c658d00a032bfc4808104a0ac0d01f04256598b03,
  0x632c680a958102c28120006303c4118006303c0110006303bc108006303b80f8006303b40e8006303b00d0006303ac0c800630c658d4879b824c48081004afd8a30d612bf57b2f15c2b65692aa562b04ba974010ad42604b5aa0282845909ac780fcf52b0082db0542ec2144a08b650a555708d05302c128158221c4d50321bc6fca2838556a69561602c20900a800630c658d00a1202042781f0333d40e8250344b56ec0b2b25d81000a00007c1096303e0018c319634b2adcd341202041101d59ab696eadc6745fc1008c11422dd49632ef65c1214e666b2d6601d000c618cb1ab0a4e814890102b29658350405d166acc27658d998240440018c319634c55551582b22404086e614080d64dc6745d814832b300d04289464651594281070aad5708d112f2d563e903a0018c02a058c72970260320018c319634028498815ba0740c8250560680f8212d8cb42e05d0440a18ea99504210473280140018c319,
  0x1320018cb1a44424c43000632c68498904421f80031963487449876000c658d21b1261d400319634055038816141c800319634055030816141c400319634054fc0816141bc003196340544808161479c37000632c680a890102c28f186c0001a0350005e0754348000c8190003196340557809061475034000632c680aaf0120c28e9064000bc0e8862000bc0e8061000c658d0931206fc2e800632c6849890378150003196346d449853000c658d1b212614800319634054d388161414400319634054d308161414000319634054d288161413c00319634054ce0816141380031963424c4818509a0018cb1a30624c26000632c684989030412c003196345f849843000c658d17d126100003196345e84983f000c241c038000c241b036000c658d093120204ba838000c658d0901025d01b000632c680a96b102c281a800632c680a969102c281a000632c680a95b102c2818000632c680a95a102c2817000,
  0x6340566a8816143840031963405667881614380000dc1be0000acca5e0c286f00063205441cc7614374003196340566708161437000319634056388816143680008b0c8364003196340560188161435c003cf1a80018cb1a02ae8040b0a1a60018cb1a02ac8840b0a1a40018cb1a02ac8040b0a1a20018c3161a00018c30719e0018c30019c0018c2f319a0018c2ee1980018c2eb18a0018c2e81880018c2da1860018c2c71840018c2c21820018c2b91800018c2b217c0018c2ab17a0018c2a51760018c29f1740018cb1a02a24040b0a52029c000a70c8c52340020c80018cb1a02a24040b0a51a2dc000640c80018cb1a02abc04830a5102d400319634054480816149f45a000632c680a890102c293e0b3000c658d015120205852671620018cb1a02a24040b0a4cc2b4000a7b0a1905380061228c5400006c29c003196340557809061497451800632c692c0931420018cb1a49424c4f000632c6912090,
  0x1331f610300063a2a8c55d840800318632c680a82c5e024c4830a47e378b583430a19c4a08e9220d0000de1be178332414801286f0006304003d0788505b0322ea01ebbd774b20bc19cb34f5ab8c18c6b0819e40400318632c680a8705e03b0b43ec06a24d8500d0124012c46f0851883a90da8428078a033423e880000630c658d0c8044255b0a1d12017a6b82d043360f82181ac2c045a1f2000000aaf016ac298630b16a000740e80003e07f8001ea3f800319634056e30816143f4000f51f80007a8f5001240730f8000c658d015b4a205850f70003cc7b0001ea3d4000ec1ea000798f4000c34760f30003946f0f2000008010001d43b0000e60d03a800319634056ab8816143a4000e51d00018cb1a02b55440b0a1ce00072b0d1ca00001002000396c28e5000396c28e600000834002000008728000051a001000632c680ad42102c28720006340543fce861438c003196340566b08161438800319,
  0xc601502c1ce4042f0ec7d8400083cc810861f7407112fc8830000b61e03d23d7cd1dc324d290223609901000c618cb1a02abb405af0126c28808480f328e141635d403c0740c09660c829020ce3b0b41031243c54554217e2a8258006300a8163de6d621c448888e041400015090bc18507a9470a0b1aea0cf554810480003b0b43ec06ab9d8300d2080242f0481431bc82841084fb9220cf02cc22039da12412000318634256311831246cc308265d268574105000c618cb1a02a2541502c044c1809af05162418514128074c2484805a68d240cf0ccc22ae048000d854c104000c618cb1a02abf8028c802240578093120c283cca3850ba80700f2085a2cd0645debba5907d0ce34eae28911c229808d930aa29804a81b0fa0da9ff8da4040031802a0d17830a204410788bf8647b4ff8ae2080018cb1a02a19e062f0126c281ad424362e45fa0a17e0018c31a20600433d5c51258c473015fcfa180104,
  0x66c03e6300d7b01141d1431de0018cb1a02a12c50af0120c2861adb16e860460d98f2864f0cb776e1d242c8d16e0018c3196346584982b042654fd4790ae86cfe0bc1420018c31963409c1619512665a3c8571de86cfd1fc17812c00318632c695dace7ea24c4840e0b816c2fabd57812c240792d90a17500e01e284b1c0c0986088290220c19c24000630014640101424082f16f0f03b1f63348f71bd1f94f0562840031804e0a8160f000a5b233a3f0462643c47647b030228521420001a9687ec3dc6e0bf1320018c1000900304cbed0bc41c763ec20cf30b2b0601a13050892748185f5b0860e1200000e1524180044a0f439c003ec1431ba1546f69053c548006300a8160e76d64041302d8ba3b1f618d132f3203bde7e42244c800630c658d02a0580887880e1523b23709312061424c72488258464471333044c80000a320833590bc41c763ec2011ec083cc80ca24331000001e83c2d77ccf8807907,
  0x1c62418549059e1d02b3d73c05b14caef8be0a016aed32c330258000961582c8645de03006000630c658d0ea12625025b348ca6cc45218436b6d6d0460d71bc2c0b70240aca784b00028423466330118003186320a8160220ec3bd0e08a0a412c35c6f16e12c0004b9cf1bdf504b0002e05c9fc1de0002c465024040a48b7000c658d0152ce1c01a881614436a155a1401600031a02a1542f8585e0c28322ef16e3b042bd79d11a9d387420e5917686719926c778550003b03a07a20e401769051983b0003189372383382b2c926007905000c618c8270540b0ca94020517846100000c698b8ec12822c804c61a04081d04608b1963434829b218d1bea1d80018c02a058148a00452040018d0951de6d64cc6501c03cd984c1244000031804e0a81636b32c0b477800630c680a805190bc18500c10b3a247c6a0e841d67aed19923a5bcb91dd65cd49f60ce2dc000b7198bb4839711d80307780c000c684a08b,
  0xe53183ab598de1784e1b379e1091f0700161c8003186320544888f124bc03130a592b1846ac858a272039657d60348684230b5091e0f11380018c319634c35a380f01d210b8a9c832b1c4989030a1c0702c00ccb0a611a11380018c02c045318390921129ac58a998e01c80007280f020b73eb0bc124d1072000c658d30d1ca03c070f302059c3259476a1344288b0e0b01738131c41094c9a112d32c39000096030390560b2191778ec0180018d0ea1282bc50cc60d71bc39072000c605787298c2744e0ed0ec7f086beb0760c5b599805a1c800319634254450ac0446d4d9c6515e0003b21c1de2b0003186340544acc65eebc10c21b6151957d2f90e46cc490ac2d65a00480d3061c800447016528560006300a81605252adac3182d046660868724087f457872000c683f8951b2160811b50ea860232db1862840009c3f47f05607f0002850c0c35b61600000519003006000630c658d0150fe2163548f,
  0x58f78a00897e42c638091000c658d09500a32047bf111422c318800446d4d9c6f0849583800b11e0018cb1a02a2003b21c120c285c8b84062c111891798596a20d61000018cb1a1b00384989030a2440031a12b2226321b8de281ac85e11e6cde784229e1c00588f000c658d01512223c4509210abc20030a3a2b25632c858a308b2c0701afacc284721a10850b8ba8408c47800630c658d01561ad1c084191842058516b0e0b0086ac2a84684788c2000c60164c6142281f90891400005016e80f0202f3eb34412450800632c680a82261a04007093102c28b396b0e05f4868429ad508d08a01f480c50000632c680a8951b331978064120c28391d316e28449298366185e78425d2236603eb0cc310b02e70e40018d0950985940698366c2dc0000f01c13026000630c684a82a058089b59027bd3183b02d0462724d16501acd8c18897e4284003196340551f08161402d221672d64347209c000016440c8,
  0x632c68080c81265a00983436aa60308231be2fc09800632c684a8555e0aa04540c54e58ddfaa47946d4d98bb3240c82a8006320542a80e16ebc185163124244329d5152a604b00b2065a0118bf52350855055000040640fe2d13182a86153008c6f8bf0aa0011fa4708e1840031802a0b1dfaf06148fc11c3e17e154003186341540605b0b8a8d5106110b1a875490946159eb80f162a640b0232cc29c6b0d8404030003196341c82baf00ac1648396c0c8bb405aea01e039778cc96e200470613a2228441b09da1840046e09a598098802c619dd13591e4200003196342004589336aa604608a1b3314339b34b72c2cbcac11220000319634202443f31266d54c0671a61b2618dd1132c0458006300b00bcb947e37840000630c658d2f07d81a84987211e2804608a1170343086358c200b02c5044b00da9b3584109f58720002dd784c6124244309b3530aba328420bcab5f58bd552596374191400018c02a,
  0x330202c21805eb6ccc0c30260018c31a57000463048574ae4060790f61ce51aea61cabc0700f0262147a4900ad0a5eb8645da2c54caef1980a0118a71b08294881f6233218800c000c618cb1a02615a148590c8bb405aef1981316185b91d2e41584d1dc0d20606554c19cfc89411c7ee5a0db12c2624f013000f28b184d000c618d04c8cea8d5104d12823a4486294226033c8a0980018c3196341344985536aa62628671a658d7f06c114365809b36012c5f44eb09a0024406c9862251fbe85392e2579a10d80018c015058bc18523f9910f8628675d858c6d055000c658d01591d2e5780906140d04a08e912188e81a9130220454693be1300031804a0ad4c3da0cef28b1834000c658d0ea1262404a1850261ac2d8d90693194c4e70da07cfc9fb6482ac6c21b0de2e409800630c658d02a05824cd94e70680018c8150aabc1850132c70303284c12424434a9820c258059032d008c5fa91a842a809800,
  0x1921303a07a068b3a478840b2b3c2c0d08d1219fa3bf3ec77de84751da2292ad0105e0025cc8e8ea160003180b00d0684687b8fd1df9f68eaf4076b8ba020d0004b90911d549c8e0b21600031a01c03c203b511c3a81a29384c165768cc97323a3a834000c680aaf00d41fd8508576a3660000e7d4e0dea1f903e2f0301f83f91d05b1fb0980018c0135e01d03d2b505ead16705920e0e9582b205e0025cc8e20b1d40283a000c658d03a766bb4664b90900bd24a9301a2382c97b932228178006300940c8e691c65633859034b39fac0e0900018d04076a2387502f2644d5498410b326017800630c641281991c0be3c08c05e0018d00e0802381a2930b317c762ed00a3325cc8e8ea0e8003186320947582f11950e474865dcbb41a000632c681f89319086d0d0fb1600bc003186341fc35085128ed46c80d01c04d24cc604e0b232c082606581d013000c60098eb7eb0380980010c1f83a8a203e0018c025,
  0x1a1d03d0780c8ad55a0130b6af4262bc19201c3787217cac0b807d0ce5c469dc601f0c9fc0347ec67a3bc1252ef8c470880c403400319634054d42f08ce241850727f00d1fb16e824a5c3388e9072464ab370e40018d30e55e03e4486c11c1c8003180591d4378008252b4b30590d8000b64285d4c395780e01e1305f2b0852b394984c000c601d02b0591d4d73930ce130003196346a11f8931212246288e5d8100c2c6e1091c1e803a00004c7306400ec5c0f0d08d0d5c33bc7838efd1c3d00260002c4b90faf412281e0010a0b601301e2f95842e59ca4c098000752e43e85946604c003196340557806a6142144a3b50c0034070347065f00988a0d7668b2c0003d0202646f904fee5ecc6792fae0180d000c601282c49218000318632c680a8951cd020a4965120205854653a6fee5ecc6054ee1e49a38061300005b0b85941a00002601c6484c0260018c3196340542f8775e02418506462ebbc17807,
  0xe1e03586a7f0ed407003000c618cb1a02abc032090614ad58b80f5683240386f04016c263160751a0b70347f0fd82f4121d499c4706712c744443e000e0018c00e07527cd50267a0110151ab25e1961903a000c658d015350bc04830a0745b9fb05e52e6b41f04c000c658d2ea61cabc0748912623846c122fb270b0084864a641d0006301301d2b22dcac0100671a6f1de8bbf32572010000630c6835085128fe1dab83799208368207e6fc123d1005008000318632c680f1a832b2e44986a064b68428941b3720daadb7aa130003185d4039da8ea03c0e81435b3541f43383378e67c1d000074f41c29aa0fa19de3d010740018c31905464a4e06512c65d4c8440740000f013000c621416c5d4c395782f01e03837bb50268fc7505b7a00e815045b9e27a14ace01e001c9c9a8180bc0031802609c1502c77f0065ca3f0ca03ee7c5d32e04c001359cf1d426c9a81804c00318632c680aabb5e00bc4830a,
  0x26e0ec100001482950101b000c618cb1a2b88d2af8930160ac7704d81523c9e20a81811c529b20ea3b407800632c6806ab80181e03586a7d82143b4d4148294450924088082e55f00902803aba33030086cc60180017806462e03c3d46a7d4031f62f50ecfd4520a5abe7bc2e00c000c618cb1a02b0a0072f0120c282d85c946ba9872af01ec5a340202e0179f1009036a5d3382906a259eb8679a48fccd03701e0018d3938dc23a40020000c600782b0583b8d720a0bc2981046e726fb03380f000b409d00b27811d9a0ea0ce354b1820000c618d30d3508f51faeb91202c16aec11d1ba6a59810ab38d78f801e0018c0e67b28d0322ed056bbc6619601c0018cb1a0f51a9f52f4126fb066a1d1482950105c0193680600063017c3bd5f0c902a47aef0185711a2ed056330cb00d000c69e74790aea504a4d410e0100399832d208060006300ae0400700126a4215f00800150ad800800c6380c01a1e43987b,
  0x1980e81e83396e165fac0e0740018c0273526a033cae2b20f40015f7d81d86501c3f80e8003180f43f9f607f1583644900443001d6781b053028142a053e14c1903129668c23832000658cc4820520018c0278468d40281b000c686589f0442740786a10a2506c80d5301d436bea8c83e4af00f0001e8730643ecf65778675da330d704f3520f4078006302d4353ec1b21d50c2cf814a814f85308d195ff0318a60104900d000c658d09b0342695c00f018035ba01b0b81d2af86a81523c4a2ba0ed350600a41142482980400e6611a84721a3291a2037d4030003196340541d0065e02418505b036110b1c282d80a442ace1fe3a83c0677ae3dd3381b0001ea350767d811000318abf02a47aa053e0a5f506b01c0e80001b0400a40031a0f21cc3dca38500bc078780d61a80d82010a03c0031963405407af00c82418505b036080422904ce3610120a15c03c00318632c697807611c740450751da320291b1,
  0x3428f0624845ce5a0188003de7c05c00f000c618c82653ea6550096512199460b23e07bc5c00d00001d6704b00e0018c2b801a1e0358f57d801c57ab9574fd607007000c6007827050a64190ac124010198078ca0c5c59a308e01c003fd668f545d2cf5410281980063032c4ea1859e22605004540ff94fb340640018c55f814a814fcc601e2b03b09200801d1a998194434fe00f000c681109d12acd10dc653662480200746a6606510d3f803c003180c803407bea8c81d00740185002c7a8286681840680063003407bd901d0043a1030500340007a0641fc0680d000c658d07b0be1dc4986401e1d07a87f10a3650d81c7d51907d80b17857cfe0ca038000068327b23ec058bc2be7f06501c00032c1100d01a0002200f5de0e9f546401cbb4058cc0380f419cb70b2fd60700f000c687a95f1283283b1fc0380700031a10b1a96748f01c570320ea1feb3d76aef1992dc1ed970880017783201c5717680b,
  0x1eafbe2a00b0400018c3196340541382a058dc211bde1e039829081614082379390245ac748090bd3600c000630c658d02512632c7809d53086c0680d000c618d0951b21900883304a8766346f030074640320500b49b83b08e68c088007f40c925832000c618cb1a4302401902805a3c44e1ae00b2682f165956b9c1a1814c0df40c06611aa680c0006322584b8839252accb1d13acba41a0c47d611dd213b0280d0000320bd2d4d4832000c618c82504ca7d4caa012ca2c2f03a1da320a0025000c618c883512860330893b818964ac65d2b216283158e351a3bee0683056003a000c600a8270540b1b8423044bc07ab0a00a3210c03a98d1bc9c8120225acb40702761087103c3420440031804ca7d4caa0112411ff85e8de0c81d000630c680a8f013a32c4aaf04368618529801a17a6346f0640a01682395627002c9a804596698142d64f4708330000554caf0614224e8ae9062104211af34e0f819000,
  0x16060003180540b02949f0280018c3196340544140f47e684498906140b01d8373586d94bcbb0720251f48a0120018c3196340344982805a08c089b508b314d705e0cf2a5c9c2d0220018c3196340a8160226e0190498900ec40577c635da614660550220018c3196340557823f120c281582c970634d08593440f93e2970ce05a54d9801a0018c319634bc1f606a1260440288c115034e806358c01962ac0182fae358260500b68218d3441f2d680d84e6d4028006300b1b84231b82b4068000b85a0b2960020018003186340340c09598c0a0168051e31bc1021d00c1780a0fa4048105c805000c658d0155a082c38a98166205850b900c345023eb08f1600596b2d035803000632c686589d126a610d85e0283e901204172080003eb34411c2513927602c0a1680280018c3196340541502284614840b0a00b1b00916b2d10b66b005000c666329912c06010427084248189ac5d217831018000b40d2247,
  0x8c6bb8c285502c0018c3196340554ca3f5e119c4830a12c2101582c028250474893426b01bcbb52f5700bc2e914050004b80a7250d08477f43149e2ec021300b18650280018c31a02abc07b3ec6142140382805a08c093348f81140593c06a5a0210e28c5354090006300a8114238e63204c8120240018c23f058cd003807000c618d40101319035aed0161900a2ef1980441442dabe8d023c0a91e134298670ca23a5a15e92e0240031a1f82144a33499939c23c2d0280018c31a0121e03215c5debb4058cc0220a216d5f46811e0548f09a14c3388e94322404800632a651f89609a19e5a011000c618d0687d82159a0070511f11a00b08e8d80480047f2e0239a400e0018cb1a02abc0038906141702d80510b1a9670ea2d81642b3d774ea653382302ca40b30d81ac80802800632c68028785e024c3d16c850ba9872af022250471d09122280a3f39340240c1b203a860439d19552800280093e11e3642d,
  0x18c3196343194f0015e4bc00601c00a1e439ca3850ba9872af05e0242d8120f01900a02805a3c40800b12823a449d00302280b08416298c53a8e1ac0040031a104fb0291d003a860439d19552800b0006303c4632ea61cabc7429e5e402c0608400a2c4370a701219c2d0d82c70c9010ae0160023e0530173161680b000c618d02a05808a11b740204f26284902e1480b0d911d1fc08000634214422ce5a0e9c7c24102e0018c3196351cc3207612624176aef
]

private def stream7 : List Nat :=
  List.flatten [stream7_0, stream7_1]

private def exports7 : List (Nat × (Nat × Nat)) := [
  (7, 0x2000000ff, 0x420000000000000000000000000000000000080000100002000),
  (9, 0x40000000000010000000000000000000000000d00000000ff, 0x21000000800000400000000000000000000080000300002000),
  (20, 0x4000000000000000000000000000000000000000000000000000000000000000, 0x0),
  (24, 0x0, 0x30000000000020000),
  (25, 0x0, 0x50000000000040000),
  (28, 0x0, 0x90000000000080000),
  (32, 0x0, 0x2010000000002000000),
  (35, 0xc0000002c, 0x0),
  (45, 0x84000000a4, 0x0),
  (47, 0x800400008024, 0x0),
  (52, 0x880000008820, 0x0),
  (53, 0x80000000000081, 0x0),
  (55, 0x2001, 0x0),
  (62, 0xa00000000200a, 0x0),
  (63, 0x402000000002402, 0x0),
  (66, 0x1002000000003002, 0x0),
  (77, 0x80808280000, 0x0),
  (79, 0xc000c200000, 0x0),
  (80, 0x880088200000, 0x0),
  (81, 0xa0000200a0000, 0x0),
  (82, 0x402000024020000, 0x0),
  (83, 0x8000020280000, 0x0),
  (92, 0x400000024200000, 0x0),
  (103, 0x8000800100000000, 0x0),
  (104, 0x1040104100000000, 0x0),
  (105, 0x8000800100000000, 0x0),
  (116, 0x200a000a000000000000, 0x0),
  (117, 0x24020402000000000000, 0x0),
  (125, 0x20280008000000000000, 0x0),
  (162, 0x100000021, 0x0),
  (167, 0x100000001, 0x0),
  (179, 0x800080008200000, 0x0),
  (99, 0x80008000000000, 0x0),
  (166, 0x8200800080000000000, 0x0),
  (189, 0x800000000000000000000000000000000000, 0x400000000000000000000000000000800000),
  (195, 0x10000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000100000),
  (203, 0x80000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000800000),
  (205, 0x8000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000080000),
  (206, 0x100000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000100000),
  (207, 0x800000000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000800000),
  (208, 0x88000000881000000000, 0x300000),
  (209, 0x4000440044000000000, 0x600000),
  (211, 0x8000000000000, 0x2400000),
  (214, 0xa8a1400000000, 0x100000000003ea000),
  (216, 0x8000000000, 0x8008000000000000),
  (226, 0x800400000000, 0x100000000000000000000000000000000002000200000000),
  (229, 0x0, 0x100000001),
  (1, 0x8000800000000000, 0x81),
  (245, 0x8000800000000000, 0x40),
  (247, 0x8000000000000000, 0x400200000001),
  (251, 0x8000800000000000, 0x1),
  (252, 0x81800000808, 0x100),
  (180, 0x10000000100000000, 0x0),
  (230, 0x400000004188, 0xa00000000000),
  (74, 0xa0500000900, 0x100000000000000000000000000000000002200200000001),
  (126, 0x40000828400000000, 0x90000000000000000),
  (171, 0x4060442820400000000, 0x0),
  (76, 0x90c00000900, 0x10000000001000001),
  (30, 0x2008400a000000000000, 0x0),
  (71, 0x1c400800000, 0x10000800000020001),
  (87, 0x41c400800602, 0x0),
  (95, 0x402000000000402, 0x1000000),
  (29, 0x9c400800e02, 0x800000000000),
  (107, 0x400021000004600, 0x800000000101),
  (110, 0x602, 0x1000000),
  (46, 0x90100000800, 0x20000000241),
  (18, 0x9c400800e02, 0x800000000000),
  (2, 0x100000000, 0x100000000000000000000000000000010000200000000005),
  (3, 0x4008820400000004, 0x41),
  (13, 0x38400040104, 0x1),
  (26, 0x20402000104, 0x4000001),
  (40, 0x400a828402040000, 0x0),
  (60, 0x1c400c00104, 0x10000800000040001),
  (14, 0x120000025200000000, 0x20000000000000000000),
  (57, 0xe100aca5308000800, 0x800240400000001),
  (5, 0x881800000810, 0x200400000000),
  (12, 0x4000b5108020904, 0x800000000041),
  (16, 0x98508800900, 0x2000000000000000000000000000000000000010000820000000001),
  (6, 0x400891008020900, 0x8000000000000000),
  (19, 0x95108020b04, 0x20000000002000000000000000000020000000000000000000080a20400000041),
  (0, 0x100000804, 0x100000000000000000000000000000010000200000000003)
]

private def stream8_0 : List Nat := [
  0xb474b38962166b2a8518001efdbbb66b5bcde1ab4ae4f51b08aa04e868cd630003d9ef9818391da1503014e9d6ca1188444ec27da1b62cbd37b5540ccdded1b05b0a415006b65717a30591474003d5ec15229067a8cebe517ed00ff3fac593a0fa6f027e1d6ac29d385401cc0a8e089760a801eaf695ebc2a4e51f712e210a80146fca9a8c00f50f0820bc4d7a4e171708a152e007abd9ef982c7121b7c29925da1c10e52c8a84c25c077188a482a0bc9054017ca454d84a30215603da86ddc629c86801ea47218df6c307a0180bddeb20c8c42b7555e630004ef5fdd003d6edddd7f0c382127a612f7c180c00046217136d21edb8dc3baef5d84f760070e57af27df291536128c085580f6bbb0d128c539dd003d4361e1052217dc42d041148,
  0x77b46c36c2900c00f55fc7ab2468e4acfc668580c3a1ec72595a1733d27629c4c3ecd8613168e1403003d9ef982c58a3f4261925db0e8d271313e568012c97003d9ef982c21492ed4b1f8081733cb603495d273519ae7139253e3f001ee583f250227b8d42781535d4daf42714705f07e003dafa0a33e009d82e72580047218dcebb603015c7dd4191885d170ee8ea00bb6b787c23aa0d0b80051d40003335c617013dcd450984e669f6ae311d4008342df4d6007a96cda15724a481b66a8c1a81f03017ad946812cd642ea6e1a5213ae15803f2d801ea1b0f44e65653a801eaf7d695c9f3f611043732979ac00e3adcf5c21fdd0e0857646383afe3ca07c00f57beb7865727bf185840207c63805de04381f0038c8e379a3877578180180b22,
  0x656c7363bef982585d397814a4f38ae020007b45ea8c5c50542066859fd890955e6c9dd03484000f57b05501886e87c9d45550f5bf5a6f054001f7508e54c1de045d7310f801ea760d9b8f9e0809903e007b95f84153342ec4ab9a9fcd215003db304a40621da900a88ec92a60a7a72128ec242a007a9d97c6e80f80c815003da885b01ca481b67a0540c050ff5b284720b40509f2c92ee4277f8fd1a03004653228006b62e4f0b3045c284cce2e5097f89c013c1387eabbd0f802de383589c01d241909e46be287c00f571d6e7ae1710548e1fa505400f57bf6c399a0a87c60372e5d95fade195f1815003d5ee19a52f46f7650eb786272ba5f167b42dc42a000185406007abd9ee190d1d406d003164e8382310889d1905cf6cf479d573d33,
  0xca6dbca0b003d5ecf7cc04016e429bb6948c0a8e06db60f87043939943ee20d1f9418ea225dfc16007abd9ef9877b47c4d05fb92a9ca2b14dda57291649620545b14ca701911404e26de6e36bb6a403e007b71a57e4ca43ee250e15147a15003d5ecf7ac91a38569585409060f86838fc1789c485049600168a05802a076950c44e007b405a0591207df937b2540ec9c1887c00f57b128332d0f93b8545c7a987b2a6ff85bcdd0f801ec5ad6a483f28444aa721f0047306874560385451e89000f57b693a6150d07d268d849387740a0a7536240a802941194a2b40c10583a921f003d5ed1c61390361e99085a0590a93b8545530f5bf5af0b79ba150040753410457515830a801eaf67bb60ac5366864354a36b408c59d6cac20048319e0279,
  0x4ebe718b52f18559b0a182c00f57b3dcb085048120c670be40dc055228ea62527156554cc04300a007abd9ee580c86b3297e75249c554ea540a050045fa78d08c6a1205953ea23ab8e824014ebd5f275be9a9b00a002390d0685e16001403003dbcc031d0e4780b03014e9d6ca1108c9f686d8b24b0082470cd0800400f57b3dc94152b9494ca7273c49b0478246000992cc012001cedb48e393859c161b33870fbac8a842a00085c87eff468400099e4d7dd0e9dd84000f67b9281a3800840a4a653939fd2f9180400f67be6075a461754a64976c9e240e1fb1820007b3dc9401c315ca4a6539389b7048c5802007abd9ef982d12a403a0c8076c94ea94ddae39383ac2ce708b374a100801ef03ba8fca589068001645a5231c0ef68857ae44,
  0x3d9c96304d7112dd079409d455359dbf5adc824000fbe03c00f57b3df30582b8641f7a7255369ca9d94ddb1d112a0aa0153009be93dcca9342315d2ed21b07801ea1d0f5a41e007b3dc297e2b248a00b003d8b25165edd907102801eaf67be6288057214dda0632f5806422211871b6e93d1e75540c6c8e285a8fe615e351659803003d9ef987270f905629bb4ae038be368d3f0b114839f5aa7c503ea1a1b800fc89f4f42abd1cd685e30adc06007b3df300b7214ddaa9e18165240a8f08298dd18100a007a90888461c5db6c8271b8426e2427487d1805801ecf7e470e5656018148a419e82ccf141f50d092f098602108524dc0a007b3df3199a9527624976a7b7c6330ad420007abd9ef982c75b1ac2722e66e5376a7f326e528acf823,
  0x3d5ecf7cc759c89f2b3b6d8f0293c529ae0882c141e37eb19e0f1fac016007ea66ce3e058005a2e131e014007b3df30592a01492ed6481400f67bdee6fb62b020200606f5b8f74169e014169323d28181f94ad5a504001ea080202e9b500ec91780c04002f7d6ba0b4f00a8ac1c24082472c10000502c14007b960ae4f225ee5e78080182c9408000200405e8e2a1108001ee582615c8444bea51161108001eaf7e44ac98090219c0c0b8305027aa8f0653e1004801eb649b81e9a770e85000f67b96027aad666762144913b852e5b0f4c35adf04c001459ef8d29a5e0ac2800309b164893485001649b89c2600e9e3412454f8405a26b21dc1200cc041c8eda1a66255ad653c20007b3df317a24bb41eb4c62d4bc61d904000735aac8be0f,
  0x1ecf700925acf2773b1cee672b71b6d969e8b43b36bb572c331936b2e341ae7402007b3df31c42b14c92edaa72951d90081c04688800c723c1d0248846db014084b666d41e9a4f8a40200bf0100dd60451c7f5e02001fa991fd7810007ac55c0ef6882c090633835e00c78cdc142d045435d08088487d52ac01000f5502693e3f380a563a6cd83400f57b3dc896c78158a65278a977e48aba381c0c
]

private def stream8 : List Nat :=
  List.flatten [stream8_0]

private def exports8 : List (Nat × (Nat × Nat)) := [
  (0, 0x0, 0x0)
]

end OMA.RamseyCubeBlocks

open OMA.RamseyCubeBlocks in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro a hF hU
  have h0 : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl := by simp
  have hb0 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 69) (baseMask := 0x30001000100000001189300000000000200000000000018920000000000000002c8920002000000000000194500000000d8920000000000000000fcfc00b0000020810a7fc08e7b0400640017b248044343a00fc0087300008000ec0caff31820500fc082f73d82cd005ff7319c21b3b000400604265776ce7c756b66eb7c2cf3462626c034b12f99e0cdb4fffcf9f01f2ec608000f99908d00e10fcffffffe7a000f6eefbf2fda00002e99f08c38000dceee1f260600012d19f0ddbd0007fbf6ff73ff000fffffef77ff00011931100c61870010bb1900c71a7000000042d61879801000467d61861fffeecef5ef9a71ffdfcc00b59003064cf8400908043078ffec0067206307b323d34d8736a00e03d55704d73de77fffdff37b3947f15a54cd969d184ef7be78fbfffe4ff7bcf0e95fffefbbdf02ba7ff) (importMask := 0x0)
    (exports := exports0) (chunks := stream0) hF hU h0 (by decide +kernel)
  have h1 := append_valid h0 hb0
  have hb1 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 63) (baseMask := 0x1000118931893000000000000000000000001000018920000000000005892189200010000000019610000000018920000000000000000fcfe03d20004e1810fffc0841b0080e48017e204052f93f00fc0006b1c804000fc08aef30810a00f0008e7b1676f0057f7700d6187200dc446022200f3ebc0fee762530877ff56ef64cb6ef02e99e0ddbdffff4eea6277fb00000d99f08d98e00908e0ff2aff000fefffffffef00000f99f099bd000dceefac36db00002d19f0ddb5400ffff6e377d9000ffbf6fff3ff000b13b1902861c60091bb1520861cf002020000861869802004690ae1869cfffecfffff9a79ffffcc003790618e8beec0035986187eff8800f738230ff04773648f3480090257c69eaec00ffffbfffffbf5d3f158d4cd869d087ff6bc78e9effe4ff7bc70e95ffff9f1ef973b5ff) (importMask := 0x3fdfff3fffc323ff7feedffdef4aee43ff4ada571a2fcc78a030ffbff2bf7fefffec6bbee93cdbf13a4ca959b7)
    (exports := exports1) (chunks := stream1) hF hU h1 (by decide +kernel)
  have h2 := append_valid h1 hb1
  have hb2 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 56) (baseMask := 0x1218d318921bd21b130001000000000312005219d21bd309131de40000000000521bd2191303520052000100000054005203121b521b520052fcfe0000000004899a80000410158385ff05a000000000000fc0047b9dc18500e4048f91986cf00fc0ce6800006200d7f7d11c61a1200000000040000000d58200132d4e4500d01206006c110f89f0cd9df3fad8befff93f1c500e89f09d1dfff006000000000000000000000000010f99f09c95000fdaffff7a5f00012f91b0d5bd080ff9fefff3fb0007fffe1fa7e700000310900840aa000021a900000250004c0604900154a102c0000100140b10000e85869861cf080000000000040880000000000040ffcc00f698600ff0080000380000000000300061000c5fbdefaf6b7d93f158d4cd869d1fffffffaffff8ee4ff7bc70e95fff74b98d472c7ff) (importMask := 0x1fe97938e1266fb1704054b1deeef72000000200103400069d000200e21408400100120463000040001040030b8b404640d14580102505ad54849000d24d1ea0026000840080000009fc13d8dce8753ff4b04)
    (exports := exports2) (chunks := stream2) hF hU h2 (by decide +kernel)
  have h3 := append_valid h2 hb2
  have hb3 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 63) (baseMask := 0x21a95011200531892189200000001000018920000000018921892099214e40000c8900000031200010000000019610000d89218d20000004000000052fcbe0f90108121812b4fc004630002cd2005f314002005a00fc0487b2ca0e500fc0c06f3c45e708fc0c06788e7a7001df7000c6587200540500400d253408409c81242000e468b991edf68412d11e0d5bdfff5fa8eef2fbb04012f99f0ddb5eb75b20345218b000ff3e70634d900012f99f0ddb80007fbefecbfff00000d89d0dd19400efffefffe7f100e4fef7ffedf00011bb11008718e00119bb0008618e00804004a861e7000c0082da0f1e71bfebe8fecf39a38ff1d8c0c5088860681f2c0e53888607a7fac0e5e28840ff6200044000000024652800426c00e7fffbffdbf6f73f15ad4cd869d1e7fff3f7afbfffe4ff7bc70e95fffe7f7dcb2ca5ff) (importMask := 0xfe9e58cf2bb2582be354e5451c288097ba31ea6fc6df5fd82f7de87fb1522983dafd49ecd6732611a5b9cc82060bd207ffb00087e2ff8dfd5fce4149b7ffeb43ffb0124201400beec33a269f726d480006fd746666b133f4a04aa02082fb16d76e0f83713ce9b39e88b79de814a85)
    (exports := exports3) (chunks := stream3) hF hU h3 (by decide +kernel)
  have h4 := append_valid h3 hb3
  have hb4 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 64) (baseMask := 0x1957195303120053005219d2000000010052c8d20312035219d21bd20b9214e40000195000520b52191200520052006119101b52005200001b521b520052fcbe004010012000000bc00e4a01a5a7ff401000004000000ec00e63b5a3ef00fc0006699e1ab00fc0886c1923e700dff7300ce1812000000000010000000018052000005088862d200900010e10b0d9bdff755edeef630f94702f99f09dbcfff04802020060000f43a9200e9200012f99f09dbd000ffffeff2fcd00000f99f0dd3d000fcbfefff3cb000f4afebffad7000011b0900040000011199500061850000004048602200020c0006a4946084f8ccde8f79641ff08a0034100000201d20070500810702fa02e4d21811ef004000000000000080402200000047e24aefa6d85b3f11ad4cd869d1feff7bffffffffe4ff7bc70e95fff4ff73c72e15ff) (importMask := 0x3bfe3fb7f7e9d1d1d77f9c1dff6bfdd31c0724d07ef1efff492ad80bfe7b7d6baed7a7e79deef3ffb3a5a7a80160067a1b603c4481012806c821586650408d5fa6ac954220a000059403f802ab8270000a1c0759db01021ffbac1003cda0483a8302a20e120105001c017436c740ef42d3fba06223fa0014040d017950c813469031c9c99cecd)
    (exports := exports4) (chunks := stream4) hF hU h4 (by decide +kernel)
  have h5 := append_valid h4 hb4
  have hb5 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 55) (baseMask := 0x19510053031300530001005300010001005619520312005218920956091210400052005000520b52005219120052196100521b52005603121b1219560052fcde849110002001200ec0ccbb15e5a5ff004010002000900ec0c86f19c7ef00fc00e739ca22002fc00a6a29c2e6005ff0001c65800000000208000204e000020002680007c07062284900812f99e05dbdfffffbdefbb6c814712f99f0ddbdfff0020a0b209200009b420fb5fa00012f89d0ddbd000ffbfefff6eb00010e99f09dbd4081cefebc22c10001cbfefc77df000111915008618600111b1000861a6000000000001a40804000200a59a7186ffe46f4f78e50ff0044c20000a0800002cf41061e680aa02466cde1a61ff020000051100000200000280e008e5effffbe697371f15ad0cd869d076df7bffffffffe4ff7bc70e95ff66ff73c70e1dff) (importMask := 0xf3b5febf637dff7ef3f6832f323f878bdf614ae4a3660452005000009420004aca0995422601f2868ff2b01dcbc271d49cd4aca04d039ba3d1a04803374d3bb5db2f80060221c3a622bcd90402900c125282502005431a40015004248fdd65a3007e28a8202272cb59dad9110065847a0100102000800030220065416140005140000009300900008200085e0006f5e00014401e8434cb4101c0004249)
    (exports := exports5) (chunks := stream5) hF hU h5 (by decide +kernel)
  have h6 := append_valid h5 hb5
  have hb6 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 60) (baseMask := 0xa8910003020000010000189200000000ba92c8920000000018921893089300000000000058920000000100000000006100000000d8920000000000000000fc7c02a300082001003d80c6c38c606800038000070002000fc0ce7f2c462000fc00a733dc0c600fc00a638ce3e5007ff0400c23a720040242000000051800d802020614c4e006842e8030002f98a01dbcfffffbf76f77df00012f99f0cdb4601ab1c06b4176000d5a06bfe25000012f99f0cdbd000ffffe5fe6be00010e99f09dbde101cafefcbedf0001cafefebfff000001b9900c61820000130d00861a6004000000a79469440c00002e08479c5dee4eeff79631ff034cf69061820311348f0b8e18297991ecfff861a20ffa20040001100000404030000500057efbbfbf6b75f3f158d4cd869d0e4ff7bd78f9fffe4ff7bc70e95ff6ef77fe60e1dff) (importMask := 0x3fbfc1ff0c83023ef8c5ffffff2fff9c7577ff7ef4eef4379e1a3bbfe8df7f7b03e79be3dffc4064196e03600218000242a91004020107692ba4beefac721c5681d377e3faccdc6d916fd629bee913d46987bbc00000050cb9f04c031a110050084381091ba1120bc3060a2d06aecb85c5141ae42c220886563eed6318500345fdd1c89ef12e8009b8b82035c0c842dcb911006fffff0100b41189800038a010f360f57714574ca2e2eca2e510acb9821f2fb06835f00834401ca03fbb4329a689f8e7)
    (exports := exports6) (chunks := stream6) hF hU h6 (by decide +kernel)
  have h7 := append_valid h6 hb6
  have hb7 := block_sound (depth := 11) (bits := 11) (mask := 2047) (perChunkM1 := 255) (steps := 900) (fuel := 66) (baseMask := 0x5502d71a0100521ad702d70313000100520052000000521a961ad70a97104002940310000003d700010052005200210396000200000396035200520052fc3e000000000100000000041480026a02011000000000000ec0883d00078700fc00e7bac006002fc0467228c1a0005ff3410c658320000000000000000000000002020483080284040000000709204c9d7bbf7bd6bff7ff0000270990ddb58bb800200000000009408e02814200012509d09d99000ffbfffff6fb00010c89901cb06bbfcef6eff6eb0007fafe7f77fb000001000000018200001b10008210200000000000040800900005b018a4102efe4eadf186187f0000000061c00000000300001e20000040ea0861e69ff00000000000000000004000c0000e7bffae7be17fd3f14a50cd869d1f5fffbfffffdffe4ff7bc70e95fff5f763870e9d7f) (importMask := 0xfffffffffbfffffffffdeffffffff7c0623f44ffffffa52f3b82002cf002f7aad970af8bb7bffa7bfdf5e01f3c819efaf9ffdfe6a73f2f1d6cdfe692d98f4f76ded8dc82118ea72c9be1345c110682010095600085cc1f3d72ef07f49101401401b2c62014857bbd70690bca2540318ee221895b613220809700259bb66684402472108c521092558405401a50045000040809010a00148888202000c040991901002c0638000004010002003020002651f54008424442c68a312200208201092ebc0040680000001ec8fa08413082a84341)
    (exports := exports7) (chunks := stream7) hF hU h7 (by decide +kernel)
  have h8 := append_valid h7 hb7
  have hb8 := block_sound (depth := 9) (bits := 9) (mask := 511) (perChunkM1 := 255) (steps := 121) (fuel := 37) (baseMask := 0x510053020100420043000100010001005200020000005200040004020400400000000000000005000000000000000003060002000000000000000000000c2200000000000000000000108000200000000000000000000000108000000000000180000280008000000000200014130004058000000000000000000000000000000000000000000000000101000080000048928b204000000000000020033000000000000000000000000000000400000480000748f20b000000000008000491000f50d03f4062000c40220b00420000000000000000000000000000000000000000000000000000000000000000000000c200000f0000000000000000000000000000004000400c000007c0000000000000000000000000000048802410200411f11850c88294055cc022a36d02704cc62410e95ffc4fe72070001f3) (importMask := 0x1ffffffffffffffffffff00000000052000000282300800100800000000000000400008000000000000000000000400000000102000280000020ee00300a2a0002000004d002048061008003d05f865ee3490000010000000020000800000002000000004110000000000000a0030100346f2760c2a9205442000a008034c000c30008000200004000408340000000000920000000000000060000000000002400008100020000000000010001004080000000000000020000040000000000008000000000000008c000000000000000004000c000100000000280004)
    (exports := exports8) (chunks := stream8) hF hU h8 (by decide +kernel)
  obtain ⟨_, ⟨v, hv⟩⟩ := hb8 (0, 0) (by decide +kernel)
  simpa using hv
